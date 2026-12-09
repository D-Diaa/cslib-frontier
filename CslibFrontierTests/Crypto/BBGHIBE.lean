/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.BBGHIBE.Concrete
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontierTests.Crypto.Pairing
import Mathlib.Tactic.NormNum.Prime

set_option linter.privateModule false

/-!
# Checked examples for `BBGHIBE` and `BBGHIBE.Concrete`

Concrete non-vacuity, boundary, delegation, soundness-guard, and non-trivial adversary checks over
the shared `CslibFrontierTests.Crypto.Pairing.primePairing` fixture (`ZMod 11`):

* All-depths decryption (`bbgDecrypt_ciphertext`, `bbg_correct_allDepths`) at `ℓ = 3` (depths
  `0, 1, 2, 3`) and at the `ℓ = 0` boundary.
* Multi-hop delegation (`bbg_delegateDet_eq_secretKey`, `bbg_delegate_correct`,
  `bbg_delegateChain_dist_eq_keyGen`, `HIBE.DelegateCorrect.correct`).
* Soundness guard (`bbg_zero_component_collision`): `[2, 3, 0]` is rejected by `BBGValidID`, is
  not a prefix of `[2, 3]`, and still decrypts `[2, 3]` ciphertexts.
* Non-trivial winning selective-ID adversary at `ℓ = 3` (and `ℓ = 1` boundary) exercising a valid
  non-prefix key-extraction query, verifying the returned key decrypts a ciphertext, extracting
  `m_b` on the symmetric self-pairing `primePairing`, and achieving exact `bbgSelectiveAdv = 1`
  so `1 ≤ lbdheAdvantage (sim false) + lbdheAdvantage (sim true)`.
-/

namespace CslibFrontierTests.Crypto.BBGHIBE

open Cslib Cslib.Crypto Cslib.Crypto.BBGHIBE Cslib.Probability
open CslibFrontierTests.Crypto.Pairing CslibFrontierTests.Crypto.PrimeFieldGroups

private abbrev d11 : PrimeDesc := ⟨11, by norm_num⟩

private noncomputable def sampleMSK11 : BBGMSK primePairing d11 3 :=
  ⟨2, 5, 9, ![3, 4, 6]⟩

/-- All-depths decryption at `ℓ = 3` (depths `0, 1, 2, 3`) and depth-`0` (`ℓ = 0`) boundary. -/
example (r s m : ZMod 11) :
    bbgDecrypt primePairing (bbgSecretKey primePairing sampleMSK11 [] r)
        (bbgCiphertext primePairing (bbgMPKOf primePairing sampleMSK11) [] s m) = m ∧
      bbgDecrypt primePairing (bbgSecretKey primePairing sampleMSK11 [2] r)
        (bbgCiphertext primePairing (bbgMPKOf primePairing sampleMSK11) [2] s m) = m ∧
      bbgDecrypt primePairing (bbgSecretKey primePairing sampleMSK11 [2, 5] r)
        (bbgCiphertext primePairing (bbgMPKOf primePairing sampleMSK11) [2, 5] s m) = m ∧
      bbgDecrypt primePairing (bbgSecretKey primePairing sampleMSK11 [2, 5, 7] r)
        (bbgCiphertext primePairing (bbgMPKOf primePairing sampleMSK11) [2, 5, 7] s m) = m ∧
      (bbgTypedHIBE primePairing d11 0).Correct (fun ID => ID.length ≤ 0) :=
  ⟨bbgDecrypt_ciphertext primePairing sampleMSK11 [] r s m,
    bbgDecrypt_ciphertext primePairing sampleMSK11 [2] r s m,
    bbgDecrypt_ciphertext primePairing sampleMSK11 [2, 5] r s m,
    bbgDecrypt_ciphertext primePairing sampleMSK11 [2, 5, 7] r s m,
    bbg_correct_allDepths primePairing d11 0⟩

/-- Concrete delegation from `[2, 5]` to `[2, 5, 7]` (`idNext = 7`), decryption under the
delegated key, and exact `PMF` equality for a 2-hop delegation chain `[] → [2, 5]`. -/
example (r t s m : ZMod 11) :
    let mpk := bbgMPKOf primePairing sampleMSK11
    let sk₂ := bbgSecretKey primePairing sampleMSK11 [2, 5] r
    let sk₃ := bbgDelegateDet primePairing mpk [2, 5] sk₂ 7 t
    sk₃ = bbgSecretKey primePairing sampleMSK11 [2, 5, 7] (r + t) ∧
      bbgDecrypt primePairing sk₃ (bbgCiphertext primePairing mpk [2, 5, 7] s m) = m ∧
      ProbComp.eval (do
          let sk ← (bbgTypedHIBE primePairing d11 3).keyGen sampleMSK11 []
          (bbgTypedHIBE primePairing d11 3).delegateChain mpk [] sk [2, 5]) =
        ProbComp.eval ((bbgTypedHIBE primePairing d11 3).keyGen sampleMSK11 [2, 5]) ∧
      (bbgTypedHIBE primePairing d11 3).Correct (fun ID => ID.length ≤ 3) := by
  dsimp only
  have hdel := bbg_delegateDet_eq_secretKey primePairing sampleMSK11 [2, 5] (by decide) r 7 t
  exact ⟨hdel, hdel ▸ bbgDecrypt_ciphertext primePairing sampleMSK11 [2, 5, 7] (r + t) s m,
    bbg_delegateChain_dist_eq_keyGen primePairing d11 sampleMSK11 [] [2, 5] (by decide),
    (bbg_delegate_correct primePairing d11 3).correct⟩

/-- Witness for the nonzero-component soundness guard: `[2, 3, 0]` is rejected by `BBGValidID`,
is not a prefix of `[2, 3]`, and still decrypts `[2, 3]` ciphertexts if permitted. -/
example (r s m : ZMod 11) :
    ¬ BBGValidID (q := 11) 3 [2, 3, 0] ∧
      ¬ (([2, 3, 0] : List (ZMod 11)) <+: [2, 3]) ∧
      bbgDecrypt primePairing (bbgSecretKey primePairing sampleMSK11 [2, 3, 0] r)
        (bbgCiphertext primePairing (bbgMPKOf primePairing sampleMSK11) [2, 3] s m) = m :=
  ⟨fun h => h.2 0 (by simp) rfl,
    bbg_zero_component_collision primePairing sampleMSK11 [2, 3] r s m⟩

/-- Non-trivial selective-ID adversary on the symmetric self-pairing `primePairing` (`ZMod 11`,
`ℓ = 3`): commits to target `[2, 3]`, queries the key oracle on non-prefix `[2, 5]`, verifies the
returned secret key decrypts a test ciphertext for `[2, 5]`, and recovers `m_b = c₂ - c₀ * T`. -/
private noncomputable def winAdv11 : BBGSelectiveAdversary primePairing d11 3 where
  TargetState := Unit
  GuessState := BBGMPK primePairing d11 3 × Option (BBGSK primePairing d11)
  target := pure ([2, 3], ())
  choose _ mpk := do
    let skOpt ← ProbOracleComp.query ([2, 5] : List (ZMod 11))
    return ⟨(1 : ZMod 11), (2 : ZMod 11), (mpk, skOpt)⟩
  guess st ct :=
    let keyOk := match st.2 with
      | some sk =>
        decide (bbgDecrypt primePairing sk
          (bbgCiphertext primePairing st.1 [2, 5] (1 : ZMod 11) (4 : ZMod 11)) = (4 : ZMod 11))
      | none => false
    pure (keyOk && decide (ct.c₂ - ct.c₀ * st.1.T = (2 : ZMod 11)))

/-- `winAdv11` achieves exact selective-ID advantage `1` on `primePairing` at `d11` (`ℓ = 3`),
witnessing a strictly positive LHS `1 ≤ lbdheAdvantage (sim false) + lbdheAdvantage (sim true)`. -/
example :
    bbgSelectiveAdv primePairing d11 3 winAdv11 = 1 ∧
      1 ≤ lbdheAdvantage primePairing d11 3
          (bbgSimDistinguisher primePairing d11 3 (by decide) winAdv11 false) +
        lbdheAdvantage primePairing d11 3
          (bbgSimDistinguisher primePairing d11 3 (by decide) winAdv11 true) := by
  have hgame (b : Bool) : bbgSelectiveGame primePairing d11 3 winAdv11 b = PMF.pure b := by
    have hvalidT : bbgValidIDBool (q := 11) 3 [2, 3] = true := by decide
    have hvalidQ : bbgValidIDBool (q := 11) 3 [2, 5] = true := by decide
    have hnp : ¬ (([2, 5] : List (ZMod 11)) <+: [2, 3]) := by decide
    simp only [bbgSelectiveGame, bbgSelectiveExperiment, winAdv11, hvalidT, ↓reduceIte,
      bbgTypedHIBE, ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
      ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure, pmf_norm]
    have hor (α β δ : ZMod 11) (h : Fin 3 → ZMod 11) :
        ProbComp.eval
          ((bbgRealKeyOracle primePairing d11 3 ⟨α, β, δ, h⟩ [2, 3] [2, 5]).run []) =
        (ProbComp.eval (ProbComp.uniform (ZMod 11))).map
          (fun r => (some (bbgSecretKey primePairing ⟨α, β, δ, h⟩ [2, 5] r), [[2, 5]])) := by
      change ProbComp.eval (bbgRealKeyOracle primePairing d11 3 ⟨α, β, δ, h⟩ [2, 3] [2, 5] []) = _
      simp only [bbgRealKeyOracle, hvalidQ, hnp, decide_false, Bool.not_false, Bool.and_self,
        ↓reduceIte, bbgTypedHIBE, pmf_norm]
      rfl
    simp only [hor, pmf_norm]
    have hdec (α β δ : ZMod 11) (h : Fin 3 → ZMod 11) (r s : ZMod 11) :
        let msk : BBGMSK primePairing d11 3 := ⟨α, β, δ, h⟩
        (decide (bbgDecrypt primePairing (bbgSecretKey primePairing msk [2, 5] r)
            (bbgCiphertext primePairing (bbgMPKOf primePairing msk) [2, 5] 1 4) = 4) &&
          decide ((bbgCiphertext primePairing (bbgMPKOf primePairing msk) [2, 3] s
              (if b then (2 : ZMod 11) else 1)).c₂ -
            (bbgCiphertext primePairing (bbgMPKOf primePairing msk) [2, 3] s
              (if b then (2 : ZMod 11) else 1)).c₀ *
              (bbgMPKOf primePairing msk).T = 2)) = b := by
      intro msk
      rw [bbgDecrypt_ciphertext]
      simp only [bbgCiphertext, bbgMPKOf, primePairing, primeFields, PrimeOrderGroupFamily.self,
        smul_eq_mul, mul_one, add_sub_cancel_left, decide_true, Bool.true_and]
      cases b <;> decide
    simp only [hdec, PMF.bind_const]
  have hadv : bbgSelectiveAdv primePairing d11 3 winAdv11 = 1 := by
    rw [bbgSelectiveAdv, hgame false, hgame true]
    simp [Game.advantage, Game.succProbability]
  exact ⟨hadv, hadv ▸ bbgSelectiveAdv_le_lbdheAdvantage primePairing d11 3 (by decide) winAdv11⟩

/-- Tight `ℓ = 1` depth boundary for `bbgSelectiveAdv_le_lbdheAdvantage`: adversary targeting `[2]`
and querying non-prefix `[5]`. -/
private noncomputable def winAdv11Depth1 : BBGSelectiveAdversary primePairing d11 1 where
  TargetState := Unit
  GuessState := BBGMPK primePairing d11 1
  target := pure ([2], ())
  choose _ mpk := do
    let _ ← ProbOracleComp.query ([5] : List (ZMod 11))
    return ⟨(1 : ZMod 11), (2 : ZMod 11), mpk⟩
  guess mpk ct := pure (decide (ct.c₂ - ct.c₀ * mpk.T = (2 : ZMod 11)))

example :
    bbgSelectiveAdv primePairing d11 1 winAdv11Depth1 = 1 ∧
      1 ≤ lbdheAdvantage primePairing d11 1
          (bbgSimDistinguisher primePairing d11 1 (by decide) winAdv11Depth1 false) +
        lbdheAdvantage primePairing d11 1
          (bbgSimDistinguisher primePairing d11 1 (by decide) winAdv11Depth1 true) := by
  have hgame (b : Bool) : bbgSelectiveGame primePairing d11 1 winAdv11Depth1 b = PMF.pure b := by
    have hvalidT : bbgValidIDBool (q := 11) 1 [2] = true := by decide
    simp only [bbgSelectiveGame, bbgSelectiveExperiment, winAdv11Depth1, hvalidT, ↓reduceIte,
      bbgTypedHIBE, ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
      ProbOracleComp.runState_pure, pmf_norm, StateT.run_bind, StateT.run_pure]
    have hdec (α β δ : ZMod 11) (h : Fin 1 → ZMod 11) (s : ZMod 11) :
        let msk : BBGMSK primePairing d11 1 := ⟨α, β, δ, h⟩
        decide ((bbgCiphertext primePairing (bbgMPKOf primePairing msk) [2] s
            (if b then (2 : ZMod 11) else 1)).c₂ -
          (bbgCiphertext primePairing (bbgMPKOf primePairing msk) [2] s
            (if b then (2 : ZMod 11) else 1)).c₀ *
            (bbgMPKOf primePairing msk).T = 2) = b := by
      intro msk
      simp only [bbgCiphertext, bbgMPKOf, primePairing, primeFields, PrimeOrderGroupFamily.self,
        smul_eq_mul, mul_one, add_sub_cancel_left]
      cases b <;> decide
    simp only [hdec, PMF.bind_const]
  have hadv : bbgSelectiveAdv primePairing d11 1 winAdv11Depth1 = 1 := by
    rw [bbgSelectiveAdv, hgame false, hgame true]
    simp [Game.advantage, Game.succProbability]
  exact ⟨hadv,
    hadv ▸ bbgSelectiveAdv_le_lbdheAdvantage primePairing d11 1 (by decide) winAdv11Depth1⟩

end CslibFrontierTests.Crypto.BBGHIBE
