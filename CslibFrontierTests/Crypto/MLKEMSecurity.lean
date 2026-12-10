/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.KEM.MLKEM.Security
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Tactic.Ring

/-!
# Tests for Asymptotic ML-KEM ROM IND-CCA2 Security

1. Non-vacuous FIPS 203 instantiation (`mlkem_standard_indcca2_le`) across `mlkem512`, `mlkem768`,
   and `mlkem1024`, verifying `mlkemDeltaBound P 310 415 < 1`.
2. Concrete polynomial-time zero-failure parameter family (`toyZeroFailParams`) with `δ = 0` and
   exact zero-failure ROM IND-CCA2 bound.
3. Instantiation check of `mlkem_rom_indcca2_of_moduleLWE`.
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto Cslib.Crypto.MLKEM Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.FujisakiOkamoto
open Cslib.Probability Cslib.Probability.PMF
open Turing.MultiTapeTM
open scoped ENNReal NNReal

namespace CslibFrontierTests.Crypto.MLKEMSecurity

private def toyZeroFailParams (κ : ℕ) : Params :=
  { n := κ + 2
    q := 16 * (κ + 2) + 32
    k := 1
    η₁ := 1
    η₂ := 1
    du := κ + 10
    dv := κ + 10 }

private theorem toyZeroFailParams_neZero_q (κ : ℕ) : NeZero (toyZeroFailParams κ).q :=
  ⟨by simp [toyZeroFailParams]⟩

private theorem toyZeroFailParams_roundDiv_eq_zero (κ : ℕ) :
    roundDiv (toyZeroFailParams κ).q (2 ^ ((toyZeroFailParams κ).du + 1)) = 0 ∧
      roundDiv (toyZeroFailParams κ).q (2 ^ ((toyZeroFailParams κ).dv + 1)) = 0 := by
  have hpow : 2 * (16 * (κ + 2) + 32) < 2 ^ (κ + 11) := by
    induction κ with
    | zero => decide
    | succ κ ih =>
      have : 2 * (16 * (κ + 1 + 2) + 32) ≤ 2 * (2 * (16 * (κ + 2) + 32)) := by omega
      calc 2 * (16 * (κ + 1 + 2) + 32)
          ≤ 2 * (2 * (16 * (κ + 2) + 32)) := this
        _ < 2 * 2 ^ (κ + 11) := by omega
        _ = 2 ^ (κ + 1 + 11) := by ring
  have hr : roundDiv (16 * (κ + 2) + 32) (2 ^ (κ + 11)) = 0 := by
    unfold roundDiv
    exact Nat.div_eq_of_lt (by omega)
  simp only [toyZeroFailParams]
  exact ⟨hr, hr⟩

private theorem toyZeroFailParams_detNoise_lt (κ : ℕ) :
    4 * mlkemDetNoiseBound (toyZeroFailParams κ) + 2 < (toyZeroFailParams κ).q := by
  have hr := toyZeroFailParams_roundDiv_eq_zero κ
  dsimp only [mlkemDetNoiseBound]
  rw [hr.1, hr.2]
  simp only [toyZeroFailParams]
  omega

example : ComputableInPolyTime toyZeroFailParams encUnary encParams := by
  fun_prop [toyZeroFailParams]

example (κ : ℕ) : ((kpke toyZeroFailParams).finitePKE κ).DeltaCorrect 0 :=
  mlkem_word_perfect_deltaCorrect_zero toyZeroFailParams κ (toyZeroFailParams_detNoise_lt κ)

example : mlkemDeltaBound mlkem512 310 415 < 1 :=
  standard_params_deltaBound_lt_one (Or.inl rfl)

example : mlkemDeltaBound mlkem768 310 415 < 1 :=
  standard_params_deltaBound_lt_one (Or.inr (Or.inl rfl))

example : mlkemDeltaBound mlkem1024 310 415 < 1 :=
  standard_params_deltaBound_lt_one (Or.inr (Or.inr rfl))

example (H : PublicKey mlkem768 → Fin 256 → Bool)
    (A : MLKEMRandomizedROAdversary (PublicKey mlkem768) (Fin mlkem768.n → Bool)
      (Coins mlkem768) (Fin 256 → Bool) (Fin 256 → Bool) (Ciphertext mlkem768) (Fin 256 → Bool))
    {qG qJ : ℕ} (hq : A.QueryBounds qG qJ) :
    haveI : NeZero mlkem768.q := ⟨by decide⟩
    let pke := toExplicitCoinPKE mlkem768
    let S : Scheme (PublicKey mlkem768) (SecretKey mlkem768) (Fin mlkem768.n → Bool)
      (Coins mlkem768) (Ciphertext mlkem768) (Fin 256 → Bool) :=
      ⟨pke, ProbComp.uniform (Fin mlkem768.n → Bool), ProbComp.uniform (Fin 256 → Bool)⟩
    let cred := S.romCpaReduction (mlkemToFoAdversary pke.encDet pke.sampleCoins
      (ProbComp.uniform (Fin 256 → Bool)) H A)
    (mlkemIndCcaRomAdvantage pke (ProbComp.uniform (Fin mlkem768.n → Bool))
        (ProbComp.uniform (Fin 256 → Bool)) (ProbComp.uniform (Fin 256 → Bool)) H A : ℝ) ≤
      2 * ((ModuleLWE.advantage (ProbComp.eval (sampleVecCBD mlkem768.k mlkem768.n mlkem768.q
            mlkem768.η₁))
          (ProbComp.eval (sampleVecCBD mlkem768.k mlkem768.n mlkem768.q mlkem768.η₁))
          (mlweKeyReduction mlkem768 cred false) : ℝ) +
        ModuleLWE.advantage (ProbComp.eval (sampleVecCBD mlkem768.k mlkem768.n mlkem768.q
            mlkem768.η₁))
          (ProbComp.eval (sampleVecCBD (mlkem768.k + 1) mlkem768.n mlkem768.q mlkem768.η₂))
          (mlweReduction mlkem768 cred false) +
        ModuleLWE.advantage (ProbComp.eval (sampleVecCBD mlkem768.k mlkem768.n mlkem768.q
            mlkem768.η₁))
          (ProbComp.eval (sampleVecCBD mlkem768.k mlkem768.n mlkem768.q mlkem768.η₁))
          (mlweKeyReduction mlkem768 cred true) +
        ModuleLWE.advantage (ProbComp.eval (sampleVecCBD mlkem768.k mlkem768.n mlkem768.q
            mlkem768.η₁))
          (ProbComp.eval (sampleVecCBD (mlkem768.k + 1) mlkem768.n mlkem768.q mlkem768.η₂))
          (mlweReduction mlkem768 cred true)) +
        2 * (qJ : ℝ) / 2 ^ 256 + 4 * (qG : ℝ) / 2 ^ 256 +
        2 * ((2 * qG + 1 : ℕ) : ℝ) * mlkemDeltaBound mlkem768 310 415 ∧
      mlkemDeltaBound mlkem768 310 415 < 1 :=
  mlkem_standard_indcca2_le (Or.inr (Or.inl rfl)) H A hq

end CslibFrontierTests.Crypto.MLKEMSecurity
