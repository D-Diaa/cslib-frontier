/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.Threshold.LindellECDSA
import Mathlib.Tactic.NormNum

/-!
# Tests for Lindell '17 Two-Party ECDSA Building Blocks

Concrete executable and theorem-level non-vacuity witnesses and negative boundary tests for
`Cslib.Crypto.Protocols.Threshold.LindellECDSA`:

* **Concrete non-vacuity witness (`q = 7`, `N = 29 * 41 = 1189`, `B_ρ = 140`, `G = ZMod 7`)**:
  instantiates `lindell2PSign_correct`, `lindell_party1_session_view_stat_sim_le` (`≤ 1 / 20`),
  `lindell_modulus_sizing_bound` (`σ = 4`), `lindell_mta_mod_q_eq_sharedMul_target`, and
  `lindell_malformed_c3_verify_eq_decide` separating `x₁_lo = 2 < 4` (`true`) from
  `x₁_hi = 5 ≥ 4` (`false`).
* **Negative boundaries**:
  - Violating the no-wraparound guard `B_ρ * q + q ^ 2 ≤ N` (`B_ρ = 200` with `ρ = 180`) causes
    wraparound modulo `1189` so `lindell2PSign` disagrees with `ecdsaSign` and fails `ecdsaVerify`.
  - Degenerate zero-coordinate signatures `(0, s)` and `(r, 0)` are rejected by `ecdsaVerify`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.ThresholdLindellECDSA

open Cslib Cslib.Crypto Cslib.Crypto.Paillier Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.Threshold Cslib.Probability
open scoped Cslib.Probability.PMF

private theorem prime_7 : Nat.Prime 7 := by decide
private theorem prime_29 : Nat.Prime 29 := by decide
private theorem prime_41 : Nat.Prime 41 := by decide

private theorem totient_1189 : (1189 : ℕ).totient = 1120 := by
  have h : (1189 : ℕ) = 29 * 41 := by norm_num
  rw [h, Nat.totient_mul ((Nat.coprime_primes prime_29 prime_41).mpr (by decide)),
    Nat.totient_prime prime_29, Nat.totient_prime prime_41]

private theorem coprime_1189_totient : (1189 : ℕ).Coprime (1189 : ℕ).totient := by
  rw [totient_1189]
  decide

section Concrete

local instance : Fact (Nat.Prime 7) := ⟨prime_7⟩

private theorem ecdsaSign_snd_ne_zero_zmod7 (x k : (ZMod 7)ˣ) (m' : ZMod 7)
    (hnum : m' + (k : ZMod 7) * (x : ZMod 7) ≠ 0) :
    (ecdsaSign (1 : ZMod 7) id x k m').2 ≠ 0 := by
  intro h0
  have hmul : (k : ZMod 7) * (ecdsaSign (1 : ZMod 7) id x k m').2 = 0 := by
    rw [h0, mul_zero]
  rw [ecdsaSign] at hmul
  dsimp only [id_eq, smul_eq_mul] at hmul
  rw [mul_one, mul_inv_cancel_left₀ (Units.ne_zero k)] at hmul
  exact hnum hmul

/-- Concrete non-vacuity witness at `q = 7`, `N = 29 * 41 = 1189`, `B_ρ = 140` over `G = ZMod 7`
(`g = 1`, `rx = id`), certifying correctness, full-session Corrupt-Party-1 statistical simulation
(`≤ 1 / 20`), modulus sizing (`σ = 4`), and active 1-bit selective-failure separation at `τ = 4`. -/
theorem witness_lindell_q7_N1189 :
    let x₁_lo : (ZMod 7)ˣ := Units.mk0 (2 : ZMod 7) (by decide)
    let x₁_hi : (ZMod 7)ˣ := Units.mk0 (5 : ZMod 7) (by decide)
    let x₂ : (ZMod 7)ˣ := Units.mk0 (3 : ZMod 7) (by decide)
    let k₁ : (ZMod 7)ˣ := Units.mk0 (2 : ZMod 7) (by decide)
    let k₂ : (ZMod 7)ˣ := Units.mk0 (3 : ZMod 7) (by decide)
    let c_key_lo : (ZMod (1189 ^ 2))ˣ :=
      oneAddPowHom 1189 (.ofAdd ((x₁_lo : ZMod 7).val : ZMod 1189)) * powSelfHom 1189 1
    let c_key_hi : (ZMod (1189 ^ 2))ˣ :=
      oneAddPowHom 1189 (.ofAdd ((x₁_hi : ZMod 7).val : ZMod 1189)) * powSelfHom 1189 1
    let r : ZMod 7 := id (((k₁ * k₂ : (ZMod 7)ˣ) : ZMod 7) • (1 : ZMod 7))
    (ecdsaVerify (1 : ZMod 7) id (lindellJointPublicKey (1 : ZMod 7) x₁_lo x₂) 2
      (lindell2PSign 1189 (B_ρ := 140) (1 : ZMod 7) id c_key_lo x₂ k₁ k₂ 2
        ⟨50, by omega⟩ 1) = true) ∧
    (dist (lindellParty1RealView 1189 140 (1 : ZMod 7) id c_key_lo x₁_lo k₁ 2)
      (lindellParty1SimView 1189 140 (1 : ZMod 7) id x₁_lo k₁ 2) ≤ (1 : ℝ) / 20) ∧
    (7 ^ 2 * 2 ^ 4 + 7 ^ 2 ≤ 1189) ∧
    (ecdsaVerify (1 : ZMod 7) id (lindellJointPublicKey (1 : ZMod 7) x₁_lo x₂) 2
      (r, lindellParty1Finish 1189 7 (1189 : ℕ).totient k₁
        (lindellMaliciousC3 1189 7 c_key_lo
          (lindellMtilde k₂ 2) (lindellVtilde k₂ x₂ r) 4 1)) = true) ∧
    (ecdsaVerify (1 : ZMod 7) id (lindellJointPublicKey (1 : ZMod 7) x₁_hi x₂) 2
      (r, lindellParty1Finish 1189 7 (1189 : ℕ).totient k₁
        (lindellMaliciousC3 1189 7 c_key_hi
          (lindellMtilde k₂ 2) (lindellVtilde k₂ x₂ r) 4 1)) = false) := by
  intro x₁_lo x₁_hi x₂ k₁ k₂ c_key_lo c_key_hi r
  have hc_lo : c_key_lo ∈
      (ProbComp.eval (paillierEncrypt 1189 ((x₁_lo : ZMod 7).val : ZMod 1189))).support :=
    mem_support_paillierEncrypt.2 ⟨1, rfl⟩
  have hc_hi : c_key_hi ∈
      (ProbComp.eval (paillierEncrypt 1189 ((x₁_hi : ZMod 7).val : ZMod 1189))).support :=
    mem_support_paillierEncrypt.2 ⟨1, rfl⟩
  have hguard : 140 * 7 + 7 ^ 2 ≤ 1189 := by norm_num
  have hcop : (1189 : ℕ).Coprime (1189 : ℕ).totient := coprime_1189_totient
  have hndvd : ¬ (7 : ℕ) ∣ 1189 := by decide
  have hinj : Function.Injective fun a : ZMod 7 => id (a • (1 : ZMod 7)) := by
    intro a b hab; simpa only [id_eq, smul_eq_mul, mul_one] using hab
  have hsig_eq := lindell2PSign_eq_ecdsaSign (B_ρ := 140) hcop hguard
    (1 : ZMod 7) id hc_lo x₂ k₁ k₂ 2 ⟨50, by omega⟩ 1
  have hr_ne : (ecdsaSign (1 : ZMod 7) id (x₁_lo * x₂) (k₁ * k₂) 2).1 ≠ 0 := by decide
  have hs_lo_ne := ecdsaSign_snd_ne_zero_zmod7 (x₁_lo * x₂) (k₁ * k₂) 2 (by decide)
  have hs_hi_ne := ecdsaSign_snd_ne_zero_zmod7 (x₁_hi * x₂) (k₁ * k₂) 2 (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact lindell2PSign_correct hcop hguard (1 : ZMod 7) id hc_lo x₂ k₁ k₂ 2 ⟨50, by omega⟩ 1
      (hsig_eq ▸ hr_ne) (hsig_eq ▸ hs_lo_ne)
  · exact (lindell_party1_session_view_stat_sim_le 1189 140 (1 : ZMod 7) id hc_lo k₁ 2).trans_eq
      (by norm_num)
  · exact @lindell_modulus_sizing_bound 7 1189 140 4 ⟨by norm_num⟩ hguard (by norm_num)
  · exact (lindell_malformed_c3_verify_eq_decide hcop hndvd (by norm_num) (by decide) (by decide)
      (1 : ZMod 7) id hinj hc_lo x₂ k₁ k₂ 2 1 hr_ne hs_lo_ne).trans (by decide)
  · exact (lindell_malformed_c3_verify_eq_decide hcop hndvd (by norm_num) (by decide) (by decide)
      (1 : ZMod 7) id hinj hc_hi x₂ k₁ k₂ 2 1 hr_ne hs_hi_ne).trans (by decide)

/-- Non-vacuity of `lindell_mta_mod_q_eq_sharedMul_target` at `q = 7`: the unblinded MtA
plaintext `(ρ * 7 + m̃ + ṽ * x₁ : ℕ)` reduced modulo `7` agrees with `sharedMulFunctionality 2`. -/
theorem witness_lindell_mta_sharedMul_q7 :
    let x₁ : (ZMod 7)ˣ := Units.mk0 (2 : ZMod 7) (by decide)
    let x₂ : (ZMod 7)ˣ := Units.mk0 (3 : ZMod 7) (by decide)
    let k₂ : (ZMod 7)ˣ := Units.mk0 (3 : ZMod 7) (by decide)
    let inps : Fin 2 → ZMod 7 × ZMod 7 :=
      Fin.cases ((x₁ : ZMod 7), 0) (fun _ => (0, (k₂ : ZMod 7)⁻¹ * 6 * (x₂ : ZMod 7)))
    ∃ y ∈ (ProbComp.eval (sharedMulFunctionality 2 inps)).support,
      ((50 * 7 + lindellMtilde k₂ 2 + lindellVtilde k₂ x₂ 6 * (x₁ : ZMod 7).val : ℕ) : ZMod 7) =
        (k₂ : ZMod 7)⁻¹ * 2 + (y 0 + y 1) := by
  intro x₁ x₂ k₂ inps
  obtain ⟨y, hy⟩ := (ProbComp.eval (sharedMulFunctionality 2 inps)).support_nonempty
  exact ⟨y, hy, lindell_mta_mod_q_eq_sharedMul_target x₁ x₂ k₂ 6 2 50 y hy⟩

/-- **Negative boundary (guard violation causes wraparound corruption)**: setting `B_ρ = 200` at
`q = 7`, `N = 1189` violates `B_ρ * q + q ^ 2 ≤ N` (`200 * 7 + 49 = 1449 > 1189`), and at `ρ = 180`
the plaintext `180 * 7 + m̃ + ṽ * x₁ ≥ 1260` wraps around modulo `1189`, causing `lindell2PSign`
to differ from `ecdsaSign` and fail `ecdsaVerify`. -/
theorem boundary_guard_violation_corrupts_sig :
    let x₁ : (ZMod 7)ˣ := Units.mk0 (2 : ZMod 7) (by decide)
    let x₂ : (ZMod 7)ˣ := Units.mk0 (3 : ZMod 7) (by decide)
    let k₁ : (ZMod 7)ˣ := Units.mk0 (2 : ZMod 7) (by decide)
    let k₂ : (ZMod 7)ˣ := Units.mk0 (3 : ZMod 7) (by decide)
    let c_key : (ZMod (1189 ^ 2))ˣ :=
      oneAddPowHom 1189 (.ofAdd ((x₁ : ZMod 7).val : ZMod 1189)) * powSelfHom 1189 1
    let sig_mal := lindell2PSign 1189 (B_ρ := 200) (1 : ZMod 7) id c_key x₂ k₁ k₂ 2
      ⟨180, by omega⟩ 1
    sig_mal ≠ ecdsaSign (1 : ZMod 7) id (x₁ * x₂) (k₁ * k₂) 2 ∧
      ecdsaVerify (1 : ZMod 7) id (lindellJointPublicKey (1 : ZMod 7) x₁ x₂) 2 sig_mal = false := by
  intro x₁ x₂ k₁ k₂ c_key sig_mal
  have hc : c_key ∈
      (ProbComp.eval (paillierEncrypt 1189 ((x₁ : ZMod 7).val : ZMod 1189))).support :=
    mem_support_paillierEncrypt.2 ⟨1, rfl⟩
  have hdec : paillierDecrypt 1189 (1189 : ℕ).totient
      (lindellParty2Msg 1189 7 200 c_key x₂ k₂
        (id (((k₁ * k₂ : (ZMod 7)ˣ) : ZMod 7) • (1 : ZMod 7))) 2 ⟨180, by omega⟩ 1) =
      ((180 * 7 + lindellMtilde k₂ 2 +
        lindellVtilde k₂ x₂ (id (((k₁ * k₂ : (ZMod 7)ˣ) : ZMod 7) • (1 : ZMod 7))) *
          (x₁ : ZMod 7).val : ℕ) : ZMod 1189) :=
    paillierDecrypt_lindellEvalC3 coprime_1189_totient 7 (x₁ : ZMod 7).val _ _ 180 hc 1
  have hk2_inv : ((k₂ : ZMod 7)⁻¹) = 5 := inv_eq_of_mul_eq_one_right (by decide)
  have hk1_inv : ((k₁ : ZMod 7)⁻¹) = 4 := inv_eq_of_mul_eq_one_right (by decide)
  have hs_val : sig_mal.2 = 1 := by
    change lindellParty1Finish 1189 7 (1189 : ℕ).totient k₁ _ = (1 : ZMod 7)
    unfold lindellParty1Finish
    rw [hdec, lindellMtilde, lindellVtilde, hk2_inv, hk1_inv]
    decide
  have hr_val : sig_mal.1 = 6 := by decide
  constructor
  · intro heq
    have hmul := congrArg (fun p : ZMod 7 × ZMod 7 => ((k₁ * k₂ : (ZMod 7)ˣ) : ZMod 7) * p.2) heq
    rw [hs_val, ecdsaSign] at hmul
    dsimp only [id_eq, smul_eq_mul] at hmul
    rw [mul_one, mul_inv_cancel_left₀ (Units.ne_zero (k₁ * k₂))] at hmul
    revert hmul
    decide
  · rw [Bool.eq_false_iff, ne_eq, ecdsaVerify_eq_true_iff]
    rintro ⟨_, _, hrx⟩
    rw [ecdsaRecoverNoncePoint, lindellJointPublicKey, ecdsaPublicKey, hr_val, hs_val] at hrx
    simp only [inv_one, id_eq, smul_eq_mul] at hrx
    revert hrx
    decide

/-- **Negative boundary (degenerate zero coordinates fail verification)**: `ecdsaVerify` rejects
any pair with `r = 0` or `s = 0`. -/
theorem boundary_zero_sig_rejected :
    let Q : ZMod 7 := 6
    ecdsaVerify (1 : ZMod 7) id Q 2 (0, 1) = false ∧
      ecdsaVerify (1 : ZMod 7) id Q 2 (1, 0) = false := by
  decide

end Concrete

end CslibFrontierTests.ThresholdLindellECDSA
