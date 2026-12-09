/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.DualKeyEqualPlaintexts

/-!
# Checked witnesses for the two-key equal-plaintexts Sigma protocol

A concrete instance over `ZMod 5` (`g = 1`, keys `u₀ = 2`, `u₁ = 3`, message `m = 4`, coins
`r₀ = 1`, `r₁ = 2`) satisfying the relation, decrypting to `m` under both secret keys, and passing
the verifier on every challenge; and a negative instance where the two ciphertexts encrypt
different messages, so no witness exists.
-/

public section

namespace CslibFrontierTests.Crypto.SigmaDualKeyEqualPlaintexts

open Cslib.Crypto.Protocols.SigmaProtocol

/-- Positive witness over `ZMod 5`: the relation holds, both ciphertexts decrypt to `m = 4`
under the secret keys `2` and `3`, and every honest transcript is accepted. -/
theorem witness_zmod5 :
    let g : ZMod 5 := 1
    let u₀ : ZMod 5 := 2
    let u₁ : ZMod 5 := 3
    let m : ZMod 5 := 4
    let r₀ : ZMod 5 := 1
    let r₁ : ZMod 5 := 2
    let ct₀ : ZMod 5 × ZMod 5 := (r₀ • g, r₀ • u₀ + m)
    let ct₁ : ZMod 5 × ZMod 5 := (r₁ • g, r₁ • u₁ + m)
    let P := dualKeyEqualPlaintexts (Function.Embedding.refl (ZMod 5)) g
    g ≠ 0 ∧ dualKeyEqualPlaintextsRel g (r₀, r₁) (u₀, u₁, ct₀, ct₁) ∧
      ct₀.2 - (2 : ZMod 5) • ct₀.1 = m ∧ ct₁.2 - (3 : ZMod 5) • ct₁.1 = m ∧
      (∀ c : ZMod 5, ∀ tz ∈ (P.transcript (r₀, r₁) (u₀, u₁, ct₀, ct₁) c).support,
        P.Accepts (u₀, u₁, ct₀, ct₁) tz.1 c tz.2) := by
  have hrel : dualKeyEqualPlaintextsRel (1 : ZMod 5) (1, 2)
      (2, 3, ((1 : ZMod 5) • 1, (1 : ZMod 5) • 2 + 4),
        ((2 : ZMod 5) • 1, (2 : ZMod 5) • 3 + 4)) := ⟨rfl, rfl, by decide⟩
  exact ⟨by decide, hrel, by decide, by decide,
    fun c tz htz => dualKeyEqualPlaintexts_complete _ _ hrel c tz htz⟩

/-- Negative witness over `ZMod 5`: encryptions of different messages (`4` under key `2`, `0`
under key `3`) have no witness. -/
theorem no_witness_of_different_messages :
    ¬ ∃ r₀ r₁ : ZMod 5, dualKeyEqualPlaintextsRel (1 : ZMod 5) (r₀, r₁)
      (2, 3, ((1 : ZMod 5), (1 : ZMod 5) * 2 + 4), ((2 : ZMod 5), (2 : ZMod 5) * 3 + 0)) := by
  rintro ⟨r₀, r₁, h0, h1, hdiff⟩
  simp only [smul_eq_mul, mul_one] at h0 h1
  subst h0
  subst h1
  revert hdiff
  decide

end CslibFrontierTests.Crypto.SigmaDualKeyEqualPlaintexts
