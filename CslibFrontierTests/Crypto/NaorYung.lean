/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.PKE.NaorYung.Word

/-!
# Concrete witnesses for the Naor–Yung transform

* A toy instance of `Cslib.Crypto.Protocols.NaorYung.scheme`: identity encryption of bits and a
  NIZK whose verifier checks that the two ciphertexts are equal. The scheme is correct, decrypts
  matching ciphertexts and rejects mismatched ones.
* The malleability of `Cslib.Crypto.Protocols.NaorYung.padBitNIZK`: flipping the dummy proof bit
  changes the ciphertext but not the verifier's decision.
-/

public section

namespace CslibFrontierTests.Crypto.NaorYung

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.NaorYung

/-- Identity encryption of bits, with trivial keys and coins. -/
@[expose] def idPKE : ExplicitCoinPKE Unit Unit Bool Unit Bool where
  keyGen := pure ((), ())
  sampleCoins := pure ()
  encDet _ m _ := m
  dec _ c := some c

/-- A NIZK with empty proofs whose verifier accepts exactly when the two ciphertexts are equal. -/
@[expose] def eqNIZK : CRSNIZK Unit Unit (Unit × Unit × Bool × Bool) (Bool × Unit × Unit) Unit where
  setup := pure ()
  prove _ _ _ := pure ()
  verify _ x _ := x.2.2.1 == x.2.2.2
  simSetup := pure ((), ())
  simProve _ _ _ := pure ()

/-- The toy Naor–Yung scheme is correct, decrypts a pair of equal ciphertexts, and rejects a pair
of different ciphertexts. -/
theorem witness_toy_scheme :
    (scheme idPKE eqNIZK).Correct ∧
      (scheme idPKE eqNIZK).decrypt ((), (), (), ()) (true, true, ()) = some true ∧
      (scheme idPKE eqNIZK).decrypt ((), (), (), ()) (true, false, ()) = none := by
  refine ⟨scheme_correct _ _ (fun _ _ _ _ => rfl) ?_, rfl, rfl⟩
  rintro _ _ ⟨_, _, c₀, c₁⟩ ⟨m, _, _⟩ ⟨h₀, h₁⟩ _ _
  simp [eqNIZK, idPKE, h₀, h₁]

/-- Flipping the dummy proof bit of `pack3 [false] [true] [false, true]` changes the ciphertext and
gives the proof `[true, true]`. -/
theorem witness_maulFlipProofBit :
    maulFlipProofBit (pack3 [false] [true] [false, true]) ≠ pack3 [false] [true] [false, true] ∧
      unpack3 (maulFlipProofBit (pack3 [false] [true] [false, true])) =
        ([false], [true], [true, true]) := by
  refine ⟨fun h => ?_, by simp [maulFlipProofBit]⟩
  have := congrArg (fun w => (unpack3 w).2.2) h
  simp [maulFlipProofBit] at this

/-- The verifier of `padBitNIZK N` gives the same decision on `false :: π` and `true :: π`, namely
the decision of `N` on `π`. -/
theorem witness_padBitNIZK_verify (N : WordCRSNIZK) (n : ℕ) (crs x π : List Bool) :
    (padBitNIZK N n).verify crs x (false :: π) = (N n).verify crs x π ∧
      (padBitNIZK N n).verify crs x (true :: π) = (N n).verify crs x π := by
  simp [padBitNIZK]

end CslibFrontierTests.Crypto.NaorYung
