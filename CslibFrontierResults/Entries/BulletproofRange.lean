/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.BulletproofRange

/-!
# Collected results: Bulletproofs range proofs (completeness and perfect special HVZK)
-/

register_result "bulletproofs-range-proof" where
  title := "Bulletproofs range proof with the inner-product argument: perfect completeness and \
    perfect special honest-verifier zero knowledge"
  topic := "cryptography"
  sources := [
    { paper := BunzBootleBonehPoelstraWuilleMaxwell2018,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.Protocols.BulletproofRange.verifies_prove,
    Cslib.Crypto.Protocols.BulletproofRange.realPMF_eq_simPMF
  ]
  corollaries := [
    Cslib.Crypto.PrimeOrderGroupFamily.realPMF_eq_simPMF_pedersenCommit
  ]
  review := .recorded
  scope := "Interactive public-coin range proof for a Pedersen commitment V = v • g + γ • h to a \
    value v < 2 ^ n with n = 2 ^ k bits, over any field F and F-module G, with the verifier's \
    challenges (y, z, x, the scaling challenge w, and k halving challenges) given as data and \
    the vectors l(x), r(x) proved by the k-round inner-product argument of \
    Cslib.Crypto.Protocols.BulletproofIPA. Completeness holds for every value below 2 ^ n, \
    blinding, prover coins, and challenges. Perfect special honest-verifier zero knowledge is an \
    exact PMF equality between honest proofs under uniform prover coins and the simulator's \
    output on V and the challenges, assuming c ↦ c • h is a bijection F ≃ G (discharged for \
    h ≠ 0 in a PrimeOrderGroupFamily). Knowledge soundness (computational witness-extended \
    emulation under the discrete-logarithm assumption) is not registered and is tracked in \
    #13446: the library proves only the algebraic extraction step from a given transcript tree \
    (Tree.extractIPA). The \
    Fiat–Shamir transform and running time are not formalized. Primary-source locators are \
    unverified: the IEEE text is paywalled and the IACR ePrint PDF was behind an anti-bot \
    challenge."
