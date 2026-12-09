/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.PKE.NaorYung.Word

/-!
# Collected results: Naor–Yung transform (IND-CCA1 and malleable-NIZK separation)
-/

register_result "naor-yung-cca1" where
  title := "Double encryption with adaptive single-theorem NIZK is IND-CCA1 secure"
  topic := "cryptography"
  sources := [
    { paper := NaorYung1990,
      theorem := "Theorem 4.1",
      locator := "STOC '90, pp. 427–437; author manuscript §3.3, p. 12 and §4, pp. 12–16" },
    { paper := Sahai1999,
      theorem := "Theorem 4.1 (adaptive NIZK base)",
      locator := "FOCS '99, pp. 543–553; MIT author PDF §2, p. 2 and §4, pp. 7–9" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.NaorYung.word_indcca1On,
    Cslib.Crypto.Protocols.NaorYung.word_correct
  ]
  corollaries := [
    Cslib.Crypto.Protocols.NaorYung.cca1On_advantage_le
  ]
  scope := "For every efficient word-level explicit-coin encryption family P : WordPKE that is \
    IND-CPA secure and perfectly correct on generated keys, messages of length P.msgLen n, and \
    coins of length P.coinLen n, and every efficient word-level NIZK family N : WordCRSNIZK that \
    is zero knowledge (WordCRSNIZK.IsZK) and adaptively sound (WordCRSNIZK.IsSound) for the \
    equal-plaintext relation wordRel P, the word-level Naor–Yung scheme (wordKeyGen, wordEncrypt, \
    wordDecrypt) is INDCCA1On for challenge pairs satisfying P.IsMessagePair under both component \
    public keys (wordValid P.IsMessagePair). The underlying six-hop per-instance advantage bound \
    (cca1On_advantage_le) proves the concrete sum of two zkAdvantage terms, two cpaExperiment \
    terms, and 2 * (crsAdvantage + soundnessExperiment) with no factor in the number of decryption \
    queries. Deviations from Naor–Yung 1990 Theorem 4.1: multi-bit encryption via WordPKE (as in \
    Sahai 1999 Section 4) rather than bit-by-bit encryption; adaptive single-theorem NIZK with \
    statement-independent simSetup against uniform strict PPT adversaries rather than non-adaptive \
    certifying NIZK; uniform strict PPT adversaries throughout; and reference-string \
    indistinguishability derived via IsZK.isCRSIndist by encrypting all-zero messages of length \
    P.msgLen n."

register_result "naor-yung-malleable-nizk-separation" where
  title := "Zero-knowledge and sound NIZK yields IND-CCA1 but not IND-CCA2 Naor–Yung"
  topic := "cryptography"
  sources := [
    { paper := Sahai1999,
      theorem := "Section 1, Footnote 3",
      locator := "FOCS '99, pp. 543–553; MIT author PDF §1 fn. 3, p. 2" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.NaorYung.malleable_not_indcca2On
  ]
  scope := "For every efficient P : WordPKE with 1 <= P.msgLen n and perfectly correct on \
    messages of length P.msgLen n and coins of length P.coinLen n, and every efficient, complete, \
    zero-knowledge, and adaptively sound N : WordCRSNIZK for wordRel P, wrapping N in \
    padBitNIZK N (prepending false to every proof and ignoring the leading bit when verifying) \
    preserves WordCRSNIZK efficiency, zero knowledge, and adaptive soundness—hence \
    word_indcca1On still holds—while flipping the dummy proof bit of the challenge ciphertext \
    produces a distinct valid ciphertext of the same message that violates INDCCA2On in one \
    post-challenge decryption query."
