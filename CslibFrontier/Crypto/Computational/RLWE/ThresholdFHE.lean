/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Decrypt
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Simulation
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Smudging

/-!
# Threshold Ring-LWE FHE and Polynomial Noise Smudging

Hub module re-exporting 1-round threshold decryption and unconditional statistical noise smudging
for Ring-LWE BFV and BGV ciphertexts over `Negacyclic (ZMod q) d`:

* `CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Smudging`: 1D integer smudging
  (`intUniformPMF`, `intUniform_shift_closeTo`, `intUniform_shift_tvDist_le`,
  `intUniform_shift_dist_le`) and `d`-dimensional polynomial noise smudging (`polyUniformPMF`,
  `polySmudging_closeTo`, `polySmudging_sub_closeTo`, `polySmudging_dist_le`,
  `polySmudging_castPoly_dist_le`) with statistical distance `≤ (d * B_e : ℝ) / (2 * B_sm + 1)`.
* `CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Decrypt`: 1-round threshold BFV and BGV
  partial decryption and combination for additive `n`-of-`n` secret sharing
  (`bfv_decrypt_correct`, `bfv_decrypt_correct_of_dvd`, `bgv_decrypt_correct`) and arbitrary
  monotone access structures via `replicatedAccessScheme` (`replicatedOwner`,
  `replicatedEffectiveShare`, `bfv_replicated_decrypt_correct`,
  `bgv_replicated_decrypt_correct`).
* `CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Simulation`: unconditional statistical
  simulation of 1-round partial-decryption transcripts for both additive `n`-of-`n` sharing
  (`partialDecrypt_sim_dist_le`, `bfv_partialDecrypt_sim_dist_le`,
  `bgv_partialDecrypt_sim_dist_le`) and general monotone access structures via
  `replicatedAccessScheme` (`replicated_partialDecrypt_sim_dist_le`,
  `bfv_replicated_partialDecrypt_sim_dist_le`, `bgv_replicated_partialDecrypt_sim_dist_le`).

## Scope

All theorems in this subtree are self-contained statistical-distance and deterministic decryption
statements over `Negacyclic (ZMod q) d` (zero computational assumptions). They cover 1-round
static passive partial decryption of a single ciphertext with bounded phase noise; distributed
key generation and adaptive/multi-ciphertext composition are outside scope. Primary paper PDFs
were not locally inspected for internal theorem or section locators, and no
`CslibFrontierResults/` entries are claimed.

## References

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], EUROCRYPT 2012.
* [D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai,
  *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], CRYPTO 2018.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ITCS 2012 / ACM TOCT 2014.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144.
* [M. Ito, A. Saito, and T. Nishizeki, *Multiple Assignment Scheme for Sharing
  Secret*][ItoSaitoNishizeki1993], Journal of Cryptology 1993.
-/
