/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BGV.Basic
public import CslibFrontier.Crypto.Computational.RLWE.BGV.Leveled
public import CslibFrontier.Crypto.Computational.RLWE.BGV.ModSwitch
public import CslibFrontier.Crypto.Computational.RLWE.BGV.Security

/-!
# BGV Leveled Ring-LWE Fully Homomorphic Encryption

Hub module for the Ring-LWE Brakerski–Gentry–Vaikuntanathan (BGV) leveled FHE scheme over
`R_q = ℤ_q[X] / (X^d + 1)`, stacked on `CslibFrontier.Crypto.Computational.RLWE.KeySwitch`:

* `CslibFrontier.Crypto.Computational.RLWE.BGV.Basic`: centered lift `centerLiftPoly`, symmetric
  LSB encryption/decryption (`encrypt`, `decrypt`, `decrypt_correct`, `decrypt_encrypt`),
  `t`-scaled key-switching keys (`IsBGVKSK`), homomorphic addition (`add`), quadratic tensor
  multiplication and base-`2^b` relinearization (`QuadCiphertext`, `tensorMul`, `relin`, `mul`),
  and Galois automorphism key-switching correctness (`automorphKeySwitch_correct`), all with sharp
  `2^b - 1` digit bounds.
* `CslibFrontier.Crypto.Computational.RLWE.BGV.ModSwitch`: pure-integer congruent rounding
  (`roundCongruent`) and parity-preserving BGV modulus switching (`modSwitch`) under
  `q' ≡ q [MOD t]` with sharp noise shrinkage `(q' / q) * ‖v‖_∞ + (t / 2) * (1 + d * B_s)`.
* `CslibFrontier.Crypto.Computational.RLWE.BGV.Leveled`: `L`-level modulus-chain parameters
  (`LeveledParams`), level-indexed circuits (`Circuit`), recursive noise tracking
  (`Circuit.noiseBound`), and end-to-end leveled decryption correctness (`leveled_correct`).
* `CslibFrontier.Crypto.Computational.RLWE.BGV.Security`: `Nat.Coprime t q` scaling bijection
  reducing concrete and asymptotic symmetric IND-CPA to rank-1 `DecisionModuleLWEWith` /
  `DecisionModuleLWE`, four-hop concrete bound with evaluation keys, and explicit single-key
  circular security (`CircularSecure`, novel to this library, implying rank-1
  `DecisionModuleLWEWith`).

## Scope

Correctness and leveled evaluation track deterministic worst-case `ℓ_∞` bounds on fresh errors,
KSK errors, and the shared integer secret `s_int` (rather than high-probability bounds for sampled
discrete Gaussian/ternary noise or multi-key switching between distinct per-level secrets).
Ciphertext-only IND-CPA reduces to rank-1 `DecisionModuleLWEWith` / `DecisionModuleLWE`, while
joint security with single-key relinearization and automorphism keys rests on the explicit
`CircularSecure` assumption (novel to this library). No primary-source internal theorem/section
locators or `register_result` entries are claimed.

## References

Background references for Ring-LWE BGV leveled FHE (primary PDFs were not locally inspected for
internal theorem/section locators):

* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ITCS 2012 / ACM TOCT 2014.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], EUROCRYPT 2012.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
-/
