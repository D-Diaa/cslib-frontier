/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.ABY.Basic
public import CslibFrontier.Crypto.Protocols.MPC.ABY.OTConversions
public import CslibFrontier.Crypto.Protocols.MPC.ABY.GarbledAdder

/-!
# ABY: Mixed-protocol two-party share conversions (`A ↔ B ↔ Y`)

Barrel module for the ABY two-party mixed-protocol share-conversion suite of Demmler, Schneider,
and Zohner [DemmlerSchneiderZohner2015] (NDSS 2015, Sections III–IV, pp. 5–8):

* **`CslibFrontier.Crypto.Protocols.MPC.ABY.Basic`**: `bitsEquivZMod` (`BitString k ≃ ZMod (2^k)`),
  the Kolesnikov–Schneider 1-AND-gate `k`-bit ripple-carry adder (`rippleAdd`), the three ABY
  two-party sharing structures (`AShare`, `BShare`, `YGarblerShare`, `YShare`), colour-bit
  decoding via `Cslib.Crypto.Garbling.decode`, and active-label uniformity (`activeLabels_uniform`).
* **`CslibFrontier.Crypto.Protocols.MPC.ABY.OTConversions`**:
  - Zero-communication `Y2B` (§IV-A, p. 7) in `noOracleWorld`, bridged to
    `Cslib.Crypto.Garbling.PointPermute.decodeWord` (`y2b_decodeWord_eq`, `y2bProtocol_correct`,
    `perfectSemiHonestPrivate_y2b`, `y2b_share_uniform`).
  - OT-based `B2Y` (§IV-B, p. 7) in `batchOTWorld k (L × Bool)` (`b2y_correct`,
    `b2yProtocol_correct`, `perfectSemiHonestPrivate_b2y`).
  - OT-based `B2A` (§IV-E, p. 7) in `batchOTWorld k (ZMod (2 ^ k))` (`b2aBit_correct`,
    `b2a_correct`, `b2aProtocol_correct`, `perfectSemiHonestPrivate_b2a` for every `k : ℕ`), plus
    ABY's preferred `y2aViaB2A = b2a ∘ y2b` (§IV-F, p. 8).
* **`CslibFrontier.Crypto.Protocols.MPC.ABY.GarbledAdder`**:
  - Ideal `k`-bit ripple-carry adder hybrid (`garbledAdderSpec`, `garbledAdderWorld`).
  - `A2Y` (§IV-C, p. 7), `A2B = Y2B ∘ A2Y` (§IV-D, p. 7), and sign-flipped garbled-adder `Y2A`
    (§IV-F, p. 8) with exact correctness and `PerfectSemiHonestPrivate`.
  - Round-trip compositions across all three sharing domains (`roundtrip_A_Y_B_A`,
    `roundtrip_B_A_Y_B`, `roundtrip_A_Y_A`, `roundtrip_B_Y_B`, `protocol_roundtrip_A_Y_B_A`).

## Scope and modeling simplifications

* **Semi-honest hybrid-model privacy:** every protocol proves exact joint view-and-output
  `PerfectSemiHonestPrivate` against all static coalitions `I : Finset (Fin 2)` in the ideal
  `noOracleWorld`, `batchOTWorld`, or `garbledAdderWorld` hybrid model with unrestricted
  `ProbComp` simulators. No computational OT-extension instantiation, C-OT bit truncation (§IV-E),
  PPT simulator certification, or malicious security is formalized.
* **Garbled adder hybrid:** `a2yProtocol` and `y2aProtocol` treat the `k`-bit ripple-carry adder
  as the ideal oracle `garbledAdderWorld` rather than instantiating it with a computational Yao
  garbled-circuit protocol (`CslibFrontier.Crypto.Protocols.MPC.Yao`).
* **Yao wire keys:** `YGarblerShare` uses independent per-wire keys `(key j false, key j true)`
  with point-and-permute colour bits (as noted in [DemmlerSchneiderZohner2015] §III-C1, p. 6,
  matching `Cslib.Crypto.Garbling`), rather than free-XOR correlated offsets `k_1 = k_0 ⊕ R`.

## References

* [D. Demmler, T. Schneider, and M. Zohner, *ABY – A Framework for Efficient Mixed-Protocol
  Secure Two-Party Computation*][DemmlerSchneiderZohner2015], NDSS 2015, Sections III–IV (pp. 5–8).
* [V. Kolesnikov and T. Schneider, *Improved Garbled Circuit: Free XOR Gates and
  Applications*][KolesnikovSchneider2008], ICALP 2008.
* [D. Beaver, S. Micali, and P. Rogaway, *The Round Complexity of Secure
  Protocols*][BeaverMicaliRogaway1990], STOC 1990.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.2.2.1 (Definition 7.2.1, pp. 620–622) and Section 7.3.2 (Eq. 7.20, p. 640).
-/
