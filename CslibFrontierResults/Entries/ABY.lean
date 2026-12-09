/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.MPC.ABY

/-!
# Collected results: ABY two-party share conversions (`A ↔ B ↔ Y`)
-/

register_result "aby-2pc-ot-conversions" where
  title := "ABY two-party Y2B, B2Y, and B2A share conversions with exact hybrid-model \
    semi-honest privacy"
  topic := "cryptography"
  sources := [
    { paper := DemmlerSchneiderZohner2015,
      theorem := "Sharing definitions and conversions Y2B, B2Y, B2A, and Y2A = B2A ∘ Y2B",
      locator := "NDSS 2015 PDF (DSZ15.pdf), Section III (pp. 5–6) and Sections IV-A, IV-B, \
        IV-E, IV-F (pp. 7–8)" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.MPC.ABY.perfectSemiHonestPrivate_y2b,
    Cslib.Crypto.Protocols.MPC.ABY.perfectSemiHonestPrivate_b2y,
    Cslib.Crypto.Protocols.MPC.ABY.perfectSemiHonestPrivate_b2a
  ]
  corollaries := [
    Cslib.Crypto.Protocols.MPC.ABY.y2b_decodeWord_eq,
    Cslib.Crypto.Protocols.MPC.ABY.b2a_correct,
    Cslib.Crypto.Protocols.MPC.ABY.y2aViaB2A_correct
  ]
  scope := "Formalizes two-party ABY Arithmetic (AShare over ZMod (2 ^ k)), Boolean (BShare over \
    BitString k), and point-and-permute Yao (YShare with independent per-wire keys and colour \
    bits) sharings together with zero-communication Y2B (bridged to PointPermute.decodeWord), \
    OT-based B2Y, OT-based B2A (for every k : Nat), and ABY's preferred Y2A = B2A ∘ Y2B. Each \
    interactive protocol proves output correctness and exact joint view-and-output \
    PerfectSemiHonestPrivate against every static coalition I : Finset (Fin 2) in noOracleWorld \
    (Y2B) or batchOTWorld (B2Y, B2A) with unrestricted ProbComp simulators. Simplifications \
    relative to Demmler–Schneider–Zohner (NDSS 2015, DSZ15.pdf, SHA-256 \
    59962676cbd6f50a4fb5b5b9cd6325e25a21abf3900e585c2cb433bbefb71455): (1) OT-based protocols use \
    ideal batchOTWorld without OT extension or C-OT bit truncation (§IV-E); (2) Yao shares use \
    independent per-wire keys (as allowed by §III-C1, p. 6, matching Cslib.Crypto.Garbling) \
    rather than free-XOR correlated keys; (3) in §IV-E (p. 7), b2aBitOffer implements s_{i,c} = \
    (b_0[i] ⊕ c)·2^i - r_i matching the receiver formula, correcting the swapped prose definitions \
    of s_{i,0} and s_{i,1}. No PPT simulator certificates or malicious security are formalized."

register_result "aby-2pc-garbled-adder-conversions" where
  title := "ABY two-party garbled-adder A2Y, A2B, and Y2A conversions and round-trip compositions"
  topic := "cryptography"
  sources := [
    { paper := DemmlerSchneiderZohner2015,
      theorem := "Garbled-adder conversions A2Y, A2B = Y2B ∘ A2Y, and circuit-based Y2A",
      locator := "NDSS 2015 PDF (DSZ15.pdf), Sections IV-C, IV-D, IV-F (pp. 7–8)" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.MPC.ABY.perfectSemiHonestPrivate_a2y,
    Cslib.Crypto.Protocols.MPC.ABY.perfectSemiHonestPrivate_y2a
  ]
  corollaries := [
    Cslib.Crypto.Protocols.MPC.ABY.a2b_correct,
    Cslib.Crypto.Protocols.MPC.ABY.roundtrip_A_Y_B_A,
    Cslib.Crypto.Protocols.MPC.ABY.roundtrip_B_A_Y_B,
    Cslib.Crypto.Protocols.MPC.ABY.protocol_roundtrip_A_Y_B_A
  ]
  scope := "Formalizes the ideal k-bit Kolesnikov–Schneider 1-AND-gate ripple-carry adder hybrid \
    (garbledAdderWorld), the A2Y (§IV-C), A2B = Y2B ∘ A2Y (§IV-D), and garbled-adder Y2A (§IV-F) \
    conversions, and round-trip compositions across all three sharing domains (A → Y → B → A, \
    B → A → Y → B, A → Y → A, B → Y → B, and protocol-level A → Y → B → A). Simplifications \
    relative to Demmler–Schneider–Zohner (NDSS 2015, DSZ15.pdf, SHA-256 \
    59962676cbd6f50a4fb5b5b9cd6325e25a21abf3900e585c2cb433bbefb71455): (1) A2Y and Y2A treat the \
    k-bit ripple-carry adder as the ideal oracle garbledAdderWorld rather than instantiating it \
    with a computational Yao garbled-circuit protocol; (2) garbled-adder Y2A uses sign-flipped \
    addition (-r, x + r) reusing rippleAdd instead of a separate subtraction circuit (r, x - r) \
    in §IV-F; (3) exact PerfectSemiHonestPrivate uses unrestricted ProbComp simulators without \
    PPT certificates or malicious security."
