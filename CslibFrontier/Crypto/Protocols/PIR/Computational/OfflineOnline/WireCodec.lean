/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.CoeffExpansion.Basic
public import CslibFrontier.Crypto.Computational.RLWE.RGSW
public import CslibFrontier.Crypto.Protocols.PIR.Computational.ReInsPIRe.Core
public import CslibFrontier.Foundations.Data.BitString.Binary

import Mathlib.Tactic.Ring

/-!
# Composable Fixed-Width Wire Codecs for Lattice Offline-Online PIR

Composable fixed-width binary wire codecs used by the Layer 2 lattice instantiations of the
unified `OfflineOnlineCPIR` interface (tracked under `#12909`). A `FixedWireCodec α` encodes every
value of `α` into exactly `bits` bits and decodes any word starting with an encoding back to the
encoded value, so concatenated wire messages can be split and decoded exactly.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.FixedWireCodec`: fixed-width codec with exact length
  and prefix round-trip laws.
* `FixedWireCodec.unit`, `FixedWireCodec.zmod`, `FixedWireCodec.prod`, `FixedWireCodec.map`,
  `FixedWireCodec.pi`: primitive and combinator codecs (`⌈log₂ M⌉` bits per `ZMod M` element).
* `FixedWireCodec.negacyclic`, `FixedWireCodec.ciphertext`, `FixedWireCodec.keySwitchKey`,
  `FixedWireCodec.expandKey`, `FixedWireCodec.rgsw`, `FixedWireCodec.asymRLWECt`: derived codecs
  for negacyclic polynomials, RLWE ciphertexts, key-switching keys, coefficient-expansion keys,
  RGSW ciphertexts, and asymmetric modulus-switched RLWE ciphertexts.

## Main results

* `FixedWireCodec.decode_encode`: exact round trip.
* `FixedWireCodec.bits_negacyclic`, `bits_ciphertext`, `bits_keySwitchKey`, `bits_expandKey`,
  `bits_rgsw`, `bits_asymRLWECt`: closed-form exact bit counts.

## Scope and modeling boundaries

* **Original formalization**: These codecs are original library infrastructure; no external
  wire format is claimed, and decoding of malformed (non-encoding) words is total but unspecified.
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CoeffExpansion

/-- Fixed-width binary wire codec: every value is encoded into exactly `bits` bits, and decoding
any word that starts with an encoding recovers the encoded value. -/
structure FixedWireCodec (α : Type) where
  /-- Exact bit length of every encoding. -/
  bits : ℕ
  /-- Fixed-width encoder. -/
  encode : α → List Bool
  /-- Total decoder reading the leading `bits` bits. -/
  decode : List Bool → α
  /-- Every encoding has exactly `bits` bits. -/
  length_encode : ∀ a, (encode a).length = bits
  /-- Prefix round trip: trailing bits after an encoding are ignored by `decode`. -/
  decode_encode_append : ∀ a rest, decode (encode a ++ rest) = a

namespace FixedWireCodec

variable {α β : Type}

/-- Exact round trip for a `FixedWireCodec`. -/
@[simp] theorem decode_encode (C : FixedWireCodec α) (a : α) : C.decode (C.encode a) = a := by
  simpa only [List.append_nil] using C.decode_encode_append a []

/-- Empty `0`-bit codec for `Unit`. -/
@[expose] def unit : FixedWireCodec Unit where
  bits := 0
  encode _ := []
  decode _ := ()
  length_encode _ := rfl
  decode_encode_append _ _ := rfl

/-- Fixed-width little-endian `⌈log₂ M⌉`-bit codec for `ZMod M`. -/
@[expose] def zmod (M : ℕ) [NeZero M] : FixedWireCodec (ZMod M) where
  bits := Nat.clog 2 M
  encode x := BitString.lowBits (Nat.clog 2 M) x.val
  decode w := (BitString.lsbValue (w.take (Nat.clog 2 M)) : ZMod M)
  length_encode _ := BitString.length_lowBits _ _
  decode_encode_append x _ := by
    rw [List.take_left' (BitString.length_lowBits _ _),
      BitString.lsbValue_lowBits (lt_of_lt_of_le (ZMod.val_lt x) (Nat.le_pow_clog (by decide) M)),
      ZMod.natCast_zmod_val]

/-- Concatenation codec for pairs. -/
@[expose] def prod (C : FixedWireCodec α) (D : FixedWireCodec β) : FixedWireCodec (α × β) where
  bits := C.bits + D.bits
  encode p := C.encode p.1 ++ D.encode p.2
  decode w := (C.decode w, D.decode (w.drop C.bits))
  length_encode p := by rw [List.length_append, C.length_encode, D.length_encode]
  decode_encode_append p rest := by
    rw [List.append_assoc, C.decode_encode_append, List.drop_left' (C.length_encode p.1),
      D.decode_encode_append]

/-- Transport a codec along an equivalence. -/
@[expose] def map (e : α ≃ β) (C : FixedWireCodec α) : FixedWireCodec β where
  bits := C.bits
  encode b := C.encode (e.symm b)
  decode w := e (C.decode w)
  length_encode _ := C.length_encode _
  decode_encode_append b rest := by rw [C.decode_encode_append, Equiv.apply_symm_apply]

/-- `n`-fold concatenation codec for vectors `Fin n → α`. -/
@[expose] def pi (C : FixedWireCodec α) : (n : ℕ) → FixedWireCodec (Fin n → α)
  | 0 =>
    { bits := 0
      encode := fun _ => []
      decode := fun _ => Fin.elim0
      length_encode := fun _ => rfl
      decode_encode_append := fun _ _ => funext fun i => i.elim0 }
  | n + 1 => (C.prod (pi C n)).map (Fin.consEquiv fun _ => α)

@[simp] theorem bits_unit : unit.bits = 0 := rfl

@[simp] theorem bits_zmod (M : ℕ) [NeZero M] : (zmod M).bits = Nat.clog 2 M := rfl

@[simp] theorem bits_prod (C : FixedWireCodec α) (D : FixedWireCodec β) :
    (C.prod D).bits = C.bits + D.bits := rfl

@[simp] theorem bits_map (e : α ≃ β) (C : FixedWireCodec α) : (C.map e).bits = C.bits := rfl

@[simp] theorem bits_pi (C : FixedWireCodec α) (n : ℕ) : (C.pi n).bits = n * C.bits := by
  induction n with
  | zero => exact (Nat.zero_mul _).symm
  | succ n ih =>
    change C.bits + (C.pi n).bits = (n + 1) * C.bits
    rw [ih]
    ring

/-! ### Derived RLWE codecs -/

/-- Coefficient codec for `Negacyclic (ZMod M) d` (`d * ⌈log₂ M⌉` bits). -/
@[expose] def negacyclic (M d : ℕ) [NeZero M] : FixedWireCodec (Negacyclic (ZMod M) d) :=
  ((zmod M).pi d).map ⟨Negacyclic.ofCoeffs, Negacyclic.coeffs, fun _ => rfl, fun _ => rfl⟩

/-- `(mask, body)` codec for `Ciphertext d Q`. -/
@[expose] def ciphertext (d Q : ℕ) [NeZero Q] : FixedWireCodec (Ciphertext d Q) :=
  ((negacyclic Q d).prod (negacyclic Q d)).map
    ⟨fun p => ⟨p.1, p.2⟩, fun ct => (ct.mask, ct.body), fun _ => rfl, fun _ => rfl⟩

/-- Entrywise codec for `KeySwitchKey d Q ℓ`. -/
@[expose] def keySwitchKey (d Q ℓ : ℕ) [NeZero Q] : FixedWireCodec (KeySwitchKey d Q ℓ) :=
  ((ciphertext d Q).pi ℓ).map ⟨KeySwitchKey.mk, KeySwitchKey.entries, fun _ => rfl, fun _ => rfl⟩

/-- Levelwise codec for coefficient-expansion keys `ExpandKey m m' Q ℓ`. -/
@[expose] def expandKey (m m' Q ℓ : ℕ) [NeZero Q] : FixedWireCodec (ExpandKey m m' Q ℓ) :=
  ((keySwitchKey (2 ^ m') Q ℓ).pi m).map ⟨ExpandKey.mk, ExpandKey.keys, fun _ => rfl, fun _ => rfl⟩

/-- `(maskPart, bodyPart)` codec for `RGSWCiphertext d Q ℓ`. -/
@[expose] def rgsw (d Q ℓ : ℕ) [NeZero Q] : FixedWireCodec (RGSWCiphertext d Q ℓ) :=
  (((ciphertext d Q).pi ℓ).prod ((ciphertext d Q).pi ℓ)).map
    ⟨fun p => ⟨p.1, p.2⟩, fun C => (C.maskPart, C.bodyPart), fun _ => rfl, fun _ => rfl⟩

/-- `(mask, body)` codec for asymmetric modulus-switched ciphertexts `AsymRLWECt d qA qB`. -/
@[expose] def asymRLWECt (d qA qB : ℕ) [NeZero qA] [NeZero qB] :
    FixedWireCodec (AsymRLWECt d qA qB) :=
  ((negacyclic qA d).prod (negacyclic qB d)).map
    ⟨fun p => ⟨p.1, p.2⟩, fun ct => (ct.mask, ct.body), fun _ => rfl, fun _ => rfl⟩

@[simp] theorem bits_negacyclic (M d : ℕ) [NeZero M] :
    (negacyclic M d).bits = d * Nat.clog 2 M := by
  simp only [negacyclic, bits_map, bits_pi, bits_zmod]

@[simp] theorem bits_ciphertext (d Q : ℕ) [NeZero Q] :
    (ciphertext d Q).bits = 2 * d * Nat.clog 2 Q := by
  simp only [ciphertext, bits_map, bits_prod, bits_negacyclic]
  ring

@[simp] theorem bits_keySwitchKey (d Q ℓ : ℕ) [NeZero Q] :
    (keySwitchKey d Q ℓ).bits = 2 * ℓ * d * Nat.clog 2 Q := by
  simp only [keySwitchKey, bits_map, bits_pi, bits_ciphertext]
  ring

@[simp] theorem bits_expandKey (m m' Q ℓ : ℕ) [NeZero Q] :
    (expandKey m m' Q ℓ).bits = 2 * m * ℓ * 2 ^ m' * Nat.clog 2 Q := by
  simp only [expandKey, bits_map, bits_pi, bits_keySwitchKey]
  ring

@[simp] theorem bits_rgsw (d Q ℓ : ℕ) [NeZero Q] :
    (rgsw d Q ℓ).bits = 4 * ℓ * d * Nat.clog 2 Q := by
  simp only [rgsw, bits_map, bits_prod, bits_pi, bits_ciphertext]
  ring

@[simp] theorem bits_asymRLWECt (d qA qB : ℕ) [NeZero qA] [NeZero qB] :
    (asymRLWECt d qA qB).bits = d * (Nat.clog 2 qA + Nat.clog 2 qB) := by
  simp only [asymRLWECt, bits_map, bits_prod, bits_negacyclic]
  ring

end FixedWireCodec

end Cslib.Crypto.Protocols.PIR.Computational
