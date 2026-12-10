/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.BonehBoyenIBE
import CslibFrontier.Crypto.Computational.BonehBoyenIBE.Security
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.BonehBoyenIBE.Efficiency
import Mathlib.Tactic.NormNum.Prime

/-!
# Non-vacuity witnesses for the Boneh–Boyen `BB₁` scheme

Concrete instances of the hypotheses and definitions of the `BB₁` development, over the symmetric
pairing `ZMod 11 × ZMod 11 → ZMod 11`, `(u, v) ↦ u * v`, with residues encoded in binary. A discrete
logarithm in this group is read off the encoding, so no hardness assumption holds for it: the
witnesses show only that the structures are inhabited, that the encodings compute, and that the
scheme, its admissibility predicate and its simulator behave as intended on concrete values.

## References

* [D. Boneh, X. Boyen, *Efficient Selective-ID Secure Identity-Based Encryption Without Random
  Oracles*, EUROCRYPT 2004][BonehBoyen2004].
-/

namespace CslibFrontierTests.Crypto.BonehBoyenIBE

open Cslib.Crypto.BonehBoyenIBE

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### A pairing group of order `11` -/

/-- The trivial encoding of the single group parameter. -/
private def encUnit : Unit ↪ List Bool := ⟨fun _ => [], fun _ _ _ => rfl⟩

/-- The additive group `ZMod 11` with generator `1` and residues encoded in binary. -/
private abbrev zmod11 : PrimeOrderGroupFamily where
  Desc := Unit
  encDesc := encUnit
  order _ := 11
  prime_order _ := by norm_num
  Carrier _ := ZMod 11
  generator _ := 1
  card_carrier _ := Nat.card_zmod 11
  generator_ne_zero _ := by decide
  encode _ x := encNat x.val
  encode_injective _ x y h := ZMod.val_injective _ (encNat.injective h)
  add p := encNat ((ofBits p.2.1 + ofBits p.2.2) % 11)
  add_encode _ x y := by
    simp only [ofBits_encNat, ZMod.val_add]
  smul p := encNat (p.2.1 * ofBits p.2.2 % 11)
  smul_encode _ a x := by
    simp only [ofBits_encNat, smul_eq_mul, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
  computableInPolyTime_order := ComputableInPolyTime.const 11
  computableInPolyTime_generator := ComputableInPolyTime.const _
  computableInPolyTime_add := by
    have hp := ComputableInPolyTime.id' (encIn := encDescBitsPair encUnit)
    exact (ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_add'
        (Decoder.nat.computableInPolyTime.comp hp.snd'.fst')
        (Decoder.nat.computableInPolyTime.comp hp.snd'.snd'))
      (ComputableInPolyTime.const 11)).encoding_comp
  computableInPolyTime_smul := by
    have hp := ComputableInPolyTime.id' (encIn := encProd encUnit (encProd encNat encBits))
    exact (ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_mul' hp.snd'.fst'
        (Decoder.nat.computableInPolyTime.comp hp.snd'.snd'))
      (ComputableInPolyTime.const 11)).encoding_comp

/-- The symmetric pairing `(u, v) ↦ u * v` on `ZMod 11`. -/
private noncomputable abbrev P11 : PairingGroupFamily where
  G₀ := zmod11
  G₁ := zmod11.self
  GT := zmod11.self
  pair _ := LinearMap.mul (ZMod 11) (ZMod 11)
  pair_generator _ := by simp
  pairEncoded p := encNat (ofBits p.2.1 * ofBits p.2.2 % 11)
  pairEncoded_encode _ u v := by
    simp [ZMod.val_mul]
  computableInPolyTime_pairEncoded := by
    have hp := ComputableInPolyTime.id' (encIn := encDescBitsPair encUnit)
    exact (ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_mul'
        (Decoder.nat.computableInPolyTime.comp hp.snd'.fst')
        (Decoder.nat.computableInPolyTime.comp hp.snd'.snd'))
      (ComputableInPolyTime.const 11)).encoding_comp

/-! ### The typed scheme -/

example : (bb1TypedIBE P11 ()).Correct := bb1TypedIBE_correct P11 ()

example (n : ℕ) : (bb1ProbTypedIBE P11 n ()).Correct := bb1ProbTypedIBE_correct P11 n ()

/-- A concrete decryption, under the master secret key `(2, 5, 9)`, of the encryption of `7` to the
identity `3`, with key randomness `4` and encryption randomness `6`. -/
example :
    bb1Decrypt P11 (bb1SecretKey P11 ((2, 5, 9) : BB1MSK P11 ()) 3 4)
      (bb1Ciphertext P11 (bb1MPKOf P11 ((2, 5, 9) : BB1MSK P11 ())) 3 6 7) = 7 := by
  decide

example (msk : BB1MSK P11 ()) (r s : ZMod 11) :
    bb1Decrypt P11 (bb1SecretKey P11 msk 3 r) (bb1Ciphertext P11 (bb1MPKOf P11 msk) 3 s 7) = 7 :=
  bb1Decrypt_ciphertext P11 msk 3 r s 7

/-! ### The word-level scheme -/

example (n : ℕ) := bb1WordIBE_correct P11 (fun _ => pure ()) n

/-- The words of the master public key `(2 • g₁, 9 • g₁, 10 • g_T)` of `(α, β, δ) = (2, 5, 9)` and
of the key `(4 • g₀, 4 • g₀)` for the identity `3` with randomness `4`. -/
example :
    bb1MPKWord P11 () 2 5 9 = encBB1MPK P11 ((), encNat 2, encNat 9, encNat 10) ∧
      bb1SKWord P11 () 2 5 9 3 4 = encBB1SK P11 ((), encNat 4, encNat 4) := by
  decide

/-- Encrypting `7` to the identity `3` with randomness `6` under that public key gives
`(6, 2, 1)`, and the key decrypts it to `7`, all with the encoded group operations. -/
example :
    bb1EncryptWord P11 () (encNat 2) (encNat 9) (encNat 10) (encNat 3) (encNat 7) 6 =
        encBB1CT (encNat 6, encNat 2, encNat 1) ∧
      bb1DecryptWord P11 () (encNat 4) (encNat 4) (encNat 6) (encNat 2) (encNat 1) = encNat 7 := by
  decide

/-! ### Canonical identity words -/

example : isCanonicalIdWord 11 (encNat 3) = true := by decide

/-- A word with a trailing zero bit is not canonical. -/
example : isCanonicalIdWord 11 [true, false] = false := by decide

/-- A canonical word of a natural number `≥ 11` is not an identity of `ZMod 11`. -/
example : isCanonicalIdWord 11 (encNat 12) = false := by decide

/-- The canonical word of the identity `3` is unique. -/
example {w : List Bool} (hw : isCanonicalIdWord 11 w = true) (h : (ofBits w : ZMod 11) = 3) :
    w = encNat 3 :=
  isCanonicalIdWord_injective hw (by decide) (by rw [h, ofBits_encNat]; rfl)

/-! ### The `G_T` membership test, the group generator and the reduction -/

/-- Membership in `G_T = ZMod 11`: the canonical words of residues. -/
private noncomputable def isElem11 (p : P11.G₀.Desc × List Bool) : Bool := isCanonicalIdWord 11 p.2

private theorem isElem11_sound :
    ∀ d w, isElem11 (d, w) = true → w ∈ Set.range (P11.GT.encode d) := by
  intro d w h
  obtain ⟨he, hlt⟩ := isCanonicalIdWord_iff.1 h
  refine ⟨(ofBits w : ZMod 11), ?_⟩
  change encNat (ofBits w : ZMod 11).val = w
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, he]

private theorem isElem11_polyTime :
    ComputableInPolyTime isElem11 (encProd P11.G₀.encDesc encBits) encBool := by
  have hp := ComputableInPolyTime.id' (encIn := encProd P11.G₀.encDesc encBits)
  exact computableInPolyTime_isCanonicalIdWord.comp
    ((ComputableInPolyTime.const 11).prod hp.snd')

/-- The constant group generator. -/
private noncomputable def gen11 (_ : ℕ) : ProbComp P11.G₀.Desc := pure ()

private theorem gen11_isPPT : IsPPTOn encUnary P11.G₀.encDesc gen11 :=
  (ComputableInPolyTime.const ()).isPPTOn

/-- **Joint satisfiability** of the hypotheses of `ibeSelectiveOn_bb1WordIBE` other than Decision
BDH (which fails for every constant group generator). -/
example :
    IsPPTOn encUnary P11.G₀.encDesc gen11 ∧
      ComputableInPolyTime isElem11 (encProd P11.G₀.encDesc encBits) encBool ∧
      ∀ d w, isElem11 (d, w) = true → w ∈ Set.range (P11.GT.encode d) :=
  ⟨gen11_isPPT, isElem11_polyTime, isElem11_sound⟩

example (hDBDH : P11.DecisionBDH fun n => ProbComp.eval (gen11 n)) :
    Encryption.IBESelectiveOn (bb1Valid P11 isElem11) encBits (bb1WordIBE P11 gen11) :=
  ibeSelectiveOn_bb1WordIBE P11 gen11_isPPT hDBDH isElem11_polyTime isElem11_sound

/-- Admissible challenges exist: the identity `3` with the messages `1` and `2`, under every honest
master public key word. -/
example (n : ℕ) (msk : BB1MSK P11 ()) :
    bb1Valid P11 isElem11 n (bb1MPKWordZ P11 () msk) (encNat 3, encNat 1) (encNat 3, encNat 2) =
      true := by
  rw [bb1Valid_mpkWordZ]
  decide

/-- Distinct challenge identities are not admissible. -/
example (n : ℕ) (msk : BB1MSK P11 ()) :
    bb1Valid P11 isElem11 n (bb1MPKWordZ P11 () msk) (encNat 3, encNat 1) (encNat 4, encNat 1) =
      false := by
  unfold bb1Valid
  split
  · simp only [show (encNat 3 == encNat 4) = false by decide, Bool.false_and]
  · rfl

/-- **Key simulation** at `id = 4 ≠ 3 = id*`. -/
example (n b r : ℕ) (α β : ZMod 11) :
    bb1SimKeyWord P11 ⟨n, (), P11.G₀.encode () (α • 1), P11.G₀.encode () (β • 1), b, encNat 3⟩
        (encNat 4) r =
      bb1SKEnc P11 () (bb1SecretKey P11 (α, β, (b : ZMod 11) - 3 * α) 4
        ((r : ZMod 11) - β * (4 - 3)⁻¹)) := by
  have h := bb1SimKeyWord_eq P11 n () α β b (w := encNat 4) (t := encNat 3) (by decide)
    (by decide) (by decide) r
  simpa [ofBits_encNat] using h

/-- The simulated key for `id = 4` with randomness `3`, on `u₀ = 2 • g₀`, `v₀ = 5 • g₀`, blinding
exponent `7` and target `3`, is the real key for `4` under `(2, 5, 7 - 3 * 2)` with randomness
`3 - 5 * (4 - 3)⁻¹ = 9`. -/
example :
    bb1SimKeyWord P11 ⟨0, (), encNat 2, encNat 5, 7, encNat 3⟩ (encNat 4) 3 =
      bb1SKWord P11 () 2 5 1 4 9 := by
  decide

/-- **Non-vacuity of the hypotheses of `ibeSelectiveOn_bb1WordIBE` other than Decision BDH**:
some pairing group family has a PPT group generator and a sound polynomial-time `G_T` membership
test under which, at every security parameter and for every supported key pair of `bb1WordIBE`, a
challenge with two distinct messages is admissible. -/
public theorem exists_bb1WordIBE_admissible :
    ∃ (P : PairingGroupFamily) (gen : ℕ → ProbComp P.G₀.Desc)
      (isElemT : P.G₀.Desc × List Bool → Bool),
      IsPPTOn encUnary P.G₀.encDesc gen ∧
        ComputableInPolyTime isElemT (encProd P.G₀.encDesc encBits) encBool ∧
        (∀ d w, isElemT (d, w) = true → w ∈ Set.range (P.GT.encode d)) ∧
        ∀ n, ∀ keys ∈ (ProbComp.eval ((bb1WordIBE P gen n).setup)).support,
          ∃ t m₀ m₁, m₀ ≠ m₁ ∧ bb1Valid P isElemT n keys.1 (t, m₀) (t, m₁) = true := by
  refine ⟨P11, gen11, isElem11, gen11_isPPT, isElem11_polyTime, isElem11_sound,
    fun n keys hkeys => ⟨encNat 3, encNat 1, encNat 2, by decide, ?_⟩⟩
  obtain ⟨⟨⟩, a, b, δ, rfl, -⟩ := bb1WordIBE_correct P11 gen11 n keys hkeys
  rw [bb1MPKWord_eq, bb1Valid_mpkWordZ]
  decide

/-- A constant selective adversary: target `3`, messages `1` and `2`, guess `false`. -/
private noncomputable def constAdv : Encryption.SelectiveIBEAdversaryOf (List Bool) where
  target _ := pure (encNat 3, [])
  choose _ _ _ := pure ((encNat 1, encNat 2), [])
  guess _ _ _ := pure false

private theorem constAdv_isPPT : constAdv.IsPPT encBits where
  target := (ComputableInPolyTime.const _).isPPTOn
  choose := (ComputableInPolyTime.const _).isOraclePPTOn
  guess := (ComputableInPolyTime.const _).isOraclePPTOn

/-- The reduction is PPT on a concrete adversary and membership test. -/
example (bit : Bool) : (bb1SelectiveToDBDH P11 isElem11 constAdv bit).IsPPT :=
  isPPT_bb1SelectiveToDBDH P11 isElem11_polyTime constAdv_isPPT bit

end CslibFrontierTests.Crypto.BonehBoyenIBE
