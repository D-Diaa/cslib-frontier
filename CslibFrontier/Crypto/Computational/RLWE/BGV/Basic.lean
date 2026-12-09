/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch
public import Mathlib.Data.ZMod.ValMinAbs

/-!
# BGV Core Encryption, Decryption, and Homomorphic Operations

Core algebraic primitives and deterministic `ℓ_∞` noise bounds for the Ring-LWE
Brakerski–Gentry–Vaikuntanathan (BGV) scheme over `R_q = ℤ_q[X] / (X^d + 1)`:

1. **Centered lift & LSB encryption/decryption** (`centerLiftPoly`, `encryptMod`, `encrypt`,
   `decrypt`, `decrypt_of_phase`, `decrypt_correct`, `decrypt_encrypt`): shares the modular-error
   encryption operation `encryptMod` with `Security` (specialized via `castPoly` to integer-error
   `encrypt`), recovering `m ∈ R_t` whenever the integer phase representative `v` satisfies
   `2 * ‖v‖_∞ < q`.
2. **`t`-scaled key-switching keys & homomorphic operations** (`IsBGVKSK`, `add_correct`,
   `QuadCiphertext`, `tensorMul`, `relin`, `mul`, `automorphKeySwitch_phase_and_noise_le`): exact
   phase identities and sharp `ℓ_∞` noise bounds for ciphertext addition `ct₁ + ct₂`,
   multiplication + relinearization, and Galois automorphism key-switching using base-`2^b` gadget
   digits bounded by `2^b - 1`:
   - addition (`ct₁ + ct₂`): `‖v_add‖_∞ ≤ B₁ + B₂`;
   - multiplication + relinearization: `‖v_mul‖_∞ ≤ d * B₁ * B₂ + t * ℓ * d * (2^b - 1) * B_ksk`;
   - Galois automorphism key-switching: `‖v_aut‖_∞ ≤ B + t * ℓ * d * (2^b - 1) * B_ksk`.

## Scope

This module provides deterministic algebraic correctness and worst-case `ℓ_∞` noise bounds for
single-level BGV operations; modulus switching (`ModSwitch`), conditional leveled evaluation
(`Leveled`), and fixed-message confidentiality reductions (`Security`) live in sibling modules.
Full-scheme parameter/key generation, compactness, adaptive public-key CPA security, and uniform
polynomial runtime certificates belong to the [packed BFV/BGV roadmap
objective](https://github.com/cslib-community/cslib-frontier/blob/main/roadmap/cryptography.md).
No primary-source internal theorem/section locators or `register_result` entries are claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BGV.centerLiftPoly`: coefficientwise centered integer lift into `(-q/2, q/2]`.
* `Cslib.Crypto.RLWE.BGV.encryptMod`, `Cslib.Crypto.RLWE.BGV.encrypt`,
  `Cslib.Crypto.RLWE.BGV.decrypt`: shared modular-error LSB BGV encryption, its integer-error
  specialization, and bounded-noise decryption.
* `Cslib.Crypto.RLWE.BGV.IsBGVKSK`: `t`-scaled BGV key-switching key invariant.
* `Cslib.Crypto.RLWE.BGV.QuadCiphertext`, `Cslib.Crypto.RLWE.BGV.tensorMul`,
  `Cslib.Crypto.RLWE.BGV.relin`, `Cslib.Crypto.RLWE.BGV.mul`: quadratic tensor multiplication,
  relinearization, and homomorphic multiplication.

## Main results

* `Cslib.Crypto.RLWE.BGV.encrypt_eq_encryptMod`, `Cslib.Crypto.RLWE.BGV.decrypt_correct`,
  `Cslib.Crypto.RLWE.BGV.decrypt_encrypt`: tie between `encrypt` and `encryptMod`, and bounded-noise
  BGV decryption correctness under `2 * ‖v‖_∞ < q`.
* `Cslib.Crypto.RLWE.BGV.add_phase_and_noise_le`, `Cslib.Crypto.RLWE.BGV.add_correct`: phase,
  noise bound, and decryption correctness for ciphertext addition `ct₁ + ct₂`.
* `Cslib.Crypto.RLWE.BGV.relin_phase_and_noise_le`, `Cslib.Crypto.RLWE.BGV.mul_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.BGV.mul_correct`: phase, sharp `ℓ_∞` noise bound, and decryption correctness
  for homomorphic multiplication with `t`-scaled relinearization.
* `Cslib.Crypto.RLWE.BGV.automorphKeySwitch_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.BGV.automorphKeySwitch_correct`: phase, sharp `ℓ_∞` noise bound, and
  decryption correctness for Galois automorphism key-switching with `t`-scaled keys.

## References

Background references for Ring-LWE BGV encryption, relinearization, and Galois automorphisms
(primary PDFs were not locally inspected for internal theorem/section locators):

* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ITCS 2012 / ACM TOCT 2014.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], EUROCRYPT 2012.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
-/

public section

namespace Cslib.Crypto.RLWE.BGV

open Cslib Cslib.Crypto Cslib.Crypto.RLWE
open scoped Matrix

/-! ### Centered Lift and Modular Cast Helpers -/

/-- Coefficientwise centered integer lift `(-q/2, q/2]` of a polynomial in `Negacyclic (ZMod q) d`
via `ZMod.valMinAbs`. -/
@[expose] def centerLiftPoly {d q : ℕ} (p : Negacyclic (ZMod q) d) : Negacyclic ℤ d :=
  Negacyclic.ofCoeffs fun i => (p.coeffs i).valMinAbs

@[simp] theorem coeffs_centerLiftPoly {d q : ℕ} (p : Negacyclic (ZMod q) d) (i : Fin d) :
    (centerLiftPoly p).coeffs i = (p.coeffs i).valMinAbs := rfl

/-- Reducing `centerLiftPoly p` modulo `q` recovers `p`. -/
@[simp] theorem castPoly_centerLiftPoly {d q : ℕ} (p : Negacyclic (ZMod q) d) :
    castPoly (q := q) (centerLiftPoly p) = p := by
  ext i
  simp [castPoly, centerLiftPoly]

/-- Every coefficient of `centerLiftPoly p` has magnitude at most `q / 2`. -/
theorem abs_centerLiftPoly_le {d q : ℕ} [NeZero q] (p : Negacyclic (ZMod q) d) (i : Fin d) :
    |(centerLiftPoly p).coeffs i| ≤ (q / 2 : ℕ) := by
  rw [coeffs_centerLiftPoly, ← Int.natCast_natAbs]
  exact Int.ofNat_le.mpr (ZMod.natAbs_valMinAbs_le (p.coeffs i))

/-- If every coefficient of `v : Negacyclic ℤ d` satisfies `2 * |v.coeffs i| < q`, then
`centerLiftPoly (castPoly v) = v`. -/
theorem centerLiftPoly_castPoly_eq {d q : ℕ} [NeZero q] {v : Negacyclic ℤ d}
    (hv : ∀ i : Fin d, 2 * |v.coeffs i| < q) :
    centerLiftPoly (castPoly (q := q) v) = v := by
  ext i
  rw [coeffs_centerLiftPoly, coeffs_mapPoly]
  have hi := hv i
  refine (ZMod.valMinAbs_spec (v.coeffs i : ZMod q) (v.coeffs i)).mpr ⟨rfl, ?_, ?_⟩ <;>
    (rcases le_or_gt 0 (v.coeffs i) with h0 | h0
     · rw [abs_of_nonneg h0] at hi
       omega
     · rw [abs_of_neg h0] at hi
       omega)

/-- `castPoly` intertwines `((c : ℕ) : ℤ) • _` with `(c : ZMod q) • _`. -/
theorem castPoly_smul_nat {d q : ℕ} (c : ℕ) (p : Negacyclic ℤ d) :
    castPoly (q := q) ((c : ℤ) • p) = (c : ZMod q) • castPoly (q := q) p := by
  simpa only [Int.coe_castRingHom, Int.cast_natCast] using
    mapPoly_smul (Int.castRingHom (ZMod q)) (c : ℤ) p

/-- Any integer multiple of `t` vanishes under `castPoly (q := t)`. -/
theorem castPoly_smul_mod_self {d t : ℕ} (e : Negacyclic ℤ d) :
    castPoly (q := t) ((t : ℤ) • e) = 0 := by
  rw [castPoly_smul_nat, ZMod.natCast_self, zero_smul]

/-- Coefficientwise congruence modulo `t` is equivalent to equality under `castPoly (q := t)`. -/
theorem modEq_iff_castPoly_eq {d t : ℕ} (p₁ p₂ : Negacyclic ℤ d) :
    (∀ i : Fin d, p₁.coeffs i ≡ p₂.coeffs i [ZMOD t]) ↔
      castPoly (q := t) p₁ = castPoly (q := t) p₂ :=
  ⟨fun h => by
     ext i
     simpa only [coeffs_mapPoly, Int.coe_castRingHom] using
       (ZMod.intCast_eq_intCast_iff _ _ t).mpr (h i),
   fun h i => by
     simpa only [coeffs_mapPoly, Int.coe_castRingHom] using
       (ZMod.intCast_eq_intCast_iff _ _ t).mp
         (congrArg (fun p : Negacyclic (ZMod t) d => p.coeffs i) h)⟩

/-! ### Symmetric BGV Encryption and Decryption -/

/-- Symmetric BGV RLWE encryption of `m : Negacyclic (ZMod t) d` under secret `s`, mask `a`, and
modular error `e : Negacyclic (ZMod q) d`: produces
`{ mask := a, body := a * s + t • e + castPoly (centerLiftPoly m) }` over `Negacyclic (ZMod q) d`.
Shared across correctness (`encrypt` via `castPoly`) and confidentiality (`Security.encryptLaw`). -/
@[expose] def encryptMod (t : ℕ) {d q : ℕ} (s a e : Negacyclic (ZMod q) d)
    (m : Negacyclic (ZMod t) d) : Ciphertext d q where
  mask := a
  body := a * s + (t : ZMod q) • e + castPoly (centerLiftPoly m)

/-- Symmetric BGV RLWE encryption of `m : Negacyclic (ZMod t) d` under secret `s`, mask `a`, and
integer error `e : Negacyclic ℤ d`: specializes `encryptMod` to `castPoly e`. -/
@[expose] def encrypt (t : ℕ) {d q : ℕ} (s a : Negacyclic (ZMod q) d)
    (e : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d) : Ciphertext d q :=
  encryptMod t s a (castPoly e) m

/-- Integer-error `encrypt` is `encryptMod` applied to the reduced error `castPoly e`. -/
theorem encrypt_eq_encryptMod (t : ℕ) {d q : ℕ} (s a : Negacyclic (ZMod q) d)
    (e : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d) :
    encrypt t s a e m = encryptMod t s a (castPoly e) m := rfl

/-- BGV decryption: centered lift of `ct.phase s = ct.body - ct.mask * s` into `(-q/2, q/2]`
reduced modulo `t`. -/
@[expose] def decrypt (t : ℕ) {d q : ℕ} (s : Negacyclic (ZMod q) d)
    (ct : Ciphertext d q) : Negacyclic (ZMod t) d :=
  castPoly (q := t) (centerLiftPoly (ct.phase s))

/-- Decryption phase of `encryptMod` is `(t : ZMod q) • e + castPoly (centerLiftPoly m)`. -/
@[simp] theorem phase_encryptMod (t : ℕ) {d q : ℕ} (s a e : Negacyclic (ZMod q) d)
    (m : Negacyclic (ZMod t) d) :
    (encryptMod t s a e m).phase s = (t : ZMod q) • e + castPoly (centerLiftPoly m) := by
  simp only [Ciphertext.phase, encryptMod]
  ring

/-- Decryption phase of a fresh BGV ciphertext is `castPoly (centerLiftPoly m + t • e)`. -/
@[simp] theorem phase_encrypt (t : ℕ) {d q : ℕ} (s a : Negacyclic (ZMod q) d)
    (e : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d) :
    (encrypt t s a e m).phase s = castPoly (centerLiftPoly m + (t : ℤ) • e) := by
  simp only [encrypt_eq_encryptMod, phase_encryptMod, map_add, castPoly_smul_nat]
  ring

/-- General BGV decryption correctness: any ciphertext with phase `castPoly v` where `v` reduces
to `m` modulo `t` and satisfies `2 * ‖v‖_∞ < q` decrypts to `m`. -/
theorem decrypt_of_phase {d t q : ℕ} [NeZero q] (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q)
    (v : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d) (hphase : ct.phase s = castPoly v)
    (hmod : castPoly (q := t) v = m) (hnoise : ∀ i : Fin d, 2 * |v.coeffs i| < q) :
    decrypt t s ct = m := by
  rw [decrypt, hphase, centerLiftPoly_castPoly_eq hnoise, hmod]

/-- BGV decryption correctness: if `ct.phase s = castPoly (m_int + t • e)` and
`2 * ‖m_int + t • e‖_∞ < q`, then `decrypt t s ct = castPoly (q := t) m_int`. -/
theorem decrypt_correct {d t q : ℕ} [NeZero q]
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q) (m_int e : Negacyclic ℤ d)
    (hphase : ct.phase s = castPoly (m_int + (t : ℤ) • e))
    (hnoise : ∀ i : Fin d, 2 * |(m_int + (t : ℤ) • e).coeffs i| < q) :
    decrypt t s ct = castPoly (q := t) m_int :=
  decrypt_of_phase s ct (m_int + (t : ℤ) • e) (castPoly (q := t) m_int) hphase
    (by rw [map_add, castPoly_smul_mod_self, add_zero]) hnoise

private theorem two_mul_abs_lt_of_le {a : ℤ} {B q : ℕ} (ha : |a| ≤ B) (hq : 2 * B < q) :
    2 * |a| < q := by
  have hq' : (2 : ℤ) * (B : ℤ) < (q : ℤ) := by exact_mod_cast hq
  linarith

/-- Fresh BGV encryption decrypts to `m` whenever `‖e‖_∞ ≤ B_e` and
`2 * (t / 2 + t * B_e) < q`. -/
theorem decrypt_encrypt {d t q B_e : ℕ} [NeZero t] [NeZero q]
    (s a : Negacyclic (ZMod q) d) (e : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d)
    (he : ∀ i : Fin d, |e.coeffs i| ≤ B_e) (hq : 2 * (t / 2 + t * B_e) < q) :
    decrypt t s (encrypt t s a e m) = m := by
  have hv : ∀ i : Fin d, 2 * |(centerLiftPoly m + (t : ℤ) • e).coeffs i| < q := fun i => by
    refine two_mul_abs_lt_of_le (B := t / 2 + t * B_e) ?_ hq
    have hm := abs_centerLiftPoly_le m i
    have htri : |(centerLiftPoly m + (t : ℤ) • e).coeffs i| ≤
        |(centerLiftPoly m).coeffs i| + (t : ℤ) * |e.coeffs i| := by
      simpa only [Negacyclic.coeffs_add, Pi.add_apply, Negacyclic.coeffs_smul, Pi.smul_apply,
        smul_eq_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg t)] using
        abs_add_le ((centerLiftPoly m).coeffs i) ((t : ℤ) * e.coeffs i)
    have hmul := mul_le_mul_of_nonneg_left (he i) (Int.natCast_nonneg t)
    rw [Nat.cast_add, Nat.cast_mul]
    linarith
  simpa only [castPoly_centerLiftPoly] using
    decrypt_correct (t := t) s (encrypt t s a e m) (centerLiftPoly m) e
      (phase_encrypt t s a e m) hv

/-! ### `t`-Scaled Key-Switching Keys and Homomorphic Operations -/

/-- BGV key-switching key invariant from `s_in` to `s`: every KSK error is scaled by `t`,
`(ksk.entries j).phase s = 2^(j * b) • s_in + t • castPoly (e_int j)`, ensuring key-switching
noise is `≡ 0 (mod t)` and preserves LSB plaintexts. -/
@[expose] def IsBGVKSK {d t q ℓ : ℕ} (b : ℕ) (s s_in : Negacyclic (ZMod q) d)
    (ksk : KeySwitchKey d q ℓ) (e_int : Fin ℓ → Negacyclic ℤ d) : Prop :=
  ∀ j : Fin ℓ,
    (ksk.entries j).phase s =
      (2 ^ (j.val * b) : ZMod q) • s_in + (t : ZMod q) • castPoly (e_int j)

/-- Exact phase and `ℓ_∞` noise bound for ciphertext addition `ct₁ + ct₂`: noise adds to at most
`B₁ + B₂`. -/
theorem add_phase_and_noise_le {d t q B₁ B₂ : ℕ} (s : Negacyclic (ZMod q) d)
    (ct₁ ct₂ : Ciphertext d q) (v₁ v₂ : Negacyclic ℤ d) (m₁ m₂ : Negacyclic (ZMod t) d)
    (hph₁ : ct₁.phase s = castPoly v₁) (hph₂ : ct₂.phase s = castPoly v₂)
    (hm₁ : castPoly (q := t) v₁ = m₁) (hm₂ : castPoly (q := t) v₂ = m₂)
    (hv₁ : ∀ i : Fin d, |v₁.coeffs i| ≤ B₁) (hv₂ : ∀ i : Fin d, |v₂.coeffs i| ≤ B₂) :
    let v_add := v₁ + v₂
    (ct₁ + ct₂).phase s = castPoly v_add ∧ castPoly (q := t) v_add = m₁ + m₂ ∧
      ∀ i : Fin d, |v_add.coeffs i| ≤ (B₁ + B₂ : ℕ) := by
  refine ⟨by rw [Ciphertext.phase_add, hph₁, hph₂, map_add],
    by rw [map_add, hm₁, hm₂], fun i => ?_⟩
  rw [Negacyclic.coeffs_add, Pi.add_apply, Nat.cast_add]
  have htri := abs_add_le (v₁.coeffs i) (v₂.coeffs i)
  linarith [hv₁ i, hv₂ i]

/-- BGV homomorphic addition correctness: if `2 * (B₁ + B₂) < q`, then `ct₁ + ct₂` decrypts to
`m₁ + m₂`. -/
theorem add_correct {d t q B₁ B₂ : ℕ} [NeZero q] (s : Negacyclic (ZMod q) d)
    (ct₁ ct₂ : Ciphertext d q) (v₁ v₂ : Negacyclic ℤ d) (m₁ m₂ : Negacyclic (ZMod t) d)
    (hph₁ : ct₁.phase s = castPoly v₁) (hph₂ : ct₂.phase s = castPoly v₂)
    (hm₁ : castPoly (q := t) v₁ = m₁) (hm₂ : castPoly (q := t) v₂ = m₂)
    (hv₁ : ∀ i : Fin d, |v₁.coeffs i| ≤ B₁) (hv₂ : ∀ i : Fin d, |v₂.coeffs i| ≤ B₂)
    (hq : 2 * (B₁ + B₂) < q) : decrypt t s (ct₁ + ct₂) = m₁ + m₂ := by
  obtain ⟨hph, hmod, hbd⟩ :=
    add_phase_and_noise_le s ct₁ ct₂ v₁ v₂ m₁ m₂ hph₁ hph₂ hm₁ hm₂ hv₁ hv₂
  exact decrypt_of_phase s (ct₁ + ct₂) (v₁ + v₂) (m₁ + m₂) hph hmod
    fun i => two_mul_abs_lt_of_le (hbd i) hq

/-- A 3-component quadratic BGV ciphertext `(c₀, c₁, c₂)` with quadratic decryption phase
`c₀ + c₁ * s + c₂ * s^2`. -/
@[ext]
structure QuadCiphertext (d q : ℕ) where
  /-- Constant component `c₀`. -/
  c₀ : Negacyclic (ZMod q) d
  /-- Linear component `c₁` multiplying `s`. -/
  c₁ : Negacyclic (ZMod q) d
  /-- Quadratic component `c₂` multiplying `s^2`. -/
  c₂ : Negacyclic (ZMod q) d

/-- Quadratic decryption phase `c₀ + c₁ * s + c₂ * s^2` of a 3-component BGV ciphertext. -/
@[expose] def QuadCiphertext.phase {d q : ℕ} (s : Negacyclic (ZMod q) d)
    (qct : QuadCiphertext d q) : Negacyclic (ZMod q) d :=
  qct.c₀ + qct.c₁ * s + qct.c₂ * s ^ 2

/-- BGV tensor product `(b₁ * b₂, -(a₁ * b₂ + a₂ * b₁), a₁ * a₂)` of two RLWE ciphertexts. -/
@[expose] def tensorMul {d q : ℕ} (ct₁ ct₂ : Ciphertext d q) : QuadCiphertext d q where
  c₀ := ct₁.body * ct₂.body
  c₁ := -(ct₁.mask * ct₂.body + ct₂.mask * ct₁.body)
  c₂ := ct₁.mask * ct₂.mask

/-- The quadratic phase of `tensorMul ct₁ ct₂` equals `ct₁.phase s * ct₂.phase s`. -/
theorem phase_tensorMul {d q : ℕ} (s : Negacyclic (ZMod q) d) (ct₁ ct₂ : Ciphertext d q) :
    (tensorMul ct₁ ct₂).phase s = ct₁.phase s * ct₂.phase s := by
  simp only [QuadCiphertext.phase, tensorMul, Ciphertext.phase]
  ring

/-- BGV relinearization mapping `(c₀, c₁, c₂)` back to `Ciphertext d q` via `keySwitch` with a
`t`-scaled relinearization key `rlk` for `s^2 → s`. -/
@[expose] def relin {d q : ℕ} (b ℓ : ℕ) (rlk : KeySwitchKey d q ℓ)
    (qct : QuadCiphertext d q) : Ciphertext d q :=
  ⟨-qct.c₁, qct.c₀⟩ - keySwitch b ℓ rlk ⟨qct.c₂, 0⟩

/-- Full BGV homomorphic multiplication: `tensorMul` followed by `relin`. -/
@[expose] def mul {d q : ℕ} (b ℓ : ℕ) (rlk : KeySwitchKey d q ℓ)
    (ct₁ ct₂ : Ciphertext d q) : Ciphertext d q :=
  relin b ℓ rlk (tensorMul ct₁ ct₂)

private theorem castPoly_t_dotProduct_sum {d t q ℓ : ℕ} (u e_int : Fin ℓ → Negacyclic ℤ d) :
    (∑ j : Fin ℓ, castPoly (q := q) (u j) * ((t : ZMod q) • castPoly (e_int j))) =
      castPoly ((t : ℤ) • (u ⬝ᵥ e_int)) := by
  rw [castPoly_smul_nat, dotProduct, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_mul, mul_smul_comm]

private theorem abs_t_dotProduct_le {d t q ℓ B_ksk : ℕ} (b : ℕ)
    (a : Negacyclic (ZMod q) d) {e_int : Fin ℓ → Negacyclic ℤ d}
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk) (i : Fin d) :
    |((t : ℤ) • (polyDecomp b ℓ a ⬝ᵥ e_int)).coeffs i| ≤
      (t * ℓ * d * (2 ^ b - 1) * B_ksk : ℕ) := by
  have hbd := abs_dotProduct_le (abs_polyDecomp_le b ℓ a) he i
  rw [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
    abs_of_nonneg (Int.natCast_nonneg t)]
  have hmul := mul_le_mul_of_nonneg_left hbd (Int.natCast_nonneg t)
  simp only [Nat.cast_mul] at hmul ⊢
  linarith

/-- Exact phase identity and sharp `ℓ_∞` noise bound for `relin` with a `t`-scaled
relinearization key `rlk` for `s^2 → s`. -/
theorem relin_phase_and_noise_le {d t q : ℕ} [NeZero q] (b ℓ B_ksk : ℕ)
    (hq : q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) d) (rlk : KeySwitchKey d q ℓ)
    (e_int : Fin ℓ → Negacyclic ℤ d)
    (hrlk : IsBGVKSK (t := t) b s (s ^ 2) rlk e_int)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk) (qct : QuadCiphertext d q) :
    let e_ks := polyDecomp b ℓ qct.c₂ ⬝ᵥ e_int
    (relin b ℓ rlk qct).phase s = qct.phase s + castPoly ((t : ℤ) • e_ks) ∧
      ∀ i : Fin d, |((t : ℤ) • e_ks).coeffs i| ≤ (t * ℓ * d * (2 ^ b - 1) * B_ksk : ℕ) := by
  have hks := phase_keySwitch b ℓ hq s (s ^ 2) rlk
    (fun j => (t : ZMod q) • castPoly (e_int j)) hrlk ⟨qct.c₂, 0⟩
  refine ⟨?_, abs_t_dotProduct_le b qct.c₂ he⟩
  rw [relin, Ciphertext.phase_sub, hks, castPoly_t_dotProduct_sum]
  simp only [Ciphertext.phase, QuadCiphertext.phase]
  ring

/-- BGV multiplication + relinearization phase and sharp `ℓ_∞` noise bound: under a `t`-scaled
relinearization key for `s^2 → s`, `mul b ℓ rlk ct₁ ct₂` has integer phase
`v_mul = v₁ * v₂ + t • e_ks` with `v_mul ≡ m₁ * m₂ (mod t)` and
`‖v_mul‖_∞ ≤ d * B₁ * B₂ + t * ℓ * d * (2^b - 1) * B_ksk`. -/
theorem mul_phase_and_noise_le {d t q : ℕ} [NeZero q] (b ℓ B_ksk B₁ B₂ : ℕ)
    (hq : q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) d) (rlk : KeySwitchKey d q ℓ)
    (e_int : Fin ℓ → Negacyclic ℤ d)
    (hrlk : IsBGVKSK (t := t) b s (s ^ 2) rlk e_int)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk) (ct₁ ct₂ : Ciphertext d q)
    (v₁ v₂ : Negacyclic ℤ d) (m₁ m₂ : Negacyclic (ZMod t) d)
    (hph₁ : ct₁.phase s = castPoly v₁) (hph₂ : ct₂.phase s = castPoly v₂)
    (hm₁ : castPoly (q := t) v₁ = m₁) (hm₂ : castPoly (q := t) v₂ = m₂)
    (hv₁ : ∀ i : Fin d, |v₁.coeffs i| ≤ B₁) (hv₂ : ∀ i : Fin d, |v₂.coeffs i| ≤ B₂) :
    let e_ks := polyDecomp b ℓ (ct₁.mask * ct₂.mask) ⬝ᵥ e_int
    let v_mul := v₁ * v₂ + (t : ℤ) • e_ks
    (mul b ℓ rlk ct₁ ct₂).phase s = castPoly v_mul ∧
      castPoly (q := t) v_mul = m₁ * m₂ ∧
      ∀ i : Fin d, |v_mul.coeffs i| ≤ (d * B₁ * B₂ + t * ℓ * d * (2 ^ b - 1) * B_ksk : ℕ) := by
  obtain ⟨hrelin_ph, hrelin_bd⟩ :=
    relin_phase_and_noise_le b ℓ B_ksk hq s rlk e_int hrlk he (tensorMul ct₁ ct₂)
  refine ⟨?_, by rw [map_add, map_mul, hm₁, hm₂, castPoly_smul_mod_self, add_zero], fun i => ?_⟩
  · rw [mul, hrelin_ph, phase_tensorMul, hph₁, hph₂, ← map_mul, ← map_add]
    rfl
  · rw [Negacyclic.coeffs_add, Pi.add_apply, Nat.cast_add]
    have hprod : |(v₁ * v₂).coeffs i| ≤ (d * B₁ * B₂ : ℕ) := by
      simpa only [Negacyclic.coeffs_mul, Nat.cast_mul] using abs_negacyclicMul_le hv₁ hv₂ i
    have hks : |((t : ℤ) • (polyDecomp b ℓ (ct₁.mask * ct₂.mask) ⬝ᵥ e_int)).coeffs i| ≤
        (t * ℓ * d * (2 ^ b - 1) * B_ksk : ℕ) := hrelin_bd i
    have htri := abs_add_le ((v₁ * v₂).coeffs i)
      (((t : ℤ) • (polyDecomp b ℓ (ct₁.mask * ct₂.mask) ⬝ᵥ e_int)).coeffs i)
    linarith

/-- BGV homomorphic multiplication correctness: whenever
`2 * (d * B₁ * B₂ + t * ℓ * d * (2^b - 1) * B_ksk) < q`, `mul b ℓ rlk ct₁ ct₂` decrypts to
`m₁ * m₂`. -/
theorem mul_correct {d t q : ℕ} [NeZero q] (b ℓ B_ksk B₁ B₂ : ℕ)
    (hq : q ≤ 2 ^ (ℓ * b)) (s : Negacyclic (ZMod q) d)
    (rlk : KeySwitchKey d q ℓ) (e_int : Fin ℓ → Negacyclic ℤ d)
    (hrlk : IsBGVKSK (t := t) b s (s ^ 2) rlk e_int) (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (ct₁ ct₂ : Ciphertext d q) (v₁ v₂ : Negacyclic ℤ d) (m₁ m₂ : Negacyclic (ZMod t) d)
    (hph₁ : ct₁.phase s = castPoly v₁) (hph₂ : ct₂.phase s = castPoly v₂)
    (hm₁ : castPoly (q := t) v₁ = m₁) (hm₂ : castPoly (q := t) v₂ = m₂)
    (hv₁ : ∀ i : Fin d, |v₁.coeffs i| ≤ B₁) (hv₂ : ∀ i : Fin d, |v₂.coeffs i| ≤ B₂)
    (hdec : 2 * (d * B₁ * B₂ + t * ℓ * d * (2 ^ b - 1) * B_ksk) < q) :
    decrypt t s (mul b ℓ rlk ct₁ ct₂) = m₁ * m₂ := by
  obtain ⟨hph, hmod, hbd⟩ := mul_phase_and_noise_le b ℓ B_ksk B₁ B₂ hq s rlk e_int
    hrlk he ct₁ ct₂ v₁ v₂ m₁ m₂ hph₁ hph₂ hm₁ hm₂ hv₁ hv₂
  exact decrypt_of_phase s (mul b ℓ rlk ct₁ ct₂) _ (m₁ * m₂) hph hmod
    fun i => two_mul_abs_lt_of_le (hbd i) hdec

/-- Exact phase and sharp `ℓ_∞` noise bound for `automorphKeySwitch` under a `t`-scaled
automorphism key-switching key. -/
theorem automorphKeySwitch_phase_and_noise_le {d t q : ℕ} [NeZero q]
    (b ℓ B_ksk B : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
    (k : ℕ) (hk : Odd k) (hcop : Nat.Coprime k d) (s : Negacyclic (ZMod q) d)
    (autk : KeySwitchKey d q ℓ) (e_int : Fin ℓ → Negacyclic ℤ d)
    (haut : IsBGVKSK (t := t) b s (galoisAutomorph k hk s) autk e_int)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk) (ct : Ciphertext d q)
    (v : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d)
    (hph : ct.phase s = castPoly v) (hm : castPoly (q := t) v = m)
    (hv : ∀ i : Fin d, |v.coeffs i| ≤ B) :
    let e_ks := polyDecomp b ℓ (galoisAutomorph k hk ct.mask) ⬝ᵥ e_int
    let v_aut := galoisAutomorph k hk v - (t : ℤ) • e_ks
    (automorphKeySwitch b ℓ k hk autk ct).phase s = castPoly v_aut ∧
      castPoly (q := t) v_aut = galoisAutomorph k hk m ∧
      ∀ i : Fin d, |v_aut.coeffs i| ≤ (B + t * ℓ * d * (2 ^ b - 1) * B_ksk : ℕ) := by
  have hks := phase_automorphKeySwitch b ℓ hq k hk s autk
    (fun j => (t : ZMod q) • castPoly (e_int j)) haut ct
  refine ⟨by rw [hks, hph, ← mapPoly_galoisAutomorph, castPoly_t_dotProduct_sum, ← map_sub],
    by rw [map_sub, mapPoly_galoisAutomorph, hm, castPoly_smul_mod_self, sub_zero], fun i => ?_⟩
  rw [Negacyclic.coeffs_sub, Pi.sub_apply, Nat.cast_add]
  have htau := abs_galoisAutomorph_le hk hcop hv i
  have hsc := abs_t_dotProduct_le (t := t) b (galoisAutomorph k hk ct.mask) he i
  have htri := abs_sub ((galoisAutomorph k hk v).coeffs i)
    (((t : ℤ) • (polyDecomp b ℓ (galoisAutomorph k hk ct.mask) ⬝ᵥ e_int)).coeffs i)
  linarith

/-- BGV Galois automorphism key-switching correctness: whenever
`2 * (B + t * ℓ * d * (2^b - 1) * B_ksk) < q`, `automorphKeySwitch` decrypts to `τ_k(m)`. -/
theorem automorphKeySwitch_correct {d t q : ℕ} [NeZero q] (b ℓ B_ksk B : ℕ)
    (hq : q ≤ 2 ^ (ℓ * b)) (k : ℕ) (hk : Odd k) (hcop : Nat.Coprime k d)
    (s : Negacyclic (ZMod q) d) (autk : KeySwitchKey d q ℓ) (e_int : Fin ℓ → Negacyclic ℤ d)
    (haut : IsBGVKSK (t := t) b s (galoisAutomorph k hk s) autk e_int)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk) (ct : Ciphertext d q) (v : Negacyclic ℤ d)
    (m : Negacyclic (ZMod t) d) (hph : ct.phase s = castPoly v)
    (hm : castPoly (q := t) v = m) (hv : ∀ i : Fin d, |v.coeffs i| ≤ B)
    (hdec : 2 * (B + t * ℓ * d * (2 ^ b - 1) * B_ksk) < q) :
    decrypt t s (automorphKeySwitch b ℓ k hk autk ct) = galoisAutomorph k hk m := by
  obtain ⟨hph', hmod', hbd'⟩ := automorphKeySwitch_phase_and_noise_le b ℓ B_ksk B hq
    k hk hcop s autk e_int haut he ct v m hph hm hv
  exact decrypt_of_phase s (automorphKeySwitch b ℓ k hk autk ct) _ _ hph' hmod'
    fun i => two_mul_abs_lt_of_le (hbd' i) hdec

end Cslib.Crypto.RLWE.BGV
