/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch
public import CslibFrontier.Crypto.Computational.RLWE.Automorphism

/-!
# RGSW Ciphertexts, External Product, Homomorphic CMux, and Monomial Folding

Formalizes the algebraic RLWE-RGSW layer over `Negacyclic (ZMod q) d` for arbitrary `[NeZero q]`
using the base-`2^b` gadget decomposition and `Ciphertext` API from
`CslibFrontier.Crypto.Computational.RLWE.KeySwitch`:

1. **RGSW ciphertexts, external product, and homomorphic CMux** (`RGSWCiphertext`, `IsRGSW`,
   `rgswEncrypt`, `rgswExternalProduct`, `rgswExtNoise`, `phase_rgswExternalProduct`,
   `abs_rgswExtNoise_le`, `rgswCMux`, `phase_rgswCMux`, `phase_rgswCMux_bool`): exact modular
   phase identities under `q ≤ 2 ^ (ℓ * b)` and sharp worst-case `ℓ_∞` noise bound
   `≤ 2 * ℓ * d * (2 ^ b - 1) * B_rgsw`.
2. **Binary CMux tree** (`cmuxIdx`, `cmuxIdx_testBit`, `cmuxTree`, `phase_cmuxTree_bits`,
   `cmuxTree_correct_and_noise_le`): depth-`k` binary selection over `2 ^ k` RLWE ciphertexts
   using `k` Boolean RGSW selector ciphertexts, with additive noise growth
   `B_in + k * (2 * ℓ * d * (2 ^ b - 1) * B_rgsw)`.
3. **Monomial folding** (`coeffs_negacyclicMonomial_shift_inv`,
   `rgswExternalProduct_monomialFold_correct`): extracting slot `rStar : Fin t` from a
   `t`-strided packed RLWE ciphertext (`t ∣ d`) into coefficients `0 .. (d / t - 1)` via a single
   RGSW external product with `X^(2 * d - rStar * (d / t))`.

## Scope

This module provides deterministic algebraic phase identities and worst-case base-`2^b` gadget
`ℓ_∞` noise bounds over `Negacyclic (ZMod q) d`; no computational security proof (IND-CPA / RLWE
distinguishing reduction), primary-source internal PDF section/theorem locators, or
`register_result` entries are claimed here.

## Main definitions

* `Cslib.Crypto.RLWE.RGSWCiphertext`, `Cslib.Crypto.RLWE.IsRGSW`,
  `Cslib.Crypto.RLWE.rgswEncrypt`: structured RGSW ciphertext `(maskPart, bodyPart)`, phase
  validity predicate, and deterministic RGSW encryption.
* `Cslib.Crypto.RLWE.rgswExternalProduct`, `Cslib.Crypto.RLWE.rgswExtNoise`,
  `Cslib.Crypto.RLWE.rgswCMux`: base-`2^b` RGSW external product `C ⊡ ct`, integer external-product
  noise polynomial, and homomorphic CMux gate.
* `Cslib.Crypto.RLWE.cmuxIdx`, `Cslib.Crypto.RLWE.cmuxTree`: LSB-first bit-to-index map and
  depth-`k` binary CMux selection tree.

## Main results

* `Cslib.Crypto.RLWE.isRGSW_rgswEncrypt`: unconditional phase validity of `rgswEncrypt`.
* `Cslib.Crypto.RLWE.phase_rgswExternalProduct`, `Cslib.Crypto.RLWE.abs_rgswExtNoise_le`: exact
  external-product phase identity and sharp `ℓ_∞` bound `≤ 2 * ℓ * d * (2 ^ b - 1) * B_rgsw`.
* `Cslib.Crypto.RLWE.phase_rgswCMux`, `Cslib.Crypto.RLWE.phase_rgswCMux_bool`: general and
  Boolean homomorphic CMux phase and noise bounds.
* `Cslib.Crypto.RLWE.cmuxIdx_testBit`, `Cslib.Crypto.RLWE.phase_cmuxTree_bits`,
  `Cslib.Crypto.RLWE.cmuxTree_correct_and_noise_le`: depth-`k` CMux tree correctness with
  linear-in-`k` additive noise growth.
* `Cslib.Crypto.RLWE.coeffs_negacyclicMonomial_shift_inv`,
  `Cslib.Crypto.RLWE.rgswExternalProduct_monomialFold_correct`: strided monomial orthogonality and
  single-product monomial folding correctness with additive noise bound.

## References

Background references for GSW/RGSW external products and homomorphic CMux trees (primary PDFs were
not locally inspected for internal theorem/section locators):

* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013],
  CRYPTO 2013.
* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016.
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib
open scoped Matrix

/-! ### RGSW Ciphertexts, External Product, and Homomorphic CMux -/

/-- An RGSW ciphertext of gadget length `ℓ` over `Negacyclic (ZMod q) d`, consisting of `ℓ` RLWE
ciphertexts encrypting `2^(j * b) • (-m * s)` (`maskPart`) and `ℓ` RLWE ciphertexts encrypting
`2^(j * b) • m` (`bodyPart`). -/
@[ext]
structure RGSWCiphertext (d q ℓ : ℕ) where
  /-- The `ℓ` RLWE ciphertexts encrypting `2^(j * b) • (-m * s)`. -/
  maskPart : Fin ℓ → Ciphertext d q
  /-- The `ℓ` RLWE ciphertexts encrypting `2^(j * b) • m`. -/
  bodyPart : Fin ℓ → Ciphertext d q

/-- Phase predicate stating that `C : RGSWCiphertext d q ℓ` is a valid base-`2^b` RGSW encryption
of `m` under secret `s` with integer error polynomials `(e₀, e₁)`. -/
@[expose] def IsRGSW {d q ℓ : ℕ} (b : ℕ) (s m : Negacyclic (ZMod q) d)
    (C : RGSWCiphertext d q ℓ) (e₀ e₁ : Fin ℓ → Negacyclic ℤ d) : Prop :=
  (∀ j : Fin ℓ,
    (C.maskPart j).phase s = (2 ^ (j.val * b) : ZMod q) • (-m * s) + castPoly (e₀ j)) ∧
  (∀ j : Fin ℓ,
    (C.bodyPart j).phase s = (2 ^ (j.val * b) : ZMod q) • m + castPoly (e₁ j))

/-- Construct a base-`2^b` RGSW ciphertext encrypting `m` under secret `s` with masks `(a₀, a₁)`
and integer error polynomials `(e₀, e₁)`. -/
def rgswEncrypt {d q ℓ : ℕ} (b : ℕ) (s m : Negacyclic (ZMod q) d)
    (a₀ a₁ : Fin ℓ → Negacyclic (ZMod q) d)
    (e₀ e₁ : Fin ℓ → Negacyclic ℤ d) : RGSWCiphertext d q ℓ where
  maskPart j :=
    ⟨a₀ j, a₀ j * s + (2 ^ (j.val * b) : ZMod q) • (-m * s) + castPoly (e₀ j)⟩
  bodyPart j :=
    ⟨a₁ j, a₁ j * s + (2 ^ (j.val * b) : ZMod q) • m + castPoly (e₁ j)⟩

theorem rgswEncrypt_maskPart {d q ℓ : ℕ} (b : ℕ) (s m : Negacyclic (ZMod q) d)
    (a₀ a₁ : Fin ℓ → Negacyclic (ZMod q) d) (e₀ e₁ : Fin ℓ → Negacyclic ℤ d) (j : Fin ℓ) :
    (rgswEncrypt b s m a₀ a₁ e₀ e₁).maskPart j =
      ⟨a₀ j, a₀ j * s + (2 ^ (j.val * b) : ZMod q) • (-m * s) + castPoly (e₀ j)⟩ := by
  rfl

theorem rgswEncrypt_bodyPart {d q ℓ : ℕ} (b : ℕ) (s m : Negacyclic (ZMod q) d)
    (a₀ a₁ : Fin ℓ → Negacyclic (ZMod q) d) (e₀ e₁ : Fin ℓ → Negacyclic ℤ d) (j : Fin ℓ) :
    (rgswEncrypt b s m a₀ a₁ e₀ e₁).bodyPart j =
      ⟨a₁ j, a₁ j * s + (2 ^ (j.val * b) : ZMod q) • m + castPoly (e₁ j)⟩ := by
  rfl

/-- `rgswEncrypt` satisfies `IsRGSW` unconditionally. -/
theorem isRGSW_rgswEncrypt {d q ℓ : ℕ} (b : ℕ) (s m : Negacyclic (ZMod q) d)
    (a₀ a₁ : Fin ℓ → Negacyclic (ZMod q) d) (e₀ e₁ : Fin ℓ → Negacyclic ℤ d) :
    IsRGSW b s m (rgswEncrypt b s m a₀ a₁ e₀ e₁) e₀ e₁ := by
  constructor
  · intro j
    simp only [rgswEncrypt_maskPart, Ciphertext.phase]
    ring
  · intro j
    simp only [rgswEncrypt_bodyPart, Ciphertext.phase]
    ring

/-- Base-`2^b` RGSW external product `C ⊡ ct`: decomposes `ct.mask` and `ct.body` via
`polyDecomp b ℓ` and takes the polynomial inner product against `C.maskPart` and `C.bodyPart`. -/
def rgswExternalProduct {d q : ℕ} (b ℓ : ℕ) (C : RGSWCiphertext d q ℓ)
    (ct : Ciphertext d q) : Ciphertext d q :=
  let u₀ := polyDecomp b ℓ ct.mask
  let u₁ := polyDecomp b ℓ ct.body
  { mask := ∑ j : Fin ℓ, castPoly (u₀ j) * (C.maskPart j).mask +
      ∑ j : Fin ℓ, castPoly (u₁ j) * (C.bodyPart j).mask
    body := ∑ j : Fin ℓ, castPoly (u₀ j) * (C.maskPart j).body +
      ∑ j : Fin ℓ, castPoly (u₁ j) * (C.bodyPart j).body }

theorem rgswExternalProduct_eq {d q : ℕ} (b ℓ : ℕ) (C : RGSWCiphertext d q ℓ)
    (ct : Ciphertext d q) :
    rgswExternalProduct b ℓ C ct =
      { mask := ∑ j : Fin ℓ, castPoly (polyDecomp b ℓ ct.mask j) * (C.maskPart j).mask +
          ∑ j : Fin ℓ, castPoly (polyDecomp b ℓ ct.body j) * (C.bodyPart j).mask
        body := ∑ j : Fin ℓ, castPoly (polyDecomp b ℓ ct.mask j) * (C.maskPart j).body +
          ∑ j : Fin ℓ, castPoly (polyDecomp b ℓ ct.body j) * (C.bodyPart j).body } := by
  rfl

/-- Exact integer external-product noise polynomial over `Negacyclic ℤ d`. -/
@[expose] def rgswExtNoise {d q : ℕ} (b ℓ : ℕ) (ct : Ciphertext d q)
    (e₀ e₁ : Fin ℓ → Negacyclic ℤ d) : Negacyclic ℤ d :=
  polyDecomp b ℓ ct.mask ⬝ᵥ e₀ + polyDecomp b ℓ ct.body ⬝ᵥ e₁

/-- Exact RGSW external-product phase identity: whenever `q ≤ 2 ^ (ℓ * b)`,
`(rgswExternalProduct b ℓ C ct).phase s = m * ct.phase s + castPoly (rgswExtNoise ...)`. -/
theorem phase_rgswExternalProduct {d q : ℕ} [NeZero q] (b ℓ : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
    (s m : Negacyclic (ZMod q) d) (C : RGSWCiphertext d q ℓ)
    (e₀ e₁ : Fin ℓ → Negacyclic ℤ d) (hC : IsRGSW b s m C e₀ e₁) (ct : Ciphertext d q) :
    (rgswExternalProduct b ℓ C ct).phase s =
      m * ct.phase s + castPoly (rgswExtNoise b ℓ ct e₀ e₁) := by
  have hsplit : rgswExternalProduct b ℓ C ct =
      -keySwitch b ℓ ⟨C.maskPart⟩ ⟨ct.mask, 0⟩ + -keySwitch b ℓ ⟨C.bodyPart⟩ ⟨ct.body, 0⟩ := by
    ext <;> simp [rgswExternalProduct_eq, keySwitch]
  have h₁ := phase_keySwitch b ℓ hq s (-m * s) ⟨C.maskPart⟩ (fun j => castPoly (e₀ j))
    hC.1 ⟨ct.mask, 0⟩
  have h₂ := phase_keySwitch b ℓ hq s m ⟨C.bodyPart⟩ (fun j => castPoly (e₁ j))
    hC.2 ⟨ct.body, 0⟩
  rw [hsplit, Ciphertext.phase_add, Ciphertext.phase_neg, Ciphertext.phase_neg, h₁, h₂]
  simp only [Ciphertext.phase, rgswExtNoise, dotProduct, map_add, map_sum, map_mul]
  ring

/-- Sharp `ℓ_∞` noise bound for the RGSW external product: whenever
`‖e₀ j‖_∞, ‖e₁ j‖_∞ ≤ B_rgsw`, every coefficient of `rgswExtNoise` has absolute value at most
`2 * ℓ * d * (2 ^ b - 1) * B_rgsw`. -/
theorem abs_rgswExtNoise_le {d q : ℕ} (b ℓ B_rgsw : ℕ) (ct : Ciphertext d q)
    (e₀ e₁ : Fin ℓ → Negacyclic ℤ d)
    (he₀ : ∀ j i, |(e₀ j).coeffs i| ≤ B_rgsw) (he₁ : ∀ j i, |(e₁ j).coeffs i| ≤ B_rgsw)
    (i : Fin d) :
    |(rgswExtNoise b ℓ ct e₀ e₁).coeffs i| ≤ 2 * ℓ * d * (2 ^ b - 1 : ℕ) * B_rgsw := by
  have hb₀ := abs_dotProduct_le (abs_polyDecomp_le b ℓ ct.mask) he₀ i
  have hb₁ := abs_dotProduct_le (abs_polyDecomp_le b ℓ ct.body) he₁ i
  simp only [rgswExtNoise, Negacyclic.coeffs_add, Pi.add_apply]
  calc
    |(polyDecomp b ℓ ct.mask ⬝ᵥ e₀).coeffs i + (polyDecomp b ℓ ct.body ⬝ᵥ e₁).coeffs i|
        ≤ |(polyDecomp b ℓ ct.mask ⬝ᵥ e₀).coeffs i| +
            |(polyDecomp b ℓ ct.body ⬝ᵥ e₁).coeffs i| := abs_add_le _ _
    _ ≤ (ℓ * d * (2 ^ b - 1 : ℕ) * B_rgsw : ℤ) + (ℓ * d * (2 ^ b - 1 : ℕ) * B_rgsw : ℤ) :=
          add_le_add hb₀ hb₁
    _ = 2 * ℓ * d * (2 ^ b - 1 : ℕ) * B_rgsw := by ring

/-- Homomorphic CMux gate: `CMux(C, ct₀, ct₁) := ct₀ + C ⊡ (ct₁ - ct₀)`. -/
def rgswCMux {d q : ℕ} (b ℓ : ℕ) (C : RGSWCiphertext d q ℓ)
    (ct₀ ct₁ : Ciphertext d q) : Ciphertext d q :=
  ct₀ + rgswExternalProduct b ℓ C (ct₁ - ct₀)

theorem rgswCMux_eq {d q : ℕ} (b ℓ : ℕ) (C : RGSWCiphertext d q ℓ)
    (ct₀ ct₁ : Ciphertext d q) :
    rgswCMux b ℓ C ct₀ ct₁ = ct₀ + rgswExternalProduct b ℓ C (ct₁ - ct₀) := by
  rfl

/-- General RGSW CMux phase identity:
`(rgswCMux b ℓ C ct₀ ct₁).phase s = (1 - m) * ct₀.phase s + m * ct₁.phase s + e_ext`. -/
theorem phase_rgswCMux {d q : ℕ} [NeZero q] (b ℓ : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
    (s m : Negacyclic (ZMod q) d) (C : RGSWCiphertext d q ℓ)
    (e₀ e₁ : Fin ℓ → Negacyclic ℤ d) (hC : IsRGSW b s m C e₀ e₁)
    (ct₀ ct₁ : Ciphertext d q) :
    (rgswCMux b ℓ C ct₀ ct₁).phase s =
      (1 - m) * ct₀.phase s + m * ct₁.phase s +
        castPoly (rgswExtNoise b ℓ (ct₁ - ct₀) e₀ e₁) := by
  rw [rgswCMux_eq, Ciphertext.phase_add,
    phase_rgswExternalProduct b ℓ hq s m C e₀ e₁ hC (ct₁ - ct₀), Ciphertext.phase_sub]
  ring

/-- Boolean CMux phase and noise bound: when `C` encrypts `if bit then 1 else 0`, `rgswCMux`
selects `ct₁` (if `bit`) or `ct₀` (if `!bit`) with additive external-product noise at most
`2 * ℓ * d * (2 ^ b - 1) * B_rgsw`. -/
theorem phase_rgswCMux_bool {d q : ℕ} [NeZero q] (b ℓ B_rgsw : ℕ)
    (hq : q ≤ 2 ^ (ℓ * b)) (s : Negacyclic (ZMod q) d) (bit : Bool)
    (C : RGSWCiphertext d q ℓ) (e₀ e₁ : Fin ℓ → Negacyclic ℤ d)
    (hC : IsRGSW b s (if bit then 1 else 0) C e₀ e₁)
    (he₀ : ∀ j i, |(e₀ j).coeffs i| ≤ B_rgsw) (he₁ : ∀ j i, |(e₁ j).coeffs i| ≤ B_rgsw)
    (ct₀ ct₁ : Ciphertext d q) :
    let e_ext := rgswExtNoise b ℓ (ct₁ - ct₀) e₀ e₁
    (rgswCMux b ℓ C ct₀ ct₁).phase s =
      (if bit then ct₁ else ct₀).phase s + castPoly e_ext ∧
    ∀ i : Fin d, |e_ext.coeffs i| ≤ 2 * ℓ * d * (2 ^ b - 1 : ℕ) * B_rgsw := by
  refine ⟨?_, abs_rgswExtNoise_le b ℓ B_rgsw (ct₁ - ct₀) e₀ e₁ he₀ he₁⟩
  rw [phase_rgswCMux b ℓ hq s (if bit then 1 else 0) C e₀ e₁ hC ct₀ ct₁]
  cases bit <;> simp

/-! ### Binary CMux Tree -/

/-- Reconstruct a `Fin (2 ^ k)` index from its `k` LSB-first Boolean selector bits. -/
@[expose] def cmuxIdx : ∀ k : ℕ, (Fin k → Bool) → Fin (2 ^ k)
  | 0, _ => ⟨0, Nat.zero_lt_one⟩
  | k + 1, bits =>
    ⟨2 * (cmuxIdx k fun lvl => bits lvl.succ).val + if bits 0 then 1 else 0, by
      have hr := (cmuxIdx k fun lvl => bits lvl.succ).isLt
      rw [pow_succ']
      split_ifs <;> omega⟩

/-- Testing the LSB-first `Nat.testBit` sequence of `r : Fin (2 ^ k)` recovers `r`. -/
theorem cmuxIdx_testBit :
    ∀ {k : ℕ} (r : Fin (2 ^ k)), cmuxIdx k (fun i => r.val.testBit i.val) = r
  | 0, r => Fin.ext (by
      have hr := r.isLt
      simp only [pow_zero] at hr
      omega)
  | k + 1, r => by
      have ih := cmuxIdx_testBit (⟨r.val / 2, by
        have hr : r.val < 2 * 2 ^ k := by simpa [pow_succ'] using r.isLt
        omega⟩ : Fin (2 ^ k))
      ext
      simp only [cmuxIdx]
      rw [show (fun lvl : Fin k => r.val.testBit lvl.succ.val) =
          fun lvl : Fin k => (r.val / 2).testBit lvl.val from
        funext fun lvl => by rw [Fin.val_succ, Nat.testBit_succ], ih]
      change 2 * (r.val / 2) + (if r.val.testBit 0 then 1 else 0) = r.val
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one r.val with h | h <;> simp [h] <;> omega

/-- Binary CMux tree of depth `k` folding `2 ^ k` RLWE ciphertexts into one RLWE ciphertext using
`k` RGSW bit-selector ciphertexts. -/
@[expose] def cmuxTree {d q : ℕ} (b ℓ : ℕ) :
    ∀ k : ℕ, (Fin k → RGSWCiphertext d q ℓ) → (Fin (2 ^ k) → Ciphertext d q) → Ciphertext d q
  | 0, _, cts => cts ⟨0, Nat.zero_lt_one⟩
  | k + 1, sel, cts =>
    cmuxTree b ℓ k (fun lvl => sel lvl.succ) fun j =>
      rgswCMux b ℓ (sel 0)
        (cts ⟨2 * j.val, by rw [pow_succ']; have := j.isLt; omega⟩)
        (cts ⟨2 * j.val + 1, by rw [pow_succ']; have := j.isLt; omega⟩)

/-- Binary CMux tree phase and noise bound for arbitrary LSB-first selector bits `bits`: folding
`2 ^ k` RLWE ciphertexts recovers plaintext `μ (cmuxIdx k bits)` with additive `ℓ_∞` noise at most
`B_in + k * (2 * ℓ * d * (2 ^ b - 1) * B_rgsw)`. -/
theorem phase_cmuxTree_bits {d q : ℕ} [NeZero q] (b ℓ B_rgsw : ℕ)
    (hq : q ≤ 2 ^ (ℓ * b)) (s : Negacyclic (ZMod q) d) :
    ∀ (k B_in : ℕ) (bits : Fin k → Bool) (sel : Fin k → RGSWCiphertext d q ℓ)
      (e₀ e₁ : Fin k → Fin ℓ → Negacyclic ℤ d),
      (∀ lvl, IsRGSW b s (if bits lvl then 1 else 0) (sel lvl) (e₀ lvl) (e₁ lvl)) →
      (∀ lvl j i, |(e₀ lvl j).coeffs i| ≤ B_rgsw) →
      (∀ lvl j i, |(e₁ lvl j).coeffs i| ≤ B_rgsw) →
      ∀ (cts : Fin (2 ^ k) → Ciphertext d q) (μ : Fin (2 ^ k) → Negacyclic (ZMod q) d)
        (e_in : Fin (2 ^ k) → Negacyclic ℤ d),
        (∀ j, (cts j).phase s = μ j + castPoly (e_in j)) →
        (∀ j i, |(e_in j).coeffs i| ≤ B_in) →
        ∃ e_out : Negacyclic ℤ d,
          (cmuxTree b ℓ k sel cts).phase s = μ (cmuxIdx k bits) + castPoly e_out ∧
          ∀ i : Fin d,
            |e_out.coeffs i| ≤ B_in + k * (2 * ℓ * d * (2 ^ b - 1 : ℕ) * B_rgsw)
  | 0, B_in, bits, _, _, _, _, _, _, cts, μ, e_in, hcts, hein => by
      refine ⟨e_in ⟨0, Nat.zero_lt_one⟩, ?_, fun i => (hein _ i).trans (by simp)⟩
      simpa [cmuxTree, cmuxIdx] using hcts ⟨0, Nat.zero_lt_one⟩
  | k + 1, B_in, bits, sel, e₀, e₁, hsel, he₀, he₁, cts, μ, e_in, hcts, hein => by
      have h2j (j : Fin (2 ^ k)) : 2 * j.val < 2 ^ (k + 1) := by
        rw [pow_succ']
        have := j.isLt
        omega
      have h2j1 (j : Fin (2 ^ k)) : 2 * j.val + 1 < 2 ^ (k + 1) := by
        rw [pow_succ']
        have := j.isLt
        omega
      let nextCts : Fin (2 ^ k) → Ciphertext d q := fun j =>
        rgswCMux b ℓ (sel 0) (cts ⟨2 * j.val, h2j j⟩) (cts ⟨2 * j.val + 1, h2j1 j⟩)
      let nextMu : Fin (2 ^ k) → Negacyclic (ZMod q) d := fun j =>
        μ ⟨2 * j.val + if bits 0 then 1 else 0, by
          rw [pow_succ']
          have := j.isLt
          split_ifs <;> omega⟩
      let nextE : Fin (2 ^ k) → Negacyclic ℤ d := fun j =>
        (if bits 0 then e_in ⟨2 * j.val + 1, h2j1 j⟩ else e_in ⟨2 * j.val, h2j j⟩) +
          rgswExtNoise b ℓ (cts ⟨2 * j.val + 1, h2j1 j⟩ - cts ⟨2 * j.val, h2j j⟩) (e₀ 0) (e₁ 0)
      have hnextCts : ∀ j : Fin (2 ^ k), (nextCts j).phase s = nextMu j + castPoly (nextE j) :=
        fun j => by
          obtain ⟨hph, _⟩ := phase_rgswCMux_bool b ℓ B_rgsw hq s (bits 0) (sel 0)
            (e₀ 0) (e₁ 0) (hsel 0) (he₀ 0) (he₁ 0)
            (cts ⟨2 * j.val, h2j j⟩) (cts ⟨2 * j.val + 1, h2j1 j⟩)
          dsimp only [nextCts, nextMu, nextE]
          rw [hph]
          cases bits 0 <;>
            simp only [Bool.false_eq_true, ↓reduceIte, add_zero, hcts, map_add, add_assoc]
      have hnextE : ∀ (j : Fin (2 ^ k)) (i : Fin d),
          |(nextE j).coeffs i| ≤ (B_in + 2 * ℓ * d * (2 ^ b - 1) * B_rgsw : ℕ) := fun j i => by
        have hext := abs_rgswExtNoise_le b ℓ B_rgsw
          (cts ⟨2 * j.val + 1, h2j1 j⟩ - cts ⟨2 * j.val, h2j j⟩) (e₀ 0) (e₁ 0) (he₀ 0) (he₁ 0) i
        have hbase : |(if bits 0 then e_in ⟨2 * j.val + 1, h2j1 j⟩
            else e_in ⟨2 * j.val, h2j j⟩).coeffs i| ≤ (B_in : ℤ) := by
          cases bits 0 <;> simp [hein]
        dsimp only [nextE]
        rw [Negacyclic.coeffs_add, Pi.add_apply]
        calc
          |_ + _| ≤ |_| + |_| := abs_add_le _ _
          _ ≤ (B_in : ℤ) + 2 * ℓ * d * (2 ^ b - 1 : ℕ) * B_rgsw := add_le_add hbase hext
          _ = ((B_in + 2 * ℓ * d * (2 ^ b - 1) * B_rgsw : ℕ) : ℤ) := by push_cast; ring
      obtain ⟨e_out, hout_ph, hout_bd⟩ := phase_cmuxTree_bits b ℓ B_rgsw hq s
        k (B_in + 2 * ℓ * d * (2 ^ b - 1) * B_rgsw) (fun lvl => bits lvl.succ)
        (fun lvl => sel lvl.succ) (fun lvl => e₀ lvl.succ) (fun lvl => e₁ lvl.succ)
        (fun lvl => hsel lvl.succ) (fun lvl => he₀ lvl.succ) (fun lvl => he₁ lvl.succ)
        nextCts nextMu nextE hnextCts hnextE
      refine ⟨e_out, by simpa only [cmuxTree, cmuxIdx, nextCts, nextMu] using hout_ph, fun i => ?_⟩
      exact (hout_bd i).trans_eq (by push_cast; ring)

/-- Binary CMux tree correctness and linear-in-`k` noise bound: folding `2 ^ k` RLWE ciphertexts
along the `k` LSB-first bit-selectors of `rStar : Fin (2 ^ k)` recovers plaintext `μ rStar` with
additive noise at most `B_in + k * (2 * ℓ * d * (2 ^ b - 1) * B_rgsw)`. -/
theorem cmuxTree_correct_and_noise_le {d q : ℕ} [NeZero q] (b ℓ B_rgsw B_in k : ℕ)
    (hq : q ≤ 2 ^ (ℓ * b)) (s : Negacyclic (ZMod q) d)
    (rStar : Fin (2 ^ k)) (sel : Fin k → RGSWCiphertext d q ℓ)
    (e₀ e₁ : Fin k → Fin ℓ → Negacyclic ℤ d)
    (hsel : ∀ lvl : Fin k,
      IsRGSW b s (if rStar.val.testBit lvl.val then 1 else 0) (sel lvl) (e₀ lvl) (e₁ lvl))
    (he₀ : ∀ lvl j i, |(e₀ lvl j).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ lvl j i, |(e₁ lvl j).coeffs i| ≤ B_rgsw)
    (cts : Fin (2 ^ k) → Ciphertext d q) (μ : Fin (2 ^ k) → Negacyclic (ZMod q) d)
    (e_in : Fin (2 ^ k) → Negacyclic ℤ d)
    (hcts : ∀ j, (cts j).phase s = μ j + castPoly (e_in j))
    (hein : ∀ j i, |(e_in j).coeffs i| ≤ B_in) :
    ∃ e_out : Negacyclic ℤ d,
      (cmuxTree b ℓ k sel cts).phase s = μ rStar + castPoly e_out ∧
      ∀ i : Fin d,
        |e_out.coeffs i| ≤ B_in + k * (2 * ℓ * d * (2 ^ b - 1 : ℕ) * B_rgsw) := by
  obtain ⟨e_out, hph, hbd⟩ := phase_cmuxTree_bits b ℓ B_rgsw hq s k B_in
    (fun lvl => rStar.val.testBit lvl.val) sel e₀ e₁ hsel he₀ he₁ cts μ e_in hcts hein
  rw [cmuxIdx_testBit] at hph
  exact ⟨e_out, hph, hbd⟩

/-! ### Monomial Folding via RGSW External Product -/

/-- Multiplying a `t`-strided monomial `X^(r * (d / t) + w)` by the inverse shift
`X^(2 * d - rStar * (d / t))` in `Negacyclic R d` places `1` at coefficient `i` (with
`i < d / t`) if and only if `r = rStar` and `w = i`, and `0` otherwise. -/
theorem coeffs_negacyclicMonomial_shift_inv {R : Type*} [CommRing R] {d t : ℕ}
    (hdvd : t ∣ d) (r rStar : Fin t) (w i : Fin (d / t)) :
    (negacyclicMonomial (R := R) (d := d) (r.val * (d / t) + w.val) *
      negacyclicMonomial (2 * d - rStar.val * (d / t))).coeffs
        ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.div_le_self d t)⟩ =
      if r = rStar ∧ w = i then 1 else 0 := by
  have hts : t * (d / t) = d := by rw [mul_comm, Nat.div_mul_cancel hdvd]
  have hlt (x : Fin t) (y : Fin (d / t)) : x.val * (d / t) + y.val < d := by
    have hx := Nat.mul_le_mul_right (d / t) (Nat.le_sub_one_of_lt x.isLt)
    rw [Nat.sub_one_mul, hts] at hx
    have hy := y.isLt
    have hdiv := Nat.div_le_self d t
    omega
  have hrStar_le : rStar.val * (d / t) ≤ d := (hlt rStar i).le.trans' (Nat.le_add_right _ _)
  rw [← negacyclicMonomial_add, ← negacyclicMonomial_mod_two_mul, coeffs_negacyclicMonomial]
  set e := r.val * (d / t) + w.val + (2 * d - rStar.val * (d / t))
  by_cases heq : r = rStar
  · subst heq
    have hw_lt : w.val < d := Nat.lt_of_lt_of_le w.isLt (Nat.div_le_self d t)
    have he : e = 2 * d + w.val := by omega
    have hmod2 : e % (2 * d) = w.val := by
      rw [he, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hmod2, Nat.mod_eq_of_lt hw_lt, Nat.div_eq_of_lt hw_lt, pow_zero]
    by_cases hwi : w = i
    · subst hwi
      simp
    · simp [hwi, show w.val ≠ i.val from fun h => hwi (Fin.ext h)]
  · have hne : e % d ≠ i.val := by
      intro hmod
      have hadd : e + rStar.val * (d / t) = 2 * d + (r.val * (d / t) + w.val) := by omega
      have hmod_lhs : (e + rStar.val * (d / t)) % d = r.val * (d / t) + w.val := by
        rw [hadd, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
          Nat.mod_eq_of_lt (hlt r w)]
      have hrStar_lt : rStar.val * (d / t) < d :=
        lt_of_le_of_lt (Nat.le_add_right _ _) (hlt rStar i)
      have hmod_rhs : (e + rStar.val * (d / t)) % d = rStar.val * (d / t) + i.val := by
        rw [Nat.add_mod, hmod, Nat.mod_eq_of_lt hrStar_lt, add_comm i.val,
          Nat.mod_eq_of_lt (hlt rStar i)]
      have heq_sum : r.val * (d / t) + w.val = rStar.val * (d / t) + i.val :=
        hmod_lhs.symm.trans hmod_rhs
      have hs_pos : 0 < d / t := Nat.lt_of_le_of_lt (Nat.zero_le _) w.isLt
      have hr_eq : r.val = rStar.val := by
        have h1 := congrArg (· / (d / t)) heq_sum
        rw [mul_comm r.val, mul_comm rStar.val, Nat.mul_add_div hs_pos, Nat.mul_add_div hs_pos,
          Nat.div_eq_of_lt w.isLt, Nat.div_eq_of_lt i.isLt, add_zero, add_zero] at h1
        exact h1
      exact heq (Fin.ext hr_eq)
    simp [heq, Nat.mod_mod_of_dvd e (dvd_mul_left d 2), hne]

/-- Monomial folding via RGSW external product: a single RGSW external product with `C_mono`
encrypting `X^(2 * d - rStar * (d / t))` extracts slot `rStar` from a `t`-strided packed RLWE
ciphertext into coefficients `0 .. (d / t - 1)` with `ℓ_∞` noise at most
`B_in + 2 * ℓ * d * (2 ^ b - 1) * B_rgsw`. -/
theorem rgswExternalProduct_monomialFold_correct {d q t : ℕ} [NeZero q] (hdvd : t ∣ d)
    (b ℓ B_rgsw B_in : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) d) (rStar : Fin t) (C_mono : RGSWCiphertext d q ℓ)
    (e₀ e₁ : Fin ℓ → Negacyclic ℤ d)
    (hC : IsRGSW b s (negacyclicMonomial (2 * d - rStar.val * (d / t))) C_mono e₀ e₁)
    (he₀ : ∀ j i, |(e₀ j).coeffs i| ≤ B_rgsw) (he₁ : ∀ j i, |(e₁ j).coeffs i| ≤ B_rgsw)
    (ct : Ciphertext d q) (f : Fin t → Fin (d / t) → ZMod q) (e_in : Negacyclic ℤ d)
    (hct : ct.phase s =
      (∑ r : Fin t, ∑ w : Fin (d / t),
        f r w • negacyclicMonomial (r.val * (d / t) + w.val)) + castPoly e_in)
    (hein : ∀ i : Fin d, |e_in.coeffs i| ≤ B_in) :
    let mono := negacyclicMonomial (R := ℤ) (d := d) (2 * d - rStar.val * (d / t))
    let e_out := mono * e_in + rgswExtNoise b ℓ ct e₀ e₁
    (∀ i : Fin (d / t),
      ((rgswExternalProduct b ℓ C_mono ct).phase s).coeffs
          ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.div_le_self d t)⟩ =
        f rStar i + (castPoly (q := q) e_out).coeffs
          ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.div_le_self d t)⟩) ∧
    (∀ i : Fin d, |e_out.coeffs i| ≤ B_in + 2 * ℓ * d * (2 ^ b - 1 : ℕ) * B_rgsw) := by
  dsimp only
  set monoZ := negacyclicMonomial (R := ℤ) (d := d) (2 * d - rStar.val * (d / t))
  set monoQ := negacyclicMonomial (R := ZMod q) (d := d) (2 * d - rStar.val * (d / t))
  have hcast_mono : castPoly (q := q) monoZ = monoQ :=
    mapPoly_negacyclicMonomial (Int.castRingHom (ZMod q)) _
  have hph := phase_rgswExternalProduct b ℓ hq s monoQ C_mono e₀ e₁ hC ct
  rw [hph, hct, mul_add, Finset.mul_sum, map_add, map_mul, hcast_mono]
  refine ⟨fun i => ?_, fun i => ?_⟩
  · simp only [Negacyclic.coeffs_add, Pi.add_apply, add_assoc]
    congr 1
    rw [Negacyclic.coeffs_sum, Finset.sum_apply, Finset.sum_eq_single rStar]
    · simp only [Finset.mul_sum, Negacyclic.coeffs_sum, Finset.sum_apply, mul_smul_comm,
        Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · have h1 := coeffs_negacyclicMonomial_shift_inv (R := ZMod q) hdvd rStar rStar i i
        simp only [↓reduceIte, and_self] at h1
        rw [mul_comm monoQ, h1, mul_one]
      · intro w _ hwi
        have h0 := coeffs_negacyclicMonomial_shift_inv (R := ZMod q) hdvd rStar rStar w i
        simp only [hwi, and_false, ↓reduceIte] at h0
        rw [mul_comm monoQ, h0, mul_zero]
      · exact fun hi => absurd (Finset.mem_univ i) hi
    · intro r _ hr
      simp only [Finset.mul_sum, Negacyclic.coeffs_sum, Finset.sum_apply, mul_smul_comm,
        Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun w _ => ?_
      have h0 := coeffs_negacyclicMonomial_shift_inv (R := ZMod q) hdvd r rStar w i
      simp only [hr, false_and, ↓reduceIte] at h0
      rw [mul_comm monoQ, h0, mul_zero]
    · exact fun hr => absurd (Finset.mem_univ rStar) hr
  · rw [Negacyclic.coeffs_add, Pi.add_apply]
    exact (abs_add_le _ _).trans (add_le_add
      (abs_negacyclicMonomial_mul_le (2 * d - rStar.val * (d / t)) hein i)
      (abs_rgswExtNoise_le b ℓ B_rgsw ct e₀ e₁ he₀ he₁ i))

end Cslib.Crypto.RLWE
