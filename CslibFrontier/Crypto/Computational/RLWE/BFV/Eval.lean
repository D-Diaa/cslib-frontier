/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.BFV.Basic

/-!
# BFV Homomorphic Multiplication, Unscaled Relinearization, and Automorphisms

Formalizes homomorphic multiplication, unscaled relinearization, and Galois automorphism
key-switching for the Brakerski–Fan–Vercauteren (BFV) scale-invariant Ring-LWE FHE scheme over
`Negacyclic (ZMod q) d`:

1. **Quadratic ciphertexts and rounded integer tensor product** (`QuadCiphertext`, `roundScalePoly`,
   `tensorMulInt`, `tensorMul`, `tensorNoiseBound`, `tensorMul_phase_and_noise_le`): lifts two
   `Ciphertext`s to `(-q/2, q/2]`, forms the integer tensor triple
   `(b₁ b₂, -(a₁ b₂ + a₂ b₁), a₁ a₂)`, rounds each component scaled by `t / q` via Mathlib's
   `round`, and proves the exact integer phase equation together with the closed-form
   Fan–Vercauteren `ℓ_∞` noise bound.
2. **Unscaled relinearization and multiplication** (`IsKSK`, `relin`, `mul`,
   `relin_phase_and_noise_le`, `mul_phase_and_noise_le`, `decrypt_mul`): applies
   `Cslib.Crypto.RLWE.keySwitch` with an unscaled relinearization key for `s^2 → s` (no `t` factor
   on KSK errors, since BFV plaintexts sit in the MSBs `Δ • m`), adding at most
   `ℓ * d * (2^b - 1) * B_ksk` to the `ℓ_∞` noise.
3. **Unscaled Galois automorphism key-switching** (`automorphKeySwitch_phase_and_noise_le`,
   `decrypt_automorphKeySwitch`): applies `Cslib.Crypto.RLWE.automorphKeySwitch` for odd `k` with
   `Nat.Coprime k d`, tracking both key-switching noise and the modular wrap-around term `+ r_t`.

## Scope

All results in this module are deterministic algebraic phase identities and worst-case `ℓ_∞` noise
bounds; sampled error distributions and cryptographic security reductions live in
`CslibFrontier.Crypto.Computational.RLWE.BFV.Security`. Primary paper PDFs were not locally
inspected for internal theorem or section locators.

## Main definitions

* `Cslib.Crypto.RLWE.BFV.QuadCiphertext`, `Cslib.Crypto.RLWE.BFV.QuadCiphertext.map`,
  `Cslib.Crypto.RLWE.BFV.QuadCiphertext.phase`: degree-2 ciphertext structure `(c0, c1, c2)`,
  coefficientwise map, and quadratic phase `c0 + c1 * s + c2 * s ^ 2`.
* `Cslib.Crypto.RLWE.BFV.roundScalePoly`, `Cslib.Crypto.RLWE.BFV.tensorMulInt`,
  `Cslib.Crypto.RLWE.BFV.tensorMul`: coefficientwise `round ((t : ℚ) / q * _)` scaling and BFV
  tensor multiplication.
* `Cslib.Crypto.RLWE.BFV.tensorNoiseBound`: closed-form Fan–Vercauteren tensor-multiplication
  `ℓ_∞` noise bound.
* `Cslib.Crypto.RLWE.BFV.IsKSK`, `Cslib.Crypto.RLWE.BFV.relin`, `Cslib.Crypto.RLWE.BFV.mul`:
  unscaled BFV key-switching key predicate, relinearization, and full homomorphic multiplication.

## Main results

* `Cslib.Crypto.RLWE.BFV.phaseCarry_exists_and_bound`: integer carry quotient existence and `ℓ_∞`
  bound `‖K‖_∞ ≤ (d * B_s + 3) / 2` for center-lifted ciphertexts.
* `Cslib.Crypto.RLWE.BFV.plainMulWrap_exists`: integer wrap-around decomposition and `d * (t - 1)`
  bound for `plainLift m₁ * plainLift m₂`.
* `Cslib.Crypto.RLWE.BFV.roundError_quad_bound`: quadratic rounding-error `ℓ_∞` bound
  `2 * ‖δ₀ + δ₁ s + δ₂ s^2‖_∞ ≤ q * (1 + d B_s + d^2 B_s^2)`.
* `Cslib.Crypto.RLWE.BFV.tensorMul_scaled_noise_eq`,
  `Cslib.Crypto.RLWE.BFV.tensorMul_noise_bound_of_scaled_eq`,
  `Cslib.Crypto.RLWE.BFV.tensorMul_phase_and_noise_le`: exact scaled integer noise equation and
  closed-form `ℓ_∞` noise bound for `tensorMul`.
* `Cslib.Crypto.RLWE.BFV.relin_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.BFV.mul_phase_and_noise_le`, `Cslib.Crypto.RLWE.BFV.decrypt_mul`:
  relinearization and full multiplication phase, noise bound, and decryption correctness.
* `Cslib.Crypto.RLWE.BFV.automorphKeySwitch_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.BFV.decrypt_automorphKeySwitch`: unscaled Galois automorphism phase,
  noise bound, and decryption correctness.

## References

Background references for BFV homomorphic multiplication and relinearization (primary PDFs were
not locally inspected for internal theorem/section locators):

* [Z. Brakerski, *Fully Homomorphic Encryption without Modulus Switching from Classical
  GapSVP*][Brakerski2012], CRYPTO 2012.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144.
-/

public section

namespace Cslib.Crypto.RLWE.BFV

open Cslib Cslib.Crypto.RLWE
open scoped Matrix

/-! ### Quadratic Ciphertexts and Rounded Tensor Multiplication -/

/-- A 3-component degree-2 BFV ciphertext `(c0, c1, c2)` over `Negacyclic R d` with quadratic phase
`c0 + c1 * s + c2 * s ^ 2`. -/
@[ext]
structure QuadCiphertext (R : Type*) (d : ℕ) where
  /-- Constant-degree component `c₀`. -/
  c0 : Negacyclic R d
  /-- Linear-degree component `c₁`. -/
  c1 : Negacyclic R d
  /-- Quadratic-degree component `c₂`. -/
  c2 : Negacyclic R d

namespace QuadCiphertext

/-- Apply a ring homomorphism `f` componentwise to a degree-2 ciphertext. -/
@[expose] def map {R S : Type*} [CommRing R] [CommRing S] {d : ℕ}
    (f : Negacyclic R d →+* Negacyclic S d) (qct : QuadCiphertext R d) :
    QuadCiphertext S d where
  c0 := f qct.c0
  c1 := f qct.c1
  c2 := f qct.c2

/-- Quadratic decryption phase `c0 + c1 * s + c2 * s ^ 2` under secret `s`. -/
@[expose] def phase {R : Type*} [CommRing R] {d : ℕ} (s : Negacyclic R d)
    (qct : QuadCiphertext R d) : Negacyclic R d :=
  qct.c0 + qct.c1 * s + qct.c2 * s ^ 2

end QuadCiphertext

/-- Coefficientwise nearest-integer scaling `p ↦ round ((t : ℚ) / q * p)` on `Negacyclic ℤ d`,
matching integer division `(2 * t * x + q) / (2 * q)` via `ZMod.round_scale_eq_div`. -/
@[expose] def roundScalePoly (t q : ℕ) {d : ℕ} (p : Negacyclic ℤ d) : Negacyclic ℤ d :=
  Negacyclic.ofCoeffs fun i => round ((t : ℚ) / (q : ℚ) * (p.coeffs i : ℚ))

@[simp] theorem coeffs_roundScalePoly (t q : ℕ) {d : ℕ} (p : Negacyclic ℤ d) (i : Fin d) :
    (roundScalePoly t q p).coeffs i = round ((t : ℚ) / (q : ℚ) * (p.coeffs i : ℚ)) := rfl

/-- Exact integer BFV tensor product scaled by `t / q` and rounded componentwise: lifts
`ct₁, ct₂` to `(-q/2, q/2]`, forms `(b₁ b₂, -(a₁ b₂ + a₂ b₁), a₁ a₂)`, and applies
`roundScalePoly t q`. -/
@[expose] def tensorMulInt (t q : ℕ) {d : ℕ} (ct₁ ct₂ : Ciphertext d q) :
    QuadCiphertext ℤ d :=
  let a₁ := centerLiftPoly ct₁.mask
  let b₁ := centerLiftPoly ct₁.body
  let a₂ := centerLiftPoly ct₂.mask
  let b₂ := centerLiftPoly ct₂.body
  { c0 := roundScalePoly t q (b₁ * b₂)
    c1 := roundScalePoly t q (-(a₁ * b₂ + a₂ * b₁))
    c2 := roundScalePoly t q (a₁ * a₂) }

/-- BFV tensor multiplication reducing `tensorMulInt t q ct₁ ct₂` modulo `q`. -/
@[expose] def tensorMul (t : ℕ) {d q : ℕ} (ct₁ ct₂ : Ciphertext d q) :
    QuadCiphertext (ZMod q) d :=
  (tensorMulInt t q ct₁ ct₂).map castPoly

/-- Closed-form Fan–Vercauteren `ℓ_∞` noise bound for `tensorMul`: linear in `B₁ + B₂` with factor
`d * (t * B_K + (t - 1))` (where `B_K = (d * B_s + 3) / 2`), scale-suppressed quadratic term
`(t / q) * d * B₁ * B₂`, remainder wrap penalty `2 * r_t * d * (t - 1) * (1 + B_K)` (vanishing when
`t ∣ q`), plus rounding error `(1/2) * (1 + d * B_s + d^2 * B_s^2)`. -/
@[expose] noncomputable def tensorNoiseBound (d t q B_s B₁ B₂ : ℕ) : ℝ :=
  let B_K : ℕ := (d * B_s + 3) / 2
  (d : ℝ) * ((t : ℝ) * (B_K : ℝ) + ((t - 1 : ℕ) : ℝ)) * ((B₁ : ℝ) + (B₂ : ℝ)) +
    ((t : ℝ) / (q : ℝ)) * ((d : ℝ) * (B₁ : ℝ) * (B₂ : ℝ)) +
    2 * (rem q t : ℝ) * (d : ℝ) * ((t - 1 : ℕ) : ℝ) * (1 + (B_K : ℝ)) +
    (1 / 2 : ℝ) * (1 + (d : ℝ) * (B_s : ℝ) + ((d : ℝ) ^ 2) * ((B_s : ℝ) ^ 2))

private theorem abs_mul_real_le {d α β : ℕ} {a b : Negacyclic ℤ d}
    (ha : ∀ i, |a.coeffs i| ≤ α) (hb : ∀ i, |b.coeffs i| ≤ β) (i : Fin d) :
    |((a * b).coeffs i : ℝ)| ≤ (d : ℝ) * (α : ℝ) * (β : ℝ) := by
  exact_mod_cast (show |(a * b).coeffs i| ≤ (d : ℤ) * (α : ℤ) * (β : ℤ) by
    simpa only [Negacyclic.coeffs_mul] using abs_negacyclicMul_le ha hb i)

private theorem two_mul_abs_roundScale_error_le {q : ℕ} (hq : 0 < q) (t : ℕ) (x : ℤ) :
    2 * |(q : ℤ) * round ((t : ℚ) / (q : ℚ) * (x : ℚ)) - (t : ℤ) * x| ≤ (q : ℤ) := by
  have hq_pos : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq
  have hq_ne : (q : ℚ) ≠ 0 := hq_pos.ne'
  have h1 := abs_sub_round ((t : ℚ) / (q : ℚ) * (x : ℚ))
  rw [abs_sub_comm] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℚ) ≤ 2 * (q : ℚ) by positivity)
  have hrewrite : 2 * (q : ℚ) * |(round ((t : ℚ) / (q : ℚ) * (x : ℚ)) : ℚ) -
      (t : ℚ) / (q : ℚ) * (x : ℚ)| =
      2 * |((q : ℤ) * round ((t : ℚ) / (q : ℚ) * (x : ℚ)) - (t : ℤ) * x : ℚ)| := by
    rw [mul_assoc, ← abs_of_pos hq_pos, ← abs_mul]
    congr 2
    rw [abs_of_pos hq_pos]
    field_simp [hq_ne]
    push_cast
    ring
  rw [hrewrite] at h2
  have hq_rat : 2 * |((q : ℤ) * round ((t : ℚ) / (q : ℚ) * (x : ℚ)) - (t : ℤ) * x : ℚ)| ≤
      (q : ℚ) := by
    linarith
  exact_mod_cast hq_rat

/-- Ciphertext phase carry quotient existence and `ℓ_∞` bound: any ciphertext with phase
`Δ • plainLift m + v (mod q)` and `2 * ‖v‖_∞ < q` satisfies the exact integer identity
`centerLiftPoly ct.body - centerLiftPoly ct.mask * s = Δ • plainLift m + v + q • K` with
`‖K‖_∞ ≤ (d * B_s + 3) / 2`. -/
theorem phaseCarry_exists_and_bound {d t q B_s B_v : ℕ} [NeZero t] [NeZero q]
    (s : Negacyclic ℤ d) (hs : ∀ i : Fin d, |s.coeffs i| ≤ B_s)
    (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d) (v : Negacyclic ℤ d)
    (hph : ct.phase (castPoly s) = castPoly ((delta q t : ℤ) • plainLift m + v))
    (hv : ∀ i : Fin d, |v.coeffs i| ≤ B_v) (hB : 2 * B_v < q) :
    ∃ K : Negacyclic ℤ d,
      centerLiftPoly ct.body - centerLiftPoly ct.mask * s =
        (delta q t : ℤ) • plainLift m + v + (q : ℤ) • K ∧
      ∀ i : Fin d, |K.coeffs i| ≤ ((d * B_s + 3) / 2 : ℕ) := by
  have hq_pos : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr (NeZero.pos q)
  obtain ⟨K, hK_eq⟩ := exists_quot_of_castPoly_eq q
    (centerLiftPoly ct.body - centerLiftPoly ct.mask * s)
    ((delta q t : ℤ) • plainLift m + v) (by
      rw [map_sub, map_mul, castPoly_centerLiftPoly, castPoly_centerLiftPoly]
      exact hph)
  refine ⟨K, hK_eq, fun i => ?_⟩
  have hqK : (q : ℤ) * K.coeffs i = (centerLiftPoly ct.body).coeffs i -
      (centerLiftPoly ct.mask * s).coeffs i - (delta q t : ℤ) * (plainLift m).coeffs i -
      v.coeffs i := by
    have hi := congrArg (fun p : Negacyclic ℤ d => p.coeffs i) hK_eq
    simp only [Negacyclic.coeffs_sub, Negacyclic.coeffs_add, Negacyclic.coeffs_smul,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    linarith
  have hq2 : (2 : ℤ) * ((q / 2 : ℕ) : ℤ) ≤ (q : ℤ) := by exact_mod_cast Nat.mul_div_le q 2
  have hb : 2 * |(centerLiftPoly ct.body).coeffs i| ≤ (q : ℤ) := by
    linarith [abs_centerLiftPoly_le ct.body i]
  have has : 2 * |(centerLiftPoly ct.mask * s).coeffs i| ≤ (q : ℤ) * (d : ℤ) * (B_s : ℤ) := by
    have h1 : |(centerLiftPoly ct.mask * s).coeffs i| ≤ (d : ℤ) * (q / 2 : ℕ) * (B_s : ℤ) := by
      simpa only [Negacyclic.coeffs_mul] using
        abs_negacyclicMul_le (abs_centerLiftPoly_le ct.mask) hs i
    have h3 := mul_le_mul_of_nonneg_right hq2 (Int.natCast_nonneg (d * B_s))
    rw [Nat.cast_mul] at h3
    nlinarith
  have hdm : |(delta q t : ℤ) * (plainLift m).coeffs i| ≤ (q : ℤ) := by
    rw [abs_of_nonneg (mul_nonneg (Int.natCast_nonneg _) (plainLift_nonneg m i))]
    have h1 := mul_le_mul_of_nonneg_left (plainLift_le m i) (Int.natCast_nonneg (delta q t))
    have h2 : (delta q t : ℤ) * (t - 1 : ℕ) ≤ (q : ℤ) := by
      exact_mod_cast ((Nat.mul_le_mul_left _ (Nat.sub_le t 1)).trans (Nat.div_mul_le_self q t))
    linarith
  have hv_lt : 2 * |v.coeffs i| < (q : ℤ) := by
    have hB' : (2 : ℤ) * (B_v : ℤ) < (q : ℤ) := by exact_mod_cast hB
    linarith [hv i]
  have htri : (q : ℤ) * |K.coeffs i| ≤ |(centerLiftPoly ct.body).coeffs i| +
      |(centerLiftPoly ct.mask * s).coeffs i| + |(delta q t : ℤ) * (plainLift m).coeffs i| +
      |v.coeffs i| := by
    rw [← abs_of_pos hq_pos, ← abs_mul, hqK]
    linarith [abs_sub ((centerLiftPoly ct.body).coeffs i - (centerLiftPoly ct.mask * s).coeffs i -
        (delta q t : ℤ) * (plainLift m).coeffs i) (v.coeffs i),
      abs_sub ((centerLiftPoly ct.body).coeffs i - (centerLiftPoly ct.mask * s).coeffs i)
        ((delta q t : ℤ) * (plainLift m).coeffs i),
      abs_sub ((centerLiftPoly ct.body).coeffs i) ((centerLiftPoly ct.mask * s).coeffs i)]
  have h2K : 2 * |K.coeffs i| < ((d * B_s + 4 : ℕ) : ℤ) := by
    have h2qK : (q : ℤ) * (2 * |K.coeffs i|) < (q : ℤ) * ((d * B_s + 4 : ℕ) : ℤ) := by
      push_cast
      linarith
    nlinarith
  have hcoe : ((K.coeffs i).natAbs : ℤ) = |K.coeffs i| := Int.natCast_natAbs _
  rw [← hcoe]
  exact Int.ofNat_le.mpr (by omega)

/-- Integer wrap-around decomposition for plaintext multiplication:
`plainLift m₁ * plainLift m₂ = plainLift (m₁ * m₂) + t • W` with `‖W‖_∞ ≤ d * (t - 1)`. -/
theorem plainMulWrap_exists {d t : ℕ} [NeZero t] (m₁ m₂ : Negacyclic (ZMod t) d) :
    ∃ W : Negacyclic ℤ d,
      plainLift m₁ * plainLift m₂ = plainLift (m₁ * m₂) + (t : ℤ) • W ∧
      ∀ i : Fin d, |W.coeffs i| ≤ (d * (t - 1) : ℕ) := by
  have ht_pos : 0 < t := NeZero.pos t
  obtain ⟨W, hW_eq⟩ := exists_quot_of_castPoly_eq t
    (plainLift m₁ * plainLift m₂) (plainLift (m₁ * m₂)) (by
      rw [map_mul, castPoly_plainLift, castPoly_plainLift, castPoly_plainLift])
  refine ⟨W, hW_eq, fun i => ?_⟩
  have hd_pos : 1 ≤ d := Fin.pos i
  have htW : (t : ℤ) * W.coeffs i =
      (plainLift m₁ * plainLift m₂).coeffs i - (plainLift (m₁ * m₂)).coeffs i := by
    have hi := congrArg (fun p : Negacyclic ℤ d => p.coeffs i) hW_eq
    simp only [Negacyclic.coeffs_add, Negacyclic.coeffs_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at hi
    linarith
  have hprod : |(plainLift m₁ * plainLift m₂).coeffs i| ≤
      (d : ℤ) * (t - 1 : ℕ) * (t - 1 : ℕ) := by
    simpa only [Negacyclic.coeffs_mul] using
      abs_negacyclicMul_le (abs_plainLift_le m₁) (abs_plainLift_le m₂) i
  have hmp_lo := plainLift_nonneg (m₁ * m₂) i
  have hmp_hi := plainLift_le (m₁ * m₂) i
  have hpb := abs_le.mp hprod
  have hbound : |(t : ℤ) * W.coeffs i| ≤ (t : ℤ) * ((d * (t - 1) : ℕ) : ℤ) := by
    rw [htW, abs_le]
    have h1 : (d : ℤ) * (t - 1 : ℕ) * (t - 1 : ℕ) + (t - 1 : ℕ) ≤
        (t : ℤ) * ((d * (t - 1) : ℕ) : ℤ) := by
      have hstep : d * (t - 1) + 1 ≤ d * t := by
        have hdt : d * (t - 1) + d = d * t := by
          rw [← mul_add_one, show t - 1 + 1 = t by omega]
        omega
      exact_mod_cast (calc d * (t - 1) * (t - 1) + (t - 1) = (d * (t - 1) + 1) * (t - 1) := by ring
        _ ≤ (d * t) * (t - 1) := Nat.mul_le_mul_right _ hstep
        _ = t * (d * (t - 1)) := by ring)
    constructor <;> linarith
  rw [abs_mul, abs_of_pos (Int.natCast_pos.mpr ht_pos)] at hbound
  exact le_of_mul_le_mul_left hbound (Int.natCast_pos.mpr ht_pos)

/-- Quadratic rounding-error `ℓ_∞` bound: if `2 * ‖δ_r‖_∞ ≤ q` for `r ∈ {0, 1, 2}` and
`‖s‖_∞ ≤ B_s`, then `2 * ‖δ₀ + δ₁ s + δ₂ s^2‖_∞ ≤ q * (1 + d * B_s + d^2 * B_s^2)`. -/
theorem roundError_quad_bound {d q B_s : ℕ}
    (s : Negacyclic ℤ d) (hs : ∀ i : Fin d, |s.coeffs i| ≤ B_s)
    (δ₀ δ₁ δ₂ : Negacyclic ℤ d)
    (hδ₀ : ∀ i : Fin d, 2 * |δ₀.coeffs i| ≤ (q : ℤ))
    (hδ₁ : ∀ i : Fin d, 2 * |δ₁.coeffs i| ≤ (q : ℤ))
    (hδ₂ : ∀ i : Fin d, 2 * |δ₂.coeffs i| ≤ (q : ℤ)) (i : Fin d) :
    2 * |(δ₀ + δ₁ * s + δ₂ * s ^ 2).coeffs i| ≤
      (q : ℤ) * (1 + (d : ℤ) * (B_s : ℤ) + (d : ℤ) ^ 2 * (B_s : ℤ) ^ 2) := by
  have h2δ (δ : Negacyclic ℤ d) (hδ : ∀ j, 2 * |δ.coeffs j| ≤ (q : ℤ)) (j : Fin d) :
      |((2 : ℤ) • δ).coeffs j| ≤ (q : ℕ) := by
    simp only [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
      abs_of_pos (by decide : (0 : ℤ) < 2)]
    exact hδ j
  have hs2 : ∀ j : Fin d, |(s ^ 2).coeffs j| ≤ (d * B_s ^ 2 : ℕ) := fun j => by
    rw [sq]
    simpa only [Negacyclic.coeffs_mul, sq, Nat.cast_mul, mul_assoc] using
      abs_negacyclicMul_le hs hs j
  have hterm1 : 2 * |(δ₁ * s).coeffs i| ≤ (q : ℤ) * ((d : ℤ) * (B_s : ℤ)) := by
    have h := abs_negacyclicMul_le (h2δ δ₁ hδ₁) hs i
    have hsmul : ((2 : ℤ) • δ₁ * s).coeffs i = 2 * (δ₁ * s).coeffs i := by
      rw [smul_mul_assoc, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul]
    rw [← Negacyclic.coeffs_mul, hsmul, abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)] at h
    linarith
  have hterm2 : 2 * |(δ₂ * s ^ 2).coeffs i| ≤ (q : ℤ) * ((d : ℤ) ^ 2 * (B_s : ℤ) ^ 2) := by
    have h := abs_negacyclicMul_le (h2δ δ₂ hδ₂) hs2 i
    have hsmul : ((2 : ℤ) • δ₂ * s ^ 2).coeffs i = 2 * (δ₂ * s ^ 2).coeffs i := by
      rw [smul_mul_assoc, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul]
    rw [← Negacyclic.coeffs_mul, hsmul, abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)] at h
    push_cast at h
    linarith
  have htri : |(δ₀ + δ₁ * s + δ₂ * s ^ 2).coeffs i| ≤
      |δ₀.coeffs i| + |(δ₁ * s).coeffs i| + |(δ₂ * s ^ 2).coeffs i| := by
    simp only [Negacyclic.coeffs_add, Pi.add_apply]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have := hδ₀ i
  linarith

/-- Exact algebraic decomposition of the `q`-scaled tensor-product invariant noise polynomial
`q • v_tensor` in terms of message wraps, ciphertext carries, noise cross-terms, and componentwise
rounding residuals. -/
theorem tensorMul_scaled_noise_eq {d t q : ℕ}
    (s a₁ b₁ a₂ b₂ M₁ M₂ M_prod v₁ v₂ K₁ K₂ W c₀ c₁ c₂ : Negacyclic ℤ d)
    (hK₁ : b₁ - a₁ * s = (delta q t : ℤ) • M₁ + v₁ + (q : ℤ) • K₁)
    (hK₂ : b₂ - a₂ * s = (delta q t : ℤ) • M₂ + v₂ + (q : ℤ) • K₂)
    (hW : M₁ * M₂ = M_prod + (t : ℤ) • W) :
    let δ₀ := (q : ℤ) • c₀ - (t : ℤ) • (b₁ * b₂)
    let δ₁ := (q : ℤ) • c₁ - (t : ℤ) • (-(a₁ * b₂ + a₂ * b₁))
    let δ₂ := (q : ℤ) • c₂ - (t : ℤ) • (a₁ * a₂)
    let k_prod := W + M₁ * K₂ + M₂ * K₁ + (t : ℤ) • (K₁ * K₂)
    let v_tensor := (c₀ + c₁ * s + c₂ * s ^ 2) - (delta q t : ℤ) • M_prod - (q : ℤ) • k_prod
    (q : ℤ) • v_tensor =
      -((q : ℤ) • ((rem q t : ℤ) • W)) -
      (rem q t : ℤ) • ((delta q t : ℤ) • (M₁ * M₂)) +
      (t : ℤ) • ((delta q t : ℤ) • (M₁ * v₂ + M₂ * v₁)) +
      (t : ℤ) • (v₁ * v₂) -
      (q : ℤ) • ((rem q t : ℤ) • (M₁ * K₂ + M₂ * K₁)) +
      (q : ℤ) • ((t : ℤ) • (v₁ * K₂ + v₂ * K₁)) +
      (δ₀ + δ₁ * s + δ₂ * s ^ 2) := by
  dsimp only
  have hqt : (t : ℤ) * (delta q t : ℤ) + (rem q t : ℤ) = (q : ℤ) := by
    exact_mod_cast Nat.div_add_mod q t
  have hqt_poly : algebraMap ℤ (Negacyclic ℤ d) (q : ℤ) =
      algebraMap ℤ (Negacyclic ℤ d) (t : ℤ) * algebraMap ℤ (Negacyclic ℤ d) (delta q t : ℤ) +
        algebraMap ℤ (Negacyclic ℤ d) (rem q t : ℤ) := by
    rw [← map_mul, ← map_add, hqt]
  have hC : b₁ * b₂ + -(a₁ * b₂ + a₂ * b₁) * s + a₁ * a₂ * s ^ 2 =
      (algebraMap ℤ (Negacyclic ℤ d) (delta q t : ℤ) * M₁ + v₁ +
          algebraMap ℤ (Negacyclic ℤ d) (q : ℤ) * K₁) *
        (algebraMap ℤ (Negacyclic ℤ d) (delta q t : ℤ) * M₂ + v₂ +
          algebraMap ℤ (Negacyclic ℤ d) (q : ℤ) * K₂) := by
    simp only [← Algebra.smul_def, ← hK₁, ← hK₂]
    ring
  have hW' : M₁ * M₂ = M_prod + algebraMap ℤ (Negacyclic ℤ d) (t : ℤ) * W := by
    simpa only [Algebra.smul_def] using hW
  simp only [Algebra.smul_def]
  linear_combination algebraMap ℤ (Negacyclic ℤ d) (t : ℤ) * hC +
    algebraMap ℤ (Negacyclic ℤ d) (q : ℤ) * algebraMap ℤ (Negacyclic ℤ d) (delta q t : ℤ) * hW' +
    (-(algebraMap ℤ (Negacyclic ℤ d) (delta q t : ℤ) * (M₁ * M₂)) -
      algebraMap ℤ (Negacyclic ℤ d) (q : ℤ) * (W + M₁ * K₂ + M₂ * K₁)) * hqt_poly

private theorem abs_lin7_le (x₁ x₂ x₃ x₄ x₅ x₆ x₇ : ℝ) :
    |-x₁ - x₂ + x₃ + x₄ - x₅ + x₆ + x₇| ≤
      |x₁| + |x₂| + |x₃| + |x₄| + |x₅| + |x₆| + |x₇| := by
  have h1 := abs_add_le (-x₁ - x₂ + x₃ + x₄ - x₅ + x₆) x₇
  have h2 := abs_add_le (-x₁ - x₂ + x₃ + x₄ - x₅) x₆
  have h3 := abs_sub (-x₁ - x₂ + x₃ + x₄) x₅
  have h4 := abs_add_le (-x₁ - x₂ + x₃) x₄
  have h5 := abs_add_le (-x₁ - x₂) x₃
  have h6 := abs_sub (-x₁) x₂
  rw [abs_neg] at h6
  linarith

private theorem abs_mul_add_le {c x y A B : ℝ} (hc : 0 ≤ c) (hx : |x| ≤ A) (hy : |y| ≤ B) :
    |c * (x + y)| ≤ c * (A + B) := by
  rw [abs_mul, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left ((abs_add_le x y).trans (add_le_add hx hy)) hc

/-- Converts the exact `q`-scaled tensor noise equation from `tensorMul_scaled_noise_eq` together
with componentwise `ℓ_∞` bounds on `M₁, M₂, v₁, v₂, K₁, K₂, W` and the quadratic rounding residual
`roundErr` into the closed-form real bound `|(v_tensor.coeffs i : ℝ)| ≤ tensorNoiseBound`. -/
theorem tensorMul_noise_bound_of_scaled_eq {d t q B_s B₁ B₂ : ℕ} [NeZero q]
    {M₁ M₂ v₁ v₂ K₁ K₂ W roundErr v_tensor : Negacyclic ℤ d}
    (hM₁ : ∀ i : Fin d, |M₁.coeffs i| ≤ (t - 1 : ℕ))
    (hM₂ : ∀ i : Fin d, |M₂.coeffs i| ≤ (t - 1 : ℕ))
    (hv₁ : ∀ i : Fin d, |v₁.coeffs i| ≤ B₁) (hv₂ : ∀ i : Fin d, |v₂.coeffs i| ≤ B₂)
    (hK₁ : ∀ i : Fin d, |K₁.coeffs i| ≤ ((d * B_s + 3) / 2 : ℕ))
    (hK₂ : ∀ i : Fin d, |K₂.coeffs i| ≤ ((d * B_s + 3) / 2 : ℕ))
    (hW : ∀ i : Fin d, |W.coeffs i| ≤ (d * (t - 1) : ℕ))
    (hround : ∀ i : Fin d, 2 * |roundErr.coeffs i| ≤
      (q : ℤ) * (1 + (d : ℤ) * (B_s : ℤ) + (d : ℤ) ^ 2 * (B_s : ℤ) ^ 2))
    (hqv : (q : ℤ) • v_tensor =
      -((q : ℤ) • ((rem q t : ℤ) • W)) -
      (rem q t : ℤ) • ((delta q t : ℤ) • (M₁ * M₂)) +
      (t : ℤ) • ((delta q t : ℤ) • (M₁ * v₂ + M₂ * v₁)) +
      (t : ℤ) • (v₁ * v₂) -
      (q : ℤ) • ((rem q t : ℤ) • (M₁ * K₂ + M₂ * K₁)) +
      (q : ℤ) • ((t : ℤ) • (v₁ * K₂ + v₂ * K₁)) +
      roundErr) (i : Fin d) :
    |(v_tensor.coeffs i : ℝ)| ≤ tensorNoiseBound d t q B_s B₁ B₂ := by
  have hq_real : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hround_r : (2 : ℝ) * |(roundErr.coeffs i : ℝ)| ≤
      (q : ℝ) * (1 + (d : ℝ) * (B_s : ℝ) + (d : ℝ) ^ 2 * (B_s : ℝ) ^ 2) := by
    exact_mod_cast hround i
  have hW_real : |(W.coeffs i : ℝ)| ≤ (d : ℝ) * ((t - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by
      simpa only [Nat.cast_mul] using hW i : |W.coeffs i| ≤ (d : ℤ) * (t - 1 : ℕ))
  have htDelta_le : (t : ℝ) * (delta q t : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.mul_div_le q t
  have hDelta_tm1_le : (delta q t : ℝ) * ((t - 1 : ℕ) : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast ((Nat.mul_le_mul_left _ (Nat.sub_le t 1)).trans (Nat.div_mul_le_self q t))
  have h1 : |(q : ℝ) * ((rem q t : ℝ) * (W.coeffs i : ℝ))| ≤
      (q : ℝ) * (rem q t : ℝ) * (d : ℝ) * ((t - 1 : ℕ) : ℝ) := by
    rw [abs_mul, abs_mul, abs_of_pos hq_real, abs_of_nonneg (Nat.cast_nonneg _)]
    nlinarith [mul_le_mul_of_nonneg_left hW_real (by positivity : (0 : ℝ) ≤ q * rem q t)]
  have h2 : |(rem q t : ℝ) * ((delta q t : ℝ) * ((M₁ * M₂).coeffs i : ℝ))| ≤
      (q : ℝ) * (rem q t : ℝ) * (d : ℝ) * ((t - 1 : ℕ) : ℝ) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
    have s1 := mul_le_mul_of_nonneg_left (abs_mul_real_le hM₁ hM₂ i)
      (by positivity : (0 : ℝ) ≤ rem q t * delta q t)
    have s2 := mul_le_mul_of_nonneg_left hDelta_tm1_le
      (by positivity : (0 : ℝ) ≤ (rem q t : ℝ) * d * (t - 1 : ℕ))
    linarith
  have h3 : |(t : ℝ) * ((delta q t : ℝ) * (((M₁ * v₂).coeffs i : ℝ) + ((M₂ * v₁).coeffs i : ℝ)))| ≤
      (q : ℝ) * (d : ℝ) * ((t - 1 : ℕ) : ℝ) * ((B₁ : ℝ) + (B₂ : ℝ)) := by
    rw [← mul_assoc]
    have s1 := abs_mul_add_le (by positivity : (0 : ℝ) ≤ (t : ℝ) * delta q t)
      (abs_mul_real_le hM₁ hv₂ i) (abs_mul_real_le hM₂ hv₁ i)
    have s2 := mul_le_mul_of_nonneg_right htDelta_le
      (by positivity : (0 : ℝ) ≤ (d : ℝ) * (t - 1 : ℕ) * (B₁ + B₂))
    linarith
  have h4 : |(t : ℝ) * ((v₁ * v₂).coeffs i : ℝ)| ≤ (t : ℝ) * ((d : ℝ) * (B₁ : ℝ) * (B₂ : ℝ)) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg t)]
    exact mul_le_mul_of_nonneg_left (abs_mul_real_le hv₁ hv₂ i) (Nat.cast_nonneg t)
  have h5 : |(q : ℝ) * ((rem q t : ℝ) * (((M₁ * K₂).coeffs i : ℝ) + ((M₂ * K₁).coeffs i : ℝ)))| ≤
      (q : ℝ) * (2 * (rem q t : ℝ) * (d : ℝ) * ((t - 1 : ℕ) : ℝ) *
        (((d * B_s + 3) / 2 : ℕ) : ℝ)) := by
    rw [← mul_assoc]
    linarith [abs_mul_add_le (by positivity : (0 : ℝ) ≤ (q : ℝ) * rem q t)
      (abs_mul_real_le hM₁ hK₂ i) (abs_mul_real_le hM₂ hK₁ i)]
  have h6 : |(q : ℝ) * ((t : ℝ) * (((v₁ * K₂).coeffs i : ℝ) + ((v₂ * K₁).coeffs i : ℝ)))| ≤
      (q : ℝ) * ((d : ℝ) * (t : ℝ) * (((d * B_s + 3) / 2 : ℕ) : ℝ) * ((B₁ : ℝ) + (B₂ : ℝ))) := by
    rw [← mul_assoc]
    linarith [abs_mul_add_le (by positivity : (0 : ℝ) ≤ (q : ℝ) * t)
      (abs_mul_real_le hv₁ hK₂ i) (abs_mul_real_le hv₂ hK₁ i)]
  have hi := congrArg (fun p : Negacyclic ℤ d => (p.coeffs i : ℝ)) hqv
  simp only [Negacyclic.coeffs_add, Negacyclic.coeffs_sub, Negacyclic.coeffs_neg,
    Negacyclic.coeffs_smul, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
    smul_eq_mul, Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_mul, Int.cast_natCast] at hi
  have htotal : (q : ℝ) * |(v_tensor.coeffs i : ℝ)| ≤
      (q : ℝ) * tensorNoiseBound d t q B_s B₁ B₂ := by
    rw [show (q : ℝ) * |(v_tensor.coeffs i : ℝ)| = |(q : ℝ) * (v_tensor.coeffs i : ℝ)| by
      rw [abs_mul, abs_of_pos hq_real], hi]
    refine (abs_lin7_le _ _ _ _ _ _ _).trans ?_
    unfold tensorNoiseBound
    have hq_cancel : (q : ℝ) * ((t : ℝ) / (q : ℝ) * ((d : ℝ) * (B₁ : ℝ) * (B₂ : ℝ))) =
        (t : ℝ) * ((d : ℝ) * (B₁ : ℝ) * (B₂ : ℝ)) := by field_simp
    linarith
  exact le_of_mul_le_mul_left htotal hq_real

/-- BFV tensor multiplication phase identity and closed-form noise bound: the rounded integer
tensor triple `c = tensorMulInt t q ct₁ ct₂` satisfies the exact integer equation
`c.phase s = Δ • plainLift (m₁ * m₂) + v_tensor + q • k_prod` with
`‖v_tensor‖_∞ ≤ tensorNoiseBound d t q B_s B₁ B₂`. -/
theorem tensorMul_phase_and_noise_le {d t q B_s B₁ B₂ : ℕ} [NeZero t] [NeZero q]
    (s : Negacyclic ℤ d) (hs : ∀ i : Fin d, |s.coeffs i| ≤ B_s)
    (ct₁ ct₂ : Ciphertext d q) (m₁ m₂ : Negacyclic (ZMod t) d) (v₁ v₂ : Negacyclic ℤ d)
    (hph₁ : ct₁.phase (castPoly s) = castPoly ((delta q t : ℤ) • plainLift m₁ + v₁))
    (hph₂ : ct₂.phase (castPoly s) = castPoly ((delta q t : ℤ) • plainLift m₂ + v₂))
    (hv₁ : ∀ i : Fin d, |v₁.coeffs i| ≤ B₁) (hv₂ : ∀ i : Fin d, |v₂.coeffs i| ≤ B₂)
    (hB₁ : 2 * B₁ < q) (hB₂ : 2 * B₂ < q) :
    let c := tensorMulInt t q ct₁ ct₂
    ∃ v_tensor k_prod : Negacyclic ℤ d,
      c.phase s = (delta q t : ℤ) • plainLift (m₁ * m₂) + v_tensor + (q : ℤ) • k_prod ∧
      (tensorMul t ct₁ ct₂).phase (castPoly s) =
        castPoly ((delta q t : ℤ) • plainLift (m₁ * m₂) + v_tensor) ∧
      ∀ i : Fin d, |(v_tensor.coeffs i : ℝ)| ≤ tensorNoiseBound d t q B_s B₁ B₂ := by
  have hq_pos : 0 < q := NeZero.pos q
  obtain ⟨K₁, hK₁_eq, hK₁_bd⟩ := phaseCarry_exists_and_bound s hs ct₁ m₁ v₁ hph₁ hv₁ hB₁
  obtain ⟨K₂, hK₂_eq, hK₂_bd⟩ := phaseCarry_exists_and_bound s hs ct₂ m₂ v₂ hph₂ hv₂ hB₂
  obtain ⟨W, hW_eq, hW_bd⟩ := plainMulWrap_exists m₁ m₂
  let c := tensorMulInt t q ct₁ ct₂
  let k_prod := W + plainLift m₁ * K₂ + plainLift m₂ * K₁ + (t : ℤ) • (K₁ * K₂)
  let v_tensor := c.phase s - (delta q t : ℤ) • plainLift (m₁ * m₂) - (q : ℤ) • k_prod
  have hint_eq : c.phase s =
      (delta q t : ℤ) • plainLift (m₁ * m₂) + v_tensor + (q : ℤ) • k_prod := by
    simp only [v_tensor]
    abel
  have hmod_eq : (tensorMul t ct₁ ct₂).phase (castPoly s) =
      castPoly ((delta q t : ℤ) • plainLift (m₁ * m₂) + v_tensor) := by
    have hcast := congrArg (castPoly (q := q)) hint_eq
    simpa only [QuadCiphertext.phase, QuadCiphertext.map, tensorMul, map_add, map_mul, map_pow,
      castPoly_smul_self, add_zero] using hcast
  have hqv := tensorMul_scaled_noise_eq s (centerLiftPoly ct₁.mask) (centerLiftPoly ct₁.body)
    (centerLiftPoly ct₂.mask) (centerLiftPoly ct₂.body) (plainLift m₁) (plainLift m₂)
    (plainLift (m₁ * m₂)) v₁ v₂ K₁ K₂ W c.c0 c.c1 c.c2 hK₁_eq hK₂_eq hW_eq
  have hδ_bd (C : Negacyclic ℤ d) (j : Fin d) :
      2 * |((q : ℤ) • roundScalePoly t q C - (t : ℤ) • C).coeffs j| ≤ (q : ℤ) := by
    simpa only [Negacyclic.coeffs_sub, Negacyclic.coeffs_smul, coeffs_roundScalePoly,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using
      two_mul_abs_roundScale_error_le hq_pos t (C.coeffs j)
  exact ⟨v_tensor, k_prod, hint_eq, hmod_eq,
    tensorMul_noise_bound_of_scaled_eq (abs_plainLift_le m₁) (abs_plainLift_le m₂)
      hv₁ hv₂ hK₁_bd hK₂_bd hW_bd
      (roundError_quad_bound s hs _ _ _ (hδ_bd _) (hδ_bd _) (hδ_bd _)) hqv⟩

/-! ### Unscaled Relinearization, Multiplication, and Automorphism Key-Switching -/

/-- Unscaled BFV key-switching key predicate: unlike BGV, BFV KSK errors carry no `t` factor
(`(ksk.entries j).phase s = 2^(j * b) • s_in + castPoly (e_int j)`), because plaintexts sit in the
MSBs (`Δ • m`) while noise sits in the LSBs. -/
@[expose] def IsKSK {d q ℓ : ℕ} (b : ℕ) (s s_in : Negacyclic (ZMod q) d)
    (ksk : KeySwitchKey d q ℓ) (e_int : Fin ℓ → Negacyclic ℤ d) : Prop :=
  ∀ j : Fin ℓ, (ksk.entries j).phase s = (2 ^ (j.val * b) : ZMod q) • s_in + castPoly (e_int j)

/-- BFV relinearization mapping a degree-2 ciphertext `(c0, c1, c2)` back to `Ciphertext d q` via
`Cslib.Crypto.RLWE.keySwitch` using an unscaled relinearization key `rlk` for `s^2 → s`. -/
@[expose] def relin {d q : ℕ} (b ℓ : ℕ) (rlk : KeySwitchKey d q ℓ)
    (qct : QuadCiphertext (ZMod q) d) : Ciphertext d q :=
  ⟨-qct.c1, qct.c0⟩ - keySwitch b ℓ rlk ⟨qct.c2, 0⟩

/-- Full BFV homomorphic multiplication: `tensorMul` followed by `relin`. -/
@[expose] def mul (t : ℕ) {d q : ℕ} (b ℓ : ℕ) (rlk : KeySwitchKey d q ℓ)
    (ct₁ ct₂ : Ciphertext d q) : Ciphertext d q :=
  relin b ℓ rlk (tensorMul t ct₁ ct₂)

/-- Exact phase identity and sharp `ℓ_∞` noise bound `≤ ℓ * d * (2^b - 1) * B_ksk` for unscaled
BFV relinearization via `Cslib.Crypto.RLWE.keySwitch`. -/
theorem relin_phase_and_noise_le {d q : ℕ} [NeZero q] (b ℓ B_ksk : ℕ)
    (hq : q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) d) (rlk : KeySwitchKey d q ℓ)
    (e_int : Fin ℓ → Negacyclic ℤ d) (hrlk : IsKSK b s (s ^ 2) rlk e_int)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk) (qct : QuadCiphertext (ZMod q) d) :
    let e_ks := polyDecomp b ℓ qct.c2 ⬝ᵥ e_int
    (relin b ℓ rlk qct).phase s = qct.phase s + castPoly e_ks ∧
      ∀ i : Fin d, |e_ks.coeffs i| ≤ (ℓ * d * (2 ^ b - 1) * B_ksk : ℕ) := by
  obtain ⟨hks_ph, hks_bd⟩ :=
    phase_keySwitch_noise_le b ℓ B_ksk hq s (s ^ 2) rlk e_int hrlk he ⟨qct.c2, 0⟩
  refine ⟨?_, fun i => by simpa only [Nat.cast_mul] using hks_bd i⟩
  rw [relin, Ciphertext.phase_sub, hks_ph]
  simp only [Ciphertext.phase, QuadCiphertext.phase]
  ring

/-- BFV multiplication + relinearization phase identity and closed-form noise bound: proves both
the exact integer tensor equation `c.phase s = Δ • plainLift (m₁ * m₂) + v_tensor + q • k_prod`
and the relinearized ciphertext phase `Δ • plainLift (m₁ * m₂) + v_mul` with
`‖v_mul‖_∞ ≤ tensorNoiseBound d t q B_s B₁ B₂ + ℓ * d * (2^b - 1) * B_ksk`. -/
theorem mul_phase_and_noise_le {d t q : ℕ} [NeZero t] [NeZero q]
    (b ℓ B_ksk B_s B₁ B₂ : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic ℤ d) (hs : ∀ i : Fin d, |s.coeffs i| ≤ B_s)
    (rlk : KeySwitchKey d q ℓ) (e_int : Fin ℓ → Negacyclic ℤ d)
    (hrlk : IsKSK b (castPoly s) ((castPoly s) ^ 2) rlk e_int)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (ct₁ ct₂ : Ciphertext d q) (m₁ m₂ : Negacyclic (ZMod t) d) (v₁ v₂ : Negacyclic ℤ d)
    (hph₁ : ct₁.phase (castPoly s) = castPoly ((delta q t : ℤ) • plainLift m₁ + v₁))
    (hph₂ : ct₂.phase (castPoly s) = castPoly ((delta q t : ℤ) • plainLift m₂ + v₂))
    (hv₁ : ∀ i : Fin d, |v₁.coeffs i| ≤ B₁) (hv₂ : ∀ i : Fin d, |v₂.coeffs i| ≤ B₂)
    (hB₁ : 2 * B₁ < q) (hB₂ : 2 * B₂ < q) :
    let c := tensorMulInt t q ct₁ ct₂
    ∃ v_tensor k_prod v_mul : Negacyclic ℤ d,
      c.phase s = (delta q t : ℤ) • plainLift (m₁ * m₂) + v_tensor + (q : ℤ) • k_prod ∧
      (mul t b ℓ rlk ct₁ ct₂).phase (castPoly s) =
        castPoly ((delta q t : ℤ) • plainLift (m₁ * m₂) + v_mul) ∧
      ∀ i : Fin d, |(v_mul.coeffs i : ℝ)| ≤
        tensorNoiseBound d t q B_s B₁ B₂ + ((ℓ * d * (2 ^ b - 1) * B_ksk : ℕ) : ℝ) := by
  obtain ⟨v_tensor, k_prod, hint_eq, hquad_ph, hv_tensor_bd⟩ :=
    tensorMul_phase_and_noise_le s hs ct₁ ct₂ m₁ m₂ v₁ v₂ hph₁ hph₂ hv₁ hv₂ hB₁ hB₂
  obtain ⟨hrelin_ph, hrelin_bd⟩ :=
    relin_phase_and_noise_le b ℓ B_ksk hq (castPoly s) rlk e_int hrlk he (tensorMul t ct₁ ct₂)
  let e_ks := polyDecomp b ℓ (tensorMul t ct₁ ct₂).c2 ⬝ᵥ e_int
  refine ⟨v_tensor, k_prod, v_tensor + e_ks, hint_eq, ?_, fun i => ?_⟩
  · rw [mul, hrelin_ph, hquad_ph, ← map_add, add_assoc]
  · have htri : |((v_tensor + e_ks).coeffs i : ℝ)| ≤
        |(v_tensor.coeffs i : ℝ)| + |(e_ks.coeffs i : ℝ)| := by
      simp only [Negacyclic.coeffs_add, Pi.add_apply, Int.cast_add]
      exact abs_add_le _ _
    have hks : |(e_ks.coeffs i : ℝ)| ≤ ((ℓ * d * (2 ^ b - 1) * B_ksk : ℕ) : ℝ) := by
      exact_mod_cast hrelin_bd i
    linarith [hv_tensor_bd i]

/-- BFV homomorphic multiplication decryption correctness: `mul t b ℓ rlk ct₁ ct₂` decrypts to
`m₁ * m₂` whenever the closed-form multiplication noise bound satisfies the decryption guard. -/
theorem decrypt_mul {d t q : ℕ} [NeZero t] [NeZero q]
    (b ℓ B_ksk B_s B₁ B₂ : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic ℤ d) (hs : ∀ i : Fin d, |s.coeffs i| ≤ B_s)
    (rlk : KeySwitchKey d q ℓ) (e_int : Fin ℓ → Negacyclic ℤ d)
    (hrlk : IsKSK b (castPoly s) ((castPoly s) ^ 2) rlk e_int)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (ct₁ ct₂ : Ciphertext d q) (m₁ m₂ : Negacyclic (ZMod t) d) (v₁ v₂ : Negacyclic ℤ d)
    (hph₁ : ct₁.phase (castPoly s) = castPoly ((delta q t : ℤ) • plainLift m₁ + v₁))
    (hph₂ : ct₂.phase (castPoly s) = castPoly ((delta q t : ℤ) • plainLift m₂ + v₂))
    (hv₁ : ∀ i : Fin d, |v₁.coeffs i| ≤ B₁) (hv₂ : ∀ i : Fin d, |v₂.coeffs i| ≤ B₂)
    (hB₁ : 2 * B₁ < q) (hB₂ : 2 * B₂ < q)
    (hdec : 2 * ((t : ℝ) * (tensorNoiseBound d t q B_s B₁ B₂ +
        ((ℓ * d * (2 ^ b - 1) * B_ksk : ℕ) : ℝ)) + (rem q t : ℝ) * ((t - 1 : ℕ) : ℝ)) <
        (q : ℝ)) :
    decrypt t (castPoly s) (mul t b ℓ rlk ct₁ ct₂) = m₁ * m₂ := by
  obtain ⟨_, _, v_mul, _, hph, hbd⟩ :=
    mul_phase_and_noise_le b ℓ B_ksk B_s B₁ B₂ hq s hs rlk e_int hrlk he
      ct₁ ct₂ m₁ m₂ v₁ v₂ hph₁ hph₂ hv₁ hv₂ hB₁ hB₂
  exact decrypt_correct_of_real_bound (castPoly s) _ (m₁ * m₂) v_mul hph hbd hdec

/-- BFV Galois automorphism key-switching phase identity and noise bound: when `Nat.Coprime k d`,
`automorphKeySwitch` evaluates `τ_k(m)` with additive noise
`‖v_aut‖_∞ ≤ B_v + ℓ * d * (2^b - 1) * B_ksk + r_t`. -/
theorem automorphKeySwitch_phase_and_noise_le {d t q : ℕ} [NeZero t] [NeZero q]
    (b ℓ B_ksk B_v : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
    (k : ℕ) (hk : Odd k) (hcop : Nat.Coprime k d)
    (s : Negacyclic (ZMod q) d) (autk : KeySwitchKey d q ℓ)
    (e_int : Fin ℓ → Negacyclic ℤ d)
    (hautk : IsKSK b s (galoisAutomorph k hk s) autk e_int)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d) (v : Negacyclic ℤ d)
    (hph : ct.phase s = castPoly ((delta q t : ℤ) • plainLift m + v))
    (hv : ∀ i : Fin d, |v.coeffs i| ≤ B_v) :
    ∃ v_aut : Negacyclic ℤ d,
      (automorphKeySwitch b ℓ k hk autk ct).phase s =
        castPoly ((delta q t : ℤ) • plainLift (galoisAutomorph k hk m) + v_aut) ∧
      ∀ i : Fin d, |v_aut.coeffs i| ≤ (B_v + ℓ * d * (2 ^ b - 1) * B_ksk + rem q t : ℕ) := by
  have ht_pos : 0 < t := NeZero.pos t
  obtain ⟨hks_ph, hks_bd⟩ :=
    phase_automorphKeySwitch_noise_le b ℓ B_ksk hq k hk s autk e_int hautk he ct
  let e_ks := polyDecomp b ℓ (galoisAutomorph k hk ct.mask) ⬝ᵥ e_int
  let m_tau := galoisAutomorph k hk m
  let m_tau_int := galoisAutomorph k hk (plainLift m)
  obtain ⟨w, hw_eq⟩ := exists_quot_of_castPoly_eq t m_tau_int (plainLift m_tau) (by
    rw [mapPoly_galoisAutomorph, castPoly_plainLift, castPoly_plainLift])
  have hw_bd : ∀ i : Fin d, |w.coeffs i| ≤ 1 := fun i => by
    have hm_bd := abs_le.mp (abs_galoisAutomorph_le hk hcop (abs_plainLift_le m) i)
    have hl_lo := plainLift_nonneg m_tau i
    have hl_hi := plainLift_le m_tau i
    have htw : (t : ℤ) * w.coeffs i = m_tau_int.coeffs i - (plainLift m_tau).coeffs i := by
      have hi := congrArg (fun p : Negacyclic ℤ d => p.coeffs i) hw_eq
      simp only [Negacyclic.coeffs_add, Negacyclic.coeffs_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] at hi
      linarith
    have hbd2 : |(t : ℤ) * w.coeffs i| < 2 * (t : ℤ) := by
      dsimp only [m_tau_int] at htw
      rw [htw, abs_lt]
      constructor <;> omega
    rw [abs_mul, abs_of_pos (Int.natCast_pos.mpr ht_pos)] at hbd2
    have hlt2 : |w.coeffs i| < 2 := by nlinarith
    omega
  let v_aut := galoisAutomorph k hk v - e_ks - (rem q t : ℤ) • w
  have hqt : (t : ℤ) * (delta q t : ℤ) + (rem q t : ℤ) = (q : ℤ) := by
    exact_mod_cast Nat.div_add_mod q t
  refine ⟨v_aut, ?_, fun i => ?_⟩
  · rw [hks_ph, hph, ← mapPoly_galoisAutomorph, map_add, galoisAutomorph_smul, ← map_sub]
    have hpoly : (delta q t : ℤ) • m_tau_int + galoisAutomorph k hk v - e_ks =
        (delta q t : ℤ) • plainLift m_tau + v_aut + (q : ℤ) • w := by
      ext i
      have hwi := congrArg (fun p : Negacyclic ℤ d => p.coeffs i) hw_eq
      simp only [v_aut, Negacyclic.coeffs_add, Negacyclic.coeffs_sub, Negacyclic.coeffs_smul,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hwi ⊢
      linear_combination (delta q t : ℤ) * hwi + w.coeffs i * hqt
    rw [hpoly, map_add, castPoly_smul_self, add_zero]
  · simp only [v_aut, Negacyclic.coeffs_sub, Negacyclic.coeffs_smul, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    have t1 := abs_sub ((galoisAutomorph k hk v).coeffs i - e_ks.coeffs i)
      ((rem q t : ℤ) * w.coeffs i)
    have t2 := abs_sub ((galoisAutomorph k hk v).coeffs i) (e_ks.coeffs i)
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)] at t1
    have hv_tau := abs_galoisAutomorph_le hk hcop hv i
    have hks := hks_bd i
    have hrm := mul_le_mul_of_nonneg_left (hw_bd i) (Int.natCast_nonneg (rem q t))
    push_cast at hks ⊢
    linarith

/-- BFV Galois automorphism key-switching decryption correctness. -/
theorem decrypt_automorphKeySwitch {d t q : ℕ} [NeZero t] [NeZero q]
    (b ℓ B_ksk B_v : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
    (k : ℕ) (hk : Odd k) (hcop : Nat.Coprime k d)
    (s : Negacyclic (ZMod q) d) (autk : KeySwitchKey d q ℓ)
    (e_int : Fin ℓ → Negacyclic ℤ d)
    (hautk : IsKSK b s (galoisAutomorph k hk s) autk e_int)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d) (v : Negacyclic ℤ d)
    (hph : ct.phase s = castPoly ((delta q t : ℤ) • plainLift m + v))
    (hv : ∀ i : Fin d, |v.coeffs i| ≤ B_v)
    (hdec : 2 * (t * (B_v + ℓ * d * (2 ^ b - 1) * B_ksk + rem q t) + rem q t * (t - 1)) < q) :
    decrypt t s (automorphKeySwitch b ℓ k hk autk ct) = galoisAutomorph k hk m := by
  obtain ⟨v_aut, hph_aut, hbd⟩ := automorphKeySwitch_phase_and_noise_le b ℓ B_ksk B_v
    hq k hk hcop s autk e_int hautk he ct m v hph hv
  exact decrypt_correct_of_nat_bound s _ (galoisAutomorph k hk m) v_aut hph_aut hbd hdec

end Cslib.Crypto.RLWE.BFV
