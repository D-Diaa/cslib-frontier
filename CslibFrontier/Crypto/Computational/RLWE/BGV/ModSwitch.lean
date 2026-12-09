/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BGV.Basic
public import Mathlib.Basic.Real.Basic

/-!
# BGV Parity-Preserving Modulus Switching

Formalizes pure-integer congruent rounding and BGV modulus switching over
`Negacyclic (ZMod q) d`:

1. **Pure-integer congruent rounding** (`roundCongruent`, `roundCongruent_modEq`,
   `two_mul_abs_roundCongruent_error_le`): rounds `(q' / q) * x` to the closest integer
   congruent to `x` modulo `t`, with exact Euclidean bound `2 * |q * x' - q' * x| ≤ q * t`.
2. **BGV modulus switching** (`modSwitch`, `modSwitch_phase_and_noise_int`,
   `modSwitch_phase_and_noise_le`, `modSwitch_correct`): under `0 < t`, `1 < q' ≤ q`, and
   `q' ≡ q [MOD t]`, switches `ct : Ciphertext d q` to `Ciphertext d q'` preserving
   `v' ≡ v [ZMOD t]` with the sharp noise bound
   `|(v'.coeffs i : ℝ)| ≤ (q' / q) * |(v.coeffs i : ℝ)| + (t / 2) * (1 + d * B_s)`.

## Scope

Unlike `Cslib.Crypto.moduleLWEModulusSwitch` (nearest-integer rounding without mod-`t` congruence),
BGV modulus switching preserves residues modulo `t` for LSB plaintext encoding. Deterministic
worst-case `ℓ_∞` bounds are proved here; no primary-source internal theorem/section locators or
`register_result` entries are claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BGV.roundCongruent`, `Cslib.Crypto.RLWE.BGV.roundCongruentPoly`:
  pure-integer congruent rounding for scalars and integer negacyclic polynomials.
* `Cslib.Crypto.RLWE.BGV.modSwitch`: BGV ciphertext modulus switching from `q` to `q'`.

## Main results

* `Cslib.Crypto.RLWE.BGV.roundCongruent_modEq`,
  `Cslib.Crypto.RLWE.BGV.two_mul_abs_roundCongruent_error_le`: mod-`t` preservation and sharp
  pure-integer error bound `2 * |q * x' - q' * x| ≤ q * t`.
* `Cslib.Crypto.RLWE.BGV.modSwitch_phase_and_noise_int`,
  `Cslib.Crypto.RLWE.BGV.modSwitch_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.BGV.modSwitch_correct`: integer and real phase-noise shrinkage bounds and
  post-switch decryption correctness under `q' ≡ q [MOD t]`.

## References

Background reference for BGV modulus switching (primary PDF was not locally inspected for internal
theorem/section locators):

* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ITCS 2012 / ACM TOCT 2014.
-/

public section

namespace Cslib.Crypto.RLWE.BGV

open Cslib Cslib.Crypto Cslib.Crypto.RLWE

/-! ### Pure-Integer Congruent Rounding -/

/-- Closest integer to `(q' / q) * x` congruent to `x` modulo `t`, computed in pure integer
arithmetic via Euclidean division `x + t * ((2 * (q' - q) * x + q * t) / (2 * q * t))`. -/
@[expose] def roundCongruent (t q q' : ℕ) (x : ℤ) : ℤ :=
  if t = 0 ∨ q = 0 then x
  else
    let D : ℤ := (q : ℤ) * (t : ℤ)
    let N : ℤ := ((q' : ℤ) - (q : ℤ)) * x
    x + (t : ℤ) * ((2 * N + D) / (2 * D))

/-- `roundCongruent t q q' x` is always congruent to `x` modulo `t`. -/
theorem roundCongruent_modEq (t q q' : ℕ) (x : ℤ) :
    roundCongruent t q q' x ≡ x [ZMOD t] := by
  unfold roundCongruent
  split_ifs
  · rfl
  · exact Int.modEq_add_fac_self

/-- Sharp pure-integer rounding bound: `2 * |q * x' - q' * x| ≤ q * t` for `0 < t`, `0 < q`. -/
theorem two_mul_abs_roundCongruent_error_le {t q : ℕ} (ht : 0 < t) (hq : 0 < q)
    (q' : ℕ) (x : ℤ) :
    2 * |(q : ℤ) * roundCongruent t q q' x - (q' : ℤ) * x| ≤ (q : ℤ) * (t : ℤ) := by
  unfold roundCongruent
  rw [ite_eq_right (by omega : ¬ (t = 0 ∨ q = 0))]
  dsimp only
  set D : ℤ := (q : ℤ) * (t : ℤ)
  set N : ℤ := ((q' : ℤ) - (q : ℤ)) * x
  have hD : 0 < D := mul_pos (Int.natCast_pos.mpr hq) (Int.natCast_pos.mpr ht)
  have h2D : 0 < 2 * D := by linarith
  have hdiv := Int.mul_ediv_add_emod (2 * N + D) (2 * D)
  have hr0 := Int.emod_nonneg (2 * N + D) h2D.ne'
  have hrlt := Int.emod_lt_of_pos (2 * N + D) h2D
  have herr : 2 * ((q : ℤ) * (x + (t : ℤ) * ((2 * N + D) / (2 * D))) - (q' : ℤ) * x) =
      D - (2 * N + D) % (2 * D) := by
    have : (q : ℤ) * (x + (t : ℤ) * ((2 * N + D) / (2 * D))) - (q' : ℤ) * x =
        D * ((2 * N + D) / (2 * D)) - N := by
      simp only [D, N]
      ring
    linarith
  have habs : |2 * ((q : ℤ) * (x + (t : ℤ) * ((2 * N + D) / (2 * D))) - (q' : ℤ) * x)| ≤ D := by
    rw [herr, abs_le]
    constructor <;> linarith
  simpa only [abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ 2 by decide)] using habs

/-- Apply `roundCongruent t q q'` coefficientwise to an integer negacyclic polynomial. -/
@[expose] def roundCongruentPoly {d : ℕ} (t q q' : ℕ) (p : Negacyclic ℤ d) :
    Negacyclic ℤ d :=
  Negacyclic.ofCoeffs fun i => roundCongruent t q q' (p.coeffs i)

@[simp] theorem coeffs_roundCongruentPoly {d : ℕ} (t q q' : ℕ) (p : Negacyclic ℤ d)
    (i : Fin d) :
    (roundCongruentPoly t q q' p).coeffs i = roundCongruent t q q' (p.coeffs i) := rfl

/-- `roundCongruentPoly` preserves polynomials modulo `t`. -/
theorem castPoly_roundCongruentPoly_mod {d : ℕ} (t q q' : ℕ) (p : Negacyclic ℤ d) :
    castPoly (q := t) (roundCongruentPoly t q q' p) = castPoly (q := t) p :=
  (modEq_iff_castPoly_eq _ _).mp fun i => roundCongruent_modEq t q q' (p.coeffs i)

/-! ### BGV Ciphertext Modulus Switching -/

/-- BGV modulus switching: lifts `ct : Ciphertext d q` via `centerLiftPoly`, rounds each
coefficient to the nearest integer congruent modulo `t` to `(q' / q) * x`, and reduces mod `q'`. -/
@[expose] def modSwitch {d : ℕ} (t q q' : ℕ) (ct : Ciphertext d q) : Ciphertext d q' where
  mask := castPoly (q := q') (roundCongruentPoly t q q' (centerLiftPoly ct.mask))
  body := castPoly (q := q') (roundCongruentPoly t q q' (centerLiftPoly ct.body))

private theorem exists_carry_of_phase {d q : ℕ} (s_int : Negacyclic ℤ d)
    (ct : Ciphertext d q) (v : Negacyclic ℤ d)
    (hphase : ct.phase (castPoly (q := q) s_int) = castPoly (q := q) v) :
    ∃ k : Negacyclic ℤ d,
      (q : ℤ) • k = centerLiftPoly ct.body - centerLiftPoly ct.mask * s_int - v := by
  have hdvd (i : Fin d) :
      (q : ℤ) ∣ (centerLiftPoly ct.body - centerLiftPoly ct.mask * s_int - v).coeffs i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hdiff : castPoly (q := q)
        (centerLiftPoly ct.body - centerLiftPoly ct.mask * s_int - v) = 0 := by
      rw [map_sub, map_sub, map_mul, castPoly_centerLiftPoly, castPoly_centerLiftPoly]
      change ct.phase (castPoly (q := q) s_int) - castPoly (q := q) v = 0
      rw [hphase, sub_self]
    simpa only [coeffs_mapPoly, Int.coe_castRingHom, Negacyclic.coeffs_zero, Pi.zero_apply] using
      congrArg (fun p : Negacyclic (ZMod q) d => p.coeffs i) hdiff
  refine ⟨Negacyclic.ofCoeffs fun i =>
    (centerLiftPoly ct.body - centerLiftPoly ct.mask * s_int - v).coeffs i / q, ?_⟩
  ext i
  exact Int.mul_ediv_cancel' (hdvd i)

/-- Pure-integer BGV modulus-switching phase identity, mod-`t` plaintext preservation, and sharp
scaled integer noise bound
`2 * q * |v'.coeffs i| ≤ 2 * q' * |v.coeffs i| + q * t * (1 + d * B_s)`. -/
theorem modSwitch_phase_and_noise_int {d t q q' B_s : ℕ}
    (ht : 0 < t) (hq' : 1 < q') (hq : q' ≤ q) (hmod : q' ≡ q [MOD t])
    (s_int : Negacyclic ℤ d) (hs : ∀ i : Fin d, |s_int.coeffs i| ≤ B_s)
    (ct : Ciphertext d q) (v : Negacyclic ℤ d)
    (hphase : ct.phase (castPoly (q := q) s_int) = castPoly (q := q) v) :
    ∃ v' : Negacyclic ℤ d,
      (modSwitch t q q' ct).phase (castPoly (q := q') s_int) = castPoly (q := q') v' ∧
      (∀ i : Fin d, v'.coeffs i ≡ v.coeffs i [ZMOD t]) ∧
      castPoly (q := t) v' = castPoly (q := t) v ∧
      ∀ i : Fin d,
        2 * (q : ℤ) * |v'.coeffs i| ≤
          2 * (q' : ℤ) * |v.coeffs i| + (q : ℤ) * (t : ℤ) * (1 + (d : ℤ) * (B_s : ℤ)) := by
  have hq_pos : 0 < q := by omega
  let a_int := centerLiftPoly ct.mask
  let b_int := centerLiftPoly ct.body
  let a'_int := roundCongruentPoly t q q' a_int
  let b'_int := roundCongruentPoly t q q' b_int
  obtain ⟨k, hk_eq⟩ := exists_carry_of_phase s_int ct v hphase
  let v' : Negacyclic ℤ d := b'_int - a'_int * s_int - (q' : ℤ) • k
  have hcast : castPoly (q := t) v' = castPoly (q := t) v := by
    have hq_mod : (q' : ZMod t) = (q : ZMod t) := (ZMod.natCast_eq_natCast_iff q' q t).mpr hmod
    have hsub : b_int - a_int * s_int - (q : ℤ) • k = v := by rw [hk_eq]; abel
    simp only [v', a'_int, b'_int, map_sub, map_mul, castPoly_smul_nat,
      castPoly_roundCongruentPoly_mod, hq_mod]
    rw [← hsub]
    simp only [map_sub, map_mul, castPoly_smul_nat]
  refine ⟨v', by simp only [v', map_sub, map_mul, castPoly_smul_mod_self, sub_zero]; rfl,
    (modEq_iff_castPoly_eq v' v).mpr hcast, hcast, fun i => ?_⟩
  let δ_b := (2 : ℤ) • ((q : ℤ) • b'_int - (q' : ℤ) • b_int)
  let δ_a := (2 : ℤ) • ((q : ℤ) • a'_int - (q' : ℤ) • a_int)
  have h2qv' : (2 : ℤ) • ((q : ℤ) • v') = (2 : ℤ) • ((q' : ℤ) • v) + δ_b - δ_a * s_int := by
    have hcomm : (q : ℤ) • ((q' : ℤ) • k) = (q' : ℤ) • ((q : ℤ) • k) := by
      rw [smul_smul, smul_smul, mul_comm]
    have h1 : (q : ℤ) • v' = (q : ℤ) • b'_int - ((q : ℤ) • a'_int) * s_int -
        (q' : ℤ) • (b_int - a_int * s_int - v) := by
      simp only [v', smul_sub, smul_mul_assoc, hcomm, hk_eq]
      rfl
    rw [h1]
    simp only [δ_b, δ_a, smul_sub, smul_mul_assoc, sub_mul]
    abel
  have hδ (p : Negacyclic ℤ d) (j : Fin d) :
      |((2 : ℤ) • ((q : ℤ) • roundCongruentPoly t q q' p - (q' : ℤ) • p)).coeffs j| ≤
        (q * t : ℕ) := by
    simpa only [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, Negacyclic.coeffs_sub,
      Pi.sub_apply, coeffs_roundCongruentPoly, abs_mul,
      abs_of_nonneg (show (0 : ℤ) ≤ 2 by decide), Nat.cast_mul] using
      two_mul_abs_roundCongruent_error_le ht hq_pos q' (p.coeffs j)
  have hmul : |(δ_a * s_int).coeffs i| ≤ (d : ℤ) * ((q : ℤ) * (t : ℤ)) * (B_s : ℤ) := by
    simpa only [Negacyclic.coeffs_mul, Nat.cast_mul] using abs_negacyclicMul_le (hδ a_int) hs i
  have hi_eq := congrArg (fun p : Negacyclic ℤ d => p.coeffs i) h2qv'
  simp only [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, Negacyclic.coeffs_sub,
    Pi.sub_apply, Negacyclic.coeffs_add, Pi.add_apply] at hi_eq
  have habs_lhs : |2 * ((q : ℤ) * v'.coeffs i)| = 2 * (q : ℤ) * |v'.coeffs i| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ 2 by decide),
      abs_of_nonneg (Int.natCast_nonneg q), mul_assoc]
  have hq'_abs : |2 * ((q' : ℤ) * v.coeffs i)| = 2 * (q' : ℤ) * |v.coeffs i| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ 2 by decide),
      abs_of_nonneg (Int.natCast_nonneg q'), mul_assoc]
  have htri1 := abs_sub (2 * ((q' : ℤ) * v.coeffs i) + δ_b.coeffs i) ((δ_a * s_int).coeffs i)
  have htri2 := abs_add_le (2 * ((q' : ℤ) * v.coeffs i)) (δ_b.coeffs i)
  have hδb_i : |δ_b.coeffs i| ≤ (q : ℤ) * (t : ℤ) := by
    simpa only [Nat.cast_mul] using hδ b_int i
  rw [← habs_lhs, hi_eq]
  nlinarith

/-- BGV modulus-switching phase preservation and sharp real noise shrinkage: under `0 < t`,
`1 < q' ≤ q`, and `q' ≡ q [MOD t]`, switching `ct` from `q` to `q'` yields integer phase `v'`
satisfying `v' ≡ v [ZMOD t]` and
`|(v'.coeffs i : ℝ)| ≤ (q' / q) * |(v.coeffs i : ℝ)| + (t / 2) * (1 + d * B_s)`. -/
theorem modSwitch_phase_and_noise_le {d t q q' B_s : ℕ}
    (ht : 0 < t) (hq' : 1 < q') (hq : q' ≤ q) (hmod : q' ≡ q [MOD t])
    (s_int : Negacyclic ℤ d) (hs : ∀ i : Fin d, |s_int.coeffs i| ≤ B_s)
    (ct : Ciphertext d q) (v : Negacyclic ℤ d)
    (hphase : ct.phase (castPoly (q := q) s_int) = castPoly (q := q) v) :
    ∃ v' : Negacyclic ℤ d,
      (modSwitch t q q' ct).phase (castPoly (q := q') s_int) = castPoly (q := q') v' ∧
      (∀ i : Fin d, v'.coeffs i ≡ v.coeffs i [ZMOD t]) ∧
      castPoly (q := t) v' = castPoly (q := t) v ∧
      ∀ i : Fin d,
        |(v'.coeffs i : ℝ)| ≤
          ((q' : ℝ) / (q : ℝ)) * |(v.coeffs i : ℝ)| +
            ((t : ℝ) / 2) * (1 + (d : ℝ) * (B_s : ℝ)) := by
  obtain ⟨v', hph', hmod', hcast', hint⟩ :=
    modSwitch_phase_and_noise_int ht hq' hq hmod s_int hs ct v hphase
  refine ⟨v', hph', hmod', hcast', fun i => ?_⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2q_pos : (0 : ℝ) < 2 * (q : ℝ) := by positivity
  have hreal : (2 * (q : ℝ)) * |(v'.coeffs i : ℝ)| ≤
      2 * (q' : ℝ) * |(v.coeffs i : ℝ)| + (q : ℝ) * (t : ℝ) * (1 + (d : ℝ) * (B_s : ℝ)) := by
    exact_mod_cast hint i
  have hdiv := div_le_div_of_nonneg_right hreal h2q_pos.le
  rw [mul_div_cancel_left₀ _ h2q_pos.ne'] at hdiv
  refine hdiv.trans_eq ?_
  field_simp [hq_pos.ne']

/-- Decryption correctness after `modSwitch` whenever
`2 * ((q' / q) * B_v + (t / 2) * (1 + d * B_s)) < q'`. -/
theorem modSwitch_correct {d t q q' B_s : ℕ} [NeZero q']
    (ht : 0 < t) (hq' : 1 < q') (hq : q' ≤ q) (hmod : q' ≡ q [MOD t])
    (s_int : Negacyclic ℤ d) (hs : ∀ i : Fin d, |s_int.coeffs i| ≤ B_s)
    (ct : Ciphertext d q) (v : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d)
    (hphase : ct.phase (castPoly (q := q) s_int) = castPoly (q := q) v)
    (hm : castPoly (q := t) v = m) {B_v : ℝ} (hv : ∀ i : Fin d, |(v.coeffs i : ℝ)| ≤ B_v)
    (hdec : 2 * (((q' : ℝ) / (q : ℝ)) * B_v +
      ((t : ℝ) / 2) * (1 + (d : ℝ) * (B_s : ℝ))) < q') :
    decrypt t (castPoly (q := q') s_int) (modSwitch t q q' ct) = m := by
  obtain ⟨v', hph', _, hcast', hbd⟩ :=
    modSwitch_phase_and_noise_le ht hq' hq hmod s_int hs ct v hphase
  refine decrypt_of_phase (castPoly (q := q') s_int) (modSwitch t q q' ct) v' m
    hph' (hcast'.trans hm) fun i => ?_
  have h1 := hbd i
  have h2 := mul_le_mul_of_nonneg_left (hv i) (show (0 : ℝ) ≤ (q' : ℝ) / (q : ℝ) by positivity)
  have hlt : (2 : ℝ) * |(v'.coeffs i : ℝ)| < (q' : ℝ) := by linarith
  exact_mod_cast hlt

end Cslib.Crypto.RLWE.BGV
