/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.RLWE.KeySwitch

/-!
# Concrete Witnesses for RLWE Galois Automorphisms and Key-Switching

External-module non-vacuity and boundary witnesses for
`CslibFrontier.Crypto.Computational.RLWE.Automorphism` and
`CslibFrontier.Crypto.Computational.RLWE.KeySwitch`:

1. **Sharp `m = 1` (`d = 2`) unit-group boundary**: verifies `(ZMod 4)ˣ = ⟨5^0⟩ × ⟨-1⟩ = {1, 3}`
   and checks `sum_galoisAutomorph_five_neg_eq_const` at `m = 1`.
2. **Automorphism, half-trace, full-trace, gadget, and automorphism key-switching witness at
   `d = 4` (`m = 2`), odd NTT prime `q = 17`, `b = 2`, `ℓ = 3`**: exercises
   `zmod_twoMulPow_units_gen`, `halfTrace_cancel` at `r = 0`, `sum_galoisAutomorph_eq_const`,
   `polyDecomp_recompose` with sharp digit bound `≤ 3`, and `phase_automorphKeySwitch_noise_le`
   with nonzero key-switching noise bounded by `3 * 4 * 3 * 1 = 36`.
3. **BGV-style `t`-scaled KSK witness at `t = 2`, `q = 17`, `b = 1`, `ℓ = 5`**: exercises
   `phase_keySwitch` with KSK errors `2 • castPoly (e_int j)` confirming exact phase preservation
   modulo `t = 2`.
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto.RLWE

/-- Sharp boundary witness at `m = 1` (`d = 2`, `2 * d = 4`): `(ZMod 4)ˣ = {1, 3}` decomposes via
`5^0 * (-1)^s`, and the factored Galois trace scales the constant term of `![3, 7]` by `2`. -/
example :
    ((1 : ZMod (2 * 2 ^ 1)) = 5 ^ 0 * (-1) ^ 0 ∧
      (3 : ZMod (2 * 2 ^ 1)) = 5 ^ 0 * (-1) ^ 1 ∧
      ∀ k : ℕ, Odd k → ∃! p : Fin (2 ^ 1 / 2) × Fin 2,
        (k : ZMod (2 * 2 ^ 1)) =
          (5 : ZMod (2 * 2 ^ 1)) ^ p.1.val * (-1 : ZMod (2 * 2 ^ 1)) ^ p.2.val) ∧
    (∑ s : Fin 2, ∑ e : Fin (2 ^ 1 / 2),
        galoisAutomorph (5 ^ e.val * (2 * 2 ^ 1 - 1) ^ s.val)
          (odd_five_pow_mul_neg_pow 1 e.val s.val)
          (Negacyclic.ofCoeffs ![3, 7] : Negacyclic (ZMod 17) (2 ^ 1))).coeffs ⟨0, by decide⟩ =
      6 := by
  refine ⟨⟨by decide, by decide, fun k hk => zmod_twoMulPow_units_gen (m := 1) le_rfl hk⟩, ?_⟩
  rw [sum_galoisAutomorph_five_neg_eq_const (m := 1) le_rfl]
  decide

/-- Concrete non-vacuity witness at `d = 4 = 2^2`, odd NTT prime `q = 17`, base `2^2 = 4`,
length `ℓ = 3` (`17 ≤ 64`): verifies `(ZMod 8)ˣ = ⟨5⟩ × ⟨-1⟩`, `halfTrace_cancel` at `r = 0`,
`sum_galoisAutomorph_eq_const`, `polyDecomp_recompose` with sharp bound `≤ 3`, and
`phase_automorphKeySwitch_noise_le` with `‖e_ks‖_∞ ≤ 3 * 4 * 3 * 1 = 36`. -/
example :
    let d : ℕ := 2 ^ 2
    let s : Negacyclic (ZMod 17) d := Negacyclic.ofCoeffs ![1, 0, -1, 1]
    let a : Negacyclic (ZMod 17) d := Negacyclic.ofCoeffs ![3, 14, 5, 11]
    let msg : Negacyclic (ZMod 17) d := Negacyclic.ofCoeffs ![2, 5, 1, 3]
    let ct : Ciphertext d 17 := ⟨a, a * s + msg⟩
    let e_int : Fin 3 → Negacyclic ℤ d :=
      ![Negacyclic.ofCoeffs ![1, 0, -1, 0],
        Negacyclic.ofCoeffs ![0, -1, 0, 1],
        Negacyclic.ofCoeffs ![1, -1, 1, 0]]
    let kskA : Fin 3 → Negacyclic (ZMod 17) d :=
      ![Negacyclic.ofCoeffs ![2, 3, 5, 7],
        Negacyclic.ofCoeffs ![11, 1, 4, 6],
        Negacyclic.ofCoeffs ![8, 9, 2, 13]]
    let ksk : KeySwitchKey d 17 3 :=
      ⟨fun j => ⟨kskA j, kskA j * s + (2 ^ (j.val * 2) : ZMod 17) •
        galoisAutomorph 5 ⟨2, rfl⟩ s + castPoly (e_int j)⟩⟩
    let e_ks := ksNoise (polyDecomp 2 3 (galoisAutomorph 5 ⟨2, rfl⟩ ct.mask)) e_int
    ((1 : ZMod (2 * 2 ^ 2)) = 5 ^ 0 * (-1) ^ 0 ∧
      (3 : ZMod (2 * 2 ^ 2)) = 5 ^ 1 * (-1) ^ 1 ∧
      (5 : ZMod (2 * 2 ^ 2)) = 5 ^ 1 * (-1) ^ 0 ∧
      (7 : ZMod (2 * 2 ^ 2)) = 5 ^ 0 * (-1) ^ 1) ∧
    ((msg + galoisAutomorph (2 ^ 2 / 2 ^ 0 + 1) (odd_two_pow_div_add_one (by decide)) msg).coeffs
        ⟨1, by decide⟩ = 0 ∧
      (msg + galoisAutomorph (2 ^ 2 / 2 ^ 0 + 1) (odd_two_pow_div_add_one (by decide)) msg).coeffs
        ⟨2, by decide⟩ = 2 * msg.coeffs ⟨2, by decide⟩) ∧
    ((∑ j : Fin (2 ^ 2), galoisAutomorph (2 * j.val + 1) ⟨j.val, rfl⟩ msg) =
      (2 ^ 2 : ZMod 17) • algebraMap (ZMod 17) (Negacyclic (ZMod 17) d)
        (msg.coeffs ⟨0, by decide⟩)) ∧
    ((∑ j : Fin 3, (2 ^ (j.val * 2) : ZMod 17) • castPoly (polyDecomp 2 3 a j)) = a ∧
      ∀ j i, |(polyDecomp 2 3 a j).coeffs i| ≤ (3 : ℕ)) ∧
    ((automorphKeySwitch 2 3 5 ⟨2, rfl⟩ ksk ct).phase s =
        galoisAutomorph 5 ⟨2, rfl⟩ msg - castPoly e_ks ∧
      ∀ i : Fin d, |e_ks.coeffs i| ≤ 36) := by
  intro d s a msg ct e_int kskA ksk e_ks
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, ?_, ?_, ?_, ?_⟩
  · constructor
    · simpa [d] using halfTrace_cancel (m := 2) (r := 0) (by decide) msg ⟨1, by decide⟩ (by simp)
    · simpa [d] using halfTrace_cancel (m := 2) (r := 0) (by decide) msg ⟨2, by decide⟩ (by simp)
  · exact sum_galoisAutomorph_eq_const 2 msg
  · exact ⟨polyDecomp_recompose 2 3 (by decide) a, abs_polyDecomp_le 2 3 a⟩
  · have hksk : ∀ j : Fin 3,
        (ksk.entries j).phase s =
          (2 ^ (j.val * 2) : ZMod 17) • galoisAutomorph 5 ⟨2, rfl⟩ s + castPoly (e_int j) := by
      intro j
      simp only [Ciphertext.phase, ksk]
      ring
    have he : ∀ (j : Fin 3) (i : Fin d), |(e_int j).coeffs i| ≤ (1 : ℕ) := by
      intro j i
      fin_cases j <;> fin_cases i <;> decide
    have hres := phase_automorphKeySwitch_noise_le (d := d) (q := 17) 2 3 1 (by decide)
      5 ⟨2, rfl⟩ s ksk e_int hksk he ct
    have hphase : ct.phase s = msg := by
      simp only [Ciphertext.phase, ct]
      ring
    refine ⟨?_, ?_⟩
    · simpa only [hphase] using hres.1
    · intro i
      simpa [d, e_ks] using hres.2 i

/-- BGV-style `t`-scaled KSK witness at `d = 4`, `q = 17`, `t = 2`, binary gadget `b = 1`, `ℓ = 5`
(`17 ≤ 32`): switching from `s_in = s * s` back to `s` with `2`-scaled KSK errors preserves the
phase up to `2 • castPoly e_ks` with `‖e_ks‖_∞ ≤ 5 * 4 * 1 * 1 = 20`. -/
example :
    let d : ℕ := 4
    let s : Negacyclic (ZMod 17) d := Negacyclic.ofCoeffs ![1, 1, 0, -1]
    let s_in : Negacyclic (ZMod 17) d := s * s
    let a : Negacyclic (ZMod 17) d := Negacyclic.ofCoeffs ![5, 2, 13, 4]
    let msg : Negacyclic (ZMod 17) d := Negacyclic.ofCoeffs ![1, 0, 1, 1]
    let ct : Ciphertext d 17 := ⟨a, a * s_in + msg⟩
    let e_int : Fin 5 → Negacyclic ℤ d := fun _ => Negacyclic.ofCoeffs ![1, 0, -1, 0]
    let ksk : KeySwitchKey d 17 5 :=
      ⟨fun j => ⟨a, a * s + (2 ^ (j.val * 1) : ZMod 17) • s_in +
        (2 : ZMod 17) • castPoly (e_int j)⟩⟩
    let e_ks := ksNoise (polyDecomp 1 5 ct.mask) e_int
    (keySwitch 1 5 ksk ct).phase s = msg - (2 : ZMod 17) • castPoly e_ks ∧
      ∀ i : Fin d, |e_ks.coeffs i| ≤ 20 := by
  intro d s s_in a msg ct e_int ksk e_ks
  have hksk : ∀ j : Fin 5, (ksk.entries j).phase s =
      (2 ^ (j.val * 1) : ZMod 17) • s_in + (2 : ZMod 17) • castPoly (e_int j) := by
    intro j
    simp only [Ciphertext.phase, ksk]
    ring
  have hphase : ct.phase s_in = msg := by
    simp only [Ciphertext.phase, ct]
    ring
  have hks := phase_keySwitch (d := d) (q := 17) 1 5 (by decide) s s_in ksk
    (fun j => (2 : ZMod 17) • castPoly (e_int j)) hksk ct
  constructor
  · rw [hks, hphase]
    congr 1
    simp only [e_ks, ksNoise, map_sum, map_mul, Finset.smul_sum, mul_smul_comm]
  · intro i
    have he : ∀ (j : Fin 5) (r : Fin d), |(e_int j).coeffs r| ≤ (1 : ℕ) := fun _ r => by
      fin_cases r <;> decide
    simpa [d, e_ks] using abs_ksNoise_le (abs_polyDecomp_le 1 5 ct.mask) he i
