/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.RLWE.RGSW

/-!
# Concrete Witnesses for RGSW External Product, CMux Tree, and Monomial Folding

External-module tests and multi-premise non-vacuity witnesses for
`CslibFrontier.Crypto.Computational.RLWE.RGSW` (without `import all`):

1. **Direct computable evaluations**: `cmuxIdx` bit-to-index reconstruction and defining equation
   lemmas (`rgswEncrypt_maskPart`, `rgswEncrypt_bodyPart`, `rgswExternalProduct_eq`, `rgswCMux_eq`).
2. **Concrete RGSW witness at `d = 4`, `t = 2`, `k = 1`, `b = 4`, `ℓ = 3`, `q = 257`**
   (`257 ≤ 2 ^ (3 * 4) = 4096`): exercises `rgswEncrypt`, `isRGSW_rgswEncrypt`,
   `phase_rgswExternalProduct`, `abs_rgswExtNoise_le`, `phase_rgswCMux_bool`,
   `cmuxTree_correct_and_noise_le`, and `rgswExternalProduct_monomialFold_correct` with manifestly
   nonzero external-product noise bounded by `2 * 3 * 4 * 15 * 1 = 360`.
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto.RLWE
open scoped Matrix

/-- Direct computable checks on `cmuxIdx` for `k = 2`. -/
example :
    cmuxIdx 2 ![false, false] = ⟨0, by decide⟩ ∧
    cmuxIdx 2 ![true, false] = ⟨1, by decide⟩ ∧
    cmuxIdx 2 ![false, true] = ⟨2, by decide⟩ ∧
    cmuxIdx 2 ![true, true] = ⟨3, by decide⟩ := by
  decide

/-- Concrete multi-premise non-vacuity witness at `d = 4`, `t = 2`, `k = 1`, `b = 4`, `ℓ = 3`,
`q = 257` (`257 ≤ 2 ^ (3 * 4)`): exercises `rgswEncrypt`, `rgswExternalProduct`, `rgswCMux`,
`cmuxTree`, and `rgswExternalProduct_monomialFold_correct` with nonzero external-product noise
bounded by `2 * 3 * 4 * (2 ^ 4 - 1) * 1 = 360`. -/
example :
    let s : Negacyclic (ZMod 257) 4 := Negacyclic.ofCoeffs ![1, 0, -1, 1]
    let e₀ : Fin 3 → Negacyclic ℤ 4 := fun _ => Negacyclic.ofCoeffs ![1, 0, 0, -1]
    let e₁ : Fin 3 → Negacyclic ℤ 4 := fun _ => Negacyclic.ofCoeffs ![0, -1, 1, 0]
    let selA₀ : Fin 3 → Negacyclic (ZMod 257) 4 := fun _ => Negacyclic.ofCoeffs ![7, 13, 29, 41]
    let selA₁ : Fin 3 → Negacyclic (ZMod 257) 4 := fun _ => Negacyclic.ofCoeffs ![11, 19, 31, 53]
    let monoA₀ : Fin 3 → Negacyclic (ZMod 257) 4 := fun _ => Negacyclic.ofCoeffs ![3, 17, 23, 37]
    let monoA₁ : Fin 3 → Negacyclic (ZMod 257) 4 := fun _ => Negacyclic.ofCoeffs ![5, 25, 43, 61]
    let rStar : Fin 2 := ⟨1, by decide⟩
    let C_sel : RGSWCiphertext 4 257 3 := rgswEncrypt 4 s 1 selA₀ selA₁ e₀ e₁
    let C_mono : RGSWCiphertext 4 257 3 :=
      rgswEncrypt 4 s (negacyclicMonomial (2 * 4 - rStar.val * (4 / 2))) monoA₀ monoA₁ e₀ e₁
    let ct₀ : Ciphertext 4 257 :=
      ⟨Negacyclic.ofCoeffs ![3, 1, 4, 2],
       Negacyclic.ofCoeffs ![3, 1, 4, 2] * s + Negacyclic.ofCoeffs ![10, 20, 30, 40]⟩
    let ct₁ : Ciphertext 4 257 :=
      ⟨Negacyclic.ofCoeffs ![5, 2, 1, 7],
       Negacyclic.ofCoeffs ![5, 2, 1, 7] * s + Negacyclic.ofCoeffs ![11, 22, 33, 44]⟩
    let f_pack : Fin 2 → Fin 2 → ZMod 257 := ![![10, 20], ![30, 40]]
    let packed : Ciphertext 4 257 :=
      ⟨Negacyclic.ofCoeffs ![2, 5, 9, 3],
       Negacyclic.ofCoeffs ![2, 5, 9, 3] * s +
         ∑ r : Fin 2, ∑ w : Fin 2, f_pack r w • negacyclicMonomial (r.val * 2 + w.val)⟩
    let e_cmux := rgswExtNoise 4 3 (ct₁ - ct₀) e₀ e₁
    let e_fold := rgswExtNoise 4 3 packed e₀ e₁
    -- 1. Boolean CMux selects `ct₁` with nonzero noise `≤ 360`.
    ((rgswCMux 4 3 C_sel ct₀ ct₁).phase s = ct₁.phase s + castPoly e_cmux ∧
      (∀ i : Fin 4, |e_cmux.coeffs i| ≤ 360) ∧ e_cmux ≠ 0) ∧
    -- 2. Depth-1 binary CMux tree recovers plaintext `![11, 22, 33, 44]` with noise `≤ 360`.
    (∃ e_out : Negacyclic ℤ 4,
      (cmuxTree 4 3 1 (fun _ => C_sel) ![ct₀, ct₁]).phase s =
        Negacyclic.ofCoeffs ![11, 22, 33, 44] + castPoly e_out ∧
      ∀ i : Fin 4, |e_out.coeffs i| ≤ 360) ∧
    -- 3. Monomial folding recovers slot `rStar = 1` (`![30, 40]`) with nonzero noise `≤ 360`.
    ((∀ i : Fin 2,
      ((rgswExternalProduct 4 3 C_mono packed).phase s).coeffs ⟨i.val, by omega⟩ =
        f_pack rStar i + (castPoly (q := 257) e_fold).coeffs ⟨i.val, by omega⟩) ∧
      (∀ i : Fin 4, |e_fold.coeffs i| ≤ 360) ∧ e_fold ≠ 0) := by
  intro s e₀ e₁ selA₀ selA₁ monoA₀ monoA₁ rStar C_sel C_mono ct₀ ct₁ f_pack packed e_cmux e_fold
  have he₀ : ∀ (j : Fin 3) (i : Fin 4), |(e₀ j).coeffs i| ≤ (1 : ℕ) := fun _ i => by
    fin_cases i <;> decide
  have he₁ : ∀ (j : Fin 3) (i : Fin 4), |(e₁ j).coeffs i| ≤ (1 : ℕ) := fun _ i => by
    fin_cases i <;> decide
  have hCsel : IsRGSW 4 s (if true then 1 else 0) C_sel e₀ e₁ := by
    simpa only [↓reduceIte] using isRGSW_rgswEncrypt 4 s 1 selA₀ selA₁ e₀ e₁
  have hCmono : IsRGSW 4 s (negacyclicMonomial (2 * 4 - rStar.val * (4 / 2)))
      C_mono e₀ e₁ :=
    isRGSW_rgswEncrypt 4 s _ monoA₀ monoA₁ e₀ e₁
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨hph, hbd⟩ := phase_rgswCMux_bool (d := 4) (q := 257) 4 3 1 (by decide) s true
      C_sel e₀ e₁ hCsel he₀ he₁ ct₀ ct₁
    exact ⟨by simpa only [↓reduceIte] using hph,
      fun i => (hbd i).trans (by decide), by decide⟩
  · let μ : Fin 2 → Negacyclic (ZMod 257) 4 :=
      ![Negacyclic.ofCoeffs ![10, 20, 30, 40], Negacyclic.ofCoeffs ![11, 22, 33, 44]]
    have hsel : ∀ lvl : Fin 1,
        IsRGSW 4 s (if rStar.val.testBit lvl.val then 1 else 0) C_sel e₀ e₁ := fun lvl => by
      fin_cases lvl
      simpa [rStar] using hCsel
    have hcts : ∀ j : Fin 2, ((![ct₀, ct₁] : Fin 2 → Ciphertext 4 257) j).phase s =
        μ j + castPoly (0 : Negacyclic ℤ 4) := fun j => by
      fin_cases j <;> simp [ct₀, ct₁, μ, Ciphertext.phase]
    obtain ⟨e_out, hph, hbd⟩ := cmuxTree_correct_and_noise_le (d := 4) (q := 257) 4 3 1 0 1
      (by decide) s rStar (fun _ => C_sel) (fun _ => e₀) (fun _ => e₁) hsel
      (fun _ => he₀) (fun _ => he₁) ![ct₀, ct₁] μ (fun _ => 0) hcts (fun _ _ => by simp)
    exact ⟨e_out, hph, fun i => (hbd i).trans (by decide)⟩
  · have hpacked : packed.phase s =
        (∑ r : Fin 2, ∑ w : Fin 2,
          f_pack r w • negacyclicMonomial (r.val * (4 / 2) + w.val)) +
        castPoly (0 : Negacyclic ℤ 4) := by
      simp only [packed, Ciphertext.phase, map_zero, add_zero, add_sub_cancel_left]
    obtain ⟨hph, hbd⟩ := rgswExternalProduct_monomialFold_correct (d := 4) (q := 257) (t := 2)
      (by decide) 4 3 1 0 (by decide) s rStar C_mono e₀ e₁ hCmono he₀ he₁ packed f_pack 0
      hpacked (fun _ => by simp)
    refine ⟨fun i => by simpa only [mul_zero, zero_add] using hph i,
      fun i => by simpa only [mul_zero, zero_add] using (hbd i).trans (by decide), by decide⟩

/-- Exercise defining equation lemmas (`rgswEncrypt_maskPart`, `rgswEncrypt_bodyPart`,
`rgswExternalProduct_eq`, `rgswCMux_eq`) from an external module without `import all`. -/
example {d q ℓ : ℕ} (b : ℕ) (s m : Negacyclic (ZMod q) d)
    (a₀ a₁ : Fin ℓ → Negacyclic (ZMod q) d) (e₀ e₁ : Fin ℓ → Negacyclic ℤ d)
    (ct₀ ct₁ : Ciphertext d q) (j : Fin ℓ) :
    let C := rgswEncrypt b s m a₀ a₁ e₀ e₁
    (C.maskPart j).mask = a₀ j ∧ (C.bodyPart j).mask = a₁ j ∧
      (rgswExternalProduct b ℓ C ct₀).mask =
        (∑ k : Fin ℓ, castPoly (polyDecomp b ℓ ct₀.mask k) * (C.maskPart k).mask) +
          ∑ k : Fin ℓ, castPoly (polyDecomp b ℓ ct₀.body k) * (C.bodyPart k).mask ∧
      rgswCMux b ℓ C ct₀ ct₁ = ct₀ + rgswExternalProduct b ℓ C (ct₁ - ct₀) := by
  intro C
  refine ⟨?_, ?_, ?_, rgswCMux_eq b ℓ C ct₀ ct₁⟩
  · rw [rgswEncrypt_maskPart]
  · rw [rgswEncrypt_bodyPart]
  · rw [rgswExternalProduct_eq]
