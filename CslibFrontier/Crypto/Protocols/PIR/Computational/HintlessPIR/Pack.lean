/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.InspiRING.Pack
public import CslibFrontier.Crypto.Protocols.PIR.Computational.HintlessPIR.Basic

import Mathlib.Tactic.Ring

/-!
# HintlessPIR with InspiRING 2-KSK LWE-to-RLWE Response Packing

Composes `Cslib.Crypto.RLWE.InspiRING.preprocessPack` and NTT-free single-addition
`Cslib.Crypto.RLWE.InspiRING.pack` with `bfvRoundDecode` and `simplePIROnline_correct` to recover
exact HintlessPIR database entries `D (i, j)` from `d = 2^m` scalar LWE hint-product responses
packed into a single RLWE ciphertext, using the sharp `2^b - 1` `packNoiseBound` for `1 ≤ m`.

## Scope

Proves deterministic algebraic recovery under caller-supplied `IsKeyBundle` keys and worst-case
slot, packing, and SimplePIR noise bounds; it does not prove sampled-noise failure bounds or
adaptive privacy of the packed response layer. No primary-source internal theorem/section locators
or `register_result` entries are claimed.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR.hintlessPackResponse`: packs `d` scalar LWE
  hint-product ciphertexts via offline CRS `preprocessPack` followed by online `pack`.

## Main results

* `Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR.hintlessPackedPIR_correct`: exact recovery
  of `D (i, j)` from an InspiRING-packed RLWE hint-product response under sharp combined noise
  bounds.

## References

Background references (primary PDFs were not locally inspected for internal theorem/section
locators):

* [B. Li, D. Micciancio, M. Raykova, and M. Schultz-Wu, *Hintless Single-Server Private Information
  Retrieval*][LiMicciancioRaykovaSchultzWu2024], CRYPTO 2024.
* [R. Akhavan Mahdavi, S. Patel, J. Y. Seo, and K. Yeo, *InsPIRe: Communication-Efficient PIR with
  Server-Side Preprocessing*][AkhavanMahdaviPatelSeoYeo2026], IEEE S&P 2026.
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.InspiRING
open Cslib.Crypto.Protocols.PIR.Computational
open scoped _root_.Matrix

/-- Pack `d = 2^m` scalar LWE hint-product ciphertexts `(a_crs t, b_online t)` over `ZMod Q` into a
single RLWE ciphertext via offline CRS preprocessing `preprocessPack` followed by NTT-free
single-addition `pack`. -/
@[expose] def hintlessPackResponse (P : HintlessPIRParams) {ℓ : ℕ} (b_dec : ℕ)
    (a_crs : Fin P.d → Fin P.d → ZMod P.Q) (kb : KeyBundle P.d P.Q ℓ)
    (b_online : Fin P.d → ZMod P.Q) : Ciphertext P.d P.Q :=
  pack (preprocessPack b_dec a_crs kb) b_online

/-- **Correctness of HintlessPIR with InspiRING LWE-to-RLWE response packing**: given `d = 2^m`
(`1 ≤ m`) scalar LWE encryptions `(a_crs t, b_online t)` of
`(Q / q) · (H *ᵥ s)_{b*d + t} + e_slot` under `s_rlwe.coeffs`, offline `preprocessPack` + online
NTT-free `pack` followed by `bfvRoundDecode` and `lweDecodeBlock` recovers the exact database entry
`D (i, j)`. -/
theorem hintlessPackedPIR_correct (P : HintlessPIRParams) {ℓ B_ksk B_slot B_e : ℕ}
    [NeZero P.Q] (hValid : P.Valid) (b_dec : ℕ) (hQ_decomp : P.Q ≤ 2 ^ (ℓ * b_dec))
    (D : Fin P.r × Fin P.c → Fin (2 ^ P.B))
    (A : _root_.Matrix (Fin P.c) (Fin P.n) (ZMod P.q))
    (s : Fin P.n → ZMod P.q) (e : Fin P.c → ℤ) (i : Fin P.r) (j : Fin P.c)
    (s_rlwe : Negacyclic (ZMod P.Q) P.d)
    (kb : KeyBundle P.d P.Q ℓ)
    (e5 eNeg : Fin ℓ → Negacyclic ℤ P.d)
    (hkb : IsKeyBundle b_dec s_rlwe kb e5 eNeg)
    (he5 : ∀ r t, |(e5 r).coeffs t| ≤ B_ksk)
    (heNeg : ∀ r t, |(eNeg r).coeffs t| ≤ B_ksk)
    (a_crs : Fin P.d → Fin P.d → ZMod P.Q)
    (b_online : Fin P.d → ZMod P.Q)
    (e_slot : ℤ)
    (hslot :
      let t : Fin P.d := ⟨i.val % P.d, Nat.mod_lt _ P.d_pos⟩
      b_online t - a_crs t ⬝ᵥ s_rlwe.coeffs =
        (((P.rlweScale : ℤ) * (((simplePIRHint D A *ᵥ s) i).val : ℤ) + e_slot : ℤ) : ZMod P.Q))
    (he_slot : |e_slot| ≤ B_slot)
    (he : ∀ k, (e k).natAbs ≤ B_e)
    (hLWE_noise : 2 * 2 ^ P.B * (P.c * (2 ^ P.B - 1) * B_e) < P.q)
    (hPack_noise :
      2 * P.q * (B_slot + packNoiseBound P.m b_dec ℓ B_ksk) + 2 * (P.Q % P.q) * (P.q - 1) < P.Q) :
    let ct_packed := hintlessPackResponse P b_dec a_crs kb b_online
    let t : Fin P.d := ⟨i.val % P.d, Nat.mod_lt _ P.d_pos⟩
    let hint_rec : ZMod P.q :=
      (bfvRoundDecode P.Q P.q ((ct_packed.phase s_rlwe).coeffs t).val : ZMod P.q)
    let ans := simplePIROnlineAnswer D (simplePIROnlineQuery P.B A s e j)
    let res := (ans i - hint_rec).val
    (⟨lweDecodeBlock P.w P.B res, lweDecodeBlock_lt P.w P.B res⟩ : Fin (2 ^ P.B)) = D (i, j) := by
  dsimp only
  set t : Fin P.d := ⟨i.val % P.d, Nat.mod_lt _ P.d_pos⟩
  set m_val : ℕ := ((simplePIRHint D A *ᵥ s) i).val
  have hphase := pack_phase hValid.2.1 hValid.2.2.1 b_dec hQ_decomp s_rlwe kb e5 eNeg hkb
    a_crs b_online
  have hnoise := abs_packNoise_le hValid.2.1 b_dec a_crs kb e5 eNeg he5 heNeg t
  have hcoeff : ((hintlessPackResponse P b_dec a_crs kb b_online).phase s_rlwe).coeffs t =
      (((P.rlweScale : ℤ) * (m_val : ℤ) +
        (e_slot + (packNoise b_dec a_crs kb e5 eNeg).coeffs t) : ℤ) : ZMod P.Q) := by
    unfold hintlessPackResponse
    rw [hphase, Negacyclic.coeffs_add, Pi.add_apply, Negacyclic.coeffs_ofCoeffs, castPoly,
      coeffs_mapPoly, hslot]
    simp only [Int.coe_castRingHom]
    push_cast
    ring
  have hm_le : |(m_val : ℤ)| ≤ (P.q - 1 : ℕ) := by
    rw [abs_of_nonneg (Int.natCast_nonneg m_val)]
    exact_mod_cast Nat.le_sub_one_of_lt (ZMod.val_lt ((simplePIRHint D A *ᵥ s) i))
  have he_tot : |e_slot + (packNoise b_dec a_crs kb e5 eNeg).coeffs t| ≤
      (B_slot + packNoiseBound P.m b_dec ℓ B_ksk : ℕ) := by
    rw [Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add he_slot hnoise)
  have hhint : (bfvRoundDecode P.Q P.q
      (((hintlessPackResponse P b_dec a_crs kb b_online).phase s_rlwe).coeffs t).val : ZMod P.q) =
      (simplePIRHint D A *ᵥ s) i := by
    rw [hcoeff]
    exact (bfvRoundDecode_scale_add_eq P.q_pos hm_le he_tot hPack_noise).trans
      (by simp [m_val])
  have hLWE_noise' : 2 ^ (P.B + 1) * (P.c * (2 ^ P.B - 1) * B_e) < 2 ^ P.w := by
    have hpow : 2 ^ (P.B + 1) = 2 * 2 ^ P.B := by rw [pow_succ, mul_comm]
    simpa [hpow] using hLWE_noise
  apply Fin.ext
  dsimp only
  rw [hhint]
  exact congrArg Fin.val (simplePIROnline_correct D A s e i j hValid.1 he hLWE_noise')

end Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR
