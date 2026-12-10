/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CMuxTree
public import CslibFrontier.Crypto.Protocols.PIR.Computational.ReInsPIRe.Core

import Mathlib.Tactic.Linarith

/-!
# Two-Dimensional ReInsPIRe: CMux-Tree and Monomial Folding

Correctness of the two second-dimension folding strategies of ReInsPIRe over
`Negacyclic (ZMod q) (2 ^ m)`, built on the one-dimensional multi-table core
(`ReInsPIRe.Core`) and the RGSW CMux tree / monomial folding of `RLWE.CMuxTree`:

1. **CMux-tree folding** (`reinspire2DAnswer`, `reinspire2D_correct`): the server packs each of
   `t = 2 ^ k` first-dimension databases `D2 r₂` with InspiRING, folds the `t` packed ciphertexts
   into one with the `k` RGSW bit-selectors of the target `r₂*` (`cmuxTree`), and modulus-switches;
   the client decodes the exact rows `D2 r₂* c (idx c)`.
2. **Monomial folding** (`reinspireMonoAnswer`, `reinspireMono_correct`): when the `P = t`
   partitions of width `W = d / t` exactly fill one packed ciphertext, a single RGSW external
   product with an encryption of `X^{2d - r₂* (d / t)}` rotates partition `r₂*` into coefficients
   `0 .. d / t - 1`, from which the client decodes the record `D r₂* (idx r₂*)`.

## Scope

Deterministic worst-case correctness under explicit integer noise budgets; the RGSW selectors are
supplied as valid encryptions (`RLWE.IsRGSW`). Sampled-noise failure probabilities, security of
the RGSW selector ciphertexts, and machine runtime certificates are not formalized here (tracked
under #12909). No primary-source internal theorem/section locators or `register_result` entries are
claimed.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.reinspire2DAnswer`: CMux-tree folded server answer.
* `Cslib.Crypto.Protocols.PIR.Computational.reinspireMonoAnswer`: monomial-folded server answer.

## Main results

* `Cslib.Crypto.Protocols.PIR.Computational.reinspire2D_correct`: exact two-dimensional decoding
  with noise budget `B_row + B_pack + k * B_ext + B_ms`.
* `Cslib.Crypto.Protocols.PIR.Computational.reinspireMono_correct`: exact decoding of the rotated
  partition with noise budget `B_row + B_pack + B_ext + B_ms`.

## References

Background references (primary PDFs were not locally inspected for internal theorem/section
locators):

* [R. Akhavan Mahdavi, S. Patel, J. Y. Seo, and K. Yeo, *InsPIRe: Communication-Efficient PIR with
  Server-Side Preprocessing*][AkhavanMahdaviPatelSeoYeo2026], IEEE S&P 2026.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013],
  CRYPTO 2013.
* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016.
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational

open Cslib Cslib.Crypto Cslib.Crypto.RLWE
open scoped BigOperators

/-- At the linear slot of `(c, w)`, the packed phase of the one-hot ReInsPIRe query is
`(D c (idx c) w).val * Δ` plus the `D`-weighted row error. -/
private theorem slot_phase_reinspireQuery (prm : ReInsPIReParams) (D : ReInsPIReDB prm)
    (s : Negacyclic (ZMod prm.q) prm.d) (kb : InspiRING.KeyBundle prm.d prm.q prm.ℓ)
    (a : (c : Fin prm.P) → Fin (prm.N c) → Fin prm.d → ZMod prm.q)
    (e : (c : Fin prm.P) → Fin (prm.N c) → ℤ) (idx : (c : Fin prm.P) → Fin (prm.N c))
    (c : Fin prm.P) (w : Fin prm.W) :
    let lin := c.val * prm.W + w.val
    let blk : Fin prm.numBlocks := ⟨lin / prm.d, linearSlot_div_d_lt_numBlocks prm c w⟩
    let j : Fin prm.d := ⟨lin % prm.d, Nat.mod_lt lin (Nat.two_pow_pos prm.m)⟩
    reinspireBlockBodies prm D (reinspireQuery prm s kb a e idx).bodies blk j -
        reinspireBlockMasks prm D a blk j ⬝ᵥ s.coeffs =
      (((D c (idx c) w).val : ℤ) * (prm.delta : ℕ) +
        ∑ r : Fin (prm.N c), ((D c r w).val : ℤ) * e c r : ℤ) := by
  dsimp only
  rw [reinspireBlock_slot_phase]
  simp only [reinspireQuery_eq, add_assoc, add_sub_cancel_left, mul_add, Finset.sum_add_distrib,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  push_cast
  ring

/-! ### CMux-Tree Folding -/

/-- **Two-dimensional ReInsPIRe server answer (CMux tree)**: for every block, packs the `2 ^ k`
first-dimension databases `D2 r₂` with InspiRING, folds the packed ciphertexts with the RGSW
selectors `sel` (`cmuxTree`), and switches to `(q_a, q_b)`. -/
def reinspire2DAnswer (prm : ReInsPIReParams) (k : ℕ) (D2 : Fin (2 ^ k) → ReInsPIReDB prm)
    (a : (c : Fin prm.P) → Fin (prm.N c) → Fin prm.d → ZMod prm.q)
    (sel : Fin k → RGSWCiphertext prm.d prm.q prm.ℓ) (qry : ReInsPIReQuery prm) :
    Fin prm.numBlocks → AsymRLWECt prm.d prm.qA prm.qB := fun blk =>
  asymModSwitch prm.qA prm.qB (cmuxTree prm.bDec prm.ℓ k sel fun r2 =>
    InspiRING.pack
      (InspiRING.preprocessPack prm.bDec (reinspireBlockMasks prm (D2 r2) a blk) qry.kb)
      (reinspireBlockBodies prm (D2 r2) qry.bodies blk))

/-- Unfolding equation for `reinspire2DAnswer`. -/
theorem reinspire2DAnswer_apply (prm : ReInsPIReParams) (k : ℕ)
    (D2 : Fin (2 ^ k) → ReInsPIReDB prm)
    (a : (c : Fin prm.P) → Fin (prm.N c) → Fin prm.d → ZMod prm.q)
    (sel : Fin k → RGSWCiphertext prm.d prm.q prm.ℓ) (qry : ReInsPIReQuery prm)
    (blk : Fin prm.numBlocks) :
    reinspire2DAnswer prm k D2 a sel qry blk =
      asymModSwitch prm.qA prm.qB (cmuxTree prm.bDec prm.ℓ k sel fun r2 =>
        InspiRING.pack
          (InspiRING.preprocessPack prm.bDec (reinspireBlockMasks prm (D2 r2) a blk) qry.kb)
          (reinspireBlockBodies prm (D2 r2) qry.bodies blk)) := by rfl

/-- **Two-dimensional ReInsPIRe correctness (CMux tree)**: if the RGSW selectors encrypt the
LSB-first bits of `r₂*` and
`2 * p * (N_max * (p - 1) * B_e + B_pack + k * B_ext + B_ms) + 2 * (p - 1) * (q % p) < q`, with
`B_ext = 2 * ℓ * d * (2 ^ b_dec - 1) * B_rgsw`, then `reinspireDecode` returns the exact rows
`D2 r₂* c (idx c)` of the selected first-dimension database. -/
theorem reinspire2D_correct (prm : ReInsPIReParams) (hval : prm.Valid) (k B_s B_ksk B_e B_rgsw : ℕ)
    (s_int : Negacyclic ℤ prm.d) (hs : ∀ i : Fin prm.d, |s_int.coeffs i| ≤ B_s)
    (kb : InspiRING.KeyBundle prm.d prm.q prm.ℓ) (e5 eNeg : Fin prm.ℓ → Negacyclic ℤ prm.d)
    (hkb : InspiRING.IsKeyBundle prm.bDec (castPoly (q := prm.q) s_int) kb e5 eNeg)
    (he5 : ∀ j i, |(e5 j).coeffs i| ≤ B_ksk) (heNeg : ∀ j i, |(eNeg j).coeffs i| ≤ B_ksk)
    (D2 : Fin (2 ^ k) → ReInsPIReDB prm)
    (a : (c : Fin prm.P) → Fin (prm.N c) → Fin prm.d → ZMod prm.q)
    (e : (c : Fin prm.P) → Fin (prm.N c) → ℤ) (he : ∀ c r, |e c r| ≤ B_e)
    (idx : (c : Fin prm.P) → Fin (prm.N c)) (r2Star : Fin (2 ^ k))
    (sel : Fin k → RGSWCiphertext prm.d prm.q prm.ℓ)
    (e₀ e₁ : Fin k → Fin prm.ℓ → Negacyclic ℤ prm.d)
    (hsel : ∀ lvl : Fin k, IsRGSW prm.bDec (castPoly (q := prm.q) s_int)
      (if r2Star.val.testBit lvl.val then 1 else 0) (sel lvl) (e₀ lvl) (e₁ lvl))
    (he₀ : ∀ lvl j i, |(e₀ lvl j).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ lvl j i, |(e₁ lvl j).coeffs i| ≤ B_rgsw)
    (hnoise :
      let B_pack := InspiRING.packNoiseBound prm.m prm.bDec prm.ℓ B_ksk
      let B_tree := k * (2 * prm.ℓ * prm.d * (2 ^ prm.bDec - 1 : ℕ) * B_rgsw)
      let B_ms := asymModSwitchNoiseBound prm.q prm.qA prm.qB prm.d B_s
      2 * prm.p * (prm.maxHeight * (prm.p - 1) * B_e + B_pack + B_tree + B_ms) +
        2 * (prm.p - 1) * (prm.q % prm.p) < prm.q) :
    let s := castPoly (q := prm.q) s_int
    reinspireDecode prm s (reinspire2DAnswer prm k D2 a sel (reinspireQuery prm s kb a e idx)) =
      fun c => D2 r2Star c (idx c) := by
  let : NeZero prm.q := hval.neZero_q
  let : NeZero prm.p := hval.neZero_p
  let s := castPoly (q := prm.q) s_int
  let qry := reinspireQuery prm s kb a e idx
  funext c w
  rw [reinspireDecode_apply]
  dsimp only [reinspire2DAnswer]
  set lin := c.val * prm.W + w.val
  set blk : Fin prm.numBlocks := ⟨lin / prm.d, linearSlot_div_d_lt_numBlocks prm c w⟩
  set j : Fin prm.d := ⟨lin % prm.d, Nat.mod_lt lin (Nat.two_pow_pos prm.m)⟩
  set cts : Fin (2 ^ k) → Ciphertext prm.d prm.q := fun r2 =>
    InspiRING.pack (InspiRING.preprocessPack prm.bDec (reinspireBlockMasks prm (D2 r2) a blk) kb)
      (reinspireBlockBodies prm (D2 r2) qry.bodies blk)
  obtain ⟨e_tree, htree_ph, htree_bd⟩ := cmuxTree_correct_and_noise_le prm.bDec prm.ℓ B_rgsw k
    hval.qDecomp s r2Star sel e₀ e₁ hsel he₀ he₁ cts
  have hpack_ph : (cts r2Star).phase s = _ := InspiRING.pack_phase hval.mPos hval.qOdd prm.bDec
    hval.qDecomp s kb e5 eNeg hkb (reinspireBlockMasks prm (D2 r2Star) a blk)
    (reinspireBlockBodies prm (D2 r2Star) qry.bodies blk)
  have hpack_bd := InspiRING.abs_packNoise_le hval.mPos prm.bDec
    (reinspireBlockMasks prm (D2 r2Star) a blk) kb e5 eNeg he5 heNeg
  obtain ⟨hms_ph, hms_bd⟩ := asymModSwitch_phase_error_le (qA := prm.qA) (qB := prm.qB)
    (NeZero.pos prm.q) hval.qAPos hval.qBPos s_int hs (cmuxTree prm.bDec prm.ℓ k sel cts)
  set e_pack := InspiRING.packNoise prm.bDec (reinspireBlockMasks prm (D2 r2Star) a blk) kb e5 eNeg
  set e_ms := asymModSwitchPhaseError prm.qA prm.qB s_int (cmuxTree prm.bDec prm.ℓ k sel cts)
  set e_row : ℤ := ∑ r : Fin (prm.N c), ((D2 r2Star c r w).val : ℤ) * e c r
  have hkb_eq : (reinspireQuery prm s kb a e idx).kb = kb := by rw [reinspireQuery_eq]
  rw [hkb_eq]
  change ZMod.modulusSwitch prm.p
    (((asymModRescale prm.q (asymModSwitch prm.qA prm.qB (cmuxTree prm.bDec prm.ℓ k sel cts))).phase
      s).coeffs j) = _
  rw [hms_ph, htree_ph, hpack_ph]
  simp only [Negacyclic.coeffs_add, Pi.add_apply, coeffs_mapPoly,
    Int.coe_castRingHom]
  rw [slot_phase_reinspireQuery prm (D2 r2Star) s kb a e idx c w,
    show ((((D2 r2Star c (idx c) w).val : ℤ) * (prm.delta : ℕ) + e_row : ℤ) : ZMod prm.q) +
      (e_pack.coeffs j : ZMod prm.q) + (e_tree.coeffs j : ZMod prm.q) +
      (e_ms.coeffs j : ZMod prm.q) =
      ((((D2 r2Star c (idx c) w).val : ℤ) * (prm.delta : ℕ) + e_row : ℤ) : ZMod prm.q) +
        ((e_pack.coeffs j + e_tree.coeffs j : ℤ) : ZMod prm.q) + (e_ms.coeffs j : ZMod prm.q) by
      push_cast
      ring]
  have hmid : |e_pack.coeffs j + e_tree.coeffs j| ≤
      (InspiRING.packNoiseBound prm.m prm.bDec prm.ℓ B_ksk +
        k * (2 * prm.ℓ * prm.d * (2 ^ prm.bDec - 1 : ℕ) * B_rgsw) : ℕ) := by
    have hp := hpack_bd j
    have ht := htree_bd j
    have h := abs_add_le (e_pack.coeffs j) (e_tree.coeffs j)
    push_cast at hp ht ⊢
    linarith
  dsimp only at hnoise
  exact modulusSwitch_scaled_add_three_eq _ _ _ _ (abs_rowError_le prm (D2 r2Star) e he c w) hmid
    (hms_bd j) (lt_of_le_of_lt (le_of_eq (by ring)) hnoise)

/-! ### Monomial Folding -/

private theorem strided_lt {d t : ℕ} (r : Fin t) (w : Fin (d / t)) :
    r.val * (d / t) + w.val < d :=
  calc
    r.val * (d / t) + w.val < r.val * (d / t) + d / t := Nat.add_lt_add_left w.isLt _
    _ = (r.val + 1) * (d / t) := by rw [Nat.succ_mul]
    _ ≤ t * (d / t) := Nat.mul_le_mul_right (d / t) r.isLt
    _ ≤ d := Nat.mul_div_le d t

/-- With `t ∣ d`, a coefficient vector over `Fin d` regroups into `t` strided partitions of
width `d / t`. -/
private theorem ofCoeffs_eq_sum_strided {R : Type*} [CommRing R] {d t : ℕ} (hdvd : t ∣ d)
    (g : Fin d → R) :
    Negacyclic.ofCoeffs g = ∑ r : Fin t, ∑ w : Fin (d / t),
      g ⟨r.val * (d / t) + w.val, strided_lt r w⟩ •
        negacyclicMonomial (r.val * (d / t) + w.val) := by
  let σ : Fin t × Fin (d / t) ≃ Fin d :=
    finProdFinEquiv.trans (finCongr (Nat.mul_div_cancel' hdvd))
  conv_lhs => rw [eq_sum_coeffs_smul_negacyclicMonomial (Negacyclic.ofCoeffs g)]
  rw [← σ.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun w _ => ?_
  have hσ : σ (r, w) = ⟨r.val * (d / t) + w.val, strided_lt r w⟩ := by
    ext
    simp only [σ, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val]
    ring
  rw [hσ, Negacyclic.coeffs_ofCoeffs]

/-- When the `P` partitions of width `W = d / P` exactly fill one block, the packed phase of the
one-hot query at the strided slot `r * (d / P) + w` is `(D r (idx r) w).val * Δ` plus the
`D`-weighted row error. -/
private theorem strided_phase_reinspireQuery (prm : ReInsPIReParams) (hdvd : prm.P ∣ prm.d)
    (hW : prm.W = prm.d / prm.P) (D : ReInsPIReDB prm)
    (s : Negacyclic (ZMod prm.q) prm.d) (kb : InspiRING.KeyBundle prm.d prm.q prm.ℓ)
    (a : (c : Fin prm.P) → Fin (prm.N c) → Fin prm.d → ZMod prm.q)
    (e : (c : Fin prm.P) → Fin (prm.N c) → ℤ) (idx : (c : Fin prm.P) → Fin (prm.N c))
    (blk : Fin prm.numBlocks) (r : Fin prm.P) (w : Fin prm.W) :
    let j : Fin prm.d := ⟨r.val * (prm.d / prm.P) + w.val, strided_lt r (Fin.cast hW w)⟩
    reinspireBlockBodies prm D (reinspireQuery prm s kb a e idx).bodies blk j -
        reinspireBlockMasks prm D a blk j ⬝ᵥ s.coeffs =
      (((D r (idx r) w).val : ℤ) * (prm.delta : ℕ) +
        ∑ r' : Fin (prm.N r), ((D r r' w).val : ℤ) * e r r' : ℤ) := by
  intro j
  have hlt : r.val * prm.W + w.val < prm.d := by
    simpa only [Fin.val_cast, ← hW] using strided_lt r (Fin.cast hW w)
  have hdpos : 0 < prm.d := Nat.two_pow_pos prm.m
  have hblk0 : blk.val = 0 := by
    have hb := blk.isLt
    have hPW : prm.P * prm.W = prm.d := by rw [hW, Nat.mul_div_cancel' hdvd]
    have h2 : (prm.d + prm.d - 1) / prm.d < 2 := Nat.div_lt_of_lt_mul (by omega)
    change blk.val < (prm.P * prm.W + prm.d - 1) / prm.d at hb
    rw [hPW] at hb
    omega
  have hslot := slot_phase_reinspireQuery prm D s kb a e idx r w
  dsimp only at hslot
  have hb : (⟨(r.val * prm.W + w.val) / prm.d, linearSlot_div_d_lt_numBlocks prm r w⟩ :
      Fin prm.numBlocks) = blk := by
    ext
    change (r.val * prm.W + w.val) / prm.d = blk.val
    rw [hblk0, Nat.div_eq_of_lt hlt]
  have hj : (⟨(r.val * prm.W + w.val) % prm.d, Nat.mod_lt _ (Nat.two_pow_pos prm.m)⟩ :
      Fin prm.d) = j := by
    ext
    change (r.val * prm.W + w.val) % prm.d = r.val * (prm.d / prm.P) + w.val
    rw [Nat.mod_eq_of_lt hlt]
    exact congrArg (r.val * · + w.val) hW
  rw [hb, hj] at hslot
  exact hslot

/-- **Two-dimensional ReInsPIRe server answer (monomial folding)**: for every block, packs the
first-dimension database with InspiRING, multiplies the packed ciphertext by the RGSW encryption
`C_mono` of a negacyclic monomial (`rgswExternalProduct`), and switches to `(q_a, q_b)`. -/
def reinspireMonoAnswer (prm : ReInsPIReParams) (D : ReInsPIReDB prm)
    (a : (c : Fin prm.P) → Fin (prm.N c) → Fin prm.d → ZMod prm.q)
    (C_mono : RGSWCiphertext prm.d prm.q prm.ℓ) (qry : ReInsPIReQuery prm) :
    Fin prm.numBlocks → AsymRLWECt prm.d prm.qA prm.qB := fun blk =>
  asymModSwitch prm.qA prm.qB (rgswExternalProduct prm.bDec prm.ℓ C_mono
    (InspiRING.pack (InspiRING.preprocessPack prm.bDec (reinspireBlockMasks prm D a blk) qry.kb)
      (reinspireBlockBodies prm D qry.bodies blk)))

/-- Unfolding equation for `reinspireMonoAnswer`. -/
theorem reinspireMonoAnswer_apply (prm : ReInsPIReParams) (D : ReInsPIReDB prm)
    (a : (c : Fin prm.P) → Fin (prm.N c) → Fin prm.d → ZMod prm.q)
    (C_mono : RGSWCiphertext prm.d prm.q prm.ℓ) (qry : ReInsPIReQuery prm)
    (blk : Fin prm.numBlocks) :
    reinspireMonoAnswer prm D a C_mono qry blk =
      asymModSwitch prm.qA prm.qB (rgswExternalProduct prm.bDec prm.ℓ C_mono
        (InspiRING.pack (InspiRING.preprocessPack prm.bDec (reinspireBlockMasks prm D a blk) qry.kb)
          (reinspireBlockBodies prm D qry.bodies blk))) := by rfl

/-- **Two-dimensional ReInsPIRe correctness (monomial folding)**: if the `P` partitions of width
`W = d / P` exactly fill one packed ciphertext, `C_mono` encrypts `X^{2d - r₂* (d / P)}`, and
`2 * p * (N_max * (p - 1) * B_e + B_pack + B_ext + B_ms) + 2 * (p - 1) * (q % p) < q` with
`B_ext = 2 * ℓ * d * (2 ^ b_dec - 1) * B_rgsw`, then rounding coefficient `w` of the answer
recovers the record `D r₂* (idx r₂*) w` of partition `r₂*`. -/
theorem reinspireMono_correct (prm : ReInsPIReParams) (hval : prm.Valid)
    (hdvd : prm.P ∣ prm.d) (hW : prm.W = prm.d / prm.P) (B_s B_ksk B_e B_rgsw : ℕ)
    (s_int : Negacyclic ℤ prm.d) (hs : ∀ i : Fin prm.d, |s_int.coeffs i| ≤ B_s)
    (kb : InspiRING.KeyBundle prm.d prm.q prm.ℓ) (e5 eNeg : Fin prm.ℓ → Negacyclic ℤ prm.d)
    (hkb : InspiRING.IsKeyBundle prm.bDec (castPoly (q := prm.q) s_int) kb e5 eNeg)
    (he5 : ∀ j i, |(e5 j).coeffs i| ≤ B_ksk) (heNeg : ∀ j i, |(eNeg j).coeffs i| ≤ B_ksk)
    (D : ReInsPIReDB prm) (a : (c : Fin prm.P) → Fin (prm.N c) → Fin prm.d → ZMod prm.q)
    (e : (c : Fin prm.P) → Fin (prm.N c) → ℤ) (he : ∀ c r, |e c r| ≤ B_e)
    (idx : (c : Fin prm.P) → Fin (prm.N c)) (r2Star : Fin prm.P)
    (C_mono : RGSWCiphertext prm.d prm.q prm.ℓ) (e₀ e₁ : Fin prm.ℓ → Negacyclic ℤ prm.d)
    (hC : IsRGSW prm.bDec (castPoly (q := prm.q) s_int)
      (negacyclicMonomial (2 * prm.d - r2Star.val * (prm.d / prm.P))) C_mono e₀ e₁)
    (he₀ : ∀ j i, |(e₀ j).coeffs i| ≤ B_rgsw) (he₁ : ∀ j i, |(e₁ j).coeffs i| ≤ B_rgsw)
    (hnoise :
      let B_pack := InspiRING.packNoiseBound prm.m prm.bDec prm.ℓ B_ksk
      let B_ext := 2 * prm.ℓ * prm.d * (2 ^ prm.bDec - 1 : ℕ) * B_rgsw
      let B_ms := asymModSwitchNoiseBound prm.q prm.qA prm.qB prm.d B_s
      2 * prm.p * (prm.maxHeight * (prm.p - 1) * B_e + B_pack + B_ext + B_ms) +
        2 * (prm.p - 1) * (prm.q % prm.p) < prm.q) :
    let s := castPoly (q := prm.q) s_int
    ∀ (blk : Fin prm.numBlocks) (w : Fin prm.W),
      ZMod.modulusSwitch prm.p (((asymModRescale prm.q
          (reinspireMonoAnswer prm D a C_mono (reinspireQuery prm s kb a e idx) blk)).phase
            s).coeffs ⟨w.val, lt_of_lt_of_le w.isLt (by rw [hW]; exact Nat.div_le_self _ _)⟩) =
        D r2Star (idx r2Star) w := by
  let : NeZero prm.q := hval.neZero_q
  let : NeZero prm.p := hval.neZero_p
  intro s blk w
  set qry := reinspireQuery prm s kb a e idx
  set g : Fin prm.d → ZMod prm.q := fun i =>
    reinspireBlockBodies prm D qry.bodies blk i - reinspireBlockMasks prm D a blk i ⬝ᵥ s.coeffs
  set packed := InspiRING.pack (InspiRING.preprocessPack prm.bDec (reinspireBlockMasks prm D a blk)
    kb) (reinspireBlockBodies prm D qry.bodies blk)
  set e_pack := InspiRING.packNoise prm.bDec (reinspireBlockMasks prm D a blk) kb e5 eNeg
  have hpack_ph : packed.phase s = (∑ r : Fin prm.P, ∑ w : Fin (prm.d / prm.P),
      g ⟨r.val * (prm.d / prm.P) + w.val, strided_lt r w⟩ •
        negacyclicMonomial (r.val * (prm.d / prm.P) + w.val)) + castPoly e_pack := by
    rw [InspiRING.pack_phase hval.mPos hval.qOdd prm.bDec hval.qDecomp s kb e5 eNeg hkb,
      ← ofCoeffs_eq_sum_strided hdvd]
  obtain ⟨hmono_ph, hmono_bd⟩ := rgswExternalProduct_monomialFold_correct prm.bDec prm.ℓ B_rgsw
    (InspiRING.packNoiseBound prm.m prm.bDec prm.ℓ B_ksk) hval.qDecomp s r2Star C_mono e₀ e₁ hC
    he₀ he₁ packed _ e_pack hpack_ph
    (InspiRING.abs_packNoise_le hval.mPos prm.bDec _ kb e5 eNeg he5 heNeg)
  set folded := rgswExternalProduct prm.bDec prm.ℓ C_mono packed
  obtain ⟨hms_ph, hms_bd⟩ := asymModSwitch_phase_error_le (qA := prm.qA) (qB := prm.qB)
    (NeZero.pos prm.q) hval.qAPos hval.qBPos s_int hs folded
  set e_ms := asymModSwitchPhaseError prm.qA prm.qB s_int folded
  set e_out := negacyclicMonomial (R := ℤ) (d := prm.d) (2 * prm.d - r2Star.val * (prm.d / prm.P)) *
    e_pack + rgswExtNoise prm.bDec prm.ℓ packed e₀ e₁
  set e_row : ℤ := ∑ r : Fin (prm.N r2Star), ((D r2Star r w).val : ℤ) * e r2Star r
  set j : Fin prm.d := ⟨w.val, lt_of_lt_of_le w.isLt (by rw [hW]; exact Nat.div_le_self _ _)⟩
  have hmono := hmono_ph (Fin.cast hW w)
  simp only [Fin.val_cast] at hmono
  have hkb_eq : qry.kb = kb := by
    change (reinspireQuery prm s kb a e idx).kb = kb
    rw [reinspireQuery_eq]
  change ZMod.modulusSwitch prm.p (((asymModRescale prm.q (asymModSwitch prm.qA prm.qB
    (rgswExternalProduct prm.bDec prm.ℓ C_mono (InspiRING.pack
      (InspiRING.preprocessPack prm.bDec (reinspireBlockMasks prm D a blk) qry.kb)
        (reinspireBlockBodies prm D qry.bodies blk))))).phase s).coeffs j) = _
  rw [hkb_eq, hms_ph]
  simp only [Negacyclic.coeffs_add, Pi.add_apply, coeffs_mapPoly, Int.coe_castRingHom]
  rw [hmono]
  simp only [coeffs_mapPoly, Int.coe_castRingHom, g]
  rw [strided_phase_reinspireQuery prm hdvd hW D s kb a e idx blk r2Star w]
  have hmid : |e_out.coeffs j| ≤ (InspiRING.packNoiseBound prm.m prm.bDec prm.ℓ B_ksk +
      2 * prm.ℓ * prm.d * (2 ^ prm.bDec - 1 : ℕ) * B_rgsw : ℕ) := by
    have ho := hmono_bd j
    push_cast at ho ⊢
    linarith
  dsimp only at hnoise
  exact modulusSwitch_scaled_add_three_eq _ _ _ _ (abs_rowError_le prm D e he r2Star w) hmid
    (hms_bd j) (lt_of_le_of_lt (le_of_eq (by ring)) hnoise)

end Cslib.Crypto.Protocols.PIR.Computational
