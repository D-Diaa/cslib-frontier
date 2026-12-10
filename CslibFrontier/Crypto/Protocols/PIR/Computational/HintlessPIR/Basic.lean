/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch
public import CslibFrontier.Crypto.Protocols.PIR.Basic
public import CslibFrontier.Crypto.Protocols.PIR.Computational.LWE
public import Mathlib.Data.ZMod.ValMinAbs

import CslibFrontier.Crypto.Protocols.PIR.SingleServer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# HintlessPIR Core Protocol, BFV Rounding, Exact Correctness, and Zero-Hint Communication

Formalizes the deterministic algebraic core of HintlessPIR, eliminating SimplePIR's offline hint
`H = D * A` (`r * n * w` bits) by homomorphically evaluating the hint-secret product `H *ᵥ s` over
the negacyclic ring `R_Q = ℤ_Q[X] / (X^d + 1)` (`d = 2^m`, `1 ≤ m`, odd `Q > 2^w`):

1. **Parameters & BFV Rounding Decoder** (`HintlessPIRParams`, `bfvRoundDecode`,
   `bfvRoundDecode_eq_of_bound`, `bfvRoundDecode_scale_add_eq`): bundles the outer SimplePIR
   dimensions `(r, c, n, B, w)` (`q = 2^w`) and inner RLWE parameters `(m, Q)` (`d = 2^m`) with zero
   offline hint (`hintSize = 0`) and exact nearest-integer recovery modulo `q` from `ZMod Q`.
2. **Deterministic HintlessPIR Protocol & Exact Correctness** (`HintlessQuery`, `HintlessAnswer`,
   `hintBlockPoly`, `hintlessQuery`, `hintlessAnswer`, `hintlessDecodeHint`, `hintlessDecode`,
   `hintlessDecodeHint_eq`, `hintlessPIR_correct`): recovers `D (i, j)` exactly under explicit outer
   SimplePIR and inner RLWE worst-case noise bounds.
3. **Zero Offline Hint & Exact Online Communication** (`serializeRLWECtVecFixed`,
   `serializeHintlessQueryFixed`, `serializeHintlessAnswerFixed`, `hintlessUploadBits`,
   `hintlessDownloadBits`, `hintlessOnlineCommBits`, `hintlessPIR_zero_hint_comm`,
   `hintlessPIR_beats_itpir`): proves `hintSize = 0`, exact unframed fixed-width online bit lengths,
   and strict communication separation against single-server IT-PIR.

## Scope

This module proves deterministic algebraic correctness under caller-supplied worst-case noise bounds
and exact unframed fixed-width wire sizes; it does not model sampled-noise decryption failure
probabilities or machine runtime certificates. No primary-source internal theorem/section locators
or `register_result` entries are claimed.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR.HintlessPIRParams`: parameter bundle with
  `q`, `d`, `numBlocks`, `rlweScale`, `hintSize = 0`, and `Valid`.
* `Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR.bfvRoundDecode`: nearest-integer BFV
  rounding decoder from `ZMod Q` residues to `ℕ` modulo `q`.
* `Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR.HintlessQuery`, `HintlessAnswer`,
  `hintBlockPoly`, `hintlessQuery`, `hintlessAnswer`, `hintlessDecodeHint`, `hintlessDecode`:
  deterministic HintlessPIR protocol algorithms.
* `Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR.serializeHintlessQueryFixed`,
  `serializeHintlessAnswerFixed`, `hintlessUploadBits`, `hintlessDownloadBits`,
  `hintlessOnlineCommBits`: fixed-width online serialization and exact bit-length formulas.

## Main results

* `Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR.bfvRoundDecode_eq_of_bound`,
  `bfvRoundDecode_scale_add_eq`: exact BFV nearest-integer recovery with wrap-around and scaling
  truncation error.
* `Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR.hintlessDecodeHint_eq`,
  `hintlessPIR_correct`: exact homomorphic hint-secret recovery and full database entry recovery.
* `Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR.hintlessPIR_zero_hint_comm`,
  `hintlessPIR_beats_itpir`: zero offline hint, exact online wire lengths, and IT-PIR separation.

## References

Background references (primary PDFs were not locally inspected for internal theorem/section
locators):

* [B. Li, D. Micciancio, M. Raykova, and M. Schultz-Wu, *Hintless Single-Server Private Information
  Retrieval*][LiMicciancioRaykovaSchultzWu2024], CRYPTO 2024.
* [A. Henzinger, M. M. Hong, H. Corrigan-Gibbs, S. Meiklejohn, and V. Vaikuntanathan, *One Server
  for the Price of Two: Simple and Fast Single-Server Private Information
  Retrieval*][HenzingerHongCorriganGibbsMeiklejohnVaikuntanathan2023], USENIX Security 2023.
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.Protocols.PIR.Computational
open scoped BigOperators _root_.Matrix

/-! ### 1. Parameters and BFV Rounding Decoder -/

/-- Parameter bundle for HintlessPIR: outer SimplePIR matrix dimensions `(r, c)`, LWE secret
dimension `n`, plaintext block bit-width `B`, LWE modulus bit-width `w` (`q = 2 ^ w`), inner RLWE
ring degree exponent `m` (`d = 2 ^ m`), and inner RLWE ciphertext modulus `Q`. -/
structure HintlessPIRParams where
  /-- Number of database rows `r`. -/
  r : ℕ
  /-- Number of database columns `c`. -/
  c : ℕ
  /-- Outer SimplePIR LWE secret dimension `n`. -/
  n : ℕ
  /-- Plaintext block bit-width `B` (entries live in `Fin (2 ^ B)`). -/
  B : ℕ
  /-- Outer SimplePIR modulus bit-width `w`, giving `q = 2 ^ w`. -/
  w : ℕ
  /-- Inner RLWE degree exponent `m`, giving `d = 2 ^ m`. -/
  m : ℕ
  /-- Inner RLWE ciphertext modulus `Q` (odd, `2 ^ w < Q`). -/
  Q : ℕ

/-- Outer SimplePIR LWE modulus `q = 2 ^ w`. -/
abbrev HintlessPIRParams.q (P : HintlessPIRParams) : ℕ := 2 ^ P.w

/-- Inner RLWE negacyclic ring degree `d = 2 ^ m`. -/
abbrev HintlessPIRParams.d (P : HintlessPIRParams) : ℕ := 2 ^ P.m

/-- Number of `d`-row RLWE ciphertext blocks needed to cover all `r` rows of `H = D * A`. -/
@[expose] def HintlessPIRParams.numBlocks (P : HintlessPIRParams) : ℕ := (P.r + P.d - 1) / P.d

/-- BFV plaintext scaling factor `Δ_Q = ⌊Q / q⌋` embedding `ZMod q` into `ZMod Q`. -/
@[expose] def HintlessPIRParams.rlweScale (P : HintlessPIRParams) : ℕ := P.Q / P.q

/-- Offline client hint size of HintlessPIR: identically `0` bits, since `H = D * A` stays on
the server and is evaluated homomorphically online. -/
@[expose] def HintlessPIRParams.hintSize (_P : HintlessPIRParams) : ℕ := 0

/-- Structural validity conditions on `HintlessPIRParams`: `B < w`, `1 ≤ m` (`d = 2^m ≥ 2`),
odd inner RLWE modulus `Q`, and `q = 2 ^ w < Q`. -/
@[expose] def HintlessPIRParams.Valid (P : HintlessPIRParams) : Prop :=
  P.B < P.w ∧ 1 ≤ P.m ∧ Odd P.Q ∧ P.q < P.Q

theorem HintlessPIRParams.d_pos (P : HintlessPIRParams) : 0 < P.d := Nat.two_pow_pos P.m

theorem HintlessPIRParams.q_pos (P : HintlessPIRParams) : 0 < P.q := Nat.two_pow_pos P.w

theorem HintlessPIRParams.neZero_Q {P : HintlessPIRParams} (h : P.Valid) : NeZero P.Q :=
  ⟨by have := P.q_pos; have := h.2.2.2; omega⟩

theorem HintlessPIRParams.row_div_lt_numBlocks (P : HintlessPIRParams) (i : Fin P.r) :
    i.val / P.d < P.numBlocks := by
  have hd : 0 < P.d := P.d_pos
  have h1 : i.val + P.d ≤ P.r + P.d - 1 := by omega
  have h2 := (Nat.add_div_right i.val hd).symm
  have h3 := Nat.div_le_div_right (c := P.d) h1
  unfold HintlessPIRParams.numBlocks
  omega

/-- BFV nearest-integer rounding decoder mapping a canonical residue `val : ℕ` modulo `Q` back to
`[0, q)`: computes `⌊(2 * q * val + Q) / (2 * Q)⌋ mod q` (totalized to `0` when `Q = 0`). -/
@[expose] def bfvRoundDecode (Q q val : ℕ) : ℕ :=
  if Q = 0 then 0 else ((2 * q * val + Q) / (2 * Q)) % q

theorem bfvRoundDecode_lt {Q q : ℕ} (hq : 0 < q) (val : ℕ) : bfvRoundDecode Q q val < q := by
  unfold bfvRoundDecode
  split_ifs
  · exact hq
  · exact Nat.mod_lt _ hq

private theorem nat_div_eq_of_tight_bounds {a b k : ℕ} (hb : 0 < b) (hlo : k * b ≤ a)
    (hhi : a < (k + 1) * b) : a / b = k :=
  le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hb).mpr hhi))
    ((Nat.le_div_iff_mul_le hb).mpr hlo)

/-- **Exact BFV rounding recovery**: for `Q > 0`, `q > 0`, `m < q`, and any integer `x : ℤ`
satisfying `|2 * q * x - 2 * Q * m| < Q`, `bfvRoundDecode Q q` recovers `m` from the canonical
residue `(x : ZMod Q).val` (uniformly covering wrap-around modulo `Q`). -/
theorem bfvRoundDecode_eq_of_bound {Q q m : ℕ} [NeZero Q] {x : ℤ} (hq : 0 < q) (hm : m < q)
    (hbound : |2 * (q : ℤ) * x - 2 * (Q : ℤ) * (m : ℤ)| < (Q : ℤ)) :
    bfvRoundDecode Q q (x : ZMod Q).val = m := by
  have hQpos : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  simp only [bfvRoundDecode, NeZero.ne Q, ↓reduceIte]
  set y : ℕ := (x : ZMod Q).val
  have hdvd : (Q : ℤ) ∣ (y : ℤ) - x := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub,
      show ((y : ℤ) : ZMod Q) = (x : ZMod Q) by simp [y], sub_self]
  obtain ⟨k, hk⟩ := hdvd
  have hy : (y : ℤ) = x + (Q : ℤ) * k := by linarith
  have ⟨hloZ, hhiZ⟩ := abs_lt.mp hbound
  have hident : 2 * (q : ℤ) * (y : ℤ) + (Q : ℤ) =
      2 * (Q : ℤ) * ((m : ℤ) + k * (q : ℤ)) +
        (2 * (q : ℤ) * x - 2 * (Q : ℤ) * (m : ℤ)) + (Q : ℤ) := by rw [hy]; ring
  have hQ_z : (0 : ℤ) < (Q : ℤ) := Int.natCast_pos.mpr hQpos
  have h2y_pos : (0 : ℤ) < 2 * (q : ℤ) * (y : ℤ) + (Q : ℤ) := by positivity
  have hmk_nonneg : (0 : ℤ) ≤ (m : ℤ) + k * (q : ℤ) := by
    have : (0 : ℤ) < (m : ℤ) + k * (q : ℤ) + 1 := by nlinarith
    omega
  set N : ℕ := ((m : ℤ) + k * (q : ℤ)).toNat
  have hN : (N : ℤ) = (m : ℤ) + k * (q : ℤ) := Int.toNat_of_nonneg hmk_nonneg
  have hloN : N * (2 * Q) ≤ 2 * q * y + Q := by
    exact_mod_cast (show ((N * (2 * Q) : ℕ) : ℤ) ≤ ((2 * q * y + Q : ℕ) : ℤ) by
      push_cast; rw [hN]; linarith)
  have hhiN : 2 * q * y + Q < (N + 1) * (2 * Q) := by
    exact_mod_cast (show ((2 * q * y + Q : ℕ) : ℤ) < (((N + 1) * (2 * Q) : ℕ) : ℤ) by
      push_cast; rw [hN]; linarith)
  rw [nat_div_eq_of_tight_bounds (by omega : 0 < 2 * Q) hloN hhiN]
  have hmodZ : ((N % q : ℕ) : ℤ) = (m : ℤ) := by
    rw [Int.natCast_emod, hN, Int.add_mul_emod_self_right,
      Int.emod_eq_of_lt (Int.natCast_nonneg m) (Int.ofNat_lt.mpr hm)]
  exact_mod_cast hmodZ

/-- **Scaled-plaintext BFV recovery**: for any integer plaintext `M` (`|M| ≤ B_M`) and noise `e`
(`|e| ≤ B_e`) satisfying `2 * q * B_e + 2 * (Q % q) * B_M < Q`, applying `bfvRoundDecode Q q` to
the canonical residue of `⌊Q / q⌋ * M + e (mod Q)` recovers `(M : ZMod q)`. Shared by direct
HintlessPIR evaluation and InspiRING-packed hint recovery. -/
theorem bfvRoundDecode_scale_add_eq {Q q B_M B_e : ℕ} [NeZero Q] {M e : ℤ} (hq : 0 < q)
    (hM : |M| ≤ B_M) (he : |e| ≤ B_e) (hbound : 2 * q * B_e + 2 * (Q % q) * B_M < Q) :
    (bfvRoundDecode Q q ((((Q / q : ℕ) : ℤ) * M + e : ℤ) : ZMod Q).val : ZMod q) =
      (M : ZMod q) := by
  have : NeZero q := ⟨hq.ne'⟩
  set m_val : ℕ := (M : ZMod q).val
  have hdvd : (q : ℤ) ∣ M - (m_val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
      ZMod.natCast_zmod_val, sub_self]
  obtain ⟨u, hu⟩ := hdvd
  set x' : ℤ := ((Q / q : ℕ) : ℤ) * M + e - u * (Q : ℤ)
  have hx'_mod : (x' : ZMod Q) = ((((Q / q : ℕ) : ℤ) * M + e : ℤ) : ZMod Q) := by simp [x']
  have hdivmod : (q : ℤ) * ((Q / q : ℕ) : ℤ) + ((Q % q : ℕ) : ℤ) = (Q : ℤ) := by
    exact_mod_cast (show q * (Q / q) + Q % q = Q by rw [mul_comm]; exact Nat.div_add_mod' Q q)
  have hdiff : 2 * (q : ℤ) * x' - 2 * (Q : ℤ) * (m_val : ℤ) =
      2 * (q : ℤ) * e - 2 * ((Q % q : ℕ) : ℤ) * M := by
    have hq_u : (q : ℤ) * u = M - (m_val : ℤ) := by linarith
    have hQ_scale : (q : ℤ) * ((Q / q : ℕ) : ℤ) = (Q : ℤ) - ((Q % q : ℕ) : ℤ) := by linarith
    calc 2 * (q : ℤ) * x' - 2 * (Q : ℤ) * (m_val : ℤ)
        = 2 * ((q : ℤ) * ((Q / q : ℕ) : ℤ)) * M + 2 * (q : ℤ) * e -
            2 * ((q : ℤ) * u) * (Q : ℤ) - 2 * (Q : ℤ) * (m_val : ℤ) := by simp only [x']; ring
      _ = 2 * ((Q : ℤ) - ((Q % q : ℕ) : ℤ)) * M + 2 * (q : ℤ) * e -
            2 * (M - (m_val : ℤ)) * (Q : ℤ) - 2 * (Q : ℤ) * (m_val : ℤ) := by rw [hQ_scale, hq_u]
      _ = 2 * (q : ℤ) * e - 2 * ((Q % q : ℕ) : ℤ) * M := by ring
  have hlt : |2 * (q : ℤ) * x' - 2 * (Q : ℤ) * (m_val : ℤ)| < (Q : ℤ) := by
    rw [hdiff]
    have hsub := abs_sub (2 * (q : ℤ) * e) (2 * ((Q % q : ℕ) : ℤ) * M)
    have ha1 : |2 * (q : ℤ) * e| = 2 * (q : ℤ) * |e| := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
    have ha2 : |2 * ((Q % q : ℕ) : ℤ) * M| = 2 * ((Q % q : ℕ) : ℤ) * |M| := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left he (by positivity : (0 : ℤ) ≤ 2 * (q : ℤ))
    have h2 := mul_le_mul_of_nonneg_left hM (by positivity : (0 : ℤ) ≤ 2 * ((Q % q : ℕ) : ℤ))
    have hbZ : 2 * (q : ℤ) * (B_e : ℤ) + 2 * ((Q % q : ℕ) : ℤ) * (B_M : ℤ) < (Q : ℤ) := by
      exact_mod_cast hbound
    linarith
  rw [← hx'_mod, bfvRoundDecode_eq_of_bound hq (ZMod.val_lt (M : ZMod q)) hlt]
  exact ZMod.natCast_zmod_val (M : ZMod q)

/-! ### 2. Deterministic HintlessPIR Protocol and Exact Correctness -/

/-- A HintlessPIR client query consisting of the SimplePIR LWE query vector `qVec` and `n` RLWE
ciphertexts `ctS` encrypting the scaled LWE secret coordinates `(Q / q) · s_k`. -/
structure HintlessQuery (P : HintlessPIRParams) where
  /-- Outer SimplePIR online query vector `q_vec = A *ᵥ s + e + Δ · e_{j*}`. -/
  qVec : Fin P.c → ZMod P.q
  /-- Inner RLWE encryptions of the `n` coordinates of the LWE secret `s`. -/
  ctS : Fin P.n → Ciphertext P.d P.Q

/-- A HintlessPIR server response consisting of the SimplePIR answer vector `ans = D *ᵥ q_vec`
and `numBlocks` packed RLWE ciphertexts encrypting the rows of `H *ᵥ s`. -/
structure HintlessAnswer (P : HintlessPIRParams) where
  /-- Outer SimplePIR answer vector `ans = D *ᵥ q_vec`. -/
  ans : Fin P.r → ZMod P.q
  /-- Inner homomorphic hint-secret RLWE ciphertexts `ct_H b = ∑_k H_block b k * ct_s k`. -/
  ctH : Fin P.numBlocks → Ciphertext P.d P.Q

/-- Centered integer polynomial representing block `b : Fin P.numBlocks` of column `k : Fin P.n`
of the server-side SimplePIR hint `H : Matrix (Fin P.r) (Fin P.n) (ZMod P.q)`: slot `t : Fin P.d`
holds `(H (b * d + t) k).valMinAbs` (zero-padded past `P.r`). -/
@[expose] def hintBlockPoly (P : HintlessPIRParams)
    (H : _root_.Matrix (Fin P.r) (Fin P.n) (ZMod P.q))
    (b : Fin P.numBlocks) (k : Fin P.n) : Negacyclic ℤ P.d :=
  Negacyclic.ofCoeffs fun t : Fin P.d =>
    if h : b.val * P.d + t.val < P.r then
      (H ⟨b.val * P.d + t.val, h⟩ k).valMinAbs
    else 0

/-- Every coefficient of `hintBlockPoly P H b k` has absolute value at most `P.q / 2`. -/
theorem abs_coeffs_hintBlockPoly_le (P : HintlessPIRParams)
    (H : _root_.Matrix (Fin P.r) (Fin P.n) (ZMod P.q))
    (b : Fin P.numBlocks) (k : Fin P.n) (t : Fin P.d) :
    |(hintBlockPoly P H b k).coeffs t| ≤ (P.q / 2 : ℕ) := by
  simp only [hintBlockPoly, Negacyclic.coeffs_ofCoeffs]
  split_ifs with h
  · have hle : (H ⟨b.val * P.d + t.val, h⟩ k).valMinAbs.natAbs ≤ P.q / 2 :=
      ZMod.natAbs_valMinAbs_le _
    rw [← Int.natCast_natAbs]
    exact_mod_cast hle
  · simp only [abs_zero]
    exact Int.natCast_nonneg _

/-- At block `i / d` and slot `i % d` for any row `i : Fin P.r`, `hintBlockPoly` reduces modulo
`P.q` to `H i k`. -/
theorem hintBlockPoly_cast_eq (P : HintlessPIRParams)
    (H : _root_.Matrix (Fin P.r) (Fin P.n) (ZMod P.q)) (i : Fin P.r) (k : Fin P.n) :
    ((hintBlockPoly P H ⟨i.val / P.d, P.row_div_lt_numBlocks i⟩ k).coeffs
      ⟨i.val % P.d, Nat.mod_lt _ P.d_pos⟩ : ZMod P.q) = H i k := by
  have hidx : i.val / P.d * P.d + i.val % P.d = i.val := by
    rw [mul_comm]; exact Nat.div_add_mod i.val P.d
  have hlt : i.val / P.d * P.d + i.val % P.d < P.r := by omega
  simp only [hintBlockPoly, Negacyclic.coeffs_ofCoeffs, dite_eq_left hlt]
  have hfin : (⟨i.val / P.d * P.d + i.val % P.d, hlt⟩ : Fin P.r) = i := Fin.ext hidx
  rw [hfin]
  exact ZMod.coe_valMinAbs (H i k)

/-- Deterministic HintlessPIR query generator: pairs the SimplePIR online query vector
`simplePIROnlineQuery P.B A s e j` with `n` RLWE encryptions of the scaled secret coordinates
`(P.rlweScale : ZMod P.Q) · s_int k` under RLWE secret `s_rlwe`. -/
@[expose] def hintlessQuery (P : HintlessPIRParams)
    (A : _root_.Matrix (Fin P.c) (Fin P.n) (ZMod P.q))
    (s : Fin P.n → ZMod P.q) (s_int : Fin P.n → ℤ) (e : Fin P.c → ℤ) (j : Fin P.c)
    (s_rlwe : Negacyclic (ZMod P.Q) P.d)
    (a_rlwe : Fin P.n → Negacyclic (ZMod P.Q) P.d)
    (e_rlwe : Fin P.n → Negacyclic ℤ P.d) : HintlessQuery P where
  qVec := simplePIROnlineQuery P.B A s e j
  ctS k :=
    { mask := a_rlwe k
      body := a_rlwe k * s_rlwe +
        algebraMap (ZMod P.Q) (Negacyclic (ZMod P.Q) P.d)
          ((P.rlweScale : ZMod P.Q) * (s_int k : ZMod P.Q)) +
        castPoly (e_rlwe k) }

/-- Deterministic HintlessPIR server answer generator: keeps `H = simplePIRHint D A` locally
(`hintSize = 0`), evaluates the SimplePIR answer `ans = D *ᵥ q_vec`, and homomorphically computes
the packed hint-secret products `ct_H b = ∑_{k < n} H_block b k * ct_s k` over `R_Q`. -/
@[expose] def hintlessAnswer (P : HintlessPIRParams)
    (D : Fin P.r × Fin P.c → Fin (2 ^ P.B))
    (A : _root_.Matrix (Fin P.c) (Fin P.n) (ZMod P.q))
    (query : HintlessQuery P) : HintlessAnswer P :=
  let H := simplePIRHint D A
  { ans := simplePIROnlineAnswer D query.qVec
    ctH := fun b =>
      { mask := ∑ k : Fin P.n, ((query.ctS k).mulConst (castPoly (hintBlockPoly P H b k))).mask
        body := ∑ k : Fin P.n, ((query.ctS k).mulConst (castPoly (hintBlockPoly P H b k))).body } }

/-- Decrypt block `i / d` at slot `i % d` of the RLWE hint-product ciphertexts `ctH` via
`bfvRoundDecode P.Q P.q` to recover `(H *ᵥ s) i : ZMod P.q`. -/
@[expose] def hintlessDecodeHint (P : HintlessPIRParams)
    (s_rlwe : Negacyclic (ZMod P.Q) P.d)
    (ctH : Fin P.numBlocks → Ciphertext P.d P.Q) (i : Fin P.r) : ZMod P.q :=
  let b : Fin P.numBlocks := ⟨i.val / P.d, P.row_div_lt_numBlocks i⟩
  let t : Fin P.d := ⟨i.val % P.d, Nat.mod_lt _ P.d_pos⟩
  (bfvRoundDecode P.Q P.q (((ctH b).phase s_rlwe).coeffs t).val : ZMod P.q)

/-- Client-side HintlessPIR reconstruction: recovers `(H *ᵥ s) i` from `answer.ctH` via
`hintlessDecodeHint`, subtracts it from `answer.ans i`, and rounds with `lweDecodeBlock`. -/
@[expose] def hintlessDecode (P : HintlessPIRParams)
    (s_rlwe : Negacyclic (ZMod P.Q) P.d)
    (answer : HintlessAnswer P) (i : Fin P.r) : Fin (2 ^ P.B) :=
  let res := (answer.ans i - hintlessDecodeHint P s_rlwe answer.ctH i).val
  ⟨lweDecodeBlock P.w P.B res, lweDecodeBlock_lt P.w P.B res⟩

/-- Exact RLWE phase identity for block `b`, slot `t` of the server-computed hint-product
ciphertext `hintlessAnswer.ctH`. -/
theorem phase_hintlessAnswer_ctH_coeffs (P : HintlessPIRParams)
    (D : Fin P.r × Fin P.c → Fin (2 ^ P.B))
    (A : _root_.Matrix (Fin P.c) (Fin P.n) (ZMod P.q))
    (s : Fin P.n → ZMod P.q) (s_int : Fin P.n → ℤ) (e : Fin P.c → ℤ) (j : Fin P.c)
    (s_rlwe : Negacyclic (ZMod P.Q) P.d)
    (a_rlwe : Fin P.n → Negacyclic (ZMod P.Q) P.d)
    (e_rlwe : Fin P.n → Negacyclic ℤ P.d) (b : Fin P.numBlocks) (t : Fin P.d) :
    let H := simplePIRHint D A
    let ctH := (hintlessAnswer P D A
      (hintlessQuery P A s s_int e j s_rlwe a_rlwe e_rlwe)).ctH b
    ((ctH.phase s_rlwe).coeffs t) =
      (((P.rlweScale : ℤ) * (∑ k : Fin P.n, (hintBlockPoly P H b k).coeffs t * s_int k) +
        ((fun k => hintBlockPoly P H b k) ⬝ᵥ e_rlwe).coeffs t : ℤ) : ZMod P.Q) := by
  dsimp only
  set H := simplePIRHint D A
  have hphase_ctS (k : Fin P.n) :
      ((hintlessQuery P A s s_int e j s_rlwe a_rlwe e_rlwe).ctS k).phase s_rlwe =
        algebraMap (ZMod P.Q) (Negacyclic (ZMod P.Q) P.d)
          ((P.rlweScale : ZMod P.Q) * (s_int k : ZMod P.Q)) + castPoly (e_rlwe k) := by
    simp only [hintlessQuery, Ciphertext.phase]
    ring
  have hsum :
      ((hintlessAnswer P D A
        (hintlessQuery P A s s_int e j s_rlwe a_rlwe e_rlwe)).ctH b).phase s_rlwe =
      ∑ k : Fin P.n,
        (((P.rlweScale : ZMod P.Q) * (s_int k : ZMod P.Q)) • castPoly (hintBlockPoly P H b k) +
          castPoly (hintBlockPoly P H b k * e_rlwe k)) := by
    have hph :
        ((hintlessAnswer P D A
          (hintlessQuery P A s s_int e j s_rlwe a_rlwe e_rlwe)).ctH b).phase s_rlwe =
        ∑ k : Fin P.n,
          (((hintlessQuery P A s s_int e j s_rlwe a_rlwe e_rlwe).ctS k).mulConst
            (castPoly (hintBlockPoly P H b k))).phase s_rlwe := by
      simp only [hintlessAnswer, Ciphertext.phase, Finset.sum_mul, Finset.sum_sub_distrib]
      rfl
    rw [hph]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Ciphertext.phase_mulConst, hphase_ctS k, mul_add, Algebra.algebraMap_eq_smul_one,
      mul_smul_comm, mul_one, map_mul]
  rw [hsum, Finset.sum_add_distrib, Negacyclic.coeffs_add, Pi.add_apply, Negacyclic.coeffs_sum,
    Negacyclic.coeffs_sum, Finset.sum_apply, Finset.sum_apply]
  simp only [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, castPoly, coeffs_mapPoly,
    dotProduct, Negacyclic.coeffs_sum, Finset.sum_apply]
  push_cast
  rw [Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by simp only [Int.coe_castRingHom]; ring

/-- **Exact homomorphic hint-product recovery**: under the RLWE noise bound
`2 * q * (n * d * (q / 2) * B_rlwe + (Q % q) * n * B_s) < Q`, decrypting `ct_H` recovers the exact
SimplePIR hint-secret coordinate `(simplePIRHint D A *ᵥ s) i` modulo `q`. -/
theorem hintlessDecodeHint_eq (P : HintlessPIRParams) [NeZero P.Q]
    (D : Fin P.r × Fin P.c → Fin (2 ^ P.B))
    (A : _root_.Matrix (Fin P.c) (Fin P.n) (ZMod P.q))
    (s : Fin P.n → ZMod P.q) (s_int : Fin P.n → ℤ) (e : Fin P.c → ℤ) (j : Fin P.c)
    (s_rlwe : Negacyclic (ZMod P.Q) P.d)
    (a_rlwe : Fin P.n → Negacyclic (ZMod P.Q) P.d)
    (e_rlwe : Fin P.n → Negacyclic ℤ P.d)
    (i : Fin P.r) (B_s B_rlwe : ℕ)
    (hs_cast : ∀ k, (s_int k : ZMod P.q) = s k)
    (hs_bound : ∀ k, |s_int k| ≤ B_s)
    (he_rlwe : ∀ k t, |(e_rlwe k).coeffs t| ≤ B_rlwe)
    (hQ_noise :
      2 * P.q * (P.n * P.d * (P.q / 2) * B_rlwe + (P.Q % P.q) * P.n * B_s) < P.Q) :
    hintlessDecodeHint P s_rlwe
      (hintlessAnswer P D A
        (hintlessQuery P A s s_int e j s_rlwe a_rlwe e_rlwe)).ctH i =
      (simplePIRHint D A *ᵥ s) i := by
  set H := simplePIRHint D A
  set b : Fin P.numBlocks := ⟨i.val / P.d, P.row_div_lt_numBlocks i⟩
  set t : Fin P.d := ⟨i.val % P.d, Nat.mod_lt _ P.d_pos⟩
  set M : ℤ := ∑ k : Fin P.n, (hintBlockPoly P H b k).coeffs t * s_int k
  set e_prod : ℤ := ((fun k => hintBlockPoly P H b k) ⬝ᵥ e_rlwe).coeffs t
  have he_prod_le : |e_prod| ≤ (P.n * P.d * (P.q / 2) * B_rlwe : ℕ) := by
    have h := abs_dotProduct_le (abs_coeffs_hintBlockPoly_le P H b) he_rlwe t
    simpa only [e_prod, Nat.cast_mul] using h
  have hM_le : |M| ≤ (P.n * (P.q / 2) * B_s : ℕ) := by
    calc |M|
        ≤ ∑ k : Fin P.n, |(hintBlockPoly P H b k).coeffs t * s_int k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin P.n, ((P.q / 2 : ℕ) : ℤ) * (B_s : ℤ) :=
          Finset.sum_le_sum fun k _ => by
            rw [abs_mul]
            exact mul_le_mul (abs_coeffs_hintBlockPoly_le P H b k t) (hs_bound k) (abs_nonneg _)
              (Int.natCast_nonneg _)
      _ = (P.n * (P.q / 2) * B_s : ℕ) := by simp [Finset.sum_const, mul_assoc]
  have hbound : 2 * P.q * (P.n * P.d * (P.q / 2) * B_rlwe) +
      2 * (P.Q % P.q) * (P.n * (P.q / 2) * B_s) < P.Q := by
    have h2div : 2 * (P.q / 2) ≤ P.q := Nat.mul_div_le P.q 2
    have hmul : 2 * (P.Q % P.q) * (P.n * (P.q / 2) * B_s) ≤
        2 * P.q * ((P.Q % P.q) * P.n * B_s) := by
      have h1 := Nat.mul_le_mul_right ((P.Q % P.q) * P.n * B_s) h2div
      have heq1 : 2 * (P.Q % P.q) * (P.n * (P.q / 2) * B_s) =
          (2 * (P.q / 2)) * ((P.Q % P.q) * P.n * B_s) := by ring
      have heq2 : P.q * ((P.Q % P.q) * P.n * B_s) ≤ 2 * P.q * ((P.Q % P.q) * P.n * B_s) := by
        rw [two_mul, add_mul]
        omega
      linarith
    linarith
  have hM_mod : (M : ZMod P.q) = (H *ᵥ s) i := by
    rw [_root_.Matrix.mulVec, dotProduct]
    simp only [M, Int.cast_sum, Int.cast_mul]
    exact Finset.sum_congr rfl fun k _ => by rw [hintBlockPoly_cast_eq P H i k, hs_cast k]
  dsimp only [hintlessDecodeHint]
  rw [phase_hintlessAnswer_ctH_coeffs P D A s s_int e j s_rlwe a_rlwe e_rlwe b t]
  exact (bfvRoundDecode_scale_add_eq P.q_pos hM_le he_prod_le hbound).trans hM_mod

/-- **Exact correctness of HintlessPIR (`hintlessPIR_correct`)**: under the outer SimplePIR noise
bound `2 * 2^B * (c * (2^B - 1) * B_e) < q` and the inner RLWE noise bound
`2 * q * (n * d * (q / 2) * B_rlwe + (Q % q) * n * B_s) < Q`, the client recovers the exact
database entry `D (i, j)` with zero offline hint. -/
theorem hintlessPIR_correct (P : HintlessPIRParams) [NeZero P.Q]
    (D : Fin P.r × Fin P.c → Fin (2 ^ P.B))
    (A : _root_.Matrix (Fin P.c) (Fin P.n) (ZMod P.q))
    (s : Fin P.n → ZMod P.q) (s_int : Fin P.n → ℤ) (e : Fin P.c → ℤ)
    (s_rlwe : Negacyclic (ZMod P.Q) P.d)
    (a_rlwe : Fin P.n → Negacyclic (ZMod P.Q) P.d)
    (e_rlwe : Fin P.n → Negacyclic ℤ P.d)
    (i : Fin P.r) (j : Fin P.c) (B_e B_s B_rlwe : ℕ)
    (hBw : P.B < P.w)
    (he : ∀ k, (e k).natAbs ≤ B_e)
    (hs_cast : ∀ k, (s_int k : ZMod P.q) = s k)
    (hs_bound : ∀ k, |s_int k| ≤ B_s)
    (he_rlwe : ∀ k t, |(e_rlwe k).coeffs t| ≤ B_rlwe)
    (hLWE_noise : 2 * 2 ^ P.B * (P.c * (2 ^ P.B - 1) * B_e) < P.q)
    (hQ_noise :
      2 * P.q * (P.n * P.d * (P.q / 2) * B_rlwe + (P.Q % P.q) * P.n * B_s) < P.Q) :
    hintlessDecode P s_rlwe
      (hintlessAnswer P D A
        (hintlessQuery P A s s_int e j s_rlwe a_rlwe e_rlwe)) i = D (i, j) := by
  have hhint := hintlessDecodeHint_eq P D A s s_int e j s_rlwe a_rlwe e_rlwe i B_s B_rlwe
    hs_cast hs_bound he_rlwe hQ_noise
  have hLWE_noise' : 2 ^ (P.B + 1) * (P.c * (2 ^ P.B - 1) * B_e) < 2 ^ P.w := by
    have hpow : 2 ^ (P.B + 1) = 2 * 2 ^ P.B := by rw [pow_succ, mul_comm]
    simpa [hpow] using hLWE_noise
  apply Fin.ext
  dsimp only [hintlessDecode]
  rw [hhint]
  exact congrArg Fin.val (simplePIROnline_correct D A s e i j hBw he hLWE_noise')

/-! ### 3. Zero Offline Hint and Exact Online Communication -/

/-- Fixed-width binary serializer for a vector of `k` RLWE ciphertexts over `Negacyclic (ZMod Q) d`,
using `Q.size` bits per `ZMod Q` coefficient (`2 * k * d * Q.size` bits total). -/
@[expose] def serializeRLWECtVecFixed {k d Q : ℕ} (cts : Fin k → Ciphertext d Q) : List Bool :=
  (List.finRange k).flatMap fun r =>
    ((List.finRange d).flatMap fun t =>
      Cslib.BitString.lowBits Q.size ((cts r).mask.coeffs t).val) ++
      ((List.finRange d).flatMap fun t =>
        Cslib.BitString.lowBits Q.size ((cts r).body.coeffs t).val)

theorem length_serializeRLWECtVecFixed {k d Q : ℕ} (cts : Fin k → Ciphertext d Q) :
    (serializeRLWECtVecFixed cts).length = 2 * k * d * Q.size := by
  simp only [serializeRLWECtVecFixed, List.length_flatMap, List.length_append,
    Cslib.BitString.length_lowBits, List.map_const', List.sum_replicate, List.length_finRange,
    smul_eq_mul]
  ring

/-- Fixed-width binary serializer for a HintlessPIR online query `(q_vec, ct_s)`. -/
@[expose] def serializeHintlessQueryFixed {P : HintlessPIRParams} (q : HintlessQuery P) :
    List Bool :=
  Cslib.Matrix.toBinary (_root_.Matrix.of fun _ : Fin 1 => q.qVec) ++
    serializeRLWECtVecFixed q.ctS

/-- Fixed-width binary serializer for a HintlessPIR online answer `(ans, ct_H)`. -/
@[expose] def serializeHintlessAnswerFixed {P : HintlessPIRParams} (a : HintlessAnswer P) :
    List Bool :=
  Cslib.Matrix.toBinary (_root_.Matrix.of fun _ : Fin 1 => a.ans) ++
    serializeRLWECtVecFixed a.ctH

/-- Exact unframed HintlessPIR online upload length in bits: `c * w + 2 * n * d * Q.size`. -/
@[expose] def hintlessUploadBits (P : HintlessPIRParams) : ℕ :=
  P.c * P.w + 2 * P.n * P.d * P.Q.size

/-- Exact unframed HintlessPIR online download length in bits:
`r * w + 2 * numBlocks * d * Q.size`. -/
@[expose] def hintlessDownloadBits (P : HintlessPIRParams) : ℕ :=
  P.r * P.w + 2 * P.numBlocks * P.d * P.Q.size

/-- Exact unframed total HintlessPIR online communication in bits. -/
@[expose] def hintlessOnlineCommBits (P : HintlessPIRParams) : ℕ :=
  (P.r + P.c) * P.w + 2 * (P.n + P.numBlocks) * P.d * P.Q.size

/-- **Zero offline hint and exact online communication of HintlessPIR**: eliminates SimplePIR's
`r * n * w`-bit offline hint (`hintSize = 0`) with exact fixed-width serialized upload, download,
and total online communication `(r + c) * w + 2 * (n + numBlocks) * d * Q.size`. -/
theorem hintlessPIR_zero_hint_comm (P : HintlessPIRParams)
    (D : Fin P.r × Fin P.c → Fin (2 ^ P.B)) (A : _root_.Matrix (Fin P.c) (Fin P.n) (ZMod P.q))
    (q : HintlessQuery P) :
    P.hintSize = 0 ∧
      (Cslib.Matrix.toBinary (simplePIRHint D A)).length = P.r * P.n * P.w ∧
      (serializeHintlessQueryFixed q).length = hintlessUploadBits P ∧
      (serializeHintlessAnswerFixed (hintlessAnswer P D A q)).length = hintlessDownloadBits P ∧
      (serializeHintlessQueryFixed q).length +
        (serializeHintlessAnswerFixed (hintlessAnswer P D A q)).length =
        hintlessOnlineCommBits P := by
  refine ⟨rfl, Cslib.Matrix.length_toBinary (simplePIRHint D A), ?_, ?_, ?_⟩
  · simp only [serializeHintlessQueryFixed, List.length_append, Cslib.Matrix.length_toBinary,
      length_serializeRLWECtVecFixed, hintlessUploadBits, one_mul]
  · simp only [serializeHintlessAnswerFixed, List.length_append, Cslib.Matrix.length_toBinary,
      length_serializeRLWECtVecFixed, hintlessDownloadBits, one_mul]
  · simp only [serializeHintlessQueryFixed, serializeHintlessAnswerFixed, List.length_append,
      Cslib.Matrix.length_toBinary, length_serializeRLWECtVecFixed, hintlessOnlineCommBits,
      one_mul]
    ring

/-- **Zero-hint communication separation against single-server IT-PIR**: whenever
`hintlessOnlineCommBits P < r * c * B`, HintlessPIR's total zero-hint communication strictly beats
every perfectly correct and perfectly private one-round single-server IT-PIR scheme over
`Fin r × Fin c × Fin B`. -/
theorem hintlessPIR_beats_itpir (P : HintlessPIRParams) {S R QMsg A : Type}
    [Fintype S] [Unique S] [Fintype QMsg] [Fintype A]
    {P_pir : Protocols.PIR.Scheme (Fin P.r × Fin P.c × Fin P.B) S R QMsg A}
    (hcorr : P_pir.IsCorrect) (hpriv : P_pir.IsPrivate)
    (h : hintlessOnlineCommBits P < P.r * P.c * P.B) :
    hintlessOnlineCommBits P < Protocols.PIR.communication S QMsg A := by
  have hcard : Fintype.card (Fin P.r × Fin P.c × Fin P.B) = P.r * P.c * P.B := by
    simp [Fintype.card_prod, Fintype.card_fin, mul_assoc]
  exact h.trans_le (hcard ▸ P_pir.card_le_communication hcorr hpriv)

end Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR
