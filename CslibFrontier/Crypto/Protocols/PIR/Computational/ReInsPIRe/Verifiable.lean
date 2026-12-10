/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PIR.Computational.ReInsPIRe.TwoDim
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Field.ZMod

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# vReinsPIRe: Linear-MAC Verifiable ReInsPIRe

Linear queries over the multi-table ReInsPIRe core (`ReInsPIRe.Core`) and a linear-MAC verifiable
PIR built on them:

1. **Linear queries** (`reinspireLinearQuery`, `reinspireLinearQuery_correct`): the client
   encrypts an arbitrary vector `(v c r).val * Δ` instead of a one-hot selector, and the honest
   answer decodes to the inner products `∑ r, D c r w * v c r` in `ZMod p`.
2. **vReinsPIRe** (`vReinsPIReQuery`, `vReinsPIReAnswer`, `vReinsPIReDecode`, `vReinsPIReVerify`):
   with `P = 1 + κ` partitions holding the same database `D`, partition `0` retrieves
   `y = D iStar` and partition `1 + c` retrieves `z c = (M c + γ c • e_{iStar}) * D`; the client
   accepts iff `z c = H c + γ c • y` for the digest `H = M * D` (`vReinsPIReDigest`).
3. **Completeness** (`vReinsPIRe_complete`) and **statistical soundness** over a prime field
   (`vReinsPIRe_statistical_soundness_le`, `vReinsPIRe_statistical_soundness_masked_le`): a reply
   with `y ≠ D iStar` chosen independently of the uniform MAC key passes with probability at most
   `(1 / p) ^ κ`.

## Scope

Correctness is deterministic and worst-case under explicit integer noise budgets. The soundness
bounds here are information-theoretic and assume the forged reply is independent of the MAC key
`(M, γ)`; a server that sees encryptions of `M + γ • e_{iStar}` is treated computationally in
`ReInsPIRe.VerifiableSecurity`. The digest `H` is an honestly computed value available to the
client: digest commitment, preprocessing integrity, and machine runtime or communication
certificates are not formalized (tracked under #12909). The vReinsPIRe composition is assembled
here from the cited ingredients and is not claimed as a theorem of those papers; no primary-source
internal theorem/section locators or `register_result` entries are claimed.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.reinspireLinearQuery`: linear ReInsPIRe query.
* `Cslib.Crypto.Protocols.PIR.Computational.vReinsPIReDigest`,
  `Cslib.Crypto.Protocols.PIR.Computational.vReinsPIReVerify`: digest and verification check.
* `Cslib.Crypto.Protocols.PIR.Computational.vReinsPIReQuery`,
  `Cslib.Crypto.Protocols.PIR.Computational.vReinsPIReAnswer`,
  `Cslib.Crypto.Protocols.PIR.Computational.vReinsPIReDecode`: the protocol messages.

## Main results

* `Cslib.Crypto.Protocols.PIR.Computational.reinspireLinearQuery_correct`
* `Cslib.Crypto.Protocols.PIR.Computational.vReinsPIRe_complete`
* `Cslib.Crypto.Protocols.PIR.Computational.vReinsPIRe_statistical_soundness_le`
* `Cslib.Crypto.Protocols.PIR.Computational.vReinsPIRe_statistical_soundness_masked_le`

## References

Background references (primary PDFs were not locally inspected for internal theorem/section
locators):

* [R. Akhavan Mahdavi, S. Patel, J. Y. Seo, and K. Yeo, *InsPIRe: Communication-Efficient PIR with
  Server-Side Preprocessing*][AkhavanMahdaviPatelSeoYeo2026], IEEE S&P 2026.
* [L. de Castro and K. Lee, *VeriSimplePIR: Verifiability in SimplePIR at No Online Cost for
  Honest Servers*][deCastroLee2024], USENIX Security 2024.
* [I. Damgård, V. Pastro, N. P. Smart, and S. Zakarias, *Multiparty Computation from Somewhat
  Homomorphic Encryption*][DamgardPastroSmartZakarias2012], CRYPTO 2012.
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Probability
open scoped BigOperators

/-! ### Linear Queries -/

/-- ReInsPIRe query encrypting an arbitrary linear query vector
`v : (c : Fin P) → Fin (N c) → ZMod p`: row `r` of partition `c` carries `(v c r).val * Δ`. -/
def reinspireLinearQuery (prm : ReInsPIReParams)
    (s : Negacyclic (ZMod prm.q) prm.d) (kb : InspiRING.KeyBundle prm.d prm.q prm.ℓ)
    (a : (c : Fin prm.P) → Fin (prm.N c) → Fin prm.d → ZMod prm.q)
    (e : (c : Fin prm.P) → Fin (prm.N c) → ℤ)
    (v : (c : Fin prm.P) → Fin (prm.N c) → ZMod prm.p) : ReInsPIReQuery prm where
  kb := kb
  bodies c r :=
    a c r ⬝ᵥ s.coeffs + (e c r : ZMod prm.q) + (((v c r).val * prm.delta : ℕ) : ZMod prm.q)

/-- Unfolding equation for `reinspireLinearQuery`. -/
theorem reinspireLinearQuery_eq (prm : ReInsPIReParams)
    (s : Negacyclic (ZMod prm.q) prm.d) (kb : InspiRING.KeyBundle prm.d prm.q prm.ℓ)
    (a : (c : Fin prm.P) → Fin (prm.N c) → Fin prm.d → ZMod prm.q)
    (e : (c : Fin prm.P) → Fin (prm.N c) → ℤ)
    (v : (c : Fin prm.P) → Fin (prm.N c) → ZMod prm.p) :
    reinspireLinearQuery prm s kb a e v =
      { kb := kb
        bodies := fun c r => a c r ⬝ᵥ s.coeffs + (e c r : ZMod prm.q) +
          (((v c r).val * prm.delta : ℕ) : ZMod prm.q) } := by rfl

/-- In `ZMod q`, `S * Δ ≡ (S mod p) * Δ - ⌊S / p⌋ * (q mod p)`, since `p * Δ = q - q mod p`. -/
private theorem natCast_mul_delta_eq (prm : ReInsPIReParams) (S : ℕ) :
    ((S * prm.delta : ℕ) : ZMod prm.q) =
      ((((S : ZMod prm.p).val : ℤ) * (prm.delta : ℕ) -
        ((S / prm.p : ℕ) : ℤ) * ((prm.q % prm.p : ℕ) : ℤ) : ℤ) : ZMod prm.q) := by
  have h1 : (S : ZMod prm.q) = (prm.p : ZMod prm.q) * ((S / prm.p : ℕ) : ZMod prm.q) +
      (((S : ZMod prm.p).val : ℕ) : ZMod prm.q) := by
    rw [ZMod.val_natCast]
    exact_mod_cast congrArg (Nat.cast : ℕ → ZMod prm.q) (Nat.div_add_mod S prm.p).symm
  have h2 : (prm.p : ZMod prm.q) * (prm.delta : ZMod prm.q) +
      ((prm.q % prm.p : ℕ) : ZMod prm.q) = 0 := by
    have h := congrArg (Nat.cast : ℕ → ZMod prm.q) (Nat.div_add_mod prm.q prm.p)
    rw [ZMod.natCast_self] at h
    exact_mod_cast h
  simp only [Nat.cast_mul, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  linear_combination (prm.delta : ZMod prm.q) * h1 + ((S / prm.p : ℕ) : ZMod prm.q) * h2

/-- At the linear slot of `(c, w)`, the packed phase of a linear query is
`(∑ r, D c r w * v c r).val * Δ` plus the row error minus a `q mod p` carry term. -/
private theorem slot_phase_reinspireLinearQuery (prm : ReInsPIReParams) [NeZero prm.p]
    (D : ReInsPIReDB prm) (s : Negacyclic (ZMod prm.q) prm.d)
    (kb : InspiRING.KeyBundle prm.d prm.q prm.ℓ)
    (a : (c : Fin prm.P) → Fin (prm.N c) → Fin prm.d → ZMod prm.q)
    (e : (c : Fin prm.P) → Fin (prm.N c) → ℤ)
    (v : (c : Fin prm.P) → Fin (prm.N c) → ZMod prm.p) (c : Fin prm.P) (w : Fin prm.W) :
    let lin := c.val * prm.W + w.val
    let blk : Fin prm.numBlocks := ⟨lin / prm.d, linearSlot_div_d_lt_numBlocks prm c w⟩
    let j : Fin prm.d := ⟨lin % prm.d, Nat.mod_lt lin (Nat.two_pow_pos prm.m)⟩
    let S : ℕ := ∑ r : Fin (prm.N c), (D c r w).val * (v c r).val
    reinspireBlockBodies prm D (reinspireLinearQuery prm s kb a e v).bodies blk j -
        reinspireBlockMasks prm D a blk j ⬝ᵥ s.coeffs =
      ((((∑ r : Fin (prm.N c), D c r w * v c r).val : ℤ) * (prm.delta : ℕ) +
        (∑ r : Fin (prm.N c), ((D c r w).val : ℤ) * e c r -
          ((S / prm.p : ℕ) : ℤ) * ((prm.q % prm.p : ℕ) : ℤ)) : ℤ) : ZMod prm.q) := by
  intro lin blk j S
  rw [reinspireBlock_slot_phase]
  have hSm : (S : ZMod prm.p) = ∑ r : Fin (prm.N c), D c r w * v c r := by
    simp only [S, Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val]
  have hsum : ∑ r : Fin (prm.N c), ((D c r w).val : ZMod prm.q) *
      ((reinspireLinearQuery prm s kb a e v).bodies c r - a c r ⬝ᵥ s.coeffs) =
      ((∑ r : Fin (prm.N c), ((D c r w).val : ℤ) * e c r : ℤ) : ZMod prm.q) +
        ((S * prm.delta : ℕ) : ZMod prm.q) := by
    simp only [reinspireLinearQuery_eq, S, Finset.sum_mul, Nat.cast_sum, Int.cast_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    push_cast
    ring
  rw [hsum, natCast_mul_delta_eq, hSm]
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  ring

/-- Generic packed-answer decoding: if the packed phase at the linear slot of `(c, w)` is
`m.val * Δ + E` with `|E| ≤ B_E`, the honest answer decodes to `m`. -/
private theorem reinspireDecode_answer_of_slot_phase (prm : ReInsPIReParams) (hval : prm.Valid)
    (B_s B_ksk B_E : ℕ) (s_int : Negacyclic ℤ prm.d) (hs : ∀ i : Fin prm.d, |s_int.coeffs i| ≤ B_s)
    (D : ReInsPIReDB prm) (a : (c : Fin prm.P) → Fin (prm.N c) → Fin prm.d → ZMod prm.q)
    (qry : ReInsPIReQuery prm) (e5 eNeg : Fin prm.ℓ → Negacyclic ℤ prm.d)
    (hkb : InspiRING.IsKeyBundle prm.bDec (castPoly (q := prm.q) s_int) qry.kb e5 eNeg)
    (he5 : ∀ j i, |(e5 j).coeffs i| ≤ B_ksk) (heNeg : ∀ j i, |(eNeg j).coeffs i| ≤ B_ksk)
    (c : Fin prm.P) (w : Fin prm.W) (m : ZMod prm.p) (E : ℤ) (hE : |E| ≤ B_E)
    (hslot :
      let lin := c.val * prm.W + w.val
      let blk : Fin prm.numBlocks := ⟨lin / prm.d, linearSlot_div_d_lt_numBlocks prm c w⟩
      let j : Fin prm.d := ⟨lin % prm.d, Nat.mod_lt lin (Nat.two_pow_pos prm.m)⟩
      reinspireBlockBodies prm D qry.bodies blk j -
          reinspireBlockMasks prm D a blk j ⬝ᵥ (castPoly (q := prm.q) s_int).coeffs =
        (((m.val : ℤ) * (prm.delta : ℕ) + E : ℤ) : ZMod prm.q))
    (hnoise : 2 * prm.p * (B_E + InspiRING.packNoiseBound prm.m prm.bDec prm.ℓ B_ksk +
      asymModSwitchNoiseBound prm.q prm.qA prm.qB prm.d B_s) +
        2 * (prm.p - 1) * (prm.q % prm.p) < prm.q) :
    reinspireDecode prm (castPoly (q := prm.q) s_int) (reinspireAnswer prm D a qry) c w = m := by
  let : NeZero prm.q := hval.neZero_q
  let : NeZero prm.p := hval.neZero_p
  set s := castPoly (q := prm.q) s_int
  rw [reinspireDecode_apply]
  dsimp only at hslot ⊢
  set lin := c.val * prm.W + w.val
  set blk : Fin prm.numBlocks := ⟨lin / prm.d, linearSlot_div_d_lt_numBlocks prm c w⟩
  set j : Fin prm.d := ⟨lin % prm.d, Nat.mod_lt lin (Nat.two_pow_pos prm.m)⟩
  set packed := InspiRING.pack (InspiRING.preprocessPack prm.bDec
    (reinspireBlockMasks prm D a blk) qry.kb) (reinspireBlockBodies prm D qry.bodies blk)
  have hpack_ph := InspiRING.pack_phase hval.mPos hval.qOdd prm.bDec hval.qDecomp s qry.kb e5
    eNeg hkb (reinspireBlockMasks prm D a blk) (reinspireBlockBodies prm D qry.bodies blk)
  have hpack_bd := InspiRING.abs_packNoise_le hval.mPos prm.bDec
    (reinspireBlockMasks prm D a blk) qry.kb e5 eNeg he5 heNeg
  obtain ⟨hms_ph, hms_bd⟩ := asymModSwitch_phase_error_le (qA := prm.qA) (qB := prm.qB)
    (NeZero.pos prm.q) hval.qAPos hval.qBPos s_int hs packed
  rw [reinspireAnswer_apply]
  change ZMod.modulusSwitch prm.p
    (((asymModRescale prm.q (asymModSwitch prm.qA prm.qB packed)).phase s).coeffs j) = m
  rw [hms_ph, hpack_ph]
  simp only [Negacyclic.coeffs_add, Pi.add_apply, coeffs_mapPoly,
    Int.coe_castRingHom]
  rw [hslot]
  exact modulusSwitch_scaled_add_three_eq m E _ _ hE (hpack_bd j) (hms_bd j) hnoise

/-- **Exact linear-query ReInsPIRe correctness**: for any linear query vectors
`v : (c : Fin P) → Fin (N c) → ZMod p`, the honest answer decodes to `∑ r, D c r w * v c r`
under `2 * p * (N_max * (p - 1) * B_e + B_rem + B_pack + B_ms) + 2 * (p - 1) * (q % p) < q`,
where `B_rem = ⌊N_max * (p - 1) ^ 2 / p⌋ * (q % p)` accounts for the carries of the unreduced
inner product (`B_rem = 0` when `p ∣ q`). -/
theorem reinspireLinearQuery_correct (prm : ReInsPIReParams) (hval : prm.Valid)
    (B_s B_ksk B_e : ℕ) (s_int : Negacyclic ℤ prm.d) (hs : ∀ i : Fin prm.d, |s_int.coeffs i| ≤ B_s)
    (kb : InspiRING.KeyBundle prm.d prm.q prm.ℓ) (e5 eNeg : Fin prm.ℓ → Negacyclic ℤ prm.d)
    (hkb : InspiRING.IsKeyBundle prm.bDec (castPoly (q := prm.q) s_int) kb e5 eNeg)
    (he5 : ∀ j i, |(e5 j).coeffs i| ≤ B_ksk) (heNeg : ∀ j i, |(eNeg j).coeffs i| ≤ B_ksk)
    (D : ReInsPIReDB prm) (a : (c : Fin prm.P) → Fin (prm.N c) → Fin prm.d → ZMod prm.q)
    (e : (c : Fin prm.P) → Fin (prm.N c) → ℤ) (he : ∀ c r, |e c r| ≤ B_e)
    (v : (c : Fin prm.P) → Fin (prm.N c) → ZMod prm.p)
    (hnoise :
      let B_rem := prm.maxHeight * (prm.p - 1) ^ 2 / prm.p * (prm.q % prm.p)
      let B_pack := InspiRING.packNoiseBound prm.m prm.bDec prm.ℓ B_ksk
      let B_ms := asymModSwitchNoiseBound prm.q prm.qA prm.qB prm.d B_s
      2 * prm.p * (prm.maxHeight * (prm.p - 1) * B_e + B_rem + B_pack + B_ms) +
        2 * (prm.p - 1) * (prm.q % prm.p) < prm.q) :
    let s := castPoly (q := prm.q) s_int
    reinspireDecode prm s (reinspireAnswer prm D a (reinspireLinearQuery prm s kb a e v)) =
      fun c w => ∑ r : Fin (prm.N c), D c r w * v c r := by
  let : NeZero prm.p := hval.neZero_p
  intro s
  funext c w
  set S : ℕ := ∑ r : Fin (prm.N c), (D c r w).val * (v c r).val
  have hS : S ≤ prm.maxHeight * (prm.p - 1) ^ 2 :=
    calc S ≤ ∑ _r : Fin (prm.N c), (prm.p - 1) * (prm.p - 1) :=
          Finset.sum_le_sum fun r _ => Nat.mul_le_mul (Nat.le_sub_one_of_lt (ZMod.val_lt _))
            (Nat.le_sub_one_of_lt (ZMod.val_lt _))
      _ = prm.N c * (prm.p - 1) ^ 2 := by simp [sq]
      _ ≤ prm.maxHeight * (prm.p - 1) ^ 2 := Nat.mul_le_mul_right _ (prm.height_le_maxHeight c)
  have hrem : |((S / prm.p : ℕ) : ℤ) * ((prm.q % prm.p : ℕ) : ℤ)| ≤
      (prm.maxHeight * (prm.p - 1) ^ 2 / prm.p * (prm.q % prm.p) : ℕ) := by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast Nat.mul_le_mul_right _ (Nat.div_le_div_right hS)
  have hE : |∑ r : Fin (prm.N c), ((D c r w).val : ℤ) * e c r -
      ((S / prm.p : ℕ) : ℤ) * ((prm.q % prm.p : ℕ) : ℤ)| ≤
      (prm.maxHeight * (prm.p - 1) * B_e +
        prm.maxHeight * (prm.p - 1) ^ 2 / prm.p * (prm.q % prm.p) : ℕ) := by
    have hr := abs_rowError_le prm D e he c w
    have h := abs_sub (∑ r : Fin (prm.N c), ((D c r w).val : ℤ) * e c r)
      (((S / prm.p : ℕ) : ℤ) * ((prm.q % prm.p : ℕ) : ℤ))
    rw [Nat.cast_add]
    linarith
  exact reinspireDecode_answer_of_slot_phase prm hval B_s B_ksk _ s_int hs D a _ e5 eNeg hkb he5
    heNeg c w (∑ r : Fin (prm.N c), D c r w * v c r) _ hE
    (slot_phase_reinspireLinearQuery prm D s kb a e v c w) hnoise

/-! ### The vReinsPIRe Protocol -/

/-- Linear-MAC digest `H := M * D : Matrix (Fin κ) (Fin W) (ZMod p)` (size `κ × W`, independent
of the database height `N`). -/
@[expose] def vReinsPIReDigest {p κ N W : ℕ} (M : Matrix (Fin κ) (Fin N) (ZMod p))
    (D : Matrix (Fin N) (Fin W) (ZMod p)) : Matrix (Fin κ) (Fin W) (ZMod p) := M * D

/-- vReinsPIRe verification predicate: checks `z c = H c + γ c • y` for every `c : Fin κ`. -/
@[expose] def vReinsPIReVerify {p κ W : ℕ} (H : Matrix (Fin κ) (Fin W) (ZMod p))
    (γ : Fin κ → ZMod p) (y : Fin W → ZMod p) (z : Fin κ → Fin W → ZMod p) : Bool :=
  decide (∀ c : Fin κ, z c = H c + γ c • y)

/-- Plaintext query vectors `(e_{i*}, M 0 + γ 0 • e_{i*}, ..., M (κ - 1) + γ (κ - 1) • e_{i*})`,
one per partition `c : Fin (1 + κ)`. -/
@[expose] def vReinsPIRePlainVec {p κ N : ℕ} (M : Matrix (Fin κ) (Fin N) (ZMod p))
    (γ : Fin κ → ZMod p) (iStar : Fin N) : Fin (1 + κ) → Fin N → ZMod p := fun c r =>
  if hc : c.val = 0 then if r = iStar then 1 else 0 else
    M ⟨c.val - 1, by omega⟩ r + γ ⟨c.val - 1, by omega⟩ * if r = iStar then 1 else 0

/-- vReinsPIRe query: the linear ReInsPIRe query encrypting `vReinsPIRePlainVec M γ iStar` over
`P = 1 + κ` partitions of common height `N`. -/
@[expose] def vReinsPIReQuery (prm : ReInsPIReParams) {κ N : ℕ} (hP : prm.P = 1 + κ)
    (hN : ∀ c : Fin prm.P, prm.N c = N) (s : Negacyclic (ZMod prm.q) prm.d)
    (kb : InspiRING.KeyBundle prm.d prm.q prm.ℓ)
    (a : (c : Fin prm.P) → Fin (prm.N c) → Fin prm.d → ZMod prm.q)
    (e : (c : Fin prm.P) → Fin (prm.N c) → ℤ)
    (M : Matrix (Fin κ) (Fin N) (ZMod prm.p)) (γ : Fin κ → ZMod prm.p) (iStar : Fin N) :
    ReInsPIReQuery prm :=
  reinspireLinearQuery prm s kb a e fun c r =>
    vReinsPIRePlainVec M γ iStar (Fin.cast hP c) (Fin.cast (hN c) r)

/-- vReinsPIRe server answer: the ReInsPIRe answer with the same database
`D : Matrix (Fin N) (Fin W) (ZMod p)` in every partition. -/
@[expose] def vReinsPIReAnswer (prm : ReInsPIReParams) {N W : ℕ}
    (hN : ∀ c : Fin prm.P, prm.N c = N) (hW : prm.W = W)
    (D : Matrix (Fin N) (Fin W) (ZMod prm.p))
    (a : (c : Fin prm.P) → Fin (prm.N c) → Fin prm.d → ZMod prm.q)
    (qry : ReInsPIReQuery prm) : Fin prm.numBlocks → AsymRLWECt prm.d prm.qA prm.qB :=
  reinspireAnswer prm (fun c r w => D (Fin.cast (hN c) r) (Fin.cast hW w)) a qry

/-- vReinsPIRe client decode: partition `0` gives the record `y`, partitions `1 + c` give the
MAC tags `z c`. -/
@[expose] def vReinsPIReDecode (prm : ReInsPIReParams) {κ W : ℕ} (hP : prm.P = 1 + κ)
    (hW : prm.W = W) (s : Negacyclic (ZMod prm.q) prm.d)
    (ans : Fin prm.numBlocks → AsymRLWECt prm.d prm.qA prm.qB) :
    (Fin W → ZMod prm.p) × (Fin κ → Fin W → ZMod prm.p) :=
  (fun w => reinspireDecode prm s ans ⟨0, by omega⟩ (Fin.cast hW.symm w),
    fun c w => reinspireDecode prm s ans ⟨c.val + 1, by omega⟩ (Fin.cast hW.symm w))

/-- Honest decoding of partition `c` of the vReinsPIRe answer is the plaintext inner product
`∑ r, D r w * vReinsPIRePlainVec M γ iStar c r`. -/
private theorem reinspireDecode_vReinsPIRe (prm : ReInsPIReParams) (hval : prm.Valid)
    {κ N W : ℕ} (hP : prm.P = 1 + κ) (hN : ∀ c : Fin prm.P, prm.N c = N) (hW : prm.W = W)
    (B_s B_ksk B_e : ℕ) (s_int : Negacyclic ℤ prm.d) (hs : ∀ i : Fin prm.d, |s_int.coeffs i| ≤ B_s)
    (kb : InspiRING.KeyBundle prm.d prm.q prm.ℓ) (e5 eNeg : Fin prm.ℓ → Negacyclic ℤ prm.d)
    (hkb : InspiRING.IsKeyBundle prm.bDec (castPoly (q := prm.q) s_int) kb e5 eNeg)
    (he5 : ∀ j i, |(e5 j).coeffs i| ≤ B_ksk) (heNeg : ∀ j i, |(eNeg j).coeffs i| ≤ B_ksk)
    (D : Matrix (Fin N) (Fin W) (ZMod prm.p))
    (a : (c : Fin prm.P) → Fin (prm.N c) → Fin prm.d → ZMod prm.q)
    (e : (c : Fin prm.P) → Fin (prm.N c) → ℤ) (he : ∀ c r, |e c r| ≤ B_e)
    (M : Matrix (Fin κ) (Fin N) (ZMod prm.p)) (γ : Fin κ → ZMod prm.p) (iStar : Fin N)
    (hnoise :
      let B_rem := prm.maxHeight * (prm.p - 1) ^ 2 / prm.p * (prm.q % prm.p)
      let B_pack := InspiRING.packNoiseBound prm.m prm.bDec prm.ℓ B_ksk
      let B_ms := asymModSwitchNoiseBound prm.q prm.qA prm.qB prm.d B_s
      2 * prm.p * (prm.maxHeight * (prm.p - 1) * B_e + B_rem + B_pack + B_ms) +
        2 * (prm.p - 1) * (prm.q % prm.p) < prm.q)
    (c : Fin prm.P) (w : Fin W) :
    let s := castPoly (q := prm.q) s_int
    reinspireDecode prm s (vReinsPIReAnswer prm hN hW D a
        (vReinsPIReQuery prm hP hN s kb a e M γ iStar)) c (Fin.cast hW.symm w) =
      ∑ r : Fin N, D r w * vReinsPIRePlainVec M γ iStar (Fin.cast hP c) r := by
  intro s
  have hdec := reinspireLinearQuery_correct prm hval B_s B_ksk B_e s_int hs kb e5 eNeg hkb he5
    heNeg (fun c r w => D (Fin.cast (hN c) r) (Fin.cast hW w)) a e he
    (fun c r => vReinsPIRePlainVec M γ iStar (Fin.cast hP c) (Fin.cast (hN c) r)) hnoise
  refine (congrFun (congrFun hdec c) (Fin.cast hW.symm w)).trans ?_
  exact Fintype.sum_equiv (finCongr (hN c)) _ _ fun r => rfl

/-- **vReinsPIRe completeness**: the honest answer to `vReinsPIReQuery` decodes to
`y = D iStar` and `z c = H c + γ c • D iStar`, so `vReinsPIReVerify H γ y z = true`
deterministically. -/
theorem vReinsPIRe_complete (prm : ReInsPIReParams) (hval : prm.Valid)
    {κ N W : ℕ} (hP : prm.P = 1 + κ) (hN : ∀ c : Fin prm.P, prm.N c = N) (hW : prm.W = W)
    (B_s B_ksk B_e : ℕ) (s_int : Negacyclic ℤ prm.d) (hs : ∀ i : Fin prm.d, |s_int.coeffs i| ≤ B_s)
    (kb : InspiRING.KeyBundle prm.d prm.q prm.ℓ) (e5 eNeg : Fin prm.ℓ → Negacyclic ℤ prm.d)
    (hkb : InspiRING.IsKeyBundle prm.bDec (castPoly (q := prm.q) s_int) kb e5 eNeg)
    (he5 : ∀ j i, |(e5 j).coeffs i| ≤ B_ksk) (heNeg : ∀ j i, |(eNeg j).coeffs i| ≤ B_ksk)
    (D : Matrix (Fin N) (Fin W) (ZMod prm.p))
    (a : (c : Fin prm.P) → Fin (prm.N c) → Fin prm.d → ZMod prm.q)
    (e : (c : Fin prm.P) → Fin (prm.N c) → ℤ) (he : ∀ c r, |e c r| ≤ B_e)
    (M : Matrix (Fin κ) (Fin N) (ZMod prm.p)) (γ : Fin κ → ZMod prm.p) (iStar : Fin N)
    (hnoise :
      let B_rem := prm.maxHeight * (prm.p - 1) ^ 2 / prm.p * (prm.q % prm.p)
      let B_pack := InspiRING.packNoiseBound prm.m prm.bDec prm.ℓ B_ksk
      let B_ms := asymModSwitchNoiseBound prm.q prm.qA prm.qB prm.d B_s
      2 * prm.p * (prm.maxHeight * (prm.p - 1) * B_e + B_rem + B_pack + B_ms) +
        2 * (prm.p - 1) * (prm.q % prm.p) < prm.q) :
    let s := castPoly (q := prm.q) s_int
    let yz := vReinsPIReDecode prm hP hW s
      (vReinsPIReAnswer prm hN hW D a (vReinsPIReQuery prm hP hN s kb a e M γ iStar))
    yz.1 = D iStar ∧ (∀ c : Fin κ, yz.2 c = vReinsPIReDigest M D c + γ c • D iStar) ∧
      vReinsPIReVerify (vReinsPIReDigest M D) γ yz.1 yz.2 = true := by
  intro s yz
  have hrow := reinspireDecode_vReinsPIRe prm hval hP hN hW B_s B_ksk B_e s_int hs kb e5 eNeg
    hkb he5 heNeg D a e he M γ iStar hnoise
  have hy : yz.1 = D iStar := by
    funext w
    refine (hrow ⟨0, by omega⟩ w).trans ?_
    simp [vReinsPIRePlainVec]
  have hz (c : Fin κ) : yz.2 c = vReinsPIReDigest M D c + γ c • D iStar := by
    funext w
    refine (hrow ⟨c.val + 1, by omega⟩ w).trans ?_
    simp only [vReinsPIRePlainVec, Fin.val_cast, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceDIte, Nat.add_sub_cancel, Fin.eta, mul_add, Finset.sum_add_distrib, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, vReinsPIReDigest, Matrix.mul_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => mul_comm _ _) (mul_comm _ _)
  refine ⟨hy, hz, ?_⟩
  rw [vReinsPIReVerify, decide_eq_true_eq]
  exact fun c => by rw [hy, hz c]

/-! ### Statistical Soundness -/

private theorem card_filter_vReinsPIReVerify_eq_zero_le {p κ N W : ℕ} [Fact p.Prime]
    (D : Matrix (Fin N) (Fin W) (ZMod p)) (iStar : Fin N) (z' : Fin κ → Fin W → ZMod p)
    (hDne : D iStar ≠ 0) :
    (Finset.univ.filter fun mg : Matrix (Fin κ) (Fin N) (ZMod p) × (Fin κ → ZMod p) =>
        vReinsPIReVerify (vReinsPIReDigest mg.1 D) mg.2 0 z' = true).card ≤
      p ^ (κ * (N - 1)) * p ^ κ := by
  have ⟨w0, hw0⟩ : ∃ w0 : Fin W, D iStar w0 ≠ 0 := not_forall.mp fun h => hDne (funext h)
  let dropCol : Matrix (Fin κ) (Fin N) (ZMod p) × (Fin κ → ZMod p) →
      (Fin κ → {r : Fin N // r ≠ iStar} → ZMod p) × (Fin κ → ZMod p) :=
    fun mg => (fun c r => mg.1 c r.val, mg.2)
  let S := Finset.univ.filter fun mg : Matrix (Fin κ) (Fin N) (ZMod p) × (Fin κ → ZMod p) =>
    vReinsPIReVerify (vReinsPIReDigest mg.1 D) mg.2 0 z' = true
  have hinj : Set.InjOn dropCol (S : Set _) := by
    intro ⟨M1, γ1⟩ h1 ⟨M2, γ2⟩ h2 heq
    have hMrest : ∀ c r, r ≠ iStar → M1 c r = M2 c r :=
      fun c r hr => congrFun (congrFun (congrArg Prod.fst heq) c) ⟨r, hr⟩
    have hv (M : Matrix (Fin κ) (Fin N) (ZMod p)) (γ : Fin κ → ZMod p) (hm : (M, γ) ∈ S) c :
        (M * D) c w0 = z' c w0 := by
      simpa [vReinsPIReDigest] using
        (congrFun (of_decide_eq_true (Finset.mem_filter.mp hm).2 c) w0).symm
    refine Prod.ext (Matrix.ext fun c r => ?_) (congrArg Prod.snd heq : γ1 = γ2)
    by_cases hr : r = iStar
    · subst hr
      have hsum : (∑ x : Fin N, M1 c x * D x w0) = ∑ x : Fin N, M2 c x * D x w0 := by
        simpa only [Matrix.mul_apply] using (hv M1 γ1 h1 c).trans (hv M2 γ2 h2 c).symm
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r),
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r),
          Finset.sum_congr rfl fun x hx => by rw [hMrest c x (Finset.ne_of_mem_erase hx)]] at hsum
      exact mul_right_cancel₀ hw0 (add_right_cancel hsum)
    · exact hMrest c r hr
  have hcard_le := Finset.card_le_card_of_injOn dropCol (fun _ _ => Finset.mem_univ _) hinj
  have hcard_sub : Fintype.card {r : Fin N // r ≠ iStar} = N - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_pi, Finset.prod_const,
    Fintype.card_fin, ZMod.card, hcard_sub, ← pow_mul, mul_comm (N - 1) κ] at hcard_le
  exact hcard_le

private theorem card_filter_vReinsPIReVerify_ne_zero_le {p κ N W : ℕ} [Fact p.Prime]
    (D : Matrix (Fin N) (Fin W) (ZMod p)) (y' : Fin W → ZMod p) (z' : Fin κ → Fin W → ZMod p)
    (hy0 : y' ≠ 0) :
    (Finset.univ.filter fun mg : Matrix (Fin κ) (Fin N) (ZMod p) × (Fin κ → ZMod p) =>
        vReinsPIReVerify (vReinsPIReDigest mg.1 D) mg.2 y' z' = true).card ≤ p ^ (κ * N) := by
  have ⟨w0, hw0⟩ : ∃ w0 : Fin W, y' w0 ≠ 0 := not_forall.mp fun h => hy0 (funext h)
  let S := Finset.univ.filter fun mg : Matrix (Fin κ) (Fin N) (ZMod p) × (Fin κ → ZMod p) =>
    vReinsPIReVerify (vReinsPIReDigest mg.1 D) mg.2 y' z' = true
  have hinj : Set.InjOn
      (Prod.fst : Matrix (Fin κ) (Fin N) (ZMod p) × (Fin κ → ZMod p) → _) (S : Set _) := by
    intro ⟨M1, γ1⟩ h1 ⟨M2, γ2⟩ h2 (hM : M1 = M2)
    subst hM
    refine Prod.ext rfl (funext fun c => ?_)
    have hc1 := congrFun (of_decide_eq_true (Finset.mem_filter.mp h1).2 c) w0
    have hc2 := congrFun (of_decide_eq_true (Finset.mem_filter.mp h2).2 c) w0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hc1 hc2
    exact mul_right_cancel₀ hw0 (add_left_cancel (hc1.symm.trans hc2))
  have hcard_le := Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_univ _) hinj
  dsimp only [S] at hcard_le
  rw [Finset.card_univ, Fintype.card_congr Matrix.of.symm] at hcard_le
  simpa [Fintype.card_fun, ZMod.card, ← pow_mul, mul_comm] using hcard_le

/-- **Statistical soundness**: over a prime field `ZMod p`, for any fixed `(y', z')` with
`y' ≠ D iStar` (independent of the uniform `(M, γ)`), `vReinsPIReVerify (M * D) γ y' z'`
accepts with probability at most `(1 / p) ^ κ`. -/
theorem vReinsPIRe_statistical_soundness_le {p κ N W : ℕ} [Fact p.Prime]
    (D : Matrix (Fin N) (Fin W) (ZMod p)) (iStar : Fin N)
    (y' : Fin W → ZMod p) (z' : Fin κ → Fin W → ZMod p) (hne : y' ≠ D iStar) :
    ((PMF.uniformOfFintype (Matrix (Fin κ) (Fin N) (ZMod p) × (Fin κ → ZMod p))).toOuterMeasure
        {mg | vReinsPIReVerify (vReinsPIReDigest mg.1 D) mg.2 y' z' = true}).toReal ≤
      (1 / (p : ℝ)) ^ κ := by
  classical
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos
  rw [PMF.toOuterMeasure_uniformOfFintype_toReal, one_div, inv_pow]
  have hcard_tot : (Fintype.card (Matrix (Fin κ) (Fin N) (ZMod p) × (Fin κ → ZMod p)) : ℝ) =
      (p : ℝ) ^ (κ * N) * (p : ℝ) ^ κ := by
    rw [Fintype.card_prod, Fintype.card_congr Matrix.of.symm]
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul, mul_comm N κ]
    push_cast
    rfl
  rw [hcard_tot, div_le_iff₀ (by positivity)]
  have hfilter_le : ((Finset.univ.filter fun mg : Matrix (Fin κ) (Fin N) (ZMod p) ×
      (Fin κ → ZMod p) =>
      vReinsPIReVerify (vReinsPIReDigest mg.1 D) mg.2 y' z' = true).card : ℝ) ≤
      (p : ℝ) ^ (κ * N) := by
    by_cases hy0 : y' = 0
    · subst hy0
      have hle := card_filter_vReinsPIReVerify_eq_zero_le D iStar z' hne.symm
      have hkN : κ * (N - 1) + κ = κ * N := by
        calc κ * (N - 1) + κ = κ * (N - 1 + 1) := by ring
          _ = κ * N := by rw [Nat.sub_add_cancel (Fin.pos iStar)]
      calc _ ≤ ((p ^ (κ * (N - 1)) * p ^ κ : ℕ) : ℝ) := by exact_mod_cast hle
        _ = (p : ℝ) ^ (κ * N) := by
          push_cast
          rw [← pow_add, hkN]
    · exact_mod_cast card_filter_vReinsPIReVerify_ne_zero_le D y' z' hy0
  calc _ ≤ (p : ℝ) ^ (κ * N) := hfilter_le
    _ = ((p : ℝ) ^ κ)⁻¹ * ((p : ℝ) ^ (κ * N) * (p : ℝ) ^ κ) := by field_simp

/-- **Masked statistical soundness**: for fixed vectors `v : Fin κ → Fin N → ZMod p` and
`M γ c := v c - γ c • e_{iStar}` (so the MAC query rows `M γ c + γ c • e_{iStar} = v c` do not
depend on `γ`), any fixed `(y', z')` with `y' ≠ D iStar` passes
`vReinsPIReVerify (M γ * D) γ y' z'` with probability at most `(1 / p) ^ κ` over uniform `γ`:
each coordinate `γ c` is the unique root of a nonzero linear equation. -/
theorem vReinsPIRe_statistical_soundness_masked_le {p κ N W : ℕ} [Fact p.Prime]
    (D : Matrix (Fin N) (Fin W) (ZMod p)) (iStar : Fin N)
    (v : Fin κ → Fin N → ZMod p) (y' : Fin W → ZMod p) (z' : Fin κ → Fin W → ZMod p)
    (hne : y' ≠ D iStar) :
    let e_i : Fin N → ZMod p := fun r => if r = iStar then 1 else 0
    let M_of : (Fin κ → ZMod p) → Matrix (Fin κ) (Fin N) (ZMod p) :=
      fun γ => Matrix.of fun c => v c - γ c • e_i
    ((PMF.uniformOfFintype (Fin κ → ZMod p)).toOuterMeasure
        {γ | vReinsPIReVerify (vReinsPIReDigest (M_of γ) D) γ y' z' = true}).toReal ≤
      (1 / (p : ℝ)) ^ κ := by
  classical
  dsimp only
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos
  obtain ⟨w0, h0⟩ := not_forall.mp fun h => hne (funext h)
  have hw0 : y' w0 - D iStar w0 ≠ 0 := sub_ne_zero.mpr h0
  rw [PMF.toOuterMeasure_uniformOfFintype_toReal, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ZMod.card, Nat.cast_pow, one_div, inv_pow, inv_eq_one_div]
  refine div_le_div_of_nonneg_right (by
    norm_cast
    refine Finset.card_le_one.mpr fun γ1 h1 γ2 h2 => funext fun c => ?_
    have hc (γ : Fin κ → ZMod p) (hv : vReinsPIReVerify (vReinsPIReDigest (Matrix.of fun c =>
        v c - γ c • fun r => ((if r = iStar then 1 else 0 : ℕ) : ZMod p)) D) γ y' z' = true) :
        γ c * (y' w0 - D iStar w0) = z' c w0 - ∑ r : Fin N, v c r * D r w0 := by
      have hcw := congrFun ((of_decide_eq_true hv) c) w0
      simp only [vReinsPIReDigest, Matrix.mul_apply, Matrix.of_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, Pi.add_apply, sub_mul, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
        ite_mul, zero_mul, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] at hcw
      linear_combination -hcw
    exact mul_right_cancel₀ hw0
      ((hc γ1 (Finset.mem_filter.mp h1).2).trans (hc γ2 (Finset.mem_filter.mp h2).2).symm))
    (by positivity)

end Cslib.Crypto.Protocols.PIR.Computational
