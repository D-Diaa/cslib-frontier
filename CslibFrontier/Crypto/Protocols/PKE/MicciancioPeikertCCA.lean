/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.Basic
public import CslibFrontier.Crypto.Computational.LWE.Trapdoor.Basic
public import CslibFrontier.Crypto.Computational.LWE.Trapdoor.FRD
public import CslibFrontier.Crypto.Computational.LWE.Trapdoor.Smudging
public import CslibFrontier.Crypto.Protocols.PKE.TagCHK

import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.HiddenBit
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Micciancio–Peikert trapdoor encryption: IND-CCA1 / IND-CCA2 without Gaussians

This module formalizes concrete intermediate steps toward the chosen-ciphertext secure public-key
encryption scheme of [MicciancioPeikert2012], Section 6.3, Theorem 6.3 (p. 35, CCA1) and the
Section 6.3 Construction remark on full CCA2 via strongly unforgeable one-time signatures (p. 34,
numbering following IACR ePrint 2011/501), over the power-of-two modulus `q = 2 ^ w`, built on top
of `CslibFrontier.Crypto.Computational.LWE.Trapdoor` (`taggedMatrix`, `trapdoorLWE`, `invertLWE`),
the unit-difference (FRD) tag encoding `CslibFrontier.Crypto.LWE.Trapdoor.frdMatrix`, interval
smudging `sampleBox` / `smudging_closeTo`, and the Canetti–Halevi–Katz / Kiltz transform
`TagPKE.cca2Advantage_le` (tracked in #13172). All error distributions are bounded on integer
intervals; no Gaussians are used.

* **The tag-based scheme (`mp12Scheme`):** The public key is `(A = [Abar | -Abar R], uvec)` and
  the secret key is the trapdoor `R`. A bit `μ` is encrypted under tag `u : Fin n → ZMod 2` as
  `(sᵀ A_u + (e_bar, e₁), ⟨s, uvec⟩ + e₀ + μ ⌊q/2⌋)` with `A_u = [Abar | -Abar R + H_u G]`
  (`mp12Encrypt`). Decryption inverts `g_{A_u}` with the trapdoor, re-checks the LWE relation and
  the error bounds `IsShortErr`, and decodes (`mp12Decrypt`). Correctness holds with probability
  `1` for nonzero tags (`mp12_correct`).
* **Punctured decryption (`mp12_punctured_decrypt_eq`):** Since decryption verifies its output,
  it agrees on every ciphertext (valid or malformed) with the trapdoor-free `mp12IdealDecrypt`;
  in particular the punctured key `taggedMatrix w Abar R (-H_{u*})` decrypts identically to
  `mp12IdealDecrypt` on all tags `u ≠ u*`.
* **Selective-tag CCA security (`mp12_selectiveCCA1_advantage_le`):** Concrete three-hop bound
  `2 * lhl + smudgingBound n w mbar BR P.Be P.B1 + LWE.advantage ... (mp12Reduction P A)`, via
  real key → punctured key (leftover-hash closeness of `(Abar, Abar R)` to uniform, twice),
  `e₁ + e_bar R` → fresh `e₁` (interval smudging), and LWE sample → uniform.
* **IND-CCA2 (`mp12_cca2Advantage_le`):** Applying `TagPKE.cca2Advantage_le` with a
  `Signature.Scheme` and injective `encodeVK` adds
  `(OTS.oneTimeSufCmaExperiment ((mp12Scheme P).cca2ToForger encodeVK A)).succProbability` to the
  selective-tag bound for any full two-phase `BitCCA2Adversary`.

## Main definitions

* `Cslib.Crypto.Protocols.MP12.PublicKey`, `Cslib.Crypto.Protocols.MP12.CtBody`,
  `Cslib.Crypto.Protocols.MP12.MP12Params`, `Cslib.Crypto.Protocols.MP12.MP12Params.Valid`:
  public keys, ciphertext bodies, parameter record, and admissibility predicate.
* `Cslib.Crypto.Protocols.MP12.tagMatrix`, `Cslib.Crypto.Protocols.MP12.encryptCore`,
  `Cslib.Crypto.Protocols.MP12.sampleSecret`, `Cslib.Crypto.Protocols.MP12.IsShortErr`:
  tag-shifted parity-check matrix, deterministic encryption core, secret sampler, and shortness
  check.
* `Cslib.Crypto.Protocols.MP12.mp12KeyGen`, `Cslib.Crypto.Protocols.MP12.mp12Encrypt`,
  `Cslib.Crypto.Protocols.MP12.mp12DecryptWith`, `Cslib.Crypto.Protocols.MP12.mp12Decrypt`,
  `Cslib.Crypto.Protocols.MP12.mp12IdealDecrypt`, `Cslib.Crypto.Protocols.MP12.mp12Scheme`:
  key generation, encryption, trapdoor/ideal decryption, and the `TagPKE` instance.
* `Cslib.Crypto.Protocols.MP12.lhlReal`, `Cslib.Crypto.Protocols.MP12.mp12ErrS`,
  `Cslib.Crypto.Protocols.MP12.smudgingBound`, `Cslib.Crypto.Protocols.MP12.mp12Reduction`:
  leftover-hash real distribution, LWE error sampler, interval-smudging error bound, and explicit
  decision-LWE reduction.

## Main results

* `Cslib.Crypto.Protocols.MP12.mp12_punctured_decrypt_eq`: punctured trapdoor decryption agrees
  with trapdoor-free ideal decryption on every ciphertext for every tag `u ≠ u*`.
* `Cslib.Crypto.Protocols.MP12.mp12_correct`: exact decryption correctness for nonzero tags.
* `Cslib.Crypto.Protocols.MP12.smudging_tv_le`: matrix-vector specialization of `smudging_closeTo`.
* `Cslib.Crypto.Protocols.MP12.mp12_selectiveCCA1_advantage_le`: concrete intermediate step toward
  [MicciancioPeikert2012], Section 6.3, Theorem 6.3 (p. 35, IACR ePrint 2011/501) for selective-tag
  CCA security.
* `Cslib.Crypto.Protocols.MP12.mp12_cca2Advantage_le`: concrete intermediate step combining
  `mp12_selectiveCCA1_advantage_le` with `TagPKE.cca2Advantage_le` for full two-phase
  `BitCCA2Adversary` ([MicciancioPeikert2012], Section 6.3, p. 34; [CanettiHaleviKatz2004],
  Section 3, Theorem 1, ePrint 2003/182; [Kiltz2006], Section 4.1, Theorem 4.1, TCC 2006 full
  version).

## Scope

* All bounds are concrete at fixed parameters over `ProbComp`, `ProbOracleComp`, and `Experiment`.
  Both `TagPKE.SelTagAdversary` and `BitCCA2Adversary` make arbitrary adaptive `ProbOracleComp`
  decryption queries before and after the challenge.
* Leftover-hash regularity is taken as a hypothesis `CloseTo (lhlReal P) uniform lhl` on `P.trapS`,
  and the computational step bounds the concrete advantage of `mp12Reduction` against a uniform
  secret and `(e₀, e_bar)`. `mp12Reduction` (as well as CHK's `cca2ToSelTag` and `cca2ToForger`)
  has no `IsPPT` / efficiency certificate (#5293, #13172), and no asymptotic family security theorem
  is claimed.

## References

* [D. Micciancio, C. Peikert, *Trapdoors for Lattices: Simpler, Tighter, Faster,
  Smaller*][MicciancioPeikert2012], Sections 5, 6.1, and 6.3 (p. 34 CCA2 remark and Theorem 6.3,
  p. 35, numbering following IACR ePrint 2011/501).
* [R. Canetti, S. Halevi, J. Katz, *Chosen-Ciphertext Security from Identity-Based
  Encryption*][CanettiHaleviKatz2004], EUROCRYPT 2004, LNCS 3027, pp. 207–222; Section 3,
  Theorem 1 (pp. 7–8 in IACR ePrint 2003/182).
* [E. Kiltz, *Chosen-Ciphertext Security from Tag-Based Encryption*][Kiltz2006], TCC 2006, LNCS
  3876, pp. 581–600; Section 3.2 and Section 4.1, Theorem 4.1 (p. 8 in the TCC 2006 full version).
-/

public section

namespace Cslib.Crypto.Protocols.MP12

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.LWE.Trapdoor Cslib.Probability
  Polynomial
open scoped NNReal ENNReal _root_.Matrix

/-! ### The MP12 tag-based scheme -/

variable {n mbar w : ℕ}

/-- An MP12 public key: the parity-check matrix `A = [Abar | -Abar R]` and the message-carrying
vector `uvec`. -/
structure PublicKey (n mbar w : ℕ) where
  /-- The parity-check matrix `[Abar | -Abar R]` (tag `0`). -/
  A : Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod (2 ^ w))
  /-- The message-carrying vector. -/
  uvec : Fin n → ZMod (2 ^ w)

/-- An MP12 ciphertext body `(b, c)`; the tag is transmitted separately. -/
abbrev CtBody (n mbar w : ℕ) : Type :=
  (Fin mbar ⊕ (Fin n × Fin w) → ZMod (2 ^ w)) × ZMod (2 ^ w)

/-- Parameters of the MP12 scheme: the FRD polynomial, error bounds `B_e`, `B₁`, and samplers for
the trapdoor `R`, `e_bar`, and `e₀`. -/
structure MP12Params (n mbar w : ℕ) where
  /-- The polynomial defining the FRD tag encoding. -/
  f : (ZMod 2)[X]
  /-- Bound on `e_bar` and `e₀`. -/
  Be : ℕ
  /-- Smudging bound on `e₁`. -/
  B1 : ℕ
  /-- Trapdoor sampler. -/
  trapS : ProbComp (Matrix (Fin mbar) (Fin n × Fin w) ℤ)
  /-- Sampler for `e_bar`. -/
  ebarS : ProbComp (Fin mbar → ℤ)
  /-- Sampler for `e₀`. -/
  e0S : ProbComp ℤ

/-- The tag-`u` matrix `A_u = [Abar | A₁ + H_u G]` computed from the public key alone. -/
@[expose] noncomputable def tagMatrix (f : (ZMod 2)[X]) (pk : PublicKey n mbar w)
    (u : Fin n → ZMod 2) : Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod (2 ^ w)) :=
  Matrix.fromCols pk.A.toCols₁ (pk.A.toCols₂ + frdMatrix w f u * gadgetMatrix w)

private theorem tagMatrix_taggedMatrix (f : (ZMod 2)[X])
    (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w))) (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (H : Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) (uvec : Fin n → ZMod (2 ^ w))
    (u : Fin n → ZMod 2) :
    tagMatrix f ⟨taggedMatrix w Abar R H, uvec⟩ u =
      taggedMatrix w Abar R (H + frdMatrix w f u) := by
  simp only [tagMatrix, taggedMatrix, Matrix.toCols₁_fromCols, Matrix.toCols₂_fromCols,
    taggedRightBlock, Matrix.add_mul]
  congr 1
  abel

/-- Deterministic core of encryption. -/
@[expose] noncomputable def encryptCore (f : (ZMod 2)[X]) (pk : PublicKey n mbar w)
    (u : Fin n → ZMod 2) (μ : Bool) (s : Fin n → ZMod (2 ^ w)) (ebar : Fin mbar → ℤ)
    (e1 : Fin n × Fin w → ℤ) (e0 : ℤ) : CtBody n mbar w :=
  (trapdoorLWE w (tagMatrix f pk u) s (Sum.elim ebar e1),
    s ⬝ᵥ pk.uvec + (e0 : ZMod (2 ^ w)) + LWE.encodeBit w μ)

/-- MP12 key generation. -/
@[expose] noncomputable def mp12KeyGen (P : MP12Params n mbar w) :
    ProbComp (PublicKey n mbar w × Matrix (Fin mbar) (Fin n × Fin w) ℤ) := do
  let Abar ← ProbComp.uniform (Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
  let R ← P.trapS
  let uvec ← ProbComp.uniform (Fin n → ZMod (2 ^ w))
  return (⟨taggedMatrix w Abar R 0, uvec⟩, R)

/-- The uniform LWE secret sampler. -/
@[expose] noncomputable def sampleSecret (n w : ℕ) : ProbComp (Fin n → ZMod (2 ^ w)) :=
  ProbComp.uniform (Fin n → ZMod (2 ^ w))

/-- MP12 encryption. -/
@[expose] noncomputable def mp12Encrypt (P : MP12Params n mbar w) (pk : PublicKey n mbar w)
    (u : Fin n → ZMod 2) (μ : Bool) : ProbComp (CtBody n mbar w) := do
  let s ← sampleSecret n w
  let ebar ← P.ebarS
  let e1 ← sampleBox (Fin n × Fin w) P.B1
  let e0 ← P.e0S
  return encryptCore P.f pk u μ s ebar e1 e0

/-- Shortness test applied by decryption. -/
@[expose] def IsShortErr (Be B1 : ℕ) (e : Fin mbar ⊕ (Fin n × Fin w) → ℤ) : Prop :=
  (∀ j, (e (Sum.inl j)).natAbs ≤ Be) ∧ ∀ p, (e (Sum.inr p)).natAbs ≤ B1

/-- Admissible MP12 parameters: FRD guards, support bounds of the samplers, and the
correctness/inversion margins. -/
structure MP12Params.Valid (P : MP12Params n mbar w) (BR : ℕ) : Prop where
  /-- The modulus bit-width is at least `1`. -/
  hw : 1 ≤ w
  /-- `f` is irreducible over `𝔽₂`. -/
  irreducible : Irreducible P.f
  /-- `f` has degree `n`. -/
  natDegree : P.f.natDegree = n
  /-- Trapdoor entries are bounded by `B_R`. -/
  trap_le : ∀ R ∈ (ProbComp.eval P.trapS).support, ∀ j p, (R j p).natAbs ≤ BR
  /-- `e_bar` is bounded by `B_e`. -/
  ebar_le : ∀ e ∈ (ProbComp.eval P.ebarS).support, ∀ j, (e j).natAbs ≤ P.Be
  /-- `e₀` is bounded by `B_e`. -/
  e0_le : ∀ e ∈ (ProbComp.eval P.e0S).support, e.natAbs ≤ P.Be
  /-- Inversion margin for the projected error. -/
  margin : 4 * (P.B1 + mbar * BR * P.Be) < 2 ^ w
  /-- Decoding margin. -/
  margin_e : 4 * P.Be < 2 ^ w

open Classical in
/-- Trapdoor decryption with tag offset `H₀`. -/
@[expose] noncomputable def mp12DecryptWith (P : MP12Params n mbar w)
    (H₀ : Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (pk : PublicKey n mbar w) (u : Fin n → ZMod 2) (ct : CtBody n mbar w) : Option Bool :=
  if u = 0 then none else
    let H := H₀ + frdMatrix w P.f u
    let se := invertLWE w pk.A.toCols₁ R H H⁻¹ ct.1
    if ct.1 = trapdoorLWE w (tagMatrix P.f pk u) se.1 se.2 ∧ IsShortErr P.Be P.B1 se.2 then
      some (LWE.decode w (ct.2 - se.1 ⬝ᵥ pk.uvec))
    else none

/-- MP12 decryption with the real secret key. -/
@[expose] noncomputable def mp12Decrypt (P : MP12Params n mbar w)
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ) (pk : PublicKey n mbar w) (u : Fin n → ZMod 2)
    (ct : CtBody n mbar w) : Option Bool :=
  mp12DecryptWith P 0 R pk u ct

open Classical in
/-- Ideal decryption from the public key alone. -/
@[expose] noncomputable def mp12IdealDecrypt (P : MP12Params n mbar w) (pk : PublicKey n mbar w)
    (u : Fin n → ZMod 2) (ct : CtBody n mbar w) : Option Bool :=
  if u = 0 then none else
    if h : ∃ se : (Fin n → ZMod (2 ^ w)) × (Fin mbar ⊕ (Fin n × Fin w) → ℤ),
        IsShortErr P.Be P.B1 se.2 ∧ ct.1 = trapdoorLWE w (tagMatrix P.f pk u) se.1 se.2 then
      some (LWE.decode w (ct.2 - (Classical.choose h).1 ⬝ᵥ pk.uvec))
    else none

private theorem natAbs_projectedError_le_of_short {Be B1 BR : ℕ}
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ) (hR : ∀ j p, (R j p).natAbs ≤ BR)
    {e : Fin mbar ⊕ (Fin n × Fin w) → ℤ} (he : IsShortErr Be B1 e) (p : Fin n × Fin w) :
    (projectedError R e p).natAbs ≤ mbar * BR * Be + B1 := by
  simp only [projectedError, Pi.add_apply, Matrix.vecMul, dotProduct, Function.comp_apply]
  calc _ ≤ (∑ j, e (Sum.inl j) * R j p).natAbs + (e (Sum.inr p)).natAbs := Int.natAbs_add_le _ _
    _ ≤ ∑ j, (e (Sum.inl j) * R j p).natAbs + B1 :=
      add_le_add (Int.natAbs_sum_le _ _) (he.2 p)
    _ ≤ ∑ _j : Fin mbar, Be * BR + B1 := by
      gcongr with j
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (he.1 j) (hR j p)
    _ = _ := by
      simp
      ring

private theorem invertLWE_of_short {Be B1 BR : ℕ}
    (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w))) (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (hR : ∀ j p, (R j p).natAbs ≤ BR) (hb : 4 * (B1 + mbar * BR * Be) < 2 ^ w)
    (hBe : 4 * Be < 2 ^ w) {H Hinv : Matrix (Fin n) (Fin n) (ZMod (2 ^ w))} (hH : H * Hinv = 1)
    (s : Fin n → ZMod (2 ^ w)) {e : Fin mbar ⊕ (Fin n × Fin w) → ℤ} (he : IsShortErr Be B1 e) :
    invertLWE w Abar R H Hinv (trapdoorLWE w (taggedMatrix w Abar R H) s e) = (s, e) := by
  refine invertLWE_trapdoorLWE w Abar R hH s e (fun p => ?_) (fun k => ?_)
  · have := natAbs_projectedError_le_of_short R hR he p
    omega
  · rcases k with j | p
    · have := he.1 j
      omega
    · have := he.2 p
      omega

private theorem toCols₁_taggedMatrix (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ) (H : Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) :
    (taggedMatrix w Abar R H).toCols₁ = Abar :=
  Matrix.toCols₁_fromCols _ _

private theorem mp12DecryptWith_eq_ideal (P : MP12Params n mbar w) {BR : ℕ}
    (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w))) (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (H₀ : Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) (uvec : Fin n → ZMod (2 ^ w))
    (hR : ∀ j p, (R j p).natAbs ≤ BR) (hb : 4 * (P.B1 + mbar * BR * P.Be) < 2 ^ w)
    (hBe : 4 * P.Be < 2 ^ w) (u : Fin n → ZMod 2)
    (hu : u ≠ 0 → IsUnit (H₀ + frdMatrix w P.f u)) (ct : CtBody n mbar w) :
    mp12DecryptWith P H₀ R ⟨taggedMatrix w Abar R H₀, uvec⟩ u ct =
      mp12IdealDecrypt P ⟨taggedMatrix w Abar R H₀, uvec⟩ u ct := by
  unfold mp12DecryptWith mp12IdealDecrypt
  by_cases hu0 : u = 0
  · simp [hu0]
  have hH : (H₀ + frdMatrix w P.f u) * (H₀ + frdMatrix w P.f u)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hu hu0))
  have hinv := fun s e (he : IsShortErr P.Be P.B1 e) =>
    invertLWE_of_short Abar R hR hb hBe hH s he
  simp only [hu0, ite_false]
  split_ifs with hv h h
  · obtain ⟨hcs, hce⟩ := Classical.choose_spec h
    generalize Classical.choose h = se at hcs hce ⊢
    simp only [toCols₁_taggedMatrix, tagMatrix_taggedMatrix] at hce ⊢
    have h1 := hinv se.1 se.2 hcs
    rw [← hce] at h1
    rw [h1]
  · obtain ⟨heq, hs⟩ := hv
    exact absurd ⟨_, hs, heq⟩ h
  · obtain ⟨⟨s, e⟩, hs, hct⟩ := h
    simp only [toCols₁_taggedMatrix, tagMatrix_taggedMatrix] at hv hct
    rw [hct, hinv s e hs] at hv
    exact absurd ⟨rfl, hs⟩ hv
  · rfl

private theorem mp12Decrypt_eq_ideal (P : MP12Params n mbar w) {BR : ℕ} (hP : P.Valid BR)
    (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w))) (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (uvec : Fin n → ZMod (2 ^ w)) (hR : ∀ j p, (R j p).natAbs ≤ BR) (u : Fin n → ZMod 2)
    (ct : CtBody n mbar w) :
    mp12Decrypt P R ⟨taggedMatrix w Abar R 0, uvec⟩ u ct =
      mp12IdealDecrypt P ⟨taggedMatrix w Abar R 0, uvec⟩ u ct :=
  mp12DecryptWith_eq_ideal P Abar R 0 uvec hR hP.margin hP.margin_e u
    (fun hu => by simpa using frdMatrix_isUnit hP.irreducible hP.natDegree hu) ct

/-- Punctured decryption ([MicciancioPeikert2012], proof of Theorem 6.3, IACR ePrint 2011/501):
with the punctured key `taggedMatrix w Abar R (-H_{u*})`, trapdoor decryption with offset
`-H_{u*}` agrees with ideal decryption on every ciphertext (valid or malformed) for every tag
`u ≠ u*`. -/
theorem mp12_punctured_decrypt_eq (P : MP12Params n mbar w) {BR : ℕ} (hP : P.Valid BR)
    (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w))) (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (uvec : Fin n → ZMod (2 ^ w)) (hR : ∀ j p, (R j p).natAbs ≤ BR)
    {ustar u : Fin n → ZMod 2} (hu : u ≠ ustar) (ct : CtBody n mbar w) :
    mp12DecryptWith P (-frdMatrix w P.f ustar) R
        ⟨taggedMatrix w Abar R (-frdMatrix w P.f ustar), uvec⟩ u ct =
      mp12IdealDecrypt P ⟨taggedMatrix w Abar R (-frdMatrix w P.f ustar), uvec⟩ u ct :=
  mp12DecryptWith_eq_ideal P Abar R _ uvec hR hP.margin hP.margin_e u (fun _ => by
    simpa [neg_add_eq_sub] using frdMatrix_sub_isUnit hP.irreducible hP.natDegree hu) ct

private theorem mp12Decrypt_encryptCore (P : MP12Params n mbar w) {BR : ℕ} (hP : P.Valid BR)
    (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w))) (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (uvec : Fin n → ZMod (2 ^ w)) (hR : ∀ j p, (R j p).natAbs ≤ BR) {u : Fin n → ZMod 2}
    (hu : u ≠ 0) (μ : Bool) (s : Fin n → ZMod (2 ^ w))
    {ebar : Fin mbar → ℤ} {e1 : Fin n × Fin w → ℤ} {e0 : ℤ}
    (hebar : ∀ j, (ebar j).natAbs ≤ P.Be) (he1 : ∀ p, (e1 p).natAbs ≤ P.B1)
    (he0 : e0.natAbs ≤ P.Be) :
    mp12Decrypt P R ⟨taggedMatrix w Abar R 0, uvec⟩ u
      (encryptCore P.f ⟨taggedMatrix w Abar R 0, uvec⟩ u μ s ebar e1 e0) = some μ := by
  have hH : (0 + frdMatrix w P.f u) * (0 + frdMatrix w P.f u)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (by simpa using frdMatrix_isUnit hP.irreducible hP.natDegree hu))
  have hs : IsShortErr P.Be P.B1 (Sum.elim ebar e1) := ⟨hebar, he1⟩
  have hinv := invertLWE_of_short Abar R hR hP.margin hP.margin_e hH s hs
  have := hP.margin_e
  unfold mp12Decrypt mp12DecryptWith encryptCore
  simp only [hu, ite_false]
  split_ifs with hv
  · simp only [toCols₁_taggedMatrix, tagMatrix_taggedMatrix, hinv]
    congr 1
    have h4 : 4 * e0.natAbs < 2 ^ w := by omega
    have hw : 0 < w := by
      have := hP.hw
      omega
    convert LWE.decode_eq_of_error hw μ e0 h4 using 2
    simp only [LWE.encodeBit]
    push_cast
    ring
  · simp only [toCols₁_taggedMatrix, tagMatrix_taggedMatrix, hinv] at hv
    simp [hs] at hv

/-- Correctness ([MicciancioPeikert2012], Section 6.3, IACR ePrint 2011/501): for a nonzero tag,
decryption returns the encrypted bit with probability `1`. -/
theorem mp12_correct (P : MP12Params n mbar w) {BR : ℕ} (hP : P.Valid BR)
    (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w))) {R : Matrix (Fin mbar) (Fin n × Fin w) ℤ}
    (hR : R ∈ (ProbComp.eval P.trapS).support) (uvec : Fin n → ZMod (2 ^ w))
    {u : Fin n → ZMod 2} (hu : u ≠ 0) (μ : Bool) :
    ProbComp.eval (mp12Decrypt P R ⟨taggedMatrix w Abar R 0, uvec⟩ u <$>
      mp12Encrypt P ⟨taggedMatrix w Abar R 0, uvec⟩ u μ) = PMF.pure (some μ) := by
  rw [ProbComp.eval_map]
  refine Cslib.Probability.PMF.map_eq_pure_iff.mpr fun ct hct => ?_
  unfold mp12Encrypt at hct
  supp_cases hct
  rename_i s _ ebar hebar e1 he1 e0 he0
  exact mp12Decrypt_encryptCore P hP Abar R uvec (hP.trap_le R hR) hu μ s (hP.ebar_le _ hebar)
    (natAbs_le_of_mem_support_sampleBox he1) (hP.e0_le _ he0)

/-- MP12 as a tag-based public-key encryption scheme. -/
noncomputable abbrev mp12Scheme (P : MP12Params n mbar w) :
    TagPKE (PublicKey n mbar w) (Matrix (Fin mbar) (Fin n × Fin w) ℤ) (Fin n → ZMod 2)
      (CtBody n mbar w) where
  keyGen := mp12KeyGen P
  encrypt := mp12Encrypt P
  decrypt := mp12Decrypt P

private def restrictTo {T C : Type} [DecidableEq T] (tag : T) (O : T → C → Option Bool) :
    T × C → Option Bool :=
  fun q => if q.1 = tag then none else O q.1 q.2

private noncomputable def selTail (P : MP12Params n mbar w)
    (A : TagPKE.SelTagAdversary (PublicKey n mbar w) (Fin n → ZMod 2) (CtBody n mbar w))
    (c : (Fin n → ZMod 2) × A.St) (pk : PublicKey n mbar w)
    (O : (Fin n → ZMod 2) × CtBody n mbar w → Option Bool) : Experiment := do
  let decO := fun q => pure (O q)
  let st ← (A.phase1 c.2 pk).run decO
  let μ ← ProbComp.uniform Bool
  let ct ← mp12Encrypt P pk c.1 μ
  let μ' ← (A.phase2 st ct).run decO
  return (μ' == μ)

private theorem selTagGame_mp12 (P : MP12Params n mbar w)
    (A : TagPKE.SelTagAdversary (PublicKey n mbar w) (Fin n → ZMod 2) (CtBody n mbar w)) :
    (mp12Scheme P).selTagGame A = A.commit >>= fun c => mp12KeyGen P >>= fun k =>
      selTail P A c k.1 (restrictTo c.1 (mp12Decrypt P k.2 k.1)) := rfl

/-! ### Hop 1: real key → punctured key (leftover hash lemma, twice) -/

/-- The joint law of `(Abar, Abar R)`; its distance from uniform is the leftover-hash term. -/
@[expose] noncomputable def lhlReal (P : MP12Params n mbar w) :
    PMF (Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)) ×
      Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w))) :=
  ProbComp.eval do
    let Abar ← ProbComp.uniform (Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    let R ← P.trapS
    return (Abar, Abar * R.map (Int.cast : ℤ → ZMod (2 ^ w)))

private noncomputable def idealTail (P : MP12Params n mbar w)
    (A : TagPKE.SelTagAdversary (PublicKey n mbar w) (Fin n → ZMod 2) (CtBody n mbar w))
    (c : (Fin n → ZMod 2) × A.St)
    (x : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)) × Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w))) :
    Game :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))).bind fun uvec =>
    ProbComp.eval (selTail P A c ⟨Matrix.fromCols x.1 (-x.2), uvec⟩
      (restrictTo c.1 (mp12IdealDecrypt P ⟨Matrix.fromCols x.1 (-x.2), uvec⟩)))

private noncomputable def puncturedGame (P : MP12Params n mbar w)
    (A : TagPKE.SelTagAdversary (PublicKey n mbar w) (Fin n → ZMod 2) (CtBody n mbar w)) :
    Experiment := do
  let c ← A.commit
  let Abar ← ProbComp.uniform (Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
  let R ← P.trapS
  let uvec ← ProbComp.uniform (Fin n → ZMod (2 ^ w))
  let pk : PublicKey n mbar w := ⟨taggedMatrix w Abar R (-frdMatrix w P.f c.1), uvec⟩
  selTail P A c pk (restrictTo c.1 (mp12DecryptWith P (-frdMatrix w P.f c.1) R pk))

private theorem eval_selTagGame_mp12 (P : MP12Params n mbar w) {BR : ℕ} (hP : P.Valid BR)
    (A : TagPKE.SelTagAdversary (PublicKey n mbar w) (Fin n → ZMod 2) (CtBody n mbar w)) :
    ProbComp.eval ((mp12Scheme P).selTagGame A) =
      (ProbComp.eval A.commit).bind fun c => (lhlReal P).bind (idealTail P A c) := by
  rw [selTagGame_mp12]
  simp only [ProbComp.eval_bind, mp12KeyGen, lhlReal, idealTail, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind, ProbComp.eval_uniform]
  refine congrArg (PMF.bind _) (funext fun c => congrArg (PMF.bind _) (funext fun Abar =>
    Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun R hR =>
      congrArg (PMF.bind _) (funext fun uvec => ?_)))
  have hA : taggedMatrix w Abar R 0 = Matrix.fromCols Abar (-(Abar * R.map Int.cast)) := by
    simp [taggedMatrix, taggedRightBlock]
  have hO : mp12Decrypt P R ⟨taggedMatrix w Abar R 0, uvec⟩ =
      mp12IdealDecrypt P ⟨taggedMatrix w Abar R 0, uvec⟩ :=
    funext₂ fun u ct => mp12Decrypt_eq_ideal P hP Abar R uvec (hP.trap_le R hR) u ct
  rw [hO, hA]

private theorem eval_puncturedGame (P : MP12Params n mbar w) {BR : ℕ} (hP : P.Valid BR)
    (A : TagPKE.SelTagAdversary (PublicKey n mbar w) (Fin n → ZMod 2) (CtBody n mbar w)) :
    ProbComp.eval (puncturedGame P A) =
      (ProbComp.eval A.commit).bind fun c => (lhlReal P).bind fun x =>
        idealTail P A c (x.1, x.2 + frdMatrix w P.f c.1 * gadgetMatrix w) := by
  simp only [puncturedGame, ProbComp.eval_bind, lhlReal, idealTail, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind, ProbComp.eval_uniform]
  refine congrArg (PMF.bind _) (funext fun c => congrArg (PMF.bind _) (funext fun Abar =>
    Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun R hR =>
      congrArg (PMF.bind _) (funext fun uvec => ?_)))
  have hA : taggedMatrix w Abar R (-frdMatrix w P.f c.1) = Matrix.fromCols Abar
      (-(Abar * R.map Int.cast + frdMatrix w P.f c.1 * gadgetMatrix w)) := by
    rw [taggedMatrix, taggedRightBlock, neg_add, Matrix.neg_mul, sub_eq_add_neg, add_comm]
  have hO : restrictTo c.1 (mp12DecryptWith P (-frdMatrix w P.f c.1) R
        ⟨taggedMatrix w Abar R (-frdMatrix w P.f c.1), uvec⟩) =
      restrictTo c.1 (mp12IdealDecrypt P ⟨taggedMatrix w Abar R (-frdMatrix w P.f c.1), uvec⟩) := by
    funext ⟨u, ct⟩
    unfold restrictTo
    split_ifs with hu
    · rfl
    · exact mp12_punctured_decrypt_eq P hP Abar R uvec (hP.trap_le R hR) hu ct
  rw [hO, hA]

private theorem advantage_real_punctured_le (P : MP12Params n mbar w) {BR : ℕ} (hP : P.Valid BR)
    (A : TagPKE.SelTagAdversary (PublicKey n mbar w) (Fin n → ZMod 2) (CtBody n mbar w))
    {lhl : ℝ≥0}
    (hlhl : Cslib.Probability.CloseTo (lhlReal P)
      (Cslib.Probability.PMF.uniformOfFintype _) lhl) :
    Game.advantage (ProbComp.eval ((mp12Scheme P).selTagGame A))
      (ProbComp.eval (puncturedGame P A)) ≤ 2 * lhl := by
  rw [eval_selTagGame_mp12 P hP, eval_puncturedGame P hP]
  refine Game.advantage_bind_le_of_support _ _ _ fun c _ => ?_
  have hU := Cslib.Probability.PMF.uniformOfFintype_bind_equiv
    ((Equiv.refl _).prodCongr (Equiv.addRight (frdMatrix w P.f c.1 * gadgetMatrix w)))
    (idealTail P A c)
  calc _ ≤ _ := Game.advantage_triangle _
        ((Cslib.Probability.PMF.uniformOfFintype _).bind (idealTail P A c)) _
    _ ≤ lhl + lhl := by
      refine add_le_add (Game.advantage_bind_le_of_closeTo hlhl _) ?_
      rw [← hU, Game.advantage_comm]
      exact Game.advantage_bind_le_of_closeTo hlhl _
    _ = 2 * lhl := (two_mul _).symm

/-! ### Hops 2 and 3: smudging and decision-LWE -/

private def lweMatrix (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (uvec : Fin n → ZMod (2 ^ w)) : Matrix (Fin (mbar + 1)) (Fin n) (ZMod (2 ^ w)) :=
  Fin.cons uvec Abarᵀ

private def lweAbar (M : Matrix (Fin (mbar + 1)) (Fin n) (ZMod (2 ^ w))) :
    Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)) :=
  Matrix.of fun i j => M j.succ i

@[simp] private theorem lweAbar_lweMatrix (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (uvec : Fin n → ZMod (2 ^ w)) : lweAbar (lweMatrix Abar uvec) = Abar := by
  ext i j
  rfl

@[simp] private theorem lweMatrix_zero (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (uvec : Fin n → ZMod (2 ^ w)) : lweMatrix Abar uvec 0 = uvec := rfl

private def lweMatrixEquiv :
    (Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)) × (Fin n → ZMod (2 ^ w))) ≃
      Matrix (Fin (mbar + 1)) (Fin n) (ZMod (2 ^ w)) where
  toFun x := lweMatrix x.1 x.2
  invFun M := (lweAbar M, M 0)
  left_inv x := by simp
  right_inv M := by
    ext i j
    exact Fin.cases rfl (fun k => rfl) i

private theorem bind_uniform_lweMatrix {α : Type}
    (f : Matrix (Fin (mbar + 1)) (Fin n) (ZMod (2 ^ w)) → PMF α) :
    (Cslib.Probability.PMF.uniformOfFintype _).bind f =
      (Cslib.Probability.PMF.uniformOfFintype (Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))).bind
        fun Abar => (Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))).bind
          fun uvec => f (lweMatrix Abar uvec) := by
  relabel_uniform lweMatrixEquiv.symm with x
  exact congrArg f (lweMatrixEquiv.apply_symm_apply x).symm

private noncomputable def smudgedCt (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (b : Fin (mbar + 1) → ZMod (2 ^ w)) (μ : Bool) (e1 : Fin n × Fin w → ℤ) : CtBody n mbar w :=
  (Sum.elim (fun j => b j.succ)
      (-((fun j => b j.succ) ᵥ* R.map Int.cast) + (Int.cast ∘ e1 : _ → ZMod (2 ^ w))),
    b 0 + LWE.encodeBit w μ)

private noncomputable def redGuess (P : MP12Params n mbar w)
    (A : TagPKE.SelTagAdversary (PublicKey n mbar w) (Fin n → ZMod 2) (CtBody n mbar w))
    (st : A.St) (O : (Fin n → ZMod 2) × CtBody n mbar w → Option Bool)
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ) (b : Fin (mbar + 1) → ZMod (2 ^ w)) (μ : Bool) :
    Experiment := do
  let e1 ← sampleBox (Fin n × Fin w) P.B1
  let μ' ← (A.phase2 st (smudgedCt R b μ e1)).run fun q => pure (O q)
  return (μ' == μ)

/-- The decision-LWE distinguisher built from a selective-tag adversary: it samples its own
trapdoor `R`, publishes the punctured key built from the LWE matrix, answers decryption queries
through the trapdoor, and embeds the LWE sample in the challenge. -/
@[expose] noncomputable def mp12Reduction (P : MP12Params n mbar w)
    (A : TagPKE.SelTagAdversary (PublicKey n mbar w) (Fin n → ZMod 2) (CtBody n mbar w))
    (M : Matrix (Fin (mbar + 1)) (Fin n) (ZMod (2 ^ w))) (b : Fin (mbar + 1) → ZMod (2 ^ w)) :
    Experiment := do
  let (tag, st0) ← A.commit
  let R ← P.trapS
  let Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)) := Matrix.of fun i j => M j.succ i
  let pk : PublicKey n mbar w := ⟨taggedMatrix w Abar R (-frdMatrix w P.f tag), M 0⟩
  let decO : (Fin n → ZMod 2) × CtBody n mbar w → ProbComp (Option Bool) := fun q =>
    pure (if q.1 = tag then none else mp12DecryptWith P (-frdMatrix w P.f tag) R pk q.1 q.2)
  let st ← (A.phase1 st0 pk).run decO
  let μ ← ProbComp.uniform Bool
  let e1 ← sampleBox (Fin n × Fin w) P.B1
  let ct : CtBody n mbar w :=
    (Sum.elim (fun j => b j.succ)
        (-((fun j => b j.succ) ᵥ* R.map Int.cast) + (Int.cast ∘ e1 : _ → ZMod (2 ^ w))),
      b 0 + LWE.encodeBit w μ)
  let μ' ← (A.phase2 st ct).run decO
  return (μ' == μ)

/-- The LWE error sampler `(e₀, e_bar)` of the reduction. -/
@[expose] noncomputable def mp12ErrS (P : MP12Params n mbar w) :
    ProbComp (Fin (mbar + 1) → ZMod (2 ^ w)) := do
  let ebar ← P.ebarS
  let e0 ← P.e0S
  return Fin.cons (e0 : ZMod (2 ^ w)) fun j => (ebar j : ZMod (2 ^ w))

private theorem encryptCore_punctured (f : (ZMod 2)[X])
    (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w))) (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (uvec : Fin n → ZMod (2 ^ w)) (u : Fin n → ZMod 2) (μ : Bool) (s : Fin n → ZMod (2 ^ w))
    (ebar : Fin mbar → ℤ) (e1 : Fin n × Fin w → ℤ) (e0 : ℤ) :
    encryptCore f ⟨taggedMatrix w Abar R (-frdMatrix w f u), uvec⟩ u μ s ebar e1 e0 =
      smudgedCt R (lweMatrix Abar uvec *ᵥ s + Fin.cons (e0 : ZMod (2 ^ w))
        fun j => (ebar j : ZMod (2 ^ w))) μ (e1 + ebar ᵥ* R) := by
  set b : Fin (mbar + 1) → ZMod (2 ^ w) := lweMatrix Abar uvec *ᵥ s + Fin.cons (e0 : ZMod (2 ^ w))
    fun j => (ebar j : ZMod (2 ^ w))
  have hb0 : (fun j => b j.succ) = s ᵥ* Abar + Int.cast ∘ ebar := by
    funext j
    change (fun k => Abar k j) ⬝ᵥ s + _ = s ⬝ᵥ (fun k => Abar k j) + _
    rw [dotProduct_comm]
    rfl
  have hc0 : b 0 = s ⬝ᵥ uvec + e0 := by
    change uvec ⬝ᵥ s + _ = _
    rw [dotProduct_comm]
    rfl
  have hcast : (Int.cast ∘ (ebar ᵥ* R) : _ → ZMod (2 ^ w)) = (Int.cast ∘ ebar) ᵥ* R.map Int.cast :=
    funext (RingHom.map_vecMul (Int.castRingHom (ZMod (2 ^ w))) R ebar)
  rw [encryptCore, tagMatrix_taggedMatrix, neg_add_cancel]
  simp only [smudgedCt, hb0, hc0, trapdoorLWE, taggedMatrix, taggedRightBlock, Matrix.zero_mul,
    zero_sub, Matrix.vecMul_fromCols]
  refine Prod.ext (funext fun k => ?_) rfl
  rcases k with j | p
  · rfl
  · have := congrFun hcast p
    simp only [Function.comp_apply] at this
    simp only [Pi.add_apply, Sum.elim_inr, Function.comp_apply, Int.cast_add, this,
      Matrix.add_vecMul, Matrix.vecMul_neg, Matrix.vecMul_vecMul, Pi.neg_apply]
    abel

private theorem natAbs_vecMul_le {Be BR : ℕ} {ebar : Fin mbar → ℤ}
    {R : Matrix (Fin mbar) (Fin n × Fin w) ℤ} (he : ∀ j, (ebar j).natAbs ≤ Be)
    (hR : ∀ j p, (R j p).natAbs ≤ BR) (p : Fin n × Fin w) :
    ((ebar ᵥ* R) p).natAbs ≤ mbar * BR * Be := by
  calc _ ≤ ∑ j, (ebar j * R j p).natAbs := Int.natAbs_sum_le _ _
    _ ≤ ∑ _j : Fin mbar, Be * BR := by
      gcongr with j
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (he j) (hR j p)
    _ = _ := by
      simp
      ring

/-- The smudging statistical-distance term `n w · mbar B_R B_e / (2 B₁ + 1)`. -/
@[expose] noncomputable def smudgingBound (n w mbar BR Be B1 : ℕ) : ℝ≥0 :=
  ((n * w * (mbar * BR * Be) : ℕ) : ℝ≥0) / (2 * B1 + 1)

private noncomputable def redGuessShift (P : MP12Params n mbar w)
    (A : TagPKE.SelTagAdversary (PublicKey n mbar w) (Fin n → ZMod 2) (CtBody n mbar w))
    (st : A.St) (O : (Fin n → ZMod 2) × CtBody n mbar w → Option Bool)
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ) (b : Fin (mbar + 1) → ZMod (2 ^ w)) (μ : Bool)
    (t : Fin n × Fin w → ℤ) : Experiment := do
  let e1 ← sampleBox (Fin n × Fin w) P.B1
  let μ' ← (A.phase2 st (smudgedCt R b μ (e1 + t))).run fun q => pure (O q)
  return (μ' == μ)

private theorem eval_redGuessShift (P : MP12Params n mbar w)
    (A : TagPKE.SelTagAdversary (PublicKey n mbar w) (Fin n → ZMod 2) (CtBody n mbar w))
    (st : A.St) (O : (Fin n → ZMod 2) × CtBody n mbar w → Option Bool)
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ) (b : Fin (mbar + 1) → ZMod (2 ^ w)) (μ : Bool)
    (t : Fin n × Fin w → ℤ) :
    ProbComp.eval (redGuessShift P A st O R b μ t) =
      (ProbComp.eval (sampleBox (Fin n × Fin w) P.B1)).bind fun e1 =>
        (ProbComp.eval ((A.phase2 st (smudgedCt R b μ (e1 + t))).run fun q => pure (O q))).bind
          fun a => PMF.pure (a == μ) := by
  simp only [redGuessShift, ProbComp.eval_bind, ProbComp.eval_pure]

private theorem advantage_redGuessShift_le (P : MP12Params n mbar w) {BR : ℕ}
    (A : TagPKE.SelTagAdversary (PublicKey n mbar w) (Fin n → ZMod 2) (CtBody n mbar w))
    (st : A.St) (O : (Fin n → ZMod 2) × CtBody n mbar w → Option Bool)
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ) (b : Fin (mbar + 1) → ZMod (2 ^ w)) (μ : Bool)
    {t : Fin n × Fin w → ℤ} (ht : ∀ p, (t p).natAbs ≤ mbar * BR * P.Be) :
    Game.advantage (ProbComp.eval (redGuessShift P A st O R b μ t))
      (ProbComp.eval (redGuess P A st O R b μ)) ≤ smudgingBound n w mbar BR P.Be P.B1 := by
  have h := Game.advantage_bind_le_of_closeTo (smudging_closeTo P.B1 t ht) fun e1 =>
    (ProbComp.eval ((A.phase2 st (smudgedCt R b μ e1)).run fun q => pure (O q))).bind fun a =>
      PMF.pure (a == μ)
  simp only [Fintype.card_prod, Fintype.card_fin, PMF.bind_map, Function.comp_def] at h
  simpa only [eval_redGuessShift, redGuess, smudgingBound, ProbComp.eval_bind,
    ProbComp.eval_pure] using h

/-- Interval smudging (zero Gaussians): shifting the uniform box `[-B₁, B₁]^{n w}` by `e_bar R`,
with `|e_bar| ≤ B_e` and `|R| ≤ B_R`, moves it by statistical distance at most
`n w · mbar B_R B_e / (2 B₁ + 1)`. -/
theorem smudging_tv_le {Be BR B1 : ℕ} {ebar : Fin mbar → ℤ}
    {R : Matrix (Fin mbar) (Fin n × Fin w) ℤ} (he : ∀ j, (ebar j).natAbs ≤ Be)
    (hR : ∀ j p, (R j p).natAbs ≤ BR) :
    Cslib.Probability.CloseTo
      ((ProbComp.eval (sampleBox (Fin n × Fin w) B1)).map (· + ebar ᵥ* R))
      (ProbComp.eval (sampleBox (Fin n × Fin w) B1)) (smudgingBound n w mbar BR Be B1) := by
  simpa [smudgingBound] using smudging_closeTo B1 (ebar ᵥ* R) (natAbs_vecMul_le he hR)

private theorem mp12Reduction_eq (P : MP12Params n mbar w)
    (A : TagPKE.SelTagAdversary (PublicKey n mbar w) (Fin n → ZMod 2) (CtBody n mbar w))
    (M : Matrix (Fin (mbar + 1)) (Fin n) (ZMod (2 ^ w))) (b : Fin (mbar + 1) → ZMod (2 ^ w)) :
    mp12Reduction P A M b = (do
      let c ← A.commit
      let R ← P.trapS
      let pk : PublicKey n mbar w := ⟨taggedMatrix w (lweAbar M) R (-frdMatrix w P.f c.1), M 0⟩
      let O := restrictTo c.1 (mp12DecryptWith P (-frdMatrix w P.f c.1) R pk)
      let st ← (A.phase1 c.2 pk).run fun q => pure (O q)
      let μ ← ProbComp.uniform Bool
      redGuess P A st O R b μ) := rfl

private theorem advantage_punctured_lwe_le (P : MP12Params n mbar w) {BR : ℕ} (hP : P.Valid BR)
    (A : TagPKE.SelTagAdversary (PublicKey n mbar w) (Fin n → ZMod 2) (CtBody n mbar w)) :
    Game.advantage (ProbComp.eval (puncturedGame P A))
      (LWE.realGame (ProbComp.eval (sampleSecret n w)) (ProbComp.eval (mp12ErrS P))
        (mp12Reduction P A)) ≤ smudgingBound n w mbar BR P.Be P.B1 := by
  simp only [puncturedGame, selTail, mp12Encrypt, LWE.realGame, LWE.eval_realExperiment,
    mp12Reduction_eq, mp12ErrS, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
    Cslib.Probability.PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.pure_bind,
    bind_uniform_lweMatrix, lweAbar_lweMatrix, lweMatrix_zero]
  simp only [PMF.bind_comm _ (ProbComp.eval (sampleSecret n w))]
  simp only [PMF.bind_comm _ (ProbComp.eval P.ebarS)]
  simp only [PMF.bind_comm _ (ProbComp.eval P.e0S)]
  simp only [PMF.bind_comm _ (ProbComp.eval A.commit)]
  simp only [PMF.bind_comm _
    (Cslib.Probability.PMF.uniformOfFintype (Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w))))]
  simp only [PMF.bind_comm _ (Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod (2 ^ w)))]
  simp only [encryptCore_punctured, ← eval_redGuessShift]
  peel_binds
  rename_i Abar _ c _ e0 _ ebar hebar s _ R hR st _
  exact advantage_redGuessShift_le P A st _ R _ _
    (natAbs_vecMul_le (hP.ebar_le _ hebar) (hP.trap_le _ hR))

private noncomputable def redStage (P : MP12Params n mbar w)
    (A : TagPKE.SelTagAdversary (PublicKey n mbar w) (Fin n → ZMod 2) (CtBody n mbar w))
    (st : A.St) (O : (Fin n → ZMod 2) × CtBody n mbar w → Option Bool)
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ) (b : Fin (mbar + 1) → ZMod (2 ^ w)) :
    ProbComp Bool := do
  let e1 ← sampleBox (Fin n × Fin w) P.B1
  (A.phase2 st (smudgedCt R b false e1)).run fun q => pure (O q)

private theorem smudgedCt_sub_single (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (b : Fin (mbar + 1) → ZMod (2 ^ w)) (μ : Bool) (e1 : Fin n × Fin w → ℤ) :
    smudgedCt R (b - Pi.single 0 (LWE.encodeBit w μ)) μ e1 = smudgedCt R b false e1 := by
  simp [smudgedCt, LWE.encodeBit, Fin.succ_ne_zero]

private theorem bind_uniform_redGuess (P : MP12Params n mbar w)
    (A : TagPKE.SelTagAdversary (PublicKey n mbar w) (Fin n → ZMod 2) (CtBody n mbar w))
    (st : A.St) (O : (Fin n → ZMod 2) × CtBody n mbar w → Option Bool)
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ) (μ : Bool) :
    (Cslib.Probability.PMF.uniformOfFintype (Fin (mbar + 1) → ZMod (2 ^ w))).bind
        (fun b => ProbComp.eval (redGuess P A st O R b μ)) =
      ((Cslib.Probability.PMF.uniformOfFintype _).bind
        fun b => ProbComp.eval (redStage P A st O R b)).map (· == μ) := by
  rw [PMF.map_bind]
  relabel_uniform ← (Equiv.subRight
    (Pi.single (M := fun _ : Fin (mbar + 1) => ZMod (2 ^ w)) 0 (LWE.encodeBit w μ))) with b
  simp only [redGuess, redStage, ProbComp.eval_bind, ProbComp.eval_pure, Equiv.subRight_apply,
    smudgedCt_sub_single, PMF.map_bind]
  rfl

private theorem randomGame_mp12Reduction (P : MP12Params n mbar w)
    (A : TagPKE.SelTagAdversary (PublicKey n mbar w) (Fin n → ZMod 2) (CtBody n mbar w)) :
    LWE.randomGame (mp12Reduction P A) = Cslib.Probability.PMF.uniformOfFintype Bool := by
  simp only [LWE.randomGame, LWE.eval_randomExperiment, mp12Reduction_eq, ProbComp.eval_bind,
    ProbComp.eval_uniform]
  simp only [PMF.bind_comm (Cslib.Probability.PMF.uniformOfFintype (Fin (mbar + 1) → ZMod (2 ^ w)))]
  simp only [bind_uniform_redGuess, Game.uniform_bool_bind_map_beq_const, PMF.bind_const]

/-- Concrete intermediate step toward [MicciancioPeikert2012], Section 6.3, Theorem 6.3 (IACR
ePrint 2011/501, with bounded interval smudging in place of Gaussians); this is not the full
asymptotic cited theorem because `mp12Reduction` has no `IsPPT` certificate (#5293, #13172) and
leftover-hash regularity `hlhl` is taken as a hypothesis. The selective-tag CCA advantage of `A` is
at most `2 * lhl + smudgingBound + LWE.advantage (mp12Reduction P A)`. -/
theorem mp12_selectiveCCA1_advantage_le (P : MP12Params n mbar w) {BR : ℕ} (hP : P.Valid BR)
    (A : TagPKE.SelTagAdversary (PublicKey n mbar w) (Fin n → ZMod 2) (CtBody n mbar w))
    {lhl : ℝ≥0}
    (hlhl : Cslib.Probability.CloseTo (lhlReal P)
      (Cslib.Probability.PMF.uniformOfFintype _) lhl) :
    (mp12Scheme P).selTagAdvantage A ≤ 2 * lhl + smudgingBound n w mbar BR P.Be P.B1 +
      LWE.advantage (ProbComp.eval (sampleSecret n w)) (ProbComp.eval (mp12ErrS P))
        (mp12Reduction P A) := by
  rw [TagPKE.selTagAdvantage, Game.guessingAdvantage, LWE.advantage, ← randomGame_mp12Reduction P A]
  game_trans (ProbComp.eval (puncturedGame P A)),
    (LWE.realGame (ProbComp.eval (sampleSecret n w)) (ProbComp.eval (mp12ErrS P))
      (mp12Reduction P A))
    using [advantage_real_punctured_le P hP A hlhl, advantage_punctured_lwe_le P hP A, le_rfl]

/-! ### Full two-phase IND-CCA2 via strong one-time signatures -/

/-- Concrete intermediate step toward [MicciancioPeikert2012], Section 6.3, p. 34 (full CCA2
remark) and Theorem 6.3 (p. 35, CCA1 of the underlying tag-based scheme, IACR ePrint 2011/501)
combined with the CHK / Kiltz transform ([CanettiHaleviKatz2004], Section 3, Theorem 1, pp. 7–8
in IACR ePrint 2003/182; [Kiltz2006], Section 4.1, Theorem 4.1, p. 8 in the TCC 2006 full version);
this is not the full asymptotic cited theorem because `mp12Reduction`, `TagPKE.cca2ToSelTag`, and
`TagPKE.cca2ToForger` have no `IsPPT` certificates (#5293, #13172). For any full two-phase
`BitCCA2Adversary` and injective `encodeVK`, the CHK IND-CCA2 advantage is at most the
selective-tag bound of `mp12_selectiveCCA1_advantage_le` plus the one-time strong forging
probability of `cca2ToForger`. -/
theorem mp12_cca2Advantage_le {VK OTSK Sig : Type}
    [DecidableEq VK] [DecidableEq Sig] [Inhabited Sig]
    (P : MP12Params n mbar w) {BR : ℕ} (hP : P.Valid BR)
    {OTS : Signature.Scheme VK OTSK (CtBody n mbar w) Sig}
    (encodeVK : VK → Fin n → ZMod 2) (henc : Function.Injective encodeVK)
    (A : BitCCA2Adversary (PublicKey n mbar w) (CHKCiphertext VK (CtBody n mbar w) Sig))
    {lhl : ℝ≥0}
    (hlhl : Cslib.Probability.CloseTo (lhlReal P)
      (Cslib.Probability.PMF.uniformOfFintype _) lhl) :
    (mp12Scheme P).cca2Advantage (OTS := OTS) encodeVK A ≤
      2 * lhl + smudgingBound n w mbar BR P.Be P.B1 +
        LWE.advantage (ProbComp.eval (sampleSecret n w)) (ProbComp.eval (mp12ErrS P))
          (mp12Reduction P (TagPKE.cca2ToSelTag (OTS := OTS) encodeVK A)) +
        (OTS.oneTimeSufCmaExperiment
          ((mp12Scheme P).cca2ToForger (OTS := OTS) encodeVK A)).succProbability :=
  ((mp12Scheme P).cca2Advantage_le (OTS := OTS) encodeVK henc A).trans
    (add_le_add (mp12_selectiveCCA1_advantage_le P hP _ hlhl) le_rfl)

end Cslib.Crypto.Protocols.MP12

