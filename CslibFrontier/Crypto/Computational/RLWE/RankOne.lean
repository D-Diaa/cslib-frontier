/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.Module
public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.UniformRelabel

/-!
# Rank-One Module-LWE Samples as RLWE Ciphertexts

Shared bridge between rank-one, single-sample `(1 × 1)` Module-LWE pairs and RLWE ciphertexts
over `Negacyclic (ZMod q) d`, used by the BFV and CKKS confidentiality reductions:

1. **Sample and ciphertext identifications** (`ctEquivProd`, `pairToCtEquiv`, `matPolyEquiv`):
   the coefficient maps between `Ciphertext d q`, polynomial pairs, and rank-one Module-LWE
   matrix/vector pairs.
2. **Laws and encodings** (`polyLaw`, `uniformCiphertext`, `encodeCiphertext`, `kskLaw`,
   `uniformKSK`, `encodeKSK`): the polynomial lift of a rank-one vector law, the uniform
   ciphertext law, the canonical ciphertext word given by `ModuleLWE.encodeSample`, and the
   error-law-parametric key-switching key sampler, its uniform counterpart, and its word codec.
3. **Sample identities and transport** (`uniform_map_ofCoeffs_mat`, `ofCoeffs_sample_one`,
   `indistinguishable_uniform_of_moduleLWEWith_map`): the uniform matrix law maps to the uniform
   polynomial law, a rank-one Module-LWE sample body is `a * s + e` in `Negacyclic (ZMod q) d`,
   and a polynomial-time word map that carries the encoded real ensemble to `E` and fixes the
   encoded uniform ensemble makes `E` pseudorandom under `DecisionModuleLWEWith`.

4. **Body shift** (`shiftCt`, `shiftSample`, `uniform_map_shiftSample`, `uniform_map_shiftCt`,
   `coeffResidues`, `shiftWord`, `shiftWord_encodeSample`, `computableInPolyTime_shiftWord`,
   `shiftCt_indistinguishable_uniform_of_moduleLWEWith`): adding a fixed polynomial to the body
   is a uniform-preserving bijection with a polynomial-time word realization, so body-shifted
   encoded rank-one samples are pseudorandom under `DecisionModuleLWEWith`.

## Scope

This module provides deterministic identifications and distribution transport only; scheme
encryption laws, message shifts, and security reductions stay in the scheme modules. No
primary-source theorem/section locators or `register_result` entries are claimed.

## Main definitions

* `Cslib.Crypto.RLWE.ctEquivProd`, `Cslib.Crypto.RLWE.pairToCtEquiv`,
  `Cslib.Crypto.RLWE.matPolyEquiv`: ciphertext, polynomial-pair, and rank-one sample
  identifications.
* `Cslib.Crypto.RLWE.polyLaw`, `Cslib.Crypto.RLWE.uniformCiphertext`,
  `Cslib.Crypto.RLWE.encodeCiphertext`: lifted vector law, uniform ciphertext law, and canonical
  ciphertext word.
* `Cslib.Crypto.RLWE.kskLaw`, `Cslib.Crypto.RLWE.uniformKSK`, `Cslib.Crypto.RLWE.encodeKSK`:
  key-switching key sampler, uniform key law, and key word codec.
* `Cslib.Crypto.RLWE.shiftCt`, `Cslib.Crypto.RLWE.shiftSample`, `Cslib.Crypto.RLWE.coeffResidues`,
  `Cslib.Crypto.RLWE.shiftWord`: body shift on ciphertexts and samples, residue list, and its
  word realization.

## Main results

* `Cslib.Crypto.RLWE.uniform_map_ofCoeffs_mat`: the uniform `1 × 1` matrix law pushes forward to
  the uniform polynomial law.
* `Cslib.Crypto.RLWE.ofCoeffs_sample_one`: rank-one Module-LWE sample body as `a * s + e`.
* `Cslib.Crypto.RLWE.indistinguishable_uniform_of_moduleLWEWith_map`: real/uniform transport of
  rank-one `DecisionModuleLWEWith` through a polynomial-time word map.
* `Cslib.Crypto.RLWE.uniform_map_shiftCt`, `Cslib.Crypto.RLWE.shiftWord_encodeSample`,
  `Cslib.Crypto.RLWE.shiftCt_indistinguishable_uniform_of_moduleLWEWith`: uniform invariance,
  word realization, and pseudorandomness of body-shifted samples.

## References

* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib Cslib.Crypto Probability Turing.MultiTapeTM

/-- Equivalence between `Ciphertext d q` and pairs of negacyclic polynomials. -/
@[expose] def ctEquivProd (d q : ℕ) :
    Ciphertext d q ≃ Negacyclic (ZMod q) d × Negacyclic (ZMod q) d where
  toFun ct := (ct.mask, ct.body)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Identification of rank-1, single-sample `(1 × 1)` Module-LWE pairs with `Ciphertext d q`. -/
@[expose] def pairToCtEquiv (d q : ℕ) :
    (Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q)) ≃ Ciphertext d q where
  toFun p := ⟨Negacyclic.ofCoeffs (p.1 0 0), Negacyclic.ofCoeffs (p.2 0)⟩
  invFun ct := (Matrix.of fun _ _ => ct.mask.coeffs, fun _ => ct.body.coeffs)
  left_inv p := Prod.ext (Matrix.ext fun i j => by fin_cases i; fin_cases j; rfl)
    (funext fun i => by fin_cases i; rfl)
  right_inv _ := rfl

@[simp] theorem pairToCtEquiv_apply (d q : ℕ)
    (p : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q)) :
    pairToCtEquiv d q p = ⟨Negacyclic.ofCoeffs (p.1 0 0), Negacyclic.ofCoeffs (p.2 0)⟩ := rfl

/-- Identification of a rank-1 `(1 × 1)` Module-LWE matrix with its negacyclic polynomial. -/
@[expose] def matPolyEquiv (d q : ℕ) :
    Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) ≃ Negacyclic (ZMod q) d where
  toFun A := Negacyclic.ofCoeffs (A 0 0)
  invFun a := Matrix.of fun _ _ => a.coeffs
  left_inv A := Matrix.ext fun i j => by fin_cases i; fin_cases j; rfl
  right_inv _ := rfl

/-- The uniform `1 × 1` Module-LWE matrix law pushes forward to the uniform polynomial law. -/
theorem uniform_map_ofCoeffs_mat {d q : ℕ} [NeZero q] :
    (PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (Fin d → ZMod q))).map
        (fun A => Negacyclic.ofCoeffs (A 0 0)) =
      PMF.uniformOfFintype (Negacyclic (ZMod q) d) :=
  PMF.uniformOfFintype_map_equiv (matPolyEquiv d q)

/-- Lift a rank-1 `ModuleLWE` vector law to `Negacyclic (ZMod q) d`. -/
noncomputable abbrev polyLaw {d q : ℕ} (L : PMF (Fin 1 → Fin d → ZMod q)) :
    PMF (Negacyclic (ZMod q) d) :=
  L.map fun v => Negacyclic.ofCoeffs (v 0)

/-- The body of a rank-1 Module-LWE sample is `a * s + e` in `Negacyclic (ZMod q) d`. -/
theorem ofCoeffs_sample_one {d q : ℕ}
    (A : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q)) (s e : Fin 1 → Fin d → ZMod q) :
    Negacyclic.ofCoeffs (ModuleLWE.sample A s e 0) =
      Negacyclic.ofCoeffs (A 0 0) * Negacyclic.ofCoeffs (s 0) + Negacyclic.ofCoeffs (e 0) := by
  ext i
  simp [ModuleLWE.sample, moduleSISMap]

/-- Uniform distribution over `Ciphertext d q`, induced from uniform polynomial pairs. -/
@[expose] noncomputable def uniformCiphertext (d q : ℕ) [NeZero q] : PMF (Ciphertext d q) :=
  (PMF.uniformOfFintype (Negacyclic (ZMod q) d × Negacyclic (ZMod q) d)).map fun p => ⟨p.1, p.2⟩

/-- Canonical word-level encoding of an RLWE ciphertext via `ModuleLWE.encodeSample`. -/
@[expose] def encodeCiphertext {d q : ℕ} (ct : Ciphertext d q) : List Bool :=
  ModuleLWE.encodeSample ((pairToCtEquiv d q).symm ct)

/-- Rank-one Module-LWE transport: if a polynomial-time word map `W` sends the encoded rank-one
real ensemble to `E` and fixes the encoded uniform ensemble, then `E` is computationally
indistinguishable from the encoded uniform ensemble under `DecisionModuleLWEWith`. -/
theorem indistinguishable_uniform_of_moduleLWEWith_map (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    {secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))}
    (hlwe : DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) d q secret error)
    {W : ℕ → List Bool → List Bool}
    (hW : ComputableInPolyTime (fun p : ℕ × List Bool => W p.1 p.2)
      (encProd encUnary encBits) encBits)
    {E : ℕ → PMF (List Bool)}
    (hreal : ∀ κ,
      (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) d q secret error κ).map (W κ) = E κ)
    (hunif : ∀ κ, (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ).map (W κ) =
      ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ) :
    ComputationallyIndistinguishable E
      (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q) := by
  simpa only [hreal, hunif] using hlwe.encoded.map hW

/-! ### Body Shift of Rank-One Samples -/

/-- Shift an RLWE ciphertext body by a modular polynomial `m_q`:
`(mask, body) ↦ (mask, body + m_q)`. -/
@[expose] def shiftCt {d q : ℕ} (m_q : Negacyclic (ZMod q) d) (ct : Ciphertext d q) :
    Ciphertext d q :=
  ⟨ct.mask, ct.body + m_q⟩

private def shiftCtEquiv {d q : ℕ} (m_q : Negacyclic (ZMod q) d) :
    Ciphertext d q ≃ Ciphertext d q where
  toFun := shiftCt m_q
  invFun ct := ⟨ct.mask, ct.body - m_q⟩
  left_inv ct := by simp [shiftCt]
  right_inv ct := by simp [shiftCt]

/-- `shiftCt m_q` transported to rank-one `(1 × 1)` Module-LWE pairs. -/
@[expose] def shiftSample {d q : ℕ} (m_q : Negacyclic (ZMod q) d)
    (p : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q)) :
    Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q) :=
  (pairToCtEquiv d q).symm (shiftCt m_q (pairToCtEquiv d q p))

/-- `shiftSample m_q` preserves the uniform rank-one pair law. -/
theorem uniform_map_shiftSample {d q : ℕ} [NeZero q] (m_q : Negacyclic (ZMod q) d) :
    (PMF.uniformOfFintype
        (Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q))).map
        (shiftSample m_q) =
      PMF.uniformOfFintype
        (Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q)) :=
  PMF.uniformOfFintype_map_equiv
    (((pairToCtEquiv d q).trans (shiftCtEquiv m_q)).trans (pairToCtEquiv d q).symm)

/-- Pushing forward a uniform rank-1 pair under `shiftCt m_q` yields `uniformCiphertext`. -/
theorem uniform_map_shiftCt {d q : ℕ} [NeZero q] (m_q : Negacyclic (ZMod q) d) :
    (PMF.uniformOfFintype
        (Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q))).map
        (fun p => shiftCt m_q (pairToCtEquiv d q p)) =
      uniformCiphertext d q := by
  unfold uniformCiphertext
  relabel_uniform ((pairToCtEquiv d q).trans ((shiftCtEquiv m_q).trans (ctEquivProd d q)))

/-- Canonical residue list of the coefficients of `p` in rank-1 `flattenPolyVec` order. -/
@[expose] def coeffResidues {d q : ℕ} (p : Negacyclic (ZMod q) d) : List ℕ :=
  List.ofFn fun c : Fin (1 * d) => (flattenPolyVec (fun _ : Fin 1 => p.coeffs) c).val

/-- Word-level realization of `shiftSample` on `ModuleLWE.encodeSample` words, adding the residue
list `mCoeffs` to the encoded body modulo `q`. -/
@[expose] def shiftWord (q : ℕ) (mCoeffs : List ℕ) (word : List Bool) : List Bool :=
  let p := (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode word
  let shiftedB := (List.range p.2.length).map fun idx =>
    (p.2.getD idx 0 + mCoeffs.getD idx 0) % q
  encProd encBits (encList encNat) (p.1, shiftedB)

/-- `shiftWord` with the residues of `m_q` realizes `shiftSample m_q` on encoded samples. -/
theorem shiftWord_encodeSample {d q : ℕ} [NeZero q] (m_q : Negacyclic (ZMod q) d)
    (p : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q)) :
    shiftWord q (coeffResidues m_q) (ModuleLWE.encodeSample p) =
      ModuleLWE.encodeSample (shiftSample m_q p) := by
  rcases p with ⟨A, b⟩
  unfold shiftWord ModuleLWE.encodeSample
  rw [Decoder.decode_enc]
  refine congrArg (encProd encBits (encList encNat)) (Prod.ext ?_ ?_)
  · refine congrArg ModuleSIS.encodeMatrix (Matrix.ext fun i j => ?_)
    fin_cases i
    fin_cases j
    rfl
  · refine List.ext_getElem (by simp) fun c hc _ => ?_
    have hc' : c < 1 * d := by simpa using hc
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, coeffResidues,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hc', Option.getD_some]
    have hb : flattenPolyVec (shiftSample m_q (A, b)).2 ⟨c, hc'⟩ =
        flattenPolyVec b ⟨c, hc'⟩ + flattenPolyVec (fun _ : Fin 1 => m_q.coeffs) ⟨c, hc'⟩ := by
      simp only [flattenPolyVec, Function.comp_apply, Function.uncurry, shiftSample,
        shiftCt, pairToCtEquiv]
      rw [Fin.eq_zero (finProdFinEquiv.symm ⟨c, hc'⟩).1]
      rfl
    rw [hb]
    simpa only [ZMod.val_natCast] using congrArg ZMod.val
      (show (((flattenPolyVec b ⟨c, hc'⟩).val +
          (flattenPolyVec (fun _ : Fin 1 => m_q.coeffs) ⟨c, hc'⟩).val : ℕ) : ZMod q) =
          flattenPolyVec b ⟨c, hc'⟩ +
            flattenPolyVec (fun _ : Fin 1 => m_q.coeffs) ⟨c, hc'⟩ by simp [Nat.cast_add])

/-- `shiftWord` is computable in polynomial time in the security parameter and the word. -/
theorem computableInPolyTime_shiftWord {q : ℕ → ℕ} {mCoeffs : ℕ → List ℕ}
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm : ComputableInPolyTime mCoeffs encUnary (encList encNat)) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool => shiftWord (q p.1) (mCoeffs p.1) p.2)
      (encProd encUnary encBits) encBits := by
  unfold shiftWord
  have hshiftedB : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        (List.range
            ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode p.2).2.length).map
          fun idx =>
            (((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode p.2).2.getD idx 0 +
              (mCoeffs p.1).getD idx 0) % q p.1)
      (encProd encUnary encBits) (encList encNat) :=
    ComputableInPolyTime.mapWithInput (by polytime) (by polytime)
  polytime

/-- Rank-one `DecisionModuleLWEWith` makes body-shifted encoded samples pseudorandom: for any
polynomial-time residue family of shifts `m_q κ`, the encoded ensemble of
`shiftCt (m_q κ) (pairToCtEquiv _ _ p)` over real rank-one samples `p` is computationally
indistinguishable from the encoded uniform ensemble. -/
theorem shiftCt_indistinguishable_uniform_of_moduleLWEWith (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    {secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))}
    (hlwe : DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) d q secret error)
    (m_q : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm : ComputableInPolyTime (fun κ => coeffResidues (m_q κ)) encUnary (encList encNat)) :
    ComputationallyIndistinguishable
      (fun κ => (ModuleLWE.sampleLaw (secret κ) (error κ)).map
        (fun p => encodeCiphertext (shiftCt (m_q κ) (pairToCtEquiv (d κ) (q κ) p))))
      (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q) := by
  refine indistinguishable_uniform_of_moduleLWEWith_map d q hlwe
    (W := fun κ => shiftWord (q κ) (coeffResidues (m_q κ)))
    (computableInPolyTime_shiftWord hq hm) (fun κ => ?_) (fun κ => ?_)
  · rw [ModuleLWE.realEnsemble, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext (shiftWord_encodeSample (m_q κ)))
  · rw [ModuleLWE.uniformEnsemble, PMF.map_comp,
      show (shiftWord (q κ) (coeffResidues (m_q κ)) ∘ ModuleLWE.encodeSample) =
        (ModuleLWE.encodeSample ∘ shiftSample (m_q κ)) from
        funext fun p => shiftWord_encodeSample (m_q κ) p,
      ← PMF.map_comp, uniform_map_shiftSample (m_q κ)]

/-- Distribution of a base-`2^b` key-switching key encrypting `2^(j * b) • s_in` under secret `s`,
with fresh uniform masks and errors drawn from `errorLaw` (a scaled error such as `t • e` is the
pushforward of the unscaled law). -/
@[expose] noncomputable def kskLaw {d q : ℕ} (ℓ : ℕ) [NeZero q] (b : ℕ)
    (errorLaw : PMF (Negacyclic (ZMod q) d))
    (s s_in : Negacyclic (ZMod q) d) : PMF (KeySwitchKey d q ℓ) :=
  (PMF.pi fun j : Fin ℓ => do
    let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) d)
    let e ← errorLaw
    return (a, a * s + (2 ^ (j.val * b) : ZMod q) • s_in + e)).map fun f =>
    ⟨fun j => ⟨(f j).1, (f j).2⟩⟩

/-- Uniform distribution over `KeySwitchKey d q ℓ`. -/
@[expose] noncomputable def uniformKSK (d q ℓ : ℕ) [NeZero q] : PMF (KeySwitchKey d q ℓ) :=
  (PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) d × Negacyclic (ZMod q) d)).map fun f =>
    ⟨fun j => ⟨(f j).1, (f j).2⟩⟩

/-- Canonical word encoding of a key-switching key: the list of its encoded ciphertexts. -/
@[expose] def encodeKSK {d q ℓ : ℕ} (ksk : KeySwitchKey d q ℓ) : List Bool :=
  encList encBits (List.ofFn fun j : Fin ℓ => encodeCiphertext (ksk.entries j))

end Cslib.Crypto.RLWE
