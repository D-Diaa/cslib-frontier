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
3. **Sample identities** (`uniform_map_ofCoeffs_mat`, `ofCoeffs_sample_one`): the uniform matrix
   law maps to the uniform polynomial law, and a rank-one Module-LWE sample body is
   `a * s + e` in `Negacyclic (ZMod q) d`.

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

## Main results

* `Cslib.Crypto.RLWE.uniform_map_ofCoeffs_mat`: the uniform `1 × 1` matrix law pushes forward to
  the uniform polynomial law.
* `Cslib.Crypto.RLWE.ofCoeffs_sample_one`: rank-one Module-LWE sample body as `a * s + e`.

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
