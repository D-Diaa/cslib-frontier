/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.AdjoinRoot

/-!
# Full-rank-difference (FRD) tag encoding over `ZMod (2 ^ w)`

This module formalizes the full-rank-difference (FRD) tag-encoding map used in tag-based lattice
trapdoor constructions ([MicciancioPeikert2012], Section 6.3, attributing the encoding over `𝔽_p`
to Agrawal, Boneh, and Boyen, EUROCRYPT 2010), lifted here to the power-of-two ring `ZMod (2 ^ w)`
for `CslibFrontier.Crypto.Computational.LWE.Trapdoor` (tracked for the Micciancio–Peikert CCA
scheme in #13172).

Given a monic irreducible polynomial `f ∈ 𝔽₂[X]` of degree `n`, the companion matrix
`companionMod2 f n` is the regular-representation matrix of multiplication by the root of `f` in
`AdjoinRoot f` (`aeval_companionMod2`). Lifting it entrywise via `{0, 1} ⊆ ZMod (2 ^ w)` gives
`companionLift w f n`, and a tag `u : Fin n → ZMod 2` is encoded as
`frdMatrix w f u = ∑ i, (u i).val • companionLift w f n ^ i`.

Distinct tags have invertible differences `frdMatrix w f u - frdMatrix w f v` whenever `1 ≤ w`
(`frdMatrix_sub_isUnit`): reducing modulo `2` maps the difference to a nonzero polynomial in the
companion matrix inside the field `𝔽₂[X] / (f)`, whose determinant is nonzero in `𝔽₂`, and a
matrix over `ZMod (2 ^ w)` is a unit iff its determinant reduces to a unit modulo `2`.

## Main definitions

* `Cslib.Crypto.LWE.Trapdoor.companionMod2`: companion matrix of `f` over `ZMod 2`.
* `Cslib.Crypto.LWE.Trapdoor.liftMod2`: canonical `{0, 1}` lift from `ZMod 2` to `ZMod (2 ^ w)`.
* `Cslib.Crypto.LWE.Trapdoor.companionLift`: entrywise lift of `companionMod2 f n` to
  `ZMod (2 ^ w)`.
* `Cslib.Crypto.LWE.Trapdoor.frdMatrix`: full-rank-difference matrix encoding of
  `u : Fin n → ZMod 2`.

## Main results

* `Cslib.Crypto.LWE.Trapdoor.aeval_companionMod2`: `f` annihilates `companionMod2 f n`.
* `Cslib.Crypto.LWE.Trapdoor.frdMatrix_zero`: the zero tag maps to the zero matrix.
* `Cslib.Crypto.LWE.Trapdoor.frdMatrix_sub_isUnit`: distinct tags map to matrices with invertible
  difference over `ZMod (2 ^ w)` (`1 ≤ w`, `f` monic irreducible of degree `n`).
* `Cslib.Crypto.LWE.Trapdoor.frdMatrix_isUnit`: nonzero tags map to invertible matrices.

## References

* [D. Micciancio, C. Peikert, *Trapdoors for Lattices: Simpler, Tighter, Faster,
  Smaller*][MicciancioPeikert2012], Section 6.3.
-/

public section

namespace Cslib.Crypto.LWE.Trapdoor

open Polynomial

/-- The companion matrix of a monic `f` of degree `n` over `ZMod 2`: the matrix of
multiplication by the root of `f` in the power basis of `AdjoinRoot f` (and `0` if the guards
fail). -/
noncomputable def companionMod2 (f : (ZMod 2)[X]) (n : ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  if h : f.Monic ∧ f.natDegree = n then
    Matrix.reindex (finCongr h.2) (finCongr h.2)
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' h.1).basis (AdjoinRoot.root f))
  else 0

/-- The canonical lift `{0, 1} ⊆ ZMod (2 ^ w)` of a bit. -/
def liftMod2 (w : ℕ) (x : ZMod 2) : ZMod (2 ^ w) := (x.val : ZMod (2 ^ w))

/-- The companion matrix of `f`, lifted entrywise to `ZMod (2 ^ w)`. -/
noncomputable def companionLift (w : ℕ) (f : (ZMod 2)[X]) (n : ℕ) :
    Matrix (Fin n) (Fin n) (ZMod (2 ^ w)) :=
  (companionMod2 f n).map (liftMod2 w)

/-- The full-rank-difference encoding of a tag `u : Fin n → ZMod 2` over `ZMod (2 ^ w)`:
`∑ i, (u i).val • companionLift w f n ^ i`. -/
noncomputable def frdMatrix (w : ℕ) (f : (ZMod 2)[X]) {n : ℕ} (u : Fin n → ZMod 2) :
    Matrix (Fin n) (Fin n) (ZMod (2 ^ w)) :=
  ∑ i : Fin n, liftMod2 w (u i) • companionLift w f n ^ (i : ℕ)

section Theorems

variable {w n : ℕ} {f : (ZMod 2)[X]}

private noncomputable def companionHom (hf : f.Monic) (hn : f.natDegree = n) :
    AdjoinRoot f →ₐ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2) :=
  (Matrix.reindexAlgEquiv (ZMod 2) (ZMod 2) (finCongr hn)).toAlgHom.comp
    (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hf).basis)

private theorem companionMod2_eq (hf : f.Monic) (hn : f.natDegree = n) :
    companionMod2 f n = companionHom hf hn (AdjoinRoot.root f) := by
  rw [companionMod2, dite_eq_left ⟨hf, hn⟩]
  rfl

/-- The companion matrix `companionMod2 f n` is annihilated by `f`. -/
theorem aeval_companionMod2 (hf : f.Monic) (hn : f.natDegree = n) :
    aeval (companionMod2 f n) f = 0 := by
  rw [companionMod2_eq hf hn, aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self,
    map_zero]

/-- The zero tag is encoded by the zero matrix. -/
theorem frdMatrix_zero : frdMatrix w f (0 : Fin n → ZMod 2) = 0 := by
  simp only [frdMatrix, Pi.zero_apply, liftMod2, ZMod.val_zero, Nat.cast_zero, zero_smul,
    Finset.sum_const_zero]

private theorem castHom_liftMod2 (hw : 1 ≤ w) (x : ZMod 2) :
    ZMod.castHom (dvd_pow_self 2 (by omega : w ≠ 0)) (ZMod 2) (liftMod2 w x) = x := by
  simp [liftMod2]

private theorem isUnit_of_isUnit_castHom (hw : 1 ≤ w) (d : ZMod (2 ^ w))
    (hd : IsUnit (ZMod.castHom (dvd_pow_self 2 (by omega : w ≠ 0)) (ZMod 2) d)) : IsUnit d := by
  rw [← ZMod.natCast_zmod_val d] at hd ⊢
  rw [map_natCast] at hd
  rw [ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two (by omega)]
  rw [isUnit_iff_ne_zero, Ne, ZMod.natCast_eq_zero_iff] at hd
  exact hd

private theorem sum_smul_root_pow_ne_zero (hf : f.Monic) {c : Fin f.natDegree → ZMod 2}
    (hc : c ≠ 0) :
    ∑ i : Fin f.natDegree, c i • AdjoinRoot.root f ^ (i : ℕ) ≠ 0 := by
  intro h
  apply hc
  have hli := (AdjoinRoot.powerBasis' hf).basis.linearIndependent
  rw [Fintype.linearIndependent_iff] at hli
  funext i
  refine hli c (Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h) i
  rw [(AdjoinRoot.powerBasis' hf).basis_eq_pow]
  rfl

private theorem map_frdMatrix (hw : 1 ≤ w) (u : Fin n → ZMod 2) :
    (ZMod.castHom (dvd_pow_self 2 (by omega : w ≠ 0)) (ZMod 2)).mapMatrix (frdMatrix w f u) =
      ∑ i : Fin n, u i • companionMod2 f n ^ (i : ℕ) := by
  set φ := ZMod.castHom (dvd_pow_self 2 (by omega : w ≠ 0)) (ZMod 2)
  have hC : φ.mapMatrix (companionLift w f n) = companionMod2 f n := by
    ext i j; simp [companionLift, φ, castHom_liftMod2 hw]
  rw [frdMatrix, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RingHom.mapMatrix_apply, Matrix.map_smul' _ _ _ (map_mul φ), ← RingHom.mapMatrix_apply,
    map_pow, hC, castHom_liftMod2 hw]

/-- Full-rank-difference property ([MicciancioPeikert2012], Section 6.3): distinct tags
`u ≠ v` have FRD encodings with invertible difference over `ZMod (2 ^ w)` whenever `1 ≤ w`, `f` is
monic and irreducible over `ZMod 2`, and `f.natDegree = n`. -/
theorem frdMatrix_sub_isUnit (hw : 1 ≤ w) (hf : f.Monic) (hirr : Irreducible f)
    (hn : f.natDegree = n) {u v : Fin n → ZMod 2} (huv : u ≠ v) :
    IsUnit (frdMatrix w f u - frdMatrix w f v) := by
  subst hn
  have := Fact.mk hirr
  set φ := ZMod.castHom (dvd_pow_self 2 (by omega : w ≠ 0)) (ZMod 2)
  have himg : φ.mapMatrix (frdMatrix w f u - frdMatrix w f v) =
      companionHom hf rfl (∑ i, (u - v) i • AdjoinRoot.root f ^ (i : ℕ)) := by
    rw [map_sub, map_frdMatrix hw, map_frdMatrix hw, ← Finset.sum_sub_distrib, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_pow, ← companionMod2_eq hf rfl, Pi.sub_apply, sub_smul]
  rw [Matrix.isUnit_iff_isUnit_det]
  apply isUnit_of_isUnit_castHom hw
  rw [RingHom.map_det, ← Matrix.isUnit_iff_isUnit_det, himg]
  exact (isUnit_iff_ne_zero.mpr (sum_smul_root_pow_ne_zero hf (sub_ne_zero.mpr huv))).map _

/-- A nonzero tag `u ≠ 0` has an invertible FRD encoding over `ZMod (2 ^ w)`. -/
theorem frdMatrix_isUnit (hw : 1 ≤ w) (hf : f.Monic) (hirr : Irreducible f)
    (hn : f.natDegree = n) {u : Fin n → ZMod 2} (hu : u ≠ 0) : IsUnit (frdMatrix w f u) := by
  simpa [frdMatrix_zero] using frdMatrix_sub_isUnit hw hf hirr hn hu

end Theorems

end Cslib.Crypto.LWE.Trapdoor
