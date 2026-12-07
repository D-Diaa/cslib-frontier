/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Folded-Wronskian lossless rank condensers across all characteristics

Over an arbitrary field `F` (of any characteristic) and an element `ω : F` whose powers
`1, ω, …, ω ^ (N - 1)` are pairwise distinct, the `r × N` **folded Wronskian matrix**
`foldedWronskianMatrix ω r N` has `(i, j)` entry `(ω ^ i * X) ^ j ∈ F[X]`.
This construction is a polynomial rank condenser after Forbes and Shpilka [ForbesShpilka2013]
(and Forbes–Guruswami, RANDOM 2015).

Because the proof relies on multiplicative shifts `X ↦ ω ^ i * X` rather than ordinary
derivatives, it requires no characteristic-zero hypothesis: it holds over every field of
characteristic zero (taking `ω = 2`) and over every finite field `𝔽_q` of arbitrary
characteristic `p` with `q > N` (taking `ω` to be a generator of `𝔽_qˣ`).

## Main definitions

* `Cslib.Circuits.Arithmetic.IsLosslessRankCondenser`: a polynomial matrix
  `E : Matrix (Fin r) (Fin N) F[X]` preserves the column rank of every `N × m` matrix over `F`
  of full column rank `m ≤ r` (some `m × m` minor of `E * M` has nonzero determinant in `F[X]`).
* `Cslib.Circuits.Arithmetic.foldedWronskianMatrix`: the `r × N` matrix over `F[X]` with entries
  `C (ω ^ (i * j)) * X ^ j`.
* `Cslib.Circuits.Arithmetic.foldedWronskianPolyMatrix`: the `m × m` folded Wronskian matrix
  `((p k).comp (C (ω ^ i) * X))` of a family of univariate polynomials `p : Fin m → F[X]`.

## Main results

* `Cslib.Circuits.Arithmetic.det_foldedWronskianPolyMatrix_ne_zero`: for any `m` linearly
  independent polynomials `p : Fin m → F[X]` of degree `< N` and any `ω : F` with
  `j ↦ ω ^ j` injective on `Fin N`, the folded Wronskian determinant is nonzero in `F[X]`.
* `Cslib.Circuits.Arithmetic.isLosslessRankCondenser_foldedWronskianMatrix`: the folded
  Wronskian matrix is a lossless rank condenser over any field with such `ω`.
* `Cslib.Circuits.Arithmetic.span_eval_foldedWronskian_eq`: over any field extension
  `emb : F →+* K` with a transcendental element `t : K`, the `r` evaluations of a vector of
  polynomials `P : ι → F[X]` (with `|ι| ≤ r` and degree `< N`) at `ω ^ j * t` span the full
  coefficient span of `P` over `K`.
* `Cslib.Circuits.Arithmetic.injective_two_pow_of_charZero`,
  `Cslib.Circuits.Arithmetic.exists_injective_pow_of_finite`: existence of `ω` in every
  characteristic-zero field and in every finite field of cardinality `> N` (any characteristic).

## References

* [M. A. Forbes, A. Shpilka, *Quasipolynomial-time identity testing of non-commutative and
  read-once oblivious algebraic branching programs*, FOCS 2013][ForbesShpilka2013]
* M. A. Forbes, A. Shpilka, *On identity testing of tensors, low-rank recovery and compressed
  sensing*, STOC 2012
* M. A. Forbes, V. Guruswami, *Dimension expanders via rank condensers*, RANDOM 2015
-/

public section

open scoped Polynomial

namespace Cslib.Circuits.Arithmetic

open Finset Matrix Polynomial

variable {F : Type*} [Field F]

/-- A polynomial matrix `E : Matrix (Fin r) (Fin N) F[X]` is a *lossless rank condenser* if for
every `m ≤ r` and every `N × m` matrix `M` over `F` with linearly independent columns, some
`m × m` minor of `E * M` has nonzero determinant in `F[X]`. -/
@[expose] def IsLosslessRankCondenser {r N : ℕ} (E : Matrix (Fin r) (Fin N) F[X]) : Prop :=
  ∀ {m : ℕ} (_hm : m ≤ r) (M : Matrix (Fin N) (Fin m) F),
    LinearIndependent F (fun k : Fin m => fun j : Fin N => M j k) →
    ∃ I : Fin m ↪ Fin r, ((E.submatrix I id) * M.map Polynomial.C).det ≠ 0

/-- The `r × N` **folded Wronskian matrix** over `F[X]` with parameter `ω : F`, having `(i, j)`
entry `(ω ^ i * X) ^ j = C (ω ^ (i * j)) * X ^ j`. -/
@[expose] noncomputable def foldedWronskianMatrix (ω : F) (r N : ℕ) :
    Matrix (Fin r) (Fin N) F[X] :=
  Matrix.of fun i j => Polynomial.C (ω ^ ((i : ℕ) * (j : ℕ))) * Polynomial.X ^ (j : ℕ)

/-- The `m × m` folded Wronskian matrix of a family of univariate polynomials `p : Fin m → F[X]`,
with `(i, k)` entry `(p k).comp (C (ω ^ i) * X)`. -/
@[expose] noncomputable def foldedWronskianPolyMatrix (ω : F) {m : ℕ} (p : Fin m → F[X]) :
    Matrix (Fin m) (Fin m) F[X] :=
  Matrix.of fun i k => (p k).comp (Polynomial.C (ω ^ (i : ℕ)) * Polynomial.X)

/-! ### Polynomial scaling and coefficient helpers -/

private theorem finset_sum_comp {ι : Type*} (s : Finset ι) (f : ι → F[X]) (g : F[X]) :
    (∑ i ∈ s, f i).comp g = ∑ i ∈ s, (f i).comp g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Polynomial.add_comp, ih, Finset.sum_insert ha]

private theorem coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → F[X]) (d : ℕ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d :=
  map_sum (Polynomial.lcoeff F d) f s

private theorem coeff_smul_eq (c : F) (p : F[X]) (d : ℕ) :
    (c • p).coeff d = c * p.coeff d := by
  rw [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul]

private theorem coeff_comp_C_mul_X (p : F[X]) (c : F) (n : ℕ) :
    (p.comp (Polynomial.C c * Polynomial.X)).coeff n = p.coeff n * c ^ n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq, add_mul]
  | monomial k a =>
    rw [Polynomial.monomial_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
    by_cases h : k = n
    · subst h; simp
    · simp [Ne.symm h]

private theorem natDegree_comp_C_mul_X_le (p : F[X]) (c : F) :
    (p.comp (Polynomial.C c * Polynomial.X)).natDegree ≤ p.natDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun n hn => ?_
  rw [coeff_comp_C_mul_X, Polynomial.coeff_eq_zero_of_natDegree_lt hn, zero_mul]

private theorem natDegree_lt_of_coeff_eq_zero {p : F[X]} {N : ℕ}
    (hp : p ≠ 0) (h : ∀ d, N ≤ d → p.coeff d = 0) : p.natDegree < N := by
  by_contra hle
  push Not at hle
  exact Polynomial.leadingCoeff_ne_zero.2 hp (h p.natDegree hle)

private theorem coeff_mul_add_of_natDegree_le {p q : F[X]} {a b : ℕ}
    (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b) :
    (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (a, b)]
  · rintro ⟨i, j⟩ hij hne
    have hsum : i + j = a + b := Finset.mem_antidiagonal.1 hij
    by_cases hi : a < i
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt hi), zero_mul]
    · have hj : b < j := by
        have : i ≠ a ∨ j ≠ b := by
          by_contra h
          push Not at h
          exact hne (Prod.ext h.1 h.2)
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hq.trans_lt hj), mul_zero]
  · intro h
    have hmem : (a, b) ∈ Finset.antidiagonal (a + b) := Finset.mem_antidiagonal.2 rfl
    exact absurd hmem h

private theorem coeff_prod_sum_of_natDegree_le {ι : Type*} (s : Finset ι)
    (f : ι → F[X]) (d : ι → ℕ) (hf : ∀ i ∈ s, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (f i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    have hdeg_s : (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, d i :=
      (Polynomial.natDegree_prod_le s f).trans
        (Finset.sum_le_sum fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [coeff_mul_add_of_natDegree_le (hf a (Finset.mem_insert_self a s)) hdeg_s,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-! ### Column-echelon reduction to strictly increasing degrees -/

private theorem foldedWronskianPolyMatrix_linearComb (ω : F) {m : ℕ}
    (p : Fin m → F[X]) (U : Matrix (Fin m) (Fin m) F) :
    foldedWronskianPolyMatrix ω (fun k => ∑ a : Fin m, U a k • p a) =
      foldedWronskianPolyMatrix ω p * U.map Polynomial.C := by
  refine Matrix.ext fun i k => ?_
  simp only [foldedWronskianPolyMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply]
  rw [finset_sum_comp (F := F) (Finset.univ : Finset (Fin m)) (fun a => U a k • p a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Polynomial.smul_eq_C_mul, Polynomial.mul_comp, Polynomial.C_comp, mul_comm]

private theorem linearComb_mul {m : ℕ} (p : Fin m → F[X])
    (U V : Matrix (Fin m) (Fin m) F) (k : Fin m) :
    ∑ a : Fin m, (U * V) a k • p a =
      ∑ b : Fin m, V b k • (∑ a : Fin m, U a b • p a) := by
  calc
    ∑ a : Fin m, (U * V) a k • p a
        = ∑ a : Fin m, ∑ b : Fin m, (U a b * V b k) • p a := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Matrix.mul_apply, Finset.sum_smul]
    _ = ∑ b : Fin m, V b k • (∑ a : Fin m, U a b • p a) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [mul_comm, mul_smul]

/-- Swap permutation matrix sending `a₀` and `Fin.last m` to each other (involution). -/
private def swapLastMat {m : ℕ} (a₀ : Fin (m + 1)) : Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
  Matrix.of fun a k => if a = Equiv.swap a₀ (Fin.last m) k then 1 else 0

private theorem det_swapLastMat_ne_zero {m : ℕ} (a₀ : Fin (m + 1)) :
    (swapLastMat (F := F) a₀).det ≠ 0 := by
  let e := Equiv.swap a₀ (Fin.last m)
  have hmul : swapLastMat (F := F) a₀ * swapLastMat a₀ = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (e b)]
    · have he : e (e b) = b := Equiv.swap_apply_self a₀ (Fin.last m) b
      simp [swapLastMat, e, he]
    · intro k _ hk; simp [swapLastMat, e, hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  intro h0
  have h1 : (swapLastMat (F := F) a₀ * swapLastMat a₀).det = 1 := by rw [hmul, Matrix.det_one]
  rw [Matrix.det_mul, h0, zero_mul] at h1
  exact zero_ne_one h1

/-- Column-elimination matrix clearing coefficients `c : Fin m → F` against `Fin.last m`. -/
private def elimLastMat {m : ℕ} (c : Fin m → F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
  Matrix.of fun a k =>
    if a = k then 1
    else if hk : (k : ℕ) < m then if a = Fin.last m then -c ⟨k, hk⟩ else 0
    else 0

private theorem det_elimLastMat_ne_zero {m : ℕ} (c : Fin m → F) :
    (elimLastMat c).det ≠ 0 := by
  have hlower : (elimLastMat c).BlockTriangular (fun x : Fin (m + 1) => OrderDual.toDual x) := by
    intro i j hij
    have hlt : i < j := hij
    have hne : i ≠ j := ne_of_lt hlt
    have hnotlast : i ≠ Fin.last m := fun h => by
      rw [h] at hlt; exact not_lt_of_ge (Fin.le_last j) hlt
    by_cases hj : (j : ℕ) < m <;> simp [elimLastMat, hne, hj, hnotlast]
  rw [Matrix.det_of_isLowerTriangular (elimLastMat c) hlower]
  have hdiag : ∀ i : Fin (m + 1), elimLastMat c i i = 1 := fun i => by simp [elimLastMat]
  simp [hdiag]

/-- Lift an `m × m` matrix to `(m + 1) × (m + 1)` with `1` in the bottom-right entry. -/
private def liftBlockMat {m : ℕ} (U : Matrix (Fin m) (Fin m) F) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
  Matrix.of fun a k =>
    if ha : (a : ℕ) < m then if hk : (k : ℕ) < m then U ⟨a, ha⟩ ⟨k, hk⟩ else 0
    else if (k : ℕ) < m then 0 else 1

private theorem det_liftBlockMat {m : ℕ} (U : Matrix (Fin m) (Fin m) F) :
    (liftBlockMat U).det = U.det := by
  rw [Matrix.det_succ_row (liftBlockMat U) (Fin.last m), Finset.sum_eq_single (Fin.last m)]
  · have hsub : (liftBlockMat U).submatrix (Fin.last m).succAbove (Fin.last m).succAbove = U := by
      ext i j; simp [liftBlockMat, Matrix.submatrix_apply, Fin.succAbove_last, i.isLt, j.isLt]
    have hsign : (-1 : F) ^ ((Fin.last m : ℕ) + (Fin.last m : ℕ)) = 1 := by
      rw [← two_mul, pow_mul]; norm_num
    have hdiag : liftBlockMat U (Fin.last m) (Fin.last m) = 1 := by simp [liftBlockMat]
    rw [hsub, hsign, hdiag, one_mul, one_mul]
  · intro j _ hj
    have hzero : liftBlockMat U (Fin.last m) j = 0 := by simp [liftBlockMat, Fin.val_lt_last hj]
    rw [hzero, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem elimLastMat_comb_castSucc {m : ℕ} (c : Fin m → F) (p₁ : Fin (m + 1) → F[X])
    (j : Fin m) :
    ∑ a : Fin (m + 1), elimLastMat c a j.castSucc • p₁ a =
      p₁ j.castSucc - c j • p₁ (Fin.last m) := by
  rw [Fin.sum_univ_castSucc]
  have hsum : ∑ i : Fin m, elimLastMat c i.castSucc j.castSucc • p₁ i.castSucc = p₁ j.castSucc := by
    rw [Finset.sum_eq_single j]
    · simp [elimLastMat]
    · intro i _ hij
      have hne : i.castSucc ≠ j.castSucc := fun h => hij (Fin.castSucc_injective m h)
      have hnotlast : i.castSucc ≠ Fin.last m := Fin.castSucc_ne_last i
      simp [elimLastMat, hne, hnotlast, j.isLt]
    · intro h
      exact absurd (Finset.mem_univ j) h
  have hlast : elimLastMat c (Fin.last m) j.castSucc = -c j := by
    simp [elimLastMat, (Fin.castSucc_ne_last j).symm, j.isLt]
  rw [hsum, hlast, neg_smul, ← sub_eq_add_neg]

private theorem elimLastMat_comb_last {m : ℕ} (c : Fin m → F) (p₁ : Fin (m + 1) → F[X]) :
    ∑ a : Fin (m + 1), elimLastMat c a (Fin.last m) • p₁ a = p₁ (Fin.last m) := by
  rw [Finset.sum_eq_single (Fin.last m)]
  · simp [elimLastMat]
  · intro a _ ha
    simp [elimLastMat, ha]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Every linearly independent tuple of univariate polynomials over a field can be transformed by
an invertible column matrix into a tuple of nonzero polynomials with strictly increasing degrees. -/
private theorem exists_invertible_strictMono_natDegree :
    ∀ {m : ℕ} (p : Fin m → F[X]), LinearIndependent F p →
      ∃ U : Matrix (Fin m) (Fin m) F, U.det ≠ 0 ∧
        (∀ k, (∑ a : Fin m, U a k • p a) ≠ 0) ∧
        StrictMono (fun k => (∑ a : Fin m, U a k • p a).natDegree)
  | 0, _, _ =>
    ⟨1, by simp, fun k => Fin.elim0 k, fun k => Fin.elim0 k⟩
  | m + 1, p, hp => by
    classical
    obtain ⟨a₀, _, ha₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (m + 1)))
      (fun a => (p a).natDegree) Finset.univ_nonempty
    let e : Equiv.Perm (Fin (m + 1)) := Equiv.swap a₀ (Fin.last m)
    let P := swapLastMat (F := F) a₀
    let p₁ : Fin (m + 1) → F[X] := fun k => p (e k)
    have hp₁_eq : ∀ k, ∑ a : Fin (m + 1), P a k • p a = p₁ k := fun k => by
      simp [P, swapLastMat, p₁, e]
    have hp₁_li : LinearIndependent F p₁ := hp.comp e e.injective
    have hp₁_max : ∀ k : Fin (m + 1), (p₁ k).natDegree ≤ (p₁ (Fin.last m)).natDegree := fun k =>
      by simpa [p₁, e] using ha₀ (e k) (Finset.mem_univ _)
    set D := (p₁ (Fin.last m)).natDegree
    have hlast_ne : p₁ (Fin.last m) ≠ 0 := hp₁_li.ne_zero (Fin.last m)
    have hlc_ne : (p₁ (Fin.last m)).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hlast_ne
    let c : Fin m → F := fun j => (p₁ j.castSucc).coeff D / (p₁ (Fin.last m)).leadingCoeff
    let E := elimLastMat c
    let p₂ : Fin m → F[X] := fun j => p₁ j.castSucc - c j • p₁ (Fin.last m)
    have hp₂_li : LinearIndependent F p₂ := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      let g' : Fin (m + 1) → F := Fin.lastCases (-∑ j : Fin m, g j * c j) g
      have hg' : ∑ k : Fin (m + 1), g' k • p₁ k = 0 := by
        rw [Fin.sum_univ_castSucc]
        simp only [g', Fin.lastCases_castSucc, Fin.lastCases_last, neg_smul, Finset.sum_smul]
        rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
        simpa [p₂, smul_sub, mul_smul] using hg
      exact fun j => by simpa [g'] using (Fintype.linearIndependent_iff.1 hp₁_li) g' hg' j.castSucc
    have hp₂_coeff_zero : ∀ j : Fin m, ∀ d, D ≤ d → (p₂ j).coeff d = 0 := fun j d hd => by
      rw [Polynomial.coeff_sub, coeff_smul_eq]
      rcases eq_or_lt_of_le hd with rfl | hlt
      · dsimp only [c]
        rw [Polynomial.coeff_natDegree, div_mul_cancel₀ _ hlc_ne, sub_self]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((hp₁_max j.castSucc).trans_lt hlt),
          Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero, sub_zero]
    obtain ⟨U', hU'_det, hU'_ne, hU'_mono⟩ := exists_invertible_strictMono_natDegree p₂ hp₂_li
    let V := liftBlockMat U'
    have hcomb_eval : ∀ k : Fin (m + 1),
        ∑ a : Fin (m + 1), (P * E * V) a k • p a =
          Fin.lastCases (p₁ (Fin.last m)) (fun j => ∑ b : Fin m, U' b j • p₂ b) k := fun k => by
      rw [linearComb_mul p (P * E) V k]
      have hPE : ∀ b : Fin (m + 1), ∑ a : Fin (m + 1), (P * E) a b • p a =
          ∑ c' : Fin (m + 1), E c' b • p₁ c' := fun b => by
        rw [linearComb_mul p P E b]
        exact Finset.sum_congr rfl fun c' _ => by rw [hp₁_eq c']
      simp_rw [hPE]
      rw [Fin.sum_univ_castSucc, elimLastMat_comb_last]
      refine Fin.lastCases ?_ (fun j => ?_) k
      · have h0 : ∀ b : Fin m, V b.castSucc (Fin.last m) = 0 := fun b => by
          simp [V, liftBlockMat, b.isLt]
        have h1 : V (Fin.last m) (Fin.last m) = 1 := by simp [V, liftBlockMat]
        simp [h0, h1]
      · simp only [Fin.lastCases_castSucc]
        have h0 : V (Fin.last m) j.castSucc = 0 := by simp [V, liftBlockMat, j.isLt]
        rw [h0, zero_smul, add_zero]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [elimLastMat_comb_castSucc]
        simp [V, liftBlockMat, b.isLt, j.isLt, p₂]
    refine ⟨P * E * V, ?_, ?_, ?_⟩
    · rw [Matrix.det_mul, Matrix.det_mul, show V.det = U'.det from det_liftBlockMat U']
      exact mul_ne_zero (mul_ne_zero (det_swapLastMat_ne_zero a₀) (det_elimLastMat_ne_zero c))
        hU'_det
    · intro k
      rw [hcomb_eval k]
      exact Fin.lastCases (by simpa using hlast_ne) (fun j => by simpa using hU'_ne j) k
    · intro k₁ k₂ hlt
      dsimp only
      rw [hcomb_eval k₁, hcomb_eval k₂]
      revert hlt
      refine Fin.lastCases (fun hlt => ?_) (fun j₂ hlt => ?_) k₂
      · rw [show k₁ = (⟨k₁, hlt⟩ : Fin m).castSucc from Fin.ext rfl]
        simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
        refine natDegree_lt_of_coeff_eq_zero (hU'_ne ⟨k₁, hlt⟩) fun d hd => by
          rw [coeff_finset_sum]
          exact Finset.sum_eq_zero fun b _ => by
            rw [coeff_smul_eq, hp₂_coeff_zero b d hd, mul_zero]
      · let j₁ : Fin m := ⟨k₁, Nat.lt_trans hlt j₂.isLt⟩
        rw [show k₁ = j₁.castSucc from Fin.ext rfl]
        simpa only [Fin.lastCases_castSucc] using hU'_mono (show j₁ < j₂ from hlt)

/-! ### Folded Wronskian non-vanishing and rank condensation -/

/-- **Folded Wronskian determinant non-vanishing** (after [ForbesShpilka2013] and Forbes–Guruswami,
RANDOM 2015). Over any field `F` of arbitrary
characteristic, if `ω : F` has pairwise distinct powers `ω ^ 0, …, ω ^ (N - 1)` and
`p : Fin m → F[X]` are `F`-linearly independent polynomials of degree `< N`, then the `m × m`
folded Wronskian matrix `((p k).comp (C (ω ^ i) * X))` has nonzero determinant in `F[X]`. -/
theorem det_foldedWronskianPolyMatrix_ne_zero {N m : ℕ} {ω : F}
    (hω : Function.Injective (fun j : Fin N => ω ^ (j : ℕ)))
    {p : Fin m → F[X]} (hp_li : LinearIndependent F p)
    (hp_deg : ∀ k, (p k).natDegree < N) :
    (foldedWronskianPolyMatrix ω p).det ≠ 0 := by
  obtain ⟨U, hU_det, hq_ne, hq_mono⟩ := exists_invertible_strictMono_natDegree p hp_li
  let q : Fin m → F[X] := fun k => ∑ a : Fin m, U a k • p a
  have hq_deg : ∀ k, (q k).natDegree < N := fun k =>
    natDegree_lt_of_coeff_eq_zero (hq_ne k) fun d hd => by
      rw [coeff_finset_sum]
      exact Finset.sum_eq_zero fun a _ => by
        rw [coeff_smul_eq, Polynomial.coeff_eq_zero_of_natDegree_lt ((hp_deg a).trans_le hd),
          mul_zero]
  have hdet_mul :
      (foldedWronskianPolyMatrix ω q).det =
        (foldedWronskianPolyMatrix ω p).det * Polynomial.C U.det := by
    rw [show foldedWronskianPolyMatrix ω q = foldedWronskianPolyMatrix ω p * U.map Polynomial.C
      from foldedWronskianPolyMatrix_linearComb ω p U, Matrix.det_mul]
    congr 1
    exact (RingHom.map_det Polynomial.C U).symm
  -- Compute the coefficient of `(foldedWronskianPolyMatrix ω q).det` at `∑ k, deg (q k)`.
  let d : Fin m → ℕ := fun k => (q k).natDegree
  set S := ∑ k : Fin m, d k
  have hcoeff :
      (foldedWronskianPolyMatrix ω q).det.coeff S =
        (∏ k : Fin m, (q k).leadingCoeff) *
          (Matrix.vandermonde (fun k : Fin m => ω ^ d k))ᵀ.det := by
    rw [Matrix.det_apply, coeff_finset_sum]
    have hterm : ∀ σ : Equiv.Perm (Fin m),
        (Equiv.Perm.sign σ • ∏ k : Fin m, foldedWronskianPolyMatrix ω q (σ k) k).coeff S =
          (∏ k : Fin m, (q k).leadingCoeff) *
            (Equiv.Perm.sign σ • ∏ k : Fin m, (ω ^ d k) ^ (σ k : ℕ)) := by
      intro σ
      rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul,
        ← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul,
        coeff_prod_sum_of_natDegree_le Finset.univ
          (fun k => foldedWronskianPolyMatrix ω q (σ k) k) d
          (fun k _ => natDegree_comp_C_mul_X_le (q k) (ω ^ (σ k : ℕ)))]
      have hprod :
          ∏ k : Fin m, (foldedWronskianPolyMatrix ω q (σ k) k).coeff (d k) =
            (∏ k : Fin m, (q k).leadingCoeff) * ∏ k : Fin m, (ω ^ d k) ^ (σ k : ℕ) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ => ?_
        simp only [foldedWronskianPolyMatrix, Matrix.of_apply, coeff_comp_C_mul_X,
          Polynomial.leadingCoeff, d]
        rw [← pow_mul, ← pow_mul, mul_comm (σ k : ℕ)]
      rw [hprod]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
  have hvan_ne : (Matrix.vandermonde (fun k : Fin m => ω ^ d k))ᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j hj => ?_
    have hij : i < j := Finset.mem_Ioi.1 hj
    have hd_lt : d i < d j := hq_mono hij
    refine sub_ne_zero.2 fun heq => ne_of_lt hd_lt ?_
    have hinj := hω (a₁ := ⟨d j, hq_deg j⟩) (a₂ := ⟨d i, hq_deg i⟩) heq
    exact (congrArg Fin.val hinj).symm
  have hlc_prod_ne : (∏ k : Fin m, (q k).leadingCoeff) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun k _ => Polynomial.leadingCoeff_ne_zero.2 (hq_ne k)
  have hq_det_ne : (foldedWronskianPolyMatrix ω q).det ≠ 0 := fun h0 =>
    mul_ne_zero hlc_prod_ne hvan_ne (by rw [← hcoeff, h0, Polynomial.coeff_zero])
  intro hp_zero
  rw [hp_zero, zero_mul] at hdet_mul
  exact hq_det_ne hdet_mul

/-- Multiplication of a submatrix of `foldedWronskianMatrix` with `M.map C` equals
`foldedWronskianPolyMatrix` applied to the column polynomials of `M`. -/
theorem foldedWronskianMatrix_submatrix_mul (ω : F) {r N m : ℕ} (hm : m ≤ r)
    (M : Matrix (Fin N) (Fin m) F) :
    (foldedWronskianMatrix ω r N).submatrix (Fin.castLE hm) id * M.map Polynomial.C =
      foldedWronskianPolyMatrix ω
        (fun k => ∑ j : Fin N, Polynomial.C (M j k) * Polynomial.X ^ (j : ℕ)) := by
  refine Matrix.ext fun i k => ?_
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.map_apply,
    foldedWronskianMatrix, foldedWronskianPolyMatrix, Matrix.of_apply]
  rw [finset_sum_comp (F := F) (Finset.univ : Finset (Fin N))
    (fun j : Fin N => Polynomial.C (M j k) * Polynomial.X ^ (j : ℕ))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
    mul_pow, ← Polynomial.C_pow, ← pow_mul]
  simp only [Fin.val_castLE]
  ring

/-- **The folded Wronskian matrix is a lossless rank condenser across all characteristics**
(after [ForbesShpilka2013]). -/
theorem isLosslessRankCondenser_foldedWronskianMatrix {r N : ℕ} {ω : F}
    (hω : Function.Injective (fun j : Fin N => ω ^ (j : ℕ))) :
    IsLosslessRankCondenser (foldedWronskianMatrix ω r N) := by
  intro m hm M hM
  refine ⟨Fin.castLEEmb hm, ?_⟩
  change ((foldedWronskianMatrix ω r N).submatrix (Fin.castLE hm) id * M.map Polynomial.C).det ≠ 0
  rw [foldedWronskianMatrix_submatrix_mul ω hm M]
  let p : Fin m → F[X] := fun k => ∑ j : Fin N, Polynomial.C (M j k) * Polynomial.X ^ (j : ℕ)
  have hp_coeff : ∀ (k : Fin m) (j : Fin N), (p k).coeff (j : ℕ) = M j k := by
    intro k j
    rw [coeff_finset_sum, Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'
      have hval : (j' : ℕ) ≠ (j : ℕ) := fun h => hj' (Fin.ext h)
      simp [hval.symm]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hp_li : LinearIndependent F p := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    refine (Fintype.linearIndependent_iff.1 hM) g (funext fun j => ?_)
    have h0 := congrArg (fun q : F[X] => q.coeff (j : ℕ)) hg
    rw [coeff_finset_sum, Polynomial.coeff_zero] at h0
    simp only [coeff_smul_eq, hp_coeff] at h0
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h0
  have hp_deg : ∀ k : Fin m, (p k).natDegree < N := by
    intro k
    refine natDegree_lt_of_coeff_eq_zero (hp_li.ne_zero k) fun d hd => ?_
    rw [coeff_finset_sum]
    exact Finset.sum_eq_zero fun j _ => by
      have hne : d ≠ (j : ℕ) := ne_of_gt (j.isLt.trans_le hd)
      simp [hne]
  exact det_foldedWronskianPolyMatrix_ne_zero hω hp_li hp_deg

/-! ### Span preservation under transcendental folded-Wronskian evaluations -/

/-- Helper extracting the `m` linearly independent degree-`< N` coordinate polynomials from a
polynomial tuple `P : ι → F[X]` with respect to a basis `B` of its coefficient span `V`. -/
private theorem exists_basis_poly_decomp {ι : Type*} [Finite ι] {N : ℕ}
    (P : ι → F[X]) (hP : ∀ a, (P a).natDegree < N) :
    let V : Submodule F (ι → F) :=
      Submodule.span F (Set.range fun e : ℕ => fun a : ι => (P a).coeff e)
    ∃ p : Fin (Module.finrank F V) → F[X],
      LinearIndependent F p ∧
      (∀ k, (p k).natDegree < N) ∧
      (∀ a, P a = ∑ k, ((Module.finBasis F V k : ι → F) a) • p k) := by
  classical
  intro V
  let B := Module.finBasis F V
  let m := Module.finrank F V
  let c : ℕ → Fin m → F := fun e k =>
    B.repr ⟨fun a => (P a).coeff e, Submodule.subset_span ⟨e, rfl⟩⟩ k
  have hc_repr (e : ℕ) (a : ι) : (P a).coeff e = ∑ k : Fin m, c e k * (B k : ι → F) a := by
    have hval := congrArg (fun x : V => (x : ι → F) a)
      (B.sum_repr ⟨fun a => (P a).coeff e, Submodule.subset_span ⟨e, rfl⟩⟩)
    simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hval
    exact hval.symm
  let p : Fin m → F[X] := fun k => ∑ e ∈ Finset.range N, Polynomial.C (c e k) * Polynomial.X ^ e
  have hp_coeff (k : Fin m) (e : ℕ) (he : e < N) : (p k).coeff e = c e k := by
    rw [coeff_finset_sum, Finset.sum_eq_single e]
    · simp
    · intro e' _ he'
      simp [he'.symm]
    · intro h
      exact absurd (Finset.mem_range.2 he) h
  have hp_coeff_ge (k : Fin m) (e : ℕ) (he : N ≤ e) : (p k).coeff e = 0 := by
    rw [coeff_finset_sum]
    exact Finset.sum_eq_zero fun e' he' => by
      have hne : e ≠ e' := ne_of_gt ((Finset.mem_range.1 he').trans_le he)
      simp [hne]
  have hp_li : LinearIndependent F p := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let φ : V →ₗ[F] F := B.constr F g
    have hφ_zero : ∀ x (hx : x ∈ V), φ ⟨x, hx⟩ = 0 := fun x hx =>
      Submodule.span_induction (p := fun y hy => φ ⟨y, hy⟩ = 0)
        (by
          rintro _ ⟨e, rfl⟩
          by_cases he : e < N
          · have hrepr := B.sum_repr ⟨fun a => (P a).coeff e, Submodule.subset_span ⟨e, rfl⟩⟩
            rw [← hrepr, map_sum]
            have h0 := congrArg (fun q : F[X] => q.coeff e) hg
            rw [coeff_finset_sum, Polynomial.coeff_zero] at h0
            simp only [coeff_smul_eq, hp_coeff _ e he] at h0
            simpa [φ, c, mul_comm] using h0
          · push Not at he
            have hzero : (⟨fun a => (P a).coeff e, Submodule.subset_span ⟨e, rfl⟩⟩ : V) = 0 := by
              ext a
              exact Polynomial.coeff_eq_zero_of_natDegree_lt ((hP a).trans_le he)
            rw [hzero, map_zero])
        (map_zero φ)
        (fun y z hy hz h1 h2 => by
          change φ (⟨y, hy⟩ + ⟨z, hz⟩) = 0
          rw [map_add, h1, h2, add_zero])
        (fun s y hy h1 => by
          change φ (s • ⟨y, hy⟩) = 0
          rw [map_smul, h1, smul_zero]) hx
    intro k
    simpa [φ] using hφ_zero (B k : ι → F) (B k).property
  refine ⟨p, hp_li, fun k => natDegree_lt_of_coeff_eq_zero (hp_li.ne_zero k) (hp_coeff_ge k),
    fun a => ?_⟩
  ext e
  rw [coeff_finset_sum]
  by_cases he : e < N
  · rw [hc_repr e a]
    exact Finset.sum_congr rfl fun k _ => by rw [coeff_smul_eq, hp_coeff k e he, mul_comm]
  · push Not at he
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((hP a).trans_le he)]
    exact (Finset.sum_eq_zero fun k _ => by rw [coeff_smul_eq, hp_coeff_ge k e he, mul_zero]).symm

/-- Over any field extension `emb : F →+* K` with an element `t : K` transcendental over `emb`,
evaluating a tuple of polynomials `P : ι → F[X]` (with `|ι| ≤ r` and every `(P a).natDegree < N`)
at the `r` folded-Wronskian points `ω ^ j * t` (`j : Fin r`) spans the exact same `K`-subspace of
`ι → K` as the embedded coefficient vectors of `P`. -/
theorem span_eval_foldedWronskian_eq {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    (emb : F →+* K) {t : K} (ht : ∀ p : F[X], p ≠ 0 → Polynomial.eval₂ emb t p ≠ 0)
    {r N : ℕ} (hr : Fintype.card ι ≤ r) {ω : F}
    (hω : Function.Injective (fun j : Fin N => ω ^ (j : ℕ)))
    (P : ι → F[X]) (hP : ∀ a, (P a).natDegree < N) :
    Submodule.span K (Set.range fun j : Fin r =>
        fun a : ι => Polynomial.eval₂ emb (emb (ω ^ (j : ℕ)) * t) (P a)) =
      Submodule.span K (Set.range fun e : ℕ => fun a : ι => emb ((P a).coeff e)) := by
  classical
  have hle :
      Submodule.span K (Set.range fun j : Fin r =>
          fun a : ι => Polynomial.eval₂ emb (emb (ω ^ (j : ℕ)) * t) (P a)) ≤
        Submodule.span K (Set.range fun e : ℕ => fun a : ι => emb ((P a).coeff e)) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have heq : (fun a : ι => Polynomial.eval₂ emb (emb (ω ^ (j : ℕ)) * t) (P a)) =
        ∑ e ∈ Finset.range N, ((emb (ω ^ (j : ℕ)) * t) ^ e) •
          (fun a : ι => emb ((P a).coeff e)) := by
      ext a
      rw [Polynomial.eval₂_eq_sum_range' emb (hP a)]
      simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    change (fun a : ι => Polynomial.eval₂ emb (emb (ω ^ (j : ℕ)) * t) (P a)) ∈ _
    rw [heq]
    exact Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, rfl⟩)
  refine le_antisymm hle ?_
  let V : Submodule F (ι → F) :=
    Submodule.span F (Set.range fun e : ℕ => fun a : ι => (P a).coeff e)
  let B := Module.finBasis F V
  let m := Module.finrank F V
  have hm_le : m ≤ r := by
    have h1 : Module.finrank F V ≤ Module.finrank F (ι → F) := Submodule.finrank_le V
    rw [Module.finrank_pi] at h1
    exact h1.trans hr
  obtain ⟨p, hp_li, hp_deg, hP_decomp⟩ := exists_basis_poly_decomp P hP
  let ev : F[X] →+* K := Polynomial.eval₂RingHom emb t
  let A : Matrix (Fin m) (Fin m) K := (foldedWronskianPolyMatrix ω p).map ev
  have hA_det : A.det ≠ 0 := by
    have hmap : A.det = ev (foldedWronskianPolyMatrix ω p).det :=
      (RingHom.map_det ev (foldedWronskianPolyMatrix ω p)).symm
    rw [hmap]
    exact ht _ (det_foldedWronskianPolyMatrix_ne_zero hω hp_li hp_deg)
  have hA_inv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.2 hA_det)
  have hA_entry (i k : Fin m) :
      A i k = Polynomial.eval₂ emb (emb (ω ^ (i : ℕ)) * t) (p k) := by
    simp only [A, Matrix.map_apply, foldedWronskianPolyMatrix, Matrix.of_apply, ev,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_comp, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X]
  have hB_mem : ∀ k : Fin m, (fun a : ι => emb ((B k : ι → F) a)) ∈
      Submodule.span K (Set.range fun j : Fin r =>
        fun a : ι => Polynomial.eval₂ emb (emb (ω ^ (j : ℕ)) * t) (P a)) := fun k => by
    have hrecover : (fun a : ι => emb ((B k : ι → F) a)) = ∑ i : Fin m, A⁻¹ k i •
        (fun a : ι => Polynomial.eval₂ emb (emb (ω ^ (Fin.castLE hm_le i : ℕ)) * t) (P a)) := by
      ext a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have heval_P (i : Fin m) :
          Polynomial.eval₂ emb (emb (ω ^ (Fin.castLE hm_le i : ℕ)) * t) (P a) =
            ∑ l : Fin m, A i l * emb ((B l : ι → F) a) := by
        rw [hP_decomp a]
        change Polynomial.eval₂RingHom emb (emb (ω ^ (Fin.castLE hm_le i : ℕ)) * t)
            (∑ l : Fin m, ((B l : ι → F) a) • p l) = _
        rw [map_sum]
        exact Finset.sum_congr rfl fun l _ => by
          simp only [Polynomial.coe_eval₂RingHom, Polynomial.smul_eq_C_mul, Polynomial.eval₂_mul,
            Polynomial.eval₂_C, Fin.val_castLE, hA_entry, mul_comm]
      simp_rw [heval_P, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner (l : Fin m) : ∑ i : Fin m, A⁻¹ k i * (A i l * emb ((B l : ι → F) a)) =
          (A⁻¹ * A) k l * emb ((B l : ι → F) a) := by
        rw [Matrix.mul_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      simp_rw [hinner, hA_inv, Matrix.one_apply]
      simp
    rw [hrecover]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.castLE hm_le i, rfl⟩)
  rw [Submodule.span_le]
  rintro _ ⟨e, rfl⟩
  let c : Fin m → F := B.repr ⟨fun a => (P a).coeff e, Submodule.subset_span ⟨e, rfl⟩⟩
  have hgen : (fun a : ι => emb ((P a).coeff e)) =
      ∑ k : Fin m, emb (c k) • (fun a : ι => emb ((B k : ι → F) a)) := by
    ext a
    have hval := congrArg (fun x : V => (x : ι → F) a)
      (B.sum_repr ⟨fun a => (P a).coeff e, Submodule.subset_span ⟨e, rfl⟩⟩)
    simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hval
    rw [← hval, map_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_mul, c]
    rfl
  change (fun a : ι => emb ((P a).coeff e)) ∈ _
  rw [hgen]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hB_mem k)

/-! ### Existence of high-order elements across all characteristics -/

/-- Over any field of characteristic zero, `ω = 2` has pairwise distinct powers on `Fin N` for
every `N : ℕ`. -/
theorem injective_two_pow_of_charZero [CharZero F] (N : ℕ) :
    Function.Injective (fun j : Fin N => (2 : F) ^ (j : ℕ)) := by
  intro a b hab
  have hnat : ((2 ^ (a : ℕ) : ℕ) : F) = ((2 ^ (b : ℕ) : ℕ) : F) := by
    simpa [Nat.cast_pow, Nat.cast_ofNat] using hab
  have hpow : (2 : ℕ) ^ (a : ℕ) = (2 : ℕ) ^ (b : ℕ) := Nat.cast_injective hnat
  exact Fin.ext (Nat.pow_right_injective (by norm_num : 2 ≤ 2) hpow)

/-- Over any finite field `F` of arbitrary characteristic with `N < |F|`, a generator of `Fˣ`
has pairwise distinct powers on `Fin N`. -/
theorem exists_injective_pow_of_finite [Fintype F] {N : ℕ} (hN : N < Fintype.card F) :
    ∃ ω : F, Function.Injective (fun j : Fin N => ω ^ (j : ℕ)) := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  refine ⟨(g : F), fun a b hab => ?_⟩
  have hord : orderOf g = Fintype.card F - 1 := by
    have h1 := orderOf_eq_card_of_forall_mem_zpowers hg
    rw [Nat.card_eq_fintype_card, Fintype.card_units F] at h1
    exact h1
  have ha_lt : (a : ℕ) < orderOf g := by omega
  have hb_lt : (b : ℕ) < orderOf g := by omega
  have hg_pow : g ^ (a : ℕ) = g ^ (b : ℕ) := Units.ext (by simpa using hab)
  have hmod : (a : ℕ) % orderOf g = (b : ℕ) % orderOf g :=
    (pow_eq_pow_iff_modEq.1 hg_pow)
  rw [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hmod
  exact Fin.ext hmod

end Cslib.Circuits.Arithmetic
