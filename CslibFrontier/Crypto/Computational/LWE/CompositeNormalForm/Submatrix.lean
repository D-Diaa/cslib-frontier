/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.CompositeNormalForm.NumberTheory
public import CslibFrontier.Probability.PMF
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Greedy Invertible Submatrix Extraction over `ZMod q` (BLPRS13 Claim 2.13)

This module implements the greedy unimodular row-reduction algorithm of
[BrakerskiLangloisPeikertRegevStehle2013], Claim 2.13 (pp. 8–9), together with its adaptive
two-phase Chernoff failure bound.

Given a stream of `m₀` vectors in `(ZMod q)ⁿ`, `extractInvertibleSubmatrix` maintains `k ≤ n`
selected row indices, their matrix `rows`, and an integer unimodular matrix `U ∈ GLₙ(ℤ)`
(`U.det = 1`) such that the first `k` rows of `rows * U` are lower triangular with units in
`ZMod q` on the diagonal. When a candidate row `v` transforms to `w = v ᵥ* U`:
* In Phase 1 (`k < n - 1`), it accepts `v` whenever `gcd(w_k, w_{k+1}, q) = 1` (probability
  `≥ ∏ p ∣ q, (1 - p⁻²) ≥ 6 / π² > 3 / 5`), applies a `2 × 2` Bézout rotation on columns
  `(k, k + 1)` followed by integer shear operations eliminating columns `k + 1 .. n - 1`.
* In Phase 2 (`k = n - 1`), it accepts `v` whenever `gcd(w_{n-1}, q) = 1` (probability
  `φ(q) / q ≥ 1 / (4 ln ln q)` for `q ≥ 25`).

## Main definitions

* `Cslib.Crypto.LWE.CompositeNormalForm.extractInvertibleSubmatrix`: deterministic row selector
  returning `Option (Fin n → Fin m₀)`.

## Main results

* `Cslib.Crypto.LWE.CompositeNormalForm.isUnit_det_of_extractInvertibleSubmatrix`: if
  `extractInvertibleSubmatrix m₀ n q A = some idx`, then `idx` is strictly monotone (hence
  injective) and the extracted `n × n` submatrix `Matrix.of (fun i ↦ A (idx i))` has unit
  determinant over `ZMod q`.
* `Cslib.Crypto.LWE.CompositeNormalForm.prob_gcd_pair_coprime_eq`: exact uniform density
  `∏ p ∈ q.primeFactors, (1 - p⁻²)` for `gcd(x, y, q) = 1`.
* `Cslib.Crypto.LWE.CompositeNormalForm.three_fifths_le_prob_gcd_pair_coprime`: universal `3 / 5`
  lower bound on `gcd(x, y, q) = 1` density.
* `Cslib.Crypto.LWE.CompositeNormalForm.prob_extractInvertibleSubmatrix_fail_le`: for `q ≥ 25`,
  `t₁ ≥ 4`, and `m₀ ≥ m₁ + m₂` with `m₁ ≥ t₁ n` and `m₂ ≥ t₂ ln ln q`, failure probability is at
  most `exp (-t₁ n / 16) + exp (-t₂ / 4)`.

## References

* [BrakerskiLangloisPeikertRegevStehle2013], Claim 2.13 (pp. 8–9).
-/

namespace Cslib.Crypto.LWE.CompositeNormalForm

open Matrix Cslib.Probability
open scoped BigOperators ENNReal

section UnimodularPrimitives

private def elemMat2 {n : ℕ} (i₀ i₁ : Fin n) (a b c d : ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j ↦
    if i = i₀ ∧ j = i₀ then a
    else if i = i₀ ∧ j = i₁ then b
    else if i = i₁ ∧ j = i₀ then c
    else if i = i₁ ∧ j = i₁ then d
    else if i = j then 1
    else 0

private lemma vecMul_elemMat2_pair {n : ℕ} {R : Type*} [CommRing R]
    {i₀ i₁ j : Fin n} (hne : i₀ ≠ i₁) (hj : j = i₀ ∨ j = i₁) (a b c d : ℤ) (r : Fin n → R) :
    (r ᵥ* (elemMat2 i₀ i₁ a b c d).map (Int.castRingHom R)) j =
      if j = i₀ then r i₀ * (a : R) + r i₁ * (c : R) else r i₀ * (b : R) + r i₁ * (d : R) := by
  classical
  rw [Matrix.vecMul_apply_eq_sum, Finset.sum_eq_add i₀ i₁ hne]
  · rcases hj with rfl | rfl <;> simp [elemMat2, hne, hne.symm]
  · intro x _ hx
    simp [elemMat2, hx.1, hx.2, show x ≠ j by rcases hj with rfl | rfl <;> simp [hx.1, hx.2]]
  · exact fun h ↦ absurd (Finset.mem_univ i₀) h
  · exact fun h ↦ absurd (Finset.mem_univ i₁) h

private lemma vecMul_elemMat2_fst {n : ℕ} {R : Type*} [CommRing R]
    {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁) (a b c d : ℤ) (r : Fin n → R) :
    (r ᵥ* (elemMat2 i₀ i₁ a b c d).map (Int.castRingHom R)) i₀ =
      r i₀ * (a : R) + r i₁ * (c : R) := by
  simpa using vecMul_elemMat2_pair hne (Or.inl rfl) a b c d r

private lemma vecMul_elemMat2_snd {n : ℕ} {R : Type*} [CommRing R]
    {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁) (a b c d : ℤ) (r : Fin n → R) :
    (r ᵥ* (elemMat2 i₀ i₁ a b c d).map (Int.castRingHom R)) i₁ =
      r i₀ * (b : R) + r i₁ * (d : R) := by
  simpa [hne.symm] using vecMul_elemMat2_pair hne (Or.inr rfl) a b c d r

private lemma vecMul_elemMat2_other {n : ℕ} {R : Type*} [CommRing R]
    {i₀ i₁ j : Fin n} (hj₀ : j ≠ i₀) (hj₁ : j ≠ i₁) (a b c d : ℤ) (r : Fin n → R) :
    (r ᵥ* (elemMat2 i₀ i₁ a b c d).map (Int.castRingHom R)) j = r j := by
  rw [Matrix.vecMul_apply_eq_sum, Finset.sum_eq_single j]
  · simp [elemMat2, hj₀, hj₁]
  · intro x _ hxj
    simp [elemMat2, hj₀, hj₁, hxj]
  · exact fun h ↦ absurd (Finset.mem_univ j) h

private lemma vecMul_mul_elemMat2_of_zero {n : ℕ} {R : Type*} [CommRing R]
    {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁) (U : Matrix (Fin n) (Fin n) ℤ) (a b c d : ℤ)
    (r : Fin n → R)
    (h0 : (r ᵥ* U.map (Int.castRingHom R)) i₀ = 0)
    (h1 : (r ᵥ* U.map (Int.castRingHom R)) i₁ = 0) :
    r ᵥ* (U * elemMat2 i₀ i₁ a b c d).map (Int.castRingHom R) =
      r ᵥ* U.map (Int.castRingHom R) := by
  rw [Matrix.map_mul, ← Matrix.vecMul_vecMul]
  funext l
  by_cases hl0 : l = i₀
  · subst hl0
    rw [vecMul_elemMat2_fst hne, h0, h1]
    ring
  by_cases hl1 : l = i₁
  · subst hl1
    rw [vecMul_elemMat2_snd hne, h0, h1]
    ring
  exact vecMul_elemMat2_other hl0 hl1 a b c d _

private lemma prod_eq_mul_pair {n : ℕ} {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁) (f : Fin n → ℤ)
    (hf : ∀ i, i ≠ i₀ → i ≠ i₁ → f i = 1) : ∏ i : Fin n, f i = f i₀ * f i₁ := by
  rw [Finset.prod_eq_mul i₀ i₁ hne (fun i _ h ↦ hf i h.1 h.2)
    (fun h ↦ absurd (Finset.mem_univ i₀) h) (fun h ↦ absurd (Finset.mem_univ i₁) h)]

private lemma det_elemMat2_support {n : ℕ} {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁) (a b c d : ℤ)
    (σ : Equiv.Perm (Fin n)) (hmem : σ ∉ ({1, Equiv.swap i₀ i₁} : Finset (Equiv.Perm (Fin n)))) :
    ∏ i, elemMat2 i₀ i₁ a b c d (σ i) i = 0 := by
  by_contra hprod
  have hfix (i : Fin n) (hi0 : i ≠ i₀) (hi1 : i ≠ i₁) : σ i = i := by
    by_contra hne'
    have := (Finset.prod_ne_zero_iff.mp hprod) i (Finset.mem_univ i)
    simp [elemMat2, hi0, hi1, hne'] at this
  have hmem_pair (x : Fin n) : σ x = i₀ ∨ σ x = i₁ ∨ σ x = x := by
    by_cases h0 : σ x = i₀
    · exact Or.inl h0
    by_cases h1 : σ x = i₁
    · exact Or.inr (Or.inl h1)
    exact Or.inr (Or.inr (σ.injective (hfix (σ x) h0 h1)))
  apply hmem
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have h0 : σ i₀ = i₀ ∨ σ i₀ = i₁ := by rcases hmem_pair i₀ with h | h | h <;> simp [h]
  have h1 : σ i₁ = i₀ ∨ σ i₁ = i₁ := by rcases hmem_pair i₁ with h | h | h <;> simp [h]
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · exact absurd (σ.injective (h0.trans h1.symm)) hne
  · left
    ext i
    by_cases hi0 : i = i₀ <;> by_cases hi1 : i = i₁ <;> simp [*]
  · right; ext i
    by_cases hi0 : i = i₀
    · simp [hi0, h0]
    by_cases hi1 : i = i₁
    · simp [hi1, h1]
    simp [hfix i hi0 hi1, Equiv.swap_apply_of_ne_of_ne hi0 hi1]
  · exact absurd (σ.injective (h0.trans h1.symm)) hne

private lemma det_elemMat2 {n : ℕ} {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁) (a b c d : ℤ) :
    (elemMat2 i₀ i₁ a b c d).det = a * d - b * c := by
  classical
  let M := elemMat2 i₀ i₁ a b c d
  rw [Matrix.det_apply, ← Finset.sum_subset (Finset.subset_univ {1, Equiv.swap i₀ i₁})
    (fun σ _ hm ↦ by rw [det_elemMat2_support hne a b c d σ hm, smul_zero])]
  have hsw : (1 : Equiv.Perm (Fin n)) ≠ Equiv.swap i₀ i₁ := fun h ↦ by
    have := Equiv.Perm.congr_fun h i₀
    simp [hne] at this
  rw [Finset.sum_pair hsw, Equiv.Perm.sign_one, Equiv.Perm.sign_swap hne]
  have hp1 : ∏ i : Fin n, M i i = a * d := by
    rw [prod_eq_mul_pair hne _ fun i h₀ h₁ ↦ by simp [M, elemMat2, h₀, h₁]]
    simp [M, elemMat2, hne.symm]
  have hp2 : ∏ i : Fin n, M (Equiv.swap i₀ i₁ i) i = c * b := by
    rw [prod_eq_mul_pair hne _ fun i h₀ h₁ ↦ by
      simp [M, elemMat2, Equiv.swap_apply_of_ne_of_ne h₀ h₁, h₀, h₁]]
    simp [M, elemMat2, hne.symm]
  simp only [Equiv.Perm.one_apply, Units.smul_def, Units.val_one, Units.val_neg, one_smul,
    neg_smul, show ∀ i, elemMat2 i₀ i₁ a b c d i i = M i i from fun _ ↦ rfl,
    show ∀ i, elemMat2 i₀ i₁ a b c d (Equiv.swap i₀ i₁ i) i = M (Equiv.swap i₀ i₁ i) i from
      fun _ ↦ rfl, hp1, hp2]
  ring

private def bezout2x2 (x y : ℕ) : ℤ × ℤ × ℤ × ℤ :=
  let g := Nat.gcd x y
  if g = 0 then (1, 0, 0, 1)
  else (Nat.gcdA x y, -((y / g : ℕ) : ℤ), Nat.gcdB x y, ((x / g : ℕ) : ℤ))

private lemma bezout2x2_det (x y : ℕ) :
    let t := bezout2x2 x y
    t.1 * t.2.2.2 - t.2.1 * t.2.2.1 = 1 := by
  dsimp only [bezout2x2]
  split_ifs with hg
  · norm_num
  set g := Nat.gcd x y
  have hx : ((x / g : ℕ) : ℤ) * g = x := by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left x y)
  have hy : ((y / g : ℕ) : ℤ) * g = y := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right x y)
  refine mul_right_cancel₀ (Int.natCast_ne_zero.mpr hg) ?_
  calc (Nat.gcdA x y * ((x / g : ℕ) : ℤ) - -((y / g : ℕ) : ℤ) * Nat.gcdB x y) * (g : ℤ)
      = (x : ℤ) * Nat.gcdA x y + (y : ℤ) * Nat.gcdB x y := by
          linear_combination Nat.gcdA x y * hx + Nat.gcdB x y * hy
    _ = 1 * g := by rw [← Nat.gcd_eq_gcd_ab x y, one_mul]

private lemma bezout2x2_action_zmod {q : ℕ} [NeZero q] (x y : ZMod q) :
    let t := bezout2x2 x.val y.val
    x * (t.1 : ZMod q) + y * (t.2.2.1 : ZMod q) = ((Nat.gcd x.val y.val : ℕ) : ZMod q) := by
  dsimp only [bezout2x2]
  split_ifs with hg
  · obtain ⟨hx0, hy0⟩ := Nat.gcd_eq_zero_iff.mp hg
    rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, hx0, hy0]
    simp
  have h := congrArg (Int.castRingHom (ZMod q)) (Nat.gcd_eq_gcd_ab x.val y.val)
  simpa only [eq_intCast, Int.cast_natCast, Int.cast_add, Int.cast_mul,
    ZMod.natCast_zmod_val] using h.symm

end UnimodularPrimitives

section GreedyAlgorithm

private structure ExtractState (n q : ℕ) where
  k : ℕ
  rowIdx : Fin n → ℕ
  rows : Matrix (Fin n) (Fin n) (ZMod q)
  U : Matrix (Fin n) (Fin n) ℤ

private def initExtractState (n q : ℕ) : ExtractState n q :=
  ⟨0, fun _ ↦ 0, 0, 1⟩

private def elimTailStep {n q : ℕ} (k : ℕ) (hk : k < n) (g_inv : ZMod q)
    (v : Fin n → ZMod q) (j : Fin n) (U : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin n) (Fin n) ℤ :=
  if k < j.val then
    let w := v ᵥ* U.map (Int.castRingHom (ZMod q))
    U * elemMat2 ⟨k, hk⟩ j 1 (-((w j * g_inv).val : ℤ)) 0 1
  else U

private def elimTailAux {n q : ℕ} (k : ℕ) (hk : k < n) (g_inv : ZMod q)
    (v : Fin n → ZMod q) (U : Matrix (Fin n) (Fin n) ℤ) : ℕ → Matrix (Fin n) (Fin n) ℤ
  | 0 => U
  | m + 1 =>
      let U' := elimTailAux k hk g_inv v U m
      if hm : m < n then elimTailStep k hk g_inv v ⟨m, hm⟩ U' else U'

private abbrev phase1Good {n q : ℕ} (st : ExtractState n q) (hk1 : st.k + 1 < n)
    (v : Fin n → ZMod q) : Prop :=
  let w := v ᵥ* st.U.map (Int.castRingHom (ZMod q))
  Nat.Coprime (Nat.gcd (w ⟨st.k, by omega⟩).val (w ⟨st.k + 1, hk1⟩).val) q

private abbrev phase2Good {n q : ℕ} (st : ExtractState n q) (hk : st.k < n)
    (v : Fin n → ZMod q) : Prop :=
  let w := v ᵥ* st.U.map (Int.castRingHom (ZMod q))
  Nat.Coprime (w ⟨st.k, hk⟩).val q

private def bezoutElemMat {n : ℕ} (i0 i1 : Fin n) :
    ℤ × ℤ × ℤ × ℤ → Matrix (Fin n) (Fin n) ℤ
  | (a, b, c, d) => elemMat2 i0 i1 a b c d

private def extractStep {n q : ℕ} (st : ExtractState n q) (idx : ℕ)
    (v : Fin n → ZMod q) : ExtractState n q :=
  if hk1 : st.k + 1 < n then
    if phase1Good st hk1 v then
      let w := v ᵥ* st.U.map (Int.castRingHom (ZMod q))
      let i0 : Fin n := ⟨st.k, by omega⟩
      let i1 : Fin n := ⟨st.k + 1, hk1⟩
      let U1 := st.U * bezoutElemMat i0 i1 (bezout2x2 (w i0).val (w i1).val)
      let g := Nat.gcd (w i0).val (w i1).val
      { k := st.k + 1
        rowIdx := Function.update st.rowIdx i0 idx
        rows := Function.update st.rows i0 v
        U := elimTailAux st.k (by omega) ((g : ZMod q)⁻¹) v U1 n }
    else st
  else if hk : st.k < n then
    if phase2Good st hk v then
      let i0 : Fin n := ⟨st.k, hk⟩
      { k := st.k + 1
        rowIdx := Function.update st.rowIdx i0 idx
        rows := Function.update st.rows i0 v
        U := st.U }
    else st
  else st

private def extractFoldAux (n q start : ℕ) :
    ∀ m, (Fin m → Fin n → ZMod q) → ExtractState n q → ExtractState n q
  | 0, _, st => st
  | m + 1, A, st => extractFoldAux n q (start + 1) m (fun i ↦ A i.succ) (extractStep st start (A 0))

private lemma elimTailStep_det {n q : ℕ} (k : ℕ) (hk : k < n) (g_inv : ZMod q)
    (v : Fin n → ZMod q) (j : Fin n) (U : Matrix (Fin n) (Fin n) ℤ) :
    (elimTailStep k hk g_inv v j U).det = U.det := by
  dsimp only [elimTailStep]
  split_ifs with hkj
  · rw [Matrix.det_mul, det_elemMat2 (Fin.ne_of_lt hkj)]
    ring
  · rfl

private lemma elimTailAux_det {n q : ℕ} (k : ℕ) (hk : k < n) (g_inv : ZMod q)
    (v : Fin n → ZMod q) (U : Matrix (Fin n) (Fin n) ℤ) :
    ∀ m, (elimTailAux k hk g_inv v U m).det = U.det
  | 0 => rfl
  | m + 1 => by
      dsimp only [elimTailAux]
      split_ifs
      · rw [elimTailStep_det, elimTailAux_det k hk g_inv v U m]
      · exact elimTailAux_det k hk g_inv v U m

private lemma extractStep_k_mono {n q : ℕ} (st : ExtractState n q) (idx : ℕ) (v : Fin n → ZMod q) :
    st.k ≤ (extractStep st idx v).k := by
  dsimp only [extractStep]
  split_ifs <;> simp

private lemma extractStep_det_one {n q : ℕ} (st : ExtractState n q) (idx : ℕ) (v : Fin n → ZMod q)
    (hdet : st.U.det = 1) : (extractStep st idx v).U.det = 1 := by
  dsimp only [extractStep]
  split_ifs with hk1
  · rw [elimTailAux_det, Matrix.det_mul, hdet, bezoutElemMat,
      det_elemMat2 (Fin.ne_of_lt (by simp)), bezout2x2_det, one_mul]
  all_goals exact hdet

private lemma extractFoldAux_congr {n q start : ℕ} :
    ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (A₁ : Fin m₁ → Fin n → ZMod q)
      (A₂ : Fin m₂ → Fin n → ZMod q), (∀ i : Fin m₁, A₁ i = A₂ (Fin.cast hm i)) →
      ∀ st : ExtractState n q,
        extractFoldAux n q start m₁ A₁ st = extractFoldAux n q start m₂ A₂ st
  | _, _, rfl, _, _, hA, _ => by
      congr 1
      exact funext hA

private lemma extractFoldAux_k_mono {n q start : ℕ} :
    ∀ (m : ℕ) (A : Fin m → Fin n → ZMod q) (st : ExtractState n q),
      st.k ≤ (extractFoldAux n q start m A st).k
  | 0, _, _ => le_rfl
  | m + 1, A, st =>
      (extractStep_k_mono st start (A 0)).trans (extractFoldAux_k_mono m _ _)

private lemma extractFoldAux_det_one {n q start : ℕ} :
    ∀ (m : ℕ) (A : Fin m → Fin n → ZMod q) (st : ExtractState n q),
      st.U.det = 1 → (extractFoldAux n q start m A st).U.det = 1
  | 0, _, _, h => h
  | m + 1, A, st, h => extractFoldAux_det_one m _ _ (extractStep_det_one st start (A 0) h)

private lemma extractFoldAux_append {n q start : ℕ} :
    ∀ (m₁ m₂ : ℕ) (A₁ : Fin m₁ → Fin n → ZMod q) (A₂ : Fin m₂ → Fin n → ZMod q)
      (st : ExtractState n q),
      extractFoldAux n q start (m₁ + m₂) (Fin.append A₁ A₂) st =
        extractFoldAux n q (start + m₁) m₂ A₂ (extractFoldAux n q start m₁ A₁ st)
  | 0, m₂, A₁, A₂, st => by
      simp only [add_zero, extractFoldAux]
      refine extractFoldAux_congr (Nat.zero_add m₂) _ A₂ (fun i ↦ ?_) st
      simpa using (Fin.append_right A₁ A₂ (Fin.cast (Nat.zero_add m₂) i))
  | m₁ + 1, m₂, A₁, A₂, st => by
      have hcomm : m₁ + 1 + m₂ = m₁ + m₂ + 1 := Nat.add_right_comm m₁ 1 m₂
      rw [extractFoldAux_congr (start := start) hcomm (Fin.append A₁ A₂)
        (Fin.cons (A₁ 0) (Fin.append (fun i ↦ A₁ i.succ) A₂)) (Fin.addCases
          (Fin.cases
            (by rw [show Fin.cast hcomm (Fin.castAdd m₂ (0 : Fin (m₁ + 1))) = 0 from Fin.ext rfl]
                simp)
            (fun j ↦ by
              rw [show Fin.cast hcomm (Fin.castAdd m₂ j.succ) = (Fin.castAdd m₂ j).succ from
                Fin.ext rfl]
              simp))
          (fun i₂ ↦ by
            rw [show Fin.cast hcomm (Fin.natAdd (m₁ + 1) i₂) = (Fin.natAdd m₁ i₂).succ from
              Fin.ext (by simp; omega)]
            simp)) st]
      dsimp only [extractFoldAux]
      simp only [Fin.cons_zero, Fin.cons_succ, extractFoldAux_append, Nat.add_assoc,
        Nat.add_comm 1 m₁]

private lemma elimTailAux_preserves_lt {n q : ℕ} (k : ℕ) (hk : k < n) (g_inv : ZMod q)
    (v : Fin n → ZMod q) (U : Matrix (Fin n) (Fin n) ℤ) (r : Fin n → ZMod q)
    (hr : ∀ l : Fin n, k ≤ l.val → (r ᵥ* U.map (Int.castRingHom (ZMod q))) l = 0) :
    ∀ m, r ᵥ* (elimTailAux k hk g_inv v U m).map (Int.castRingHom (ZMod q)) =
      r ᵥ* U.map (Int.castRingHom (ZMod q))
  | 0 => rfl
  | m + 1 => by
      have ih := elimTailAux_preserves_lt k hk g_inv v U r hr m
      dsimp only [elimTailAux, elimTailStep]
      split_ifs with hm hkm
      · exact (vecMul_mul_elemMat2_of_zero (Fin.ne_of_lt hkm) _ _ _ _ _ r
          (by rw [ih]; exact hr _ le_rfl)
          (by rw [ih]; exact hr _ (by dsimp only at hkm ⊢; omega))).trans ih
      · exact ih
      · exact ih

private lemma elimTailAux_v_spec {n q : ℕ} [NeZero q] (k : ℕ) (hk : k < n) (g : ℕ)
    (hg : Nat.Coprime g q) (v : Fin n → ZMod q) (U : Matrix (Fin n) (Fin n) ℤ)
    (hwk : (v ᵥ* U.map (Int.castRingHom (ZMod q))) ⟨k, hk⟩ = (g : ZMod q)) :
    ∀ m ≤ n,
      (v ᵥ* (elimTailAux k hk ((g : ZMod q)⁻¹) v U m).map (Int.castRingHom (ZMod q))) ⟨k, hk⟩ =
          (g : ZMod q) ∧
        ∀ l : Fin n, k < l.val → l.val < m →
          (v ᵥ* (elimTailAux k hk ((g : ZMod q)⁻¹) v U m).map (Int.castRingHom (ZMod q))) l = 0
  | 0, _ => ⟨hwk, fun _ _ hl ↦ absurd hl (Nat.not_lt_zero _)⟩
  | m + 1, hm => by
      have ih := elimTailAux_v_spec k hk g hg v U hwk m (by omega)
      have hm_lt : m < n := by omega
      set U' := elimTailAux k hk ((g : ZMod q)⁻¹) v U m
      dsimp only [elimTailAux]
      simp only [hm_lt, ↓reduceDIte]
      dsimp only [elimTailStep]
      split_ifs with hkm
      · have hne : (⟨k, hk⟩ : Fin n) ≠ ⟨m, hm_lt⟩ := Fin.ne_of_lt hkm
        change (v ᵥ* (U' * elemMat2 ⟨k, hk⟩ ⟨m, hm_lt⟩ 1 _ 0 1).map (Int.castRingHom (ZMod q)))
            ⟨k, hk⟩ = _ ∧ _
        rw [Matrix.map_mul, ← Matrix.vecMul_vecMul]
        refine ⟨by rw [vecMul_elemMat2_fst hne, ih.1]; simp, fun l hkl hlm ↦ ?_⟩
        by_cases hlm_eq : l.val = m
        · obtain rfl : l = ⟨m, hm_lt⟩ := Fin.ext hlm_eq
          rw [vecMul_elemMat2_snd hne, ih.1, Int.cast_neg, Int.cast_natCast,
            ZMod.natCast_zmod_val, Int.cast_one, mul_one, mul_neg, ← mul_assoc,
            mul_comm (g : ZMod q), mul_assoc, ZMod.coe_mul_inv_eq_one g hg, mul_one,
            neg_add_cancel]
        · rw [vecMul_elemMat2_other (fun h ↦ by simp [h] at hkl) (fun h ↦ hlm_eq (congrArg _ h))]
          exact ih.2 l hkl (by omega)
      · exact ⟨ih.1, fun l hkl hlm ↦ ih.2 l hkl (by omega)⟩

private def StateInv {n q : ℕ} (m₀ start : ℕ) (A : Fin m₀ → Fin n → ZMod q)
    (st : ExtractState n q) : Prop :=
  st.k ≤ n ∧
  st.U.det = 1 ∧
  (∀ i : Fin n, i.val < st.k →
    ∃ hi : st.rowIdx i < m₀, st.rowIdx i < start ∧ st.rows i = A ⟨st.rowIdx i, hi⟩) ∧
  (∀ i j : Fin n, i.val < j.val → j.val < st.k → st.rowIdx i < st.rowIdx j) ∧
  (∀ i l : Fin n, i.val < st.k → i.val < l.val →
    (st.rows i ᵥ* st.U.map (Int.castRingHom (ZMod q))) l = 0) ∧
  (∀ i : Fin n, i.val < st.k → IsUnit ((st.rows i ᵥ* st.U.map (Int.castRingHom (ZMod q))) i))

private lemma StateInv.mono_start {n q m₀ start : ℕ} {A : Fin m₀ → Fin n → ZMod q}
    {st : ExtractState n q} (hinv : StateInv m₀ start A st) :
    StateInv m₀ (start + 1) A st := by
  rcases hinv with ⟨hk, hdet, hrows, hmono, htri, hdiag⟩
  exact ⟨hk, hdet, fun i hi ↦ let ⟨h0, h1, h2⟩ := hrows i hi; ⟨h0, by omega, h2⟩,
    hmono, htri, hdiag⟩

private lemma StateInv.push_row {n q m₀ start : ℕ} {A : Fin m₀ → Fin n → ZMod q}
    {st : ExtractState n q} (hinv : StateInv m₀ start A st) (hstart : start < m₀) (hk : st.k < n)
    (U' : Matrix (Fin n) (Fin n) ℤ) (hdet' : U'.det = 1)
    (hpres : ∀ r : Fin n → ZMod q,
      (∀ l : Fin n, st.k ≤ l.val → (r ᵥ* st.U.map (Int.castRingHom (ZMod q))) l = 0) →
      r ᵥ* U'.map (Int.castRingHom (ZMod q)) = r ᵥ* st.U.map (Int.castRingHom (ZMod q)))
    (hv_tri : ∀ l : Fin n, st.k < l.val →
      (A ⟨start, hstart⟩ ᵥ* U'.map (Int.castRingHom (ZMod q))) l = 0)
    (hv_diag : IsUnit ((A ⟨start, hstart⟩ ᵥ* U'.map (Int.castRingHom (ZMod q))) ⟨st.k, hk⟩)) :
    StateInv m₀ (start + 1) A
      ⟨st.k + 1, Function.update st.rowIdx ⟨st.k, hk⟩ start,
        Function.update st.rows ⟨st.k, hk⟩ (A ⟨start, hstart⟩), U'⟩ := by
  rcases hinv with ⟨_, _, hrows, hmono, htri, hdiag⟩
  let i0 : Fin n := ⟨st.k, hk⟩
  have hrow0 : Function.update st.rows i0 (A ⟨start, hstart⟩) i0 = A ⟨start, hstart⟩ :=
    Function.update_self (f := st.rows) i0 _
  have hrow_ne {i} (h : i ≠ i0) : Function.update st.rows i0 (A ⟨start, hstart⟩) i = st.rows i :=
    Function.update_of_ne h _ _
  have hidx_ne {i} (h : i ≠ i0) : Function.update st.rowIdx i0 start i = st.rowIdx i :=
    Function.update_of_ne h _ _
  have hlt_of_ne {i : Fin n} (hi : i.val < st.k + 1) (h : i ≠ i0) : i.val < st.k := by
    have : i.val ≠ st.k := fun he ↦ h (Fin.ext he)
    omega
  dsimp only [StateInv]
  refine ⟨by omega, hdet', fun i hi ↦ ?_, fun i j hij hj ↦ ?_, fun i l hi hil ↦ ?_,
    fun i hi ↦ ?_⟩
  · by_cases hie : i = i0
    · subst hie
      exact ⟨by simpa [i0] using hstart, by simp [i0], by simpa [i0] using hrow0⟩
    · obtain ⟨h0, h1, h2⟩ := hrows i (hlt_of_ne hi hie)
      exact ⟨by simpa [i0, hidx_ne hie] using h0, by simpa [i0, hidx_ne hie] using by omega,
        by simpa [i0, hidx_ne hie, hrow_ne hie] using h2⟩
  · by_cases hje : j = i0
    · subst hje
      simpa [i0, hidx_ne (Fin.ne_of_lt hij)] using (hrows i hij).2.1
    · have hj' := hlt_of_ne hj hje
      have hi0 : i ≠ i0 := fun h ↦ by have : i.val = st.k := congrArg Fin.val h; omega
      simpa [i0, hidx_ne hi0, hidx_ne hje] using hmono i j hij hj'
  · by_cases hie : i = i0
    · subst hie
      simpa only [i0, hrow0] using hv_tri l hil
    · have hi' := hlt_of_ne hi hie
      rw [show Function.update st.rows ⟨st.k, hk⟩ _ i = st.rows i from hrow_ne hie,
        hpres _ fun l' hl' ↦ htri i l' hi' (by omega)]
      exact htri i l hi' hil
  · by_cases hie : i = i0
    · subst hie
      simpa only [i0, hrow0] using hv_diag
    · have hi' := hlt_of_ne hi hie
      rw [show Function.update st.rows ⟨st.k, hk⟩ _ i = st.rows i from hrow_ne hie,
        hpres _ fun l' hl' ↦ htri i l' hi' (by omega)]
      exact hdiag i hi'

private lemma extractStep_preserves_inv {n q m₀ start : ℕ} [NeZero q]
    (hstart : start < m₀) (A : Fin m₀ → Fin n → ZMod q) {st : ExtractState n q}
    (hinv : StateInv m₀ start A st) :
    StateInv m₀ (start + 1) A (extractStep st start (A ⟨start, hstart⟩)) := by
  dsimp only [extractStep]
  split_ifs with hk1 hgood1 hk hgood2
  · set v := A ⟨start, hstart⟩
    let i0 : Fin n := ⟨st.k, by omega⟩
    let i1 : Fin n := ⟨st.k + 1, hk1⟩
    set w := v ᵥ* st.U.map (Int.castRingHom (ZMod q))
    set b := bezout2x2 (w i0).val (w i1).val
    set U1 := st.U * bezoutElemMat i0 i1 b
    set g := Nat.gcd (w i0).val (w i1).val
    have hne : i0 ≠ i1 := Fin.ne_of_lt (by simp [i0, i1])
    have hU1_det : U1.det = 1 := by
      rw [Matrix.det_mul, hinv.2.1, bezoutElemMat, det_elemMat2 hne, bezout2x2_det, one_mul]
    have hw1_k : (v ᵥ* U1.map (Int.castRingHom (ZMod q))) i0 = (g : ZMod q) := by
      rw [Matrix.map_mul, ← Matrix.vecMul_vecMul, bezoutElemMat, vecMul_elemMat2_fst hne]
      exact bezout2x2_action_zmod (w i0) (w i1)
    have hpres1 (r : Fin n → ZMod q)
        (hr : ∀ l : Fin n, st.k ≤ l.val → (r ᵥ* st.U.map (Int.castRingHom (ZMod q))) l = 0) :
        r ᵥ* U1.map (Int.castRingHom (ZMod q)) = r ᵥ* st.U.map (Int.castRingHom (ZMod q)) :=
      vecMul_mul_elemMat2_of_zero hne st.U b.1 b.2.1 b.2.2.1 b.2.2.2 r (hr i0 le_rfl)
        (hr i1 (by dsimp [i1]; omega))
    have hv := elimTailAux_v_spec st.k (by omega) g hgood1 v U1 hw1_k n le_rfl
    exact hinv.push_row hstart (by omega) _ (by rw [elimTailAux_det, hU1_det])
      (fun r hr ↦ (elimTailAux_preserves_lt st.k (by omega) _ v U1 r
        (fun l hl ↦ (congrFun (hpres1 r hr) l).trans (hr l hl)) n).trans (hpres1 r hr))
      (fun l hil ↦ hv.2 l hil l.isLt)
      (hv.1 ▸ (ZMod.isUnit_iff_coprime g q).mpr hgood1)
  · exact hinv.mono_start
  · refine hinv.push_row hstart hk st.U hinv.2.1 (fun _ _ ↦ rfl) (fun l hil ↦ by omega) ?_
    rw [← ZMod.natCast_zmod_val ((A ⟨start, hstart⟩ ᵥ* st.U.map (Int.castRingHom (ZMod q))) _)]
    exact (ZMod.isUnit_iff_coprime _ q).mpr hgood2
  · exact hinv.mono_start
  · exact hinv.mono_start

private lemma extractFoldAux_preserves_inv {n q m₀ : ℕ} [NeZero q] :
    ∀ (m start : ℕ) (hsm : start + m ≤ m₀) (A : Fin m₀ → Fin n → ZMod q) (st : ExtractState n q),
      StateInv m₀ start A st →
      StateInv m₀ (start + m) A
        (extractFoldAux n q start m (fun i ↦ A ⟨start + i.val, by omega⟩) st)
  | 0, _, _, _, _, hinv => by simpa [extractFoldAux] using hinv
  | m + 1, start, hsm, A, st, hinv => by
      have h2 := extractFoldAux_preserves_inv m (start + 1) (by omega) A _
        (extractStep_preserves_inv (by omega) A hinv)
      have heq_sub : (fun i : Fin m ↦ A ⟨start + 1 + i.val, by omega⟩) =
          fun i ↦ A ⟨start + i.succ.val, by omega⟩ :=
        funext fun i ↦ congrArg A (Fin.ext (by simp; omega))
      have heq_sum : start + 1 + m = start + (m + 1) := by omega
      rw [extractFoldAux, ← heq_sub, ← heq_sum]
      exact h2

private lemma extractFoldAux_preserves_inv_zero {n q m₀ : ℕ} [NeZero q]
    (A : Fin m₀ → Fin n → ZMod q) :
    StateInv m₀ m₀ A (extractFoldAux n q 0 m₀ A (initExtractState n q)) := by
  have h0 : StateInv m₀ 0 A (initExtractState n q) :=
    ⟨Nat.zero_le n, Matrix.det_one, fun _ h ↦ absurd h (Nat.not_lt_zero _),
      fun _ _ _ h ↦ absurd h (Nat.not_lt_zero _), fun _ _ h ↦ absurd h (Nat.not_lt_zero _),
      fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  have hres := extractFoldAux_preserves_inv m₀ 0 (by omega) A (initExtractState n q) h0
  have hcongr := extractFoldAux_congr (n := n) (q := q) (start := 0) rfl A
    (fun i : Fin m₀ ↦ A ⟨0 + i.val, by omega⟩)
    (fun i ↦ congrArg A (Fin.ext (by simp))) (initExtractState n q)
  rw [← hcongr] at hres
  simpa only [Nat.zero_add] using hres

/-- Deterministic greedy extraction of an invertible `n × n` submatrix of rows of `A`
([BrakerskiLangloisPeikertRegevStehle2013], Claim 2.13, p. 8). Returns an injective row
selector `Fin n → Fin m₀` when `k = n` is reached, and `none` otherwise. -/
public def extractInvertibleSubmatrix (m₀ n q : ℕ) (A : Fin m₀ → Fin n → ZMod q) :
    Option (Fin n → Fin m₀) :=
  let st := extractFoldAux n q 0 m₀ A (initExtractState n q)
  if _hk : st.k = n then
    if hidx : ∀ i : Fin n, st.rowIdx i < m₀ then some (fun i ↦ ⟨st.rowIdx i, hidx i⟩)
    else none
  else none

private lemma extractInvertibleSubmatrix_ne_none_iff {m₀ n q : ℕ} [NeZero q]
    (A : Fin m₀ → Fin n → ZMod q) :
    extractInvertibleSubmatrix m₀ n q A ≠ none ↔
      (extractFoldAux n q 0 m₀ A (initExtractState n q)).k = n := by
  obtain ⟨_, _, hrows, _, _, _⟩ := extractFoldAux_preserves_inv_zero A
  dsimp only [extractInvertibleSubmatrix]
  split_ifs with hk hidx
  · simp [hk]
  · exact absurd (fun i ↦ (hrows i (by omega)).1) hidx
  · simp [hk]

/-- If `extractInvertibleSubmatrix m₀ n q A = some idx`, then `idx` is strictly monotone (hence
injective) and `Matrix.of (fun i ↦ A (idx i))` has unit determinant over `ZMod q`. -/
public theorem isUnit_det_of_extractInvertibleSubmatrix {m₀ n q : ℕ} [NeZero q]
    (A : Fin m₀ → Fin n → ZMod q) {idx : Fin n → Fin m₀}
    (hsome : extractInvertibleSubmatrix m₀ n q A = some idx) :
    StrictMono idx ∧ Function.Injective idx ∧
      IsUnit (Matrix.of (fun i ↦ A (idx i))).det := by
  obtain ⟨_, hdet, hrows, hmono, htri, hdiag⟩ := extractFoldAux_preserves_inv_zero A
  set st := extractFoldAux n q 0 m₀ A (initExtractState n q)
  have hk_eq : st.k = n := (extractInvertibleSubmatrix_ne_none_iff A).mp (by simp [hsome])
  have hidx_eq (i : Fin n) : (idx i : ℕ) = st.rowIdx i := by
    obtain ⟨_, _, hfun⟩ : st.k = n ∧ ∃ h : ∀ i, st.rowIdx i < m₀,
        (fun i ↦ ⟨st.rowIdx i, h i⟩) = idx := by simpa [extractInvertibleSubmatrix] using hsome
    exact congrArg Fin.val (congrFun hfun.symm i)
  have hstrict : StrictMono idx := fun i j hij ↦ by
    change (idx i : ℕ) < (idx j : ℕ)
    rw [hidx_eq i, hidx_eq j]
    exact hmono i j hij (by omega)
  have hrows_match : st.rows = Matrix.of (fun i ↦ A (idx i)) := by
    ext i j
    obtain ⟨hi, _, hrow⟩ := hrows i (by omega)
    rw [congrFun hrow j, show (⟨st.rowIdx i, hi⟩ : Fin m₀) = idx i from Fin.ext (hidx_eq i).symm]
    rfl
  let Umod := st.U.map (Int.castRingHom (ZMod q))
  have hT_det : (st.rows * Umod).det = ∏ i : Fin n, (st.rows * Umod) i i := by
    rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular]
    · simp [Matrix.transpose_apply]
    · intro i j hij
      exact htri j i (by omega) hij
  have hUmod_det : Umod.det = 1 := by
    have h := (Int.castRingHom (ZMod q)).map_det st.U
    change (Int.castRingHom (ZMod q)) st.U.det = Umod.det at h
    rw [← h, hdet, map_one]
  refine ⟨hstrict, hstrict.injective, ?_⟩
  rw [← hrows_match, ← mul_one st.rows.det, ← hUmod_det, ← Matrix.det_mul, hT_det]
  exact IsUnit.prod_univ_iff.mpr fun i ↦ hdiag i (by omega)

end GreedyAlgorithm

section UniformCounting

private instance primeFactorPow_neZero {q : ℕ} (p : q.primeFactors) :
    NeZero (p.val ^ q.factorization p.val) :=
  ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.property).ne_zero⟩

private lemma dvd_zmodEquivPi_iff {q : ℕ} (hq : q ≠ 0) (x : ZMod q) (p : q.primeFactors) :
    p.val ∣ (ZMod.equivPi q hq x p).val ↔ p.val ∣ x.val := by
  have : NeZero q := ⟨hq⟩
  have hpm : p.val ∣ p.val ^ q.factorization p.val := dvd_pow_self _
    (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors p.property) hq
      (Nat.dvd_of_mem_primeFactors p.property)).ne'
  have heq : ZMod.equivPi q hq x p = ((x.val : ℕ) : ZMod (p.val ^ q.factorization p.val)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
    rfl
  rw [heq, ZMod.val_natCast, Nat.dvd_mod_iff hpm]

private lemma coprime_gcd_pair_iff_primeFactors {q : ℕ} (hq : q ≠ 0) (x y : ZMod q) :
    Nat.Coprime (Nat.gcd x.val y.val) q ↔
      ∀ p : q.primeFactors,
        ¬ (p.val ∣ (ZMod.equivPi q hq x p).val ∧ p.val ∣ (ZMod.equivPi q hq y p).val) := by
  simp_rw [dvd_zmodEquivPi_iff hq]
  constructor
  · intro hcop p ⟨hx, hy⟩
    exact (Nat.prime_of_mem_primeFactors p.property).not_dvd_one
      (hcop ▸ Nat.dvd_gcd (Nat.dvd_gcd hx hy) (Nat.dvd_of_mem_primeFactors p.property))
  · intro h
    by_contra hnot
    obtain ⟨p, hp, hpg, hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
    exact h ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpq, hq⟩⟩
      ⟨hpg.trans (Nat.gcd_dvd_left _ _), hpg.trans (Nat.gcd_dvd_right _ _)⟩

private lemma card_zmod_dvd (p m : ℕ) [NeZero m] (hp : 0 < p) (hm : p ∣ m) :
    (Finset.univ.filter fun u : ZMod m ↦ p ∣ u.val).card = m / p := by
  have heq : (Finset.univ.filter fun u : ZMod m ↦ p ∣ u.val) =
      (Finset.range (m / p)).image (fun t : ℕ ↦ ((p * t : ℕ) : ZMod m)) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hu
      refine ⟨u.val / p, Nat.div_lt_of_lt_mul ((Nat.mul_div_cancel' hm).symm ▸ u.val_lt), ?_⟩
      rw [Nat.mul_div_cancel' hu, ZMod.natCast_zmod_val]
    · rintro ⟨t, ht, rfl⟩
      rw [ZMod.val_cast_of_lt
        ((Nat.mul_lt_mul_of_pos_left ht hp).trans_eq (Nat.mul_div_cancel' hm))]
      exact dvd_mul_right p t
  rw [heq, Finset.card_image_of_injOn, Finset.card_range]
  intro t₁ h₁ t₂ h₂ h
  have hlt₁ : p * t₁ < m := (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp h₁) hp).trans_eq
    (Nat.mul_div_cancel' hm)
  have hlt₂ : p * t₂ < m := (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp h₂) hp).trans_eq
    (Nat.mul_div_cancel' hm)
  have hval : p * t₁ = p * t₂ := by
    have h' := congrArg ZMod.val h
    rwa [ZMod.val_cast_of_lt hlt₁, ZMod.val_cast_of_lt hlt₂] at h'
  exact Nat.eq_of_mul_eq_mul_left hp hval

private lemma prob_pair_not_both_dvd_factor (q : ℕ) [NeZero q] (p : q.primeFactors) :
    ((Finset.univ.filter fun ab : ZMod (p.val ^ q.factorization p.val) ×
        ZMod (p.val ^ q.factorization p.val) ↦
      ¬ (p.val ∣ ab.1.val ∧ p.val ∣ ab.2.val)).card : ℝ) /
      ((p.val ^ q.factorization p.val : ℕ) : ℝ) ^ 2 =
      1 - (p.val : ℝ)⁻¹ ^ 2 := by
  have hp_pr := Nat.prime_of_mem_primeFactors p.property
  set m := p.val ^ q.factorization p.val
  have hm_dvd : p.val ∣ m := dvd_pow_self _
    (hp_pr.factorization_pos_of_dvd (NeZero.ne q) (Nat.dvd_of_mem_primeFactors p.property)).ne'
  have hm_pos : 0 < m := pow_pos hp_pr.pos _
  have : NeZero m := ⟨hm_pos.ne'⟩
  have hcard : (Finset.univ.filter fun ab : ZMod m × ZMod m ↦
      ¬ (p.val ∣ ab.1.val ∧ p.val ∣ ab.2.val)).card = m * m - (m / p.val) * (m / p.val) := by
    rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      show Finset.univ.filter (fun ab : ZMod m × ZMod m ↦ p.val ∣ ab.1.val ∧ p.val ∣ ab.2.val) =
        (Finset.univ.filter fun u : ZMod m ↦ p.val ∣ u.val) ×ˢ
          (Finset.univ.filter fun v : ZMod m ↦ p.val ∣ v.val) by ext; simp,
      Finset.card_product, card_zmod_dvd p.val m hp_pr.pos hm_dvd]
    simp [ZMod.card]
  have hdiv : ((m / p.val : ℕ) : ℝ) = (m : ℝ) / p.val :=
    (eq_div_iff (by exact_mod_cast hp_pr.pos.ne')).mpr (by exact_mod_cast Nat.div_mul_cancel hm_dvd)
  rw [hcard, Nat.cast_sub (Nat.mul_le_mul (Nat.div_le_self _ _) (Nat.div_le_self _ _))]
  push_cast [hdiv]
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm_pos.ne'
  have hp_ne : (p.val : ℝ) ≠ 0 := by exact_mod_cast hp_pr.pos.ne'
  field_simp
  dsimp only [m]
  push_cast
  ring

/-- Exact density of pairs `(x, y) ∈ ZMod q × ZMod q` satisfying `gcd(x, y, q) = 1`. -/
public theorem prob_gcd_pair_coprime_eq (q : ℕ) [NeZero q] :
    ((Finset.univ.filter fun uv : ZMod q × ZMod q ↦
        Nat.Coprime (Nat.gcd uv.1.val uv.2.val) q).card : ℝ) / (q : ℝ) ^ 2 =
      ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹ ^ 2) := by
  classical
  have hq : q ≠ 0 := NeZero.ne q
  let e : (ZMod q × ZMod q) ≃ ∀ p : q.primeFactors,
      ZMod (p.val ^ q.factorization p.val) × ZMod (p.val ^ q.factorization p.val) :=
    (Equiv.prodCongr (ZMod.equivPi q hq).toEquiv (ZMod.equivPi q hq).toEquiv).trans
      (Equiv.arrowProdEquivProdArrow q.primeFactors _ _).symm
  have hcard : (Finset.univ.filter fun uv : ZMod q × ZMod q ↦
        Nat.Coprime (Nat.gcd uv.1.val uv.2.val) q).card =
      ∏ p : q.primeFactors, (Finset.univ.filter fun ab : ZMod (p.val ^ q.factorization p.val) ×
          ZMod (p.val ^ q.factorization p.val) ↦
        ¬ (p.val ∣ ab.1.val ∧ p.val ∣ ab.2.val)).card := by
    let e2 := Equiv.subtypePiEquivPi (p := fun (p : q.primeFactors)
        (ab : ZMod (p.val ^ q.factorization p.val) × ZMod (p.val ^ q.factorization p.val)) ↦
      ¬ (p.val ∣ ab.1.val ∧ p.val ∣ ab.2.val))
    rw [← Fintype.card_subtype,
      Fintype.card_congr ((Equiv.subtypeEquiv e (fun uv ↦
        coprime_gcd_pair_iff_primeFactors hq uv.1 uv.2)).trans e2),
      Fintype.card_pi]
    exact Finset.prod_congr rfl fun _ _ ↦ Fintype.card_subtype _
  have hq_prod :
      ∏ p : q.primeFactors, ((p.val ^ q.factorization p.val : ℕ) : ℝ) ^ 2 = (q : ℝ) ^ 2 := by
    rw [Finset.prod_coe_sort q.primeFactors (fun p ↦ ((p ^ q.factorization p : ℕ) : ℝ) ^ 2),
      Finset.prod_pow, ← Nat.cast_prod,
      show ∏ i ∈ q.primeFactors, i ^ q.factorization i = q from
        Nat.prod_factorization_pow_eq_self hq]
  rw [hcard, Nat.cast_prod, ← hq_prod, ← Finset.prod_div_distrib,
    Finset.prod_congr rfl fun p _ ↦ prob_pair_not_both_dvd_factor q p]
  exact Finset.prod_coe_sort q.primeFactors (fun p ↦ 1 - (p : ℝ)⁻¹ ^ 2)

/-- Universal `3 / 5` lower bound on `gcd(x, y, q) = 1` density (`3 / 5 < 6 / π²`). -/
public theorem three_fifths_le_prob_gcd_pair_coprime (q : ℕ) [NeZero q] :
    (3 / 5 : ℝ) ≤
      ((Finset.univ.filter fun uv : ZMod q × ZMod q ↦
        Nat.Coprime (Nat.gcd uv.1.val uv.2.val) q).card : ℝ) / (q : ℝ) ^ 2 := by
  rw [prob_gcd_pair_coprime_eq q]
  exact three_fifths_lt_six_div_pi_sq.le.trans (prod_primeFactors_one_sub_sq_inv_ge q)

private lemma prob_coprime_zmod_eq (q : ℕ) [NeZero q] :
    ((Finset.univ.filter fun x : ZMod q ↦ Nat.Coprime x.val q).card : ℝ) / (q : ℝ) =
      (Nat.totient q : ℝ) / q := by
  classical
  have hcard : (Finset.univ.filter fun x : ZMod q ↦ Nat.Coprime x.val q).card = Nat.totient q := by
    rw [← ZMod.card_units_eq_totient, ← Fintype.card_subtype]
    refine Fintype.card_congr ((Equiv.subtypeEquivRight fun x ↦ ?_).trans
      (Equiv.ofBijective (fun u : (ZMod q)ˣ ↦ (⟨u.val, u.isUnit⟩ : {x : ZMod q // IsUnit x}))
        ⟨fun _ _ h ↦ Units.ext (congrArg Subtype.val h), fun ⟨_, h⟩ ↦ ⟨h.unit, rfl⟩⟩).symm)
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
  rw [hcard]

private noncomputable def vecMulEquiv {n q : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) (hdet : U.det = 1) :
    (Fin n → ZMod q) ≃ (Fin n → ZMod q) :=
  let M := U.map (Int.castRingHom (ZMod q))
  have hM : IsUnit M.det := by
    have h := (Int.castRingHom (ZMod q)).map_det U
    change (Int.castRingHom (ZMod q)) U.det = M.det at h
    rw [← h, hdet, map_one]
    exact isUnit_one
  { toFun := fun v ↦ v ᵥ* M
    invFun := fun w ↦ w ᵥ* M⁻¹
    left_inv := fun v ↦ by dsimp only; rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hM]; simp
    right_inv := fun w ↦ by
      dsimp only
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hM]
      simp }

private def coordPairEquiv {n q : ℕ} (k₁ k₂ : Fin n) (hne : k₁ ≠ k₂) :
    (Fin n → ZMod q) ≃ (ZMod q × ZMod q) × ({j : Fin n // j ≠ k₁ ∧ j ≠ k₂} → ZMod q) where
  toFun v := ((v k₁, v k₂), fun j ↦ v j.val)
  invFun p j := if h1 : j = k₁ then p.1.1 else if h2 : j = k₂ then p.1.2 else p.2 ⟨j, h1, h2⟩
  left_inv v := funext fun j ↦ by dsimp only; split_ifs <;> subst_vars <;> rfl
  right_inv p := Prod.ext (Prod.ext (by simp) (by simp [hne.symm]))
    (funext fun j ↦ by simp [j.property.1, j.property.2])

private lemma card_filter_div_of_equiv_prod {α β γ : Type*} [Fintype α] [Fintype β] [Finite γ]
    [Nonempty γ] (e : α ≃ β × γ) (P : β → Prop) [DecidablePred P] :
    ((Finset.univ.filter fun a : α ↦ P (e a).1).card : ℝ) / (Fintype.card α : ℝ) =
      ((Finset.univ.filter P).card : ℝ) / (Fintype.card β : ℝ) := by
  classical
  have := Fintype.ofFinite γ
  have hnum : (Finset.univ.filter fun a : α ↦ P (e a).1).card =
      (Finset.univ.filter P).card * Fintype.card γ := by
    rw [← Fintype.card_subtype,
      Fintype.card_congr (Equiv.subtypeEquiv e (q := fun p : β × γ ↦ P p.1) fun _ ↦ Iff.rfl),
      Fintype.card_subtype, show Finset.univ.filter (fun p : β × γ ↦ P p.1) =
        Finset.univ.filter P ×ˢ Finset.univ by ext; simp,
      Finset.card_product, Finset.card_univ]
  rw [hnum, Fintype.card_congr e, Fintype.card_prod]
  push_cast
  exact mul_div_mul_right _ _ (by exact_mod_cast Fintype.card_ne_zero)

private lemma card_phase1_good_ge {n q : ℕ} [NeZero q] (st : ExtractState n q)
    (hk1 : st.k + 1 < n) (hdet : st.U.det = 1) :
    (3 / 5 : ℝ) ≤
      ((Finset.univ.filter fun v : Fin n → ZMod q ↦ phase1Good st hk1 v).card : ℝ) /
        (Fintype.card (Fin n → ZMod q) : ℝ) := by
  classical
  let e := (vecMulEquiv st.U hdet (q := q)).trans
    (coordPairEquiv ⟨st.k, by omega⟩ ⟨st.k + 1, hk1⟩ (Fin.ne_of_lt (by simp)))
  have h := card_filter_div_of_equiv_prod e fun ab ↦ Nat.Coprime (Nat.gcd ab.1.val ab.2.val) q
  rw [Fintype.card_prod, ZMod.card, Nat.cast_mul, ← sq] at h
  convert (three_fifths_le_prob_gcd_pair_coprime q).trans_eq h.symm <;> rfl

private lemma card_phase2_good_eq {n q : ℕ} [NeZero q] (st : ExtractState n q)
    (hk : st.k < n) (hdet : st.U.det = 1) :
    ((Finset.univ.filter fun v : Fin n → ZMod q ↦ phase2Good st hk v).card : ℝ) /
        (Fintype.card (Fin n → ZMod q) : ℝ) =
      (Nat.totient q : ℝ) / q := by
  classical
  let e := (vecMulEquiv st.U hdet (q := q)).trans
    (Equiv.piSplitAt ⟨st.k, hk⟩ fun _ ↦ ZMod q)
  have h := card_filter_div_of_equiv_prod e fun x ↦ Nat.Coprime x.val q
  rw [ZMod.card] at h
  have hfilt : (Finset.univ.filter fun v : Fin n → ZMod q ↦ phase2Good st hk v) =
      Finset.univ.filter fun a ↦ (e a).1.val.Coprime q := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  rw [hfilt, h, prob_coprime_zmod_eq]

end UniformCounting

section AdaptiveChernoff

private def phase1StepInd {n q : ℕ} (st : ExtractState n q) (v : Fin n → ZMod q) : ℕ :=
  if hk1 : st.k + 1 < n then if phase1Good st hk1 v then 1 else 0 else 1

private def countPhase1 (n q start : ℕ) :
    ∀ m, (Fin m → Fin n → ZMod q) → ExtractState n q → ℕ
  | 0, _, _ => 0
  | m + 1, A, st => phase1StepInd st (A 0) +
      countPhase1 n q (start + 1) m (fun i ↦ A i.succ) (extractStep st start (A 0))

private lemma countPhase1_eq_diff_of_lt {n q : ℕ} :
    ∀ (m start : ℕ) (A : Fin m → Fin n → ZMod q) (st : ExtractState n q),
      (extractFoldAux n q start m A st).k + 1 < n →
      countPhase1 n q start m A st = (extractFoldAux n q start m A st).k - st.k
  | 0, _, _, _, _ => by simp [countPhase1, extractFoldAux]
  | m + 1, start, A, st, hfin => by
      have hk_tail :
          (extractStep st start (A 0)).k ≤ (extractFoldAux n q start (m + 1) A st).k :=
        extractFoldAux_k_mono m _ _
      have hlt_st : st.k + 1 < n := by have := extractStep_k_mono st start (A 0); omega
      have hih := countPhase1_eq_diff_of_lt m (start + 1) (fun i ↦ A i.succ)
        (extractStep st start (A 0)) hfin
      change phase1StepInd st (A 0) + _ = _
      rw [hih]
      change _ = (extractFoldAux n q (start + 1) m (fun i ↦ A i.succ)
        (extractStep st start (A 0))).k - st.k
      change (extractStep st start (A 0)).k ≤ (extractFoldAux n q (start + 1) m (fun i ↦ A i.succ)
        (extractStep st start (A 0))).k at hk_tail
      by_cases hgood : phase1Good st hlt_st (A 0)
      · have hs : (extractStep st start (A 0)).k = st.k + 1 := by
          dsimp only [extractStep]
          simp only [hlt_st, ↓reduceDIte]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hgood h]
        have hi : phase1StepInd st (A 0) = 1 := by
          dsimp only [phase1StepInd]
          simp only [hlt_st, ↓reduceDIte]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hgood h]
        omega
      · have hs : (extractStep st start (A 0)).k = st.k := by
          dsimp only [extractStep]
          simp [hlt_st, hgood]
        have hi : phase1StepInd st (A 0) = 0 := by
          dsimp only [phase1StepInd]
          simp [hlt_st, hgood]
        omega

private lemma phase1_one_step_exp_le {n q : ℕ} [NeZero q] (st : ExtractState n q)
    (hdet : st.U.det = 1) :
    (∑ v : Fin n → ZMod q, Real.exp (-(phase1StepInd st v : ℝ))) /
        (Fintype.card (Fin n → ZMod q) : ℝ) ≤
      5 / 8 := by
  have hexp1 : Real.exp (-1) ≤ 3 / 8 := by
    rw [Real.exp_neg]
    exact (inv_le_iff_one_le_mul₀ (Real.exp_pos 1)).mpr (by linarith [Real.exp_one_gt_d9])
  have hden : (0 : ℝ) < Fintype.card (Fin n → ZMod q) := by exact_mod_cast Fintype.card_pos
  by_cases hk1 : st.k + 1 < n
  · set g := Finset.univ.filter fun v : Fin n → ZMod q ↦ phase1Good st hk1 v
    have hsum : (∑ v : Fin n → ZMod q, Real.exp (-(phase1StepInd st v : ℝ))) =
        (g.card : ℝ) * Real.exp (-1) +
          ((Finset.univ.filter fun v : Fin n → ZMod q ↦ ¬ phase1Good st hk1 v).card : ℝ) := by
      have hite : ∀ v : Fin n → ZMod q, Real.exp (-(phase1StepInd st v : ℝ)) =
          if phase1Good st hk1 v then Real.exp (-1) else 1 := fun v ↦ by
        simp only [phase1StepInd, hk1, ↓reduceDIte]
        split_ifs <;> simp
      simp_rw [hite, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, g]
    have htot : (g.card : ℝ) +
        ((Finset.univ.filter fun v : Fin n → ZMod q ↦ ¬ phase1Good st hk1 v).card : ℝ) =
        (Fintype.card (Fin n → ZMod q) : ℝ) := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (fun v ↦ phase1Good st hk1 v)
    have hpg : (3 / 5 : ℝ) * Fintype.card (Fin n → ZMod q) ≤ g.card :=
      (le_div_iff₀ hden).mp (card_phase1_good_ge st hk1 hdet)
    rw [div_le_iff₀ hden]
    nlinarith
  · have hsum : (∑ v : Fin n → ZMod q, Real.exp (-(phase1StepInd st v : ℝ))) =
        (Fintype.card (Fin n → ZMod q) : ℝ) * Real.exp (-1) := by
      simp [phase1StepInd, hk1]
    rw [hsum, mul_div_cancel_left₀ _ hden.ne']
    linarith

private lemma phase1_exp_moment_le {n q : ℕ} [NeZero q] :
    ∀ (m start : ℕ) (st : ExtractState n q), st.U.det = 1 →
      (∑ A : Fin m → Fin n → ZMod q, Real.exp (-(countPhase1 n q start m A st : ℝ))) /
          (Fintype.card (Fin n → ZMod q) : ℝ) ^ m ≤
        (5 / 8 : ℝ) ^ m
  | 0, _, _, _ => by simp [countPhase1]
  | m + 1, start, st, hdet => by
      let V := Fin n → ZMod q
      have hcard : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
      have hsum :
          ∑ A : Fin (m + 1) → V, Real.exp (-(countPhase1 n q start (m + 1) A st : ℝ)) =
            ∑ v₀ : V, Real.exp (-(phase1StepInd st v₀ : ℝ)) *
              ∑ As : Fin m → V,
                Real.exp (-(countPhase1 n q (start + 1) m As (extractStep st start v₀) : ℝ)) := by
        rw [← (Fin.consEquiv fun _ ↦ V).sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun v₀ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun As _ ↦ ?_
        simp [countPhase1, Real.exp_add, mul_comm]
      rw [hsum, pow_succ, ← div_div, div_le_iff₀ hcard]
      calc (∑ v₀ : V, Real.exp (-(phase1StepInd st v₀ : ℝ)) *
              ∑ As : Fin m → V,
                Real.exp (-(countPhase1 n q (start + 1) m As (extractStep st start v₀) : ℝ))) /
              (Fintype.card V : ℝ) ^ m
          ≤ (∑ v₀ : V, Real.exp (-(phase1StepInd st v₀ : ℝ)) *
              ((5 / 8 : ℝ) ^ m * (Fintype.card V : ℝ) ^ m)) / (Fintype.card V : ℝ) ^ m := by
            gcongr with v₀
            exact (div_le_iff₀ (pow_pos hcard m)).mp
              (phase1_exp_moment_le m (start + 1) _ (extractStep_det_one st start v₀ hdet))
        _ = (∑ v₀ : V, Real.exp (-(phase1StepInd st v₀ : ℝ))) * (5 / 8 : ℝ) ^ m := by
            rw [← Finset.sum_mul, ← mul_assoc, mul_div_cancel_right₀ _ (pow_pos hcard m).ne']
        _ ≤ (5 / 8 : ℝ) ^ (m + 1) * Fintype.card V := by
            have := (div_le_iff₀ hcard).mp (phase1_one_step_exp_le st hdet)
            rw [pow_succ']
            nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 8) m]

private lemma five_eighths_le_exp_neg_five_sixteenths :
    (5 / 8 : ℝ) ≤ Real.exp (-(5 / 16 : ℝ)) := by
  have hexp5 : Real.exp 5 ≤ (8 / 5 : ℝ) ^ 16 := by
    rw [show (5 : ℝ) = (5 : ℕ) * (1 : ℝ) by ring, Real.exp_natCast_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le
      (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 2.72) 5).trans (by norm_num)
  have hmul : (5 / 8 : ℝ) * Real.exp (5 / 16) ≤ 1 := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 16 ≠ 0) zero_le_one ?_
    rw [mul_pow, ← Real.exp_natCast_mul, show (16 : ℕ) * (5 / 16 : ℝ) = 5 by norm_num, one_pow]
    nlinarith
  rwa [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]

private lemma phase1_fail_prob_le {n q m₁ : ℕ} [NeZero q] {t₁ : ℝ} (ht₁ : 4 ≤ t₁)
    (hm₁ : t₁ * n ≤ m₁) :
    ((Finset.univ.filter fun A : Fin m₁ → Fin n → ZMod q ↦
        (extractFoldAux n q 0 m₁ A (initExtractState n q)).k + 1 < n).card : ℝ) /
      (Fintype.card (Fin n → ZMod q) : ℝ) ^ m₁ ≤ Real.exp (-t₁ * n / 16) := by
  let V := Fin n → ZMod q
  let B := Finset.univ.filter fun A : Fin m₁ → V ↦
    (extractFoldAux n q 0 m₁ A (initExtractState n q)).k + 1 < n
  have hcard : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hmarkov : (B.card : ℝ) * Real.exp (-(n : ℝ)) ≤
      (5 / 8 : ℝ) ^ m₁ * (Fintype.card V : ℝ) ^ m₁ := by
    calc (B.card : ℝ) * Real.exp (-(n : ℝ))
        = ∑ _A ∈ B, Real.exp (-(n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ A ∈ B, Real.exp (-(countPhase1 n q 0 m₁ A (initExtractState n q) : ℝ)) :=
          Finset.sum_le_sum fun A hA ↦ by
            have hk := (Finset.mem_filter.mp hA).2
            rw [countPhase1_eq_diff_of_lt m₁ 0 A _ hk]
            simp only [show (initExtractState n q).k = 0 from rfl, Nat.sub_zero]
            exact Real.exp_le_exp.mpr (by cast_linarith)
      _ ≤ ∑ A : Fin m₁ → V, Real.exp (-(countPhase1 n q 0 m₁ A (initExtractState n q) : ℝ)) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ (Real.exp_pos _).le
      _ ≤ (5 / 8 : ℝ) ^ m₁ * (Fintype.card V : ℝ) ^ m₁ :=
          (div_le_iff₀ (pow_pos hcard m₁)).mp
            (phase1_exp_moment_le m₁ 0 (initExtractState n q) Matrix.det_one)
  have hexp : (5 / 8 : ℝ) ^ m₁ * Real.exp n ≤ Real.exp (-t₁ * n / 16) := by
    calc (5 / 8 : ℝ) ^ m₁ * Real.exp n
        ≤ Real.exp (-(5 / 16 : ℝ)) ^ m₁ * Real.exp n := by
          gcongr; exact five_eighths_le_exp_neg_five_sixteenths
      _ = Real.exp (-(5 / 16 : ℝ) * m₁ + n) := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add]
          ring_nf
      _ ≤ Real.exp (-t₁ * n / 16) := Real.exp_le_exp.mpr (by nlinarith)
  rw [div_le_iff₀ (pow_pos hcard m₁)]
  have := mul_le_mul_of_nonneg_right hmarkov (Real.exp_pos n).le
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
  nlinarith [pow_pos hcard m₁]

private lemma phase2_fail_prob_ind {n q : ℕ} [NeZero q] :
    ∀ (m start : ℕ) (st : ExtractState n q), st.U.det = 1 → n ≤ st.k + 1 →
      ((Finset.univ.filter fun A : Fin m → Fin n → ZMod q ↦
          (extractFoldAux n q start m A st).k < n).card : ℝ) /
        (Fintype.card (Fin n → ZMod q) : ℝ) ^ m ≤
        (1 - (Nat.totient q : ℝ) / q) ^ m
  | 0, _, st, _, _ => by by_cases hkn : st.k < n <;> simp [extractFoldAux, hkn]
  | m + 1, start, st, hdet, hk => by
      let V := Fin n → ZMod q
      have hcard : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
      have hq_nn : 0 ≤ 1 - (Nat.totient q : ℝ) / q := by
        rw [sub_nonneg, div_le_one (by exact_mod_cast NeZero.pos q)]
        exact_mod_cast Nat.totient_le q
      by_cases hfull : n ≤ st.k
      · have h0 : Finset.univ.filter (fun A : Fin (m + 1) → V ↦
            (extractFoldAux n q start (m + 1) A st).k < n) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun A _ ↦
            not_lt.mpr (hfull.trans (extractFoldAux_k_mono _ A st))
        rw [h0, Finset.card_empty, Nat.cast_zero, zero_div]
        exact pow_nonneg hq_nn _
      have hkn : st.k < n := by omega
      have hnot1 : ¬ st.k + 1 < n := by omega
      have hsplit : ((Finset.univ.filter fun A : Fin (m + 1) → V ↦
            (extractFoldAux n q start (m + 1) A st).k < n).card : ℝ) =
          ∑ v₀ ∈ Finset.univ.filter (fun v : V ↦ ¬ phase2Good st hkn v),
            ((Finset.univ.filter fun As : Fin m → V ↦
              (extractFoldAux n q (start + 1) m As st).k < n).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum, ← (Fin.consEquiv fun _ ↦ V).sum_comp,
          Fintype.sum_prod_type]
        trans ∑ v₀ : V, ((Finset.univ.filter fun As : Fin m → V ↦
            (extractFoldAux n q (start + 1) m As (extractStep st start v₀)).k < n).card : ℝ)
        · refine Finset.sum_congr rfl fun v₀ _ ↦ ?_
          rw [Finset.card_filter, Nat.cast_sum]
          exact Finset.sum_congr rfl fun As _ ↦ by simp [extractFoldAux]
        rw [← Finset.sum_subset (Finset.filter_subset (fun v : V ↦ ¬ phase2Good st hkn v) _)]
        · refine Finset.sum_congr rfl fun v₀ hv₀ ↦ ?_
          rw [show extractStep st start v₀ = st by
            simp [extractStep, hnot1, hkn, (Finset.mem_filter.mp hv₀).2]]
        · intro v₀ _ hv₀
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hv₀
          rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro As _
          have hs : (extractStep st start v₀).k = n := by
            simp only [extractStep, hnot1, ↓reduceDIte, hkn]
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hv₀ h]
            dsimp only
            omega
          exact not_lt.mpr (hs.ge.trans (extractFoldAux_k_mono m As _))
      have hbad : ((Finset.univ.filter fun v : V ↦ ¬ phase2Good st hkn v).card : ℝ) /
          (Fintype.card V : ℝ) = 1 - (Nat.totient q : ℝ) / q := by
        rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Nat.cast_sub (Finset.card_le_univ _), sub_div, div_self hcard.ne',
          card_phase2_good_eq st hkn hdet]
      rw [hsplit, Finset.sum_const, nsmul_eq_mul, pow_succ', mul_div_mul_comm, hbad, pow_succ']
      exact mul_le_mul_of_nonneg_left (phase2_fail_prob_ind m (start + 1) st hdet hk) hq_nn

private def finSplitEquiv {α : Type*} (a b : ℕ) :
    (Fin (a + b) → α) ≃ (Fin a → α) × (Fin b → α) where
  toFun f := (fun i ↦ f (Fin.castAdd b i), fun j ↦ f (Fin.natAdd a j))
  invFun p := Fin.append p.1 p.2
  left_inv f := funext fun i ↦ Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i
  right_inv p := Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)

private lemma card_filter_prod_le {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] (P : α → β → Prop) [∀ a, DecidablePred (P a)]
    (A : Finset α) {b₁ b₂ : ℝ} (hb₂_nn : 0 ≤ b₂)
    (hb₁ : (A.card : ℝ) / (Fintype.card α : ℝ) ≤ b₁)
    (hb₂ : ∀ a ∉ A, ((Finset.univ.filter fun b : β ↦ P a b).card : ℝ) /
      (Fintype.card β : ℝ) ≤ b₂) :
    ((Finset.univ.filter fun p : α × β ↦ P p.1 p.2).card : ℝ) /
      ((Fintype.card α : ℝ) * (Fintype.card β : ℝ)) ≤ b₁ + b₂ := by
  classical
  have ha : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hb : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  have hsplit : ((Finset.univ.filter fun p : α × β ↦ P p.1 p.2).card : ℝ) =
      ∑ a : α, ((Finset.univ.filter fun b : β ↦ P a b).card : ℝ) := by
    rw [Finset.card_filter, Fintype.sum_prod_type, Nat.cast_sum]
    simp_rw [Finset.card_filter]
  rw [hsplit, ← Finset.sum_add_sum_compl A]
  have hs1 : ∑ a ∈ A, ((Finset.univ.filter fun b : β ↦ P a b).card : ℝ) ≤
      (A.card : ℝ) * Fintype.card β :=
    (Finset.sum_le_card_nsmul A _ _ fun a _ ↦ by exact_mod_cast Finset.card_le_univ _).trans_eq
      (nsmul_eq_mul _ _)
  have hs2 : ∑ a ∈ Aᶜ, ((Finset.univ.filter fun b : β ↦ P a b).card : ℝ) ≤
      (Fintype.card α : ℝ) * (b₂ * Fintype.card β) :=
    (Finset.sum_le_card_nsmul Aᶜ _ _ fun a hm ↦
      (div_le_iff₀ hb).mp (hb₂ a (Finset.mem_compl.mp hm))).trans <| by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _) (by positivity)
  calc _ ≤ ((A.card : ℝ) * Fintype.card β + Fintype.card α * (b₂ * Fintype.card β)) /
          (Fintype.card α * Fintype.card β) := by gcongr
    _ = (A.card : ℝ) / Fintype.card α + b₂ := by field_simp [ha.ne', hb.ne']
    _ ≤ b₁ + b₂ := by linarith

private lemma one_sub_totient_pow_le {q m₂ : ℕ} (hq : 25 ≤ q) {t₂ : ℝ}
    (hm₂ : t₂ * Real.log (Real.log q) ≤ m₂) :
    (1 - (Nat.totient q : ℝ) / q) ^ m₂ ≤ Real.exp (-t₂ / 4) := by
  have hbase_nn : 0 ≤ 1 - (Nat.totient q : ℝ) / q := by
    rw [sub_nonneg, div_le_one (by cast_linarith)]
    exact_mod_cast Nat.totient_le q
  have hll : 0 < Real.log (Real.log (q : ℝ)) :=
    Real.log_pos <| (Real.lt_log_iff_exp_lt (by cast_linarith)).mpr <|
      by linarith [Real.exp_one_lt_d9, (show (25 : ℝ) ≤ q by exact_mod_cast hq)]
  have hmul : t₂ / 4 ≤ ((Nat.totient q : ℝ) / q) * m₂ := by
    rcases le_or_gt 0 t₂ with ht₂ | ht₂
    · calc t₂ / 4 = 1 / (4 * Real.log (Real.log q)) * (t₂ * Real.log (Real.log q)) := by
            field_simp [hll.ne']
        _ ≤ ((Nat.totient q : ℝ) / q) * m₂ :=
          mul_le_mul (inv_four_log_log_le_totient_div hq) hm₂ (by positivity) (by positivity)
    · exact (by linarith : t₂ / 4 ≤ 0).trans (by positivity)
  calc (1 - (Nat.totient q : ℝ) / q) ^ m₂
      ≤ Real.exp (-((Nat.totient q : ℝ) / q)) ^ m₂ :=
        pow_le_pow_left₀ hbase_nn (by linarith [Real.add_one_le_exp (-((Nat.totient q : ℝ) / q))]) _
    _ = Real.exp (-(((Nat.totient q : ℝ) / q) * m₂)) := by
        rw [← Real.exp_natCast_mul]; ring_nf
    _ ≤ Real.exp (-t₂ / 4) := Real.exp_le_exp.mpr (by linarith)

private def extractPrefixEquiv (n q m₁ m₂ m₀ : ℕ) (hm₀ : m₁ + m₂ ≤ m₀) :
    (Fin m₀ → Fin n → ZMod q) ≃
      ((Fin m₁ → Fin n → ZMod q) × (Fin m₂ → Fin n → ZMod q)) ×
        (Fin (m₀ - (m₁ + m₂)) → Fin n → ZMod q) :=
  ((Equiv.piCongrLeft' (fun _ ↦ Fin n → ZMod q) (finCongr (Nat.add_sub_of_le hm₀).symm)).trans
    (finSplitEquiv (m₁ + m₂) (m₀ - (m₁ + m₂)))).trans
    (Equiv.prodCongr (finSplitEquiv m₁ m₂) (Equiv.refl _))

private lemma extractFoldAux_prefix_lt_of_lt {n q m₁ m₂ m₀ : ℕ} (hm₀ : m₁ + m₂ ≤ m₀)
    (A : Fin m₀ → Fin n → ZMod q)
    (hA : (extractFoldAux n q 0 m₀ A (initExtractState n q)).k < n) :
    (extractFoldAux n q m₁ m₂ (extractPrefixEquiv n q m₁ m₂ m₀ hm₀ A).1.2
      (extractFoldAux n q 0 m₁ (extractPrefixEquiv n q m₁ m₂ m₀ hm₀ A).1.1
        (initExtractState n q))).k < n := by
  let eCast := Equiv.piCongrLeft' (fun _ ↦ Fin n → ZMod q) (finCongr (Nat.add_sub_of_le hm₀).symm)
  let eTot := extractPrefixEquiv n q m₁ m₂ m₀ hm₀
  have heq : eCast A = Fin.append (Fin.append (eTot A).1.1 (eTot A).1.2) (eTot A).2 := by
    have h1 := (finSplitEquiv (m₁ + m₂) (m₀ - (m₁ + m₂))).left_inv (eCast A)
    have h2 := (finSplitEquiv m₁ m₂).left_inv ((finSplitEquiv (m₁ + m₂) _) (eCast A)).1
    exact h1.symm.trans (congrArg (Fin.append · _) h2.symm)
  rw [extractFoldAux_congr (Nat.add_sub_of_le hm₀).symm A (eCast A)
      (fun i ↦ by simp [eCast, Equiv.piCongrLeft']) _,
    heq, extractFoldAux_append, zero_add, extractFoldAux_append, zero_add] at hA
  exact lt_of_le_of_lt (extractFoldAux_k_mono _ _ _) hA

/-- Adaptive failure bound for `extractInvertibleSubmatrix`
([BrakerskiLangloisPeikertRegevStehle2013], Claim 2.13, p. 8): for `q ≥ 25`, `t₁ ≥ 4`, and
`m₀ ≥ m₁ + m₂` with `m₁ ≥ t₁ n` and `m₂ ≥ t₂ ln ln q`, `extractInvertibleSubmatrix` returns `none`
with probability at most `exp (-t₁ n / 16) + exp (-t₂ / 4)`. -/
public theorem prob_extractInvertibleSubmatrix_fail_le {q n m₁ m₂ m₀ : ℕ} [NeZero q]
    (hq : 25 ≤ q) {t₁ t₂ : ℝ} (ht₁ : 4 ≤ t₁)
    (hm₁ : t₁ * n ≤ m₁) (hm₂ : t₂ * Real.log (Real.log q) ≤ m₂) (hm₀ : m₁ + m₂ ≤ m₀) :
    ((PMF.uniformOfFintype (Fin m₀ → Fin n → ZMod q)).toOuterMeasure
      {A | extractInvertibleSubmatrix m₀ n q A = none}).toReal ≤
      Real.exp (-t₁ * n / 16) + Real.exp (-t₂ / 4) := by
  classical
  let sBad : Set (Fin m₀ → Fin n → ZMod q) :=
    {A | (extractFoldAux n q 0 m₀ A (initExtractState n q)).k < n}
  have hnone : {A : Fin m₀ → Fin n → ZMod q | extractInvertibleSubmatrix m₀ n q A = none} =
      sBad := by
    ext A
    change extractInvertibleSubmatrix m₀ n q A = none ↔
      (extractFoldAux n q 0 m₀ A (initExtractState n q)).k < n
    have hk_le := (extractFoldAux_preserves_inv_zero A).1
    rw [← not_iff_not, not_lt, ← Ne.eq_def, extractInvertibleSubmatrix_ne_none_iff]
    omega
  rw [hnone, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  let eTot := extractPrefixEquiv n q m₁ m₂ m₀ hm₀
  let bad (A₁ : Fin m₁ → Fin n → ZMod q) (A₂ : Fin m₂ → Fin n → ZMod q) : Prop :=
    (extractFoldAux n q m₁ m₂ A₂ (extractFoldAux n q 0 m₁ A₁ (initExtractState n q))).k < n
  let P12 := Finset.univ.filter fun p : (Fin m₁ → Fin n → ZMod q) × (Fin m₂ → Fin n → ZMod q) ↦
    bad p.1 p.2
  have hcard_le : (Finset.univ.filter fun A : Fin m₀ → Fin n → ZMod q ↦ A ∈ sBad).card ≤
      P12.card * Fintype.card (Fin (m₀ - (m₁ + m₂)) → Fin n → ZMod q) := by
    rw [← Finset.card_univ, ← Finset.card_product]
    refine Finset.card_le_card_of_injOn eTot (fun A hA ↦ Finset.mem_coe.mpr <|
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        extractFoldAux_prefix_lt_of_lt hm₀ A (Finset.mem_filter.mp hA).2⟩, Finset.mem_univ _⟩)
      fun _ _ _ _ h ↦ eTot.injective h
  have hden : (Fintype.card (Fin m₀ → Fin n → ZMod q) : ℝ) =
      ((Fintype.card (Fin m₁ → Fin n → ZMod q) : ℝ) *
        (Fintype.card (Fin m₂ → Fin n → ZMod q) : ℝ)) *
      (Fintype.card (Fin (m₀ - (m₁ + m₂)) → Fin n → ZMod q) : ℝ) := by
    exact_mod_cast by rw [Fintype.card_congr eTot, Fintype.card_prod, Fintype.card_prod]
  have hred : ((Finset.univ.filter fun A : Fin m₀ → Fin n → ZMod q ↦ A ∈ sBad).card : ℝ) /
      (Fintype.card (Fin m₀ → Fin n → ZMod q) : ℝ) ≤
      (P12.card : ℝ) / ((Fintype.card (Fin m₁ → Fin n → ZMod q) : ℝ) *
        (Fintype.card (Fin m₂ → Fin n → ZMod q) : ℝ)) := by
    rw [hden, div_mul_eq_div_div, div_le_iff₀ (by exact_mod_cast Fintype.card_pos),
      ← mul_div_right_comm]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast hcard_le
  refine hred.trans ?_
  have hp1 : ((Finset.univ.filter fun A₁ : Fin m₁ → Fin n → ZMod q ↦
      (extractFoldAux n q 0 m₁ A₁ (initExtractState n q)).k + 1 < n).card : ℝ) /
      (Fintype.card (Fin m₁ → Fin n → ZMod q) : ℝ) ≤ Real.exp (-t₁ * n / 16) := by
    convert phase1_fail_prob_le (q := q) ht₁ hm₁ using 2
    simp [Fintype.card_pi]
  refine (card_filter_prod_le bad (Finset.univ.filter fun A₁ : Fin m₁ → Fin n → ZMod q ↦
      (extractFoldAux n q 0 m₁ A₁ (initExtractState n q)).k + 1 < n)
    (Real.exp_pos _).le hp1 fun A₁ hA₁ ↦ ?_)
  have hA₁' : ¬ (extractFoldAux n q 0 m₁ A₁ (initExtractState n q)).k + 1 < n :=
    fun h ↦ hA₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  rw [not_lt] at hA₁'
  refine le_trans ?_ (one_sub_totient_pow_le hq hm₂)
  convert phase2_fail_prob_ind m₂ m₁ _
    (extractFoldAux_det_one m₁ A₁ _ Matrix.det_one) hA₁' using 2
  simp [Fintype.card_pi]

end AdaptiveChernoff

end Cslib.Crypto.LWE.CompositeNormalForm
