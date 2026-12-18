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
* `Cslib.Crypto.LWE.CompositeNormalForm.prob_extractInvertibleSubmatrix_fail_le`: for `q ≥ 25`,
  `n ≥ 1`, `t₁ ≥ 4`, `t₂ ≥ 1`, and `m₀ ≥ m₁ + m₂` with `m₁ ≥ t₁ n` and `m₂ ≥ t₂ ln ln q`,
  failure probability is at most `exp (-t₁ n / 16) + exp (-t₂ / 4)`.

## References

* [BrakerskiLangloisPeikertRegevStehle2013], Claim 2.13 (pp. 8–9).
-/

public section

namespace Cslib.Crypto.LWE.CompositeNormalForm

open Matrix Cslib.Probability
open scoped BigOperators ENNReal

section UnimodularPrimitives

/-- Elementary `2 × 2` block transformation matrix embedded at coordinates `(i₀, i₁)`. -/
@[expose] def elemMat2 {n : ℕ} (i₀ i₁ : Fin n) (a b c d : ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j ↦
    if i = i₀ ∧ j = i₀ then a
    else if i = i₀ ∧ j = i₁ then b
    else if i = i₁ ∧ j = i₀ then c
    else if i = i₁ ∧ j = i₁ then d
    else if i = j then 1
    else 0

private lemma vecMul_elemMat2_fst {n : ℕ} {R : Type*} [CommRing R]
    {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁) (a b c d : ℤ) (r : Fin n → R) :
    (r ᵥ* (elemMat2 i₀ i₁ a b c d).map (Int.castRingHom R)) i₀ =
      r i₀ * (a : R) + r i₁ * (c : R) := by
  classical
  rw [Matrix.vecMul_apply_eq_sum]
  let S : Finset (Fin n) := {i₀, i₁}
  have hs : ∑ x ∈ Sᶜ, r x * ((elemMat2 i₀ i₁ a b c d).map (Int.castRingHom R)) x i₀ = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or, S] at hx
    simp [Matrix.map_apply, elemMat2, hx.1, hx.2]
  rw [← Finset.sum_add_sum_compl S, hs, add_zero, Finset.sum_pair hne]
  simp [Matrix.map_apply, elemMat2, hne, hne.symm]

private lemma vecMul_elemMat2_snd {n : ℕ} {R : Type*} [CommRing R]
    {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁) (a b c d : ℤ) (r : Fin n → R) :
    (r ᵥ* (elemMat2 i₀ i₁ a b c d).map (Int.castRingHom R)) i₁ =
      r i₀ * (b : R) + r i₁ * (d : R) := by
  classical
  rw [Matrix.vecMul_apply_eq_sum]
  let S : Finset (Fin n) := {i₀, i₁}
  have hs : ∑ x ∈ Sᶜ, r x * ((elemMat2 i₀ i₁ a b c d).map (Int.castRingHom R)) x i₁ = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or, S] at hx
    simp [Matrix.map_apply, elemMat2, hx.1, hx.2]
  rw [← Finset.sum_add_sum_compl S, hs, add_zero, Finset.sum_pair hne]
  simp [Matrix.map_apply, elemMat2, hne.symm]

private lemma vecMul_elemMat2_other {n : ℕ} {R : Type*} [CommRing R]
    {i₀ i₁ j : Fin n} (hj₀ : j ≠ i₀) (hj₁ : j ≠ i₁) (a b c d : ℤ) (r : Fin n → R) :
    (r ᵥ* (elemMat2 i₀ i₁ a b c d).map (Int.castRingHom R)) j = r j := by
  classical
  rw [Matrix.vecMul_apply_eq_sum, Finset.sum_eq_single j]
  · simp [Matrix.map_apply, elemMat2, hj₀, hj₁]
  · intro x _ hxj
    simp [Matrix.map_apply, elemMat2, hj₀, hj₁, hxj]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

private lemma prod_eq_mul_pair {n : ℕ} {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁) (f : Fin n → ℤ)
    (hf : ∀ i, i ≠ i₀ → i ≠ i₁ → f i = 1) : ∏ i : Fin n, f i = f i₀ * f i₁ := by
  classical
  let S : Finset (Fin n) := {i₀, i₁}
  have hc : ∏ i ∈ Sᶜ, f i = 1 := Finset.prod_eq_one fun i hi ↦ by
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or, S] at hi
    exact hf i hi.1 hi.2
  rw [← Finset.prod_mul_prod_compl S, hc, mul_one, Finset.prod_pair hne]

private lemma det_elemMat2_support {n : ℕ} {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁) (a b c d : ℤ)
    (σ : Equiv.Perm (Fin n)) (hmem : σ ∉ ({1, Equiv.swap i₀ i₁} : Finset (Equiv.Perm (Fin n)))) :
    ∏ i, elemMat2 i₀ i₁ a b c d (σ i) i = 0 := by
  let M := elemMat2 i₀ i₁ a b c d
  by_contra hprod
  have hcol : ∀ (i r : Fin n), i ≠ i₀ → i ≠ i₁ → M r i ≠ 0 → r = i := by
    intro i r hi0 hi1 hne0
    by_contra hri
    exact hne0 (by simp [M, elemMat2, hi0, hi1, hri])
  have hfix : ∀ i, i ≠ i₀ → i ≠ i₁ → σ i = i := fun i hi0 hi1 ↦
    hcol i (σ i) hi0 hi1 ((Finset.prod_ne_zero_iff.mp hprod) i (Finset.mem_univ i))
  have h0 : σ i₀ = i₀ ∨ σ i₀ = i₁ := by
    by_contra hnot
    rw [not_or] at hnot
    exact hnot.1 (σ.injective (hfix (σ i₀) hnot.1 hnot.2))
  have h1 : σ i₁ = i₀ ∨ σ i₁ = i₁ := by
    by_contra hnot
    rw [not_or] at hnot
    exact hnot.2 (σ.injective (hfix (σ i₁) hnot.1 hnot.2))
  apply hmem
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · exact False.elim (hne (σ.injective (h0.trans h1.symm)))
  · left; ext i
    by_cases hi0 : i = i₀
    · simp [hi0, h0]
    · by_cases hi1 : i = i₁
      · simp [hi1, h1]
      · simp [hfix i hi0 hi1]
  · right; ext i
    by_cases hi0 : i = i₀
    · simp [hi0, h0]
    · by_cases hi1 : i = i₁
      · simp [hi1, h1]
      · simp [hfix i hi0 hi1, Equiv.swap_apply_of_ne_of_ne hi0 hi1]
  · exact False.elim (hne (σ.injective (h0.trans h1.symm)))

private lemma det_elemMat2 {n : ℕ} {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁) (a b c d : ℤ) :
    (elemMat2 i₀ i₁ a b c d).det = a * d - b * c := by
  classical
  let M := elemMat2 i₀ i₁ a b c d
  rw [Matrix.det_apply]
  have hsum :
      (∑ σ ∈ ({1, Equiv.swap i₀ i₁} : Finset (Equiv.Perm (Fin n))),
          σ.sign • ∏ i, elemMat2 i₀ i₁ a b c d (σ i) i) =
        ∑ σ : Equiv.Perm (Fin n), σ.sign • ∏ i, elemMat2 i₀ i₁ a b c d (σ i) i :=
    Finset.sum_subset (Finset.subset_univ ({1, Equiv.swap i₀ i₁} : Finset _))
      (fun σ _ hmem ↦ by rw [det_elemMat2_support hne a b c d σ hmem, smul_zero])
  have hsw_ne : (1 : Equiv.Perm (Fin n)) ≠ Equiv.swap i₀ i₁ := fun h ↦ by
    have := Equiv.Perm.congr_fun h i₀
    simp [hne] at this
  rw [← hsum, Finset.sum_pair hsw_ne]
  have hp1 : ∏ i : Fin n, M ((1 : Equiv.Perm (Fin n)) i) i = a * d := by
    simp only [Equiv.Perm.one_apply]
    rw [prod_eq_mul_pair hne _ (fun i hi0 hi1 ↦ by simp [M, elemMat2, hi0, hi1])]
    simp [M, elemMat2, hne.symm]
  have hp2 : ∏ i : Fin n, M (Equiv.swap i₀ i₁ i) i = c * b := by
    rw [prod_eq_mul_pair hne _ (fun i hi0 hi1 ↦ by
      simp [M, elemMat2, Equiv.swap_apply_of_ne_of_ne hi0 hi1, hi0, hi1])]
    simp [M, elemMat2, hne.symm]
  change (1 : Equiv.Perm (Fin n)).sign • (∏ i : Fin n, M ((1 : Equiv.Perm (Fin n)) i) i) +
      (Equiv.swap i₀ i₁).sign • (∏ i : Fin n, M (Equiv.swap i₀ i₁ i) i) = a * d - b * c
  rw [hp1, hp2, Equiv.Perm.sign_one, Equiv.Perm.sign_swap hne]
  simp only [Units.smul_def, Units.val_one, Units.val_neg, one_smul, neg_smul]
  ring

/-- Bézout `2 × 2` reduction matrix parameters `(a, b, c, d)` mapping `(x, y)` to `(gcd x y, 0)`
with determinant `1`. -/
@[expose] def bezout2x2 (x y : ℕ) : ℤ × ℤ × ℤ × ℤ :=
  let g := Nat.gcd x y
  if g = 0 then (1, 0, 0, 1)
  else (Nat.gcdA x y, -((y / g : ℕ) : ℤ), Nat.gcdB x y, ((x / g : ℕ) : ℤ))

private lemma bezout2x2_det (x y : ℕ) :
    let t := bezout2x2 x y
    t.1 * t.2.2.2 - t.2.1 * t.2.2.1 = 1 := by
  dsimp only [bezout2x2]
  by_cases hg : Nat.gcd x y = 0
  · simp [hg]
  simp only [hg, ↓reduceIte]
  set g := Nat.gcd x y
  have hg_pos : (0 : ℤ) < g := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hg)
  have hx : ((x / g : ℕ) : ℤ) * g = x := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left x y)
  have hy : ((y / g : ℕ) : ℤ) * g = y := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right x y)
  have hmul :
      (Nat.gcdA x y * ((x / g : ℕ) : ℤ) - -((y / g : ℕ) : ℤ) * Nat.gcdB x y) * (g : ℤ) =
        1 * (g : ℤ) := by
    calc
      (Nat.gcdA x y * ((x / g : ℕ) : ℤ) - -((y / g : ℕ) : ℤ) * Nat.gcdB x y) * (g : ℤ)
          = Nat.gcdA x y * (((x / g : ℕ) : ℤ) * g) +
              Nat.gcdB x y * (((y / g : ℕ) : ℤ) * g) := by ring
      _ = (x : ℤ) * Nat.gcdA x y + (y : ℤ) * Nat.gcdB x y := by rw [hx, hy]; ring
      _ = (g : ℤ) := (Nat.gcd_eq_gcd_ab x y).symm
      _ = 1 * g := by ring
  exact mul_right_cancel₀ hg_pos.ne' hmul

private lemma bezout2x2_action_zmod {q : ℕ} [NeZero q] (x y : ZMod q) :
    let t := bezout2x2 x.val y.val
    x * (t.1 : ZMod q) + y * (t.2.2.1 : ZMod q) = ((Nat.gcd x.val y.val : ℕ) : ZMod q) ∧
      x * (t.2.1 : ZMod q) + y * (t.2.2.2 : ZMod q) = 0 := by
  dsimp only [bezout2x2]
  by_cases hg : Nat.gcd x.val y.val = 0
  · obtain ⟨hx0, hy0⟩ := Nat.gcd_eq_zero_iff.mp hg
    have hx : x = 0 := by rw [← ZMod.natCast_zmod_val x, hx0, Nat.cast_zero]
    have hy : y = 0 := by rw [← ZMod.natCast_zmod_val y, hy0, Nat.cast_zero]
    simp [hx, hy]
  simp only [hg, ↓reduceIte]
  set g := Nat.gcd x.val y.val
  have hx : ((x.val / g : ℕ) : ℤ) * g = x.val := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left x.val y.val)
  have hy : ((y.val / g : ℕ) : ℤ) * g = y.val := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right x.val y.val)
  constructor
  · have hbez : ((g : ℕ) : ZMod q) =
        ((x.val : ℕ) : ZMod q) * (Nat.gcdA x.val y.val : ZMod q) +
          ((y.val : ℕ) : ZMod q) * (Nat.gcdB x.val y.val : ZMod q) := by
      have h := congrArg (Int.castRingHom (ZMod q)) (Nat.gcd_eq_gcd_ab x.val y.val)
      simpa only [eq_intCast, Int.cast_natCast, Int.cast_add, Int.cast_mul] using h
    rw [hbez, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  · have hx' : (((x.val / g : ℕ) : ZMod q) * (g : ZMod q)) = x := by
      have h := congrArg (Int.castRingHom (ZMod q)) hx
      simp only [eq_intCast, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val] at h
      exact h
    have hy' : (((y.val / g : ℕ) : ZMod q) * (g : ZMod q)) = y := by
      have h := congrArg (Int.castRingHom (ZMod q)) hy
      simp only [eq_intCast, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val] at h
      exact h
    have h1 : x * ((-((y.val / g : ℕ) : ℤ) : ℤ) : ZMod q) =
        (((x.val / g : ℕ) : ZMod q) * (g : ZMod q)) * (-((y.val / g : ℕ) : ZMod q)) := by
      rw [hx', Int.cast_neg, Int.cast_natCast]
    have h2 : y * (((x.val / g : ℕ) : ℤ) : ZMod q) =
        (((y.val / g : ℕ) : ZMod q) * (g : ZMod q)) * ((x.val / g : ℕ) : ZMod q) := by
      rw [hy', Int.cast_natCast]
    rw [h1, h2]
    ring

end UnimodularPrimitives

section GreedyAlgorithm

/-- State of the greedy unimodular submatrix extraction algorithm on `n`-dimensional vectors
modulo `q`. -/
structure ExtractState (n q : ℕ) where
  /-- Number of invertible pivot rows extracted so far (`0 ≤ k ≤ n`). -/
  k : ℕ
  /-- Row indices into the original stream (`0 .. k - 1` populated). -/
  rowIdx : Fin n → ℕ
  /-- Selected original rows (`0 .. k - 1` populated). -/
  rows : Matrix (Fin n) (Fin n) (ZMod q)
  /-- Integer unimodular column-transformation matrix (`det U = 1`). -/
  U : Matrix (Fin n) (Fin n) ℤ

/-- Initial state of `extractStep` with `k = 0` and `U = 1`. -/
@[expose] def initExtractState (n q : ℕ) : ExtractState n q :=
  ⟨0, fun _ ↦ 0, 0, 1⟩

private def elimTailStep {n q : ℕ} (k : ℕ) (hk : k < n) (g_inv : ZMod q)
    (v : Fin n → ZMod q) (j : Fin n) (U : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin n) (Fin n) ℤ :=
  if k < j.val then
    let w := v ᵥ* U.map (Int.castRingHom (ZMod q))
    let c : ℤ := -((w j * g_inv).val : ℤ)
    U * elemMat2 ⟨k, hk⟩ j 1 c 0 1
  else U

private def elimTailAux {n q : ℕ} (k : ℕ) (hk : k < n) (g_inv : ZMod q)
    (v : Fin n → ZMod q) (U : Matrix (Fin n) (Fin n) ℤ) : ℕ → Matrix (Fin n) (Fin n) ℤ
  | 0 => U
  | m + 1 =>
      let U' := elimTailAux k hk g_inv v U m
      if hm : m < n then elimTailStep k hk g_inv v ⟨m, hm⟩ U' else U'

/-- Phase-1 success predicate: `gcd(w_k, w_{k+1}, q) = 1` where `w = v ᵥ* U`. -/
abbrev phase1Good {n q : ℕ} (st : ExtractState n q) (hk1 : st.k + 1 < n)
    (v : Fin n → ZMod q) : Prop :=
  let w := v ᵥ* st.U.map (Int.castRingHom (ZMod q))
  Nat.Coprime (Nat.gcd (w ⟨st.k, by omega⟩).val (w ⟨st.k + 1, hk1⟩).val) q

/-- Phase-2 success predicate: `gcd(w_k, q) = 1` where `w = v ᵥ* U` and `k = n - 1`. -/
abbrev phase2Good {n q : ℕ} (st : ExtractState n q) (hk : st.k < n)
    (v : Fin n → ZMod q) : Prop :=
  let w := v ᵥ* st.U.map (Int.castRingHom (ZMod q))
  Nat.Coprime (w ⟨st.k, hk⟩).val q

private def bezoutElemMat {n : ℕ} (i0 i1 : Fin n) :
    ℤ × ℤ × ℤ × ℤ → Matrix (Fin n) (Fin n) ℤ
  | (a, b, c, d) => elemMat2 i0 i1 a b c d

/-- Single greedy step consuming stream entry `(idx, v)`. -/
def extractStep {n q : ℕ} (st : ExtractState n q) (idx : ℕ)
    (v : Fin n → ZMod q) : ExtractState n q :=
  if hk1 : st.k + 1 < n then
    if phase1Good st hk1 v then
      let w := v ᵥ* st.U.map (Int.castRingHom (ZMod q))
      let i0 : Fin n := ⟨st.k, by omega⟩
      let i1 : Fin n := ⟨st.k + 1, hk1⟩
      let x := (w i0).val
      let y := (w i1).val
      let U1 := st.U * bezoutElemMat i0 i1 (bezout2x2 x y)
      let g := Nat.gcd x y
      let U2 := elimTailAux st.k (by omega) ((g : ZMod q)⁻¹) v U1 n
      { k := st.k + 1
        rowIdx := Function.update st.rowIdx i0 idx
        rows := Function.update st.rows i0 v
        U := U2 }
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

/-- Structural fold of `extractStep` over `m` vectors starting at stream index `start`. -/
def extractFoldAux (n q start : ℕ) :
    ∀ m, (Fin m → Fin n → ZMod q) → ExtractState n q → ExtractState n q
  | 0, _, st => st
  | m + 1, A, st => extractFoldAux n q (start + 1) m (fun i ↦ A i.succ) (extractStep st start (A 0))

private lemma elimTailStep_det {n q : ℕ} (k : ℕ) (hk : k < n) (g_inv : ZMod q)
    (v : Fin n → ZMod q) (j : Fin n) (U : Matrix (Fin n) (Fin n) ℤ) :
    (elimTailStep k hk g_inv v j U).det = U.det := by
  dsimp only [elimTailStep]
  split_ifs with hkj
  · have hne : (⟨k, hk⟩ : Fin n) ≠ j := Fin.ne_of_lt hkj
    rw [Matrix.det_mul, det_elemMat2 hne, mul_one, mul_zero, sub_zero, mul_one]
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

private lemma extractStep_phase1_eq {n q : ℕ} (st : ExtractState n q) (idx : ℕ)
    (v : Fin n → ZMod q) (hk1 : st.k + 1 < n) (hgood : phase1Good st hk1 v) :
    let w := v ᵥ* st.U.map (Int.castRingHom (ZMod q))
    let i0 : Fin n := ⟨st.k, by omega⟩
    let i1 : Fin n := ⟨st.k + 1, hk1⟩
    let U1 := st.U * bezoutElemMat i0 i1 (bezout2x2 (w i0).val (w i1).val)
    let g := Nat.gcd (w i0).val (w i1).val
    extractStep st idx v =
      { k := st.k + 1
        rowIdx := Function.update st.rowIdx i0 idx
        rows := Function.update st.rows i0 v
        U := elimTailAux st.k (by omega) ((g : ZMod q)⁻¹) v U1 n } := by
  dsimp only [extractStep]
  split_ifs
  · rfl

private lemma extractStep_phase2_eq {n q : ℕ} (st : ExtractState n q) (idx : ℕ)
    (v : Fin n → ZMod q) (hk1 : ¬ st.k + 1 < n) (hk : st.k < n) (hgood : phase2Good st hk v) :
    let i0 : Fin n := ⟨st.k, hk⟩
    extractStep st idx v =
      { k := st.k + 1
        rowIdx := Function.update st.rowIdx i0 idx
        rows := Function.update st.rows i0 v
        U := st.U } := by
  dsimp only [extractStep]
  split_ifs
  · rfl

private lemma extractStep_k_le {n q : ℕ} (st : ExtractState n q) (idx : ℕ) (v : Fin n → ZMod q)
    (hk : st.k ≤ n) : (extractStep st idx v).k ≤ n := by
  dsimp only [extractStep]
  split_ifs <;> first | exact hk | (dsimp only; omega)

private lemma extractStep_k_mono {n q : ℕ} (st : ExtractState n q) (idx : ℕ) (v : Fin n → ZMod q) :
    st.k ≤ (extractStep st idx v).k := by
  dsimp only [extractStep]
  split_ifs <;> first | exact le_rfl | (dsimp only; omega)

private lemma extractStep_det_one {n q : ℕ} (st : ExtractState n q) (idx : ℕ) (v : Fin n → ZMod q)
    (hdet : st.U.det = 1) : (extractStep st idx v).U.det = 1 := by
  dsimp only [extractStep]
  split_ifs with hk1
  · have hne : (⟨st.k, by omega⟩ : Fin n) ≠ ⟨st.k + 1, hk1⟩ := Fin.ne_of_lt (by simp)
    have hbez : ∀ (i0 i1 : Fin n) (b : ℤ × ℤ × ℤ × ℤ),
        bezoutElemMat i0 i1 b = elemMat2 i0 i1 b.1 b.2.1 b.2.2.1 b.2.2.2 := fun _ _ _ ↦ rfl
    rw [elimTailAux_det, Matrix.det_mul, hdet, hbez, det_elemMat2 hne, bezout2x2_det, one_mul]
  all_goals exact hdet

private lemma extractFoldAux_congr {n q start : ℕ} :
    ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (A₁ : Fin m₁ → Fin n → ZMod q)
      (A₂ : Fin m₂ → Fin n → ZMod q) (_hA : ∀ i : Fin m₁, A₁ i = A₂ (Fin.cast hm i))
      (st : ExtractState n q),
      extractFoldAux n q start m₁ A₁ st = extractFoldAux n q start m₂ A₂ st
  | _, _, rfl, _, _, hA, st => by
      congr 1; funext i; exact hA i

private lemma extractFoldAux_k_le {n q start : ℕ} :
    ∀ (m : ℕ) (A : Fin m → Fin n → ZMod q) (st : ExtractState n q),
      st.k ≤ n → (extractFoldAux n q start m A st).k ≤ n
  | 0, _, _, hk => hk
  | m + 1, A, st, hk => extractFoldAux_k_le m _ _ (extractStep_k_le st start (A 0) hk)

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
      refine extractFoldAux_congr (Nat.zero_add m₂) (Fin.append A₁ A₂) A₂ (fun i ↦ ?_) st
      have hi : i = Fin.natAdd 0 (Fin.cast (Nat.zero_add m₂) i) := by ext; simp
      conv_lhs => rw [hi]
      exact Fin.append_right A₁ A₂ _
  | m₁ + 1, m₂, A₁, A₂, st => by
      have hcomm : m₁ + 1 + m₂ = m₁ + m₂ + 1 := Nat.add_right_comm m₁ 1 m₂
      have h1 := extractFoldAux_congr (n := n) (q := q) (start := start) hcomm (Fin.append A₁ A₂)
        (Fin.cons (A₁ 0) (Fin.append (fun i : Fin m₁ ↦ A₁ i.succ) A₂))
        (fun i ↦ by
          refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
          · refine Fin.cases ?_ (fun j ↦ ?_) i₁
            · have h0 : Fin.cast hcomm (Fin.castAdd m₂ (0 : Fin (m₁ + 1))) = 0 := by ext; simp
              rw [Fin.append_left, h0, Fin.cons_zero]
            · have hs : Fin.cast hcomm (Fin.castAdd m₂ j.succ) = (Fin.castAdd m₂ j).succ := by
                ext; simp
              rw [Fin.append_left, hs, Fin.cons_succ, Fin.append_left]
          · have hn : Fin.cast hcomm (Fin.natAdd (m₁ + 1) i₂) = (Fin.natAdd m₁ i₂).succ := by
              ext; simp; omega
            rw [Fin.append_right, hn, Fin.cons_succ, Fin.append_right]) st
      rw [h1]
      dsimp only [extractFoldAux]
      have h2 := extractFoldAux_append (start := start + 1) m₁ m₂
        (fun i : Fin m₁ ↦ A₁ i.succ) A₂ (extractStep st start (A₁ 0))
      have heq_sub : (fun i : Fin (m₁ + m₂) ↦
          (@Fin.cons (m₁ + m₂) (fun _ ↦ Fin n → ZMod q) (A₁ 0)
            (Fin.append (fun j : Fin m₁ ↦ A₁ j.succ) A₂)) i.succ) =
          Fin.append (fun j : Fin m₁ ↦ A₁ j.succ) A₂ := by
        funext i; simp
      rw [Fin.cons_zero, heq_sub, h2, Nat.add_assoc, Nat.add_comm 1 m₁]

private lemma elimTailStep_preserves_lt {n q : ℕ} (k : ℕ) (hk : k < n) (g_inv : ZMod q)
    (v : Fin n → ZMod q) (j : Fin n) (U : Matrix (Fin n) (Fin n) ℤ)
    (r : Fin n → ZMod q)
    (hr : ∀ l : Fin n, k ≤ l.val → (r ᵥ* U.map (Int.castRingHom (ZMod q))) l = 0) :
    r ᵥ* (elimTailStep k hk g_inv v j U).map (Int.castRingHom (ZMod q)) =
      r ᵥ* U.map (Int.castRingHom (ZMod q)) := by
  dsimp only [elimTailStep]
  split_ifs with hkj
  · have hne : (⟨k, hk⟩ : Fin n) ≠ j := Fin.ne_of_lt hkj
    let w := v ᵥ* U.map (Int.castRingHom (ZMod q))
    let c : ℤ := -((w j * g_inv).val : ℤ)
    have hmap : (U * elemMat2 ⟨k, hk⟩ j 1 c 0 1).map (Int.castRingHom (ZMod q)) =
        U.map (Int.castRingHom (ZMod q)) *
          (elemMat2 ⟨k, hk⟩ j 1 c 0 1).map (Int.castRingHom (ZMod q)) := Matrix.map_mul
    change r ᵥ* (U * elemMat2 ⟨k, hk⟩ j 1 c 0 1).map (Int.castRingHom (ZMod q)) = _
    rw [hmap, ← Matrix.vecMul_vecMul]
    funext l
    have h0 : (r ᵥ* U.map (Int.castRingHom (ZMod q))) ⟨k, hk⟩ = 0 := hr ⟨k, hk⟩ le_rfl
    have hj : (r ᵥ* U.map (Int.castRingHom (ZMod q))) j = 0 := hr j (by omega)
    by_cases hl0 : l = ⟨k, hk⟩
    · subst hl0; rw [vecMul_elemMat2_fst hne, h0, hj]; ring
    · by_cases hl1 : l = j
      · subst hl1; rw [vecMul_elemMat2_snd hne, h0, hj]; ring
      · rw [vecMul_elemMat2_other hl0 hl1]
  · rfl

private lemma elimTailAux_preserves_lt {n q : ℕ} (k : ℕ) (hk : k < n) (g_inv : ZMod q)
    (v : Fin n → ZMod q) (U : Matrix (Fin n) (Fin n) ℤ) (r : Fin n → ZMod q)
    (hr : ∀ l : Fin n, k ≤ l.val → (r ᵥ* U.map (Int.castRingHom (ZMod q))) l = 0) :
    ∀ m, r ᵥ* (elimTailAux k hk g_inv v U m).map (Int.castRingHom (ZMod q)) =
      r ᵥ* U.map (Int.castRingHom (ZMod q))
  | 0 => rfl
  | m + 1 => by
      dsimp only [elimTailAux]
      split_ifs
      · rw [elimTailStep_preserves_lt, elimTailAux_preserves_lt k hk g_inv v U r hr m]
        intro l hl
        rw [elimTailAux_preserves_lt k hk g_inv v U r hr m]
        exact hr l hl
      · exact elimTailAux_preserves_lt k hk g_inv v U r hr m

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
      dsimp only [elimTailAux]
      simp only [hm_lt, ↓reduceDIte]
      set U' := elimTailAux k hk ((g : ZMod q)⁻¹) v U m
      dsimp only [elimTailStep]
      split_ifs with hkm
      · have hne : (⟨k, hk⟩ : Fin n) ≠ ⟨m, hm_lt⟩ := Fin.ne_of_lt hkm
        let w := v ᵥ* U'.map (Int.castRingHom (ZMod q))
        let c : ℤ := -((w ⟨m, hm_lt⟩ * (g : ZMod q)⁻¹).val : ℤ)
        have hmap : (U' * elemMat2 ⟨k, hk⟩ ⟨m, hm_lt⟩ 1 c 0 1).map (Int.castRingHom (ZMod q)) =
            U'.map (Int.castRingHom (ZMod q)) *
              (elemMat2 ⟨k, hk⟩ ⟨m, hm_lt⟩ 1 c 0 1).map (Int.castRingHom (ZMod q)) :=
          Matrix.map_mul
        change (v ᵥ* (U' * elemMat2 ⟨k, hk⟩ ⟨m, hm_lt⟩ 1 c 0 1).map (Int.castRingHom (ZMod q)))
            ⟨k, hk⟩ = (g : ZMod q) ∧ _
        rw [hmap, ← Matrix.vecMul_vecMul]
        constructor
        · rw [vecMul_elemMat2_fst hne, ih.1]; simp
        · intro l hkl hlm
          by_cases hlm_eq : l.val = m
          · have hl_eq : l = ⟨m, hm_lt⟩ := Fin.ext hlm_eq
            subst hl_eq
            rw [vecMul_elemMat2_snd hne, ih.1]
            have hinv : (g : ZMod q) * (g : ZMod q)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one g hg
            have hc_cast : ((c : ℤ) : ZMod q) = -(w ⟨m, hm_lt⟩ * (g : ZMod q)⁻¹) := by
              dsimp only [c]
              rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
            rw [hc_cast]
            calc (g : ZMod q) * -(w ⟨m, hm_lt⟩ * (g : ZMod q)⁻¹) +
                    w ⟨m, hm_lt⟩ * ((1 : ℤ) : ZMod q)
                = -(w ⟨m, hm_lt⟩ * ((g : ZMod q) * (g : ZMod q)⁻¹)) + w ⟨m, hm_lt⟩ := by
                    simp; ring
              _ = 0 := by rw [hinv]; ring
          · have hl_ne0 : l ≠ ⟨k, hk⟩ :=
              (Fin.ne_of_lt (show (⟨k, hk⟩ : Fin n) < l from hkl)).symm
            have hl_ne1 : l ≠ ⟨m, hm_lt⟩ := fun h ↦ hlm_eq (congrArg Fin.val h)
            rw [vecMul_elemMat2_other hl_ne0 hl_ne1]
            exact ih.2 l hkl (by omega)
      · exact ⟨ih.1, fun l hkl hlm ↦ ih.2 l hkl (by omega)⟩

/-- Invariant maintained by `extractStep` and `extractFoldAux`. -/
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
  rcases hinv with ⟨hk_le, hdet, hrows_eq, hmono, htri, hdiag⟩
  refine ⟨hk_le, hdet, fun i hi ↦ ?_, hmono, htri, hdiag⟩
  obtain ⟨h0, h1, h2⟩ := hrows_eq i hi
  exact ⟨h0, by omega, h2⟩

private lemma extractStep_phase1_inv {n q m₀ start : ℕ} [NeZero q]
    (hstart : start < m₀) (A : Fin m₀ → Fin n → ZMod q) {st : ExtractState n q}
    (hinv : StateInv m₀ start A st) (hk1 : st.k + 1 < n)
    (hgood : phase1Good st hk1 (A ⟨start, hstart⟩)) :
    StateInv m₀ (start + 1) A (extractStep st start (A ⟨start, hstart⟩)) := by
  rcases hinv with ⟨hk_le, hdet, hrows_eq, hmono, htri, hdiag⟩
  rw [extractStep_phase1_eq st start (A ⟨start, hstart⟩) hk1 hgood]
  set v := A ⟨start, hstart⟩
  let i0 : Fin n := ⟨st.k, by omega⟩
  let i1 : Fin n := ⟨st.k + 1, hk1⟩
  set w := v ᵥ* st.U.map (Int.castRingHom (ZMod q))
  set b := bezout2x2 (w i0).val (w i1).val
  have hbez : bezoutElemMat i0 i1 b = elemMat2 i0 i1 b.1 b.2.1 b.2.2.1 b.2.2.2 := rfl
  rw [hbez]
  set U1 := st.U * elemMat2 i0 i1 b.1 b.2.1 b.2.2.1 b.2.2.2
  set g := Nat.gcd (w i0).val (w i1).val
  have hg_cop : Nat.Coprime g q := hgood
  have hne : i0 ≠ i1 := Fin.ne_of_lt (by simp [i0, i1])
  have hU1_det : U1.det = 1 := by
    rw [Matrix.det_mul, hdet, det_elemMat2 hne, bezout2x2_det, one_mul]
  have hw1_k : (v ᵥ* U1.map (Int.castRingHom (ZMod q))) i0 = (g : ZMod q) := by
    rw [Matrix.map_mul, ← Matrix.vecMul_vecMul, vecMul_elemMat2_fst hne]
    exact (bezout2x2_action_zmod (w i0) (w i1)).1
  have hpres1 : ∀ r : Fin n → ZMod q,
      (∀ l : Fin n, st.k ≤ l.val → (r ᵥ* st.U.map (Int.castRingHom (ZMod q))) l = 0) →
      r ᵥ* U1.map (Int.castRingHom (ZMod q)) = r ᵥ* st.U.map (Int.castRingHom (ZMod q)) := by
    intro r hr
    rw [Matrix.map_mul, ← Matrix.vecMul_vecMul]
    funext l
    have h0 := hr i0 le_rfl
    have h1 := hr i1 (by dsimp [i1]; omega)
    by_cases hl0 : l = i0
    · subst hl0; rw [vecMul_elemMat2_fst hne, h0, h1]; ring
    · by_cases hl1 : l = i1
      · subst hl1; rw [vecMul_elemMat2_snd hne, h0, h1]; ring
      · rw [vecMul_elemMat2_other hl0 hl1]
  have hpres2 : ∀ r : Fin n → ZMod q,
      (∀ l : Fin n, st.k ≤ l.val → (r ᵥ* st.U.map (Int.castRingHom (ZMod q))) l = 0) →
      r ᵥ* (elimTailAux st.k (by omega) ((g : ZMod q)⁻¹) v U1 n).map
          (Int.castRingHom (ZMod q)) =
        r ᵥ* st.U.map (Int.castRingHom (ZMod q)) := fun r hr ↦ by
    rw [elimTailAux_preserves_lt st.k (by omega) _ v U1 r (fun l hl ↦ by
      rw [hpres1 r hr]; exact hr l hl), hpres1 r hr]
  have hv_spec := elimTailAux_v_spec st.k (by omega) g hg_cop v U1 hw1_k n le_rfl
  refine ⟨by dsimp only; omega, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only; rw [elimTailAux_det, hU1_det]
  · intro i hi; dsimp only at hi ⊢
    by_cases hie : i = i0
    · subst hie
      refine ⟨?_, ?_, ?_⟩
      · rw [show Function.update st.rowIdx i0 start i0 = start from Function.update_self _ _ _]
        exact hstart
      · rw [show Function.update st.rowIdx i0 start i0 = start from Function.update_self _ _ _]
        exact Nat.lt_succ_self _
      · have hfin : ∀ h, (⟨Function.update st.rowIdx i0 start i0, h⟩ : Fin m₀) = ⟨start, hstart⟩ :=
          fun _ ↦ Fin.ext (Function.update_self _ _ _)
        rw [hfin]
        exact show Function.update st.rows i0 v i0 = v from Function.update_self _ _ _
    · have hi' : i.val < st.k :=
          Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) (fun h ↦ hie (Fin.ext h))
      obtain ⟨h0, h1, h2⟩ := hrows_eq i hi'
      refine ⟨?_, ?_, ?_⟩
      · rw [show Function.update st.rowIdx i0 start i = st.rowIdx i from
          Function.update_of_ne hie _ _]
        exact h0
      · rw [show Function.update st.rowIdx i0 start i = st.rowIdx i from
          Function.update_of_ne hie _ _]
        omega
      · have hfin : ∀ h, (⟨Function.update st.rowIdx i0 start i, h⟩ : Fin m₀) = ⟨st.rowIdx i, h0⟩ :=
          fun _ ↦ Fin.ext (Function.update_of_ne hie _ _)
        rw [hfin]
        exact (show Function.update st.rows i0 v i = st.rows i from
          Function.update_of_ne hie _ _).trans h2
  · intro i j hij hj; dsimp only at hj ⊢
    by_cases hje : j = i0
    · subst hje
      have hi' : i.val < st.k := hij
      obtain ⟨_, h1, _⟩ := hrows_eq i hi'
      rw [show Function.update st.rowIdx i0 start i = st.rowIdx i from
          Function.update_of_ne (Fin.ne_of_lt hij) _ _,
        show Function.update st.rowIdx i0 start i0 = start from Function.update_self _ _ _]
      exact h1
    · have hj' : j.val < st.k :=
          Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) (fun h ↦ hje (Fin.ext h))
      have hi0 : i ≠ i0 := Fin.ne_of_lt (show i < i0 from by change i.val < st.k; omega)
      rw [show Function.update st.rowIdx i0 start i = st.rowIdx i from
          Function.update_of_ne hi0 _ _,
        show Function.update st.rowIdx i0 start j = st.rowIdx j from
          Function.update_of_ne hje _ _]
      exact hmono i j hij hj'
  · intro i l hi hil; dsimp only at hi ⊢
    by_cases hie : i = i0
    · subst hie
      change (Function.update st.rows i0 v i0 ᵥ*
        (elimTailAux st.k _ ((g : ZMod q)⁻¹) v U1 n).map (Int.castRingHom (ZMod q))) l = 0
      rw [show Function.update st.rows i0 v i0 = v from Function.update_self _ _ _]
      exact hv_spec.2 l hil l.isLt
    · have hi' : i.val < st.k :=
          Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) (fun h ↦ hie (Fin.ext h))
      have hzero : ∀ l' : Fin n, st.k ≤ l'.val →
          (st.rows i ᵥ* st.U.map (Int.castRingHom (ZMod q))) l' = 0 :=
        fun l' hl' ↦ htri i l' hi' (by omega)
      change (Function.update st.rows i0 v i ᵥ*
        (elimTailAux st.k _ ((g : ZMod q)⁻¹) v U1 n).map (Int.castRingHom (ZMod q))) l = 0
      rw [show Function.update st.rows i0 v i = st.rows i from Function.update_of_ne hie v st.rows,
        hpres2 _ hzero]
      exact htri i l hi' hil
  · intro i hi; dsimp only at hi ⊢
    by_cases hie : i = i0
    · subst hie
      change IsUnit ((Function.update st.rows i0 v i0 ᵥ*
        (elimTailAux st.k _ ((g : ZMod q)⁻¹) v U1 n).map (Int.castRingHom (ZMod q))) i0)
      rw [show Function.update st.rows i0 v i0 = v from Function.update_self i0 v st.rows,
        hv_spec.1]
      exact (ZMod.isUnit_iff_coprime g q).mpr hg_cop
    · have hi' : i.val < st.k :=
          Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) (fun h ↦ hie (Fin.ext h))
      have hzero : ∀ l' : Fin n, st.k ≤ l'.val →
          (st.rows i ᵥ* st.U.map (Int.castRingHom (ZMod q))) l' = 0 :=
        fun l' hl' ↦ htri i l' hi' (by omega)
      change IsUnit ((Function.update st.rows i0 v i ᵥ*
        (elimTailAux st.k _ ((g : ZMod q)⁻¹) v U1 n).map (Int.castRingHom (ZMod q))) i)
      rw [show Function.update st.rows i0 v i = st.rows i from Function.update_of_ne hie v st.rows,
        hpres2 _ hzero]
      exact hdiag i hi'

private lemma extractStep_phase2_inv {n q m₀ start : ℕ} [NeZero q]
    (hstart : start < m₀) (A : Fin m₀ → Fin n → ZMod q) {st : ExtractState n q}
    (hinv : StateInv m₀ start A st) (hk1 : ¬ st.k + 1 < n) (hk : st.k < n)
    (hgood : phase2Good st hk (A ⟨start, hstart⟩)) :
    StateInv m₀ (start + 1) A (extractStep st start (A ⟨start, hstart⟩)) := by
  rcases hinv with ⟨hk_le, hdet, hrows_eq, hmono, htri, hdiag⟩
  rw [extractStep_phase2_eq st start (A ⟨start, hstart⟩) hk1 hk hgood]
  let i0 : Fin n := ⟨st.k, hk⟩
  refine ⟨by dsimp only; omega, hdet, ?_, ?_, ?_, ?_⟩
  · intro i hi; dsimp only at hi ⊢
    by_cases hie : i = i0
    · subst hie
      refine ⟨?_, ?_, ?_⟩
      · rw [show Function.update st.rowIdx i0 start i0 = start from Function.update_self _ _ _]
        exact hstart
      · rw [show Function.update st.rowIdx i0 start i0 = start from Function.update_self _ _ _]
        exact Nat.lt_succ_self _
      · have hfin : ∀ h, (⟨Function.update st.rowIdx i0 start i0, h⟩ : Fin m₀) = ⟨start, hstart⟩ :=
          fun _ ↦ Fin.ext (Function.update_self _ _ _)
        rw [hfin]
        exact show Function.update st.rows i0 (A ⟨start, hstart⟩) i0 = A ⟨start, hstart⟩ from
          Function.update_self _ _ _
    · have hi' : i.val < st.k :=
          Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) (fun h ↦ hie (Fin.ext h))
      obtain ⟨h0, h1, h2⟩ := hrows_eq i hi'
      refine ⟨?_, ?_, ?_⟩
      · rw [show Function.update st.rowIdx i0 start i = st.rowIdx i from
          Function.update_of_ne hie _ _]
        exact h0
      · rw [show Function.update st.rowIdx i0 start i = st.rowIdx i from
          Function.update_of_ne hie _ _]
        omega
      · have hfin : ∀ h, (⟨Function.update st.rowIdx i0 start i, h⟩ : Fin m₀) = ⟨st.rowIdx i, h0⟩ :=
          fun _ ↦ Fin.ext (Function.update_of_ne hie _ _)
        rw [hfin]
        exact (show Function.update st.rows i0 (A ⟨start, hstart⟩) i = st.rows i from
          Function.update_of_ne hie _ _).trans h2
  · intro i j hij hj; dsimp only at hj ⊢
    by_cases hje : j = i0
    · subst hje
      have hi' : i.val < st.k := hij
      obtain ⟨_, h1, _⟩ := hrows_eq i hi'
      rw [show Function.update st.rowIdx i0 start i = st.rowIdx i from
          Function.update_of_ne (Fin.ne_of_lt hij) _ _,
        show Function.update st.rowIdx i0 start i0 = start from Function.update_self _ _ _]
      exact h1
    · have hj' : j.val < st.k :=
          Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) (fun h ↦ hje (Fin.ext h))
      have hi0 : i ≠ i0 := Fin.ne_of_lt (show i < i0 from by change i.val < st.k; omega)
      rw [show Function.update st.rowIdx i0 start i = st.rowIdx i from
          Function.update_of_ne hi0 _ _,
        show Function.update st.rowIdx i0 start j = st.rowIdx j from
          Function.update_of_ne hje _ _]
      exact hmono i j hij hj'
  · intro i l hi hil; dsimp only at hi ⊢
    by_cases hie : i = i0
    · exfalso; have := l.isLt; simp [hie, i0] at hil; omega
    · have hi' : i.val < st.k :=
          Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) (fun h ↦ hie (Fin.ext h))
      change (Function.update st.rows i0 (A ⟨start, hstart⟩) i ᵥ*
        st.U.map (Int.castRingHom (ZMod q))) l = 0
      rw [show Function.update st.rows i0 (A ⟨start, hstart⟩) i = st.rows i from
        Function.update_of_ne hie _ _]
      exact htri i l hi' hil
  · intro i hi; dsimp only at hi ⊢
    by_cases hie : i = i0
    · subst hie
      change IsUnit ((Function.update st.rows i0 (A ⟨start, hstart⟩) i0 ᵥ*
        st.U.map (Int.castRingHom (ZMod q))) i0)
      rw [show Function.update st.rows i0 (A ⟨start, hstart⟩) i0 = A ⟨start, hstart⟩ from
        Function.update_self _ _ _,
        ← ZMod.natCast_zmod_val ((A ⟨start, hstart⟩ ᵥ* st.U.map (Int.castRingHom (ZMod q))) i0),
        ZMod.isUnit_iff_coprime]
      exact hgood
    · have hi' : i.val < st.k :=
          Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) (fun h ↦ hie (Fin.ext h))
      change IsUnit ((Function.update st.rows i0 (A ⟨start, hstart⟩) i ᵥ*
        st.U.map (Int.castRingHom (ZMod q))) i)
      rw [show Function.update st.rows i0 (A ⟨start, hstart⟩) i = st.rows i from
        Function.update_of_ne hie _ _]
      exact hdiag i hi'

private lemma extractStep_preserves_inv {n q m₀ start : ℕ} [NeZero q]
    (hstart : start < m₀) (A : Fin m₀ → Fin n → ZMod q) {st : ExtractState n q}
    (hinv : StateInv m₀ start A st) :
    StateInv m₀ (start + 1) A (extractStep st start (A ⟨start, hstart⟩)) := by
  by_cases hk1 : st.k + 1 < n
  · by_cases hgood : phase1Good st hk1 (A ⟨start, hstart⟩)
    · exact extractStep_phase1_inv hstart A hinv hk1 hgood
    · have heq : extractStep st start (A ⟨start, hstart⟩) = st := by
        dsimp only [extractStep]; simp [hk1, hgood]
      rw [heq]; exact hinv.mono_start
  · by_cases hk : st.k < n
    · by_cases hgood : phase2Good st hk (A ⟨start, hstart⟩)
      · exact extractStep_phase2_inv hstart A hinv hk1 hk hgood
      · have heq : extractStep st start (A ⟨start, hstart⟩) = st := by
          dsimp only [extractStep]; simp [hk1, hk, hgood]
        rw [heq]; exact hinv.mono_start
    · have heq : extractStep st start (A ⟨start, hstart⟩) = st := by
        dsimp only [extractStep]; simp [hk1, hk]
      rw [heq]; exact hinv.mono_start

private lemma extractFoldAux_preserves_inv {n q m₀ : ℕ} [NeZero q] :
    ∀ (m start : ℕ) (hsm : start + m ≤ m₀) (A : Fin m₀ → Fin n → ZMod q)
      (st : ExtractState n q), StateInv m₀ start A st →
      StateInv m₀ (start + m) A
        (extractFoldAux n q start m (fun i ↦ A ⟨start + i.val, by omega⟩) st)
  | 0, start, _, A, st, hinv => by simpa [extractFoldAux] using hinv
  | m + 1, start, hsm, A, st, hinv => by
      have hstart : start < m₀ := by omega
      have h1 := extractStep_preserves_inv hstart A hinv
      have h2 := extractFoldAux_preserves_inv m (start + 1) (by omega) A _ h1
      have heq_sub : (fun i : Fin m ↦ A ⟨start + 1 + i.val, by omega⟩) =
          (fun i : Fin m ↦ A ⟨start + i.succ.val, by omega⟩) := by
        funext i; congr 1; ext; dsimp only [Fin.val_succ]; omega
      have heq_sum : start + 1 + m = start + (m + 1) := by omega
      rw [extractFoldAux, ← heq_sub, ← heq_sum]
      exact h2

private lemma extractFoldAux_preserves_inv_zero {n q m₀ : ℕ} [NeZero q]
    (A : Fin m₀ → Fin n → ZMod q) :
    StateInv m₀ m₀ A (extractFoldAux n q 0 m₀ A (initExtractState n q)) := by
  have h0 : StateInv m₀ 0 A (initExtractState n q) := by
    refine ⟨Nat.zero_le n, Matrix.det_one, fun _ h ↦ absurd h (Nat.not_lt_zero _),
      fun _ _ _ h ↦ absurd h (Nat.not_lt_zero _), fun _ _ h ↦ absurd h (Nat.not_lt_zero _),
      fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  have hres := extractFoldAux_preserves_inv (m₀ := m₀) m₀ 0 (by omega) A (initExtractState n q) h0
  have hcongr := extractFoldAux_congr (n := n) (q := q) (start := 0) rfl A
    (fun i : Fin m₀ ↦ A ⟨0 + i.val, by omega⟩)
    (fun i ↦ by congr 1; exact Fin.ext (Nat.zero_add i.val).symm) (initExtractState n q)
  rw [← hcongr] at hres
  simpa only [Nat.zero_add] using hres

/-- Deterministic greedy extraction of an invertible `n × n` submatrix of rows of `A`
([BrakerskiLangloisPeikertRegevStehle2013], Claim 2.13, p. 8). Returns an injective row
selector `Fin n → Fin m₀` when `k = n` is reached, and `none` otherwise. -/
def extractInvertibleSubmatrix (m₀ n q : ℕ) (A : Fin m₀ → Fin n → ZMod q) :
    Option (Fin n → Fin m₀) :=
  let st := extractFoldAux n q 0 m₀ A (initExtractState n q)
  if _hk : st.k = n then
    if hidx : ∀ i : Fin n, st.rowIdx i < m₀ then
      some (fun i ↦ ⟨st.rowIdx i, hidx i⟩)
    else none
  else none

/-- Over `ZMod q` (`q ≠ 0`), `extractInvertibleSubmatrix` succeeds iff `k = n`. -/
theorem extractInvertibleSubmatrix_ne_none_iff {m₀ n q : ℕ} [NeZero q]
    (A : Fin m₀ → Fin n → ZMod q) :
    extractInvertibleSubmatrix m₀ n q A ≠ none ↔
      (extractFoldAux n q 0 m₀ A (initExtractState n q)).k = n := by
  have hinv := extractFoldAux_preserves_inv_zero A
  rcases hinv with ⟨_, _, hrows_eq, _, _, _⟩
  dsimp only [extractInvertibleSubmatrix]
  split_ifs with hk hidx
  · simp [hk]
  · exfalso; apply hidx
    intro i; exact (hrows_eq i (by omega)).1
  · simp [hk]

/-- If `extractInvertibleSubmatrix m₀ n q A = some idx`, then `idx` is strictly monotone (hence
injective) and `Matrix.of (fun i ↦ A (idx i))` has unit determinant over `ZMod q`. -/
theorem isUnit_det_of_extractInvertibleSubmatrix {m₀ n q : ℕ} [NeZero q]
    (A : Fin m₀ → Fin n → ZMod q) {idx : Fin n → Fin m₀}
    (hsome : extractInvertibleSubmatrix m₀ n q A = some idx) :
    StrictMono idx ∧ Function.Injective idx ∧
      IsUnit (Matrix.of (fun i ↦ A (idx i))).det := by
  have hinv := extractFoldAux_preserves_inv_zero A
  rcases hinv with ⟨_, hdet, hrows_eq, hmono, htri, hdiag⟩
  set st := extractFoldAux n q 0 m₀ A (initExtractState n q)
  have hne : extractInvertibleSubmatrix m₀ n q A ≠ none := by simp [hsome]
  have hk_eq : st.k = n := (extractInvertibleSubmatrix_ne_none_iff A).mp hne
  have hidx_eq : ∀ i : Fin n, (idx i : ℕ) = st.rowIdx i := by
    have hsome' : (extractFoldAux n q 0 m₀ A (initExtractState n q)).k = n ∧
        ∃ h : ∀ i : Fin n, (extractFoldAux n q 0 m₀ A (initExtractState n q)).rowIdx i < m₀,
          (fun i : Fin n ↦
            ⟨(extractFoldAux n q 0 m₀ A (initExtractState n q)).rowIdx i, h i⟩) = idx := by
      simpa [extractInvertibleSubmatrix] using hsome
    obtain ⟨_, _, hfun⟩ := hsome'
    intro i
    exact congrArg Fin.val (congrFun hfun.symm i)
  have hstrict : StrictMono idx := fun i j hij ↦ by
    change (idx i : ℕ) < (idx j : ℕ)
    rw [hidx_eq i, hidx_eq j]
    exact hmono i j hij (by omega)
  have hrows_match : st.rows = Matrix.of (fun i ↦ A (idx i)) := by
    ext i j
    have hi := hrows_eq i (by omega)
    have hrowi := congrFun hi.2.2 j
    rw [hrowi]
    have hidx_i : (⟨st.rowIdx i, hi.1⟩ : Fin m₀) = idx i := Fin.ext (hidx_eq i).symm
    simp [hidx_i]
  let Umod := st.U.map (Int.castRingHom (ZMod q))
  let T := st.rows * Umod
  have hT_upper : Tᵀ.IsUpperTriangular := fun i j hij ↦ by
    simp only [Matrix.transpose_apply, T, Matrix.mul_apply]
    exact htri j i (by omega) hij
  have hT_det : T.det = ∏ i : Fin n, T i i := by
    rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hT_upper]
    simp [Matrix.transpose_apply]
  have hT_unit : IsUnit T.det := by
    rw [hT_det]
    exact IsUnit.prod_univ_iff.mpr fun i ↦ hdiag i (by omega)
  have hUmod_det : Umod.det = 1 := by
    have h := (Int.castRingHom (ZMod q)).map_det st.U
    change (Int.castRingHom (ZMod q)) st.U.det = Umod.det at h
    calc Umod.det = (Int.castRingHom (ZMod q)) st.U.det := h.symm
      _ = 1 := by rw [hdet, map_one]
  have hrows_det : T.det = (Matrix.of (fun i ↦ A (idx i))).det := by
    rw [← hrows_match, Matrix.det_mul, hUmod_det, mul_one]
  exact ⟨hstrict, hstrict.injective, hrows_det ▸ hT_unit⟩

end GreedyAlgorithm

section UniformCounting

private instance primeFactorPow_neZero {q : ℕ} (p : q.primeFactors) :
    NeZero (p.val ^ (q.factorization p.val)) :=
  ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.property).ne_zero⟩

private noncomputable def zmodPairEquivPi (q : ℕ) (hq : q ≠ 0) :
    (ZMod q × ZMod q) ≃
      ∀ p : q.primeFactors,
        ZMod (p.val ^ (q.factorization p.val)) × ZMod (p.val ^ (q.factorization p.val)) where
  toFun ab p := (ZMod.equivPi q hq ab.1 p, ZMod.equivPi q hq ab.2 p)
  invFun f :=
    ((ZMod.equivPi q hq).symm (fun p ↦ (f p).1), (ZMod.equivPi q hq).symm (fun p ↦ (f p).2))
  left_inv ab := by ext <;> simp
  right_inv f := by funext p; ext <;> simp

private lemma dvd_zmodEquivPi_iff {q : ℕ} (hq : q ≠ 0) (x : ZMod q) (p : q.primeFactors) :
    p.val ∣ (ZMod.equivPi q hq x p).val ↔ p.val ∣ x.val := by
  have : NeZero q := ⟨hq⟩
  have hp_mem : p.val ∈ q.primeFactors := p.property
  have hfact_ne : q.factorization p.val ≠ 0 :=
    (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp_mem) hq
      (Nat.dvd_of_mem_primeFactors hp_mem)).ne'
  have hpm : p.val ∣ p.val ^ (q.factorization p.val) := dvd_pow_self _ hfact_ne
  have heq : ZMod.equivPi q hq x p =
      ((x.val : ℕ) : ZMod (p.val ^ (q.factorization p.val))) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
    rfl
  rw [heq, ZMod.val_natCast, Nat.dvd_mod_iff hpm]

private lemma coprime_gcd_pair_iff_primeFactors {q : ℕ} (hq : q ≠ 0) (x y : ZMod q) :
    Nat.Coprime (Nat.gcd x.val y.val) q ↔
      ∀ p : q.primeFactors,
        ¬ (p.val ∣ (ZMod.equivPi q hq x p).val ∧ p.val ∣ (ZMod.equivPi q hq y p).val) := by
  have h1 : Nat.Coprime (Nat.gcd x.val y.val) q ↔
      ∀ p ∈ q.primeFactors, ¬ (p ∣ x.val ∧ p ∣ y.val) := by
    constructor
    · intro hcop p hp ⟨hx, hy⟩
      have hp_dvd_one : p ∣ 1 :=
        hcop ▸ Nat.dvd_gcd (Nat.dvd_gcd hx hy) (Nat.dvd_of_mem_primeFactors hp)
      exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one hp_dvd_one
    · intro h
      by_contra hnot
      obtain ⟨p, hp, hpg, hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
      exact h p (Nat.mem_primeFactors.mpr ⟨hp, hpq, hq⟩)
        ⟨hpg.trans (Nat.gcd_dvd_left _ _), hpg.trans (Nat.gcd_dvd_right _ _)⟩
  rw [h1]
  constructor
  · intro h p ⟨hx, hy⟩
    exact h p.val p.property ⟨(dvd_zmodEquivPi_iff hq x p).mp hx,
      (dvd_zmodEquivPi_iff hq y p).mp hy⟩
  · intro h p hp ⟨hx, hy⟩
    exact h ⟨p, hp⟩ ⟨(dvd_zmodEquivPi_iff hq x ⟨p, hp⟩).mpr hx,
      (dvd_zmodEquivPi_iff hq y ⟨p, hp⟩).mpr hy⟩

private lemma card_zmod_dvd (p m : ℕ) [NeZero m] (hp : 0 < p) (hm : p ∣ m) :
    (Finset.univ.filter fun u : ZMod m ↦ p ∣ u.val).card = m / p := by
  let e : {u : ZMod m // p ∣ u.val} ≃ Fin (m / p) :=
    { toFun := fun u ↦ ⟨u.val.val / p, by
        have hm_eq : p * (m / p) = m := Nat.mul_div_cancel' hm
        exact Nat.div_lt_of_lt_mul (hm_eq.symm ▸ u.val.val_lt)⟩
      invFun := fun t ↦ ⟨((p * t.val : ℕ) : ZMod m), by
        have hlt : p * t.val < m := by
          have hm_eq : p * (m / p) = m := Nat.mul_div_cancel' hm
          calc p * t.val < p * (m / p) := Nat.mul_lt_mul_of_pos_left t.isLt hp
            _ = m := hm_eq
        rw [ZMod.val_cast_of_lt hlt]
        exact dvd_mul_right p _⟩
      left_inv := fun u ↦ Subtype.ext (by
        have hmul : p * (u.val.val / p) = u.val.val := Nat.mul_div_cancel' u.property
        dsimp only
        rw [hmul, ZMod.natCast_zmod_val])
      right_inv := fun t ↦ Fin.ext (by
        have hlt : p * t.val < m := by
          have hm_eq : p * (m / p) = m := Nat.mul_div_cancel' hm
          calc p * t.val < p * (m / p) := Nat.mul_lt_mul_of_pos_left t.isLt hp
            _ = m := hm_eq
        dsimp only
        rw [ZMod.val_cast_of_lt hlt, Nat.mul_div_cancel_left _ hp]) }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fin]

private lemma card_pair_not_both_dvd (p m : ℕ) [NeZero m] (hp : 0 < p) (hm : p ∣ m) :
    (Finset.univ.filter fun uv : ZMod m × ZMod m ↦ ¬ (p ∣ uv.1.val ∧ p ∣ uv.2.val)).card =
      m * m - (m / p) * (m / p) := by
  have hneg :
      (Finset.univ.filter fun uv : ZMod m × ZMod m ↦ ¬ (p ∣ uv.1.val ∧ p ∣ uv.2.val)) =
      Finset.univ \
        (Finset.univ.filter fun uv : ZMod m × ZMod m ↦ p ∣ uv.1.val ∧ p ∣ uv.2.val) := by
    ext uv; simp
  have hbad : (Finset.univ.filter fun uv : ZMod m × ZMod m ↦ p ∣ uv.1.val ∧ p ∣ uv.2.val) =
      (Finset.univ.filter fun u : ZMod m ↦ p ∣ u.val) ×ˢ
        (Finset.univ.filter fun v : ZMod m ↦ p ∣ v.val) := by
    ext ⟨u, v⟩; simp
  rw [hneg, Finset.card_sdiff_of_subset (Finset.subset_univ _), hbad, Finset.card_product,
    card_zmod_dvd p m hp hm]
  simp [ZMod.card]

private lemma prob_pair_not_both_dvd_factor (q : ℕ) [NeZero q] (p : q.primeFactors) :
    ((Finset.univ.filter fun ab : ZMod (p.val ^ (q.factorization p.val)) ×
        ZMod (p.val ^ (q.factorization p.val)) ↦
      ¬ (p.val ∣ ab.1.val ∧ p.val ∣ ab.2.val)).card : ℝ) /
      ((p.val ^ (q.factorization p.val) : ℕ) : ℝ) ^ 2 =
      1 - (p.val : ℝ)⁻¹ ^ 2 := by
  have hq : q ≠ 0 := NeZero.ne q
  have hp_pr := Nat.prime_of_mem_primeFactors p.property
  have hp_pos : 0 < p.val := hp_pr.pos
  have hfact_ne : q.factorization p.val ≠ 0 :=
    (hp_pr.factorization_pos_of_dvd hq (Nat.dvd_of_mem_primeFactors p.property)).ne'
  set m := p.val ^ (q.factorization p.val)
  have hm_dvd : p.val ∣ m := dvd_pow_self _ hfact_ne
  have hm_pos : 0 < m := pow_pos hp_pos _
  have : NeZero m := ⟨hm_pos.ne'⟩
  rw [card_pair_not_both_dvd p.val m hp_pos hm_dvd]
  have hle : (m / p.val) * (m / p.val) ≤ m * m :=
    Nat.mul_le_mul (Nat.div_le_self m p.val) (Nat.div_le_self m p.val)
  rw [Nat.cast_sub hle]
  have hdiv_cast : ((m / p.val : ℕ) : ℝ) = (m : ℝ) / (p.val : ℝ) := by
    rw [eq_div_iff (by exact_mod_cast hp_pos.ne')]
    exact_mod_cast Nat.div_mul_cancel hm_dvd
  push_cast [hdiv_cast]
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm_pos.ne'
  have hp_ne : (p.val : ℝ) ≠ 0 := by exact_mod_cast hp_pos.ne'
  field_simp
  dsimp only [m]
  push_cast
  ring

/-- Exact density of pairs `(x, y) ∈ ZMod q × ZMod q` satisfying `gcd(x, y, q) = 1`. -/
theorem prob_gcd_pair_coprime_eq (q : ℕ) [NeZero q] :
    ((Finset.univ.filter fun uv : ZMod q × ZMod q ↦
        Nat.Coprime (Nat.gcd uv.1.val uv.2.val) q).card : ℝ) / (q : ℝ) ^ 2 =
      ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹ ^ 2) := by
  classical
  have hq : q ≠ 0 := NeZero.ne q
  let e1 : {uv : ZMod q × ZMod q // Nat.Coprime (Nat.gcd uv.1.val uv.2.val) q} ≃
      ∀ p : q.primeFactors,
        {ab : ZMod (p.val ^ (q.factorization p.val)) ×
            ZMod (p.val ^ (q.factorization p.val)) //
          ¬ (p.val ∣ ab.1.val ∧ p.val ∣ ab.2.val)} :=
    { toFun := fun uv p ↦ ⟨zmodPairEquivPi q hq uv.val p,
        (coprime_gcd_pair_iff_primeFactors hq uv.val.1 uv.val.2).mp uv.property p⟩
      invFun := fun f ↦ ⟨(zmodPairEquivPi q hq).symm (fun p ↦ (f p).val),
        (coprime_gcd_pair_iff_primeFactors hq _ _).mpr fun p ↦ by
          have hp := (f p).property
          simpa [zmodPairEquivPi] using hp⟩
      left_inv := fun uv ↦ Subtype.ext ((zmodPairEquivPi q hq).left_inv uv.val)
      right_inv := fun f ↦ by
        funext p; exact Subtype.ext (by simp [zmodPairEquivPi]) }
  have hcard : ((Finset.univ.filter fun uv : ZMod q × ZMod q ↦
        Nat.Coprime (Nat.gcd uv.1.val uv.2.val) q).card : ℝ) =
      ∏ p : q.primeFactors,
        ((Finset.univ.filter fun ab : ZMod (p.val ^ (q.factorization p.val)) ×
            ZMod (p.val ^ (q.factorization p.val)) ↦
          ¬ (p.val ∣ ab.1.val ∧ p.val ∣ ab.2.val)).card : ℝ) := by
    have hnat : (Finset.univ.filter fun uv : ZMod q × ZMod q ↦
          Nat.Coprime (Nat.gcd uv.1.val uv.2.val) q).card =
        ∏ p : q.primeFactors,
          (Finset.univ.filter fun ab : ZMod (p.val ^ (q.factorization p.val)) ×
              ZMod (p.val ^ (q.factorization p.val)) ↦
            ¬ (p.val ∣ ab.1.val ∧ p.val ∣ ab.2.val)).card := by
      rw [← Fintype.card_subtype, Fintype.card_congr e1, Fintype.card_pi]
      refine Finset.prod_congr rfl fun p _ ↦ Fintype.card_subtype _
    rw [hnat, Nat.cast_prod]
  have hq_prod :
      ∏ p : q.primeFactors, ((p.val ^ (q.factorization p.val) : ℕ) : ℝ) ^ 2 = (q : ℝ) ^ 2 := by
    have hnat : ∏ p ∈ q.primeFactors, p ^ (q.factorization p) = q :=
      Nat.prod_factorization_pow_eq_self hq
    calc ∏ p : q.primeFactors, ((p.val ^ (q.factorization p.val) : ℕ) : ℝ) ^ 2
        = ∏ p ∈ q.primeFactors, ((p ^ (q.factorization p) : ℕ) : ℝ) ^ 2 := by
          rw [Finset.prod_coe_sort q.primeFactors
            (fun p ↦ ((p ^ (q.factorization p) : ℕ) : ℝ) ^ 2)]
      _ = (∏ p ∈ q.primeFactors, ((p ^ (q.factorization p) : ℕ) : ℝ)) ^ 2 := by rw [Finset.prod_pow]
      _ = ((∏ p ∈ q.primeFactors, p ^ (q.factorization p) : ℕ) : ℝ) ^ 2 := by push_cast; rfl
      _ = (q : ℝ) ^ 2 := by rw [hnat]
  rw [hcard, ← hq_prod, ← Finset.prod_div_distrib]
  have hstep :
      (∏ p : q.primeFactors,
          ((Finset.univ.filter fun ab : ZMod (p.val ^ (q.factorization p.val)) ×
              ZMod (p.val ^ (q.factorization p.val)) ↦
            ¬ (p.val ∣ ab.1.val ∧ p.val ∣ ab.2.val)).card : ℝ) /
          ((p.val ^ (q.factorization p.val) : ℕ) : ℝ) ^ 2) =
        ∏ p : q.primeFactors, (1 - (p.val : ℝ)⁻¹ ^ 2) :=
    Finset.prod_congr rfl fun p _ ↦ prob_pair_not_both_dvd_factor q p
  rw [hstep]
  exact Finset.prod_coe_sort q.primeFactors (fun p ↦ (1 - (p : ℝ)⁻¹ ^ 2))

/-- Universal `3 / 5` lower bound on `gcd(x, y, q) = 1` density (`3 / 5 < 6 / π²`). -/
theorem three_fifths_le_prob_gcd_pair_coprime (q : ℕ) [NeZero q] :
    (3 / 5 : ℝ) ≤
      ((Finset.univ.filter fun uv : ZMod q × ZMod q ↦
        Nat.Coprime (Nat.gcd uv.1.val uv.2.val) q).card : ℝ) / (q : ℝ) ^ 2 := by
  rw [prob_gcd_pair_coprime_eq q]
  exact three_fifths_lt_six_div_pi_sq.le.trans (prod_primeFactors_one_sub_sq_inv_ge q)

/-- Exact density of single coordinates `x ∈ ZMod q` coprime to `q`. -/
theorem prob_coprime_zmod_eq (q : ℕ) [NeZero q] :
    ((Finset.univ.filter fun x : ZMod q ↦ Nat.Coprime x.val q).card : ℝ) / (q : ℝ) =
      (Nat.totient q : ℝ) / q := by
  classical
  let e : {x : ZMod q // Nat.Coprime x.val q} ≃ {r : Fin q // Nat.Coprime q r.val} :=
    { toFun := fun x ↦ ⟨⟨x.val.val, ZMod.val_lt x.val⟩, Nat.coprime_comm.mp x.property⟩
      invFun := fun r ↦ ⟨(r.val.val : ZMod q), by
        rw [ZMod.val_cast_of_lt r.val.isLt]
        exact Nat.coprime_comm.mp r.property⟩
      left_inv := fun x ↦ Subtype.ext (ZMod.natCast_zmod_val x.val)
      right_inv := fun r ↦ Subtype.ext (Fin.ext (ZMod.val_cast_of_lt r.val.isLt)) }
  have hcard : (Finset.univ.filter fun x : ZMod q ↦ Nat.Coprime x.val q).card = Nat.totient q := by
    rw [Nat.totient_eq_card_coprime, ← Fintype.card_subtype, Fintype.card_congr e]
    let e2 : {r : Fin q // Nat.Coprime q r.val} ≃
        {r : ℕ // r ∈ (Finset.range q).filter (Nat.Coprime q)} :=
      { toFun := fun r ↦
          ⟨r.val.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr r.val.isLt, r.property⟩⟩
        invFun := fun r ↦ ⟨⟨r.val, (Finset.mem_range.mp (Finset.mem_filter.mp r.property).1)⟩,
          (Finset.mem_filter.mp r.property).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e2, Fintype.card_coe]
  rw [hcard]

private noncomputable def vecMulEquiv {n q : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) (hdet : U.det = 1) :
    (Fin n → ZMod q) ≃ (Fin n → ZMod q) :=
  let M := U.map (Int.castRingHom (ZMod q))
  have hM : IsUnit M.det := by
    have h := (Int.castRingHom (ZMod q)).map_det U
    change (Int.castRingHom (ZMod q)) U.det = M.det at h
    change IsUnit M.det
    rw [← h, hdet, map_one]
    exact isUnit_one
  { toFun := fun v ↦ v ᵥ* M
    invFun := fun w ↦ w ᵥ* M⁻¹
    left_inv := fun v ↦ by
      dsimp only
      rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hM, Matrix.vecMul_one]
    right_inv := fun w ↦ by
      dsimp only
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hM, Matrix.vecMul_one] }

private def coordPairEquiv {n q : ℕ} (k₁ k₂ : Fin n) (hne : k₁ ≠ k₂) :
    (Fin n → ZMod q) ≃ (ZMod q × ZMod q) × ({j : Fin n // j ≠ k₁ ∧ j ≠ k₂} → ZMod q) where
  toFun v := ((v k₁, v k₂), fun j ↦ v j.val)
  invFun p j :=
    if h1 : j = k₁ then p.1.1
    else if h2 : j = k₂ then p.1.2
    else p.2 ⟨j, h1, h2⟩
  left_inv v := by
    funext j; dsimp only; split_ifs with h1 h2 <;> subst_vars <;> rfl
  right_inv p := by
    rcases p with ⟨⟨a, b⟩, r⟩
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · simp
    · simp [hne.symm]
    · funext j; dsimp only; simp [j.property.1, j.property.2]

private def coordSingleEquiv {n q : ℕ} (k₁ : Fin n) :
    (Fin n → ZMod q) ≃ ZMod q × ({j : Fin n // j ≠ k₁} → ZMod q) where
  toFun v := (v k₁, fun j ↦ v j.val)
  invFun p j := if h1 : j = k₁ then p.1 else p.2 ⟨j, h1⟩
  left_inv v := by funext j; dsimp only; split_ifs with h1 <;> subst_vars <;> rfl
  right_inv p := by
    rcases p with ⟨a, r⟩
    refine Prod.ext ?_ ?_
    · simp
    · funext j; dsimp only; simp [j.property]

private lemma card_phase1_good_ge {n q : ℕ} [NeZero q] (st : ExtractState n q)
    (hk1 : st.k + 1 < n) (hdet : st.U.det = 1) :
    (3 / 5 : ℝ) ≤
      ((Finset.univ.filter fun v : Fin n → ZMod q ↦ phase1Good st hk1 v).card : ℝ) /
        (Fintype.card (Fin n → ZMod q) : ℝ) := by
  let i0 : Fin n := ⟨st.k, by omega⟩
  let i1 : Fin n := ⟨st.k + 1, hk1⟩
  have hne : i0 ≠ i1 := Fin.ne_of_lt (by simp [i0, i1])
  let eU := vecMulEquiv st.U hdet (q := q)
  let eP := coordPairEquiv i0 i1 hne (q := q)
  let eTot := eU.trans eP
  have hfilter :
      {v : Fin n → ZMod q // phase1Good st hk1 v} ≃
        {ab : ZMod q × ZMod q // Nat.Coprime (Nat.gcd ab.1.val ab.2.val) q} ×
          ({j : Fin n // j ≠ i0 ∧ j ≠ i1} → ZMod q) :=
    { toFun := fun v ↦ (⟨(eTot v.val).1, v.property⟩, (eTot v.val).2)
      invFun := fun p ↦ ⟨eTot.symm (p.1.val, p.2), by
        have hp := p.1.property
        change Nat.Coprime (Nat.gcd ((eTot (eTot.symm (p.1.val, p.2))).1.1).val
          ((eTot (eTot.symm (p.1.val, p.2))).1.2).val) q
        simpa [eTot.apply_symm_apply] using hp⟩
      left_inv := fun v ↦ Subtype.ext (eTot.left_inv v.val)
      right_inv := fun p ↦ by ext <;> simp [eTot.apply_symm_apply] }
  have hcard_num :
      (Finset.univ.filter fun v : Fin n → ZMod q ↦ phase1Good st hk1 v).card =
        (Finset.univ.filter fun ab : ZMod q × ZMod q ↦
            Nat.Coprime (Nat.gcd ab.1.val ab.2.val) q).card *
          Fintype.card ({j : Fin n // j ≠ i0 ∧ j ≠ i1} → ZMod q) := by
    rw [← Fintype.card_subtype, Fintype.card_congr hfilter, Fintype.card_prod, Fintype.card_subtype]
  have hcard_den :
      Fintype.card (Fin n → ZMod q) =
        Fintype.card (ZMod q × ZMod q) *
          Fintype.card ({j : Fin n // j ≠ i0 ∧ j ≠ i1} → ZMod q) := by
    rw [Fintype.card_congr eTot, Fintype.card_prod]
  rw [hcard_num, hcard_den]
  push_cast
  have hrest_pos : (0 : ℝ) < Fintype.card ({j : Fin n // j ≠ i0 ∧ j ≠ i1} → ZMod q) := by
    exact_mod_cast Fintype.card_pos
  rw [mul_div_mul_right _ _ hrest_pos.ne']
  have hden : (Fintype.card (ZMod q × ZMod q) : ℝ) = (q : ℝ) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card]; push_cast; ring
  rw [hden]
  exact three_fifths_le_prob_gcd_pair_coprime q

private lemma card_phase2_good_eq {n q : ℕ} [NeZero q] (st : ExtractState n q)
    (hk : st.k < n) (hdet : st.U.det = 1) :
    ((Finset.univ.filter fun v : Fin n → ZMod q ↦ phase2Good st hk v).card : ℝ) /
        (Fintype.card (Fin n → ZMod q) : ℝ) =
      (Nat.totient q : ℝ) / q := by
  let i0 : Fin n := ⟨st.k, hk⟩
  let eU := vecMulEquiv st.U hdet (q := q)
  let eS := coordSingleEquiv i0 (q := q)
  let eTot := eU.trans eS
  have hfilter :
      {v : Fin n → ZMod q // phase2Good st hk v} ≃
        {x : ZMod q // Nat.Coprime x.val q} × ({j : Fin n // j ≠ i0} → ZMod q) :=
    { toFun := fun v ↦ (⟨(eTot v.val).1, v.property⟩, (eTot v.val).2)
      invFun := fun p ↦ ⟨eTot.symm (p.1.val, p.2), by
        have hp := p.1.property
        change Nat.Coprime ((eTot (eTot.symm (p.1.val, p.2))).1).val q
        simpa [eTot.apply_symm_apply] using hp⟩
      left_inv := fun v ↦ Subtype.ext (eTot.left_inv v.val)
      right_inv := fun p ↦ by ext <;> simp [eTot.apply_symm_apply] }
  have hcard_num :
      (Finset.univ.filter fun v : Fin n → ZMod q ↦ phase2Good st hk v).card =
        (Finset.univ.filter fun x : ZMod q ↦ Nat.Coprime x.val q).card *
          Fintype.card ({j : Fin n // j ≠ i0} → ZMod q) := by
    rw [← Fintype.card_subtype, Fintype.card_congr hfilter, Fintype.card_prod, Fintype.card_subtype]
  have hcard_den :
      Fintype.card (Fin n → ZMod q) =
        Fintype.card (ZMod q) * Fintype.card ({j : Fin n // j ≠ i0} → ZMod q) := by
    rw [Fintype.card_congr eTot, Fintype.card_prod]
  rw [hcard_num, hcard_den]
  push_cast
  have hrest_pos : (0 : ℝ) < Fintype.card ({j : Fin n // j ≠ i0} → ZMod q) := by
    exact_mod_cast Fintype.card_pos
  rw [mul_div_mul_right _ _ hrest_pos.ne', ZMod.card]
  exact prob_coprime_zmod_eq q

end UniformCounting

section AdaptiveChernoff

private def phase1StepInd {n q : ℕ} (st : ExtractState n q) (v : Fin n → ZMod q) : ℕ :=
  if hk1 : st.k + 1 < n then
    if phase1Good st hk1 v then 1 else 0
  else 1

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
      have hk_step_le :
          (extractStep st start (A 0)).k ≤ (extractFoldAux n q start (m + 1) A st).k :=
        extractFoldAux_k_mono m _ _
      have hmono_step := extractStep_k_mono st start (A 0)
      have hlt_st : st.k + 1 < n := by omega
      have hih := countPhase1_eq_diff_of_lt m (start + 1) (fun i ↦ A i.succ)
        (extractStep st start (A 0)) hfin
      by_cases hgood : phase1Good st hlt_st (A 0)
      · have hstep_eq := extractStep_phase1_eq st start (A 0) hlt_st hgood
        have hind : phase1StepInd st (A 0) = 1 := by
          dsimp only [phase1StepInd]; split_ifs; rfl
        have hstep_k : (extractStep st start (A 0)).k = st.k + 1 := by rw [hstep_eq]
        have hfold_eq : (extractFoldAux n q start (m + 1) A st).k =
            (extractFoldAux n q (start + 1) m (fun i ↦ A i.succ)
              (extractStep st start (A 0))).k := rfl
        rw [hstep_k] at hk_step_le
        rw [countPhase1, hind, hih, hstep_k, hfold_eq]
        omega
      · have hstep_eq : extractStep st start (A 0) = st := by
          dsimp only [extractStep]; simp [hlt_st, hgood]
        have hind : phase1StepInd st (A 0) = 0 := by
          dsimp only [phase1StepInd]; split_ifs; rfl
        have hk_step_le' : st.k ≤ (extractFoldAux n q (start + 1) m (fun i ↦ A i.succ) st).k := by
          have := hk_step_le
          rwa [extractFoldAux, hstep_eq] at this
        have hfold_eq : (extractFoldAux n q start (m + 1) A st).k =
            (extractFoldAux n q (start + 1) m (fun i ↦ A i.succ) st).k := by
          rw [extractFoldAux, hstep_eq]
        rw [countPhase1, hind, hih, hstep_eq, hfold_eq]
        omega

private lemma phase1_one_step_exp_le {n q : ℕ} [NeZero q] (st : ExtractState n q)
    (hdet : st.U.det = 1) :
    (∑ v : Fin n → ZMod q, Real.exp (-(phase1StepInd st v : ℝ))) /
        (Fintype.card (Fin n → ZMod q) : ℝ) ≤
      5 / 8 := by
  have hexp_neg1 : Real.exp (-1) ≤ 3 / 8 := by
    have hgt : (8 / 3 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    rw [Real.exp_neg]
    exact (inv_le_iff_one_le_mul₀ (Real.exp_pos 1)).mpr (by linarith)
  have hden_pos : (0 : ℝ) < Fintype.card (Fin n → ZMod q) := by exact_mod_cast Fintype.card_pos
  by_cases hk1 : st.k + 1 < n
  · have hsum :
        (∑ v : Fin n → ZMod q, Real.exp (-(phase1StepInd st v : ℝ))) =
          ((Finset.univ.filter fun v ↦ phase1Good st hk1 v).card : ℝ) * Real.exp (-1) +
            (((Finset.univ : Finset (Fin n → ZMod q)).card -
              (Finset.univ.filter fun v ↦ phase1Good st hk1 v).card : ℕ) : ℝ) := by
      have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n → ZMod q))
        (fun v ↦ phase1Good st hk1 v) (fun v ↦ Real.exp (-(phase1StepInd st v : ℝ)))
      have hs1 : ∑ v ∈ Finset.univ.filter (fun v ↦ phase1Good st hk1 v),
          Real.exp (-(phase1StepInd st v : ℝ)) =
            ((Finset.univ.filter fun v ↦ phase1Good st hk1 v).card : ℝ) * Real.exp (-1) := by
        calc ∑ v ∈ Finset.univ.filter (fun v ↦ phase1Good st hk1 v),
              Real.exp (-(phase1StepInd st v : ℝ))
            = ∑ _v ∈ Finset.univ.filter (fun v ↦ phase1Good st hk1 v), Real.exp (-1) := by
                refine Finset.sum_congr rfl fun v hv ↦ ?_
                simp only [Finset.mem_filter] at hv
                have h1 : phase1StepInd st v = 1 := by
                  dsimp only [phase1StepInd]
                  split_ifs <;> first | rfl | exact absurd hv.2 ‹_›
                rw [h1]; simp
          _ = ((Finset.univ.filter fun v ↦ phase1Good st hk1 v).card : ℝ) * Real.exp (-1) := by
                rw [Finset.sum_const, nsmul_eq_mul]
      have hs2 : ∑ v ∈ Finset.univ.filter (fun v ↦ ¬ phase1Good st hk1 v),
          Real.exp (-(phase1StepInd st v : ℝ)) =
            (((Finset.univ : Finset (Fin n → ZMod q)).card -
              (Finset.univ.filter fun v ↦ phase1Good st hk1 v).card : ℕ) : ℝ) := by
        have hcomp : Finset.univ.filter (fun v : Fin n → ZMod q ↦ ¬ phase1Good st hk1 v) =
            Finset.univ \ Finset.univ.filter (fun v ↦ phase1Good st hk1 v) := by
          ext v; simp
        have hsum1 : ∑ v ∈ Finset.univ.filter (fun v ↦ ¬ phase1Good st hk1 v),
            Real.exp (-(phase1StepInd st v : ℝ)) =
            ((Finset.univ.filter (fun v : Fin n → ZMod q ↦ ¬ phase1Good st hk1 v)).card : ℝ) := by
          calc ∑ v ∈ Finset.univ.filter (fun v ↦ ¬ phase1Good st hk1 v),
                Real.exp (-(phase1StepInd st v : ℝ))
              = ∑ _v ∈ Finset.univ.filter (fun v ↦ ¬ phase1Good st hk1 v), (1 : ℝ) := by
                  refine Finset.sum_congr rfl fun v hv ↦ ?_
                  simp only [Finset.mem_filter] at hv
                  have h0 : phase1StepInd st v = 0 := by
                    dsimp only [phase1StepInd]
                    split_ifs <;> first | rfl | exact absurd ‹_› hv.2
                  rw [h0]; simp
            _ = _ := by simp
        rw [hsum1, hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      rw [← hsplit, hs1, hs2]
    let p := ((Finset.univ.filter fun v : Fin n → ZMod q ↦ phase1Good st hk1 v).card : ℝ) /
      (Fintype.card (Fin n → ZMod q) : ℝ)
    have hp_ge : 3 / 5 ≤ p := card_phase1_good_ge st hk1 hdet
    have hle_card : (Finset.univ.filter fun v : Fin n → ZMod q ↦ phase1Good st hk1 v).card ≤
        Finset.univ.card := Finset.card_le_univ _
    have hval :
        (∑ v : Fin n → ZMod q, Real.exp (-(phase1StepInd st v : ℝ))) /
            (Fintype.card (Fin n → ZMod q) : ℝ) =
          1 - p * (1 - Real.exp (-1)) := by
      rw [hsum, Nat.cast_sub hle_card]
      simp only [Finset.card_univ]
      dsimp only [p]
      field_simp [hden_pos.ne']
      ring
    rw [hval]
    have h1me : 5 / 8 ≤ 1 - Real.exp (-1) := by linarith
    have hp_nn : 0 ≤ p := by positivity
    nlinarith
  · have hsum :
        (∑ v : Fin n → ZMod q, Real.exp (-(phase1StepInd st v : ℝ))) =
          (Fintype.card (Fin n → ZMod q) : ℝ) * Real.exp (-1) := by
      rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp [phase1StepInd, hk1]
    rw [hsum, mul_div_cancel_left₀ _ hden_pos.ne']
    linarith

private lemma phase1_exp_moment_le {n q : ℕ} [NeZero q] :
    ∀ (m start : ℕ) (st : ExtractState n q), st.U.det = 1 →
      (∑ A : Fin m → Fin n → ZMod q, Real.exp (-(countPhase1 n q start m A st : ℝ))) /
          (Fintype.card (Fin n → ZMod q) : ℝ) ^ m ≤
        (5 / 8 : ℝ) ^ m
  | 0, _, _, _ => by simp [countPhase1]
  | m + 1, start, st, hdet => by
      let V := Fin n → ZMod q
      let eCons : V × (Fin m → V) ≃ (Fin (m + 1) → V) := Fin.consEquiv (fun _ : Fin (m + 1) ↦ V)
      have hcard_pos : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
      have hsum :
          ∑ A : Fin (m + 1) → V, Real.exp (-(countPhase1 n q start (m + 1) A st : ℝ)) =
            ∑ v₀ : V, Real.exp (-(phase1StepInd st v₀ : ℝ)) *
              ∑ As : Fin m → V,
                Real.exp (-(countPhase1 n q (start + 1) m As (extractStep st start v₀) : ℝ)) := by
        have hstep :
            ∑ p : V × (Fin m → V),
                Real.exp (-(phase1StepInd st p.1 : ℝ)) *
                  Real.exp
                    (-(countPhase1 n q (start + 1) m p.2 (extractStep st start p.1) : ℝ)) =
              ∑ A : Fin (m + 1) → V, Real.exp (-(countPhase1 n q start (m + 1) A st : ℝ)) := by
          refine Fintype.sum_equiv eCons _ _ fun p ↦ ?_
          dsimp only [eCons, Fin.consEquiv, Equiv.coe_fn_mk]
          simp only [countPhase1, Nat.cast_add, neg_add, Real.exp_add, Fin.cons_zero, Fin.cons_succ]
        rw [← hstep, Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum]
      have hinner (v₀ : V) :
          ∑ As : Fin m → V,
              Real.exp (-(countPhase1 n q (start + 1) m As (extractStep st start v₀) : ℝ)) ≤
            (5 / 8 : ℝ) ^ m * (Fintype.card V : ℝ) ^ m := by
        have hstep_det := extractStep_det_one st start v₀ hdet
        have ih := phase1_exp_moment_le m (start + 1) (extractStep st start v₀) hstep_det
        rwa [div_le_iff₀ (pow_pos hcard_pos m)] at ih
      calc
        (∑ A : Fin (m + 1) → V, Real.exp (-(countPhase1 n q start (m + 1) A st : ℝ))) /
            (Fintype.card V : ℝ) ^ (m + 1)
            ≤ (∑ v₀ : V, Real.exp (-(phase1StepInd st v₀ : ℝ)) *
                ((5 / 8 : ℝ) ^ m * (Fintype.card V : ℝ) ^ m)) /
              (Fintype.card V : ℝ) ^ (m + 1) := by
              rw [hsum]
              gcongr with v₀
              exact hinner v₀
        _ = ((∑ v₀ : V, Real.exp (-(phase1StepInd st v₀ : ℝ))) / (Fintype.card V : ℝ)) *
              (5 / 8 : ℝ) ^ m := by
              rw [← Finset.sum_mul, pow_succ']
              field_simp [hcard_pos.ne']
        _ ≤ (5 / 8 : ℝ) * (5 / 8 : ℝ) ^ m :=
              mul_le_mul_of_nonneg_right (phase1_one_step_exp_le st hdet) (by positivity)
        _ = (5 / 8 : ℝ) ^ (m + 1) := by rw [pow_succ']

private lemma five_eighths_le_exp_neg_five_sixteenths :
    (5 / 8 : ℝ) ≤ Real.exp (-(5 / 16 : ℝ)) := by
  have hexp5 : Real.exp 5 ≤ (8 / 5 : ℝ) ^ 16 := by
    have he1 : Real.exp 1 ≤ 2.72 := Real.exp_one_lt_d9.le.trans (by norm_num)
    calc Real.exp 5 = Real.exp 1 ^ 5 := by simp
      _ ≤ 2.72 ^ 5 := by gcongr
      _ ≤ (8 / 5 : ℝ) ^ 16 := by norm_num
  have h16 : (5 / 8 : ℝ) ^ 16 * Real.exp 5 ≤ 1 := by
    calc (5 / 8 : ℝ) ^ 16 * Real.exp 5
        ≤ (5 / 8 : ℝ) ^ 16 * (8 / 5 : ℝ) ^ 16 := by gcongr
      _ = 1 := by norm_num
  have hpow : ((5 / 8 : ℝ) * Real.exp (5 / 16)) ^ 16 ≤ 1 ^ 16 := by
    rw [mul_pow, ← Real.exp_natCast_mul]
    have hmul : (16 : ℕ) * (5 / 16 : ℝ) = 5 := by norm_num
    rw [hmul, one_pow]
    exact h16
  have hmul : (5 / 8 : ℝ) * Real.exp (5 / 16) ≤ 1 :=
    le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
  exact hmul

private lemma phase1_fail_prob_le {n q m₁ : ℕ} [NeZero q] (_hn : 1 ≤ n) {t₁ : ℝ} (ht₁ : 4 ≤ t₁)
    (hm₁ : t₁ * n ≤ m₁) :
    ((Finset.univ.filter fun A : Fin m₁ → Fin n → ZMod q ↦
        (extractFoldAux n q 0 m₁ A (initExtractState n q)).k + 1 < n).card : ℝ) /
      (Fintype.card (Fin n → ZMod q) : ℝ) ^ m₁ ≤ Real.exp (-t₁ * n / 16) := by
  let V := Fin n → ZMod q
  have hcard_pos : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  let B := Finset.univ.filter fun A : Fin m₁ → V ↦
    (extractFoldAux n q 0 m₁ A (initExtractState n q)).k + 1 < n
  have hterm : ∀ A ∈ B, Real.exp (-(n : ℝ)) ≤
      Real.exp (-(countPhase1 n q 0 m₁ A (initExtractState n q) : ℝ)) := by
    intro A hA
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, B] at hA
    rw [countPhase1_eq_diff_of_lt m₁ 0 A _ hA]
    simp only [initExtractState, Nat.sub_zero]
    exact Real.exp_le_exp.mpr (by exact_mod_cast Int.neg_le_neg (by omega :
      ((extractFoldAux n q 0 m₁ A (initExtractState n q)).k : ℤ) ≤ n))
  have hsum_B : ∑ _A ∈ B, Real.exp (-(n : ℝ)) ≤
      ∑ A ∈ B, Real.exp (-(countPhase1 n q 0 m₁ A (initExtractState n q) : ℝ)) :=
    Finset.sum_le_sum fun A hA ↦ hterm A hA
  have hsum_all : ∑ A ∈ B, Real.exp (-(countPhase1 n q 0 m₁ A (initExtractState n q) : ℝ)) ≤
      ∑ A : Fin m₁ → V, Real.exp (-(countPhase1 n q 0 m₁ A (initExtractState n q) : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) (fun _ _ _ ↦ (Real.exp_pos _).le)
  have hmarkov : (B.card : ℝ) * Real.exp (-(n : ℝ)) / (Fintype.card V : ℝ) ^ m₁ ≤
      (5 / 8 : ℝ) ^ m₁ := by
    calc (B.card : ℝ) * Real.exp (-(n : ℝ)) / (Fintype.card V : ℝ) ^ m₁
        = (∑ _A ∈ B, Real.exp (-(n : ℝ))) / (Fintype.card V : ℝ) ^ m₁ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (∑ A ∈ B, Real.exp (-(countPhase1 n q 0 m₁ A (initExtractState n q) : ℝ))) /
            (Fintype.card V : ℝ) ^ m₁ := div_le_div_of_nonneg_right hsum_B (by positivity)
      _ ≤ (∑ A : Fin m₁ → V,
              Real.exp (-(countPhase1 n q 0 m₁ A (initExtractState n q) : ℝ))) /
            (Fintype.card V : ℝ) ^ m₁ := div_le_div_of_nonneg_right hsum_all (by positivity)
      _ ≤ (5 / 8 : ℝ) ^ m₁ := phase1_exp_moment_le m₁ 0 (initExtractState n q) Matrix.det_one
  have hexp_pow : (5 / 8 : ℝ) ^ m₁ * Real.exp n ≤ Real.exp (-t₁ * n / 16) := by
    calc (5 / 8 : ℝ) ^ m₁ * Real.exp n
        ≤ (Real.exp (-(5 / 16 : ℝ))) ^ m₁ * Real.exp n := by
          gcongr; exact five_eighths_le_exp_neg_five_sixteenths
      _ = Real.exp (-(5 / 16 : ℝ) * m₁ + n) := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-t₁ * n / 16) := by
          refine Real.exp_le_exp.mpr ?_
          have hm₁_n : (4 : ℝ) * n ≤ m₁ := by nlinarith
          nlinarith
  calc (B.card : ℝ) / (Fintype.card V : ℝ) ^ m₁
      = ((B.card : ℝ) * Real.exp (-(n : ℝ)) / (Fintype.card V : ℝ) ^ m₁) * Real.exp n := by
        rw [Real.exp_neg]; field_simp [Real.exp_pos (n : ℝ) |>.ne']
    _ ≤ (5 / 8 : ℝ) ^ m₁ * Real.exp n := by gcongr
    _ ≤ Real.exp (-t₁ * n / 16) := hexp_pow

private lemma phase2_fail_prob_ind {n q : ℕ} [NeZero q] :
    ∀ (m start : ℕ) (st : ExtractState n q), st.U.det = 1 → n ≤ st.k + 1 →
      ((Finset.univ.filter fun A : Fin m → Fin n → ZMod q ↦
          (extractFoldAux n q start m A st).k < n).card : ℝ) /
        (Fintype.card (Fin n → ZMod q) : ℝ) ^ m ≤
        (1 - (Nat.totient q : ℝ) / q) ^ m
  | 0, _, st, _, hk => by
      by_cases hkn : st.k < n <;> simp [extractFoldAux, hkn]
  | m + 1, start, st, hdet, hk => by
      let V := Fin n → ZMod q
      have hcard_pos : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
      by_cases hfull : n ≤ st.k
      · have hzero : (Finset.univ.filter fun A : Fin (m + 1) → V ↦
            (extractFoldAux n q start (m + 1) A st).k < n).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro A _; simp only [not_lt]
          exact hfull.trans (extractFoldAux_k_mono (m + 1) A st)
        rw [hzero, Nat.cast_zero, zero_div]
        refine pow_nonneg ?_ _
        have htot : (Nat.totient q : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
        have hqpos : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
        linarith [(div_le_one hqpos).mpr htot]
      · have hkn : st.k < n := by omega
        let eCons : V × (Fin m → V) ≃ (Fin (m + 1) → V) := Fin.consEquiv (fun _ : Fin (m + 1) ↦ V)
        have hcard_le :
            (Finset.univ.filter fun A : Fin (m + 1) → V ↦
                (extractFoldAux n q start (m + 1) A st).k < n).card ≤
              ∑ v₀ ∈ Finset.univ.filter (fun v : V ↦ ¬ phase2Good st hkn v),
                (Finset.univ.filter fun As : Fin m → V ↦
                  (extractFoldAux n q (start + 1) m As (extractStep st start v₀)).k < n).card := by
          have hsub :
              (Finset.univ.filter fun A : Fin (m + 1) → V ↦
                  (extractFoldAux n q start (m + 1) A st).k < n).card =
                ∑ v₀ : V, (Finset.univ.filter fun As : Fin m → V ↦
                  (extractFoldAux n q (start + 1) m As (extractStep st start v₀)).k < n).card := by
            let eF : {A : Fin (m + 1) → V //
                  (extractFoldAux n q start (m + 1) A st).k < n} ≃
                Σ v₀ : V, {As : Fin m → V //
                  (extractFoldAux n q (start + 1) m As (extractStep st start v₀)).k < n} :=
              { toFun := fun A ↦ ⟨A.val 0, ⟨fun i ↦ A.val i.succ, A.property⟩⟩
                invFun := fun p ↦ ⟨eCons (p.fst, p.snd.val), by
                  have h := p.snd.property
                  dsimp only [eCons] at *
                  simpa [extractFoldAux] using h⟩
                left_inv := fun A ↦ Subtype.ext (eCons.right_inv A.val)
                right_inv := fun p ↦ by
                  rcases p with ⟨v₀, ⟨As, h⟩⟩
                  refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
                  funext i; simp [eCons] }
            rw [← Fintype.card_subtype, Fintype.card_congr eF, Fintype.card_sigma]
            refine Finset.sum_congr rfl fun v₀ _ ↦ Fintype.card_subtype _
          rw [hsub]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun v : V ↦ ¬ phase2Good st hkn v)]
          have h0 : ∑ v₀ ∈ Finset.univ.filter (fun v : V ↦ ¬ ¬ phase2Good st hkn v),
              (Finset.univ.filter fun As : Fin m → V ↦
                (extractFoldAux n q (start + 1) m As
                  (extractStep st start v₀)).k < n).card = 0 := by
            refine Finset.sum_eq_zero fun v₀ hv₀ ↦ ?_
            simp only [Finset.mem_filter, not_not] at hv₀
            have hk_step : (extractStep st start v₀).k = n := by
              have hnot1 : ¬ st.k + 1 < n := by omega
              rw [extractStep_phase2_eq st start v₀ hnot1 hkn hv₀.2]
              dsimp only
              omega
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro As _; simp only [not_lt]
            exact hk_step.ge.trans (extractFoldAux_k_mono m As (extractStep st start v₀))
          rw [h0, add_zero]
        have hih_step : ∀ v₀ : V, ¬ phase2Good st hkn v₀ →
            ((Finset.univ.filter fun As : Fin m → V ↦
                (extractFoldAux n q (start + 1) m As (extractStep st start v₀)).k < n).card : ℝ) /
              (Fintype.card V : ℝ) ^ m ≤ (1 - (Nat.totient q : ℝ) / q) ^ m := by
          intro v₀ hv₀
          have hnot1 : ¬ st.k + 1 < n := by omega
          have heq_step : extractStep st start v₀ = st := by
            dsimp only [extractStep]
            simp only [hnot1, ↓reduceDIte, hkn, hv₀, ↓reduceIte]
          rw [heq_step]
          exact phase2_fail_prob_ind m (start + 1) st hdet hk
        have hfrac_bad :
            ((Finset.univ.filter fun v : V ↦ ¬ phase2Good st hkn v).card : ℝ) /
              (Fintype.card V : ℝ) = 1 - (Nat.totient q : ℝ) / q := by
          have hcomp : Finset.univ.filter (fun v : V ↦ ¬ phase2Good st hkn v) =
              Finset.univ \ Finset.univ.filter (fun v : V ↦ phase2Good st hkn v) := by
            ext v; simp
          rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
          rw [Nat.cast_sub (Finset.card_le_univ _), sub_div,
            div_self hcard_pos.ne', card_phase2_good_eq st hkn hdet]
        calc ((Finset.univ.filter fun A : Fin (m + 1) → V ↦
                (extractFoldAux n q start (m + 1) A st).k < n).card : ℝ) /
              (Fintype.card V : ℝ) ^ (m + 1)
            ≤ (∑ v₀ ∈ Finset.univ.filter (fun v : V ↦ ¬ phase2Good st hkn v),
                ((Finset.univ.filter fun As : Fin m → V ↦
                  (extractFoldAux n q (start + 1) m As
                    (extractStep st start v₀)).k < n).card : ℝ)) /
                (Fintype.card V : ℝ) ^ (m + 1) := by
              gcongr; exact_mod_cast hcard_le
          _ ≤ (∑ _v₀ ∈ Finset.univ.filter (fun v : V ↦ ¬ phase2Good st hkn v),
                ((1 - (Nat.totient q : ℝ) / q) ^ m * (Fintype.card V : ℝ) ^ m)) /
                (Fintype.card V : ℝ) ^ (m + 1) := by
              gcongr with v₀ hv₀
              simp only [Finset.mem_filter] at hv₀
              exact (div_le_iff₀ (pow_pos hcard_pos m)).mp (hih_step v₀ hv₀.2)
          _ = (((Finset.univ.filter fun v : V ↦ ¬ phase2Good st hkn v).card : ℝ) /
                (Fintype.card V : ℝ)) * (1 - (Nat.totient q : ℝ) / q) ^ m := by
              rw [Finset.sum_const, nsmul_eq_mul, pow_succ']
              field_simp [hcard_pos.ne']
          _ = (1 - (Nat.totient q : ℝ) / q) ^ (m + 1) := by rw [hfrac_bad, pow_succ']

private def finSplitEquiv {α : Type*} (a b : ℕ) :
    (Fin (a + b) → α) ≃ (Fin a → α) × (Fin b → α) where
  toFun f := (fun i ↦ f (Fin.castAdd b i), fun j ↦ f (Fin.natAdd a j))
  invFun p := Fin.append p.1 p.2
  left_inv f := by
    funext i
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  right_inv p := by
    ext i <;> simp [Fin.append_left, Fin.append_right]

private lemma card_filter_prod_le {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] (P : α → β → Prop) [∀ a, DecidablePred (P a)]
    (A : Finset α) {b₁ b₂ : ℝ} (hb₂_nn : 0 ≤ b₂)
    (hb₁ : (A.card : ℝ) / (Fintype.card α : ℝ) ≤ b₁)
    (hb₂ : ∀ a ∉ A, ((Finset.univ.filter fun b : β ↦ P a b).card : ℝ) /
      (Fintype.card β : ℝ) ≤ b₂) :
    ((Finset.univ.filter fun p : α × β ↦ P p.1 p.2).card : ℝ) /
      ((Fintype.card α : ℝ) * (Fintype.card β : ℝ)) ≤ b₁ + b₂ := by
  have hcard_a : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hcard_b : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  have hsplit : (Finset.univ.filter fun p : α × β ↦ P p.1 p.2).card =
      ∑ a : α, (Finset.univ.filter fun b : β ↦ P a b).card := by
    let e : {p : α × β // P p.1 p.2} ≃ Σ a : α, {b : β // P a b} :=
      { toFun := fun p ↦ ⟨p.val.1, ⟨p.val.2, p.property⟩⟩
        invFun := fun q ↦ ⟨(q.fst, q.snd.val), q.snd.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun a _ ↦ Fintype.card_subtype _
  let f : α → ℝ := fun a ↦ ((Finset.univ.filter fun b : β ↦ P a b).card : ℝ)
  have hcast : ((Finset.univ.filter fun p : α × β ↦ P p.1 p.2).card : ℝ) = ∑ a : α, f a := by
    rw [hsplit]; push_cast; rfl
  classical
  have hs1 : ∑ a ∈ Finset.univ.filter (· ∈ A), f a ≤ (A.card : ℝ) * (Fintype.card β : ℝ) := by
    calc ∑ a ∈ Finset.univ.filter (· ∈ A), f a
        ≤ ∑ _a ∈ Finset.univ.filter (· ∈ A), (Fintype.card β : ℝ) := by
          gcongr with a
          dsimp only [f]
          exact_mod_cast (Finset.card_le_univ _)
      _ = ((Finset.univ.filter (· ∈ A)).card : ℝ) * (Fintype.card β : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (A.card : ℝ) * (Fintype.card β : ℝ) := by simp
  have hs2 : ∑ a ∈ Finset.univ.filter (· ∉ A), f a ≤
      (Fintype.card α : ℝ) * (b₂ * (Fintype.card β : ℝ)) := by
    calc ∑ a ∈ Finset.univ.filter (· ∉ A), f a
        ≤ ∑ _a ∈ Finset.univ.filter (· ∉ A), (b₂ * (Fintype.card β : ℝ)) := by
          gcongr with a ha
          simp only [Finset.mem_filter] at ha
          exact (div_le_iff₀ hcard_b).mp (hb₂ a ha.2)
      _ ≤ ∑ _a : α, (b₂ * (Fintype.card β : ℝ)) :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ mul_nonneg hb₂_nn hcard_b.le)
      _ = (Fintype.card α : ℝ) * (b₂ * (Fintype.card β : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsum_cast : ∑ a : α, f a =
      ∑ a ∈ Finset.univ.filter (· ∈ A), f a + ∑ a ∈ Finset.univ.filter (· ∉ A), f a :=
    (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset α) (· ∈ A) f).symm
  rw [hcast, hsum_cast]
  calc (∑ a ∈ Finset.univ.filter (· ∈ A), f a + ∑ a ∈ Finset.univ.filter (· ∉ A), f a) /
        ((Fintype.card α : ℝ) * (Fintype.card β : ℝ))
      ≤ ((A.card : ℝ) * (Fintype.card β : ℝ) +
          (Fintype.card α : ℝ) * (b₂ * (Fintype.card β : ℝ))) /
          ((Fintype.card α : ℝ) * (Fintype.card β : ℝ)) := by gcongr
    _ = (A.card : ℝ) / (Fintype.card α : ℝ) + b₂ := by field_simp [hcard_a.ne', hcard_b.ne']
    _ ≤ b₁ + b₂ := by linarith

private lemma one_sub_totient_pow_le {q m₂ : ℕ} (hq : 25 ≤ q) {t₂ : ℝ} (_ht₂ : 1 ≤ t₂)
    (hm₂ : t₂ * Real.log (Real.log q) ≤ m₂) :
    (1 - (Nat.totient q : ℝ) / q) ^ m₂ ≤ Real.exp (-t₂ / 4) := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have htot_le : (Nat.totient q : ℝ) / q ≤ 1 :=
    (div_le_one hq_pos).mpr (by exact_mod_cast Nat.totient_le q)
  have hbase_nn : 0 ≤ 1 - (Nat.totient q : ℝ) / q := by linarith
  have htot_ge : 1 / (4 * Real.log (Real.log q)) ≤ (Nat.totient q : ℝ) / q :=
    inv_four_log_log_le_totient_div hq
  have hloglog_pos : 0 < Real.log (Real.log (q : ℝ)) := by
    have he1 : Real.exp 1 < 25 := by linarith [Real.exp_one_lt_d9]
    have hq25 : Real.exp 1 < q := he1.trans_le (by exact_mod_cast hq)
    exact Real.log_pos ((Real.lt_log_iff_exp_lt hq_pos).mpr hq25)
  have hmul_ge : t₂ / 4 ≤ ((Nat.totient q : ℝ) / q) * m₂ := by
    calc t₂ / 4
        = (1 / (4 * Real.log (Real.log q))) * (t₂ * Real.log (Real.log q)) := by
          field_simp [hloglog_pos.ne']
      _ ≤ ((Nat.totient q : ℝ) / q) * m₂ := by gcongr
  calc (1 - (Nat.totient q : ℝ) / q) ^ m₂
      ≤ (Real.exp (-((Nat.totient q : ℝ) / q))) ^ m₂ := by
        gcongr
        linarith [Real.add_one_le_exp (-((Nat.totient q : ℝ) / q))]
    _ = Real.exp (-(((Nat.totient q : ℝ) / q) * m₂)) := by
        rw [← Real.exp_natCast_mul]; ring_nf
    _ ≤ Real.exp (-t₂ / 4) := Real.exp_le_exp.mpr (by linarith)

private def extractPrefixEquiv (n q m₁ m₂ m₀ : ℕ) (hm₀ : m₁ + m₂ ≤ m₀) :
    (Fin m₀ → Fin n → ZMod q) ≃
      ((Fin m₁ → Fin n → ZMod q) × (Fin m₂ → Fin n → ZMod q)) ×
        (Fin (m₀ - (m₁ + m₂)) → Fin n → ZMod q) :=
  let hr : m₁ + m₂ + (m₀ - (m₁ + m₂)) = m₀ := Nat.add_sub_of_le hm₀
  let eCast := Equiv.piCongrLeft' (fun _ ↦ Fin n → ZMod q) (finCongr hr.symm)
  (eCast.trans (finSplitEquiv (m₁ + m₂) (m₀ - (m₁ + m₂)))).trans
    (Equiv.prodCongr (finSplitEquiv m₁ m₂) (Equiv.refl _))

private lemma extractFoldAux_prefix_lt_of_lt {n q m₁ m₂ m₀ : ℕ} (hm₀ : m₁ + m₂ ≤ m₀)
    (A : Fin m₀ → Fin n → ZMod q)
    (hA : (extractFoldAux n q 0 m₀ A (initExtractState n q)).k < n) :
    (extractFoldAux n q m₁ m₂ (extractPrefixEquiv n q m₁ m₂ m₀ hm₀ A).1.2
      (extractFoldAux n q 0 m₁ (extractPrefixEquiv n q m₁ m₂ m₀ hm₀ A).1.1
        (initExtractState n q))).k < n := by
  let r := m₀ - (m₁ + m₂)
  have hr : m₁ + m₂ + r = m₀ := Nat.add_sub_of_le hm₀
  let eCast : (Fin m₀ → Fin n → ZMod q) ≃ (Fin (m₁ + m₂ + r) → Fin n → ZMod q) :=
    Equiv.piCongrLeft' (fun _ ↦ Fin n → ZMod q) (finCongr hr.symm)
  have heq0 : extractFoldAux n q 0 m₀ A (initExtractState n q) =
      extractFoldAux n q 0 (m₁ + m₂ + r) (eCast A) (initExtractState n q) := by
    refine extractFoldAux_congr hr.symm A (eCast A) (fun i ↦ ?_) _
    simp [eCast, Equiv.piCongrLeft']
  let eTot := extractPrefixEquiv n q m₁ m₂ m₀ hm₀
  have heq1 : eCast A = Fin.append (Fin.append (eTot A).1.1 (eTot A).1.2) (eTot A).2 := by
    have h1 := (finSplitEquiv (m₁ + m₂) r).left_inv (eCast A)
    have h2 := (finSplitEquiv m₁ m₂).left_inv ((finSplitEquiv (m₁ + m₂) r) (eCast A)).1
    calc eCast A = Fin.append ((finSplitEquiv (m₁ + m₂) r) (eCast A)).1
          ((finSplitEquiv (m₁ + m₂) r) (eCast A)).2 := h1.symm
      _ = Fin.append (Fin.append (eTot A).1.1 (eTot A).1.2) (eTot A).2 := by
          rw [← h2]; rfl
  rw [heq0, heq1, extractFoldAux_append, zero_add, extractFoldAux_append, zero_add] at hA
  exact lt_of_le_of_lt (extractFoldAux_k_mono r _ _) hA

private lemma phase12_fail_prob_le {q n m₁ m₂ : ℕ} [NeZero q]
    (hq : 25 ≤ q) (hn : 1 ≤ n) {t₁ t₂ : ℝ} (ht₁ : 4 ≤ t₁) (ht₂ : 1 ≤ t₂)
    (hm₁ : t₁ * n ≤ m₁) (hm₂ : t₂ * Real.log (Real.log q) ≤ m₂) :
    ((Finset.univ.filter fun p : (Fin m₁ → Fin n → ZMod q) × (Fin m₂ → Fin n → ZMod q) ↦
        (extractFoldAux n q m₁ m₂ p.2
          (extractFoldAux n q 0 m₁ p.1 (initExtractState n q))).k < n).card : ℝ) /
      ((Fintype.card (Fin m₁ → Fin n → ZMod q) : ℝ) *
        (Fintype.card (Fin m₂ → Fin n → ZMod q) : ℝ)) ≤
      Real.exp (-t₁ * n / 16) + Real.exp (-t₂ / 4) := by
  have hfin_pow1 : (Fintype.card (Fin m₁ → Fin n → ZMod q) : ℝ) =
      (Fintype.card (Fin n → ZMod q) : ℝ) ^ m₁ := by
    rw [Fintype.card_pi]; simp
  have hfin_pow2 : (Fintype.card (Fin m₂ → Fin n → ZMod q) : ℝ) =
      (Fintype.card (Fin n → ZMod q) : ℝ) ^ m₂ := by
    rw [Fintype.card_pi]; simp
  have hb₁ : ((Finset.univ.filter fun A₁ : Fin m₁ → Fin n → ZMod q ↦
      (extractFoldAux n q 0 m₁ A₁ (initExtractState n q)).k + 1 < n).card : ℝ) /
      (Fintype.card (Fin m₁ → Fin n → ZMod q) : ℝ) ≤ Real.exp (-t₁ * n / 16) := by
    rw [hfin_pow1]; exact phase1_fail_prob_le hn ht₁ hm₁
  have hb₂ : ∀ A₁ ∉ Finset.univ.filter (fun A₁ : Fin m₁ → Fin n → ZMod q ↦
      (extractFoldAux n q 0 m₁ A₁ (initExtractState n q)).k + 1 < n),
      ((Finset.univ.filter fun A₂ : Fin m₂ → Fin n → ZMod q ↦
          (extractFoldAux n q m₁ m₂ A₂
            (extractFoldAux n q 0 m₁ A₁ (initExtractState n q))).k < n).card : ℝ) /
        (Fintype.card (Fin m₂ → Fin n → ZMod q) : ℝ) ≤ Real.exp (-t₂ / 4) := by
    intro A₁ hA₁
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hA₁
    rw [hfin_pow2]
    have hdet1 : (extractFoldAux n q 0 m₁ A₁ (initExtractState n q)).U.det = 1 :=
      extractFoldAux_det_one m₁ A₁ _ Matrix.det_one
    exact (phase2_fail_prob_ind m₂ m₁ _ hdet1 hA₁).trans (one_sub_totient_pow_le hq ht₂ hm₂)
  exact card_filter_prod_le
    (fun A₁ A₂ ↦ (extractFoldAux n q m₁ m₂ A₂
      (extractFoldAux n q 0 m₁ A₁ (initExtractState n q))).k < n)
    (Finset.univ.filter fun A₁ : Fin m₁ → Fin n → ZMod q ↦
      (extractFoldAux n q 0 m₁ A₁ (initExtractState n q)).k + 1 < n)
    (Real.exp_pos _).le hb₁ hb₂

/-- Adaptive failure bound for `extractInvertibleSubmatrix`
([BrakerskiLangloisPeikertRegevStehle2013], Claim 2.13, p. 8): for `q ≥ 25`, `n ≥ 1`, `t₁ ≥ 4`,
`t₂ ≥ 1`, and `m₀ ≥ m₁ + m₂` with `m₁ ≥ t₁ n` and `m₂ ≥ t₂ ln ln q`, `extractInvertibleSubmatrix`
returns `none` with probability at most `exp (-t₁ n / 16) + exp (-t₂ / 4)`. -/
theorem prob_extractInvertibleSubmatrix_fail_le {q n m₁ m₂ m₀ : ℕ} [NeZero q]
    (hq : 25 ≤ q) (hn : 1 ≤ n) {t₁ t₂ : ℝ} (ht₁ : 4 ≤ t₁) (ht₂ : 1 ≤ t₂)
    (hm₁ : t₁ * n ≤ m₁) (hm₂ : t₂ * Real.log (Real.log q) ≤ m₂) (hm₀ : m₁ + m₂ ≤ m₀) :
    ((PMF.uniformOfFintype (Fin m₀ → Fin n → ZMod q)).toOuterMeasure
      {A | extractInvertibleSubmatrix m₀ n q A = none}).toReal ≤
      Real.exp (-t₁ * n / 16) + Real.exp (-t₂ / 4) := by
  have hnone_eq : {A : Fin m₀ → Fin n → ZMod q | extractInvertibleSubmatrix m₀ n q A = none} =
      {A | (extractFoldAux n q 0 m₀ A (initExtractState n q)).k < n} := by
    ext A
    change extractInvertibleSubmatrix m₀ n q A = none ↔
      (extractFoldAux n q 0 m₀ A (initExtractState n q)).k < n
    have hk_le := extractFoldAux_k_le (start := 0) m₀ A (initExtractState n q) (Nat.zero_le n)
    rw [← not_iff_not, not_lt, ← Ne.eq_def, extractInvertibleSubmatrix_ne_none_iff]
    omega
  rw [hnone_eq, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  let eTot := extractPrefixEquiv n q m₁ m₂ m₀ hm₀
  have hcard_le :
      (Finset.univ.filter fun A : Fin m₀ → Fin n → ZMod q ↦
          (extractFoldAux n q 0 m₀ A (initExtractState n q)).k < n).card ≤
        (Finset.univ.filter fun p : (Fin m₁ → Fin n → ZMod q) × (Fin m₂ → Fin n → ZMod q) ↦
          (extractFoldAux n q m₁ m₂ p.2
            (extractFoldAux n q 0 m₁ p.1 (initExtractState n q))).k < n).card *
          Fintype.card (Fin (m₀ - (m₁ + m₂)) → Fin n → ZMod q) := by
    rw [← Finset.card_univ (α := Fin (m₀ - (m₁ + m₂)) → Fin n → ZMod q), ← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun A ↦ eTot A) (fun A hA ↦ ?_)
      (fun A₁ _ A₂ _ h ↦ eTot.injective h)
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hA
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, extractFoldAux_prefix_lt_of_lt hm₀ A hA⟩, Finset.mem_univ _⟩)
  have hden_eq : Fintype.card (Fin m₀ → Fin n → ZMod q) =
      (Fintype.card (Fin m₁ → Fin n → ZMod q) * Fintype.card (Fin m₂ → Fin n → ZMod q)) *
        Fintype.card (Fin (m₀ - (m₁ + m₂)) → Fin n → ZMod q) := by
    rw [Fintype.card_congr eTot, Fintype.card_prod, Fintype.card_prod]
  have hcr_pos : (0 : ℝ) < Fintype.card (Fin (m₀ - (m₁ + m₂)) → Fin n → ZMod q) := by
    exact_mod_cast Fintype.card_pos
  have hdiv_r :
      ((Finset.univ.filter fun A : Fin m₀ → Fin n → ZMod q ↦
          (extractFoldAux n q 0 m₀ A (initExtractState n q)).k < n).card : ℝ) /
        (Fintype.card (Fin m₀ → Fin n → ZMod q) : ℝ) ≤
      ((Finset.univ.filter fun p : (Fin m₁ → Fin n → ZMod q) × (Fin m₂ → Fin n → ZMod q) ↦
          (extractFoldAux n q m₁ m₂ p.2
            (extractFoldAux n q 0 m₁ p.1 (initExtractState n q))).k < n).card : ℝ) /
        ((Fintype.card (Fin m₁ → Fin n → ZMod q) : ℝ) *
          (Fintype.card (Fin m₂ → Fin n → ZMod q) : ℝ)) := by
    rw [hden_eq]; push_cast
    rw [div_mul_eq_div_div, div_le_iff₀ hcr_pos]
    calc ((Finset.univ.filter fun A : Fin m₀ → Fin n → ZMod q ↦
            (extractFoldAux n q 0 m₀ A (initExtractState n q)).k < n).card : ℝ) /
          ((Fintype.card (Fin m₁ → Fin n → ZMod q) : ℝ) *
            (Fintype.card (Fin m₂ → Fin n → ZMod q) : ℝ))
        ≤ (((Finset.univ.filter fun p : (Fin m₁ → Fin n → ZMod q) × (Fin m₂ → Fin n → ZMod q) ↦
              (extractFoldAux n q m₁ m₂ p.2
                (extractFoldAux n q 0 m₁ p.1 (initExtractState n q))).k < n).card *
            Fintype.card (Fin (m₀ - (m₁ + m₂)) → Fin n → ZMod q) : ℕ) : ℝ) /
            ((Fintype.card (Fin m₁ → Fin n → ZMod q) : ℝ) *
              (Fintype.card (Fin m₂ → Fin n → ZMod q) : ℝ)) := by
          gcongr
      _ = _ := by push_cast; ring
  exact hdiv_r.trans (phase12_fail_prob_le hq hn ht₁ ht₂ hm₁ hm₂)

end AdaptiveChernoff

end Cslib.Crypto.LWE.CompositeNormalForm
