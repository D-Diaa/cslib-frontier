/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.Polynomial.InterlacingFamilies
public import CslibFrontier.Foundations.Data.Polynomial.Gegenbauer
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian

import CslibFrontier.Foundations.Algebra.Polynomial.RealRootSign
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real Roots, Interlacing, Christoffel Weights, and Spectral Bounds for Gegenbauer Polynomials

Analytic and spectral properties of the real Gegenbauer (ultraspherical) polynomials
`gegenbauer lam n` and their monic normalizations `monicGegenbauer lam n` for `0 < lam : ℝ` and
`n : ℕ`, advancing #17961 on top of `CslibFrontier.Foundations.Data.Polynomial.Gegenbauer`,
`CslibFrontier.Foundations.Algebra.Polynomial.InterlacingFamilies`, and
`CslibFrontier.Foundations.LinearAlgebra.Matrix.Tridiagonal`.

This module is library infrastructure without `CslibFrontierResults/` registration (tracked in
#17961).

## Main definitions

* `Cslib.ForMathlib.Polynomial.Gegenbauer.symmJacobiMatrix`: the `n × n` real symmetric
  tridiagonal Jacobi matrix with `0` diagonal and off-diagonal `m ↦ √(jacobiBeta lam m)`.
* `Cslib.ForMathlib.Polynomial.Gegenbauer.gegenbauerRoot`: the `i`-th smallest real root of
  `monicGegenbauer lam n` (`i : Fin n`) via `Cslib.InterlacingFamilies.orderedRoot`, strictly
  increasing for `0 < lam`.
* `Cslib.ForMathlib.Polynomial.Gegenbauer.christoffelWeight`: the Christoffel–Darboux
  weight `(∑ k < n, (k ! * (k + λ) / (2 λ)_k) * (C_k^{(λ)}(r))^2)⁻¹`.
* `Cslib.ForMathlib.Polynomial.Gegenbauer.largestRoot`: the maximal real root of
  `monicGegenbauer lam n` via `Cslib.InterlacingFamilies.maxRoot` (`0` when the root multiset is
  empty).

## Main results

* `Cslib.ForMathlib.Polynomial.Gegenbauer.isHermitian_symmJacobiMatrix`,
  `Cslib.ForMathlib.Polynomial.Gegenbauer.charpoly_symmJacobiMatrix`: Hermiticity of
  `symmJacobiMatrix lam n` and identification of its characteristic polynomial with
  `monicGegenbauer lam n`.
* `Cslib.ForMathlib.Polynomial.Gegenbauer.roots_card_monicGegenbauer`,
  `Cslib.ForMathlib.Polynomial.Gegenbauer.roots_card_gegenbauer`,
  `Cslib.ForMathlib.Polynomial.Gegenbauer.nodup_roots_monicGegenbauer`,
  `Cslib.ForMathlib.Polynomial.Gegenbauer.isRealRooted_monicGegenbauer`,
  `Cslib.ForMathlib.Polynomial.Gegenbauer.mem_Ioo_of_mem_roots_monicGegenbauer`: `n` simple real
  roots strictly inside `(-1, 1)` with reflection symmetry `roots_map_neg_gegenbauer`.
* `Cslib.ForMathlib.Polynomial.Gegenbauer.gegenbauerRoot_interlace`: strict interlacing between
  the roots of `monicGegenbauer lam n` and `monicGegenbauer lam (n + 1)`.
* `Cslib.ForMathlib.Polynomial.Gegenbauer.christoffelWeight_pos`,
  `Cslib.ForMathlib.Polynomial.Gegenbauer.sum_christoffelWeight_mul_gegenbauer`,
  `Cslib.ForMathlib.Polynomial.Gegenbauer.sum_christoffelWeight_mul_eval_eq`:
  positivity, discrete orthogonality, and finite-sum agreement across orders `n ≤ m` for
  `P.natDegree < 2 * n` (weighted-integral equality for Gaussian quadrature remains open in
  #17961).
* `Cslib.ForMathlib.Polynomial.Gegenbauer.largestRoot_le_two_mul_sqrt_jacobiBeta`,
  `Cslib.ForMathlib.Polynomial.Gegenbauer.two_mul_sqrt_jacobiBeta_mul_cos_le_largestRoot`,
  `Cslib.ForMathlib.Polynomial.Gegenbauer.cos_le_largestRoot_of_le_one`: Gershgorin upper bound
  and Rayleigh–Chebyshev lower bounds for `largestRoot lam (k + 1)`.
-/

public section

open Finset Polynomial
open Cslib.ForMathlib.Matrix
open scoped MatrixOrder

namespace Cslib.ForMathlib.Polynomial.Gegenbauer

section JacobiMatrix

/-- The `n × n` real symmetric tridiagonal Jacobi matrix of `monicGegenbauer lam`, with `0`
diagonal and superdiagonal/subdiagonal `m ↦ √(jacobiBeta lam m)`. -/
noncomputable def symmJacobiMatrix (lam : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  tridiagonal (fun m => √(jacobiBeta lam m)) 0 (fun m => √(jacobiBeta lam m)) n

/-- Entrywise specification of `symmJacobiMatrix`. -/
theorem symmJacobiMatrix_apply (lam : ℝ) (n : ℕ) (i j : Fin n) :
    symmJacobiMatrix lam n i j =
      if i.val = j.val then 0
      else if i.val + 1 = j.val then √(jacobiBeta lam i.val)
      else if j.val + 1 = i.val then √(jacobiBeta lam j.val)
      else 0 := by
  conv_lhs => unfold symmJacobiMatrix
  exact tridiagonal_apply _ _ _ _ _ _

/-- Positivity of `jacobiBeta lam m` for `0 < lam`. -/
theorem jacobiBeta_pos {lam : ℝ} (hlam : 0 < lam) (m : ℕ) : 0 < jacobiBeta lam m := by
  rw [jacobiBeta_def]
  positivity

private theorem four_mul_jacobiBeta {lam : ℝ} (hlam : 0 < lam) (m : ℕ) :
    4 * jacobiBeta lam m = 1 - lam * (lam - 1) / ((lam + m) * (lam + m + 1)) := by
  rw [jacobiBeta_def]
  have h1 : lam + (m : ℝ) ≠ 0 := by positivity
  have h2 : lam + (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- For `1 ≤ lam`, `m ↦ jacobiBeta lam m` is monotone increasing. -/
theorem jacobiBeta_mono {lam : ℝ} (hlam : 1 ≤ lam) : Monotone (jacobiBeta lam) := by
  intro a b hab
  have hpos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  have hnum : 0 ≤ lam * (lam - 1) := mul_nonneg hpos.le (sub_nonneg.mpr hlam)
  have hda : 0 < (lam + (a : ℝ)) * (lam + (a : ℝ) + 1) := by positivity
  have hdle : (lam + (a : ℝ)) * (lam + (a : ℝ) + 1) ≤
      (lam + (b : ℝ)) * (lam + (b : ℝ) + 1) := by
    have habR : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hdiv := div_le_div_of_nonneg_left hnum hda hdle
  linarith [four_mul_jacobiBeta hpos a, four_mul_jacobiBeta hpos b]

private theorem one_le_four_mul_jacobiBeta {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (m : ℕ) : 1 ≤ 4 * jacobiBeta lam m := by
  rw [four_mul_jacobiBeta hlam0 m]
  have hnonpos : lam * (lam - 1) / ((lam + (m : ℝ)) * (lam + (m : ℝ) + 1)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hlam0.le (sub_nonpos.mpr hlam1))
      (by positivity)
  linarith

/-- For `0 < lam ≤ 1`, `m ↦ jacobiBeta lam m` is antitone. -/
theorem jacobiBeta_anti {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    Antitone (jacobiBeta lam) := by
  intro a b hab
  have hnum : 0 ≤ lam * (1 - lam) := mul_nonneg hlam0.le (sub_nonneg.mpr hlam1)
  have hda : 0 < (lam + (a : ℝ)) * (lam + (a : ℝ) + 1) := by positivity
  have hdle : (lam + (a : ℝ)) * (lam + (a : ℝ) + 1) ≤
      (lam + (b : ℝ)) * (lam + (b : ℝ) + 1) := by
    have habR : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hdiv := div_le_div_of_nonneg_left hnum hda hdle
  have ha := four_mul_jacobiBeta hlam0 a
  have hb := four_mul_jacobiBeta hlam0 b
  have hna : lam * (lam - 1) / ((lam + (a : ℝ)) * (lam + (a : ℝ) + 1)) =
      -(lam * (1 - lam) / ((lam + (a : ℝ)) * (lam + (a : ℝ) + 1))) := by ring
  have hnb : lam * (lam - 1) / ((lam + (b : ℝ)) * (lam + (b : ℝ) + 1)) =
      -(lam * (1 - lam) / ((lam + (b : ℝ)) * (lam + (b : ℝ) + 1))) := by ring
  linarith

/-- `symmJacobiMatrix lam n` is real symmetric (Hermitian). -/
theorem isHermitian_symmJacobiMatrix (lam : ℝ) (n : ℕ) :
    (symmJacobiMatrix lam n).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_tridiagonal 0 (fun m => √(jacobiBeta lam m)) n

/-- The characteristic polynomial of `symmJacobiMatrix lam n` is `monicGegenbauer lam n`. -/
theorem charpoly_symmJacobiMatrix {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    (symmJacobiMatrix lam n).charpoly = monicGegenbauer lam n :=
  charpoly_tridiagonal_eq_monicGegenbauer (ascPochhammer_pos n lam hlam).ne' fun m _ =>
    Real.mul_self_sqrt (jacobiBeta_pos hlam m).le

end JacobiMatrix

section RealRoots

private theorem monicGegenbauer_scale_pos {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    0 < (n.factorial : ℝ) / (2 ^ n * (ascPochhammer ℝ n).eval lam) := by
  have hpoch := ascPochhammer_pos n lam hlam
  positivity

/-- For `0 < lam`, `monicGegenbauer lam n` and `gegenbauer lam n` have the same root multiset. -/
theorem roots_monicGegenbauer {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    (monicGegenbauer lam n).roots = (gegenbauer lam n).roots := by
  rw [monicGegenbauer_def, Polynomial.roots_C_mul _ (monicGegenbauer_scale_pos hlam n).ne']

/-- For `0 < lam`, `monicGegenbauer lam n` has `n` real roots counted with multiplicity. -/
theorem roots_card_monicGegenbauer {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    (monicGegenbauer lam n).roots.card = n := by
  have hJ := isHermitian_symmJacobiMatrix lam n
  rw [← charpoly_symmJacobiMatrix hlam n, hJ.roots_charpoly_eq_eigenvalues, Multiset.card_map,
    Finset.card_val, Finset.card_fin]

/-- For `0 < lam`, `gegenbauer lam n` has `n` real roots counted with multiplicity. -/
theorem roots_card_gegenbauer {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    (gegenbauer lam n).roots.card = n := by
  rw [← roots_monicGegenbauer hlam n, roots_card_monicGegenbauer hlam n]

private theorem deriv_mul_pred_pos_of_eval_eq_zero {lam : ℝ} (hlam : 0 < lam) (t : ℕ) {x : ℝ}
    (hx : (gegenbauer lam (t + 1)).eval x = 0) :
    0 < (derivative (gegenbauer lam (t + 1))).eval x * (gegenbauer lam t).eval x := by
  have h2lam : (ascPochhammer ℝ t).eval (2 * lam) ≠ 0 :=
    (ascPochhammer_pos t (2 * lam) (by positivity)).ne'
  have hcd := christoffel_darboux_confluent h2lam x
  rw [hx, mul_zero, sub_zero] at hcd
  have hsum_pos :
      0 < 2 * ∑ k ∈ range (t + 1),
        ((k.factorial : ℝ) * ((k : ℝ) + lam) / (ascPochhammer ℝ k).eval (2 * lam)) *
          ((gegenbauer lam k).eval x) ^ 2 := by
    have hnn : ∀ k ∈ range (t + 1),
        0 ≤ ((k.factorial : ℝ) * ((k : ℝ) + lam) / (ascPochhammer ℝ k).eval (2 * lam)) *
          ((gegenbauer lam k).eval x) ^ 2 := fun k _ => by
      have hp := ascPochhammer_pos k (2 * lam) (by positivity)
      positivity
    have h0 := single_le_sum hnn (mem_range.mpr (Nat.succ_pos t))
    simp only [Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, zero_add, one_mul,
      ascPochhammer_zero, eval_one, div_one, gegenbauer_zero, one_pow, mul_one] at h0
    linarith
  have hfac_pos : 0 < ((t + 1).factorial : ℝ) / (ascPochhammer ℝ t).eval (2 * lam) := by
    have hp := ascPochhammer_pos t (2 * lam) (by positivity)
    positivity
  rw [hcd] at hsum_pos
  exact pos_of_mul_pos_right hsum_pos hfac_pos.le

/-- All roots of `monicGegenbauer lam n` are simple when `0 < lam`. -/
theorem nodup_roots_monicGegenbauer {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    (monicGegenbauer lam n).roots.Nodup := by
  rw [roots_monicGegenbauer hlam n]
  cases n with
  | zero => simp
  | succ t =>
    rw [Multiset.nodup_iff_count_le_one]
    intro r
    by_contra! hgt
    have hrmem : r ∈ (gegenbauer lam (t + 1)).roots :=
      Multiset.count_pos.mp (lt_trans Nat.zero_lt_one hgt)
    have hreval : (gegenbauer lam (t + 1)).eval r = 0 :=
      (mem_roots (gegenbauer_ne_zero (ascPochhammer_pos (t + 1) lam hlam).ne')).mp hrmem
    have hmul_gt : 1 < (gegenbauer lam (t + 1)).rootMultiplicity r := by
      rwa [← Polynomial.count_roots]
    have hderiv0 : (derivative (gegenbauer lam (t + 1))).eval r = 0 := by
      simpa using (isRoot_iterate_derivative_of_lt_rootMultiplicity hmul_gt).eq_zero
    have hpos := deriv_mul_pred_pos_of_eval_eq_zero hlam t hreval
    rw [hderiv0, zero_mul] at hpos
    exact lt_irrefl 0 hpos

/-- All roots of `gegenbauer lam n` are simple when `0 < lam`. -/
theorem nodup_roots_gegenbauer {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    (gegenbauer lam n).roots.Nodup := by
  rw [← roots_monicGegenbauer hlam n]
  exact nodup_roots_monicGegenbauer hlam n

/-- Negating the roots of `gegenbauer lam n` preserves its root multiset. -/
theorem roots_map_neg_gegenbauer (lam : ℝ) (n : ℕ) :
    (gegenbauer lam n).roots.map (- ·) = (gegenbauer lam n).roots := by
  rw [← Polynomial.roots_comp_neg_X, gegenbauer_comp_neg_X,
    show (-1 : ℝ[X]) ^ n = C ((-1 : ℝ) ^ n) by simp,
    Polynomial.roots_C_mul _ (pow_ne_zero n (by norm_num))]

/-- Root symmetry under reflection: `-r ∈ roots ↔ r ∈ roots`. -/
theorem neg_mem_roots_gegenbauer_iff (lam : ℝ) (n : ℕ) (r : ℝ) :
    -r ∈ (gegenbauer lam n).roots ↔ r ∈ (gegenbauer lam n).roots := by
  constructor
  · intro hr
    have hmem : -(-r) ∈ (gegenbauer lam n).roots.map (- ·) := Multiset.mem_map_of_mem _ hr
    simpa [roots_map_neg_gegenbauer] using hmem
  · intro hr
    rw [← roots_map_neg_gegenbauer]
    exact Multiset.mem_map_of_mem _ hr

/-- For `0 < lam`, `gegenbauer lam n` is strictly positive on `[1, ∞)`. -/
theorem gegenbauer_eval_pos_of_one_le {lam : ℝ} (hlam : 0 < lam) (n : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    0 < (gegenbauer lam n).eval x := by
  induction n generalizing lam x with
  | zero => simp
  | succ n ih =>
    have h1 : 0 < (gegenbauer lam (n + 1)).eval 1 := by
      have hp := ascPochhammer_pos (n + 1) (2 * lam) (by positivity)
      rw [gegenbauer_eval_one]
      positivity
    have hmono : MonotoneOn (fun t : ℝ => (gegenbauer lam (n + 1)).eval t) (Set.Ici 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 1)
        (Polynomial.continuous _).continuousOn (Polynomial.differentiable _).differentiableOn
        fun y hy => ?_
      rw [Polynomial.deriv, derivative_gegenbauer_succ, eval_mul, eval_C]
      exact (mul_pos (by positivity) (ih (by positivity) (Set.mem_Ici.mp (interior_subset hy)))).le
    exact h1.trans_le (hmono (Set.mem_Ici.mpr le_rfl) hx hx)

/-- Every real root of `monicGegenbauer lam n` (`0 < lam`) lies strictly in `(-1, 1)`. -/
theorem mem_Ioo_of_mem_roots_monicGegenbauer {lam : ℝ} (hlam : 0 < lam) {n : ℕ} {r : ℝ}
    (hr : r ∈ (monicGegenbauer lam n).roots) : r ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [roots_monicGegenbauer hlam n] at hr
  have hne : gegenbauer lam n ≠ 0 := gegenbauer_ne_zero (ascPochhammer_pos n lam hlam).ne'
  have hr0 : (gegenbauer lam n).eval r = 0 := (mem_roots hne).mp hr
  have hneg0 : (gegenbauer lam n).eval (-r) = 0 := by rw [gegenbauer_eval_neg, hr0, mul_zero]
  refine ⟨?_, ?_⟩
  · by_contra! hle
    have hpos := gegenbauer_eval_pos_of_one_le hlam n (show 1 ≤ -r by linarith)
    linarith
  · by_contra! hle
    have hpos := gegenbauer_eval_pos_of_one_le hlam n hle
    linarith

end RealRoots

section Interlacing

/-- For `0 < lam`, `monicGegenbauer lam n` is real-rooted in the sense of
`Cslib.InterlacingFamilies.IsRealRooted`. -/
theorem isRealRooted_monicGegenbauer {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    Cslib.InterlacingFamilies.IsRealRooted (monicGegenbauer lam n) :=
  ⟨monic_monicGegenbauer (ascPochhammer_pos n lam hlam).ne',
    (roots_card_monicGegenbauer hlam n).trans
      (natDegree_monicGegenbauer (ascPochhammer_pos n lam hlam).ne').symm⟩

private theorem card_toFinset_monicGegenbauer {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    (monicGegenbauer lam n).roots.toFinset.card = n := by
  rw [Multiset.toFinset_card_of_nodup (nodup_roots_monicGegenbauer hlam n),
    roots_card_monicGegenbauer hlam n]

/-- The `i`-th smallest real root of `monicGegenbauer lam n` (`i : Fin n`), defined via
`Cslib.InterlacingFamilies.orderedRoot (monicGegenbauer lam n) i.val`. It falls back to `0` when
`i.val ≥ (monicGegenbauer lam n).roots.card` (e.g. `n = 0` or `monicGegenbauer lam n = 0`, such
as `λ = 0` with `n ≥ 1`), and at parameters outside `0 < λ` with real roots (such as
`λ = -1 / 2, n = 2`, where `monicGegenbauer (-1 / 2) 2 = X ^ 2 - 1`) it returns those sorted
real roots (`-1`, `1`). For `0 < λ`, all `n` real roots are simple (`nodup_roots_monicGegenbauer`),
so `gegenbauerRoot lam n` is strictly increasing (`strictMono_gegenbauerRoot`). -/
noncomputable def gegenbauerRoot (lam : ℝ) (n : ℕ) (i : Fin n) : ℝ :=
  Cslib.InterlacingFamilies.orderedRoot (monicGegenbauer lam n) i.val

/-- Unfolding lemma expressing `gegenbauerRoot` via `Cslib.InterlacingFamilies.orderedRoot`. -/
theorem gegenbauerRoot_def (lam : ℝ) (n : ℕ) (i : Fin n) :
    gegenbauerRoot lam n i =
      Cslib.InterlacingFamilies.orderedRoot (monicGegenbauer lam n) i.val := by
  conv_lhs => unfold gegenbauerRoot

/-- For `0 < lam`, `gegenbauerRoot lam n` is strictly increasing on `Fin n`. -/
theorem strictMono_gegenbauerRoot {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    StrictMono (gegenbauerRoot lam n) := by
  intro i j hij
  have hp := isRealRooted_monicGegenbauer hlam n
  have hdeg : (monicGegenbauer lam n).natDegree = n :=
    natDegree_monicGegenbauer (ascPochhammer_pos n lam hlam).ne'
  have hle := Cslib.InterlacingFamilies.orderedRoot_mono hp (Fin.le_def.mp hij.le)
    (Nat.lt_of_lt_of_eq j.isLt hdeg.symm)
  refine lt_of_le_of_ne hle fun heq => ?_
  have hlen : (Cslib.InterlacingFamilies.orderedRoots (monicGegenbauer lam n)).length = n :=
    (Cslib.InterlacingFamilies.length_orderedRoots_of_isRealRooted hp).trans hdeg
  have hnd : (Cslib.InterlacingFamilies.orderedRoots (monicGegenbauer lam n)).Nodup := by
    rw [← Multiset.coe_nodup, Cslib.InterlacingFamilies.orderedRoots, Multiset.sort_eq]
    exact nodup_roots_monicGegenbauer hlam n
  have hi' : i.val < (Cslib.InterlacingFamilies.orderedRoots (monicGegenbauer lam n)).length :=
    Nat.lt_of_lt_of_eq i.isLt hlen.symm
  have hj' : j.val < (Cslib.InterlacingFamilies.orderedRoots (monicGegenbauer lam n)).length :=
    Nat.lt_of_lt_of_eq j.isLt hlen.symm
  have hget : (Cslib.InterlacingFamilies.orderedRoots (monicGegenbauer lam n))[i.val] =
      (Cslib.InterlacingFamilies.orderedRoots (monicGegenbauer lam n))[j.val] := by
    simpa only [gegenbauerRoot_def, Cslib.InterlacingFamilies.orderedRoot,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
      List.getElem?_eq_getElem hj', Option.getD_some] using heq
  exact hij.ne (Fin.ext (hnd.getElem_inj_iff.mp hget))

/-- Every `gegenbauerRoot lam n i` is a root of `monicGegenbauer lam n`. -/
theorem gegenbauerRoot_mem_roots {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (i : Fin n) :
    gegenbauerRoot lam n i ∈ (monicGegenbauer lam n).roots := by
  rw [gegenbauerRoot_def]
  exact Cslib.InterlacingFamilies.mem_roots_orderedRoot (isRealRooted_monicGegenbauer hlam n)
    ((natDegree_monicGegenbauer (ascPochhammer_pos n lam hlam).ne').symm ▸ i.isLt)

/-- Evaluation of `monicGegenbauer lam n` at `gegenbauerRoot lam n i` vanishes. -/
theorem eval_gegenbauerRoot_eq_zero {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (i : Fin n) :
    (monicGegenbauer lam n).eval (gegenbauerRoot lam n i) = 0 :=
  (mem_roots (monic_monicGegenbauer (ascPochhammer_pos n lam hlam).ne').ne_zero).mp
    (gegenbauerRoot_mem_roots hlam i)

private theorem eval_gegenbauer_gegenbauerRoot {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (i : Fin n) :
    (gegenbauer lam n).eval (gegenbauerRoot lam n i) = 0 := by
  have hr := eval_gegenbauerRoot_eq_zero hlam i
  rw [monicGegenbauer_def, eval_mul, eval_C] at hr
  exact (mul_eq_zero.mp hr).resolve_left (monicGegenbauer_scale_pos hlam n).ne'

/-- The range of `gegenbauerRoot lam n` equals `(monicGegenbauer lam n).roots.toFinset`. -/
theorem range_gegenbauerRoot {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    Set.range (gegenbauerRoot lam n) = (monicGegenbauer lam n).roots.toFinset := by
  have hfinset :
      Finset.univ.image (gegenbauerRoot lam n) = (monicGegenbauer lam n).roots.toFinset :=
    Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr fun i _ => Multiset.mem_toFinset.mpr
        (gegenbauerRoot_mem_roots hlam i))
      (by rw [Finset.card_image_of_injective _ (strictMono_gegenbauerRoot hlam n).injective,
        Finset.card_fin, card_toFinset_monicGegenbauer hlam n])
  rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, hfinset]

private theorem deriv_mul_lt_zero_of_no_root_Ioo {p : ℝ[X]} {a b : ℝ} (hab : a < b)
    (ha : p.eval a = 0) (hb : p.eval b = 0) (hda : (derivative p).eval a ≠ 0)
    (hdb : (derivative p).eval b ≠ 0) (hno : ∀ y ∈ Set.Ioo a b, p.eval y ≠ 0) :
    (derivative p).eval a * (derivative p).eval b < 0 := by
  have hside (x : ℝ) (hx : p.eval x = 0) (hdx : (derivative p).eval x ≠ 0) (s : ℝ) (hs : s ≠ 0) :
      ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε < δ →
        0 < (derivative p).eval x * s * p.eval (x + s * ε) := by
    let d := (derivative p).eval x
    have ht : Filter.Tendsto (fun y => d * slope p.eval x y) (nhdsWithin x {x}ᶜ) (nhds (d * d)) :=
      tendsto_const_nhds.mul (p.hasDerivAt x).tendsto_slope
    obtain ⟨δ₀, hδ₀, hp⟩ := Metric.tendsto_nhdsWithin_nhds.mp ht (d * d) (mul_self_pos.mpr hdx)
    refine ⟨δ₀ / |s|, div_pos hδ₀ (abs_pos.mpr hs), fun ε hε0 hεδ => ?_⟩
    have hdist : dist (x + s * ε) x < δ₀ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hε0, mul_comm |s|]
      exact (lt_div_iff₀ (abs_pos.mpr hs)).mp hεδ
    have hlt := (abs_lt.mp (hp (by simp [hs, hε0.ne']) hdist)).1
    rw [slope_def_field, hx, sub_zero, add_sub_cancel_left] at hlt
    have hq : 0 < d * (p.eval (x + s * ε) / (s * ε)) := by linarith
    have hid : d * (p.eval (x + s * ε) / (s * ε)) * (s * s * ε) = d * s * p.eval (x + s * ε) := by
      calc d * (p.eval (x + s * ε) / (s * ε)) * (s * s * ε)
          = d * s * p.eval (x + s * ε) * ((s * ε) / (s * ε)) := by ring
        _ = d * s * p.eval (x + s * ε) := by rw [div_self (mul_ne_zero hs hε0.ne'), mul_one]
    rw [← hid]
    exact mul_pos hq (mul_pos (mul_self_pos.mpr hs) hε0)
  obtain ⟨δ₁, hδ₁, hpa⟩ := hside a ha hda 1 one_ne_zero
  obtain ⟨δ₂, hδ₂, hpb⟩ := hside b hb hdb (-1) (by norm_num)
  let ε := min ((b - a) / 3) (min (δ₁ / 2) (δ₂ / 2))
  have hε : 0 < ε := lt_min (by linarith) (lt_min (half_pos hδ₁) (half_pos hδ₂))
  have haε :=
    hpa ε hε ((min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₁)))
  have hbε :=
    hpb ε hε ((min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₂)))
  rw [mul_one, one_mul] at haε
  by_contra! hnonneg
  have h1 : 0 < (derivative p).eval a * p.eval (a + ε) := haε
  have h2 : (derivative p).eval b * p.eval (b - ε) < 0 := by
    rw [show b - ε = b + (-1) * ε by ring]
    linarith
  have hmul : ((derivative p).eval a * (derivative p).eval b) *
      (p.eval (a + ε) * p.eval (b - ε)) < 0 := by
    calc ((derivative p).eval a * (derivative p).eval b) * (p.eval (a + ε) * p.eval (b - ε))
        = ((derivative p).eval a * p.eval (a + ε)) * ((derivative p).eval b * p.eval (b - ε)) := by
          ring
      _ < 0 := mul_neg_of_pos_of_neg h1 h2
  obtain ⟨c, hcI, hc0⟩ := Cslib.ForMathlib.Polynomial.exists_root_Ioo_of_mul_neg
    (by linarith [min_le_left ((b - a) / 3) (min (δ₁ / 2) (δ₂ / 2))] : a + ε < b - ε)
    (neg_of_mul_neg_right hmul (lt_of_le_of_ne hnonneg (mul_ne_zero hda hdb).symm).le)
  exact hno c ⟨by linarith [hcI.1], by linarith [hcI.2]⟩ hc0

/-- Strict interlacing of consecutive Gegenbauer polynomial roots for `0 < lam`:
`r_i^{(n+1)} < r_i^{(n)} < r_{i+1}^{(n+1)}` for every `i : Fin n`. -/
theorem gegenbauerRoot_interlace {lam : ℝ} (hlam : 0 < lam) (n : ℕ) (i : Fin n) :
    gegenbauerRoot lam (n + 1) i.castSucc < gegenbauerRoot lam n i ∧
      gegenbauerRoot lam n i < gegenbauerRoot lam (n + 1) i.succ := by
  let r : Fin (n + 1) → ℝ := gegenbauerRoot lam (n + 1)
  have hr_mono : StrictMono r := strictMono_gegenbauerRoot hlam (n + 1)
  have hex : ∀ j : Fin n, ∃ s ∈ Set.Ioo (r j.castSucc) (r j.succ),
      (gegenbauer lam n).eval s = 0 := by
    intro j
    have hab : r j.castSucc < r j.succ := hr_mono Fin.castSucc_lt_succ
    have hno : ∀ y ∈ Set.Ioo (r j.castSucc) (r j.succ),
        (gegenbauer lam (n + 1)).eval y ≠ 0 := by
      intro y hy hy0
      have hyr : y ∈ Set.range r := by
        rw [range_gegenbauerRoot hlam (n + 1), Finset.mem_coe, Multiset.mem_toFinset,
          roots_monicGegenbauer hlam (n + 1)]
        exact (mem_roots (gegenbauer_ne_zero (ascPochhammer_pos (n + 1) lam hlam).ne')).mpr hy0
      obtain ⟨k, rfl⟩ := hyr
      have h1 : j.castSucc < k := hr_mono.lt_iff_lt.mp hy.1
      have h2 : k < j.succ := hr_mono.lt_iff_lt.mp hy.2
      fin_index
    have ha0 := eval_gegenbauer_gegenbauerRoot hlam j.castSucc
    have hb0 := eval_gegenbauer_gegenbauerRoot hlam j.succ
    have hpa := deriv_mul_pred_pos_of_eval_eq_zero hlam n ha0
    have hpb := deriv_mul_pred_pos_of_eval_eq_zero hlam n hb0
    have hd_neg := deriv_mul_lt_zero_of_no_root_Ioo hab ha0 hb0
      (left_ne_zero_of_mul hpa.ne') (left_ne_zero_of_mul hpb.ne') hno
    have hprod_neg : (gegenbauer lam n).eval (r j.castSucc) *
        (gegenbauer lam n).eval (r j.succ) < 0 := by
      by_contra! hnn
      have hpos : 0 < ((derivative (gegenbauer lam (n + 1))).eval (r j.castSucc) *
            (derivative (gegenbauer lam (n + 1))).eval (r j.succ)) *
          ((gegenbauer lam n).eval (r j.castSucc) * (gegenbauer lam n).eval (r j.succ)) := by
        nlinarith
      linarith [mul_nonpos_of_nonpos_of_nonneg hd_neg.le hnn]
    exact Cslib.ForMathlib.Polynomial.exists_root_Ioo_of_mul_neg hab hprod_neg
  choose s hsI hs0 using hex
  have hs_mono : StrictMono s := fun j₁ j₂ hj =>
    (hsI j₁).2.trans_le ((hr_mono.monotone (by simp [Fin.le_def]; omega)).trans (hsI j₂).1.le)
  have hs_mem : ∀ j : Fin n, s j ∈ (monicGegenbauer lam n).roots.toFinset := fun j => by
    rw [Multiset.mem_toFinset, roots_monicGegenbauer hlam n]
    exact (mem_roots (gegenbauer_ne_zero (ascPochhammer_pos n lam hlam).ne')).mpr (hs0 j)
  have hs_eq : s = gegenbauerRoot lam n :=
    (Finset.orderEmbOfFin_unique (card_toFinset_monicGegenbauer hlam n) hs_mem hs_mono).trans
      (Finset.orderEmbOfFin_unique (card_toFinset_monicGegenbauer hlam n)
        (fun j => Multiset.mem_toFinset.mpr (gegenbauerRoot_mem_roots hlam j))
        (strictMono_gegenbauerRoot hlam n)).symm
  simpa [hs_eq] using hsI i

end Interlacing

section Quadrature

/-- Christoffel–Darboux weight at node `r`:
`(∑ k ∈ range n, (k ! * (k + λ) / (2 λ)_k) * (C_k^{(λ)}(r))^2)⁻¹`. -/
noncomputable def christoffelWeight (lam : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  (∑ k ∈ range n,
    ((k.factorial : ℝ) * ((k : ℝ) + lam) / (ascPochhammer ℝ k).eval (2 * lam)) *
      ((gegenbauer lam k).eval r) ^ 2)⁻¹

private theorem christoffelCoeff_pos {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    0 < (k.factorial : ℝ) * ((k : ℝ) + lam) / (ascPochhammer ℝ k).eval (2 * lam) := by
  have hp := ascPochhammer_pos k (2 * lam) (by positivity)
  positivity

/-- Positivity of `christoffelWeight lam n r` for `0 < lam` and `1 ≤ n`. -/
theorem christoffelWeight_pos {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (hn : 1 ≤ n) (r : ℝ) :
    0 < christoffelWeight lam n r := by
  rw [christoffelWeight, inv_pos]
  have hnn : ∀ k ∈ range n,
      0 ≤ ((k.factorial : ℝ) * ((k : ℝ) + lam) / (ascPochhammer ℝ k).eval (2 * lam)) *
        ((gegenbauer lam k).eval r) ^ 2 :=
    fun k _ => mul_nonneg (christoffelCoeff_pos hlam k).le (sq_nonneg _)
  have h0 := single_le_sum hnn (mem_range.mpr hn)
  simp only [Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, zero_add, one_mul,
    ascPochhammer_zero, eval_one, div_one, gegenbauer_zero, one_pow, mul_one] at h0
  linarith

/-- Confluent Christoffel–Darboux expression for `christoffelWeight lam (n + 1) r` at a root `r`
of `gegenbauer lam (n + 1)`. -/
theorem christoffelWeight_eq_inv_deriv_mul {lam : ℝ} (hlam : 0 < lam) (n : ℕ) {r : ℝ}
    (hr : (gegenbauer lam (n + 1)).eval r = 0) :
    christoffelWeight lam (n + 1) r =
      2 * (ascPochhammer ℝ n).eval (2 * lam) /
        (((n + 1).factorial : ℝ) * (derivative (gegenbauer lam (n + 1))).eval r *
          (gegenbauer lam n).eval r) := by
  have hp : (ascPochhammer ℝ n).eval (2 * lam) ≠ 0 :=
    (ascPochhammer_pos n (2 * lam) (by positivity)).ne'
  have hcd := christoffel_darboux_confluent (R := ℝ) hp r
  rw [hr, mul_zero, sub_zero] at hcd
  set S := ∑ k ∈ range (n + 1),
    ((k.factorial : ℝ) * ((k : ℝ) + lam) / (ascPochhammer ℝ k).eval (2 * lam)) *
      ((gegenbauer lam k).eval r) ^ 2
  change S⁻¹ = _
  rw [← inv_div _ (2 * (ascPochhammer ℝ n).eval (2 * lam))]
  congr 1
  have h2 : ((n + 1).factorial : ℝ) / (ascPochhammer ℝ n).eval (2 * lam) *
        ((derivative (gegenbauer lam (n + 1))).eval r * (gegenbauer lam n).eval r) =
      2 * (((n + 1).factorial : ℝ) * (derivative (gegenbauer lam (n + 1))).eval r *
        (gegenbauer lam n).eval r / (2 * (ascPochhammer ℝ n).eval (2 * lam))) := by
    field_simp [hp]
  linarith

/-- **Discrete orthogonality at the roots of `monicGegenbauer lam n`**: for `0 < lam` and
`j, k < n`, `∑ r ∈ (monicGegenbauer lam n).roots.toFinset, christoffelWeight lam n r * ...`
equals `(2 λ)_j / (j ! * (j + λ))` if `j = k` and `0` otherwise. -/
theorem sum_christoffelWeight_mul_gegenbauer {lam : ℝ} (hlam : 0 < lam) {n j k : ℕ}
    (hj : j < n) (hk : k < n) :
    ∑ r ∈ (monicGegenbauer lam n).roots.toFinset,
        christoffelWeight lam n r * (gegenbauer lam j).eval r * (gegenbauer lam k).eval r =
      if j = k then
        (ascPochhammer ℝ j).eval (2 * lam) / ((j.factorial : ℝ) * ((j : ℝ) + lam))
      else 0 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let c : ℕ → ℝ := fun m => (m.factorial : ℝ) * ((m : ℝ) + lam) / (ascPochhammer ℝ m).eval (2 * lam)
  let r : Fin (t + 1) → ℝ := gegenbauerRoot lam (t + 1)
  let w : Fin (t + 1) → ℝ := fun i => √(christoffelWeight lam (t + 1) (r i))
  let s : ℕ → ℝ := fun m => √(c m)
  let V : Matrix (Fin (t + 1)) (Fin (t + 1)) ℝ := fun i m =>
    w i * s m.val * (gegenbauer lam m.val).eval (r i)
  have hVVt : V * Matrix.transpose V = 1 := by
    ext i₁ i₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply]
    have hsum : (∑ m : Fin (t + 1), V i₁ m * V i₂ m) = w i₁ * w i₂ * ∑ m ∈ range (t + 1),
        c m * (gegenbauer lam m).eval (r i₁) * (gegenbauer lam m).eval (r i₂) := by
      rw [← Fin.sum_univ_eq_sum_range (fun m => c m * (gegenbauer lam m).eval (r i₁) *
        (gegenbauer lam m).eval (r i₂)), mul_sum]
      refine Fintype.sum_congr _ _ fun m => ?_
      dsimp only [V]
      linear_combination (gegenbauer lam m.val).eval (r i₁) * (gegenbauer lam m.val).eval (r i₂) *
        w i₁ * w i₂ * Real.mul_self_sqrt (christoffelCoeff_pos hlam m.val).le
    rw [hsum]
    split_ifs with heq
    · subst heq
      have hwpos := christoffelWeight_pos hlam (Nat.succ_pos t) (r i₁)
      have hsq : ∑ m ∈ range (t + 1), c m * (gegenbauer lam m).eval (r i₁) *
          (gegenbauer lam m).eval (r i₁) = (christoffelWeight lam (t + 1) (r i₁))⁻¹ := by
        rw [christoffelWeight, inv_inv]
        exact sum_congr rfl fun _ _ => by ring
      rw [hsq, show w i₁ * w i₁ = _ from Real.mul_self_sqrt hwpos.le, mul_inv_cancel₀ hwpos.ne']
    · have hcd := christoffel_darboux (R := ℝ)
        (ascPochhammer_pos t (2 * lam) (by positivity)).ne' (r i₁) (r i₂)
      rw [eval_gegenbauer_gegenbauerRoot hlam i₁, eval_gegenbauer_gegenbauerRoot hlam i₂] at hcd
      simp only [mul_zero, zero_mul, sub_zero] at hcd
      rw [eq_zero_of_ne_zero_of_mul_left_eq_zero (mul_ne_zero two_ne_zero (sub_ne_zero.mpr
        ((strictMono_gegenbauerRoot hlam (t + 1)).injective.ne heq))) hcd, mul_zero]
  have hent := congrArg (fun M : Matrix (Fin (t + 1)) (Fin (t + 1)) ℝ => M ⟨j, hj⟩ ⟨k, hk⟩)
    (_root_.mul_eq_one_comm.mp hVVt)
  rw [Matrix.mul_apply, Matrix.one_apply] at hent
  have hnorm : (∑ i : Fin (t + 1), Matrix.transpose V ⟨j, hj⟩ i * V i ⟨k, hk⟩) = s j * s k *
      ∑ x ∈ (monicGegenbauer lam (t + 1)).roots.toFinset, christoffelWeight lam (t + 1) x *
        (gegenbauer lam j).eval x * (gegenbauer lam k).eval x := by
    have hfinset : (monicGegenbauer lam (t + 1)).roots.toFinset = Finset.univ.image r :=
      Finset.coe_injective (by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ,
        ← range_gegenbauerRoot hlam (t + 1)])
    rw [hfinset, Finset.sum_image fun _ _ _ _ h => (strictMono_gegenbauerRoot hlam _).injective h,
      mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.transpose_apply]
    dsimp only [V]
    linear_combination s j * s k * (gegenbauer lam j).eval (r i) * (gegenbauer lam k).eval (r i) *
      Real.mul_self_sqrt (christoffelWeight_pos hlam (Nat.succ_pos t) (r i)).le
  rw [hnorm] at hent
  split_ifs with hjk
  · subst hjk
    simp only [↓reduceIte, show s j * s j = c j from
      Real.mul_self_sqrt (christoffelCoeff_pos hlam j).le] at hent
    rw [eq_inv_of_mul_eq_one_right hent, inv_div]
  · simp only [Fin.mk.injEq, hjk, ↓reduceIte] at hent
    exact (mul_eq_zero.mp hent).resolve_left (mul_ne_zero
      (Real.sqrt_pos.mpr (christoffelCoeff_pos hlam j)).ne'
      (Real.sqrt_pos.mpr (christoffelCoeff_pos hlam k)).ne')

/-- The Christoffel weights sum to `lam⁻¹` for `0 < lam` and `1 ≤ n`. -/
theorem sum_christoffelWeight {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (hn : 1 ≤ n) :
    ∑ r ∈ (monicGegenbauer lam n).roots.toFinset, christoffelWeight lam n r = lam⁻¹ := by
  have h := sum_christoffelWeight_mul_gegenbauer hlam (j := 0) (k := 0) hn hn
  simpa using h

private theorem eq_sum_gegenbauer_of_natDegree_lt {lam : ℝ} (hlam : 0 < lam) {n : ℕ}
    (hn : 1 ≤ n) {P : ℝ[X]} (hP : P.natDegree < n) :
    ∃ c : Fin n → ℝ, P = ∑ k : Fin n, C (c k) * gegenbauer lam k.val := by
  let S := gegenbauerSequence lam fun k => (ascPochhammer_pos k lam hlam).ne'
  have hspan : P ∈ Submodule.span ℝ (Set.range fun k : Fin n => S k.val) := by
    have hset : Set.range (fun k : Fin n => S k.val) = S '' Set.Iic (n - 1) := by
      ext p
      simp only [Set.mem_range, Set.mem_image, Set.mem_Iic]
      exact ⟨fun ⟨k, hk⟩ => ⟨k.val, by omega, hk⟩, fun ⟨k, hk, hp⟩ => ⟨⟨k, by omega⟩, hp⟩⟩
    rw [hset, S.span_degreeLE fun i _ =>
        isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (S.ne_zero i)),
      Polynomial.mem_degreeLE]
    exact Polynomial.degree_le_of_natDegree_le (by omega)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hspan
  refine ⟨c, hc.symm.trans (Fintype.sum_congr _ _ fun k => ?_)⟩
  rw [Polynomial.smul_eq_C_mul, gegenbauerSequence_apply]

private theorem sum_christoffelWeight_mul_eval_of_lt {lam : ℝ} (hlam : 0 < lam) {n m : ℕ}
    (hn : 1 ≤ n) (hnm : n ≤ m) {R : ℝ[X]} (hR : R.natDegree < n) :
    ∑ r ∈ (monicGegenbauer lam m).roots.toFinset, christoffelWeight lam m r * R.eval r =
      ∑ r ∈ (monicGegenbauer lam n).roots.toFinset, christoffelWeight lam n r * R.eval r := by
  obtain ⟨c, rfl⟩ := eq_sum_gegenbauer_of_natDegree_lt hlam hn hR
  let k0 : Fin n := ⟨0, hn⟩
  have heval (t : ℕ) (hnt : n ≤ t) : ∑ r ∈ (monicGegenbauer lam t).roots.toFinset,
      christoffelWeight lam t r * (∑ k : Fin n, C (c k) * gegenbauer lam k.val).eval r =
      c k0 * lam⁻¹ := by
    simp only [eval_finsetSum, eval_mul, eval_C, mul_sum]
    rw [sum_comm]
    trans ∑ k : Fin n, if k = k0 then c k0 * lam⁻¹ else 0
    · refine sum_congr rfl fun k _ => ?_
      have h1 := sum_christoffelWeight_mul_gegenbauer hlam (lt_of_lt_of_le k.isLt hnt)
        (by omega : 0 < t)
      simp only [gegenbauer_zero, eval_one, mul_one] at h1
      simp_rw [mul_left_comm (christoffelWeight lam t _) (c k), ← mul_sum, h1]
      by_cases hk0 : k = k0
      · subst hk0
        simp [k0]
      · have hk : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
        simp [hk0, hk]
    · simp
  rw [heval m hnm, heval n le_rfl]

/-- **Finite-sum quadrature agreement across orders**: for `0 < lam`, `1 ≤ n ≤ m`, and any
polynomial `P` with `P.natDegree < 2 * n`, the `m`-node and `n`-node finite Christoffel-weight sums
coincide (weighted-integral equality for Gaussian quadrature remains open in #17961). -/
theorem sum_christoffelWeight_mul_eval_eq {lam : ℝ} (hlam : 0 < lam) {n m : ℕ} (hn : 1 ≤ n)
    (hnm : n ≤ m) {P : ℝ[X]} (hP : P.natDegree < 2 * n) :
    ∑ r ∈ (monicGegenbauer lam m).roots.toFinset, christoffelWeight lam m r * P.eval r =
      ∑ r ∈ (monicGegenbauer lam n).roots.toFinset, christoffelWeight lam n r * P.eval r := by
  let g := monicGegenbauer lam n
  have hg_monic : g.Monic := monic_monicGegenbauer (ascPochhammer_pos n lam hlam).ne'
  have hg_deg : g.natDegree = n := natDegree_monicGegenbauer (ascPochhammer_pos n lam hlam).ne'
  let Q := P /ₘ g
  let R := P %ₘ g
  have hRdeg : R.natDegree < n := hg_deg ▸ natDegree_modByMonic_lt P hg_monic
    (ne_of_apply_ne natDegree (by rw [hg_deg, natDegree_one]; omega))
  have hQdeg : Q.natDegree < n := by rw [natDegree_divByMonic P hg_monic, hg_deg]; omega
  have hsplit : P = R + g * Q := (modByMonic_add_div P g).symm
  have hmul0 : ∑ r ∈ (monicGegenbauer lam m).roots.toFinset,
      christoffelWeight lam m r * (g * Q).eval r = 0 := by
    rcases eq_or_lt_of_le hnm with rfl | hlt
    · exact sum_eq_zero fun r hr => by
        rw [eval_mul, ((mem_roots hg_monic.ne_zero).mp (Multiset.mem_toFinset.mp hr)).eq_zero,
          zero_mul, mul_zero]
    · obtain ⟨c, hc⟩ := eq_sum_gegenbauer_of_natDegree_lt hlam hn hQdeg
      calc ∑ r ∈ (monicGegenbauer lam m).roots.toFinset,
              christoffelWeight lam m r * (g * Q).eval r
          = ((n.factorial : ℝ) / (2 ^ n * (ascPochhammer ℝ n).eval lam)) *
              ∑ k : Fin n, c k * ∑ r ∈ (monicGegenbauer lam m).roots.toFinset,
                christoffelWeight lam m r * (gegenbauer lam n).eval r *
                  (gegenbauer lam k.val).eval r := by
            simp_rw [eval_mul, show g = monicGegenbauer lam n from rfl, monicGegenbauer_def lam n,
              hc, eval_mul, eval_C, eval_finsetSum, mul_sum]
            rw [sum_comm]
            refine sum_congr rfl fun k _ => sum_congr rfl fun r _ => ?_
            rw [eval_mul, eval_C]
            ring
        _ = 0 := mul_eq_zero.mpr (Or.inr (sum_eq_zero fun k _ => by
              rw [sum_christoffelWeight_mul_gegenbauer hlam hlt (k.isLt.trans hlt),
                ite_eq_right k.isLt.ne', mul_zero]))
  calc ∑ r ∈ (monicGegenbauer lam m).roots.toFinset, christoffelWeight lam m r * P.eval r
      = ∑ r ∈ (monicGegenbauer lam m).roots.toFinset, christoffelWeight lam m r * R.eval r := by
          simp_rw [hsplit, eval_add, mul_add, sum_add_distrib, hmul0, add_zero]
    _ = ∑ r ∈ (monicGegenbauer lam n).roots.toFinset, christoffelWeight lam n r * R.eval r :=
          sum_christoffelWeight_mul_eval_of_lt hlam hn hnm hRdeg
    _ = ∑ r ∈ (monicGegenbauer lam n).roots.toFinset, christoffelWeight lam n r * P.eval r :=
          sum_congr rfl fun r hr => by
            have hrm := (mem_roots hg_monic.ne_zero).mp (Multiset.mem_toFinset.mp hr)
            rw [hsplit, eval_add, eval_mul, hrm.eq_zero, zero_mul, add_zero]

end Quadrature

section LargestRoot

/-- The maximal real root of `monicGegenbauer lam n`, defined via
`Cslib.InterlacingFamilies.maxRoot (monicGegenbauer lam n)`. It returns `0` when
`(monicGegenbauer lam n).roots = 0` (in particular at `n = 0` or `monicGegenbauer lam n = 0`,
such as `λ = 0` with `n ≥ 1`), and at parameters outside `0 < λ` with real roots (such as
`λ = -1 / 2, n = 2`) it returns the largest real root (`1`). -/
noncomputable def largestRoot (lam : ℝ) (n : ℕ) : ℝ :=
  Cslib.InterlacingFamilies.maxRoot (monicGegenbauer lam n)

/-- Unfolding lemma expressing `largestRoot` via `Cslib.InterlacingFamilies.maxRoot`. -/
theorem largestRoot_def (lam : ℝ) (n : ℕ) :
    largestRoot lam n = Cslib.InterlacingFamilies.maxRoot (monicGegenbauer lam n) := by
  conv_lhs => unfold largestRoot

/-- `largestRoot lam 0 = 0`. -/
@[simp]
theorem largestRoot_zero (lam : ℝ) : largestRoot lam 0 = 0 := by
  simp [largestRoot, Cslib.InterlacingFamilies.maxRoot, Cslib.InterlacingFamilies.orderedRoots]

/-- `largestRoot lam 1 = 0`. -/
@[simp]
theorem largestRoot_one (lam : ℝ) : largestRoot lam 1 = 0 := by
  by_cases hlam : lam = 0
  · subst hlam
    simp [largestRoot, Cslib.InterlacingFamilies.maxRoot,
      Cslib.InterlacingFamilies.orderedRoots, monicGegenbauer_def]
  · simp [largestRoot, Cslib.InterlacingFamilies.maxRoot,
      Cslib.InterlacingFamilies.orderedRoots, monicGegenbauer_one hlam]

/-- For `0 < lam`, `largestRoot lam (k + 1)` equals the last ordered root
`gegenbauerRoot lam (k + 1) (Fin.last k)`. -/
theorem largestRoot_eq_gegenbauerRoot_last {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    largestRoot lam (k + 1) = gegenbauerRoot lam (k + 1) (Fin.last k) := by
  have hp := isRealRooted_monicGegenbauer hlam (k + 1)
  have hdeg : (monicGegenbauer lam (k + 1)).natDegree = k + 1 :=
    natDegree_monicGegenbauer (ascPochhammer_pos (k + 1) lam hlam).ne'
  have hext := Cslib.InterlacingFamilies.mem_roots_minRoot_and_maxRoot hp
    (by rw [hdeg]; exact Nat.succ_pos k)
  rw [largestRoot_def, gegenbauerRoot_def, hext.2.2.2, hdeg]
  rfl

/-- For `0 < lam` and `1 ≤ n`, `largestRoot lam n` is a root of `monicGegenbauer lam n`. -/
theorem largestRoot_mem_roots {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (hn : 1 ≤ n) :
    largestRoot lam n ∈ (monicGegenbauer lam n).roots := by
  have hp := isRealRooted_monicGegenbauer hlam n
  have hdeg : (monicGegenbauer lam n).natDegree = n :=
    natDegree_monicGegenbauer (ascPochhammer_pos n lam hlam).ne'
  rw [largestRoot_def]
  exact (Cslib.InterlacingFamilies.mem_roots_minRoot_and_maxRoot hp
    (by rw [hdeg]; exact hn)).2.1

/-- For `0 < lam` and `1 ≤ n`, `(monicGegenbauer lam n).eval (largestRoot lam n) = 0`. -/
theorem eval_largestRoot_eq_zero {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (hn : 1 ≤ n) :
    (monicGegenbauer lam n).eval (largestRoot lam n) = 0 :=
  (mem_roots (monic_monicGegenbauer (ascPochhammer_pos n lam hlam).ne').ne_zero).mp
    (largestRoot_mem_roots hlam hn)

/-- Every real root of `monicGegenbauer lam n` (`0 < lam`) is at most `largestRoot lam n`. -/
theorem le_largestRoot {lam : ℝ} (hlam : 0 < lam) {n : ℕ} {r : ℝ}
    (hr : (monicGegenbauer lam n).eval r = 0) : r ≤ largestRoot lam n := by
  have hmem : r ∈ (monicGegenbauer lam n).roots :=
    (mem_roots (monic_monicGegenbauer (ascPochhammer_pos n lam hlam).ne').ne_zero).mpr hr
  rw [largestRoot_def]
  exact (Cslib.InterlacingFamilies.minRoot_le_and_le_maxRoot hmem).2

/-- For `0 < lam` and all `n : ℕ`, `0 ≤ largestRoot lam n`. -/
theorem largestRoot_nonneg {lam : ℝ} (hlam : 0 < lam) (n : ℕ) : 0 ≤ largestRoot lam n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hmem : -largestRoot lam n ∈ (monicGegenbauer lam n).roots := by
      rw [roots_monicGegenbauer hlam n, neg_mem_roots_gegenbauer_iff,
        ← roots_monicGegenbauer hlam n]
      exact largestRoot_mem_roots hlam hn
    have hneg := le_largestRoot hlam
      ((mem_roots (monic_monicGegenbauer (ascPochhammer_pos n lam hlam).ne').ne_zero).mp hmem)
    linarith

/-- For `0 < lam` and all `n : ℕ`, `largestRoot lam n < 1`. -/
theorem largestRoot_lt_one {lam : ℝ} (hlam : 0 < lam) (n : ℕ) : largestRoot lam n < 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (mem_Ioo_of_mem_roots_monicGegenbauer hlam (largestRoot_mem_roots hlam hn)).2

/-- For `0 < lam` and `1 ≤ n`, `largestRoot` is strictly increasing in `n`. -/
theorem largestRoot_strictMono {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (hn : 1 ≤ n) :
    largestRoot lam n < largestRoot lam (n + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [largestRoot_eq_gegenbauerRoot_last hlam k, largestRoot_eq_gegenbauerRoot_last hlam (k + 1)]
  exact (gegenbauerRoot_interlace hlam (k + 1) (Fin.last k)).2

private theorem largestRoot_eq_sup_eigenvalues {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    largestRoot lam (k + 1) = Finset.univ.sup' Finset.univ_nonempty
      (isHermitian_symmJacobiMatrix lam (k + 1)).eigenvalues := by
  let hJ := isHermitian_symmJacobiMatrix lam (k + 1)
  have hchar : (symmJacobiMatrix lam (k + 1)).charpoly = monicGegenbauer lam (k + 1) :=
    charpoly_symmJacobiMatrix hlam (k + 1)
  have hle : Finset.univ.sup' Finset.univ_nonempty hJ.eigenvalues ≤ largestRoot lam (k + 1) := by
    refine Finset.sup'_le _ _ fun i _ => le_largestRoot hlam ?_
    refine (mem_roots
      (monic_monicGegenbauer (ascPochhammer_pos (k + 1) lam hlam).ne').ne_zero).mp ?_
    rw [← hchar, hJ.roots_charpoly_eq_eigenvalues]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
  have hge : largestRoot lam (k + 1) ≤ Finset.univ.sup' Finset.univ_nonempty hJ.eigenvalues := by
    have hrm := largestRoot_mem_roots hlam (Nat.succ_pos k)
    rw [← hchar, hJ.roots_charpoly_eq_eigenvalues, Multiset.mem_map] at hrm
    obtain ⟨i, _, hi⟩ := hrm
    rw [← hi]
    exact Finset.le_sup' hJ.eigenvalues (Finset.mem_univ i)
  exact le_antisymm hge hle

private theorem one_le_two_mul_sqrt_jacobiBeta {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (m : ℕ) : 1 ≤ 2 * √(jacobiBeta lam m) := by
  have hsq : (1 : ℝ) ^ 2 ≤ (2 * √(jacobiBeta lam m)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (jacobiBeta_pos hlam0 m).le]
    norm_num
    exact one_le_four_mul_jacobiBeta hlam0 hlam1 m
  nlinarith [Real.sqrt_nonneg (jacobiBeta lam m)]

/-- **Gershgorin upper bound** for `largestRoot`: for `0 < lam` and `1 ≤ k`,
`largestRoot lam (k + 1) ≤ 2 * √(jacobiBeta lam (k - 1))`. -/
theorem largestRoot_le_two_mul_sqrt_jacobiBeta {lam : ℝ} (hlam : 0 < lam) {k : ℕ}
    (hk : 1 ≤ k) :
    largestRoot lam (k + 1) ≤ 2 * √(jacobiBeta lam (k - 1)) := by
  by_cases hlam1 : lam ≤ 1
  · exact (largestRoot_lt_one hlam (k + 1)).le.trans
      (one_le_two_mul_sqrt_jacobiBeta hlam hlam1 (k - 1))
  · have hlam_ge : 1 ≤ lam := (not_le.mp hlam1).le
    let hJ := isHermitian_symmJacobiMatrix lam (k + 1)
    obtain ⟨i_max, -, hi_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hJ.eigenvalues
    have hs_eig : hJ.eigenvalues i_max = largestRoot lam (k + 1) :=
      hi_max.symm.trans (largestRoot_eq_sup_eigenvalues hlam k).symm
    have heig : Module.End.HasEigenvalue (symmJacobiMatrix lam (k + 1)).mulVecLin
        (largestRoot lam (k + 1)) := by
      refine Module.End.hasEigenvalue_of_hasEigenvector (x := ⇑(hJ.eigenvectorBasis i_max))
        (Module.End.hasEigenvector_iff.mpr ⟨?_, fun hv0 => ?_⟩)
      · rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply, ← hs_eig]
        exact hJ.mulVec_eigenvectorBasis i_max
      · have hnorm : ‖hJ.eigenvectorBasis i_max‖ = 1 := hJ.eigenvectorBasis.orthonormal.1 i_max
        have hv0' : hJ.eigenvectorBasis i_max = 0 := WithLp.ofLp_injective 2 hv0
        rw [hv0', norm_zero] at hnorm
        linarith
    obtain ⟨i0, hi0⟩ := eigenvalue_mem_ball heig
    rw [Metric.mem_closedBall, Real.dist_eq, symmJacobiMatrix_apply, ite_eq_left rfl, sub_zero,
      abs_of_nonneg (largestRoot_nonneg hlam (k + 1))] at hi0
    have hrow : ∑ j ∈ Finset.univ.erase i0, ‖symmJacobiMatrix lam (k + 1) i0 j‖ =
        (symmJacobiMatrix lam (k + 1)).mulVec (fun _ : Fin (k + 1) => (1 : ℝ)) i0 := by
      rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ
        (fun j => symmJacobiMatrix lam (k + 1) i0 j * 1) (Finset.mem_univ i0),
        symmJacobiMatrix_apply, ite_eq_left rfl, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Real.norm_eq_abs,
        abs_of_nonneg (by rw [symmJacobiMatrix_apply]; split_ifs <;> positivity), mul_one]
    have hmv : (symmJacobiMatrix lam (k + 1)).mulVec (fun j : Fin (k + 1) => (1 : ℝ)) i0 =
        (if i0.val + 1 < k + 1 then √(jacobiBeta lam i0.val) else 0) +
          (if 0 < i0.val then √(jacobiBeta lam (i0.val - 1)) else 0) := by
      have h := tridiagonal_mulVec (fun m => √(jacobiBeta lam m)) 0 (fun m => √(jacobiBeta lam m))
        (fun _ => (1 : ℝ)) (k + 1) i0
      simpa [symmJacobiMatrix] using h
    have hb1 : (if i0.val + 1 < k + 1 then √(jacobiBeta lam i0.val) else 0) ≤
        √(jacobiBeta lam (k - 1)) := by
      split_ifs with hlt <;> [exact Real.sqrt_le_sqrt (jacobiBeta_mono hlam_ge (by omega));
        exact Real.sqrt_nonneg _]
    have hb2 : (if 0 < i0.val then √(jacobiBeta lam (i0.val - 1)) else 0) ≤
        √(jacobiBeta lam (k - 1)) := by
      split_ifs with hpos <;>
        [exact Real.sqrt_le_sqrt (jacobiBeta_mono hlam_ge (by have := i0.isLt; omega));
        exact Real.sqrt_nonneg _]
    linarith

/-- Rayleigh quadratic form of `symmJacobiMatrix lam (k + 1)` on `v : ℕ → ℝ`. -/
theorem symmJacobiMatrix_rayleigh_eq (lam : ℝ) (k : ℕ) (v : ℕ → ℝ) :
    dotProduct (fun i : Fin (k + 1) => v i.val)
        ((symmJacobiMatrix lam (k + 1)).mulVec fun i : Fin (k + 1) => v i.val) =
      2 * ∑ m ∈ range k, √(jacobiBeta lam m) * (v m * v (m + 1)) := by
  rw [symmJacobiMatrix, dotProduct_tridiagonal_mulVec]
  simp [two_mul, add_mul, mul_sum]

private theorem rayleigh_le_largestRoot {lam : ℝ} (hlam : 0 < lam) (k : ℕ) (v : Fin (k + 1) → ℝ) :
    dotProduct v ((symmJacobiMatrix lam (k + 1)).mulVec v) ≤
      largestRoot lam (k + 1) * dotProduct v v := by
  let hJ := isHermitian_symmJacobiMatrix lam (k + 1)
  have hle : symmJacobiMatrix lam (k + 1) ≤
      largestRoot lam (k + 1) • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) :=
    hJ.le_smul_one_iff_eigenvalues_le.mpr fun i => by
      rw [largestRoot_eq_sup_eigenvalues hlam k]
      exact Finset.le_sup' hJ.eigenvalues (Finset.mem_univ i)
  have hnn : 0 ≤ star v ⬝ᵥ ((largestRoot lam (k + 1) •
      (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) - symmJacobiMatrix lam (k + 1)).mulVec v) :=
    (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg v
  rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at hnn
  linarith

/-- **Block Rayleigh–Chebyshev lower bound**: if `c` lower-bounds `√(jacobiBeta lam m)` on
`[k + 1 - M, k - 1]` (`2 ≤ M ≤ k + 1`), then
`2 * c * cos (π / (M + 1)) ≤ largestRoot lam (k + 1)`. -/
theorem two_mul_cos_le_largestRoot_of_le_sqrt_jacobiBeta {lam : ℝ} (hlam : 0 < lam) {k M : ℕ}
    (hM : 2 ≤ M) (hMk : M ≤ k + 1) {c : ℝ}
    (hc : ∀ m : ℕ, k + 1 - M ≤ m → m < k → c ≤ √(jacobiBeta lam m)) :
    2 * c * Real.cos (Real.pi / ((M : ℝ) + 1)) ≤ largestRoot lam (k + 1) := by
  let r0 := k + 1 - M
  let θ := Real.pi / ((M : ℝ) + 1)
  let u : ℕ → ℝ := fun t => Real.sin ((t : ℝ) * θ)
  let v : ℕ → ℝ := fun i => if r0 ≤ i then u (i - r0 + 1) else 0
  let vv : ℝ := dotProduct (fun i : Fin (k + 1) => v i.val) (fun i : Fin (k + 1) => v i.val)
  have hkM : k + 1 = r0 + M := (Nat.sub_add_cancel hMk).symm
  have hM1 : M = (M - 1) + 1 := by omega
  have hu_pos {t : ℕ} (ht1 : 1 ≤ t) (htM : t ≤ M) : 0 < u t :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity)
      ((mul_div_assoc' (t : ℝ) Real.pi ((M : ℝ) + 1)).symm ▸ (div_lt_iff₀ (by positivity)).mpr
        (mul_comm ((M : ℝ) + 1) Real.pi ▸ mul_lt_mul_of_pos_right
          (by exact_mod_cast (by omega : t < M + 1) : (t : ℝ) < (M : ℝ) + 1) Real.pi_pos))
  have hvv : vv = ∑ j ∈ range M, (u (j + 1)) ^ 2 := by
    rw [show vv = ∑ i ∈ range (k + 1), v i * v i from
        Fin.sum_univ_eq_sum_range (fun i => v i * v i) (k + 1), hkM, sum_range_add,
      sum_eq_zero fun i hi => by simp [v, mem_range.mp hi], zero_add]
    exact sum_congr rfl fun j _ => by simp [v, sq]
  have hvv_pos : 0 < vv := by
    rw [hvv, hM1, sum_range_succ']
    exact add_pos_of_nonneg_of_pos (sum_nonneg fun _ _ => sq_nonneg _)
      (sq_pos_of_pos (hu_pos le_rfl (by omega)))
  have htrig : 2 * ∑ j ∈ range (M - 1), u (j + 1) * u (j + 2) = 2 * Real.cos θ * vv := by
    have hsum : ∑ j ∈ range M, u j * u (j + 1) + ∑ j ∈ range M, u (j + 2) * u (j + 1) =
        2 * Real.cos θ * vv := by
      rw [← sum_add_distrib, hvv, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      dsimp only [u]
      have h2c : (((j + 2 : ℕ) : ℝ)) = (j : ℝ) + 2 := by rw [Nat.cast_add, Nat.cast_ofNat]
      rw [h2c, show (j : ℝ) * θ = ((j : ℝ) + 1) * θ - θ by ring,
        show ((j : ℝ) + 2) * θ = ((j : ℝ) + 1) * θ + θ by ring,
        Nat.cast_succ, Real.sin_sub, Real.sin_add]
      ring
    have hl1 : ∑ j ∈ range M, u j * u (j + 1) =
        ∑ j ∈ range (M - 1), u (j + 1) * u (j + 2) := by
      conv_lhs => rw [hM1, sum_range_succ', show u 0 = 0 by simp [u], zero_mul, add_zero]
    have hl2 : ∑ j ∈ range M, u (j + 2) * u (j + 1) =
        ∑ j ∈ range (M - 1), u (j + 1) * u (j + 2) := by
      conv_lhs => rw [hM1, sum_range_succ, show M - 1 + 2 = M + 1 by omega,
        show u (M + 1) = 0 by simp [u, θ, Nat.cast_add, Nat.cast_one,
          mul_div_cancel₀ _ (by positivity : (M : ℝ) + 1 ≠ 0)], zero_mul, add_zero]
      exact sum_congr rfl fun _ _ => mul_comm _ _
    rw [hl1, hl2] at hsum
    linarith
  have hray : c * (2 * ∑ j ∈ range (M - 1), u (j + 1) * u (j + 2)) ≤
      dotProduct (fun i : Fin (k + 1) => v i.val)
        ((symmJacobiMatrix lam (k + 1)).mulVec fun i : Fin (k + 1) => v i.val) := by
    rw [symmJacobiMatrix_rayleigh_eq, show k = r0 + (M - 1) by omega]
    conv_rhs => rw [sum_range_add, sum_eq_zero fun m hm => by simp [v, mem_range.mp hm], zero_add]
    rw [← mul_assoc, mul_comm c 2, mul_assoc, mul_sum]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun j hj => ?_) zero_le_two
    have hjM : j < M - 1 := mem_range.mp hj
    rw [show v (r0 + j) = u (j + 1) by simp [v], show v (r0 + j + 1) = u (j + 2) by
      simp [v, show r0 ≤ r0 + j + 1 by omega, show r0 + j + 1 - r0 + 1 = j + 2 by omega]]
    exact mul_le_mul_of_nonneg_right (hc (r0 + j) (Nat.le_add_right _ _) (by omega))
      (mul_nonneg (hu_pos (by omega) (by omega)).le (hu_pos (by omega) (by omega)).le)
  exact le_of_mul_le_mul_right ((show 2 * c * Real.cos θ * vv = c * (2 * Real.cos θ * vv) by
    ring).trans_le ((htrig ▸ hray).trans (rayleigh_le_largestRoot hlam k _))) hvv_pos

/-- **Rayleigh–Chebyshev lower bound** for `1 ≤ lam` and `2 ≤ M ≤ k + 1`:
`2 * √(jacobiBeta lam (k + 1 - M)) * cos (π / (M + 1)) ≤ largestRoot lam (k + 1)`.
Note: for `0 < lam < 1`, `jacobiBeta lam` is decreasing, so the `1 ≤ lam` assumption is sharp
(e.g. at `lam = 1/2, k = 2, M = 3`, `2 * √(jacobiBeta (1/2) 0) * cos(π/4) = √(2/3) > √(3/5)`). -/
theorem two_mul_sqrt_jacobiBeta_mul_cos_le_largestRoot {lam : ℝ} (hlam : 1 ≤ lam) {k M : ℕ}
    (hM : 2 ≤ M) (hMk : M ≤ k + 1) :
    2 * √(jacobiBeta lam (k + 1 - M)) * Real.cos (Real.pi / ((M : ℝ) + 1)) ≤
      largestRoot lam (k + 1) :=
  two_mul_cos_le_largestRoot_of_le_sqrt_jacobiBeta (lt_of_lt_of_le zero_lt_one hlam) hM hMk
    fun _ hm _ => Real.sqrt_le_sqrt (jacobiBeta_mono hlam hm)

/-- **Rayleigh–Chebyshev lower bound** for `0 < lam ≤ 1` and `2 ≤ M ≤ k + 1`:
`2 * √(jacobiBeta lam (k - 1)) * cos (π / (M + 1)) ≤ largestRoot lam (k + 1)`
(and in particular `cos (π / (M + 1)) ≤ largestRoot lam (k + 1)`). -/
theorem two_mul_sqrt_jacobiBeta_mul_cos_le_largestRoot_of_le_one {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) {k M : ℕ} (hM : 2 ≤ M) (hMk : M ≤ k + 1) :
    2 * √(jacobiBeta lam (k - 1)) * Real.cos (Real.pi / ((M : ℝ) + 1)) ≤
      largestRoot lam (k + 1) :=
  two_mul_cos_le_largestRoot_of_le_sqrt_jacobiBeta hlam0 hM hMk
    fun _ _ hm => Real.sqrt_le_sqrt (jacobiBeta_anti hlam0 hlam1 (by omega))

/-- For `0 < lam ≤ 1` and `2 ≤ M ≤ k + 1`, `cos (π / (M + 1)) ≤ largestRoot lam (k + 1)`. -/
theorem cos_le_largestRoot_of_le_one {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) {k M : ℕ}
    (hM : 2 ≤ M) (hMk : M ≤ k + 1) :
    Real.cos (Real.pi / ((M : ℝ) + 1)) ≤ largestRoot lam (k + 1) := by
  have hcos : 0 ≤ Real.cos (Real.pi / ((M : ℝ) + 1)) := by
    apply Real.cos_nonneg_of_mem_Icc
    refine ⟨?_, ?_⟩
    · linarith [Real.pi_pos, div_pos Real.pi_pos (by positivity : (0 : ℝ) < (M : ℝ) + 1)]
    · rw [div_le_div_iff₀ (by positivity) zero_lt_two]
      cast_nlinarith [Real.pi_pos]
  calc Real.cos (Real.pi / ((M : ℝ) + 1))
      = 1 * Real.cos (Real.pi / ((M : ℝ) + 1)) := (one_mul _).symm
    _ ≤ 2 * √(jacobiBeta lam (k - 1)) * Real.cos (Real.pi / ((M : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right (one_le_two_mul_sqrt_jacobiBeta hlam0 hlam1 (k - 1)) hcos
    _ ≤ largestRoot lam (k + 1) :=
        two_mul_sqrt_jacobiBeta_mul_cos_le_largestRoot_of_le_one hlam0 hlam1 hM hMk

end LargestRoot

-- Boundary checks: `λ = 1` Chebyshev `U_2` (`± 1 / 2`, `christoffelWeight = 1 / 2`).
private example : largestRoot 1 2 = 1 / 2 := by
  have h2 (x : ℝ) : (monicGegenbauer (1 : ℝ) 2).eval x = x ^ 2 - 1 / 4 := by
    rw [monicGegenbauer_def, gegenbauer_two]
    norm_num [eval_mul, eval_C, eval_sub, eval_one, eval_pow, eval_X, eval_ofNat,
      Nat.factorial_two, ascPochhammer_succ_eval, ascPochhammer_one]
    ring
  have hev : (monicGegenbauer (1 : ℝ) 2).eval (1 / 2) = 0 := by
    rw [h2]; norm_num
  refine le_antisymm ?_ (le_largestRoot one_pos hev)
  have hr := eval_largestRoot_eq_zero one_pos (by decide : 1 ≤ 2)
  rw [h2] at hr
  nlinarith [largestRoot_nonneg one_pos 2]

private example : christoffelWeight 1 2 (1 / 2) = 1 / 2 := by
  simp only [christoffelWeight, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, Nat.factorial_zero, Nat.factorial_one, Nat.cast_zero, Nat.cast_one, one_mul,
    ascPochhammer_zero, ascPochhammer_one, eval_one, eval_X, div_one, gegenbauer_zero,
    gegenbauer_one, eval_mul, eval_C, mul_one]
  norm_num

-- Boundary checks outside `0 < λ`: `λ = -1 / 2, n = 2` (`X ^ 2 - 1` -> `-1, 1`), `λ = 0, n = 2`.
private example :
    gegenbauerRoot (-1 / 2) 2 0 = -1 ∧
      gegenbauerRoot (-1 / 2) 2 1 = 1 ∧
      largestRoot (-1 / 2) 2 = 1 ∧
      gegenbauerRoot 0 2 0 = 0 := by
  have hpoly : monicGegenbauer (-1 / 2 : ℝ) 2 = (X - C (1 : ℝ)) * (X - C (-1 : ℝ)) := by
    rw [monicGegenbauer_def, gegenbauer_two]
    have hc1 : ((2 : ℕ).factorial : ℝ) / (2 ^ 2 * (ascPochhammer ℝ 2).eval (-1 / 2)) = -2 := by
      rw [Nat.factorial_two, ascPochhammer_succ_eval, ascPochhammer_one, eval_X]
      norm_num
    have hc2 : (2 : ℝ) * (-1 / 2) * (-1 / 2 + 1) = -1 / 2 := by norm_num
    have h12 : C (-2 : ℝ) * C (-1 / 2 : ℝ) = 1 := by rw [← C_mul]; norm_num
    rw [hc1, hc2, mul_sub, ← mul_assoc, h12, one_mul]
    simp only [C_1, C_neg]
    ring
  have hroots : (monicGegenbauer (-1 / 2 : ℝ) 2).roots = {1, -1} := by
    rw [hpoly, roots_mul (mul_ne_zero (X_sub_C_ne_zero 1) (X_sub_C_ne_zero (-1))),
      roots_X_sub_C, roots_X_sub_C]
    rfl
  have hperm :
      (Cslib.InterlacingFamilies.orderedRoots (monicGegenbauer (-1 / 2 : ℝ) 2)).Perm [-1, 1] := by
    rw [← Multiset.coe_eq_coe, Cslib.InterlacingFamilies.orderedRoots, Multiset.sort_eq, hroots]
    exact Multiset.cons_swap (1 : ℝ) (-1) 0
  have hsort :
      Cslib.InterlacingFamilies.orderedRoots (monicGegenbauer (-1 / 2 : ℝ) 2) = [-1, 1] :=
    hperm.eq_of_pairwise (fun _ _ _ _ => le_antisymm) (Multiset.pairwise_sort _ _)
      (by simp [List.pairwise_cons])
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [gegenbauerRoot_def, Cslib.InterlacingFamilies.orderedRoot, hsort]
  · simp [gegenbauerRoot_def, Cslib.InterlacingFamilies.orderedRoot, hsort]
  · simp [largestRoot_def, Cslib.InterlacingFamilies.maxRoot, hsort]
  · simp [gegenbauerRoot_def, Cslib.InterlacingFamilies.orderedRoot,
      Cslib.InterlacingFamilies.orderedRoots, monicGegenbauer_def]

end Cslib.ForMathlib.Polynomial.Gegenbauer
