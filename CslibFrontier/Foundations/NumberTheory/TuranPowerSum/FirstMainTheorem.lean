/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.NumberTheory.TuranPowerSum.PowerSumIdentity

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turán's First Main Theorem

This module proves Turán's First Main Theorem on generalized power sums ([Turan1984];
[Montgomery1994]; [Makai1964]): if `z : Fin n → ℂ` satisfies `1 ≤ ‖z j‖` for all `j`, then for
any `m : ℕ` and `b : Fin n → ℂ`,

* `Cslib.NumberTheory.TuranPowerSum.firstMainTheorem_comb`: the sharp Makai–Turán form
  `‖∑ j, b j‖ ≤ (∑ k ∈ range n, (m + k).choose k * 2 ^ k) *` times the max of
  `‖∑ j, b j * z j ^ ν‖` over `ν ∈ [m+1, m+n]`.
* `Cslib.NumberTheory.TuranPowerSum.firstMainTheorem`: the standard analytic bound
  `(n / (2 * Real.exp 1 * (m + n))) ^ n * ‖∑ j, b j‖ ≤ max_{ν ∈ [m+1, m+n]} ‖∑ j, b j * z j ^ ν‖`.
* `Cslib.NumberTheory.TuranPowerSum.firstMainTheorem_m_zero`: the sharp `m = 0` specialization
  with factor `2 ^ n - 1`.
* `Cslib.NumberTheory.TuranPowerSum.firstMainTheorem_of_min_pos`: scaling version when
  `0 < r` and `r ≤ ‖z j‖` for all `j`.

## References

* [E. Makai, *On a minimum problem. II*][Makai1964]
* [H. L. Montgomery, *Ten Lectures on the Interface Between Analytic Number Theory and Harmonic
  Analysis*][Montgomery1994]
* [P. Turán, *On a New Method of Analysis and Its Applications*][Turan1984]
-/

public section

namespace Cslib.NumberTheory.TuranPowerSum

open scoped BigOperators Polynomial
open Finset Polynomial

private noncomputable def firstMainWitnessPoly (w : ℕ → ℂ) (n m : ℕ) : ℂ[X] :=
  X ^ (m + 1) * ∑ k ∈ range n,
    C (w k * MvPolynomial.aeval (fun i : Fin (k + 1) => w i)
      (MvPolynomial.hsymm (Fin (k + 1)) ℂ m)) *
      ∏ j ∈ range k, (1 - C (w j) * X)

private lemma coeffL1Norm_one_sub_C_mul_X_le (a : ℂ) :
    coeffL1Norm (1 - C a * X) ≤ 1 + ‖a‖ := by
  have hsub : ∀ i ∈ (1 - C a * X : ℂ[X]).support, i < 2 := fun i hi => by
    have hle := Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hi)
    have hnat : (1 - C a * X : ℂ[X]).natDegree ≤ 1 := by
      calc (1 - C a * X : ℂ[X]).natDegree
          ≤ max (1 : ℂ[X]).natDegree (C a * X : ℂ[X]).natDegree :=
            Polynomial.natDegree_sub_le _ _
        _ ≤ 1 := by
            simp only [Polynomial.natDegree_one, max_le_iff, zero_le_one, true_and]
            exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    omega
  rw [coeffL1Norm_eq_sum_range (1 - C a * X) hsub, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_zero, mul_zero, sub_zero, norm_one, Polynomial.coeff_one,
    show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, Polynomial.coeff_X_one, mul_one, zero_sub, norm_neg]
  linarith

private lemma firstMainWitnessPoly_support {w : ℕ → ℂ} {n m : ℕ} (hn : 1 ≤ n) :
    ∀ ν ∈ (firstMainWitnessPoly w n m).support, ν ∈ Finset.Icc (m + 1) (m + n) := by
  let Q : ℂ[X] := ∑ k ∈ range n,
    C (w k * MvPolynomial.aeval (fun i : Fin (k + 1) => w i)
      (MvPolynomial.hsymm (Fin (k + 1)) ℂ m)) *
      ∏ j ∈ range k, (1 - C (w j) * X)
  have hQdeg : Q.natDegree ≤ n - 1 := by
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k hk => ?_)
    have hklt : k ≤ n - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hk)
    refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
    have hdeg1 : ∀ j ∈ range k, (1 - C (w j) * X).natDegree ≤ 1 := fun j _ => by
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      simp only [Polynomial.natDegree_one, max_le_iff, zero_le_one, true_and]
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    exact (Finset.sum_le_sum hdeg1).trans (by simpa using hklt)
  exact support_X_pow_mul_subset_Icc hn Q hQdeg

private lemma firstMainWitnessPoly_eval {n m : ℕ} (z : Fin n → ℂ)
    (hz : ∀ j : Fin n, z j ≠ 0) (j : Fin n) :
    (firstMainWitnessPoly (fun k => if h : k < n then (z ⟨k, h⟩)⁻¹ else 0) n m).eval (z j) = 1 := by
  let w : ℕ → ℂ := fun k => if h : k < n then (z ⟨k, h⟩)⁻¹ else 0
  have hid := congrArg (Polynomial.eval (z j)) (prod_one_sub_mul_truncInvProd w n m)
  have hvanish : (∏ k ∈ range n, (1 - C (w k) * X)).eval (z j) = 0 := by
    rw [Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_range.mpr j.isLt) ?_
    simp [w, j.isLt, inv_mul_cancel₀ (hz j)]
  rw [Polynomial.eval_mul, hvanish, zero_mul, Polynomial.eval_sub, Polynomial.eval_one] at hid
  change 0 = 1 - (firstMainWitnessPoly w n m).eval (z j) at hid
  exact (sub_eq_zero.mp hid.symm).symm

private lemma coeffL1Norm_firstMainWitnessPoly_le {w : ℕ → ℂ} {n m : ℕ}
    (hw : ∀ k < n, ‖w k‖ ≤ 1) :
    coeffL1Norm (firstMainWitnessPoly w n m) ≤
      ∑ k ∈ range n, ((m + k).choose k : ℝ) * (2 : ℝ) ^ k := by
  have hmul : coeffL1Norm (firstMainWitnessPoly w n m) ≤
      coeffL1Norm (X ^ (m + 1) : ℂ[X]) *
        coeffL1Norm
          (∑ k ∈ range n,
            C (w k * MvPolynomial.aeval (fun i : Fin (k + 1) => w i)
              (MvPolynomial.hsymm (Fin (k + 1)) ℂ m)) *
              ∏ j ∈ range k, (1 - C (w j) * X)) := by
    unfold firstMainWitnessPoly
    exact coeffL1Norm_mul_le _ _
  rw [coeffL1Norm_X_pow, one_mul] at hmul
  refine hmul.trans ((coeffL1Norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_))
  have hkn : k < n := Finset.mem_range.mp hk
  have hC := coeffL1Norm_C_mul_le
    (w k * MvPolynomial.aeval (fun i : Fin (k + 1) => w i)
      (MvPolynomial.hsymm (Fin (k + 1)) ℂ m))
    (∏ j ∈ range k, (1 - C (w j) * X))
  refine hC.trans ?_
  have hnorm_w : ‖w k‖ ≤ 1 := hw k hkn
  have hnorm_h : ‖MvPolynomial.aeval (fun i : Fin (k + 1) => w i)
      (MvPolynomial.hsymm (Fin (k + 1)) ℂ m)‖ ≤ ((m + k).choose k : ℝ) := by
    have hle := norm_aeval_hsymm_fin_le w (k + 1) m fun i hi => hw i (by omega)
    have hch : (k + 1 + m - 1).choose m = (m + k).choose k := by
      have : k + 1 + m - 1 = m + k := by omega
      rw [this, Nat.choose_symm_add]
    rwa [hch] at hle
  have hcoeff_prod : coeffL1Norm (∏ j ∈ range k, (1 - C (w j) * X)) ≤ (2 : ℝ) ^ k := by
    refine (coeffL1Norm_prod_le (range k) (fun j => 1 - C (w j) * X)).trans ?_
    calc ∏ j ∈ range k, coeffL1Norm (1 - C (w j) * X)
        ≤ ∏ _j ∈ range k, (2 : ℝ) := Finset.prod_le_prod₀ (fun _ _ => coeffL1Norm_nonneg _)
          fun j hj => (coeffL1Norm_one_sub_C_mul_X_le _).trans (by
            linarith [hw j ((Finset.mem_range.mp hj).trans hkn)])
      _ = (2 : ℝ) ^ k := by simp
  have hscalar : ‖w k * MvPolynomial.aeval (fun i : Fin (k + 1) => w i)
      (MvPolynomial.hsymm (Fin (k + 1)) ℂ m)‖ ≤ ((m + k).choose k : ℝ) := by
    refine (norm_mul_le _ _).trans ?_
    calc ‖w k‖ * _ ≤ 1 * ((m + k).choose k : ℝ) :=
          mul_le_mul hnorm_w hnorm_h (norm_nonneg _) zero_le_one
      _ = ((m + k).choose k : ℝ) := one_mul _
  exact mul_le_mul hscalar hcoeff_prod (coeffL1Norm_nonneg _) (by positivity)

/-- **Turán's First Main Theorem** (sharp Makai–Turán combinatorial constant):
if `1 ≤ n` and `1 ≤ ‖z j‖` for all `j : Fin n`, then for every `m : ℕ` and `b : Fin n → ℂ`,
`‖∑ j, b j‖` is at most `(∑ k ∈ range n, (m + k).choose k * 2 ^ k)` times
`max_{ν ∈ [m+1, m+n]} ‖∑ j, b j * z j ^ ν‖`. -/
theorem firstMainTheorem_comb {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (b z : Fin n → ℂ)
    (hz : ∀ j : Fin n, 1 ≤ ‖z j‖) :
    ‖∑ j, b j‖ ≤
      (∑ k ∈ range n, ((m + k).choose k : ℝ) * (2 : ℝ) ^ k) *
        (Finset.Icc (m + 1) (m + n)).sup' ⟨m + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
          (fun ν => ‖∑ j, b j * z j ^ ν‖) := by
  let w : ℕ → ℂ := fun k => if h : k < n then (z ⟨k, h⟩)⁻¹ else 0
  have hzne : ∀ j : Fin n, z j ≠ 0 := fun j h0 => by
    have h1 := hz j
    rw [h0, norm_zero] at h1
    linarith
  have hw : ∀ k < n, ‖w k‖ ≤ 1 := fun k hk => by
    simp only [w, hk, ↓reduceDIte, norm_inv]
    exact inv_le_one_of_one_le₀ (hz ⟨k, hk⟩)
  have heval : ∑ j : Fin n, b j =
      ∑ j : Fin n, b j * (firstMainWitnessPoly w n m).eval (z j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [firstMainWitnessPoly_eval z hzne j, mul_one]
  rw [heval]
  refine (norm_sum_eval_le_coeffL1Norm_mul_sup hn m b z _
    (firstMainWitnessPoly_support hn)).trans ?_
  refine mul_le_mul_of_nonneg_right (coeffL1Norm_firstMainWitnessPoly_le hw) ?_
  exact le_trans (norm_nonneg _) (Finset.le_sup' (fun ν => ‖∑ j, b j * z j ^ ν‖)
    (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))

/-- **Turán's First Main Theorem** (standard `2e` form; [Turan1984], Theorem 7.1;
[Montgomery1994], Ch. 5): if `1 ≤ n` and `1 ≤ ‖z j‖` for all `j : Fin n`, then for every
`m : ℕ` and `b : Fin n → ℂ`,
`(n / (2 * Real.exp 1 * (m + n))) ^ n * ‖∑ j, b j‖ ≤ max_{ν ∈ [m+1, m+n]} ‖∑ j, b j * z j ^ ν‖`. -/
theorem firstMainTheorem {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (b z : Fin n → ℂ)
    (hz : ∀ j : Fin n, 1 ≤ ‖z j‖) :
    (n / (2 * Real.exp 1 * (m + n : ℝ))) ^ n * ‖∑ j, b j‖ ≤
      (Finset.Icc (m + 1) (m + n)).sup' ⟨m + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun ν => ‖∑ j, b j * z j ^ ν‖) := by
  have hcomb := firstMainTheorem_comb hn m b z hz
  have hconst := turan_firstMain_const_le m n hn
  have hsup_nn : 0 ≤ (Finset.Icc (m + 1) (m + n)).sup'
      ⟨m + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ (fun ν => ‖∑ j, b j * z j ^ ν‖) :=
    le_trans (norm_nonneg _) (Finset.le_sup' (fun ν => ‖∑ j, b j * z j ^ ν‖)
      (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
  have hcomb' : ‖∑ j, b j‖ ≤ (2 * Real.exp 1 * (m + n : ℝ) / n) ^ n *
      (Finset.Icc (m + 1) (m + n)).sup' ⟨m + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun ν => ‖∑ j, b j * z j ^ ν‖) :=
    hcomb.trans (mul_le_mul_of_nonneg_right hconst hsup_nn)
  have hpos : 0 < (2 * Real.exp 1 * (m + n : ℝ) / n) ^ n := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hmn_pos : (0 : ℝ) < m + n := by positivity
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    positivity
  have hinv : (n / (2 * Real.exp 1 * (m + n : ℝ))) ^ n =
      ((2 * Real.exp 1 * (m + n : ℝ) / n) ^ n)⁻¹ := by
    rw [← inv_pow, inv_div]
  rw [hinv, inv_mul_le_iff₀ hpos]
  exact hcomb'

/-- Sharp `m = 0` specialization of Turán's First Main Theorem:
`‖∑ j, b j‖ ≤ (2 ^ n - 1) * max_{ν ∈ [1, n]} ‖∑ j, b j * z j ^ ν‖`. -/
theorem firstMainTheorem_m_zero {n : ℕ} (hn : 1 ≤ n) (b z : Fin n → ℂ)
    (hz : ∀ j : Fin n, 1 ≤ ‖z j‖) :
    ‖∑ j, b j‖ ≤
      ((2 : ℝ) ^ n - 1) *
        (Finset.Icc 1 n).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
          (fun ν => ‖∑ j, b j * z j ^ ν‖) := by
  have hcomb := firstMainTheorem_comb hn 0 b z hz
  have hsum2 : (∑ k ∈ range n, ((0 + k).choose k : ℝ) * (2 : ℝ) ^ k) = (2 : ℝ) ^ n - 1 := by
    simp only [zero_add, Nat.choose_self, Nat.cast_one, one_mul]
    rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) n]
    norm_num
  rw [← hsum2]
  simpa only [zero_add] using hcomb

/-- Scaled version of Turán's First Main Theorem for `0 < r` and `∀ j, r ≤ ‖z j‖`. -/
theorem firstMainTheorem_of_min_pos {n : ℕ} (hn : 1 ≤ n) (m : ℕ) {r : ℝ} (hr : 0 < r)
    (b z : Fin n → ℂ) (hz : ∀ j : Fin n, r ≤ ‖z j‖) :
    (n / (2 * Real.exp 1 * (m + n : ℝ))) ^ n * ‖∑ j, b j‖ ≤
      (Finset.Icc (m + 1) (m + n)).sup' ⟨m + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun ν => r ^ (-(ν : ℤ)) * ‖∑ j, b j * z j ^ ν‖) := by
  let z' : Fin n → ℂ := fun j => z j / (r : ℂ)
  have hz' : ∀ j : Fin n, 1 ≤ ‖z' j‖ := fun j => by
    simp only [z', norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact (one_le_div hr).mpr (hz j)
  have hmain := firstMainTheorem hn m b z' hz'
  refine hmain.trans_eq ?_
  congr 1
  ext ν
  have hid : ∑ j : Fin n, b j * z' j ^ ν = ((r : ℂ) ^ (-(ν : ℤ))) * ∑ j : Fin n, b j * z j ^ ν := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [z', div_pow, zpow_neg, zpow_natCast]
    ring
  rw [hid, norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hr.le]

end Cslib.NumberTheory.TuranPowerSum
