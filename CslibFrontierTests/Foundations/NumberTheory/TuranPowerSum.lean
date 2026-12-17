/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.NumberTheory.TuranPowerSum
import Mathlib.Tactic.NormNum

/-!
# Witness and Non-Vacuity Tests for `TuranPowerSum`

Concrete witness tests exercising every public component of `Cslib.NumberTheory.TuranPowerSum`
(`PowerSumIdentity`, `FirstMainTheorem`, `SecondMainTheorem`, and `Applications`).
-/

namespace CslibFrontierTests.Foundations.NumberTheory.TuranPowerSum

open scoped BigOperators Polynomial
open Cslib.NumberTheory.TuranPowerSum

/-! ### 1. Polynomial `ℓ¹` norm, truncated inverse product, and Newton identities -/

example :
    coeffL1Norm (0 : ℂ[X]) = 0 ∧
      coeffL1Norm (1 : ℂ[X]) = 1 ∧
      coeffL1Norm (Polynomial.C (3 : ℝ)) = 3 ∧
      coeffL1Norm ((Polynomial.X : ℝ[X]) ^ 4) = 1 := by
  refine ⟨coeffL1Norm_zero, coeffL1Norm_one, ?_, coeffL1Norm_X_pow 4⟩
  rw [coeffL1Norm_C]
  norm_num

example :
    coeffL1Norm ((Polynomial.X - Polynomial.C (2 : ℂ)) * (Polynomial.X - Polynomial.C 3)) ≤
      (1 + ‖(2 : ℂ)‖) * (1 + ‖(3 : ℂ)‖) := by
  refine (coeffL1Norm_mul_le _ _).trans ?_
  exact mul_le_mul (coeffL1Norm_X_sub_C_le _) (coeffL1Norm_X_sub_C_le _)
    (coeffL1Norm_nonneg _) (by positivity)

example :
    truncInvProd (fun _ : ℕ => (2 : ℚ)) 0 1 = 1 ∧
      (1 - Polynomial.C (2 : ℚ) * Polynomial.X) * truncInvProd (fun _ : ℕ => (2 : ℚ)) 1 1 =
        1 - Polynomial.C ((2 : ℚ) * (2 : ℚ)) * Polynomial.X ^ 2 := by
  refine ⟨truncInvProd_zero _ 1, ?_⟩
  rw [one_sub_C_mul_X_mul_truncInvProd (fun _ : ℕ => (2 : ℚ)) 0 1, truncInvProd_zero]
  have h1 := aeval_hsymm_fin_succ (fun _ : ℕ => (2 : ℚ)) 0 0
  rw [MvPolynomial.hsymm_zero, map_one, mul_one] at h1
  have h0 : MvPolynomial.aeval (fun i : Fin 0 => (2 : ℚ)) (MvPolynomial.hsymm (Fin 0) ℚ 1) = 0 :=
    aeval_hsymm_fin_zero_succ (fun _ : ℕ => (2 : ℚ)) 0
  rw [h0, zero_add] at h1
  rw [h1]
  norm_num

example :
    (∏ j ∈ Finset.range 2, (1 - Polynomial.C (if j = 0 then (2 : ℚ) else 3) * Polynomial.X)) *
        truncInvProd (fun j : ℕ => if j = 0 then (2 : ℚ) else 3) 2 1 =
      1 - Polynomial.X ^ 2 * ∑ k ∈ Finset.range 2,
        Polynomial.C ((if k = 0 then (2 : ℚ) else 3) *
          MvPolynomial.aeval (fun i : Fin (k + 1) => if (i : ℕ) = 0 then (2 : ℚ) else 3)
            (MvPolynomial.hsymm (Fin (k + 1)) ℚ 1)) *
          ∏ j ∈ Finset.range k, (1 - Polynomial.C (if j = 0 then (2 : ℚ) else 3) * Polynomial.X) :=
  prod_one_sub_mul_truncInvProd (fun j : ℕ => if j = 0 then (2 : ℚ) else 3) 2 1

example :
    let b : Fin 2 → ℚ := ![1, -1]
    let z : Fin 2 → ℚ := ![2, 3]
    ∑ k ∈ Finset.range 3,
      (∏ j : Fin 2, (Polynomial.X - Polynomial.C (z j))).coeff k *
        (∑ j : Fin 2, b j * z j ^ (1 + k)) = 0 :=
  prod_X_sub_annihilates_powerSum 2 ![1, -1] ![2, 3] 1

example :
    (∑ j ∈ Finset.range 2, ((1 + j).choose j : ℝ) * (2 : ℝ) ^ j) ≤ 6 ∧
      (∑ j ∈ Finset.range 2, ((1 + j).choose j : ℝ) * (2 : ℝ) ^ j) ≤
        (2 * Real.exp 1 * ((1 : ℕ) + (2 : ℕ) : ℝ) / (2 : ℕ)) ^ 2 := by
  have h1 := sum_choose_mul_two_pow_le 1 2 (by omega)
  have h2 := turan_firstMain_const_le 1 2 (by omega)
  exact ⟨h1.trans_eq (by norm_num), h2⟩

/-! ### 2. First Main Theorem witnesses -/

example :
    ‖(1 : ℂ) + 1‖ ≤
      (∑ k ∈ Finset.range 2, ((1 + k).choose k : ℝ) * (2 : ℝ) ^ k) *
        (Finset.Icc (2 : ℕ) 3).sup' ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
          (fun ν => ‖∑ j : Fin 2, (![1, 1] : Fin 2 → ℂ) j * (![1, -1] : Fin 2 → ℂ) j ^ ν‖) := by
  have h := firstMainTheorem_comb (by omega : 1 ≤ 2) 1 ![1, 1] ![1, -1] fun j => by
    fin_cases j <;> simp
  simpa using h

example :
    ((2 : ℝ) / (2 * Real.exp 1 * (1 + 2 : ℝ))) ^ 2 * ‖(1 : ℂ) + 1‖ ≤
      (Finset.Icc (2 : ℕ) 3).sup' ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun ν => ‖∑ j : Fin 2, (![1, 1] : Fin 2 → ℂ) j * (![1, -1] : Fin 2 → ℂ) j ^ ν‖) := by
  have h := firstMainTheorem (by omega : 1 ≤ 2) 1 ![1, 1] ![1, -1] fun j => by
    fin_cases j <;> simp
  simpa using h

example :
    ‖(1 : ℂ) + 1‖ ≤
      ((2 : ℝ) ^ 2 - 1) *
        (Finset.Icc (1 : ℕ) 2).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
          (fun ν => ‖∑ j : Fin 2, (![1, 1] : Fin 2 → ℂ) j * (![1, -1] : Fin 2 → ℂ) j ^ ν‖) := by
  have h := firstMainTheorem_m_zero (by omega : 1 ≤ 2) ![1, 1] ![1, -1] fun j => by
    fin_cases j <;> simp
  simpa using h

example :
    ((2 : ℝ) / (2 * Real.exp 1 * (1 + 2 : ℝ))) ^ 2 * ‖(1 : ℂ) + 2‖ ≤
      (Finset.Icc (2 : ℕ) 3).sup' ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun ν => (2 : ℝ) ^ (-(ν : ℤ)) *
          ‖∑ j : Fin 2, (![1, 2] : Fin 2 → ℂ) j * (![2, -3] : Fin 2 → ℂ) j ^ ν‖) := by
  have hz : ∀ j : Fin 2, (2 : ℝ) ≤ ‖(![2, -3] : Fin 2 → ℂ) j‖ := fun j => by
    fin_cases j <;> norm_num
  have h := firstMainTheorem_of_min_pos (by omega : 1 ≤ 2) 1 (r := 2) (by norm_num)
    ![1, 2] ![2, -3] hz
  simpa using h

/-! ### 3. Chebyshev deviation and Second Main Theorem witnesses -/

example :
    ∃ r ∈ Set.Icc (0 : ℝ) 4, 2 * (1 : ℝ) ^ 2 ≤ ∏ j : Fin 2, |r - (![1, 3] : Fin 2 → ℝ) j| := by
  simpa [show ((4 : ℝ) - 0) / 4 = 1 by norm_num] using
    exists_mem_Icc_prod_abs_sub_ge (by omega : 1 ≤ 2) (by norm_num : (0 : ℝ) < 4) ![1, 3]

example :
    let b : Fin 2 → ℂ := ![3, 2]
    let z : Fin 2 → ℂ := ![2, 1]
    ((2 : ℝ) / (8 * Real.exp 1 * (1 + 2 : ℝ))) ^ 2 *
      (Finset.univ : Finset (Fin 2)).inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun k : Fin 2 => ‖∑ j ∈ Finset.Iic k, b j‖) ≤
      (Finset.Icc (2 : ℕ) 3).sup' ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun ν => ‖∑ j : Fin 2, b j * z j ^ ν‖) := by
  have hanti : Antitone (fun j : Fin 2 => ‖(![2, 1] : Fin 2 → ℂ) j‖) := fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  simpa using secondMainTheorem (by omega : 1 ≤ 2) 1 ![3, 2] ![2, 1] hanti (by norm_num)

example :
    let b : Fin 2 → ℂ := ![3, 2]
    let z : Fin 2 → ℂ := ![1 / 2, 1 / 4]
    ((2 : ℝ) / (8 * Real.exp 1 * (1 + 2 : ℝ))) ^ 2 *
      (Finset.univ : Finset (Fin 2)).inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun k : Fin 2 => ‖∑ j ∈ Finset.Iic k, b j‖) ≤
      (Finset.Icc (2 : ℕ) 3).sup' ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun ν => ‖(![1 / 2, 1 / 4] : Fin 2 → ℂ) ⟨0, by omega⟩‖ ^ (-(ν : ℤ)) *
          ‖∑ j : Fin 2, b j * z j ^ ν‖) := by
  have hanti : Antitone (fun j : Fin 2 => ‖(![1 / 2, 1 / 4] : Fin 2 → ℂ) j‖) := fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢; norm_num
  simpa using secondMainTheorem_of_antitone_pos (by omega : 1 ≤ 2) 1
    ![3, 2] ![1 / 2, 1 / 4] hanti (by norm_num)

example :
    ((2 : ℝ) / (8 * Real.exp 1 * (1 + 2 : ℝ))) ^ 2 ≤
      (Finset.Icc (2 : ℕ) 3).sup' ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun ν => ‖∑ j : Fin 2, (![1 / 2, 2] : Fin 2 → ℂ) j ^ ν‖) := by
  simpa using secondMainTheorem_one (by omega : 1 ≤ 2) 1 ![1 / 2, 2] ⟨1, by norm_num⟩

/-! ### 4. Classical analytic and algebraic applications -/

example :
    ((2 : ℝ) / (Real.exp 1 * (1 + 2 * 2 : ℝ))) ^ (2 * 2) * |∑ j : Fin 2, (![1, 2] : Fin 2 → ℝ) j| ≤
      (Finset.Icc (2 : ℕ) 5).sup' ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun ν => |∑ j : Fin 2, (![1, 2] : Fin 2 → ℝ) j *
          Real.cos ((ν : ℝ) * (![0, 1] : Fin 2 → ℝ) j)|) := by
  simpa using cos_sum_sup_ge (by omega : 1 ≤ 2) 1 ![1, 2] ![0, 1]

example :
    ∃ t ∈ Set.Icc (1 : ℝ) 3,
      ((2 : ℝ) / (2 * Real.exp 1 * (1 + 2 : ℝ))) ^ 2 * ‖(1 : ℂ) + 2‖ ≤
        ‖∑ j : Fin 2, (![1, 2] : Fin 2 → ℂ) j *
          Complex.exp ((![1, 0] : Fin 2 → ℂ) j * (t : ℂ))‖ := by
  have hα : ∀ j : Fin 2, 0 ≤ ((![1, 0] : Fin 2 → ℂ) j).re := fun j => by
    fin_cases j <;> norm_num
  have h := expPoly_sup_ge_of_firstMain (by omega : 1 ≤ 2) (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) < 2) ![1, 2] ![1, 0] hα
  simpa [show (1 : ℝ) + 2 = 3 by norm_num] using h

example :
    let b : Fin 2 → ℂ := ![3, 2]
    let α : Fin 2 → ℂ := ![1, 0]
    ∃ t ∈ Set.Icc (1 : ℝ) 3,
      ((2 : ℝ) / (8 * Real.exp 1 * (1 + 2 : ℝ))) ^ 2 *
        (Finset.univ : Finset (Fin 2)).inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          (fun k : Fin 2 => ‖∑ j ∈ Finset.Iic k, b j‖) ≤
        ‖∑ j : Fin 2, b j * Complex.exp (α j * (t : ℂ))‖ := by
  have hanti : Antitone (fun j : Fin 2 => ((![1, 0] : Fin 2 → ℂ) j).re) := fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have h := expPoly_sup_ge_of_secondMain (by omega : 1 ≤ 2) (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) < 2) ![3, 2] ![1, 0] hanti (by norm_num)
  simpa [show (1 : ℝ) + 2 = 3 by norm_num] using h

example :
    let b : Fin 2 → ℂ := ![3, 2]
    let s : Fin 2 → ℂ := ![1, 0]
    ∃ x ∈ Set.Icc (2 : ℝ) ((2 : ℝ) ^ (2 : ℝ)),
      ((2 - 1 : ℝ) / (8 * Real.exp 1 * 2)) ^ 2 *
        (Finset.univ : Finset (Fin 2)).inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          (fun k : Fin 2 => ‖∑ j ∈ Finset.Iic k, b j‖) ≤
        ‖∑ j : Fin 2, b j * (x : ℂ) ^ (s j)‖ := by
  have hanti : Antitone (fun j : Fin 2 => ((![1, 0] : Fin 2 → ℂ) j).re) := fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  exact dirichletPoly_sup_ge (by omega : 1 ≤ 2) (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (1 : ℝ) < 2) ![3, 2] ![1, 0] hanti (by norm_num)

example (b : Fin 2 → ℚ)
    (hvan : ∀ ν ∈ Finset.Icc 3 4, ∑ j : Fin 2, b j * (![2, 3] : Fin 2 → ℚ) j ^ ν = 0) :
    (∀ ν : ℕ, ∑ j : Fin 2, b j * (![2, 3] : Fin 2 → ℚ) j ^ ν = 0) ∧
      b 0 = 0 ∧ b 1 = 0 := by
  have hz : ∀ j : Fin 2, (![2, 3] : Fin 2 → ℚ) j ≠ 0 := fun j => by fin_cases j <;> norm_num
  have hinj : Function.Injective (![2, 3] : Fin 2 → ℚ) := fun i j h => by
    fin_cases i <;> fin_cases j <;> simp at h ⊢
  have hall := powerSum_eq_zero_forall_of_Icc_eq_zero 2 b ![2, 3] hz hvan
  have hb := eq_zero_of_powerSum_Icc_eq_zero 2 b ![2, 3] hz hinj hvan
  exact ⟨hall, hb 0, hb 1⟩

end CslibFrontierTests.Foundations.NumberTheory.TuranPowerSum
