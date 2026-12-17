/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.NumberTheory.TuranPowerSum.FirstMainTheorem
public import CslibFrontier.Foundations.NumberTheory.TuranPowerSum.SecondMainTheorem
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical Applications of Turán's Power-Sum Theorems

This module records classical consequences of Turán's First and Second Main Theorems
([Turan1984]; [Montgomery1994], Ch. 5):

* `Cslib.NumberTheory.TuranPowerSum.cos_sum_sup_ge`: lower bound on a block of `2 * n`
  consecutive harmonics for real cosine sums `∑ j, b j * Real.cos (ν * θ j)`.
* `Cslib.NumberTheory.TuranPowerSum.expPoly_sup_ge_of_firstMain`: continuous-time exponential
  polynomial lower bound on `[a, a + d]` (`0 ≤ a`, `0 < d`) via Turán's First Main Theorem.
* `Cslib.NumberTheory.TuranPowerSum.expPoly_sup_ge_of_secondMain`: continuous-time exponential
  polynomial lower bound on `[a, a + d]` (`0 ≤ a`, `0 < d`) via Turán's Second Main Theorem.
* `Cslib.NumberTheory.TuranPowerSum.dirichletPoly_sup_ge`: Dirichlet polynomial lower bound on
  `[X, X ^ B]` (`1 < X`, `1 < B`) via the logarithmic substitution `t = Real.log x`.
* `Cslib.NumberTheory.TuranPowerSum.powerSum_eq_zero_forall_of_Icc_eq_zero` and
  `Cslib.NumberTheory.TuranPowerSum.eq_zero_of_powerSum_Icc_eq_zero`: annihilation recurrence
  and uniqueness for `n` consecutive vanishing generalized power sums over a field.

## References

* [H. L. Montgomery, *Ten Lectures on the Interface Between Analytic Number Theory and Harmonic
  Analysis*][Montgomery1994]
* [P. Turán, *On a New Method of Analysis and Its Applications*][Turan1984]
-/

public section

namespace Cslib.NumberTheory.TuranPowerSum

open scoped BigOperators Polynomial
open Finset Polynomial

/-! ### Cosine sums on the unit circle -/

private lemma complex_exp_add_neg_div_two (x : ℝ) :
    (Complex.exp ((x : ℂ) * Complex.I) + Complex.exp (-(x : ℂ) * Complex.I)) / 2 =
      (Real.cos x : ℂ) := by
  have hpos := Complex.exp_mul_I (x : ℂ)
  have hneg := Complex.exp_mul_I (-(x : ℂ))
  rw [hpos, hneg, Complex.cos_neg, Complex.sin_neg]
  rw [show (Real.cos x : ℂ) = Complex.cos x by simp [Complex.ofReal_cos]]
  ring

/-- Lower bound for cosine sums via Turán's First Main Theorem ([Montgomery1994], Ch. 5;
[Turan1984]): for `1 ≤ n`, `m : ℕ`, `b θ : Fin n → ℝ`,
`(n / (Real.exp 1 * (m + 2 * n))) ^ (2 * n) * |∑ j, b j| ≤`
`max_{m + 1 ≤ ν ≤ m + 2 * n} |∑ j, b j * Real.cos (ν * θ j)|`. -/
theorem cos_sum_sup_ge {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (b θ : Fin n → ℝ) :
    ((n : ℝ) / (Real.exp 1 * (m + 2 * n : ℝ))) ^ (2 * n) * |∑ j : Fin n, b j| ≤
      (Finset.Icc (m + 1) (m + 2 * n)).sup'
        ⟨m + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun ν => |∑ j : Fin n, b j * Real.cos ((ν : ℝ) * θ j)|) := by
  let b₂ : Fin (n + n) → ℂ := Fin.addCases (fun j => (b j : ℂ) / 2) (fun j => (b j : ℂ) / 2)
  let z₂ : Fin (n + n) → ℂ := Fin.addCases
    (fun j => Complex.exp ((θ j : ℂ) * Complex.I))
    (fun j => Complex.exp (-(θ j : ℂ) * Complex.I))
  have hz₂ : ∀ k : Fin (n + n), 1 ≤ ‖z₂ k‖ := fun k => by
    by_cases hk : k.val < n
    · rw [show k = Fin.castAdd n ⟨k.val, hk⟩ from Fin.ext rfl]
      dsimp only [z₂]
      rw [Fin.addCases_left]
      simp [Complex.norm_exp_ofReal_mul_I]
    · rw [show k = Fin.natAdd n ⟨k.val - n, by omega⟩ from Fin.ext (by simp; omega)]
      dsimp only [z₂]
      rw [Fin.addCases_right]
      simp [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  have hmain := firstMainTheorem (by omega : 1 ≤ n + n) m b₂ z₂ hz₂
  have hsum_b : ‖∑ k : Fin (n + n), b₂ k‖ = |∑ j : Fin n, b j| := by
    rw [Fin.sum_univ_add]
    simp only [b₂, Fin.addCases_left, Fin.addCases_right, ← Finset.sum_add_distrib, add_halves]
    rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
  have hsum_ν : ∀ ν : ℕ, ‖∑ k : Fin (n + n), b₂ k * z₂ k ^ ν‖ =
      |∑ j : Fin n, b j * Real.cos ((ν : ℝ) * θ j)| := fun ν => by
    rw [Fin.sum_univ_add]
    simp only [b₂, z₂, Fin.addCases_left, Fin.addCases_right, ← Finset.sum_add_distrib]
    have hcos : ∑ j : Fin n, ((b j : ℂ) / 2 * Complex.exp ((θ j : ℂ) * Complex.I) ^ ν +
        (b j : ℂ) / 2 * Complex.exp (-(θ j : ℂ) * Complex.I) ^ ν) =
        ((∑ j : Fin n, b j * Real.cos ((ν : ℝ) * θ j) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, Complex.ofReal_mul]
      rw [show (ν : ℕ) * ((θ j : ℂ) * Complex.I) = (((ν : ℝ) * θ j : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      rw [show (ν : ℕ) * (-(θ j : ℂ) * Complex.I) = -(((ν : ℝ) * θ j : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      rw [← complex_exp_add_neg_div_two ((ν : ℝ) * θ j)]
      ring
    rw [hcos, Complex.norm_real, Real.norm_eq_abs]
  have hconst : ((n + n : ℕ) : ℝ) / (2 * Real.exp 1 * (m + (n + n : ℕ) : ℝ)) =
      (n : ℝ) / (Real.exp 1 * (m + 2 * n : ℝ)) := by
    have hmn0 : (m + 2 * n : ℝ) ≠ 0 := by positivity
    push_cast; field_simp; ring
  have hcongr_sup : (Finset.Icc (m + 1) (m + (n + n))).sup'
      ⟨m + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
      (fun ν => ‖∑ k : Fin (n + n), b₂ k * z₂ k ^ ν‖) =
      (Finset.Icc (m + 1) (m + 2 * n)).sup'
        ⟨m + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun ν => |∑ j : Fin n, b j * Real.cos ((ν : ℝ) * θ j)|) :=
    Finset.sup'_congr ⟨m + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
      (by rw [show n + n = 2 * n by omega]) fun ν _ => hsum_ν ν
  rw [hsum_b, hconst] at hmain
  have hres := hmain.trans_eq hcongr_sup
  rwa [show n + n = 2 * n by omega] at hres

/-! ### Exponential and Dirichlet polynomials on intervals -/

private lemma expPoly_step_spec {n : ℕ} (hn : 1 ≤ n) {a d : ℝ} (ha : 0 ≤ a) (hd : 0 < d) :
    let h := d / n
    let m := Nat.floor (a / h)
    0 < h ∧ (m : ℝ) + n ≤ (n : ℝ) * (a + d) / d ∧
      ∀ ν ∈ Finset.Icc (m + 1) (m + n), (ν : ℝ) * h ∈ Set.Icc a (a + d) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hh : 0 < d / n := div_pos hd hn_pos
  let m := Nat.floor (a / (d / n))
  have hm_le : (m : ℝ) ≤ a / (d / n) := Nat.floor_le (div_nonneg ha hh.le)
  have hm_gt : a / (d / n) < m + 1 := Nat.lt_floor_add_one _
  have hm_bound : (m : ℝ) + n ≤ (n : ℝ) * (a + d) / d := by
    calc (m : ℝ) + n ≤ a / (d / n) + n := by linarith
      _ = (n : ℝ) * (a + d) / d := by field_simp [hn_pos.ne', hd.ne']
  refine ⟨hh, hm_bound, fun ν hν => ⟨?_, ?_⟩⟩
  · have hν1 : (m + 1 : ℝ) ≤ ν := by exact_mod_cast (Finset.mem_Icc.mp hν).1
    have hlt : a < (m + 1 : ℝ) * (d / n) := (div_lt_iff₀ hh).mp hm_gt
    exact (hlt.trans_le (mul_le_mul_of_nonneg_right hν1 hh.le)).le
  · have hν2 : (ν : ℝ) ≤ m + n := by exact_mod_cast (Finset.mem_Icc.mp hν).2
    have hle : (m : ℝ) * (d / n) ≤ a := (le_div_iff₀ hh).mp hm_le
    have hnh : (n : ℝ) * (d / n) = d := mul_div_cancel₀ d hn_pos.ne'
    calc (ν : ℝ) * (d / n) ≤ ((m : ℝ) + n) * (d / n) := mul_le_mul_of_nonneg_right hν2 hh.le
      _ = (m : ℝ) * (d / n) + (n : ℝ) * (d / n) := by ring
      _ ≤ a + d := by linarith

private lemma expPoly_sup_ge_of_powerSum_bound {n : ℕ} (hn : 1 ≤ n) {a d C W : ℝ}
    (hC : 0 < C) (hW : 0 ≤ W) (ha : 0 ≤ a) (hd : 0 < d) (b α : Fin n → ℂ)
    (hmain : ((n : ℝ) / (C * Real.exp 1 * (Nat.floor (a / (d / n)) + n : ℝ))) ^ n * W ≤
      (Finset.Icc (Nat.floor (a / (d / n)) + 1) (Nat.floor (a / (d / n)) + n)).sup'
        ⟨Nat.floor (a / (d / n)) + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun ν => ‖∑ j : Fin n, b j * Complex.exp (α j * ((d / n : ℝ) : ℂ)) ^ ν‖)) :
    ∃ t ∈ Set.Icc a (a + d),
      (d / (C * Real.exp 1 * (a + d))) ^ n * W ≤
        ‖∑ j : Fin n, b j * Complex.exp (α j * (t : ℂ))‖ := by
  let h := d / n
  let m := Nat.floor (a / h)
  obtain ⟨hh, hm_bound, ht_mem⟩ := expPoly_step_spec hn ha hd
  let z : Fin n → ℂ := fun j => Complex.exp (α j * (h : ℂ))
  have hconst : (d / (C * Real.exp 1 * (a + d))) ^ n ≤
      ((n : ℝ) / (C * Real.exp 1 * (m + n : ℝ))) ^ n := by
    refine pow_le_pow_left₀ (by positivity) ?_ n
    have hmn_pos : (0 : ℝ) < m + n := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hle : d * (m + n : ℝ) ≤ (n : ℝ) * (a + d) :=
      (mul_le_mul_of_nonneg_left hm_bound hd.le).trans_eq (mul_div_cancel₀ _ hd.ne')
    have hCexp : 0 < C * Real.exp 1 := mul_pos hC (Real.exp_pos 1)
    calc d * (C * Real.exp 1 * (m + n : ℝ)) = (C * Real.exp 1) * (d * (m + n : ℝ)) := by ring
      _ ≤ (C * Real.exp 1) * ((n : ℝ) * (a + d)) := mul_le_mul_of_nonneg_left hle hCexp.le
      _ = (n : ℝ) * (C * Real.exp 1 * (a + d)) := by ring
  have hne : (Finset.Icc (m + 1) (m + n)).Nonempty := ⟨m + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨ν, hν_mem, hν_eq⟩ := Finset.exists_mem_eq_sup' hne (fun ν => ‖∑ j : Fin n, b j * z j ^ ν‖)
  refine ⟨(ν : ℝ) * h, ht_mem ν hν_mem, ?_⟩
  have hpow : ∑ j : Fin n, b j * z j ^ ν =
      ∑ j : Fin n, b j * Complex.exp (α j * (((ν : ℝ) * h : ℝ) : ℂ)) :=
    Finset.sum_congr rfl fun j _ => by
      simp only [z, ← Complex.exp_natCast_mul]
      congr 2; push_cast; ring
  calc (d / (C * Real.exp 1 * (a + d))) ^ n * W
      ≤ ((n : ℝ) / (C * Real.exp 1 * (m + n : ℝ))) ^ n * W :=
        mul_le_mul_of_nonneg_right hconst hW
    _ ≤ ‖∑ j : Fin n, b j * z j ^ ν‖ := hmain.trans_eq hν_eq
    _ = ‖∑ j : Fin n, b j * Complex.exp (α j * (((ν : ℝ) * h : ℝ) : ℂ))‖ := by rw [hpow]

/-- Continuous-time exponential polynomial lower bound on `[a, a + d]` (`0 ≤ a`, `0 < d`)
via Turán's First Main Theorem ([Turan1984]; [Montgomery1994], Ch. 5):
when `∀ j, 0 ≤ (α j).re`, there exists `t ∈ Set.Icc a (a + d)` with
`(d / (2 * Real.exp 1 * (a + d))) ^ n * ‖∑ j, b j‖ ≤ ‖∑ j, b j * Complex.exp (α j * t)‖`. -/
theorem expPoly_sup_ge_of_firstMain {n : ℕ} (hn : 1 ≤ n) {a d : ℝ} (ha : 0 ≤ a) (hd : 0 < d)
    (b α : Fin n → ℂ) (hα : ∀ j : Fin n, 0 ≤ (α j).re) :
    ∃ t ∈ Set.Icc a (a + d),
      (d / (2 * Real.exp 1 * (a + d))) ^ n * ‖∑ j : Fin n, b j‖ ≤
        ‖∑ j : Fin n, b j * Complex.exp (α j * (t : ℂ))‖ := by
  have hh : 0 < d / n := div_pos hd (Nat.cast_pos.mpr hn)
  have hz : ∀ j : Fin n, 1 ≤ ‖Complex.exp (α j * ((d / n : ℝ) : ℂ))‖ := fun j => by
    simp only [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Real.one_le_exp_iff]
    exact mul_nonneg (hα j) hh.le
  exact expPoly_sup_ge_of_powerSum_bound hn (by norm_num) (norm_nonneg _) ha hd b α
    (firstMainTheorem hn (Nat.floor (a / (d / n))) b _ hz)

/-- Continuous-time exponential polynomial lower bound on `[a, a + d]` (`0 ≤ a`, `0 < d`)
via Turán's Second Main Theorem ([Turan1984]; [Montgomery1994], Ch. 5):
for `Antitone (fun j => (α j).re)` and `0 ≤ (α ⟨0, hn⟩).re`, there exists `t ∈ Set.Icc a (a + d)`
with `(d / (8 * Real.exp 1 * (a + d))) ^ n * min_k ‖∑ j ≤ k, b j‖ ≤`
`‖∑ j, b j * Complex.exp (α j * t)‖`. -/
theorem expPoly_sup_ge_of_secondMain {n : ℕ} (hn : 1 ≤ n) {a d : ℝ} (ha : 0 ≤ a) (hd : 0 < d)
    (b α : Fin n → ℂ) (hα_anti : Antitone (fun j => (α j).re)) (hα0 : 0 ≤ (α ⟨0, hn⟩).re) :
    ∃ t ∈ Set.Icc a (a + d),
      (d / (8 * Real.exp 1 * (a + d))) ^ n *
        (Finset.univ : Finset (Fin n)).inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          (fun k : Fin n => ‖∑ j ∈ Finset.Iic k, b j‖) ≤
        ‖∑ j : Fin n, b j * Complex.exp (α j * (t : ℂ))‖ := by
  have hh : 0 < d / n := div_pos hd (Nat.cast_pos.mpr hn)
  have hz_anti : Antitone (fun j => ‖Complex.exp (α j * ((d / n : ℝ) : ℂ))‖) := fun i j hij => by
    simp only [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (hα_anti hij) hh.le
  have hz0 : 1 ≤ ‖Complex.exp (α ⟨0, hn⟩ * ((d / n : ℝ) : ℂ))‖ := by
    simp only [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Real.one_le_exp_iff]
    exact mul_nonneg hα0 hh.le
  exact expPoly_sup_ge_of_powerSum_bound hn (by norm_num)
    (Finset.le_inf' _ _ fun _ _ => norm_nonneg _) ha hd b α
    (secondMainTheorem hn (Nat.floor (a / (d / n))) b _ hz_anti hz0)

/-- Dirichlet polynomial lower bound on `[X, X ^ B]` (`1 < X`, `1 < B`) via Turán's Second Main
Theorem ([Turan1984]; [Montgomery1994], Ch. 5):
for `Antitone (fun j => (s j).re)` and `0 ≤ (s ⟨0, hn⟩).re`, there exists `x ∈ Set.Icc X (X ^ B)`
such that `((B - 1) / (8 * Real.exp 1 * B)) ^ n * min_k ‖∑ j ≤ k, b j‖ ≤`
`‖∑ j, b j * (x : ℂ) ^ (s j)‖`. -/
theorem dirichletPoly_sup_ge {n : ℕ} (hn : 1 ≤ n) {X B : ℝ} (hX : 1 < X) (hB : 1 < B)
    (b s : Fin n → ℂ) (hs_anti : Antitone (fun j => (s j).re)) (hs0 : 0 ≤ (s ⟨0, hn⟩).re) :
    ∃ x ∈ Set.Icc X (X ^ B),
      ((B - 1) / (8 * Real.exp 1 * B)) ^ n *
        (Finset.univ : Finset (Fin n)).inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          (fun k : Fin n => ‖∑ j ∈ Finset.Iic k, b j‖) ≤
        ‖∑ j : Fin n, b j * (x : ℂ) ^ (s j)‖ := by
  have ha : 0 ≤ Real.log X := (Real.log_pos hX).le
  have hlog_pos : 0 < Real.log X := Real.log_pos hX
  have hd : 0 < (B - 1) * Real.log X := mul_pos (sub_pos.mpr hB) hlog_pos
  obtain ⟨t, ht_mem, ht_bound⟩ := expPoly_sup_ge_of_secondMain hn ha hd b s hs_anti hs0
  refine ⟨Real.exp t, ⟨?_, ?_⟩, ?_⟩
  · calc X = Real.exp (Real.log X) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp t := Real.exp_le_exp.mpr ht_mem.1
  · calc Real.exp t ≤ Real.exp (Real.log X + (B - 1) * Real.log X) :=
          Real.exp_le_exp.mpr ht_mem.2
      _ = Real.exp (Real.log X * B) := by congr 1; ring
      _ = X ^ B := (Real.rpow_def_of_pos (by linarith) B).symm
  · have hconst : (B - 1) / (8 * Real.exp 1 * B) =
        ((B - 1) * Real.log X) / (8 * Real.exp 1 * (Real.log X + (B - 1) * Real.log X)) := by
      have hB0 : B ≠ 0 := by linarith
      have hl0 : Real.log X ≠ 0 := hlog_pos.ne'
      field_simp; ring
    have hexp_pow : ∀ j : Fin n, ((Real.exp t : ℝ) : ℂ) ^ (s j) = Complex.exp (s j * (t : ℂ)) :=
      fun j => by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne')]
        have hlog : Complex.log ((Real.exp t : ℝ) : ℂ) = (t : ℂ) := by
          rw [Complex.ofReal_exp]
          exact Complex.log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le])
        rw [hlog, mul_comm]
    simp_rw [hexp_pow]
    rwa [hconst]

/-! ### Annihilation recurrence and uniqueness for shifted power sums -/

/-- If `n` consecutive power sums `∑ j, b j * z j ^ ν` (`m + 1 ≤ ν ≤ m + n`) vanish over a field
and every `z j ≠ 0`, then `∑ j, b j * z j ^ ν = 0` for all `ν : ℕ` (by Cayley–Hamilton
annihilation via `prod_X_sub_annihilates_powerSum`). -/
theorem powerSum_eq_zero_forall_of_Icc_eq_zero {K : Type*} [Field K] {n : ℕ} (m : ℕ)
    (b z : Fin n → K) (hz : ∀ j : Fin n, z j ≠ 0)
    (hvan : ∀ ν ∈ Finset.Icc (m + 1) (m + n), ∑ j : Fin n, b j * z j ^ ν = 0) :
    ∀ ν : ℕ, ∑ j : Fin n, b j * z j ^ ν = 0 := by
  let S : ℕ → K := fun ν => ∑ j : Fin n, b j * z j ^ ν
  let P : K[X] := ∏ j : Fin n, (X - C (z j))
  have hPmon : P.Monic := Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _
  have hPdeg : P.natDegree = n := by
    dsimp only [P]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _]
    simp
  have hPn : P.coeff n = 1 := by rw [← hPdeg]; exact hPmon.leadingCoeff
  have hP0 : P.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      zero_sub]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => neg_ne_zero.mpr (hz j)
  have hup : ∀ N : ℕ, S (m + 1 + N) = 0 := fun N => by
    induction N using Nat.strong_induction_on with
    | ind N ih =>
        by_cases hNn : N < n
        · exact hvan (m + 1 + N) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        · have hann := prod_X_sub_annihilates_powerSum n b z (m + 1 + (N - n))
          change ∑ k ∈ range (n + 1), P.coeff k * S (m + 1 + (N - n) + k) = 0 at hann
          rw [Finset.sum_range_succ, hPn, one_mul,
            show m + 1 + (N - n) + n = m + 1 + N by omega] at hann
          have hpre : ∑ k ∈ range n, P.coeff k * S (m + 1 + (N - n) + k) = 0 :=
            Finset.sum_eq_zero fun k hk => by
              have hlt : N - n + k < N := by
                have := Finset.mem_range.mp hk; omega
              rw [show m + 1 + (N - n) + k = m + 1 + (N - n + k) by omega, ih _ hlt, mul_zero]
          rwa [hpre, zero_add] at hann
  have hdown : ∀ d : ℕ, d ≤ m + 1 → S (m + 1 - d) = 0 := fun d => by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
        cases d with
        | zero => intro _; simpa using hup 0
        | succ d =>
            intro hd
            have hann := prod_X_sub_annihilates_powerSum n b z (m + 1 - (d + 1))
            change ∑ k ∈ range (n + 1), P.coeff k * S (m + 1 - (d + 1) + k) = 0 at hann
            rw [Finset.sum_range_succ'] at hann
            have htail : ∑ k ∈ range n, P.coeff (k + 1) * S (m + 1 - (d + 1) + (k + 1)) = 0 :=
              Finset.sum_eq_zero fun k _ => by
                by_cases hkd : k ≤ d
                · rw [show m + 1 - (d + 1) + (k + 1) = m + 1 - (d - k) by omega,
                    ih (d - k) (by omega) (by omega), mul_zero]
                · rw [show m + 1 - (d + 1) + (k + 1) = m + 1 + (k - d) by omega,
                    hup (k - d), mul_zero]
            rw [htail, zero_add, add_zero] at hann
            exact (mul_eq_zero.mp hann).resolve_left hP0
  intro ν
  by_cases hν : ν ≤ m + 1
  · simpa [show m + 1 - (m + 1 - ν) = ν by omega] using hdown (m + 1 - ν) (by omega)
  · simpa [show m + 1 + (ν - (m + 1)) = ν by omega] using hup (ν - (m + 1))

/-- Shifted power-sum uniqueness over any field: if `z : Fin n → K` has distinct nonzero nodes
and `n` consecutive power sums `∑ j, b j * z j ^ ν` (`m + 1 ≤ ν ≤ m + n`) vanish, then `b = 0`. -/
theorem eq_zero_of_powerSum_Icc_eq_zero {K : Type*} [Field K] {n : ℕ} (m : ℕ)
    (b z : Fin n → K) (hz : ∀ j : Fin n, z j ≠ 0) (hinj : Function.Injective z)
    (hvan : ∀ ν ∈ Finset.Icc (m + 1) (m + n), ∑ j : Fin n, b j * z j ^ ν = 0) :
    ∀ i : Fin n, b i = 0 := by
  have hall := powerSum_eq_zero_forall_of_Icc_eq_zero m b z hz hvan
  intro i
  let Q : K[X] := ∏ k ∈ Finset.univ.erase i, (X - C (z k))
  have hsum : ∑ j : Fin n, b j * Q.eval (z j) = 0 := by
    have hexp : ∀ j : Fin n, Q.eval (z j) = ∑ t ∈ range (Q.natDegree + 1), Q.coeff t * z j ^ t :=
      fun j => Polynomial.eval_eq_sum_range (z j)
    simp_rw [hexp, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun t _ => by
      simp_rw [show ∀ j : Fin n, b j * (Q.coeff t * z j ^ t) = Q.coeff t * (b j * z j ^ t) by
        intro j; ring, ← Finset.mul_sum, hall t, mul_zero]
  have hsingle : ∑ j : Fin n, b j * Q.eval (z j) = b i * Q.eval (z i) :=
    Finset.sum_eq_single i (fun j _ hji => by
      have hmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
      rw [mul_eq_zero]
      right
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero hmem (by simp))
      (fun hi => absurd (Finset.mem_univ i) hi)
  rw [hsingle] at hsum
  have hQi : Q.eval (z i) ≠ 0 := by
    simp only [Q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_ne_zero_iff.mpr fun k hk =>
      sub_ne_zero.mpr (hinj.ne (Finset.mem_erase.mp hk).1.symm)
  exact (mul_eq_zero.mp hsum).resolve_right hQi

end Cslib.NumberTheory.TuranPowerSum
