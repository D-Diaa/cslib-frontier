/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Foundations.Analysis.Complex.ExpPoly
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Degree bounds for `exp (P.eval z)` under real-exponent growth

This module upgrades the integer-exponent `exp (P)` theorem from
`CslibFrontier.Foundations.Analysis.Complex.ExpPoly` to arbitrary real exponents `ρ ≥ 0`:
if `Re (P z) ≤ C * (1 + ‖z‖) ^ ρ` (or `‖exp (P z)‖ ≤ exp (C * (1 + ‖z‖) ^ ρ)`, or
`log (1 + ‖exp (P z)‖) ≤ C * (1 + ‖z‖) ^ ρ`), then `P.natDegree ≤ ⌊ρ⌋` ([Hadamard1893],
§14, eqs. (17)–(18), pp. 187–188). Combining this with `zero_free_polynomial_growth_is_exp_poly`
yields the full real-exponent representation `H z = exp (P.eval z)` with `P.natDegree ≤ ⌊ρ⌋`
(`zero_free_rpow_growth_is_exp_poly`).

Adapted from `AlexKontorovich/PrimeNumberTheoremAnd` (commit
`471f10c8164d59ed782680c5cd5d884e632e43c9`, modules `ExpPoly.Growth` and `ExpGrowth`).

## Main results

* `Cslib.ForMathlib.Complex.natDegree_le_floor_of_re_eval_le`: `(P.eval z).re ≤ C * (1 + ‖z‖) ^ ρ`
  implies `P.natDegree ≤ ⌊ρ⌋`.
* `Cslib.ForMathlib.Complex.natDegree_le_floor_of_growth_exp_eval`:
  `Real.log (1 + ‖Complex.exp (P.eval z)‖) ≤ C * (1 + ‖z‖) ^ ρ` implies `P.natDegree ≤ ⌊ρ⌋`.
* `Cslib.ForMathlib.Complex.natDegree_le_floor_of_exp_eval_norm_bound`:
  `‖Complex.exp (P.eval z)‖ ≤ Real.exp (C * (1 + ‖z‖) ^ τ)` implies `P.natDegree ≤ ⌊τ⌋`.
* `Cslib.ForMathlib.Complex.zero_free_rpow_growth_is_exp_poly`: zero-free entire `H` with
  `‖H z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ)` (`0 ≤ ρ`) equals `Complex.exp ∘ P.eval` for a
  polynomial `P` with `P.natDegree ≤ ⌊ρ⌋` ([Hadamard1893], §14, eq. (18), pp. 187–188).

## References

* [J. Hadamard, *Étude sur les propriétés des fonctions entières et en particulier d'une fonction
  considérée par Riemann*, J. Math. Pures Appl. (4) 9, 171–215][Hadamard1893]
-/

public section

noncomputable section

namespace Cslib.ForMathlib.Complex

open Filter Polynomial Real

/-- Along a ray aligning the leading term with the positive real axis, `(P.eval z).re` grows at
least as `(‖P.leadingCoeff‖ / 2) * ‖z‖ ^ P.natDegree` for large `‖z‖`. -/
private lemma exists_z_norm_eq_re_eval_ge (P : Polynomial ℂ) (hn : 0 < P.natDegree) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      ∃ z : ℂ, ‖z‖ = R ∧ (‖P.leadingCoeff‖ / 2) * R ^ P.natDegree ≤ (P.eval z).re := by
  let n : ℕ := P.natDegree
  let a : ℂ := P.leadingCoeff
  have ha_pos : 0 < ‖a‖ :=
    norm_pos_iff.mpr <| Polynomial.leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hn)
  let w : ℂ := Complex.exp (-(Complex.arg a : ℂ) / n * Complex.I)
  have hw_norm : ‖w‖ = 1 := by
    simpa [w, neg_div] using Complex.norm_exp_ofReal_mul_I (-Complex.arg a / n)
  have ha_mul : a * w ^ n = (‖a‖ : ℂ) := by
    have hpow : w ^ n = Complex.exp (-(Complex.arg a : ℂ) * Complex.I) := by
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      rw [← Complex.exp_natCast_mul]; congr 1; field_simp [hnC]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I a, hpow]
    rw [mul_assoc, ← Complex.exp_add]; simp
  let S : ℝ := ∑ i ∈ Finset.range n, ‖P.coeff i‖
  refine ⟨max 1 (2 * S / ‖a‖), lt_of_lt_of_le one_pos (le_max_left _ _), fun R hR => ?_⟩
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  let z : ℂ := (R : ℂ) * w
  refine ⟨z, by simp [z, hw_norm, abs_of_nonneg hR0], ?_⟩
  have h_eval : P.eval z = (∑ i ∈ Finset.range n, P.coeff i * z ^ i) + a * z ^ n := by
    simp [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, n, a]
  have h_lead : (a * z ^ n).re = ‖a‖ * R ^ n := by
    calc (a * z ^ n).re
        = (((R ^ n : ℝ) : ℂ) * (a * w ^ n)).re := by
            congr 1; simp [z, mul_pow, Complex.ofReal_pow]; ring
      _ = ‖a‖ * R ^ n := by
          rw [ha_mul, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
  have h_lower : ‖∑ i ∈ Finset.range n, P.coeff i * z ^ i‖ ≤ S * R ^ (n - 1) := by
    refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun i hi => ?_).trans_eq
      (Finset.sum_mul ..).symm
    simpa [z, hw_norm, abs_of_nonneg hR0] using mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hR1 (Nat.le_pred_of_lt (Finset.mem_range.1 hi))) (norm_nonneg _)
  have hS : S * R ^ (n - 1) ≤ (‖a‖ / 2) * R ^ n := by
    have hSR : 2 * S ≤ ‖a‖ * R := by
      simpa [mul_div_cancel₀ _ ha_pos.ne'] using
        mul_le_mul_of_nonneg_left ((le_max_right 1 _).trans hR) ha_pos.le
    calc S * R ^ (n - 1) ≤ (‖a‖ / 2 * R) * R ^ (n - 1) := by gcongr; linarith
      _ = (‖a‖ / 2) * R ^ n := by rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hn]
  have hsum_re :
      (P.eval z).re = (∑ i ∈ Finset.range n, P.coeff i * z ^ i).re + ‖a‖ * R ^ n := by
    rw [h_eval, Complex.add_re, h_lead]
  linarith [neg_le_of_abs_le (Complex.abs_re_le_norm (∑ i ∈ Finset.range n, P.coeff i * z ^ i))]

/-- If `(P.eval z).re ≤ C * (1 + ‖z‖) ^ ρ` everywhere (`0 ≤ ρ`), then `P.natDegree ≤ ⌊ρ⌋`
([Hadamard1893], eq. (17), p. 187; §14, p. 188). -/
theorem natDegree_le_floor_of_re_eval_le {ρ C : ℝ} (hρ : 0 ≤ ρ) (P : Polynomial ℂ)
    (hre : ∀ z : ℂ, (Polynomial.eval z P).re ≤ C * (1 + ‖z‖) ^ ρ) :
    P.natDegree ≤ Nat.floor ρ := by
  by_cases hdeg : P.natDegree = 0
  · simp [hdeg]
  obtain ⟨R₀, -, hray⟩ := exists_z_norm_eq_re_eval_ge P (Nat.pos_of_ne_zero hdeg)
  let c : ℝ := ‖P.leadingCoeff‖ / 2
  have hcpos : 0 < c := half_pos <| norm_pos_iff.2 <|
    Polynomial.leadingCoeff_ne_zero.2 fun h0 => by simp [h0] at hdeg
  refine (Nat.le_floor_iff hρ).2 <| le_of_not_gt fun hnlt => ?_
  let C' : ℝ := max C 0
  let K : ℝ := C' * (2 : ℝ) ^ ρ / c
  obtain ⟨R₁, hR₁⟩ :=
    eventually_atTop.1 ((tendsto_rpow_atTop (sub_pos.2 hnlt)).eventually_ge_atTop (K + 1))
  let R : ℝ := max (max R₀ 1) R₁
  have hR1 : 1 ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hRpos : 0 < R := zero_lt_one.trans_le hR1
  obtain ⟨z, hz_norm, hz_re⟩ := hray R ((le_max_left _ _).trans (le_max_left _ _))
  have hbound : c * R ^ (P.natDegree : ℝ) ≤ C' * (2 : ℝ) ^ ρ * R ^ ρ := by
    calc c * R ^ (P.natDegree : ℝ)
        = c * R ^ P.natDegree := by rw [Real.rpow_natCast]
      _ ≤ C' * (1 + R) ^ ρ :=
          hz_re.trans ((hz_norm ▸ hre z).trans (by gcongr; exact le_max_left C 0))
      _ ≤ C' * (2 * R) ^ ρ := by gcongr; linarith
      _ = C' * (2 : ℝ) ^ ρ * R ^ ρ := by rw [Real.mul_rpow (by norm_num) hRpos.le, mul_assoc]
  have hRδ_le : R ^ ((P.natDegree : ℝ) - ρ) ≤ K := by
    rw [Real.rpow_sub hRpos, div_le_iff₀ (Real.rpow_pos_of_pos hRpos _)]
    refine le_of_mul_le_mul_left (hbound.trans_eq ?_) hcpos
    dsimp [K]; field_simp [hcpos.ne']
  linarith [hR₁ R (le_max_right _ _)]

/-- If `Real.log (1 + ‖Complex.exp (P.eval z)‖) ≤ C * (1 + ‖z‖) ^ ρ` everywhere (`0 ≤ ρ`),
then `P.natDegree ≤ ⌊ρ⌋`. -/
theorem natDegree_le_floor_of_growth_exp_eval {ρ C : ℝ} (hρ : 0 ≤ ρ) (P : Polynomial ℂ)
    (hgrowth : ∀ z : ℂ,
      Real.log (1 + ‖Complex.exp (Polynomial.eval z P)‖) ≤ C * (1 + ‖z‖) ^ ρ) :
    P.natDegree ≤ Nat.floor ρ := by
  refine natDegree_le_floor_of_re_eval_le (C := C) hρ P fun z => ?_
  have hpos : 0 < ‖Complex.exp (Polynomial.eval z P)‖ := norm_pos_iff.2 (Complex.exp_ne_zero _)
  calc (Polynomial.eval z P).re
      = Real.log ‖Complex.exp (Polynomial.eval z P)‖ := by simp [Complex.norm_exp]
    _ ≤ Real.log (1 + ‖Complex.exp (Polynomial.eval z P)‖) :=
        Real.log_le_log hpos (by linarith [norm_nonneg (Complex.exp (Polynomial.eval z P))])
    _ ≤ C * (1 + ‖z‖) ^ ρ := hgrowth z

/-- If `‖Complex.exp (P.eval z)‖ ≤ Real.exp (C * (1 + ‖z‖) ^ τ)` everywhere (`0 ≤ τ`),
then `P.natDegree ≤ ⌊τ⌋`. -/
theorem natDegree_le_floor_of_exp_eval_norm_bound {τ C : ℝ} (hτ : 0 ≤ τ) (P : Polynomial ℂ)
    (hbound : ∀ z : ℂ,
      ‖Complex.exp (Polynomial.eval z P)‖ ≤ Real.exp (C * (1 + ‖z‖) ^ τ)) :
    P.natDegree ≤ Nat.floor τ := by
  refine natDegree_le_floor_of_re_eval_le (C := C) hτ P fun z => ?_
  rw [← Real.exp_le_exp, ← Complex.norm_exp]
  exact hbound z

/-- A zero-free entire function `H : ℂ → ℂ` with real-exponent growth
`‖H z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ)` (`0 ≤ ρ`) has the form `H z = Complex.exp (P.eval z)`
for a polynomial `P` with `P.natDegree ≤ ⌊ρ⌋` ([Hadamard1893], §14, eq. (18), pp. 187–188). -/
theorem zero_free_rpow_growth_is_exp_poly {H : ℂ → ℂ} {ρ C : ℝ}
    (hH : Differentiable ℂ H) (h_nonzero : ∀ z, H z ≠ 0) (hρ : 0 ≤ ρ)
    (h_bound : ∀ z, ‖H z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ)) :
    ∃ P : Polynomial ℂ,
      P.natDegree ≤ Nat.floor ρ ∧ ∀ z, H z = Complex.exp (Polynomial.eval z P) := by
  let C' : ℝ := max C 0
  have h_nat : ∀ z, ‖H z‖ ≤ Real.exp (C' * (1 + ‖z‖) ^ (Nat.floor ρ + 1)) := by
    intro z
    refine (h_bound z).trans (Real.exp_le_exp.2 ?_)
    have h1 : (1 : ℝ) ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
    have hpow : (1 + ‖z‖) ^ ρ ≤ (1 + ‖z‖) ^ (Nat.floor ρ + 1) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h1 (by exact_mod_cast (Nat.lt_floor_add_one ρ).le)
    exact (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)).trans
      (mul_le_mul_of_nonneg_left hpow (le_max_right C 0))
  obtain ⟨P, -, hP⟩ := zero_free_polynomial_growth_is_exp_poly hH h_nonzero h_nat
  refine ⟨P, natDegree_le_floor_of_exp_eval_norm_bound (C := C) hρ P fun z => ?_, hP⟩
  simpa [hP z] using h_bound z

private example :
    ∃ P : Polynomial ℂ, P.natDegree ≤ Nat.floor (1 / 2 : ℝ) ∧
      ∀ z, (1 : ℂ) = Complex.exp (Polynomial.eval z P) :=
  zero_free_rpow_growth_is_exp_poly
    (H := fun _ => (1 : ℂ)) (ρ := 1 / 2) (C := 0)
    (differentiable_const _) (fun _ => one_ne_zero) (by norm_num) (fun _ => by simp)

private example :
    ∃ P : Polynomial ℂ, P.natDegree ≤ Nat.floor (2 : ℝ) ∧
      ∀ z, Complex.exp (z ^ 2) = Complex.exp (Polynomial.eval z P) :=
  zero_free_rpow_growth_is_exp_poly
    (H := fun z => Complex.exp (z ^ 2)) (ρ := 2) (C := 1)
    (by fun_prop) (fun z => Complex.exp_ne_zero _) (by norm_num) (fun z => by
      rw [Complex.norm_exp, Real.exp_le_exp]
      have hsq : (z ^ 2).re ≤ ‖z ^ 2‖ := Complex.re_le_norm (z ^ 2)
      have hnorm : ‖z ^ 2‖ ≤ (1 + ‖z‖) ^ (2 : ℝ) := by
        rw [Real.rpow_two, norm_pow]
        nlinarith [norm_nonneg z]
      linarith)

end Cslib.ForMathlib.Complex
