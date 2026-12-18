/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, beside `Mathlib.NumberTheory.ModularForms.JacobiTheta`)

public import CslibFrontier.Init
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Tactic.ComputeDegree -- shake: keep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jacobi's Triple Product Identity, Theta Product Factorizations, and Pentagonal Number Theorem

Formalizes Jacobi's triple product identity for `q z : ℂ` with `‖q‖ < 1` and `z ≠ 0`,
deduces the infinite product factorizations of `theta3` and `theta4` together with bridges to
Mathlib's `jacobiTheta` and `jacobiTheta₂`, proves positivity and strict monotonicity of
`theta3`, `theta4`, and the ratio `(theta4 q).re / (theta3 q).re` on `(-1, 1)`, and derives
Euler's pentagonal number theorem as a corollary.

The proof of `jacobiTripleProduct_hasProd` is elementary: for the finite Laurent product
`F_N(z) = ∏ n < N, (1 + q^(2n+1) z)(1 + q^(2n+1) z⁻¹)`, clearing `z^N` gives a palindromic
polynomial `jtpPoly q N` of degree at most `2 * N` satisfying a `q^2`-shift functional equation.
Its coefficients solve in closed form via `q`-Pochhammer factors `(q^2; q^2)_m`, and Tannery's
dominated convergence theorem (`tendsto_tsum_of_dominated_convergence`) passes to `N → ∞`.

## Main definitions

* `Cslib.ForMathlib.NumberTheory.theta3`: the Jacobi theta constant `∑' k : ℤ, q ^ (k ^ 2)`.
* `Cslib.ForMathlib.NumberTheory.theta4`: the alternating Jacobi theta constant
  `∑' k : ℤ, (-1 : ℂ) ^ k * q ^ (k ^ 2)`.

## Main results

* `Cslib.ForMathlib.NumberTheory.summable_pow_sq_mul_zpow`: absolute convergence of
  `∑' k : ℤ, q ^ (k ^ 2) * z ^ k` for `‖q‖ < 1`.
* `Cslib.ForMathlib.NumberTheory.jacobiTripleProduct_hasProd` and
  `Cslib.ForMathlib.NumberTheory.jacobiTripleProduct_tsum`: Jacobi's triple product identity for
  `‖q‖ < 1` and `z ≠ 0`.
* `Cslib.ForMathlib.NumberTheory.theta3_hasProd` and
  `Cslib.ForMathlib.NumberTheory.theta4_hasProd`: infinite product factorizations for `theta3` and
  `theta4`.
* `Cslib.ForMathlib.NumberTheory.jacobiTheta_eq_theta3`,
  `Cslib.ForMathlib.NumberTheory.jacobiTheta_I_mul_eq_theta3`,
  `Cslib.ForMathlib.NumberTheory.jacobiTheta_hasProd`,
  `Cslib.ForMathlib.NumberTheory.jacobiTheta₂_eq_tsum`,
  `Cslib.ForMathlib.NumberTheory.jacobiTheta₂_half_eq_theta4`, and
  `Cslib.ForMathlib.NumberTheory.jacobiTheta₂_hasProd`: bridges to Mathlib's `jacobiTheta` and
  `jacobiTheta₂`.
* `Cslib.ForMathlib.NumberTheory.theta3_re_pos`, `Cslib.ForMathlib.NumberTheory.theta4_re_pos`,
  `Cslib.ForMathlib.NumberTheory.theta4_div_theta3_eq_prod`,
  `Cslib.ForMathlib.NumberTheory.strictMonoOn_theta3`,
  `Cslib.ForMathlib.NumberTheory.strictAntiOn_theta4`, and
  `Cslib.ForMathlib.NumberTheory.strictAntiOn_theta4_div_theta3`: positivity, product ratio
  formula, and strict monotonicity on `Set.Ioo (-1 : ℝ) 1`.
* `Cslib.ForMathlib.NumberTheory.euler_pentagonal_hasProd` and
  `Cslib.ForMathlib.NumberTheory.euler_pentagonal_tsum`: Euler's pentagonal number theorem for
  `‖q‖ < 1`.

## References

* C. G. J. Jacobi, *Fundamenta Nova Theoriae Functionum Ellipticarum* [Jacobi1829], §§63–64.
-/

public section

namespace Cslib.ForMathlib.NumberTheory

open Complex Filter Finset Polynomial
open scoped BigOperators Topology

/-! ### Summability and multipliability preliminaries -/

private lemma summable_pow_sq_mul_pow {r c : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hc : 0 ≤ c) :
    Summable fun n : ℕ => r ^ (n ^ 2) * c ^ n := by
  have hlim : Tendsto (fun K : ℕ => r ^ K * c) atTop (𝓝 (0 * c)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const c
  rw [zero_mul] at hlim
  obtain ⟨K, hK⟩ := (hlim.eventually (gt_mem_nhds zero_lt_one)).exists
  have hK0 : 0 ≤ r ^ K * c := mul_nonneg (pow_nonneg hr0 K) hc
  have hshift : Summable fun n : ℕ => r ^ ((n + K) ^ 2) * c ^ (n + K) := by
    refine (summable_geometric_of_lt_one hK0 hK).of_nonneg_of_le
      (fun n => mul_nonneg (pow_nonneg hr0 _) (pow_nonneg hc _)) fun n => ?_
    have hexp : K * (n + K) ≤ (n + K) ^ 2 := by nlinarith
    have hpow : r ^ ((n + K) ^ 2) ≤ (r ^ K) ^ (n + K) := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one hr0 hr1.le hexp
    have hle : r ^ ((n + K) ^ 2) * c ^ (n + K) ≤ (r ^ K * c) ^ (n + K) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hpow (pow_nonneg hc _)
    have hge : (r ^ K * c) ^ (n + K) ≤ (r ^ K * c) ^ n :=
      pow_le_pow_of_le_one hK0 hK.le (Nat.le_add_right n K)
    exact hle.trans hge
  exact (summable_nat_add_iff K).mp hshift

private lemma summable_norm_pow_sq_mul_zpow {q z : ℂ} (hq : ‖q‖ < 1) :
    Summable fun k : ℤ => ‖q ^ (k ^ 2) * z ^ k‖ := by
  refine .of_nat_of_neg_add_one ?_ ?_
  · refine (summable_pow_sq_mul_pow (norm_nonneg q) hq (norm_nonneg z)).congr fun n => ?_
    have hsq : ((n : ℤ) ^ 2) = ((n ^ 2 : ℕ) : ℤ) := by push_cast; rfl
    rw [norm_mul, hsq, zpow_natCast, zpow_natCast, norm_pow, norm_pow]
  · have hsub := summable_pow_sq_mul_pow (norm_nonneg q) hq (inv_nonneg.mpr (norm_nonneg z))
    refine (hsub.mul_left (1 + ‖z‖⁻¹)).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    have hsq : ((-(n + 1 : ℤ)) ^ 2 : ℤ) = ((n + 1) ^ 2 : ℕ) := by push_cast; ring
    have hneg : -(n + 1 : ℤ) = -((n + 1 : ℕ) : ℤ) := by push_cast; rfl
    rw [norm_mul, norm_zpow, norm_zpow, hsq, hneg, zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow]
    have hpow : ‖q‖ ^ ((n + 1) ^ 2) ≤ ‖q‖ ^ (n ^ 2) :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
    have hinv : ‖z‖⁻¹ ^ (n + 1) ≤ (1 + ‖z‖⁻¹) * ‖z‖⁻¹ ^ n := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (inv_nonneg.mpr (norm_nonneg z)) _)
    calc ‖q‖ ^ ((n + 1) ^ 2) * ‖z‖⁻¹ ^ (n + 1)
        ≤ ‖q‖ ^ (n ^ 2) * ((1 + ‖z‖⁻¹) * ‖z‖⁻¹ ^ n) :=
          mul_le_mul hpow hinv (pow_nonneg (inv_nonneg.mpr (norm_nonneg z)) _)
            (pow_nonneg (norm_nonneg q) _)
      _ = (1 + ‖z‖⁻¹) * (‖q‖ ^ (n ^ 2) * ‖z‖⁻¹ ^ n) := by ring

/-- Absolute convergence of the bilateral theta series `∑' k : ℤ, q ^ (k ^ 2) * z ^ k` on the
open unit disk `‖q‖ < 1`. -/
theorem summable_pow_sq_mul_zpow {q z : ℂ} (hq : ‖q‖ < 1) :
    Summable fun k : ℤ => q ^ (k ^ 2) * z ^ k :=
  (summable_norm_pow_sq_mul_zpow hq).of_norm

private lemma summable_norm_const_mul_pow {q : ℂ} (hq : ‖q‖ < 1) (c : ℂ) (k₀ s : ℕ)
    (hs : 0 < s) :
    Summable fun n : ℕ => ‖c * q ^ (s * n + k₀)‖ := by
  have hs_lt : ‖q‖ ^ s < 1 := pow_lt_one₀ (norm_nonneg q) hq hs.ne'
  have hg := (summable_geometric_of_lt_one (pow_nonneg (norm_nonneg q) s) hs_lt).mul_left
    (‖c‖ * ‖q‖ ^ k₀)
  refine hg.congr fun n => ?_
  rw [norm_mul, norm_pow, pow_add, pow_mul]
  ring

private lemma multipliable_one_add_const_mul_pow {q : ℂ} (hq : ‖q‖ < 1) (c : ℂ) (k₀ s : ℕ)
    (hs : 0 < s) :
    Multipliable fun n : ℕ => 1 + c * q ^ (s * n + k₀) :=
  multipliable_one_add_of_summable (summable_norm_const_mul_pow hq c k₀ s hs)

private lemma multipliable_jtpFactor {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    Multipliable fun n : ℕ =>
      (1 - q ^ (2 * (n + 1))) * (1 + q ^ (2 * n + 1) * z) * (1 + q ^ (2 * n + 1) * z⁻¹) := by
  have h1 : Multipliable fun n : ℕ => 1 - q ^ (2 * (n + 1)) := by
    simpa only [sub_eq_add_neg, neg_one_mul, mul_add, mul_one] using
      multipliable_one_add_const_mul_pow hq (-1) 2 2 (by norm_num)
  have h2 : Multipliable fun n : ℕ => 1 + q ^ (2 * n + 1) * z := by
    simpa only [mul_comm z] using multipliable_one_add_const_mul_pow hq z 1 2 (by norm_num)
  have h3 : Multipliable fun n : ℕ => 1 + q ^ (2 * n + 1) * z⁻¹ := by
    simpa only [mul_comm z⁻¹] using multipliable_one_add_const_mul_pow hq z⁻¹ 1 2 (by norm_num)
  exact (h1.mul h2).mul h3

private lemma one_sub_pow_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {m : ℕ} (hm : 0 < m) :
    1 - q ^ m ≠ 0 := by
  refine sub_ne_zero.mpr fun h => lt_irrefl (1 : ℝ) ?_
  have hlt : ‖q ^ m‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hm.ne'
  rwa [← h, norm_one] at hlt

/-! ### Finite polynomial recurrence for Jacobi's triple product -/

private noncomputable def jtpPoly (q : ℂ) (N : ℕ) : Polynomial ℂ :=
  ∏ n ∈ Finset.range N,
    (1 + Polynomial.C (q ^ (2 * n + 1)) * Polynomial.X) *
      (Polynomial.X + Polynomial.C (q ^ (2 * n + 1)))

private lemma natDegree_one_add_C_mul_X_le (a : ℂ) : (1 + C a * X).natDegree ≤ 1 := by
  compute_degree!

private lemma natDegree_X_add_C_le (a : ℂ) : (X + C a).natDegree ≤ 1 := by
  compute_degree!

private lemma natDegree_jtpPoly_le (q : ℂ) (N : ℕ) : (jtpPoly q N).natDegree ≤ 2 * N := by
  induction N with
  | zero => simp [jtpPoly]
  | succ n ih =>
    rw [jtpPoly, Finset.prod_range_succ]
    change (jtpPoly q n * ((1 + C (q ^ (2 * n + 1)) * X) * (X + C (q ^ (2 * n + 1))))).natDegree
      ≤ 2 * (n + 1)
    have h1 := natDegree_one_add_C_mul_X_le (q ^ (2 * n + 1))
    have h2 := natDegree_X_add_C_le (q ^ (2 * n + 1))
    have hfac : ((1 + C (q ^ (2 * n + 1)) * X) * (X + C (q ^ (2 * n + 1)))).natDegree ≤ 2 :=
      natDegree_mul_le.trans (by omega)
    exact natDegree_mul_le.trans (by omega)

private lemma coeff_two_mul_jtpPoly (q : ℂ) (N : ℕ) :
    (jtpPoly q N).coeff (2 * N) = q ^ (N ^ 2) := by
  induction N with
  | zero => simp [jtpPoly]
  | succ n ih =>
    let a : ℂ := q ^ (2 * n + 1)
    have hfac : (1 + C a * X) * (X + C a) = C a + C (1 + a ^ 2) * X + C a * X ^ 2 := by
      simp only [map_add, map_one, map_pow]
      ring
    have hmul : jtpPoly q (n + 1) =
        C a * jtpPoly q n + C (1 + a ^ 2) * (jtpPoly q n * X) +
          C a * (jtpPoly q n * X ^ 2) := by
      rw [jtpPoly, Finset.prod_range_succ]
      change jtpPoly q n * ((1 + C a * X) * (X + C a)) = _
      rw [hfac]
      ring
    have hdeg := natDegree_jtpPoly_le q n
    have hc1 : (jtpPoly q n).coeff (2 * n + 1) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    have hc2 : (jtpPoly q n).coeff (2 * n + 2) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hmul, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul,
      show 2 * (n + 1) = (2 * n + 1) + 1 by omega, coeff_mul_X,
      show (2 * n + 1) + 1 = 2 * n + 2 by omega, coeff_mul_X_pow]
    simp only [hc1, hc2, mul_zero, zero_add]
    rw [ih]
    dsimp only [a]
    rw [← pow_add]
    congr 1
    ring

private lemma reflect_jtpPoly (q : ℂ) (N : ℕ) : (jtpPoly q N).reflect (2 * N) = jtpPoly q N := by
  induction N with
  | zero => simp [jtpPoly]
  | succ n ih =>
    let a : ℂ := q ^ (2 * n + 1)
    let f1 : Polynomial ℂ := 1 + C a * X
    let f2 : Polynomial ℂ := X + C a
    have hf1_deg : f1.natDegree ≤ 1 := natDegree_one_add_C_mul_X_le a
    have hf2_deg : f2.natDegree ≤ 1 := natDegree_X_add_C_le a
    have hf1_ref : f1.reflect 1 = f2 := by
      simp [f1, f2, reflect_add, reflect_one, reflect_C_mul]
    have hf2_ref : f2.reflect 1 = f1 := by
      simp [f1, f2, reflect_add, reflect_C, pow_one]
    have hfac_deg : (f1 * f2).natDegree ≤ 2 := natDegree_mul_le.trans (by omega)
    have hfac_ref : (f1 * f2).reflect 2 = f1 * f2 := by
      rw [show (2 : ℕ) = 1 + 1 by rfl, reflect_mul f1 f2 hf1_deg hf2_deg, hf1_ref, hf2_ref,
        mul_comm]
    rw [jtpPoly, Finset.prod_range_succ, show 2 * (n + 1) = 2 * n + 2 by omega]
    change (jtpPoly q n * (f1 * f2)).reflect (2 * n + 2) = jtpPoly q n * (f1 * f2)
    rw [reflect_mul (jtpPoly q n) (f1 * f2) (natDegree_jtpPoly_le q n) hfac_deg, ih, hfac_ref]

private lemma coeff_jtpPoly_symm (q : ℂ) {N j : ℕ} (hj : j ≤ 2 * N) :
    (jtpPoly q N).coeff (2 * N - j) = (jtpPoly q N).coeff j := by
  rw [← revAt_le hj, ← coeff_reflect, reflect_jtpPoly]

private lemma jtpPoly_functional (q : ℂ) (M : ℕ) :
    (X + C (q ^ (2 * M + 1))) * (jtpPoly q (M + 1)).comp (C (q ^ 2) * X) =
      C (q ^ (2 * M + 1)) * (1 + C (q ^ (2 * M + 3)) * X) * jtpPoly q (M + 1) := by
  let A : Polynomial ℂ := ∏ n ∈ range (M + 1), (1 + C (q ^ (2 * n + 1)) * X)
  let B : Polynomial ℂ := ∏ n ∈ range (M + 1), (X + C (q ^ (2 * n + 1)))
  have hP : jtpPoly q (M + 1) = A * B := by
    simp [jtpPoly, A, B, Finset.prod_mul_distrib]
  have hA : (1 + C q * X) * A.comp (C (q ^ 2) * X) = (1 + C (q ^ (2 * M + 3)) * X) * A := by
    have hcomp : A.comp (C (q ^ 2) * X) = ∏ n ∈ range (M + 1), (1 + C (q ^ (2 * n + 3)) * X) := by
      simp only [A, Polynomial.prod_comp, add_comp, one_comp, mul_comp, C_comp, X_comp]
      refine Finset.prod_congr rfl fun n _ => ?_
      rw [← mul_assoc, ← C_mul, show q ^ (2 * n + 1) * q ^ 2 = q ^ (2 * n + 3) by ring]
    rw [hcomp]
    have h1 : (1 + C q * X) * ∏ n ∈ range (M + 1), (1 + C (q ^ (2 * n + 3)) * X) =
        ∏ n ∈ range (M + 2), (1 + C (q ^ (2 * n + 1)) * X) := by
      rw [Finset.prod_range_succ' (fun n => 1 + C (q ^ (2 * n + 1)) * X) (M + 1)]
      simp only [mul_zero, zero_add, pow_one, mul_comm _ (1 + C q * X)]
      congr 1
    rw [h1, Finset.prod_range_succ, mul_comm]
    simp [A, show 2 * (M + 1) + 1 = 2 * M + 3 by omega]
  have hB : (X + C (q ^ (2 * M + 1))) * B.comp (C (q ^ 2) * X) =
      C (q ^ (2 * M + 1)) * (1 + C q * X) * B := by
    have hcomp : B.comp (C (q ^ 2) * X) =
        ∏ n ∈ range (M + 1), (C (q ^ 2) * X + C (q ^ (2 * n + 1))) := by
      simp only [B, Polynomial.prod_comp, add_comp, X_comp, C_comp]
    rw [hcomp, Finset.prod_range_succ' (fun n => C (q ^ 2) * X + C (q ^ (2 * n + 1))) M]
    have h0 : C (q ^ 2) * X + C (q ^ (2 * 0 + 1)) = C q * (1 + C q * X) := by
      simp only [mul_zero, zero_add, pow_one, C_pow]
      ring
    have hrest : ∏ n ∈ range M, (C (q ^ 2) * X + C (q ^ (2 * (n + 1) + 1))) =
        C (q ^ (2 * M)) * ∏ n ∈ range M, (X + C (q ^ (2 * n + 1))) := by
      have hfac : ∀ n, C (q ^ 2) * X + C (q ^ (2 * (n + 1) + 1)) =
          C (q ^ 2) * (X + C (q ^ (2 * n + 1))) := fun n => by
        rw [show 2 * (n + 1) + 1 = 2 + (2 * n + 1) by omega, pow_add, C_mul]
        ring
      simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← C_pow,
        ← pow_mul]
    rw [h0, hrest]
    have hpow : C q * C (q ^ (2 * M)) = C (q ^ (2 * M + 1)) := by
      rw [← C_mul, ← pow_succ']
    calc (X + C (q ^ (2 * M + 1))) *
          ((C (q ^ (2 * M)) * ∏ n ∈ range M, (X + C (q ^ (2 * n + 1)))) *
            (C q * (1 + C q * X)))
        = (C q * C (q ^ (2 * M))) * (1 + C q * X) *
            ((∏ n ∈ range M, (X + C (q ^ (2 * n + 1)))) * (X + C (q ^ (2 * M + 1)))) := by ring
      _ = C (q ^ (2 * M + 1)) * (1 + C q * X) * B := by
        rw [hpow, ← Finset.prod_range_succ]
  rw [hP, mul_comp]
  calc (X + C (q ^ (2 * M + 1))) * (A.comp (C (q ^ 2) * X) * B.comp (C (q ^ 2) * X))
      = A.comp (C (q ^ 2) * X) * ((X + C (q ^ (2 * M + 1))) * B.comp (C (q ^ 2) * X)) := by ring
    _ = C (q ^ (2 * M + 1)) * ((1 + C q * X) * A.comp (C (q ^ 2) * X)) * B := by
      rw [hB]; ring
    _ = C (q ^ (2 * M + 1)) * (1 + C (q ^ (2 * M + 3)) * X) * (A * B) := by
      rw [hA]; ring

private lemma coeff_jtpPoly_recurrence {q : ℂ} (hq : q ≠ 0) (M : ℕ) {k : ℕ} (hk : k ≤ M) :
    (1 - q ^ (2 * ((M + 1) + k + 1))) * (jtpPoly q (M + 1)).coeff ((M + 1) + k + 1) =
      q ^ (2 * k + 1) * (1 - q ^ (2 * ((M + 1) - k))) *
        (jtpPoly q (M + 1)).coeff ((M + 1) + k) := by
  let P := jtpPoly q (M + 1)
  let j := M + 1 + k
  have hcoeff := congrArg (fun p : Polynomial ℂ => p.coeff (j + 1)) (jtpPoly_functional q M)
  have hL : ((X + C (q ^ (2 * M + 1))) * P.comp (C (q ^ 2) * X)).coeff (j + 1) =
      P.coeff j * q ^ (2 * j) + q ^ (2 * M + 1) * (P.coeff (j + 1) * q ^ (2 * (j + 1))) := by
    rw [add_mul, coeff_add, coeff_X_mul, mul_comm (C _) (P.comp _), coeff_mul_C,
      comp_C_mul_X_coeff, comp_C_mul_X_coeff, mul_comm _ (q ^ (2 * M + 1)), ← pow_mul, ← pow_mul]
  have hR : (C (q ^ (2 * M + 1)) * (1 + C (q ^ (2 * M + 3)) * X) * P).coeff (j + 1) =
      q ^ (2 * M + 1) * P.coeff (j + 1) + q ^ (2 * M + 1) * q ^ (2 * M + 3) * P.coeff j := by
    rw [show C (q ^ (2 * M + 1)) * (1 + C (q ^ (2 * M + 3)) * X) * P =
      C (q ^ (2 * M + 1)) * P + C (q ^ (2 * M + 1) * q ^ (2 * M + 3)) * (P * X) by
        simp only [C_mul]; ring]
    rw [coeff_add, coeff_C_mul, coeff_C_mul, coeff_mul_X]
  rw [hL, hR] at hcoeff
  have hpow1 : q ^ (2 * j) = q ^ (2 * M + 1) * q ^ (2 * k + 1) := by
    rw [← pow_add]
    congr 1
    dsimp only [j]
    omega
  have hpow2 : q ^ (2 * M + 1) * q ^ (2 * M + 3) =
      q ^ (2 * M + 1) * (q ^ (2 * k + 1) * q ^ (2 * (M + 1 - k))) := by
    rw [← pow_add, ← pow_add, ← pow_add]
    congr 1
    omega
  have hdiv : q ^ (2 * M + 1) * ((1 - q ^ (2 * (j + 1))) * P.coeff (j + 1)) =
      q ^ (2 * M + 1) * (q ^ (2 * k + 1) * (1 - q ^ (2 * (M + 1 - k))) * P.coeff j) := by
    rw [hpow1, hpow2] at hcoeff
    linear_combination -hcoeff
  exact mul_left_cancel₀ (pow_ne_zero _ hq) hdiv

private noncomputable def qPochhammer2 (q : ℂ) (m : ℕ) : ℂ :=
  ∏ j ∈ Finset.range m, (1 - q ^ (2 * (j + 1)))

private lemma qPochhammer2_mul_coeff_jtpPoly {q : ℂ} (hq : q ≠ 0) (N : ℕ) :
    ∀ {k : ℕ}, k ≤ N →
      qPochhammer2 q (N - k) * qPochhammer2 q (N + k) * (jtpPoly q N).coeff (N + k) =
        qPochhammer2 q (2 * N) * q ^ (k ^ 2) := by
  intro k hk
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · obtain rfl : k = 0 := Nat.le_zero.mp hk
    simp [qPochhammer2, jtpPoly]
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  suffices ∀ d ≤ M + 1,
      qPochhammer2 q d * qPochhammer2 q (2 * (M + 1) - d) *
        (jtpPoly q (M + 1)).coeff (2 * (M + 1) - d) =
      qPochhammer2 q (2 * (M + 1)) * q ^ ((M + 1 - d) ^ 2) by
    have h := this (M + 1 - k) (Nat.sub_le _ _)
    have h1 : M + 1 - (M + 1 - k) = k := Nat.sub_sub_self hk
    have h2 : 2 * (M + 1) - (M + 1 - k) = M + 1 + k := by omega
    rwa [h1, h2] at h
  intro d hd
  induction d with
  | zero =>
    simp only [Nat.sub_zero, qPochhammer2, Finset.range_zero, Finset.prod_empty, one_mul,
      coeff_two_mul_jtpPoly]
  | succ d ih =>
    have hdM : d ≤ M + 1 := Nat.le_of_succ_le hd
    set k' := M + 1 - (d + 1)
    have hk'M : k' ≤ M := by omega
    have hrec := coeff_jtpPoly_recurrence hq M hk'M
    rw [show M + 1 + k' + 1 = 2 * (M + 1) - d by omega, show M + 1 - k' = d + 1 by omega,
      show M + 1 + k' = 2 * (M + 1) - (d + 1) by omega] at hrec
    have hih := ih hdM
    have hP1 : qPochhammer2 q (2 * (M + 1) - d) =
        qPochhammer2 q (2 * (M + 1) - (d + 1)) * (1 - q ^ (2 * (2 * (M + 1) - d))) := by
      rw [show 2 * (M + 1) - d = (2 * (M + 1) - (d + 1)) + 1 by omega, qPochhammer2,
        Finset.prod_range_succ, qPochhammer2]
    have hP2 : qPochhammer2 q (d + 1) = qPochhammer2 q d * (1 - q ^ (2 * (d + 1))) := by
      simp [qPochhammer2, Finset.prod_range_succ]
    have hsq : q ^ ((M + 1 - d) ^ 2) = q ^ (2 * k' + 1) * q ^ (k' ^ 2) := by
      rw [← pow_add]
      congr 1
      have hM : M + 1 - d = k' + 1 := by omega
      rw [hM]
      ring
    have hmul : q ^ (2 * k' + 1) * (qPochhammer2 q (d + 1) *
        qPochhammer2 q (2 * (M + 1) - (d + 1)) *
        (jtpPoly q (M + 1)).coeff (2 * (M + 1) - (d + 1))) =
        q ^ (2 * k' + 1) * (qPochhammer2 q (2 * (M + 1)) * q ^ (k' ^ 2)) := by
      calc q ^ (2 * k' + 1) * (qPochhammer2 q (d + 1) * qPochhammer2 q (2 * (M + 1) - (d + 1)) *
            (jtpPoly q (M + 1)).coeff (2 * (M + 1) - (d + 1)))
          = qPochhammer2 q d * qPochhammer2 q (2 * (M + 1) - (d + 1)) *
              (q ^ (2 * k' + 1) * (1 - q ^ (2 * (d + 1))) *
                (jtpPoly q (M + 1)).coeff (2 * (M + 1) - (d + 1))) := by
            rw [hP2]
            ring
        _ = qPochhammer2 q d * qPochhammer2 q (2 * (M + 1) - d) *
              (jtpPoly q (M + 1)).coeff (2 * (M + 1) - d) := by
            rw [← hrec, hP1]
            ring
        _ = q ^ (2 * k' + 1) * (qPochhammer2 q (2 * (M + 1)) * q ^ (k' ^ 2)) := by
            rw [hih, hsq]
            ring
    exact mul_left_cancel₀ (pow_ne_zero _ hq) hmul

private lemma natAbs_le_of_abs_le {k : ℤ} {N : ℕ} (hk : |k| ≤ (N : ℤ)) : k.natAbs ≤ N := by
  rcases abs_le.mp hk with ⟨h1, h2⟩
  omega

private lemma qPochhammer2_mul_coeff_jtpPoly_int {q : ℂ} (hq : q ≠ 0) (N : ℕ) {k : ℤ}
    (hk : |k| ≤ (N : ℤ)) :
    qPochhammer2 q (N - k.natAbs) * qPochhammer2 q (N + k.natAbs) *
        (jtpPoly q N).coeff (N + k).toNat =
      qPochhammer2 q (2 * N) * q ^ (k ^ 2) := by
  have hm := natAbs_le_of_abs_le hk
  have hbase := qPochhammer2_mul_coeff_jtpPoly hq N hm
  have hsq : q ^ (k ^ 2) = q ^ (k.natAbs ^ 2) := by
    have : k ^ 2 = (k.natAbs ^ 2 : ℕ) := by
      rw [Nat.cast_pow, Int.natAbs_sq]
    rw [this, zpow_natCast]
  rw [hsq]
  rcases le_or_gt 0 k with hk0 | hk0
  · have hnat : (N + k).toNat = N + k.natAbs := by omega
    rw [hnat]
    exact hbase
  · have hnat : (N + k).toNat = 2 * N - (N + k.natAbs) := by omega
    rw [hnat, coeff_jtpPoly_symm q (by omega)]
    exact hbase

/-! ### Dominated convergence to Jacobi's triple product identity -/

private lemma qPochhammer2_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (m : ℕ) : qPochhammer2 q m ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => one_sub_pow_ne_zero hq (by positivity)

private lemma jtpProd_range_eq_eval {q z : ℂ} (hz : z ≠ 0) (N : ℕ) :
    (∏ n ∈ Finset.range N,
      (1 - q ^ (2 * (n + 1))) * (1 + q ^ (2 * n + 1) * z) * (1 + q ^ (2 * n + 1) * z⁻¹)) =
    qPochhammer2 q N * (z ^ (-(N : ℤ)) * (jtpPoly q N).eval z) := by
  have heval : (jtpPoly q N).eval z =
      z ^ N * ∏ n ∈ Finset.range N, (1 + q ^ (2 * n + 1) * z) * (1 + q ^ (2 * n + 1) * z⁻¹) := by
    simp only [jtpPoly, eval_prod, eval_mul, eval_add, eval_one, eval_C, eval_X,
      Finset.prod_mul_distrib]
    rw [mul_left_comm]
    congr 1
    conv_rhs => rw [show z ^ N = ∏ _x ∈ Finset.range N, z by simp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun n _ => ?_
    field_simp
  simp_rw [mul_assoc]
  rw [Finset.prod_mul_distrib, heval, ← mul_assoc (z ^ (-(N : ℤ))), zpow_neg, zpow_natCast,
    inv_mul_cancel₀ (pow_ne_zero N hz), one_mul]
  rfl

private lemma jtpProd_range_eq_sum {q z : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz : z ≠ 0) (N : ℕ) :
    (∏ n ∈ Finset.range N,
      (1 - q ^ (2 * (n + 1))) * (1 + q ^ (2 * n + 1) * z) * (1 + q ^ (2 * n + 1) * z⁻¹)) =
    ∑' k : ℤ,
      if |k| ≤ (N : ℤ) then
        (qPochhammer2 q N * qPochhammer2 q (2 * N) /
          (qPochhammer2 q (N - k.natAbs) * qPochhammer2 q (N + k.natAbs))) *
          (q ^ (k ^ 2) * z ^ k)
      else 0 := by
  have hpoly : (jtpPoly q N).eval z =
      ∑ j ∈ Finset.range (2 * N + 1), (jtpPoly q N).coeff j * z ^ j := by
    conv_lhs => rw [(jtpPoly q N).as_sum_range_C_mul_X_pow'
      (Nat.lt_succ_of_le (natDegree_jtpPoly_le q N))]
    simp [eval_finsetSum]
  rw [jtpProd_range_eq_eval hz N, hpoly, Finset.mul_sum, Finset.mul_sum]
  have hsum : (∑ j ∈ Finset.range (2 * N + 1),
      qPochhammer2 q N * (z ^ (-(N : ℤ)) * ((jtpPoly q N).coeff j * z ^ j))) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        (qPochhammer2 q N * qPochhammer2 q (2 * N) /
          (qPochhammer2 q (N - k.natAbs) * qPochhammer2 q (N + k.natAbs))) *
          (q ^ (k ^ 2) * z ^ k) := by
    refine Finset.sum_nbij' (fun j => (j : ℤ) - N) (fun k => (N + k).toNat)
      (fun j hj => ?_) (fun k hk => ?_) (fun j hj => ?_) (fun k hk => ?_) (fun j hj => ?_)
    · rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
    · rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · rw [Finset.mem_range] at hj; omega
    · rw [Finset.mem_Icc] at hk; omega
    · rw [Finset.mem_range] at hj
      set k : ℤ := (j : ℤ) - N
      have hk : |k| ≤ (N : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
      have hto : (N + k).toNat = j := by omega
      have hcoeff := qPochhammer2_mul_coeff_jtpPoly_int hq0 N hk
      rw [hto] at hcoeff
      have hden : qPochhammer2 q (N - k.natAbs) * qPochhammer2 q (N + k.natAbs) ≠ 0 :=
        mul_ne_zero (qPochhammer2_ne_zero hq _) (qPochhammer2_ne_zero hq _)
      have hzpow : z ^ (-(N : ℤ)) * z ^ j = z ^ k := by
        rw [← zpow_natCast z j, ← zpow_add₀ hz]
        congr 1
        dsimp [k]
        omega
      calc qPochhammer2 q N * (z ^ (-(N : ℤ)) * ((jtpPoly q N).coeff j * z ^ j))
          = qPochhammer2 q N * (jtpPoly q N).coeff j * z ^ k := by rw [← hzpow]; ring
        _ = (qPochhammer2 q N * (qPochhammer2 q (N - k.natAbs) * qPochhammer2 q (N + k.natAbs) *
              (jtpPoly q N).coeff j) /
              (qPochhammer2 q (N - k.natAbs) * qPochhammer2 q (N + k.natAbs))) * z ^ k := by
            rw [mul_assoc (qPochhammer2 q N), mul_div_assoc, mul_div_cancel_left₀ _ hden, mul_assoc]
        _ = (qPochhammer2 q N * qPochhammer2 q (2 * N) /
              (qPochhammer2 q (N - k.natAbs) * qPochhammer2 q (N + k.natAbs))) *
              (q ^ (k ^ 2) * z ^ k) := by
            rw [hcoeff]
            ring
  rw [hsum]
  refine (Finset.sum_congr rfl fun k hk => ?_).trans
    (tsum_eq_sum (s := Finset.Icc (-(N : ℤ)) N) fun k hk => ?_).symm
  · rw [Finset.mem_Icc] at hk
    exact (ite_eq_left (abs_le.mpr hk)).symm
  · rw [Finset.mem_Icc] at hk
    exact ite_eq_right fun h => hk (abs_le.mp h)

private lemma real_hasProd_pos_of_pos_factors {f : ℕ → ℝ} {s : ℝ}
    (hf_pos : ∀ n, 0 < f n) (hprod : HasProd f s) (hne : s ≠ 0) : 0 < s := by
  have hge : 0 ≤ s :=
    ge_of_tendsto hprod.tendsto_prod_nat
      (Eventually.of_forall fun n => Finset.prod_nonneg fun k _ => (hf_pos k).le)
  exact lt_of_le_of_ne hge hne.symm

private lemma norm_qPochhammer2_bounds {q : ℂ} (hq : ‖q‖ < 1) :
    ∃ C_lo C_hi : ℝ, 0 < C_lo ∧ ∀ m : ℕ, C_lo ≤ ‖qPochhammer2 q m‖ ∧ ‖qPochhammer2 q m‖ ≤ C_hi := by
  let u : ℕ → ℝ := fun j => 1 - ‖q‖ ^ (2 * (j + 1))
  have hu_pos : ∀ j, 0 < u j := fun j =>
    sub_pos.mpr (pow_lt_one₀ (norm_nonneg q) hq (by positivity))
  have hu_le : ∀ j, u j ≤ 1 := fun j => sub_le_self _ (pow_nonneg (norm_nonneg q) _)
  have hs_real : Summable fun j : ℕ => ‖q‖ ^ (2 * (j + 1)) := by
    simpa only [norm_one, one_mul, norm_pow, norm_norm, mul_add, mul_one] using
      summable_norm_const_mul_pow hq 1 2 2 (by norm_num)
  have hs_sum : Summable fun j : ℕ => ‖-‖q‖ ^ (2 * (j + 1))‖ := by
    simpa only [norm_neg, norm_pow, norm_norm] using hs_real
  have hu_mult : Multipliable u := by
    simpa only [u, sub_eq_add_neg] using multipliable_one_add_of_summable hs_sum
  have hne : ∏' j : ℕ, u j ≠ 0 :=
    tprod_one_add_ne_zero_of_summable (fun j => by simpa [u, sub_eq_add_neg] using (hu_pos j).ne')
      hs_sum
  have hC_pos : 0 < ∏' j : ℕ, u j :=
    real_hasProd_pos_of_pos_factors hu_pos hu_mult.hasProd hne
  refine ⟨∏' j : ℕ, u j, Real.exp (∑' j : ℕ, ‖q‖ ^ (2 * (j + 1))), hC_pos, fun m => ⟨?_, ?_⟩⟩
  · have hanti : Antitone fun r : ℕ => ∏ j ∈ Finset.range r, u j :=
      antitone_nat_of_succ_le fun r => by
        rw [Finset.prod_range_succ]
        exact mul_le_of_le_one_right (Finset.prod_nonneg fun j _ => (hu_pos j).le) (hu_le r)
    have hle_prod : ∏' j : ℕ, u j ≤ ∏ j ∈ Finset.range m, u j :=
      le_of_tendsto hu_mult.tendsto_prod_tprod_nat
        (eventually_atTop.mpr ⟨m, fun r hr => hanti hr⟩)
    refine hle_prod.trans ?_
    rw [qPochhammer2, norm_prod]
    refine Finset.prod_le_prod₀ (fun j _ => (hu_pos j).le) fun j _ => ?_
    simpa only [norm_one, norm_pow] using norm_sub_norm_le (1 : ℂ) (q ^ (2 * (j + 1)))
  · rw [qPochhammer2, norm_prod]
    have hprod_le : ∏ j ∈ Finset.range m, ‖1 - q ^ (2 * (j + 1))‖ ≤
        ∏ j ∈ Finset.range m, (1 + ‖q‖ ^ (2 * (j + 1))) := by
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
      simpa only [norm_one, norm_pow] using norm_sub_le (1 : ℂ) (q ^ (2 * (j + 1)))
    exact hprod_le.trans ((Real.prod_one_add_le_exp_sum _ fun _ =>
      pow_nonneg (norm_nonneg q) _).trans (Real.exp_le_exp.mpr
        (hs_real.sum_le_tsum _ fun _ _ => pow_nonneg (norm_nonneg q) _)))

private lemma jacobiTripleProduct_hasProd_zero {z : ℂ} :
    HasProd (fun n : ℕ =>
      (1 - (0 : ℂ) ^ (2 * (n + 1))) * (1 + (0 : ℂ) ^ (2 * n + 1) * z) *
        (1 + (0 : ℂ) ^ (2 * n + 1) * z⁻¹))
      (∑' k : ℤ, (0 : ℂ) ^ (k ^ 2) * z ^ k) := by
  have hprod : (fun n : ℕ =>
      (1 - (0 : ℂ) ^ (2 * (n + 1))) * (1 + (0 : ℂ) ^ (2 * n + 1) * z) *
        (1 + (0 : ℂ) ^ (2 * n + 1) * z⁻¹)) = fun _ => 1 := by
    ext n
    simp [show 2 * (n + 1) ≠ 0 by omega]
  have hsum : (∑' k : ℤ, (0 : ℂ) ^ (k ^ 2) * z ^ k) = 1 := by
    rw [tsum_eq_single (0 : ℤ)]
    · simp
    · intro k hk
      have hsq : k ^ 2 ≠ 0 := by positivity
      simp [zero_zpow _ hsq]
  rw [hprod, hsum]
  exact hasProd_one

private lemma qPochhammer2_tendsto_ne_zero {q : ℂ} (hq : ‖q‖ < 1) :
    ∃ L : ℂ, L ≠ 0 ∧ Tendsto (qPochhammer2 q) atTop (𝓝 L) := by
  have hP_mult : Multipliable fun j : ℕ => 1 - q ^ (2 * (j + 1)) := by
    simpa only [sub_eq_add_neg, neg_one_mul, mul_add, mul_one] using
      multipliable_one_add_const_mul_pow hq (-1) 2 2 (by norm_num)
  refine ⟨∏' j : ℕ, (1 - q ^ (2 * (j + 1))), ?_, hP_mult.tendsto_prod_tprod_nat⟩
  have hne : ∀ j : ℕ, 1 + (-q ^ (2 * (j + 1))) ≠ 0 := fun j => by
    rw [← sub_eq_add_neg]; exact one_sub_pow_ne_zero hq (by positivity)
  have hsum : Summable fun j : ℕ => ‖-q ^ (2 * (j + 1))‖ := by
    simpa only [neg_one_mul, mul_add, mul_one] using
      summable_norm_const_mul_pow hq (-1) 2 2 (by norm_num)
  simpa only [← sub_eq_add_neg] using tprod_one_add_ne_zero_of_summable hne hsum

/-- **Jacobi's triple product identity** (`HasProd` form): for `q z : ℂ` with `‖q‖ < 1` and
`z ≠ 0`,
`∏' n : ℕ, (1 - q ^ (2 * (n + 1))) * (1 + q ^ (2 * n + 1) * z) * (1 + q ^ (2 * n + 1) * z⁻¹)`
converges unconditionally to `∑' k : ℤ, q ^ (k ^ 2) * z ^ k` ([Jacobi1829], §64). -/
theorem jacobiTripleProduct_hasProd {q z : ℂ} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    HasProd (fun n : ℕ =>
      (1 - q ^ (2 * (n + 1))) * (1 + q ^ (2 * n + 1) * z) * (1 + q ^ (2 * n + 1) * z⁻¹))
      (∑' k : ℤ, q ^ (k ^ 2) * z ^ k) := by
  by_cases hq0 : q = 0
  · subst hq0
    exact jacobiTripleProduct_hasProd_zero
  rw [(multipliable_jtpFactor hq z).hasProd_iff_tendsto_nat]
  simp_rw [jtpProd_range_eq_sum hq0 hq hz]
  obtain ⟨C_lo, C_hi, hC_lo, hbounds⟩ := norm_qPochhammer2_bounds hq
  obtain ⟨L, hL_ne, hL_lim⟩ := qPochhammer2_tendsto_ne_zero hq
  let C : ℝ := C_hi ^ 2 / C_lo ^ 2
  refine tendsto_tsum_of_dominated_convergence
    ((summable_norm_pow_sq_mul_zpow hq (z := z)).mul_left C) (fun k => ?_) ?_
  · have h_ev : ∀ᶠ N : ℕ in atTop, |k| ≤ (N : ℤ) :=
      eventually_atTop.mpr ⟨k.natAbs, fun N hN => by
        rw [abs_le]
        omega⟩
    have h_ratio : Tendsto (fun N : ℕ =>
        (qPochhammer2 q N * qPochhammer2 q (2 * N) /
          (qPochhammer2 q (N - k.natAbs) * qPochhammer2 q (N + k.natAbs))) *
          (q ^ (k ^ 2) * z ^ k))
        atTop (𝓝 (1 * (q ^ (k ^ 2) * z ^ k))) := by
      have h2 : Tendsto (fun N : ℕ => qPochhammer2 q (2 * N)) atTop (𝓝 L) :=
        hL_lim.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩)
      have hsub : Tendsto (fun N : ℕ => qPochhammer2 q (N - k.natAbs)) atTop (𝓝 L) :=
        hL_lim.comp (tendsto_atTop_atTop.mpr fun b => ⟨b + k.natAbs, fun N hN => by omega⟩)
      have hadd : Tendsto (fun N : ℕ => qPochhammer2 q (N + k.natAbs)) atTop (𝓝 L) :=
        hL_lim.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun N hN => by omega⟩)
      have hq_lim := ((hL_lim.mul h2).div (hsub.mul hadd) (mul_ne_zero hL_ne hL_ne)).mul_const
        (q ^ (k ^ 2) * z ^ k)
      rwa [div_self (mul_ne_zero hL_ne hL_ne)] at hq_lim
    rw [one_mul] at h_ratio
    refine h_ratio.congr' ?_
    filter_upwards [h_ev] with N hN
    simp [hN]
  · refine Eventually.of_forall fun N k => ?_
    split_ifs
    · rw [norm_mul, norm_div, norm_mul, norm_mul]
      have hnum : ‖qPochhammer2 q N‖ * ‖qPochhammer2 q (2 * N)‖ ≤ C_hi ^ 2 := by
        rw [sq]
        exact mul_le_mul (hbounds N).2 (hbounds (2 * N)).2 (norm_nonneg _)
          ((norm_nonneg _).trans (hbounds N).2)
      have hden : C_lo ^ 2 ≤ ‖qPochhammer2 q (N - k.natAbs)‖ * ‖qPochhammer2 q (N + k.natAbs)‖ := by
        rw [sq]
        exact mul_le_mul (hbounds _).1 (hbounds _).1 hC_lo.le (norm_nonneg _)
      exact mul_le_mul_of_nonneg_right
        (div_le_div₀ (by positivity) hnum (sq_pos_of_pos hC_lo) hden) (norm_nonneg _)
    · rw [norm_zero]
      exact mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) (norm_nonneg _)

/-- **Jacobi's triple product identity** (`tprod` form): for `q z : ℂ` with `‖q‖ < 1` and
`z ≠ 0`,
`∏' n : ℕ, (1 - q ^ (2 * (n + 1))) * (1 + q ^ (2 * n + 1) * z) * (1 + q ^ (2 * n + 1) * z⁻¹) =`
`∑' k : ℤ, q ^ (k ^ 2) * z ^ k` ([Jacobi1829], §64). -/
theorem jacobiTripleProduct_tsum {q z : ℂ} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    (∏' n : ℕ,
      (1 - q ^ (2 * (n + 1))) * (1 + q ^ (2 * n + 1) * z) * (1 + q ^ (2 * n + 1) * z⁻¹)) =
    ∑' k : ℤ, q ^ (k ^ 2) * z ^ k :=
  (jacobiTripleProduct_hasProd hq hz).tprod_eq

/-! ### Jacobi theta constants `θ₃` and `θ₄` and Mathlib `jacobiTheta` bridges -/

/-- Jacobi's third theta constant `θ₃(q) = ∑' k : ℤ, q ^ (k ^ 2)`. -/
@[expose] noncomputable def theta3 (q : ℂ) : ℂ := ∑' k : ℤ, q ^ (k ^ 2)

/-- Jacobi's fourth theta constant `θ₄(q) = ∑' k : ℤ, (-1 : ℂ) ^ k * q ^ (k ^ 2)`. -/
@[expose] noncomputable def theta4 (q : ℂ) : ℂ := ∑' k : ℤ, (-1 : ℂ) ^ k * q ^ (k ^ 2)

private lemma neg_one_zpow_sq (k : ℤ) : (-1 : ℂ) ^ (k ^ 2) = (-1 : ℂ) ^ k := by
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h1 : Even (m + m) := ⟨m, rfl⟩
    have h2 : Even ((m + m) ^ 2) := h1.pow_of_ne_zero two_ne_zero
    rw [h1.neg_one_zpow, h2.neg_one_zpow]
  · have h1 : Odd (2 * m + 1) := ⟨m, rfl⟩
    have h2 : Odd ((2 * m + 1) ^ 2) := h1.pow
    rw [h1.neg_one_zpow, h2.neg_one_zpow]

/-- Negating the nome exchanges `theta3` and `theta4`: `theta3 (-q) = theta4 q`. -/
theorem theta3_neg (q : ℂ) : theta3 (-q) = theta4 q := by
  refine tsum_congr fun k => ?_
  rw [show -q = (-1 : ℂ) * q by ring, mul_zpow, neg_one_zpow_sq]

/-- Negating the nome exchanges `theta4` and `theta3`: `theta4 (-q) = theta3 q`. -/
theorem theta4_neg (q : ℂ) : theta4 (-q) = theta3 q := by
  rw [← theta3_neg, neg_neg]

@[simp] theorem theta3_zero : theta3 0 = 1 := by
  rw [theta3, tsum_eq_single (0 : ℤ)]
  · simp
  · intro k hk
    exact zero_zpow _ (by positivity)

@[simp] theorem theta4_zero : theta4 0 = 1 := by
  rw [← theta3_neg, neg_zero, theta3_zero]

/-- Folded `ℕ`-indexed series for `theta3`: `theta3 q = 1 + 2 * ∑' n : ℕ, q ^ ((n + 1) ^ 2)`
when `‖q‖ < 1`. -/
theorem theta3_eq_one_add_two_mul_tsum {q : ℂ} (hq : ‖q‖ < 1) :
    theta3 q = 1 + 2 * ∑' n : ℕ, q ^ ((n + 1) ^ 2) := by
  have hs : Summable fun k : ℤ => q ^ (k ^ 2) := by
    simpa only [one_zpow, mul_one] using summable_pow_sq_mul_zpow hq (z := 1)
  have hev : Function.Even fun k : ℤ => q ^ (k ^ 2) := fun k => by simp
  rw [theta3, tsum_int_eq_zero_add_two_mul_tsum_pnat hev hs,
    tsum_pnat_eq_tsum_succ (f := fun n : ℕ => q ^ ((n : ℤ) ^ 2))]
  simp only [zero_pow two_ne_zero, zpow_zero, nsmul_eq_mul, Nat.cast_ofNat,
    Nat.cast_add, Nat.cast_one]
  congr 2 with n

/-- Product factorization of `theta3` ([Jacobi1829], §§63–64):
`∏' n : ℕ, (1 - q ^ (2 * (n + 1))) * (1 + q ^ (2 * n + 1)) ^ 2 = theta3 q`. -/
theorem theta3_hasProd {q : ℂ} (hq : ‖q‖ < 1) :
    HasProd (fun n : ℕ => (1 - q ^ (2 * (n + 1))) * (1 + q ^ (2 * n + 1)) ^ 2) (theta3 q) := by
  rw [theta3]
  simpa only [one_zpow, mul_one, inv_one, sq, mul_assoc] using
    jacobiTripleProduct_hasProd hq one_ne_zero

/-- Product factorization of `theta4` ([Jacobi1829], §§63–64):
`∏' n : ℕ, (1 - q ^ (2 * (n + 1))) * (1 - q ^ (2 * n + 1)) ^ 2 = theta4 q`. -/
theorem theta4_hasProd {q : ℂ} (hq : ‖q‖ < 1) :
    HasProd (fun n : ℕ => (1 - q ^ (2 * (n + 1))) * (1 - q ^ (2 * n + 1)) ^ 2) (theta4 q) := by
  have h := jacobiTripleProduct_hasProd hq (z := -1) (by norm_num)
  have hsum : (∑' k : ℤ, q ^ (k ^ 2) * (-1 : ℂ) ^ k) = theta4 q :=
    tsum_congr fun k => mul_comm (q ^ (k ^ 2)) _
  rw [hsum] at h
  refine h.congr_fun fun n => ?_
  simp only [inv_neg, inv_one, mul_neg_one, ← sub_eq_add_neg, sq, mul_assoc]

/-- Nonvanishing of `theta3` on the open unit disk `‖q‖ < 1`. -/
theorem theta3_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : theta3 q ≠ 0 := by
  rw [← (theta3_hasProd hq).tprod_eq]
  have hf_ne : ∀ n : ℕ, 1 + ((1 - q ^ (2 * (n + 1))) * (1 + q ^ (2 * n + 1)) ^ 2 - 1) ≠ 0 := by
    intro n
    rw [add_sub_cancel]
    refine mul_ne_zero (one_sub_pow_ne_zero hq (by positivity)) (pow_ne_zero 2 fun h => ?_)
    have hlt : ‖q ^ (2 * n + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by positivity)
    rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hs : Summable fun n : ℕ => ‖(1 - q ^ (2 * (n + 1))) * (1 + q ^ (2 * n + 1)) ^ 2 - 1‖ := by
    refine (summable_norm_const_mul_pow hq 7 1 2 (by norm_num)).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun n => ?_
    have hid : (1 - q ^ (2 * (n + 1))) * (1 + q ^ (2 * n + 1)) ^ 2 - 1 =
        q ^ (2 * n + 1) * (2 + q ^ (2 * n + 1) - q * (1 + q ^ (2 * n + 1)) ^ 2) := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, pow_succ']
      ring
    have hq_le : ‖q‖ ^ (2 * n + 1) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
    have h1 : ‖1 + q ^ (2 * n + 1)‖ ≤ 2 :=
      (norm_add_le _ _).trans (by rw [norm_one, norm_pow]; linarith)
    have hnorm : ‖2 + q ^ (2 * n + 1) - q * (1 + q ^ (2 * n + 1)) ^ 2‖ ≤ 7 :=
      calc ‖2 + q ^ (2 * n + 1) - q * (1 + q ^ (2 * n + 1)) ^ 2‖
          ≤ ‖(2 : ℂ)‖ + ‖q ^ (2 * n + 1)‖ + ‖q‖ * ‖1 + q ^ (2 * n + 1)‖ ^ 2 := by
            grw [norm_sub_le, norm_add_le, norm_mul]
            simp only [norm_pow]
            exact le_rfl
        _ ≤ 2 + 1 + 1 * 2 ^ 2 := by
          have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
          grw [h2, norm_pow, hq_le, hq.le, h1]
        _ = 7 := by norm_num
    rw [hid, norm_mul, norm_mul, show ‖(7 : ℂ)‖ = 7 by norm_num, norm_pow]
    calc ‖q‖ ^ (2 * n + 1) * ‖2 + q ^ (2 * n + 1) - q * (1 + q ^ (2 * n + 1)) ^ 2‖
        ≤ ‖q‖ ^ (2 * n + 1) * 7 := mul_le_mul_of_nonneg_left hnorm (pow_nonneg (norm_nonneg q) _)
      _ = 7 * ‖q‖ ^ (2 * n + 1) := by rw [mul_comm]
  simpa only [add_sub_cancel] using tprod_one_add_ne_zero_of_summable hf_ne hs

/-- Nonvanishing of `theta4` on the open unit disk `‖q‖ < 1`. -/
theorem theta4_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : theta4 q ≠ 0 := by
  rw [← theta3_neg]
  exact theta3_ne_zero (by simpa only [norm_neg] using hq)

private lemma exp_pi_I_mul_zpow (τ : ℂ) (k : ℤ) :
    Complex.exp (Real.pi * Complex.I * (k : ℂ) ^ 2 * τ) =
      (Complex.exp (Real.pi * Complex.I * τ)) ^ (k ^ 2) := by
  rw [← Complex.exp_intCast_mul]
  congr 1
  push_cast
  ring

/-- Bridge from Mathlib's `jacobiTheta` to `theta3`:
`jacobiTheta τ = theta3 (Complex.exp (Real.pi * Complex.I * τ))`. -/
theorem jacobiTheta_eq_theta3 (τ : ℂ) :
    jacobiTheta τ = theta3 (Complex.exp (Real.pi * Complex.I * τ)) :=
  tsum_congr fun k => exp_pi_I_mul_zpow τ k

/-- Bridge from Mathlib's `jacobiTheta` on the imaginary axis to `theta3`:
`jacobiTheta (Complex.I * t) = theta3 (Real.exp (-Real.pi * t))`. -/
theorem jacobiTheta_I_mul_eq_theta3 (t : ℝ) :
    jacobiTheta (Complex.I * t) = theta3 (Real.exp (-Real.pi * t)) := by
  rw [jacobiTheta_eq_theta3, Complex.ofReal_exp]
  congr 2
  push_cast
  calc Real.pi * Complex.I * (Complex.I * t) = Real.pi * (Complex.I * Complex.I) * t := by ring
    _ = -Real.pi * t := by rw [Complex.I_mul_I]; ring

/-- Infinite product factorization of Mathlib's `jacobiTheta` for `0 < τ.im`. -/
theorem jacobiTheta_hasProd {τ : ℂ} (hτ : 0 < τ.im) :
    HasProd (fun n : ℕ =>
      (1 - Complex.exp (Real.pi * Complex.I * τ) ^ (2 * (n + 1))) *
        (1 + Complex.exp (Real.pi * Complex.I * τ) ^ (2 * n + 1)) ^ 2)
      (jacobiTheta τ) := by
  rw [jacobiTheta_eq_theta3]
  refine theta3_hasProd ?_
  rw [Complex.norm_exp, show (Real.pi * Complex.I * τ).re = -Real.pi * τ.im by
    simp [Complex.mul_re]]
  exact Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) hτ)

/-- Bridge from Mathlib's two-variable `jacobiTheta₂` to the bilateral triple-product series. -/
theorem jacobiTheta₂_eq_tsum (z τ : ℂ) :
    jacobiTheta₂ z τ = ∑' k : ℤ,
      Complex.exp (Real.pi * Complex.I * τ) ^ (k ^ 2) *
        Complex.exp (2 * Real.pi * Complex.I * z) ^ k := by
  refine tsum_congr fun k => ?_
  rw [jacobiTheta₂_term, ← Complex.exp_intCast_mul, ← Complex.exp_intCast_mul,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Half-period specialization of Mathlib's `jacobiTheta₂` equals `theta4`:
`jacobiTheta₂ (1 / 2) τ = theta4 (Complex.exp (Real.pi * Complex.I * τ))`. -/
theorem jacobiTheta₂_half_eq_theta4 (τ : ℂ) :
    jacobiTheta₂ (1 / 2) τ = theta4 (Complex.exp (Real.pi * Complex.I * τ)) := by
  rw [jacobiTheta₂_eq_tsum]
  refine tsum_congr fun k => ?_
  have h1 : Complex.exp (2 * Real.pi * Complex.I * (1 / 2 : ℂ)) = -1 := by
    rw [show (2 : ℂ) * Real.pi * Complex.I * (1 / 2 : ℂ) = Real.pi * Complex.I by ring,
      Complex.exp_pi_mul_I]
  rw [h1, mul_comm]

/-- Infinite product factorization of Mathlib's two-variable `jacobiTheta₂` for `0 < τ.im`. -/
theorem jacobiTheta₂_hasProd (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasProd (fun n : ℕ =>
      (1 - Complex.exp (Real.pi * Complex.I * τ) ^ (2 * (n + 1))) *
        (1 + Complex.exp (Real.pi * Complex.I * τ) ^ (2 * n + 1) *
          Complex.exp (2 * Real.pi * Complex.I * z)) *
        (1 + Complex.exp (Real.pi * Complex.I * τ) ^ (2 * n + 1) *
          (Complex.exp (2 * Real.pi * Complex.I * z))⁻¹))
      (jacobiTheta₂ z τ) := by
  rw [jacobiTheta₂_eq_tsum]
  refine jacobiTripleProduct_hasProd ?_ (Complex.exp_ne_zero _)
  rw [Complex.norm_exp, show (Real.pi * Complex.I * τ).re = -Real.pi * τ.im by
    simp [Complex.mul_re]]
  exact Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) hτ)

/-! ### Real theta positivity, ratio formula, and strict monotonicity -/

/-- For real `q`, `(theta3 q).re = ∑' k : ℤ, q ^ (k ^ 2)`. -/
theorem theta3_ofReal_re (q : ℝ) : (theta3 q).re = ∑' k : ℤ, q ^ (k ^ 2) := by
  have h : theta3 q = ((∑' k : ℤ, q ^ (k ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    exact tsum_congr fun k => by simp
  rw [h, Complex.ofReal_re]

/-- For real `q`, `(theta4 q).re = ∑' k : ℤ, (-1 : ℝ) ^ k * q ^ (k ^ 2)`. -/
theorem theta4_ofReal_re (q : ℝ) : (theta4 q).re = ∑' k : ℤ, (-1 : ℝ) ^ k * q ^ (k ^ 2) := by
  have h : theta4 q = ((∑' k : ℤ, (-1 : ℝ) ^ k * q ^ (k ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    exact tsum_congr fun k => by simp
  rw [h, Complex.ofReal_re]

private lemma hasProd_real_of_complex {f : ℕ → ℝ} {s : ℂ}
    (hf : HasProd (fun n => (f n : ℂ)) s) : HasProd f s.re := by
  have h : Tendsto (fun t : Finset ℕ => (∏ n ∈ t, (f n : ℂ)).re) _ (𝓝 s.re) :=
    (Complex.continuous_re.tendsto s).comp hf
  refine h.congr fun t => ?_
  rw [← Complex.ofReal_prod, Complex.ofReal_re]

/-- Real product factorization of `(theta3 q).re` for `|q| < 1`. -/
theorem theta3_re_hasProd {q : ℝ} (hq : |q| < 1) :
    HasProd (fun n : ℕ => (1 - q ^ (2 * (n + 1))) * (1 + q ^ (2 * n + 1)) ^ 2) (theta3 q).re := by
  have hqC : ‖(q : ℂ)‖ < 1 := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hq
  exact hasProd_real_of_complex ((theta3_hasProd hqC).congr_fun fun n => by push_cast; rfl)

/-- Real product factorization of `(theta4 q).re` for `|q| < 1`. -/
theorem theta4_re_hasProd {q : ℝ} (hq : |q| < 1) :
    HasProd (fun n : ℕ => (1 - q ^ (2 * (n + 1))) * (1 - q ^ (2 * n + 1)) ^ 2) (theta4 q).re := by
  have hqC : ‖(q : ℂ)‖ < 1 := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hq
  exact hasProd_real_of_complex ((theta4_hasProd hqC).congr_fun fun n => by push_cast; rfl)

/-- Strict positivity `0 < (theta3 q).re` on `|q| < 1`. -/
theorem theta3_re_pos {q : ℝ} (hq : |q| < 1) : 0 < (theta3 q).re := by
  have hqC : ‖(q : ℂ)‖ < 1 := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hq
  have hne : (theta3 q).re ≠ 0 := by
    intro h0
    apply theta3_ne_zero hqC
    have him : (theta3 q).im = 0 := by
      have : theta3 q = ((∑' k : ℤ, q ^ (k ^ 2) : ℝ) : ℂ) := by
        rw [Complex.ofReal_tsum]
        exact tsum_congr fun k => by simp
      rw [this, Complex.ofReal_im]
    exact Complex.ext h0 him
  refine real_hasProd_pos_of_pos_factors (fun n => ?_) (theta3_re_hasProd hq) hne
  have h1 : 0 < 1 - q ^ (2 * (n + 1)) := by
    have : q ^ (2 * (n + 1)) ≤ |q| ^ (2 * (n + 1)) := by
      rw [← abs_pow]
      exact le_abs_self _
    have hlt : |q| ^ (2 * (n + 1)) < 1 := pow_lt_one₀ (abs_nonneg q) hq (by positivity)
    linarith
  have h2 : 0 < 1 + q ^ (2 * n + 1) := by
    have habs : |q ^ (2 * n + 1)| < 1 := by
      rw [abs_pow]
      exact pow_lt_one₀ (abs_nonneg q) hq (by positivity)
    linarith [(abs_lt.mp habs).1]
  exact mul_pos h1 (sq_pos_of_pos h2)

/-- Strict positivity `0 < (theta4 q).re` on `|q| < 1`. -/
theorem theta4_re_pos {q : ℝ} (hq : |q| < 1) : 0 < (theta4 q).re := by
  have h := theta3_re_pos (q := -q) (by simpa only [abs_neg] using hq)
  simpa only [Complex.ofReal_neg, theta3_neg] using h

/-- Exact infinite product formula for the theta ratio on `|q| < 1`:
`(theta4 q).re / (theta3 q).re = ∏' n : ℕ, ((1 - q ^ (2 * n + 1)) / (1 + q ^ (2 * n + 1))) ^ 2`. -/
theorem theta4_div_theta3_eq_prod {q : ℝ} (hq : |q| < 1) :
    (theta4 q).re / (theta3 q).re =
      ∏' n : ℕ, ((1 - q ^ (2 * n + 1)) / (1 + q ^ (2 * n + 1))) ^ 2 := by
  have hdiv := (theta4_re_hasProd hq).div₀ (theta3_re_hasProd hq) (theta3_re_pos hq).ne'
  refine hdiv.tprod_eq.symm.trans (tprod_congr fun n => ?_)
  have hne : 1 - q ^ (2 * (n + 1)) ≠ 0 := by
    have : q ^ (2 * (n + 1)) ≤ |q| ^ (2 * (n + 1)) := by
      rw [← abs_pow]; exact le_abs_self _
    have hlt : |q| ^ (2 * (n + 1)) < 1 := pow_lt_one₀ (abs_nonneg q) hq (by positivity)
    linarith
  field_simp [hne]

private lemma strictMonoOn_theta3_nonneg :
    StrictMonoOn (fun q : ℝ => (theta3 q).re) (Set.Ico 0 1) := by
  intro q₁ hq₁ q₂ hq₂ hlt
  have hs : ∀ q ∈ Set.Ico (0 : ℝ) 1, Summable fun n : ℕ => q ^ ((n + 1) ^ 2) := fun q hq => by
    have hqC : ‖(q : ℂ)‖ < 1 := by
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq.1] using hq.2
    have hC : Summable fun k : ℤ => (q : ℂ) ^ (k ^ 2) := by
      simpa only [one_zpow, mul_one] using summable_pow_sq_mul_zpow hqC (z := 1)
    have hre : Summable fun k : ℤ => q ^ (k ^ 2) :=
      (Complex.reCLM.summable hC).congr fun k => by simp [← Complex.ofReal_zpow]
    have hnat : Summable fun n : ℕ => q ^ (((n : ℤ) + 1) ^ 2) :=
      (hre.comp_injective Nat.cast_injective).comp_injective (add_left_injective 1)
    refine hnat.congr fun n => ?_
    rw [← zpow_natCast]
    congr 1
  have hsum : ∀ q ∈ Set.Ico (0 : ℝ) 1,
      (theta3 q).re = 1 + 2 * ∑' n : ℕ, q ^ ((n + 1) ^ 2) := fun q hq => by
    have hqC : ‖(q : ℂ)‖ < 1 := by
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq.1] using hq.2
    have hre := congrArg Complex.re (theta3_eq_one_add_two_mul_tsum hqC)
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, sub_zero] at hre
    rw [hre]
    congr 2
    have hts : (∑' n : ℕ, (q : ℂ) ^ ((n + 1) ^ 2)) =
        ((∑' n : ℕ, q ^ ((n + 1) ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      exact tsum_congr fun n => by simp
    rw [hts, Complex.ofReal_re]
  change (theta3 q₁).re < (theta3 q₂).re
  rw [hsum q₁ hq₁, hsum q₂ hq₂]
  have hlt_tsum : ∑' n : ℕ, q₁ ^ ((n + 1) ^ 2) < ∑' n : ℕ, q₂ ^ ((n + 1) ^ 2) :=
    (hs q₁ hq₁).tsum_lt_tsum (i := 0) (fun n => pow_le_pow_left₀ hq₁.1 hlt.le _)
      (by simpa only [zero_add, one_pow, pow_one] using hlt) (hs q₂ hq₂)
  linarith

private noncomputable def theta4Factor (q : ℝ) (n : ℕ) : ℝ :=
  (1 - q ^ (2 * (n + 1))) * (1 - q ^ (2 * n + 1)) ^ 2

private lemma theta4Factor_pos {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    0 < theta4Factor q n :=
  mul_pos (sub_pos.mpr (pow_lt_one₀ hq0 hq1 (by positivity)))
    (sq_pos_of_pos (sub_pos.mpr (pow_lt_one₀ hq0 hq1 (by positivity))))

private lemma theta4Factor_strictAnti {q₁ q₂ : ℝ} (hq1 : 0 ≤ q₁) (hq2 : q₂ < 1) (hlt : q₁ < q₂)
    (n : ℕ) : theta4Factor q₂ n < theta4Factor q₁ n := by
  have ha : 1 - q₂ ^ (2 * (n + 1)) < 1 - q₁ ^ (2 * (n + 1)) :=
    sub_lt_sub_left (pow_lt_pow_left₀ hlt hq1 (by positivity)) 1
  have hb : 1 - q₂ ^ (2 * n + 1) < 1 - q₁ ^ (2 * n + 1) :=
    sub_lt_sub_left (pow_lt_pow_left₀ hlt hq1 (by positivity)) 1
  have hq20 : 0 ≤ q₂ := hq1.trans hlt.le
  have hb_pos : 0 < 1 - q₂ ^ (2 * n + 1) :=
    sub_pos.mpr (pow_lt_one₀ hq20 hq2 (by positivity))
  have ha_pos : 0 < 1 - q₁ ^ (2 * (n + 1)) :=
    sub_pos.mpr (pow_lt_one₀ hq1 (hlt.trans hq2) (by positivity))
  have hsq : (1 - q₂ ^ (2 * n + 1)) ^ 2 < (1 - q₁ ^ (2 * n + 1)) ^ 2 :=
    pow_lt_pow_left₀ hb hb_pos.le (by norm_num)
  exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos ha.le hsq (sq_nonneg _) ha_pos

private lemma strictAntiOn_theta4_nonneg :
    StrictAntiOn (fun q : ℝ => (theta4 q).re) (Set.Ico 0 1) := by
  intro q₁ hq₁ q₂ hq₂ hlt
  have hq1_abs : |q₁| < 1 := by rw [abs_of_nonneg hq₁.1]; exact hq₁.2
  have hq2_abs : |q₂| < 1 := by rw [abs_of_nonneg hq₂.1]; exact hq₂.2
  have htail : ∀ N : ℕ, ∏ i ∈ Finset.range N, theta4Factor q₂ (i + 1) ≤
      ∏ i ∈ Finset.range N, theta4Factor q₁ (i + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      exact mul_le_mul ih (theta4Factor_strictAnti hq₁.1 hq₂.2 hlt _).le
        (theta4Factor_pos hq₂.1 hq₂.2 _).le
        (Finset.prod_nonneg fun _ _ => (theta4Factor_pos hq₁.1 hq₁.2 _).le)
  have ht1 : Tendsto (fun N => ∏ i ∈ Finset.range (N + 1), theta4Factor q₁ i)
      atTop (𝓝 (theta4 q₁).re) :=
    (theta4_re_hasProd hq1_abs).tendsto_prod_nat.comp (tendsto_add_atTop_nat 1)
  have ht2 : Tendsto (fun N => ∏ i ∈ Finset.range (N + 1), theta4Factor q₂ i)
      atTop (𝓝 (theta4 q₂).re) :=
    (theta4_re_hasProd hq2_abs).tendsto_prod_nat.comp (tendsto_add_atTop_nat 1)
  have hle : (theta4 q₂).re ≤ (theta4Factor q₂ 0 / theta4Factor q₁ 0) * (theta4 q₁).re := by
    refine le_of_tendsto_of_tendsto' ht2
      (ht1.const_mul (theta4Factor q₂ 0 / theta4Factor q₁ 0)) fun N => ?_
    rw [Finset.prod_range_succ' (theta4Factor q₂), Finset.prod_range_succ' (theta4Factor q₁)]
    have hpos1 := (theta4Factor_pos hq₁.1 hq₁.2 0).ne'
    have hprod := mul_le_mul_of_nonneg_right (htail N) (theta4Factor_pos hq₂.1 hq₂.2 0).le
    calc (∏ i ∈ Finset.range N, theta4Factor q₂ (i + 1)) * theta4Factor q₂ 0
        ≤ (∏ i ∈ Finset.range N, theta4Factor q₁ (i + 1)) * theta4Factor q₂ 0 := hprod
      _ = (theta4Factor q₂ 0 / theta4Factor q₁ 0) *
            ((∏ i ∈ Finset.range N, theta4Factor q₁ (i + 1)) * theta4Factor q₁ 0) := by
          field_simp [hpos1]
  have hr : theta4Factor q₂ 0 / theta4Factor q₁ 0 < 1 :=
    (div_lt_one (theta4Factor_pos hq₁.1 hq₁.2 0)).mpr (theta4Factor_strictAnti hq₁.1 hq₂.2 hlt 0)
  exact hle.trans_lt (mul_lt_of_lt_one_left (theta4_re_pos hq1_abs) hr)

/-- Strict monotonicity of `q ↦ (theta3 q).re` on `Set.Ioo (-1 : ℝ) 1`. -/
theorem strictMonoOn_theta3 :
    StrictMonoOn (fun q : ℝ => (theta3 q).re) (Set.Ioo (-1 : ℝ) 1) := by
  intro q₁ hq₁ q₂ hq₂ hlt
  change (theta3 q₁).re < (theta3 q₂).re
  rcases le_or_gt 0 q₁ with h1 | h1
  · exact strictMonoOn_theta3_nonneg ⟨h1, hq₁.2⟩ ⟨h1.trans hlt.le, hq₂.2⟩ hlt
  · rcases le_or_gt 0 q₂ with h2 | h2
    · have hlt0 : (theta3 q₁).re < (theta3 (0 : ℝ)).re := by
        have h4 : (theta4 ((-q₁ : ℝ) : ℂ)).re < (theta4 ((0 : ℝ) : ℂ)).re :=
          strictAntiOn_theta4_nonneg (a := (0 : ℝ)) (b := -q₁) ⟨le_rfl, zero_lt_one⟩
            ⟨by linarith [h1], by linarith [hq₁.1]⟩ (by linarith [h1])
        simpa only [Complex.ofReal_neg, theta4_neg, Complex.ofReal_zero, theta4_zero,
          theta3_zero] using h4
      have hle0 : (theta3 (0 : ℝ)).re ≤ (theta3 q₂).re := by
        rcases eq_or_lt_of_le h2 with rfl | h2p
        · exact le_rfl
        · exact (strictMonoOn_theta3_nonneg (a := (0 : ℝ)) (b := q₂)
            ⟨le_rfl, zero_lt_one⟩ ⟨h2, hq₂.2⟩ h2p).le
      exact hlt0.trans_le hle0
    · have h4 : (theta4 ((-q₁ : ℝ) : ℂ)).re < (theta4 ((-q₂ : ℝ) : ℂ)).re :=
        strictAntiOn_theta4_nonneg (a := -q₂) (b := -q₁)
          ⟨by linarith [h2], by linarith [hq₂.1]⟩
          ⟨by linarith [h1], by linarith [hq₁.1]⟩ (by linarith)
      simpa only [Complex.ofReal_neg, theta4_neg] using h4

/-- Strict antitonicity of `q ↦ (theta4 q).re` on `Set.Ioo (-1 : ℝ) 1`. -/
theorem strictAntiOn_theta4 :
    StrictAntiOn (fun q : ℝ => (theta4 q).re) (Set.Ioo (-1 : ℝ) 1) := by
  intro q₁ hq₁ q₂ hq₂ hlt
  have h := strictMonoOn_theta3 (a := -q₂) ⟨by linarith [hq₂.2], by linarith [hq₂.1]⟩
    (b := -q₁) ⟨by linarith [hq₁.2], by linarith [hq₁.1]⟩ (by linarith)
  simpa only [Complex.ofReal_neg, theta3_neg] using h

/-- Strict antitonicity of `q ↦ (theta4 q).re / (theta3 q).re` on `Set.Ioo (-1 : ℝ) 1`. -/
theorem strictAntiOn_theta4_div_theta3 :
    StrictAntiOn (fun q : ℝ => (theta4 q).re / (theta3 q).re) (Set.Ioo (-1 : ℝ) 1) := by
  intro q₁ hq₁ q₂ hq₂ hlt
  have h3_1 : 0 < (theta3 q₁).re := theta3_re_pos (abs_lt.mpr hq₁)
  have h4_1 : 0 ≤ (theta4 q₁).re := (theta4_re_pos (abs_lt.mpr hq₁)).le
  have h4_2 : 0 < (theta4 q₂).re := theta4_re_pos (abs_lt.mpr hq₂)
  exact div_lt_div₀ (strictAntiOn_theta4 hq₁ hq₂ hlt)
    (strictMonoOn_theta3 hq₁ hq₂ hlt).le h4_1 h3_1

/-! ### Euler's pentagonal number theorem -/

private lemma prod_range_three_mul (f : ℕ → ℂ) (N : ℕ) :
    ∏ m ∈ Finset.range (3 * N), f m =
      ∏ n ∈ Finset.range N, f (3 * n) * f (3 * n + 1) * f (3 * n + 2) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [show 3 * (n + 1) = 3 * n + 3 by omega, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_succ, ih, Finset.prod_range_succ]
    ring

private lemma pentagonal_even_two_mul (k : ℤ) : 2 * (k * (3 * k - 1) / 2) = k * (3 * k - 1) := by
  refine Int.mul_ediv_cancel' ?_
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨m * (3 * (m + m) - 1), by ring⟩
  · exact ⟨(2 * m + 1) * (3 * m + 1), by ring⟩

private lemma euler_pentagonal_hasProd_zero :
    HasProd (fun n : ℕ => 1 - (0 : ℂ) ^ (n + 1))
      (∑' k : ℤ, (-1 : ℂ) ^ k * (0 : ℂ) ^ (k * (3 * k - 1) / 2)) := by
  have hprod : (fun n : ℕ => 1 - (0 : ℂ) ^ (n + 1)) = fun _ => 1 := funext fun _ => by simp
  have hsum : (∑' k : ℤ, (-1 : ℂ) ^ k * (0 : ℂ) ^ (k * (3 * k - 1) / 2)) = 1 := by
    rw [tsum_eq_single (0 : ℤ)]
    · simp
    · intro k hk
      have hge : 2 ≤ k * (3 * k - 1) := by
        rcases lt_or_gt_of_ne hk with hk0 | hk0 <;> nlinarith
      simp [zero_zpow _ (by omega : k * (3 * k - 1) / 2 ≠ 0)]
  rw [hprod, hsum]
  exact hasProd_one

private lemma euler_pentagonal_sum_eq {q x : ℂ} (hx0 : x ≠ 0) (hx : x * x = q) :
    (∑' k : ℤ, (x ^ 3) ^ (k ^ 2) * (-x) ^ k) =
      ∑' k : ℤ, (-1 : ℂ) ^ k * q ^ (k * (3 * k - 1) / 2) := by
  rw [← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun k => ?_
  simp only [Equiv.neg_apply, neg_sq]
  have hnegx : (-x) ^ (-k) = (-1 : ℂ) ^ k * x ^ (-k) := by
    rw [show -x = (-1 : ℂ) * x by ring, mul_zpow, zpow_neg, ← inv_zpow, inv_neg, inv_one]
  have hpowx : (x ^ 3) ^ (k ^ 2) * x ^ (-k) = q ^ (k * (3 * k - 1) / 2) := by
    rw [← zpow_natCast x 3, ← zpow_mul, ← zpow_add₀ hx0, Nat.cast_ofNat,
      show (3 : ℤ) * k ^ 2 + -k = 2 * (k * (3 * k - 1) / 2) by
        rw [pentagonal_even_two_mul k]; ring,
      zpow_mul, zpow_two, hx]
  rw [hnegx, mul_left_comm, hpowx]

/-- **Euler's pentagonal number theorem**: for `q : ℂ` with `‖q‖ < 1`,
`HasProd (fun n : ℕ => 1 - q ^ (n + 1)) (∑' k : ℤ, (-1 : ℂ) ^ k * q ^ (k * (3 * k - 1) / 2))`
(obtained by specializing `jacobiTripleProduct_hasProd` to `(x ^ 3, -x)` with `x ^ 2 = q`). -/
theorem euler_pentagonal_hasProd {q : ℂ} (hq : ‖q‖ < 1) :
    HasProd (fun n : ℕ => 1 - q ^ (n + 1))
      (∑' k : ℤ, (-1 : ℂ) ^ k * q ^ (k * (3 * k - 1) / 2)) := by
  by_cases hq0 : q = 0
  · subst hq0
    exact euler_pentagonal_hasProd_zero
  obtain ⟨x, hx⟩ := (Complex.isSquare q).exists_mul_self
  have hx2 : x ^ 2 = q := by rw [sq, hx]
  have hx0 : x ≠ 0 := fun h => hq0 (by rw [← hx2, h, zero_pow two_ne_zero])
  have hx_lt : ‖x‖ < 1 := by
    have hns : ‖x‖ ^ 2 < 1 := by rw [← norm_pow, hx2]; exact hq
    nlinarith [norm_nonneg x]
  have hx3_lt : ‖x ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg x) hx_lt (by norm_num)
  have hjtp := (jacobiTripleProduct_hasProd hx3_lt (z := -x) (neg_ne_zero.mpr hx0)).tendsto_prod_nat
  have hmult : Multipliable fun n : ℕ => 1 - q ^ (n + 1) := by
    simpa only [sub_eq_add_neg, neg_one_mul, one_mul] using
      multipliable_one_add_const_mul_pow hq (-1) 1 1 one_pos
  have hsub : Tendsto (fun N : ℕ => ∏ n ∈ Finset.range (3 * N), (1 - q ^ (n + 1)))
      atTop (𝓝 (∏' n : ℕ, (1 - q ^ (n + 1)))) :=
    hmult.tendsto_prod_tprod_nat.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩)
  have hprod_eq : ∀ N : ℕ, ∏ n ∈ Finset.range (3 * N), (1 - q ^ (n + 1)) =
      ∏ n ∈ Finset.range N,
        (1 - (x ^ 3) ^ (2 * (n + 1))) * (1 + (x ^ 3) ^ (2 * n + 1) * (-x)) *
          (1 + (x ^ 3) ^ (2 * n + 1) * (-x)⁻¹) := fun N => by
    rw [prod_range_three_mul]
    refine Finset.prod_congr rfl fun n _ => ?_
    have h1 : q ^ (3 * n + 1) = (x ^ 3) ^ (2 * n + 1) * x⁻¹ := by
      rw [← hx2, ← pow_mul, ← pow_mul, ← zpow_natCast x, ← zpow_natCast x,
        ← zpow_neg_one, ← zpow_add₀ hx0]
      congr 1
      omega
    have h2 : q ^ (3 * n + 2) = (x ^ 3) ^ (2 * n + 1) * x := by rw [← hx2]; ring
    have h3 : q ^ (3 * n + 3) = (x ^ 3) ^ (2 * (n + 1)) := by rw [← hx2]; ring
    rw [h1, h2, h3, inv_neg]
    ring
  have htprod_eq : ∏' n : ℕ, (1 - q ^ (n + 1)) =
      ∑' k : ℤ, (-1 : ℂ) ^ k * q ^ (k * (3 * k - 1) / 2) := by
    rw [← euler_pentagonal_sum_eq hx0 hx.symm]
    exact tendsto_nhds_unique (hsub.congr hprod_eq) hjtp
  exact htprod_eq ▸ hmult.hasProd

/-- **Euler's pentagonal number theorem** (`tprod` form): for `q : ℂ` with `‖q‖ < 1`,
`∏' n : ℕ, (1 - q ^ (n + 1)) = ∑' k : ℤ, (-1 : ℂ) ^ k * q ^ (k * (3 * k - 1) / 2)`. -/
theorem euler_pentagonal_tsum {q : ℂ} (hq : ‖q‖ < 1) :
    ∏' n : ℕ, (1 - q ^ (n + 1)) = ∑' k : ℤ, (-1 : ℂ) ^ k * q ^ (k * (3 * k - 1) / 2) :=
  (euler_pentagonal_hasProd hq).tprod_eq

/-! ### Sanity checks -/

private example : theta3 0 = 1 := theta3_zero

private example : theta4 0 = 1 := theta4_zero

private example : ∏' n : ℕ, (1 - (0 : ℂ) ^ (n + 1)) = 1 := by
  rw [euler_pentagonal_tsum (by norm_num), tsum_eq_single (0 : ℤ)]
  · simp
  · intro k hk
    have hexp : k * (3 * k - 1) / 2 ≠ 0 := by
      have hmul : 2 ≤ k * (3 * k - 1) := by
        rcases lt_or_gt_of_ne hk with hk0 | hk0 <;> nlinarith
      omega
    simp [zero_zpow _ hexp]

private example :
    0 < (theta4 (1 / 2 : ℝ)).re / (theta3 (1 / 2 : ℝ)).re ∧
      (theta4 (1 / 2 : ℝ)).re / (theta3 (1 / 2 : ℝ)).re < 1 := by
  refine ⟨div_pos (theta4_re_pos (by norm_num)) (theta3_re_pos (by norm_num)), ?_⟩
  have hlt := strictAntiOn_theta4_div_theta3 (a := 0) (by norm_num) (b := 1 / 2) (by norm_num)
    (by norm_num)
  simpa using hlt

private example :
    |(∏ n ∈ Finset.range 6, (1 - (1 / 2 : ℝ) ^ (n + 1))) -
      (∑ k ∈ Finset.Icc (-2 : ℤ) 2, (-1 : ℝ) ^ k * (1 / 2 : ℝ) ^ (k * (3 * k - 1) / 2))| <
      1 / 100 := by
  rw [show Finset.Icc (-2 : ℤ) 2 = {-2, -1, 0, 1, 2} by decide]
  norm_num [Finset.prod_range_succ]

end Cslib.ForMathlib.NumberTheory
