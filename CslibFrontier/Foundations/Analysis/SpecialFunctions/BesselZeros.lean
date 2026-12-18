/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.SpecialFunctions.BesselIntegrals

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Sonin Energy Monotonicity, First Zeros, Interlacing, and Rational Bounds for `besselJReal`

This module formalizes positivity, oscillation, Sonin energy monotonicity, first positive zeros,
interlacing, and explicit rational enclosures for the real Bessel functions `besselJReal ν`.

## Main definitions

* `Cslib.ForMathlib.Bessel.soninEnergy`: the Sonin energy functional
  `J_ν(x)^2 + (x^2 / (x^2 - ν^2)) * J_ν'(x)^2`.
* `Cslib.ForMathlib.Bessel.besselTerm`: unsigned `n`-th power-series term of `besselJReal ν x`.
* `Cslib.ForMathlib.Bessel.firstBesselZero`: the first positive zero `j_{ν, 1}` of `J_ν`.
* `Cslib.ForMathlib.Bessel.firstBesselDerivZero`: the first positive zero `j'_{ν, 1}` of `J_ν'`.

## Main results

* `Cslib.ForMathlib.Bessel.antitoneOn_soninEnergy`: Sonin energy is antitone on `(ν, ∞)` for
  `0 ≤ ν`, proved directly from Bessel's ODE (`besselODE`).
* `Cslib.ForMathlib.Bessel.besselJReal_sq_add_deriv_sq_pos`: `J_ν(x)^2 + J_ν'(x)^2 > 0` for
  all `0 ≤ ν` and `0 < x`.
* `Cslib.ForMathlib.Bessel.firstBesselZero_gt`,
  `Cslib.ForMathlib.Bessel.besselJReal_firstBesselZero`,
  `Cslib.ForMathlib.Bessel.besselJReal_pos_of_Ioo_firstBesselZero`: existence (`0 ≤ ν`),
  positivity on `(0, j_{ν, 1})`, and `j_{ν, 1} > ν` for `0 < ν`.
* `Cslib.ForMathlib.Bessel.firstBesselDerivZero_lt_firstBesselZero`,
  `Cslib.ForMathlib.Bessel.strictMonoOn_besselJReal_firstBesselDerivZero`,
  `Cslib.ForMathlib.Bessel.firstBesselZero_lt_succ`,
  `Cslib.ForMathlib.Bessel.firstBesselDerivZero_zero_eq`: order interlacing
  `ν < j'_{ν, 1} < j_{ν, 1} < j_{ν + 1, 1}` (`0 < ν`), `j_{ν, 1} < j_{ν + 1, 1}` (`0 ≤ ν`), and
  `j'_{0, 1} = j_{1, 1}`.
* Rational enclosures: `240/100 < j_{0, 1} < 241/100`, `383/100 < j_{1, 1} < 384/100`, and
  `184/100 < j'_{1, 1} < 185/100`.

## References

* [N. Sonin, *Recherches sur les fonctions cylindriques et le développement des fonctions
  continues en séries*][Sonin1880], Math. Ann. 16 (1880), 1–80.
* [A. Hurwitz, *Ueber die Nullstellen der Bessel'schen Function*][Hurwitz1889], Math. Ann. 33
  (1889), 246–266 (overview of real positive zeros on p. 246).

Note: Sonin-type energy monotonicity and the Sturm/Rolle interlacing inequalities are proved
directly from Bessel's differential equation and derivative recurrences in `BesselIntegrals`.
-/

public section

namespace Cslib.ForMathlib.Bessel

open Set Filter Topology
open scoped Real Nat

/-! ### Sonin energy monotonicity and non-simultaneous vanishing -/

/-- The Sonin energy `J_ν(x)^2 + (x^2 / (x^2 - ν^2)) * J_ν'(x)^2`. -/
@[expose] noncomputable def soninEnergy (ν x : ℝ) : ℝ :=
  besselJReal ν x ^ 2 + x ^ 2 / (x ^ 2 - ν ^ 2) * deriv (besselJReal ν) x ^ 2

private lemma hasDerivAt_soninEnergy_coeff (ν : ℝ) {x : ℝ} (hx : |ν| < x) :
    HasDerivAt (fun t : ℝ => t ^ 2 / (t ^ 2 - ν ^ 2))
      (-(2 * x * ν ^ 2) / (x ^ 2 - ν ^ 2) ^ 2) x := by
  have hden : x ^ 2 - ν ^ 2 ≠ 0 := by nlinarith [sq_abs ν, abs_nonneg ν]
  have hnum : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hd : HasDerivAt (fun t : ℝ => t ^ 2 - ν ^ 2) (2 * x) x := by
    simpa using hnum.sub_const (ν ^ 2)
  have hdiv := hnum.div hd hden
  have hval : (2 * x * (x ^ 2 - ν ^ 2) - x ^ 2 * (2 * x)) / (x ^ 2 - ν ^ 2) ^ 2 =
      -(2 * x * ν ^ 2) / (x ^ 2 - ν ^ 2) ^ 2 := by ring
  exact hval ▸ hdiv

/-- Derivative of `soninEnergy ν` at `x > |ν|`. -/
theorem hasDerivAt_soninEnergy {ν x : ℝ} (hx : |ν| < x) :
    HasDerivAt (soninEnergy ν)
      (-(2 * x ^ 3 / (x ^ 2 - ν ^ 2) ^ 2 * deriv (besselJReal ν) x ^ 2)) x := by
  have hx0 : 0 < x := lt_of_le_of_lt (abs_nonneg ν) hx
  have hden : x ^ 2 - ν ^ 2 ≠ 0 := by nlinarith [sq_abs ν, abs_nonneg ν]
  have hJ : HasDerivAt (besselJReal ν) (deriv (besselJReal ν) x) x :=
    (hasDerivAt_besselJReal hx0).differentiableAt.hasDerivAt
  have hdJ : HasDerivAt (deriv (besselJReal ν)) (deriv (deriv (besselJReal ν)) x) x :=
    (hasDerivAt_deriv_besselJReal hx0).differentiableAt.hasDerivAt
  have h1 : HasDerivAt (fun t => besselJReal ν t ^ 2)
      (2 * besselJReal ν x * deriv (besselJReal ν) x) x :=
    (hJ.fun_pow 2).congr_deriv (by norm_num)
  have h2 : HasDerivAt (fun t => deriv (besselJReal ν) t ^ 2)
      (2 * deriv (besselJReal ν) x * deriv (deriv (besselJReal ν)) x) x :=
    (hdJ.fun_pow 2).congr_deriv (by norm_num)
  have hcomb := h1.fun_add ((hasDerivAt_soninEnergy_coeff ν hx).fun_mul h2)
  have hode := besselODE ν hx0
  have hode' : deriv (deriv (besselJReal ν)) x =
      -(x * deriv (besselJReal ν) x + (x ^ 2 - ν ^ 2) * besselJReal ν x) / x ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hx0.ne')]
    linear_combination hode
  have hval : 2 * besselJReal ν x * deriv (besselJReal ν) x +
      (-(2 * x * ν ^ 2) / (x ^ 2 - ν ^ 2) ^ 2 * deriv (besselJReal ν) x ^ 2 +
        x ^ 2 / (x ^ 2 - ν ^ 2) *
          (2 * deriv (besselJReal ν) x * deriv (deriv (besselJReal ν)) x)) =
      -(2 * x ^ 3 / (x ^ 2 - ν ^ 2) ^ 2 * deriv (besselJReal ν) x ^ 2) := by
    rw [hode']
    field_simp [hden, hx0.ne']
    ring
  exact hcomb.congr_deriv hval

/-- Sonin energy is antitone on `(|ν|, ∞)` for every `ν : ℝ`. -/
theorem antitoneOn_soninEnergy_Ioi_abs (ν : ℝ) : AntitoneOn (soninEnergy ν) (Ioi |ν|) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioi |ν|) ?_ ?_ ?_
  · exact fun x hx => (hasDerivAt_soninEnergy hx).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    exact fun x hx => (hasDerivAt_soninEnergy hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro x hx
    have hx0 : 0 < x := lt_of_le_of_lt (abs_nonneg ν) hx
    rw [(hasDerivAt_soninEnergy hx).deriv]
    exact neg_nonpos.mpr (by positivity)

/-- For `0 ≤ ν`, Sonin energy is antitone on `(ν, ∞)`. -/
theorem antitoneOn_soninEnergy {ν : ℝ} (hν : 0 ≤ ν) : AntitoneOn (soninEnergy ν) (Ioi ν) := by
  simpa [abs_of_nonneg hν] using antitoneOn_soninEnergy_Ioi_abs ν

private lemma deriv_exp_mul_sq_add_deriv_sq_nonneg {ν a x : ℝ} (ha : 0 < a) (hax : a ≤ x) :
    0 ≤ deriv (fun t => Real.exp ((ν ^ 2 / a ^ 2 + 2 / a) * t) *
      (besselJReal ν t ^ 2 + deriv (besselJReal ν) t ^ 2)) x := by
  let C : ℝ := ν ^ 2 / a ^ 2 + 2 / a
  have hx0 : 0 < x := lt_of_lt_of_le ha hax
  have hJ : HasDerivAt (besselJReal ν) (deriv (besselJReal ν) x) x :=
    (hasDerivAt_besselJReal hx0).differentiableAt.hasDerivAt
  have hdJ : HasDerivAt (deriv (besselJReal ν)) (deriv (deriv (besselJReal ν)) x) x :=
    (hasDerivAt_deriv_besselJReal hx0).differentiableAt.hasDerivAt
  have hW : HasDerivAt (fun t => besselJReal ν t ^ 2 + deriv (besselJReal ν) t ^ 2)
      (2 * besselJReal ν x * deriv (besselJReal ν) x +
        2 * deriv (besselJReal ν) x * deriv (deriv (besselJReal ν)) x) x :=
    ((hJ.fun_pow 2).fun_add (hdJ.fun_pow 2)).congr_deriv (by norm_num)
  have hE : HasDerivAt (fun t => Real.exp (C * t)) (C * Real.exp (C * x)) x :=
    ((hasDerivAt_const x C).fun_mul (hasDerivAt_id x)).exp.congr_deriv (by simp; ring)
  have hEW := hE.fun_mul hW
  rw [hEW.deriv, show C * Real.exp (C * x) *
      (besselJReal ν x ^ 2 + deriv (besselJReal ν) x ^ 2) +
      Real.exp (C * x) * (2 * besselJReal ν x * deriv (besselJReal ν) x +
        2 * deriv (besselJReal ν) x * deriv (deriv (besselJReal ν)) x) =
      Real.exp (C * x) * (C * (besselJReal ν x ^ 2 + deriv (besselJReal ν) x ^ 2) +
        (2 * besselJReal ν x * deriv (besselJReal ν) x +
          2 * deriv (besselJReal ν) x * deriv (deriv (besselJReal ν)) x)) by ring]
  refine mul_nonneg (Real.exp_pos _).le ?_
  have hode := besselODE ν hx0
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0.ne'
  have hode' : deriv (deriv (besselJReal ν)) x =
      -(x * deriv (besselJReal ν) x + (x ^ 2 - ν ^ 2) * besselJReal ν x) / x ^ 2 := by
    rw [eq_div_iff hx2]
    linear_combination hode
  have hstep : C * (besselJReal ν x ^ 2 + deriv (besselJReal ν) x ^ 2) +
      (2 * besselJReal ν x * deriv (besselJReal ν) x +
        2 * deriv (besselJReal ν) x * deriv (deriv (besselJReal ν)) x) =
      (C * x ^ 2 * (besselJReal ν x ^ 2 + deriv (besselJReal ν) x ^ 2) +
        2 * ν ^ 2 * (besselJReal ν x * deriv (besselJReal ν) x) -
        2 * x * deriv (besselJReal ν) x ^ 2) / x ^ 2 := by
    rw [hode']
    field_simp [hx2]
    ring
  rw [hstep]
  refine div_nonneg ?_ (sq_nonneg x)
  have hbound : -2 * ν ^ 2 * (besselJReal ν x * deriv (besselJReal ν) x) ≤
      ν ^ 2 * (besselJReal ν x ^ 2 + deriv (besselJReal ν) x ^ 2) := by
    nlinarith [sq_nonneg (besselJReal ν x + deriv (besselJReal ν) x),
      sq_nonneg (besselJReal ν x - deriv (besselJReal ν) x), sq_nonneg ν]
  have hca : (ν ^ 2 / a ^ 2) * x ^ 2 ≥ ν ^ 2 := by
    rw [div_mul_eq_mul_div, ge_iff_le, le_div_iff₀ (sq_pos_of_pos ha)]
    have ha2 : a ^ 2 ≤ x ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left ha2 (sq_nonneg ν)
  have hca2 : (2 / a) * x ^ 2 ≥ 2 * x := by
    rw [div_mul_eq_mul_div, ge_iff_le, le_div_iff₀ ha]
    nlinarith
  nlinarith [sq_nonneg (besselJReal ν x), sq_nonneg (deriv (besselJReal ν) x)]

private lemma monotoneOn_exp_mul_sq_add_deriv_sq {ν a b : ℝ} (ha : 0 < a) (_hab : a ≤ b) :
    MonotoneOn (fun x => Real.exp ((ν ^ 2 / a ^ 2 + 2 / a) * x) *
      (besselJReal ν x ^ 2 + deriv (besselJReal ν) x ^ 2)) (Icc a b) := by
  let C : ℝ := ν ^ 2 / a ^ 2 + 2 / a
  have hexp_diff : ∀ t : ℝ, DifferentiableAt ℝ (fun s => Real.exp (C * s)) t := fun t =>
    Real.differentiableAt_exp.comp t (differentiableAt_id.const_mul C)
  have hW_diff : ∀ {t : ℝ}, 0 < t →
      DifferentiableAt ℝ (fun s => besselJReal ν s ^ 2 + deriv (besselJReal ν) s ^ 2) t :=
    fun ht => ((differentiableAt_besselJReal ht).pow 2).add
      ((hasDerivAt_deriv_besselJReal ht).differentiableAt.pow 2)
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b) ?_ ?_ ?_
  · intro x hx
    exact ((hexp_diff x).continuousAt.mul
      (hW_diff (lt_of_lt_of_le ha hx.1)).continuousAt).continuousWithinAt
  · rw [interior_Icc]
    intro x hx
    exact ((hexp_diff x).mul (hW_diff (lt_trans ha hx.1))).differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    exact deriv_exp_mul_sq_add_deriv_sq_nonneg ha hx.1.le

/-- Forward propagation of `J_ν(x)^2 + J_ν'(x)^2 > 0` for `0 < a ≤ b`. -/
lemma besselJReal_sq_add_deriv_sq_pos_of_le {ν a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hpos : 0 < besselJReal ν a ^ 2 + deriv (besselJReal ν) a ^ 2) :
    0 < besselJReal ν b ^ 2 + deriv (besselJReal ν) b ^ 2 := by
  let C : ℝ := ν ^ 2 / a ^ 2 + 2 / a
  have hmono := monotoneOn_exp_mul_sq_add_deriv_sq (ν := ν) ha hab
  have hle := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have hga : 0 < Real.exp (C * a) * (besselJReal ν a ^ 2 + deriv (besselJReal ν) a ^ 2) :=
    mul_pos (Real.exp_pos _) hpos
  by_contra! hle0
  have : Real.exp (C * b) * (besselJReal ν b ^ 2 + deriv (besselJReal ν) b ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hle0
  linarith [hga, hle, this]

/-! ### Alternating series brackets and small-argument positivity -/

/-- Unsigned term of the `besselJReal ν x` power series at index `n`. -/
noncomputable def besselTerm (ν x : ℝ) (n : ℕ) : ℝ :=
  ((x / 2) ^ 2) ^ n / (n ! * Real.Gamma (ν + 1 + n))

lemma besselTerm_nonneg {ν : ℝ} (hν : 0 ≤ ν) (x : ℝ) (n : ℕ) : 0 ≤ besselTerm ν x n := by
  unfold besselTerm
  have hg : 0 < Real.Gamma (ν + 1 + n) := Real.Gamma_pos_of_pos (by positivity)
  positivity

private lemma besselTerm_succ_le {ν x : ℝ} (hν : 0 ≤ ν) (k : ℕ)
    (hk : (x / 2) ^ 2 ≤ (k + 1 : ℝ) * (ν + 1 + k)) :
    besselTerm ν x (k + 1) ≤ besselTerm ν x k := by
  unfold besselTerm
  have hg : 0 < Real.Gamma (ν + 1 + k) := Real.Gamma_pos_of_pos (by positivity)
  have hgn : Real.Gamma (ν + 1 + (k + 1 : ℕ)) = (ν + 1 + k) * Real.Gamma (ν + 1 + k) := by
    rw [show ν + 1 + ((k + 1 : ℕ) : ℝ) = (ν + 1 + k) + 1 by push_cast; ring,
      Real.Gamma_add_one (by positivity)]
  have hden : 0 < (k ! : ℝ) * Real.Gamma (ν + 1 + k) := by positivity
  have heq : ((x / 2) ^ 2) ^ (k + 1) / (((k + 1)! : ℝ) * Real.Gamma (ν + 1 + (k + 1 : ℕ))) =
      ((x / 2) ^ 2 / (((k : ℝ) + 1) * (ν + 1 + k))) *
        (((x / 2) ^ 2) ^ k / ((k ! : ℝ) * Real.Gamma (ν + 1 + k))) := by
    rw [hgn, Nat.factorial_succ, pow_succ]
    push_cast
    field_simp [hden.ne', show (k : ℝ) + 1 ≠ 0 by positivity, show ν + 1 + k ≠ 0 by positivity]
  rw [heq]
  refine mul_le_of_le_one_left (by positivity) ?_
  exact (div_le_one (by positivity)).mpr hk

private lemma antitone_besselTerm_shift {ν x : ℝ} (hν : 0 ≤ ν) (N : ℕ)
    (hN : (x / 2) ^ 2 ≤ (N + 1 : ℝ) * (ν + 1 + N)) :
    Antitone fun k : ℕ => besselTerm ν x (k + N) := by
  refine antitone_nat_of_succ_le fun k => ?_
  rw [show k + 1 + N = (k + N) + 1 by omega]
  refine besselTerm_succ_le hν (k + N) ?_
  have h1 : (N + 1 : ℝ) ≤ (k + N : ℕ) + 1 := by push_cast; linarith
  have h2 : ν + 1 + N ≤ ν + 1 + (k + N : ℕ) := by push_cast; linarith
  exact hN.trans (mul_le_mul h1 h2 (by positivity) (by positivity))

private lemma besselJReal_tsum_split {ν x : ℝ} (m : ℕ) (hx : 0 ≤ x) :
    besselJReal ν x = (x / 2) ^ ν *
      ((∑ i ∈ Finset.range (2 * m), (-1) ^ i * besselTerm ν x i) +
        ∑' k : ℕ, (-1) ^ k * besselTerm ν x (k + 2 * m)) := by
  rw [besselJReal_eq_tsum hx]
  congr 1
  have hsum : Summable fun n : ℕ => (-1) ^ n * besselTerm ν x n := by
    refine (summable_besselJReal_series ν x).congr fun n => ?_
    simp only [besselTerm, mul_div_assoc']
  have hsplit := hsum.sum_add_tsum_nat_add (2 * m)
  rw [show (∑' n : ℕ, (-1) ^ n * ((x / 2) ^ 2) ^ n / (n ! * Real.Gamma (ν + 1 + n))) =
      ∑' n : ℕ, (-1) ^ n * besselTerm ν x n from
    tsum_congr fun n => by simp only [besselTerm, mul_div_assoc'], ← hsplit]
  congr 1
  refine tsum_congr fun k => ?_
  simp only [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

private lemma besselJReal_shift_hasSum (ν x : ℝ) (m : ℕ) :
    HasSum (fun j : ℕ => (-1) ^ j * besselTerm ν x (j + 2 * m))
      (∑' j : ℕ, (-1) ^ j * besselTerm ν x (j + 2 * m)) := by
  refine (((summable_besselJReal_series ν x).comp_injective
    (add_left_injective (2 * m))).congr fun j => ?_).hasSum
  simp only [Function.comp_apply, besselTerm, mul_div_assoc', pow_add, pow_mul,
    neg_one_sq, one_pow, mul_one]

private lemma besselJReal_shift_sum_eq (ν x : ℝ) (m l : ℕ) :
    ∑ i ∈ Finset.range l, (-1) ^ (2 * m + i) * besselTerm ν x (2 * m + i) =
      ∑ i ∈ Finset.range l, (-1) ^ i * besselTerm ν x (i + 2 * m) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, add_comm]

/-- Alternating series lower bound for `besselJReal ν x` starting from index `2 * m`. -/
lemma besselJReal_ge_sum_range_even {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 ≤ x) (m : ℕ)
    (hm : (x / 2) ^ 2 ≤ ((2 * m : ℕ) + 1 : ℝ) * (ν + 1 + (2 * m : ℕ))) (k : ℕ) :
    (x / 2) ^ ν * ∑ i ∈ Finset.range (2 * m + 2 * k), (-1) ^ i * besselTerm ν x i ≤
      besselJReal ν x := by
  rw [besselJReal_tsum_split m hx]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) ν)
  have hle := (antitone_besselTerm_shift hν (2 * m) hm).alternating_series_le_tendsto
    (besselJReal_shift_hasSum ν x m).tendsto_sum_nat k
  rw [Finset.sum_range_add, besselJReal_shift_sum_eq]
  linarith [hle]

/-- Alternating series upper bound for `besselJReal ν x` starting from index `2 * m`. -/
lemma besselJReal_le_sum_range_odd {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 ≤ x) (m : ℕ)
    (hm : (x / 2) ^ 2 ≤ ((2 * m : ℕ) + 1 : ℝ) * (ν + 1 + (2 * m : ℕ))) (k : ℕ) :
    besselJReal ν x ≤
      (x / 2) ^ ν * ∑ i ∈ Finset.range (2 * m + (2 * k + 1)), (-1) ^ i * besselTerm ν x i := by
  rw [besselJReal_tsum_split m hx]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) ν)
  have hle := (antitone_besselTerm_shift hν (2 * m) hm).tendsto_le_alternating_series
    (besselJReal_shift_hasSum ν x m).tendsto_sum_nat k
  rw [Finset.sum_range_add, besselJReal_shift_sum_eq]
  linarith [hle]

/-- Explicit form of `besselTerm` at natural-number order `k : ℕ`. -/
lemma besselTerm_nat (k : ℕ) (x : ℝ) (n : ℕ) :
    besselTerm (k : ℝ) x n = ((x / 2) ^ 2) ^ n / ((n ! : ℝ) * ((k + n)! : ℝ)) := by
  unfold besselTerm
  rw [show (k : ℝ) + 1 + n = ((k + n : ℕ) : ℝ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial]

private lemma besselTerm_two (x : ℝ) (n : ℕ) :
    besselTerm 2 x n = ((x / 2) ^ 2) ^ n / ((n ! : ℝ) * ((2 + n)! : ℝ)) := by
  simpa using besselTerm_nat 2 x n

/-- For all `0 ≤ ν` and `x ∈ (0, 1]`, `besselJReal ν x > 0`. -/
theorem besselJReal_pos_of_Ioc_zero_one {ν : ℝ} (hν : 0 ≤ ν) {x : ℝ} (hx : x ∈ Ioc 0 1) :
    0 < besselJReal ν x := by
  have hcond : (x / 2) ^ 2 ≤ ((2 * 0 : ℕ) + 1 : ℝ) * (ν + 1 + (2 * 0 : ℕ)) := by
    nlinarith [hx.1, hx.2, hν]
  have hlo := besselJReal_ge_sum_range_even hν hx.1.le 0 hcond 1
  rw [Nat.mul_zero, zero_add, Nat.mul_one, Finset.sum_range_succ, Finset.sum_range_one] at hlo
  have hg : 0 < Real.Gamma (ν + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hg1 : Real.Gamma (ν + 1 + 1) = (ν + 1) * Real.Gamma (ν + 1) :=
    Real.Gamma_add_one (by positivity)
  have hpos_pow : 0 < (x / 2) ^ ν := Real.rpow_pos_of_pos (by linarith [hx.1]) ν
  have hsum_eq : (-1 : ℝ) ^ 0 * besselTerm ν x 0 + (-1 : ℝ) ^ 1 * besselTerm ν x 1 =
      (ν + 1 - (x / 2) ^ 2) / ((ν + 1) * Real.Gamma (ν + 1)) := by
    simp only [besselTerm, pow_zero, one_mul, pow_one, neg_mul, Nat.cast_zero, add_zero,
      Nat.factorial_zero, Nat.cast_one, Nat.factorial_one, hg1]
    field_simp [hg.ne']
    ring
  rw [hsum_eq] at hlo
  have hnum : 0 < ν + 1 - (x / 2) ^ 2 := by nlinarith [hx.1, hx.2, hν]
  exact lt_of_lt_of_le (mul_pos hpos_pow (div_pos hnum (by positivity))) hlo

/-- For all `0 ≤ ν` and `0 < x`, `J_ν(x)` and `J_ν'(x)` never vanish simultaneously. -/
theorem besselJReal_sq_add_deriv_sq_pos {ν : ℝ} (hν : 0 ≤ ν) {x : ℝ} (hx : 0 < x) :
    0 < besselJReal ν x ^ 2 + deriv (besselJReal ν) x ^ 2 := by
  let a : ℝ := min x 1
  have ha0 : 0 < a := lt_min hx one_pos
  have ha1 : a ≤ 1 := min_le_right x 1
  have hax : a ≤ x := min_le_left x 1
  have hJa : 0 < besselJReal ν a := besselJReal_pos_of_Ioc_zero_one hν ⟨ha0, ha1⟩
  have hpos_a : 0 < besselJReal ν a ^ 2 + deriv (besselJReal ν) a ^ 2 := by
    nlinarith [sq_pos_of_pos hJa, sq_nonneg (deriv (besselJReal ν) a)]
  exact besselJReal_sq_add_deriv_sq_pos_of_le ha0 hax hpos_a

private lemma deriv_besselJReal_pos_of_small {ν x : ℝ} (hν : 0 < ν)
    (hx1 : 0 < x) (hx2 : x ≤ min 1 (Real.sqrt ν)) :
    0 < deriv (besselJReal ν) x := by
  have hx_le_1 : x ≤ 1 := hx2.trans (min_le_left _ _)
  have hx_le_sq : x ≤ Real.sqrt ν := hx2.trans (min_le_right _ _)
  have hxsq : x ^ 2 ≤ ν := by
    calc
      x ^ 2 ≤ (Real.sqrt ν) ^ 2 := pow_le_pow_left₀ hx1.le hx_le_sq 2
      _ = ν := Real.sq_sqrt hν.le
  have hcond0 : (x / 2) ^ 2 ≤ ((2 * 0 : ℕ) + 1 : ℝ) * (ν + 1 + (2 * 0 : ℕ)) := by
    nlinarith [hx1, hx_le_1, hν]
  have hcond1 : (x / 2) ^ 2 ≤ ((2 * 0 : ℕ) + 1 : ℝ) * (ν + 1 + 1 + (2 * 0 : ℕ)) := by
    nlinarith [hx1, hx_le_1, hν]
  have hJlo := besselJReal_ge_sum_range_even hν.le hx1.le 0 hcond0 1
  have hJhi := besselJReal_le_sum_range_odd (by positivity : 0 ≤ ν + 1) hx1.le 0 hcond1 0
  rw [Nat.mul_zero, zero_add, Nat.mul_one, Finset.sum_range_succ, Finset.sum_range_one] at hJlo
  rw [Nat.mul_zero, zero_add, Finset.sum_range_one] at hJhi
  have hg : 0 < Real.Gamma (ν + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hg1 : Real.Gamma (ν + 1 + 1) = (ν + 1) * Real.Gamma (ν + 1) :=
    Real.Gamma_add_one (by positivity)
  have hpow : 0 < (x / 2) ^ ν := Real.rpow_pos_of_pos (by linarith) ν
  have hpow1 : (x / 2) ^ (ν + 1) = (x / 2) ^ ν * (x / 2) := by
    rw [Real.rpow_add (by linarith), Real.rpow_one]
  have hJlo_eq : (-1 : ℝ) ^ 0 * besselTerm ν x 0 + (-1 : ℝ) ^ 1 * besselTerm ν x 1 =
      1 / Real.Gamma (ν + 1) - (x / 2) ^ 2 / ((ν + 1) * Real.Gamma (ν + 1)) := by
    simp only [besselTerm, pow_zero, one_mul, pow_one, neg_mul, Nat.cast_zero, add_zero,
      Nat.factorial_zero, Nat.cast_one, Nat.factorial_one, hg1]
    ring
  have hJhi_eq : (-1 : ℝ) ^ 0 * besselTerm (ν + 1) x 0 = 1 / ((ν + 1) * Real.Gamma (ν + 1)) := by
    simp only [besselTerm, pow_zero, one_mul, Nat.cast_zero, add_zero, Nat.factorial_zero,
      Nat.cast_one, hg1]
  rw [hJlo_eq] at hJlo
  rw [hJhi_eq, hpow1] at hJhi
  have hrec := mul_deriv_besselJReal_eq_add_one ν hx1
  have h1 : ν * besselJReal ν x ≥ ν * ((x / 2) ^ ν *
      (1 / Real.Gamma (ν + 1) - (x / 2) ^ 2 / ((ν + 1) * Real.Gamma (ν + 1)))) := by gcongr
  have h2 : x * besselJReal (ν + 1) x ≤
      x * ((x / 2) ^ ν * (x / 2) * (1 / ((ν + 1) * Real.Gamma (ν + 1)))) := by gcongr
  have hnum : 0 < 4 * ν * (ν + 1) - (ν + 2) * x ^ 2 := by nlinarith
  have hdiff : ν * ((x / 2) ^ ν *
      (1 / Real.Gamma (ν + 1) - (x / 2) ^ 2 / ((ν + 1) * Real.Gamma (ν + 1)))) -
      x * ((x / 2) ^ ν * (x / 2) * (1 / ((ν + 1) * Real.Gamma (ν + 1)))) =
      (x / 2) ^ ν * (4 * ν * (ν + 1) - (ν + 2) * x ^ 2) /
        (4 * (ν + 1) * Real.Gamma (ν + 1)) := by
    field_simp [hg.ne']
    ring
  have hmul : 0 < x * deriv (besselJReal ν) x := by
    linarith [div_pos (mul_pos hpow hnum)
      (by positivity : 0 < 4 * (ν + 1) * Real.Gamma (ν + 1))]
  exact (mul_pos_iff_of_pos_left hx1).mp hmul

private lemma hasDerivAt_mul_deriv_besselJReal {ν y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t => t * deriv (besselJReal ν) t)
      ((ν ^ 2 - y ^ 2) / y * besselJReal ν y) y := by
  have hd := (hasDerivAt_deriv_besselJReal (ν := ν) hy).differentiableAt.hasDerivAt
  have hmul := (hasDerivAt_id y).fun_mul hd
  have hode := besselODE ν hy
  have hode' : deriv (deriv (besselJReal ν)) y =
      -(y * deriv (besselJReal ν) y + (y ^ 2 - ν ^ 2) * besselJReal ν y) / y ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hy.ne')]
    linear_combination hode
  have hval : 1 * deriv (besselJReal ν) y + y * deriv (deriv (besselJReal ν)) y =
      (ν ^ 2 - y ^ 2) / y * besselJReal ν y := by
    rw [hode']
    field_simp [hy.ne']
    ring
  exact hmul.congr_deriv hval

private lemma monotoneOn_mul_deriv_besselJReal_of_pos {ν a b : ℝ} (ha : 0 < a) (hb : b ≤ ν)
    (hJ : ∀ y ∈ Ioo a b, 0 ≤ besselJReal ν y) :
    MonotoneOn (fun y => y * deriv (besselJReal ν) y) (Icc a b) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b) ?_ ?_ ?_
  · exact continuousOn_id.mul
      ((continuousOn_deriv_besselJReal_Ioi ν).mono fun y hy => lt_of_lt_of_le ha hy.1)
  · rw [interior_Icc]
    intro y hy
    exact (hasDerivAt_mul_deriv_besselJReal
      (lt_trans ha hy.1)).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro y hy
    rw [(hasDerivAt_mul_deriv_besselJReal (lt_trans ha hy.1)).deriv]
    have hyn : 0 ≤ ν ^ 2 - y ^ 2 := by nlinarith [lt_trans ha hy.1, hy.2.le.trans hb]
    exact mul_nonneg (div_nonneg hyn (lt_trans ha hy.1).le) (hJ y hy)

/-- On `(0, ν]` for `0 < ν`, `deriv (besselJReal ν)` is strictly positive. -/
theorem deriv_besselJReal_pos_of_Ioc {ν : ℝ} (hν : 0 < ν) {x : ℝ} (hx : x ∈ Ioc 0 ν) :
    0 < deriv (besselJReal ν) x := by
  let δ : ℝ := min 1 (Real.sqrt ν)
  have hδ0 : 0 < δ := lt_min one_pos (Real.sqrt_pos.mpr hν)
  by_cases hle : x ≤ δ
  · exact deriv_besselJReal_pos_of_small hν hx.1 hle
  · have hδν : δ ≤ ν := (lt_of_lt_of_le (lt_of_not_ge hle) hx.2).le
    by_contra! hnonpos
    let S : Set ℝ := Icc δ ν ∩ (deriv (besselJReal ν)) ⁻¹' Iic 0
    have hS_closed : IsClosed S := ContinuousOn.preimage_isClosed_of_isClosed
      ((continuousOn_deriv_besselJReal_Ioi ν).mono fun y hy => lt_of_lt_of_le hδ0 hy.1)
      isClosed_Icc isClosed_Iic
    have hS_ne : S.Nonempty := ⟨x, ⟨(lt_of_not_ge hle).le, hx.2⟩, hnonpos⟩
    have hc_mem : sInf S ∈ S := hS_closed.csInf_mem hS_ne ⟨δ, fun _ hy => hy.1.1⟩
    let c : ℝ := sInf S
    have hδ_pos : 0 < deriv (besselJReal ν) δ := deriv_besselJReal_pos_of_small hν hδ0 le_rfl
    have hδc : δ < c := lt_of_le_of_ne hc_mem.1.1 fun heq => by
      have : deriv (besselJReal ν) δ ≤ 0 := heq ▸ hc_mem.2
      linarith
    have hJmono : MonotoneOn (besselJReal ν) (Icc δ c) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc δ c)
        ((continuousOn_besselJReal_Ici hν.le).mono fun y hy => (lt_of_lt_of_le hδ0 hy.1).le)
        ?_ ?_
      · rw [interior_Icc]
        exact fun y hy =>
          (differentiableAt_besselJReal (lt_trans hδ0 hy.1)).differentiableWithinAt
      · rw [interior_Icc]
        intro y hy
        by_contra! hneg
        have hys : y ∈ S := ⟨⟨hy.1.le, hy.2.le.trans hc_mem.1.2⟩, hneg.le⟩
        exact (csInf_le (⟨δ, fun _ hz => hz.1.1⟩ : BddBelow S) hys).not_gt hy.2
    have hJδ : 0 < besselJReal ν δ := besselJReal_pos_of_Ioc_zero_one hν.le ⟨hδ0, min_le_left _ _⟩
    have hJ_pos : ∀ y ∈ Ioo δ c, 0 ≤ besselJReal ν y := fun y hy =>
      le_trans hJδ.le (hJmono ⟨le_rfl, hδc.le⟩ ⟨hy.1.le, hy.2.le⟩ hy.1.le)
    have hg_mono := monotoneOn_mul_deriv_besselJReal_of_pos hδ0 hc_mem.1.2 hJ_pos
    have hle_end := hg_mono ⟨le_rfl, hδc.le⟩ ⟨hδc.le, le_rfl⟩ hδc.le
    have hc_pos : 0 < c := lt_trans hδ0 hδc
    have hgc : c * deriv (besselJReal ν) c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc_pos.le hc_mem.2
    linarith [mul_pos hδ0 hδ_pos]

/-- On `(0, ν]` for `0 < ν`, `besselJReal ν` is strictly positive. -/
theorem besselJReal_pos_of_Ioc {ν : ℝ} (hν : 0 < ν) {x : ℝ} (hx : x ∈ Ioc 0 ν) :
    0 < besselJReal ν x := by
  have hmono : StrictMonoOn (besselJReal ν) (Icc 0 ν) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 ν)
      ((continuousOn_besselJReal_Ici hν.le).mono fun _ ht => ht.1) ?_
    rw [interior_Icc]
    intro y hy
    exact deriv_besselJReal_pos_of_Ioc hν ⟨hy.1, hy.2.le⟩
  have h0 : besselJReal ν 0 = 0 := by simp [besselJReal_zero, hν.ne']
  calc
    0 = besselJReal ν 0 := h0.symm
    _ < besselJReal ν x := hmono ⟨le_rfl, hν.le⟩ ⟨hx.1.le, hx.2⟩ hx.1

/-! ### Sturm comparison and existence of the first positive zero -/

private lemma hasDerivAt_inv_two_sqrt {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => (2 * Real.sqrt t)⁻¹) (-(4 * x * Real.sqrt x)⁻¹) x := by
  have hsq : HasDerivAt (fun t => 2 * Real.sqrt t) (2 * (1 / (2 * Real.sqrt x))) x :=
    (Real.hasDerivAt_sqrt hx.ne').const_mul 2
  have hinv := hsq.inv (by positivity : 2 * Real.sqrt x ≠ 0)
  have hval : -(2 * (1 / (2 * Real.sqrt x))) / (2 * Real.sqrt x) ^ 2 =
      -(4 * x * Real.sqrt x)⁻¹ := by
    have hsqrt : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    have hsqx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
    field_simp [hsqrt]
    rw [hsqx]
    norm_num
  exact hinv.congr_deriv hval

private lemma hasDerivAt_sqrt_mul_besselJReal (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => Real.sqrt t * besselJReal ν t)
      ((2 * Real.sqrt x)⁻¹ * besselJReal ν x + Real.sqrt x * deriv (besselJReal ν) x) x := by
  have hsqrt := (Real.hasDerivAt_sqrt hx.ne').congr_deriv (one_div _)
  have hJ := (hasDerivAt_besselJReal (ν := ν) hx).differentiableAt.hasDerivAt
  exact hsqrt.fun_mul hJ

private lemma hasDerivAt_deriv_sqrt_mul_besselJReal (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (fun t => Real.sqrt t * besselJReal ν t))
      (-(1 - (ν ^ 2 - 1 / 4) / x ^ 2) * (Real.sqrt x * besselJReal ν x)) x := by
  let g : ℝ → ℝ := fun t => (2 * Real.sqrt t)⁻¹ * besselJReal ν t +
    Real.sqrt t * deriv (besselJReal ν) t
  have hJ := (hasDerivAt_besselJReal (ν := ν) hx).differentiableAt.hasDerivAt
  have hdJ := (hasDerivAt_deriv_besselJReal (ν := ν) hx).differentiableAt.hasDerivAt
  have hsqrt := (Real.hasDerivAt_sqrt hx.ne').congr_deriv (one_div _)
  have hg1 := (hasDerivAt_inv_two_sqrt hx).fun_mul hJ
  have hg2 := hsqrt.fun_mul hdJ
  have hg := hg1.fun_add hg2
  have hev : deriv (fun t => Real.sqrt t * besselJReal ν t) =ᶠ[𝓝 x] g := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    exact (hasDerivAt_sqrt_mul_besselJReal ν ht).deriv
  have hode := besselODE ν hx
  have hode' : deriv (deriv (besselJReal ν)) x =
      -(x * deriv (besselJReal ν) x + (x ^ 2 - ν ^ 2) * besselJReal ν x) / x ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hx.ne')]
    linear_combination hode
  have hval : (-(4 * x * Real.sqrt x)⁻¹ * besselJReal ν x +
      (2 * Real.sqrt x)⁻¹ * deriv (besselJReal ν) x) +
      ((2 * Real.sqrt x)⁻¹ * deriv (besselJReal ν) x +
      Real.sqrt x * deriv (deriv (besselJReal ν)) x) =
      -(1 - (ν ^ 2 - 1 / 4) / x ^ 2) * (Real.sqrt x * besselJReal ν x) := by
    have hsqrt_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    rw [hode']
    field_simp [hsqrt_ne, hx.ne']
    rw [show Real.sqrt x ^ 2 = x from Real.sq_sqrt hx.le]
    ring
  exact (hg.congr_of_eventuallyEq hev).congr_deriv hval

private lemma deriv_sturm_wronskian_nonpos {ν X x : ℝ} (hν : 0 ≤ ν) (hX : X = 2 * ν + 1)
    (hx1 : X ≤ x) (hx2 : x ≤ X + 2 * Real.pi) (hJ : 0 < besselJReal ν x) :
    0 ≥ deriv (fun t =>
      deriv (fun s => Real.sqrt s * besselJReal ν s) t * Real.sin ((t - X) / 2) -
        (Real.sqrt t * besselJReal ν t) * ((1 / 2 : ℝ) * Real.cos ((t - X) / 2))) x := by
  have hx0 : 0 < x := by linarith
  let u : ℝ → ℝ := fun t => Real.sqrt t * besselJReal ν t
  have hu1 : HasDerivAt u (deriv u x) x :=
    (hasDerivAt_sqrt_mul_besselJReal ν hx0).differentiableAt.hasDerivAt
  have hu2 := hasDerivAt_deriv_sqrt_mul_besselJReal ν hx0
  have hlin : HasDerivAt (fun t => (t - X) / 2) (1 / 2 : ℝ) x := by
    simpa using ((hasDerivAt_id x).sub_const X).div_const 2
  have hv1 : HasDerivAt (fun t => Real.sin ((t - X) / 2)) ((1 / 2 : ℝ) * Real.cos ((x - X) / 2))
      x := hlin.sin.congr_deriv (by ring)
  have hv2 : HasDerivAt (fun t => (1 / 2 : ℝ) * Real.cos ((t - X) / 2))
      (-(1 / 4 : ℝ) * Real.sin ((x - X) / 2)) x :=
    ((hasDerivAt_const x (1 / 2 : ℝ)).fun_mul hlin.cos).congr_deriv (by simp; ring)
  have hW := (hu2.fun_mul hv1).fun_sub (hu1.fun_mul hv2)
  rw [hW.deriv]
  have hval : -(1 - (ν ^ 2 - 1 / 4) / x ^ 2) * (Real.sqrt x * besselJReal ν x) *
        Real.sin ((x - X) / 2) +
        deriv u x * ((1 / 2 : ℝ) * Real.cos ((x - X) / 2)) -
        (deriv u x * ((1 / 2 : ℝ) * Real.cos ((x - X) / 2)) +
        u x * (-(1 / 4 : ℝ) * Real.sin ((x - X) / 2))) =
      -((3 / 4 * x ^ 2 - ν ^ 2 + 1 / 4) / x ^ 2 *
        (Real.sqrt x * besselJReal ν x) * Real.sin ((x - X) / 2)) := by
    field_simp [hx0.ne']
    ring
  rw [hval]
  have hnum : 0 ≤ 3 / 4 * x ^ 2 - ν ^ 2 + 1 / 4 := by
    have : 2 * ν ≤ x := by linarith
    nlinarith
  have hsin : 0 ≤ Real.sin ((x - X) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hu_pos : 0 ≤ Real.sqrt x * besselJReal ν x := mul_nonneg (Real.sqrt_nonneg x) hJ.le
  exact neg_nonpos.mpr (mul_nonneg (mul_nonneg (div_nonneg hnum (sq_nonneg x)) hu_pos) hsin)

private lemma antitoneOn_sturm_wronskian {ν : ℝ} (hν : 0 ≤ ν)
    (hpos : ∀ x ∈ Icc (2 * ν + 1) (2 * ν + 1 + 2 * Real.pi), 0 < besselJReal ν x) :
    let X : ℝ := 2 * ν + 1
    AntitoneOn (fun t =>
      deriv (fun s => Real.sqrt s * besselJReal ν s) t * Real.sin ((t - X) / 2) -
        (Real.sqrt t * besselJReal ν t) * ((1 / 2 : ℝ) * Real.cos ((t - X) / 2)))
      (Icc X (X + 2 * Real.pi)) := by
  intro X
  have hX0 : 0 < X := by linarith
  have hcont : ContinuousOn (fun t =>
      deriv (fun s => Real.sqrt s * besselJReal ν s) t * Real.sin ((t - X) / 2) -
        (Real.sqrt t * besselJReal ν t) * ((1 / 2 : ℝ) * Real.cos ((t - X) / 2)))
      (Icc X (X + 2 * Real.pi)) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hX0 ht.1
    have hu1 := (hasDerivAt_sqrt_mul_besselJReal ν ht0).continuousAt
    have hu2 := (hasDerivAt_deriv_sqrt_mul_besselJReal ν ht0).continuousAt
    have hv1 : ContinuousAt (fun s => Real.sin ((s - X) / 2)) t := by fun_prop
    have hv2 : ContinuousAt (fun s => (1 / 2 : ℝ) * Real.cos ((s - X) / 2)) t := by fun_prop
    exact ((hu2.mul hv1).sub (hu1.mul hv2)).continuousWithinAt
  refine antitoneOn_of_deriv_nonpos (convex_Icc X (X + 2 * Real.pi)) hcont ?_ ?_
  · rw [interior_Icc]
    intro t ht
    have ht0 : 0 < t := lt_trans hX0 ht.1
    have hu1 := (hasDerivAt_sqrt_mul_besselJReal ν ht0).differentiableAt
    have hu2 := (hasDerivAt_deriv_sqrt_mul_besselJReal ν ht0).differentiableAt
    have hv1 : DifferentiableAt ℝ (fun s => Real.sin ((s - X) / 2)) t := by fun_prop
    have hv2 : DifferentiableAt ℝ (fun s => (1 / 2 : ℝ) * Real.cos ((s - X) / 2)) t := by fun_prop
    exact ((hu2.mul hv1).sub (hu1.mul hv2)).differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    exact deriv_sturm_wronskian_nonpos hν rfl ht.1.le ht.2.le (hpos t ⟨ht.1.le, ht.2.le⟩)

/-- Every `besselJReal ν` with `0 ≤ ν` has a positive zero. -/
theorem exists_besselJReal_zero_of_nonneg {ν : ℝ} (hν : 0 ≤ ν) :
    ∃ x > 0, besselJReal ν x = 0 := by
  let X : ℝ := 2 * ν + 1
  have hX1 : 1 ≤ X := by linarith
  have hnonpos : ∃ y ∈ Icc X (X + 2 * Real.pi), besselJReal ν y ≤ 0 := by
    by_contra! hpos
    have hant := antitoneOn_sturm_wronskian hν hpos
    have hX_mem : X ∈ Icc X (X + 2 * Real.pi) := ⟨le_rfl, by linarith [Real.pi_pos]⟩
    have hXp_mem : X + 2 * Real.pi ∈ Icc X (X + 2 * Real.pi) :=
      ⟨by linarith [Real.pi_pos], le_rfl⟩
    have hle := hant hX_mem hXp_mem (by linarith [Real.pi_pos])
    have hW1 : -(Real.sqrt X * besselJReal ν X * (1 / 2)) < 0 := by
      have hJX := hpos X hX_mem
      have hsq : 0 < Real.sqrt X := Real.sqrt_pos.mpr (by linarith)
      nlinarith
    have hW2 : 0 < Real.sqrt (X + 2 * Real.pi) * besselJReal ν (X + 2 * Real.pi) * (1 / 2) := by
      have hJY := hpos (X + 2 * Real.pi) hXp_mem
      have hsq : 0 < Real.sqrt (X + 2 * Real.pi) := Real.sqrt_pos.mpr (by linarith [Real.pi_pos])
      nlinarith
    simp only [X, sub_self, zero_div, Real.sin_zero, mul_zero, Real.cos_zero, mul_one, zero_sub,
      add_sub_cancel_left, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.sin_pi,
      Real.cos_pi, mul_neg, sub_neg_eq_add] at hle
    linarith
  obtain ⟨y, hy_mem, hy_le⟩ := hnonpos
  have hJ1 : 0 < besselJReal ν 1 := besselJReal_pos_of_Ioc_zero_one hν ⟨one_pos, le_rfl⟩
  have h1y : 1 ≤ y := hX1.trans hy_mem.1
  have h0 : (0 : ℝ) ∈ Icc (besselJReal ν y) (besselJReal ν 1) := ⟨hy_le, hJ1.le⟩
  obtain ⟨z, hz_mem, hz0⟩ := intermediate_value_Icc' h1y
    ((continuousOn_besselJReal_Ici hν).mono fun t ht => zero_le_one.trans ht.1) h0
  exact ⟨z, lt_of_lt_of_le one_pos hz_mem.1, hz0⟩

/-! ### First positive zeros and interlacing -/

/-- The first positive zero `j_{ν, 1}` of `besselJReal ν`. -/
@[expose] noncomputable def firstBesselZero (ν : ℝ) : ℝ :=
  sInf {x : ℝ | 0 < x ∧ besselJReal ν x = 0}

private lemma besselZeroSet_eq_inter_Ici {ν : ℝ} (hν : 0 ≤ ν) :
    {x : ℝ | 0 < x ∧ besselJReal ν x = 0} = Ici 1 ∩ besselJReal ν ⁻¹' {0} := by
  ext x
  refine ⟨fun ⟨hx0, hzx⟩ => ⟨?_, hzx⟩, fun ⟨hx1, hzx⟩ => ⟨lt_of_lt_of_le one_pos hx1, hzx⟩⟩
  by_contra hx_lt
  rw [mem_Ici, not_le] at hx_lt
  exact (besselJReal_pos_of_Ioc_zero_one hν ⟨hx0, hx_lt.le⟩).ne' hzx

/-- For `0 ≤ ν`, `1 < firstBesselZero ν` and `besselJReal ν (firstBesselZero ν) = 0`. -/
theorem firstBesselZero_spec {ν : ℝ} (hν : 0 ≤ ν) :
    1 < firstBesselZero ν ∧ besselJReal ν (firstBesselZero ν) = 0 := by
  let S : Set ℝ := {x : ℝ | 0 < x ∧ besselJReal ν x = 0}
  have hS_eq : S = Ici 1 ∩ besselJReal ν ⁻¹' {0} := besselZeroSet_eq_inter_Ici hν
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    exact ContinuousOn.preimage_isClosed_of_isClosed
      ((continuousOn_besselJReal_Ici hν).mono fun _ ht => zero_le_one.trans ht)
      isClosed_Ici isClosed_singleton
  have hS_ne : S.Nonempty := by
    obtain ⟨x, hx0, hzx⟩ := exists_besselJReal_zero_of_nonneg hν
    exact ⟨x, hx0, hzx⟩
  have hbdd : BddBelow S := ⟨0, fun _ hx => hx.1.le⟩
  have hmem : firstBesselZero ν ∈ S := hS_closed.csInf_mem hS_ne hbdd
  have hj1 : 1 ≤ firstBesselZero ν := (hS_eq ▸ hmem).1
  have hj_lt : 1 < firstBesselZero ν := lt_of_le_of_ne hj1 fun heq => by
    have h1 := besselJReal_pos_of_Ioc_zero_one hν ⟨one_pos, le_rfl⟩
    rw [heq, hmem.2] at h1
    exact lt_irrefl 0 h1
  exact ⟨hj_lt, hmem.2⟩

theorem firstBesselZero_gt_one {ν : ℝ} (hν : 0 ≤ ν) : 1 < firstBesselZero ν :=
  (firstBesselZero_spec hν).1

theorem firstBesselZero_pos {ν : ℝ} (hν : 0 ≤ ν) : 0 < firstBesselZero ν :=
  lt_trans one_pos (firstBesselZero_gt_one hν)

theorem besselJReal_firstBesselZero {ν : ℝ} (hν : 0 ≤ ν) :
    besselJReal ν (firstBesselZero ν) = 0 :=
  (firstBesselZero_spec hν).2

theorem firstBesselZero_le_of_zero {ν x : ℝ} (hx : 0 < x) (hz : besselJReal ν x = 0) :
    firstBesselZero ν ≤ x :=
  csInf_le ⟨0, fun _ hy => hy.1.le⟩ ⟨hx, hz⟩

/-- For `0 ≤ ν`, `besselJReal ν x > 0` on `(0, firstBesselZero ν)`. -/
theorem besselJReal_pos_of_Ioo_firstBesselZero {ν : ℝ} (hν : 0 ≤ ν)
    {x : ℝ} (hx : x ∈ Ioo 0 (firstBesselZero ν)) : 0 < besselJReal ν x := by
  by_contra! hnonpos
  let a : ℝ := min x 1
  have ha0 : 0 < a := lt_min hx.1 one_pos
  have ha1 : a ≤ 1 := min_le_right x 1
  have hax : a ≤ x := min_le_left x 1
  have hJa : 0 < besselJReal ν a := besselJReal_pos_of_Ioc_zero_one hν ⟨ha0, ha1⟩
  obtain ⟨z, hz_mem, hz0⟩ := intermediate_value_Icc' hax
    ((continuousOn_besselJReal_Ici hν).mono fun _ ht => ha0.le.trans ht.1) ⟨hnonpos, hJa.le⟩
  have hle := firstBesselZero_le_of_zero (lt_of_lt_of_le ha0 hz_mem.1) hz0
  linarith [hz_mem.2, hx.2]

/-- For `0 < ν`, `ν < firstBesselZero ν`. -/
theorem firstBesselZero_gt {ν : ℝ} (hν : 0 < ν) : ν < firstBesselZero ν := by
  by_contra! hle
  have hpos := besselJReal_pos_of_Ioc hν ⟨firstBesselZero_pos hν.le, hle⟩
  rw [besselJReal_firstBesselZero hν.le] at hpos
  exact lt_irrefl 0 hpos

/-- For `0 ≤ ν`, `deriv (besselJReal ν) (firstBesselZero ν) < 0`. -/
theorem deriv_besselJReal_firstBesselZero_neg {ν : ℝ} (hν : 0 ≤ ν) :
    deriv (besselJReal ν) (firstBesselZero ν) < 0 := by
  let j : ℝ := firstBesselZero ν
  have hj0 : 0 < j := firstBesselZero_pos hν
  have hslope := (hasDerivAt_iff_tendsto_slope_left_right.mp
    ((hasDerivAt_besselJReal (ν := ν) hj0).differentiableAt.hasDerivAt)).1
  have hev : ∀ᶠ t in 𝓝[<] j, slope (besselJReal ν) j t ≤ 0 := by
    have hmem : Ioo 0 j ∈ 𝓝[<] j :=
      mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi, hj0, fun t ⟨ht0, htj⟩ => ⟨ht0, htj⟩⟩
    filter_upwards [hmem] with t ht
    rw [slope_def_field, besselJReal_firstBesselZero hν, sub_zero]
    have hJt : 0 < besselJReal ν t := besselJReal_pos_of_Ioo_firstBesselZero hν ht
    exact (div_neg_of_pos_of_neg hJt (sub_neg.mpr ht.2)).le
  have hle : deriv (besselJReal ν) j ≤ 0 := le_of_tendsto hslope hev
  have hW := besselJReal_sq_add_deriv_sq_pos hν hj0
  rw [besselJReal_firstBesselZero hν, zero_pow two_ne_zero, zero_add] at hW
  exact lt_of_le_of_ne hle fun heq => by rw [heq, zero_pow two_ne_zero] at hW; exact lt_irrefl 0 hW

/-- The first positive zero `j'_{ν, 1}` of `deriv (besselJReal ν)`. -/
@[expose] noncomputable def firstBesselDerivZero (ν : ℝ) : ℝ :=
  sInf {x : ℝ | 0 < x ∧ deriv (besselJReal ν) x = 0}

/-- For `0 < ν`, `ν < firstBesselDerivZero ν < firstBesselZero ν` and
`deriv (besselJReal ν) (firstBesselDerivZero ν) = 0`. -/
theorem firstBesselDerivZero_spec {ν : ℝ} (hν : 0 < ν) :
    ν < firstBesselDerivZero ν ∧
      firstBesselDerivZero ν < firstBesselZero ν ∧
      deriv (besselJReal ν) (firstBesselDerivZero ν) = 0 := by
  let S : Set ℝ := {x : ℝ | 0 < x ∧ deriv (besselJReal ν) x = 0}
  have hS_eq : S = Ici ν ∩ (deriv (besselJReal ν)) ⁻¹' {0} := by
    ext x
    refine ⟨fun ⟨hx0, hzx⟩ => ⟨?_, hzx⟩, fun ⟨hxν, hzx⟩ => ⟨lt_of_lt_of_le hν hxν, hzx⟩⟩
    by_contra hx_lt
    rw [mem_Ici, not_le] at hx_lt
    exact (deriv_besselJReal_pos_of_Ioc hν ⟨hx0, hx_lt.le⟩).ne' hzx
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    exact ContinuousOn.preimage_isClosed_of_isClosed
      ((continuousOn_deriv_besselJReal_Ioi ν).mono fun y hy => lt_of_lt_of_le hν hy)
      isClosed_Ici isClosed_singleton
  have hνj : ν < firstBesselZero ν := firstBesselZero_gt hν
  have hd_pos : 0 < deriv (besselJReal ν) ν := deriv_besselJReal_pos_of_Ioc hν ⟨hν, le_rfl⟩
  have hd_neg : deriv (besselJReal ν) (firstBesselZero ν) < 0 :=
    deriv_besselJReal_firstBesselZero_neg hν.le
  obtain ⟨z, hz_mem, hz0⟩ := intermediate_value_Icc' hνj.le
    ((continuousOn_deriv_besselJReal_Ioi ν).mono fun y hy => lt_of_lt_of_le hν hy.1)
    ⟨hd_neg.le, hd_pos.le⟩
  have hS_ne : S.Nonempty := ⟨z, lt_of_lt_of_le hν hz_mem.1, hz0⟩
  have hmem : firstBesselDerivZero ν ∈ S := hS_closed.csInf_mem hS_ne ⟨0, fun _ hy => hy.1.le⟩
  have hlt_ν : ν < firstBesselDerivZero ν := lt_of_le_of_ne (hS_eq ▸ hmem).1 fun heq => by
    have h0 : deriv (besselJReal ν) ν = deriv (besselJReal ν) (firstBesselDerivZero ν) :=
      congrArg (deriv (besselJReal ν)) heq
    rw [h0, hmem.2] at hd_pos
    exact lt_irrefl 0 hd_pos
  have hlt_j : firstBesselDerivZero ν < firstBesselZero ν := by
    have hle : firstBesselDerivZero ν ≤ z :=
      csInf_le ⟨0, fun _ hy => hy.1.le⟩ ⟨lt_of_lt_of_le hν hz_mem.1, hz0⟩
    refine lt_of_le_of_ne (hle.trans hz_mem.2) fun heq => by
      rw [← heq, hmem.2] at hd_neg
      exact lt_irrefl 0 hd_neg
  exact ⟨hlt_ν, hlt_j, hmem.2⟩

theorem firstBesselDerivZero_gt {ν : ℝ} (hν : 0 < ν) : ν < firstBesselDerivZero ν :=
  (firstBesselDerivZero_spec hν).1

theorem firstBesselDerivZero_lt_firstBesselZero {ν : ℝ} (hν : 0 < ν) :
    firstBesselDerivZero ν < firstBesselZero ν :=
  (firstBesselDerivZero_spec hν).2.1

theorem deriv_besselJReal_firstBesselDerivZero {ν : ℝ} (hν : 0 < ν) :
    deriv (besselJReal ν) (firstBesselDerivZero ν) = 0 :=
  (firstBesselDerivZero_spec hν).2.2

/-- For `0 < ν`, `deriv (besselJReal ν) x > 0` on `(0, firstBesselDerivZero ν)`. -/
theorem deriv_besselJReal_pos_of_Ioo_firstBesselDerivZero {ν : ℝ} (hν : 0 < ν)
    {x : ℝ} (hx : x ∈ Ioo 0 (firstBesselDerivZero ν)) : 0 < deriv (besselJReal ν) x := by
  by_cases hle : x ≤ ν
  · exact deriv_besselJReal_pos_of_Ioc hν ⟨hx.1, hle⟩
  · by_contra! hnonpos
    have hνx : ν < x := lt_of_not_ge hle
    have hνpos : 0 < deriv (besselJReal ν) ν := deriv_besselJReal_pos_of_Ioc hν ⟨hν, le_rfl⟩
    obtain ⟨z, hz_mem, hz0⟩ := intermediate_value_Icc' hνx.le
      ((continuousOn_deriv_besselJReal_Ioi ν).mono fun y hy => lt_of_lt_of_le hν hy.1)
      ⟨hnonpos, hνpos.le⟩
    have hle_sInf : firstBesselDerivZero ν ≤ z :=
      csInf_le ⟨0, fun _ hy => hy.1.le⟩ ⟨lt_of_lt_of_le hν hz_mem.1, hz0⟩
    linarith [hz_mem.2, hx.2]

/-- For `0 < ν`, `besselJReal ν` is strictly increasing on `[0, firstBesselDerivZero ν]`. -/
theorem strictMonoOn_besselJReal_firstBesselDerivZero {ν : ℝ} (hν : 0 < ν) :
    StrictMonoOn (besselJReal ν) (Icc 0 (firstBesselDerivZero ν)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (firstBesselDerivZero ν))
    ((continuousOn_besselJReal_Ici hν.le).mono fun _ ht => ht.1) ?_
  rw [interior_Icc]
  intro x hx
  exact deriv_besselJReal_pos_of_Ioo_firstBesselDerivZero hν hx

/-- `j'_{0, 1} = j_{1, 1}` because `J_0'(x) = -J_1(x)`. -/
theorem firstBesselDerivZero_zero_eq : firstBesselDerivZero 0 = firstBesselZero 1 := by
  unfold firstBesselDerivZero firstBesselZero
  congr 1
  ext x
  simp [deriv_besselJReal_zero]

/-- **Zero interlacing**: `j_{ν, 1} < j_{ν + 1, 1}` for all `0 ≤ ν`. -/
theorem firstBesselZero_lt_succ {ν : ℝ} (hν : 0 ≤ ν) :
    firstBesselZero ν < firstBesselZero (ν + 1) := by
  let b : ℝ := firstBesselZero (ν + 1)
  have hb_pos : 0 < b := firstBesselZero_pos (by linarith)
  let f : ℝ → ℝ := fun t => t ^ (ν + 1) * besselJReal (ν + 1) t
  have hf_cont : ContinuousOn f (Icc 0 b) :=
    ((Real.continuous_rpow_const (by positivity : 0 ≤ ν + 1)).continuousOn).mul
      ((continuousOn_besselJReal_Ici (by linarith)).mono fun _ ht => ht.1)
  have hf0 : f 0 = 0 := by simp [f, Real.zero_rpow (by positivity : ν + 1 ≠ 0)]
  have hfb : f b = 0 := by
    simp only [f, b, besselJReal_firstBesselZero (by linarith : 0 ≤ ν + 1), mul_zero]
  have hf_deriv : ∀ t ∈ Ioo 0 b, HasDerivAt f (t ^ (ν + 1) * besselJReal ν t) t := by
    intro t ht
    simpa [f, add_sub_cancel_right] using hasDerivAt_rpow_mul_besselJReal (ν + 1) ht.1
  obtain ⟨c, hc_mem, hc0⟩ := exists_hasDerivAt_eq_zero hb_pos hf_cont (hf0.trans hfb.symm) hf_deriv
  have hc_pow : c ^ (ν + 1) ≠ 0 := (Real.rpow_pos_of_pos hc_mem.1 (ν + 1)).ne'
  have hJc : besselJReal ν c = 0 := (mul_eq_zero.mp hc0).resolve_left hc_pow
  exact lt_of_le_of_lt (firstBesselZero_le_of_zero hc_mem.1 hJc) hc_mem.2

/-! ### Explicit rational enclosures for `j_{0, 1}`, `j_{1, 1}`, and `j'_{1, 1}` -/

private lemma besselJReal_two_pos_of_Ioc {x : ℝ} (hx : x ∈ Ioc 0 (383 / 100)) :
    0 < besselJReal 2 x := by
  let u : ℝ := (x / 2) ^ 2
  have hu0 : 0 < u := sq_pos_of_pos (by linarith [hx.1])
  have hu_le : u ≤ (383 / 200 : ℝ) ^ 2 := by
    have : x / 2 ≤ 383 / 200 := by linarith [hx.2]
    exact sq_le_sq' (by linarith [hx.1]) this
  have hu_lt : u < 37 / 10 := lt_of_le_of_lt hu_le (by norm_num)
  have hcond : (x / 2) ^ 2 ≤ ((2 * 2 : ℕ) + 1 : ℝ) * ((2 : ℝ) + 1 + (2 * 2 : ℕ)) := by
    dsimp only [u] at hu_lt
    push_cast
    linarith [hu_lt]
  have hlo := besselJReal_ge_sum_range_even (by norm_num : (0 : ℝ) ≤ 2) hx.1.le 2 hcond 0
  rw [Nat.mul_zero, add_zero, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero] at hlo
  have hsum_val : (((0 + (-1) ^ 0 * besselTerm 2 x 0 + (-1) ^ 1 * besselTerm 2 x 1) +
      (-1) ^ 2 * besselTerm 2 x 2) + (-1) ^ 3 * besselTerm 2 x 3) =
      1 / 6 + (u - 4) ^ 2 / 48 - u ^ 3 / 720 := by
    simp only [besselTerm_two, Nat.factorial]
    dsimp only [u]
    ring
  have hpoly : 0 < 1 / 6 + (u - 4) ^ 2 / 48 - u ^ 3 / 720 := by
    have hu3 : u ^ 3 ≤ (37 / 10 : ℝ) ^ 3 := pow_le_pow_left₀ hu0.le hu_lt.le 3
    have hnum : (0 : ℝ) < 1 / 6 - (37 / 10 : ℝ) ^ 3 / 720 := by norm_num
    linarith [sq_nonneg (u - 4)]
  have hpos_pow : 0 < (x / 2) ^ (2 : ℝ) := Real.rpow_pos_of_pos (by linarith [hx.1]) 2
  rw [hsum_val] at hlo
  exact lt_of_lt_of_le (mul_pos hpos_pow hpoly) hlo

private lemma besselJReal_nat_gt_of_sum_even {ν : ℝ} (k : ℕ) (hk : ν = k) (x : ℝ)
    (hx : 0 ≤ x) (m : ℕ)
    (hm : (x / 2) ^ 2 ≤ ((2 * m : ℕ) + 1 : ℝ) * ((k : ℝ) + 1 + (2 * m : ℕ))) {c : ℝ}
    (hc : c < (x / 2) ^ k * ∑ i ∈ Finset.range (2 * m),
      (-1) ^ i * (((x / 2) ^ 2) ^ i / ((i ! : ℝ) * ((k + i)! : ℝ)))) :
    c < besselJReal ν x := by
  subst hk
  have hlo := besselJReal_ge_sum_range_even (Nat.cast_nonneg k) hx m hm 0
  simp only [Nat.mul_zero, add_zero, besselTerm_nat, Real.rpow_natCast] at hlo
  exact lt_of_lt_of_le hc hlo

private lemma besselJReal_nat_lt_of_sum_odd {ν : ℝ} (k : ℕ) (hk : ν = k) (x : ℝ)
    (hx : 0 ≤ x) (m : ℕ)
    (hm : (x / 2) ^ 2 ≤ ((2 * m : ℕ) + 1 : ℝ) * ((k : ℝ) + 1 + (2 * m : ℕ))) {c : ℝ}
    (hc : (x / 2) ^ k * ∑ i ∈ Finset.range (2 * m + 1),
      (-1) ^ i * (((x / 2) ^ 2) ^ i / ((i ! : ℝ) * ((k + i)! : ℝ))) < c) :
    besselJReal ν x < c := by
  subst hk
  have hhi := besselJReal_le_sum_range_odd (Nat.cast_nonneg k) hx m hm 0
  simp only [Nat.mul_zero, zero_add, besselTerm_nat, Real.rpow_natCast] at hhi
  exact lt_of_le_of_lt hhi hc

private lemma besselJReal_zero_at_240_pos : 0 < besselJReal 0 (240 / 100) := by
  refine besselJReal_nat_gt_of_sum_even 0 (by norm_num) (240 / 100) (by norm_num) 3 (by norm_num) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

private lemma besselJReal_zero_at_241_neg : besselJReal 0 (241 / 100) < 0 := by
  refine besselJReal_nat_lt_of_sum_odd 0 (by norm_num) (241 / 100) (by norm_num) 2 (by norm_num) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

private lemma besselJReal_one_at_383_pos : 0 < besselJReal 1 (383 / 100) := by
  refine besselJReal_nat_gt_of_sum_even 1 (by norm_num) (383 / 100) (by norm_num) 4 (by norm_num) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

private lemma besselJReal_one_at_384_neg : besselJReal 1 (384 / 100) < 0 := by
  refine besselJReal_nat_lt_of_sum_odd 1 (by norm_num) (384 / 100) (by norm_num) 3 (by norm_num) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

private lemma besselJReal_one_pos_of_Ioc_383 {x : ℝ} (hx : x ∈ Ioc 0 (383 / 100)) :
    0 < besselJReal 1 x := by
  have hant : AntitoneOn (fun t : ℝ => t ^ (-1 : ℝ) * besselJReal 1 t) (Ioc 0 (383 / 100)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 (383 / 100)) ?_ ?_ ?_
    · exact fun t ht =>
        (hasDerivAt_rpow_neg_mul_besselJReal 1 ht.1).continuousAt.continuousWithinAt
    · rw [interior_Ioc]
      exact fun t ht =>
        (hasDerivAt_rpow_neg_mul_besselJReal 1 ht.1).differentiableAt.differentiableWithinAt
    · rw [interior_Ioc]
      intro t ht
      rw [(hasDerivAt_rpow_neg_mul_besselJReal 1 ht.1).deriv, show (1 : ℝ) + 1 = 2 by norm_num]
      have ht_pos : 0 < t ^ (-1 : ℝ) := Real.rpow_pos_of_pos ht.1 (-1)
      have hJ2 : 0 < besselJReal 2 t := besselJReal_two_pos_of_Ioc ⟨ht.1, ht.2.le⟩
      nlinarith
  have hle := hant hx ⟨by norm_num, le_rfl⟩ hx.2
  have h383 : 0 < (383 / 100 : ℝ) ^ (-1 : ℝ) * besselJReal 1 (383 / 100) :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) (-1)) besselJReal_one_at_383_pos
  have hx_pow : 0 < x ^ (-1 : ℝ) := Real.rpow_pos_of_pos hx.1 (-1)
  exact (mul_pos_iff_of_pos_left hx_pow).mp (lt_of_lt_of_le h383 hle)

private lemma firstBesselZero_lt_of_sign_change {ν a b : ℝ} (hν : 0 ≤ ν) (ha0 : 0 < a) (hab : a ≤ b)
    (hJa : 0 < besselJReal ν a) (hJb : besselJReal ν b < 0) : firstBesselZero ν < b := by
  obtain ⟨z, hz_mem, hz0⟩ := intermediate_value_Icc' hab
    ((continuousOn_besselJReal_Ici hν).mono fun _ ht => (lt_of_lt_of_le ha0 ht.1).le)
    ⟨hJb.le, hJa.le⟩
  have hle := firstBesselZero_le_of_zero (lt_of_lt_of_le ha0 hz_mem.1) hz0
  refine lt_of_le_of_ne (hle.trans hz_mem.2) fun _ => ?_
  have hz_eq : z = b := by linarith [hz_mem.2]
  rw [hz_eq] at hz0
  linarith

/-- `383 / 100 < firstBesselZero 1`. -/
theorem firstBesselZero_one_gt : (383 / 100 : ℝ) < firstBesselZero 1 := by
  by_contra! hle
  have hpos := besselJReal_one_pos_of_Ioc_383 ⟨firstBesselZero_pos zero_le_one, hle⟩
  rw [besselJReal_firstBesselZero zero_le_one] at hpos
  exact lt_irrefl 0 hpos

/-- `firstBesselZero 1 < 384 / 100`. -/
theorem firstBesselZero_one_lt : firstBesselZero 1 < 384 / 100 :=
  firstBesselZero_lt_of_sign_change zero_le_one (by norm_num) (by norm_num)
    besselJReal_one_at_383_pos besselJReal_one_at_384_neg

/-- `240 / 100 < firstBesselZero 0`. -/
theorem firstBesselZero_zero_gt : (240 / 100 : ℝ) < firstBesselZero 0 := by
  have hant : AntitoneOn (besselJReal 0) (Icc 0 (240 / 100)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (240 / 100))
      ((continuousOn_besselJReal_Ici le_rfl).mono fun _ ht => ht.1) ?_ ?_
    · rw [interior_Icc]
      exact fun t ht => (differentiableAt_besselJReal ht.1).differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [deriv_besselJReal_zero]
      exact neg_nonpos.mpr (besselJReal_one_pos_of_Ioc_383 ⟨ht.1, by linarith [ht.2]⟩).le
  have hpos : ∀ x ∈ Ioc 0 (240 / 100), 0 < besselJReal 0 x := fun x hx =>
    lt_of_lt_of_le besselJReal_zero_at_240_pos (hant ⟨hx.1.le, hx.2⟩ ⟨by norm_num, le_rfl⟩ hx.2)
  by_contra! hle
  have h0 := hpos (firstBesselZero 0) ⟨firstBesselZero_pos le_rfl, hle⟩
  rw [besselJReal_firstBesselZero le_rfl] at h0
  exact lt_irrefl 0 h0

/-- `firstBesselZero 0 < 241 / 100`. -/
theorem firstBesselZero_zero_lt : firstBesselZero 0 < 241 / 100 :=
  firstBesselZero_lt_of_sign_change le_rfl (by norm_num) (by norm_num)
    besselJReal_zero_at_240_pos besselJReal_zero_at_241_neg

private lemma deriv_besselJReal_one_at_184_pos : 0 < deriv (besselJReal 1) (184 / 100) := by
  have h0_val : (316 / 1000 : ℝ) < besselJReal 0 (184 / 100) := by
    refine besselJReal_nat_gt_of_sum_even 0 (by norm_num) (184 / 100) (by norm_num) 3
      (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h2_val : besselJReal 2 (184 / 100) < (316 / 1000 : ℝ) := by
    refine besselJReal_nat_lt_of_sum_odd 2 (by norm_num) (184 / 100) (by norm_num) 2
      (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [(hasDerivAt_besselJReal (ν := 1) (by norm_num : (0 : ℝ) < 184 / 100)).deriv,
    show (1 : ℝ) - 1 = 0 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num]
  linarith

private lemma deriv_besselJReal_one_at_185_neg : deriv (besselJReal 1) (185 / 100) < 0 := by
  have h0_val : besselJReal 0 (185 / 100) < (315 / 1000 : ℝ) := by
    refine besselJReal_nat_lt_of_sum_odd 0 (by norm_num) (185 / 100) (by norm_num) 2
      (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h2_val : (315 / 1000 : ℝ) < besselJReal 2 (185 / 100) := by
    refine besselJReal_nat_gt_of_sum_even 2 (by norm_num) (185 / 100) (by norm_num) 2
      (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [(hasDerivAt_besselJReal (ν := 1) (by norm_num : (0 : ℝ) < 185 / 100)).deriv,
    show (1 : ℝ) - 1 = 0 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num]
  linarith

/-- `184 / 100 < firstBesselDerivZero 1`. -/
theorem firstBesselDerivZero_one_gt : (184 / 100 : ℝ) < firstBesselDerivZero 1 := by
  have hant : AntitoneOn (fun y : ℝ => y * deriv (besselJReal 1) y) (Icc 1 (184 / 100)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 1 (184 / 100)) ?_ ?_ ?_
    · exact continuousOn_id.mul
        ((continuousOn_deriv_besselJReal_Ioi 1).mono fun y hy => lt_of_lt_of_le one_pos hy.1)
    · rw [interior_Icc]
      exact fun y hy => (hasDerivAt_mul_deriv_besselJReal
        (lt_trans one_pos hy.1)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro y hy
      rw [(hasDerivAt_mul_deriv_besselJReal (lt_trans one_pos hy.1)).deriv]
      have hy0 : 0 < y := lt_trans one_pos hy.1
      have hJ1 : 0 < besselJReal 1 y :=
        besselJReal_one_pos_of_Ioc_383 ⟨hy0, by linarith [hy.2]⟩
      have hnum : (1 : ℝ) ^ 2 - y ^ 2 ≤ 0 := by nlinarith [hy.1]
      exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hnum hy0.le) hJ1.le
  have hpos_all : ∀ x ∈ Ioc 0 (184 / 100), 0 < deriv (besselJReal 1) x := by
    intro x hx
    by_cases hx1 : x ≤ 1
    · exact deriv_besselJReal_pos_of_Ioc one_pos ⟨hx.1, hx1⟩
    · have hx1_le : 1 ≤ x := (lt_of_not_ge hx1).le
      have hle := hant ⟨hx1_le, hx.2⟩ ⟨by norm_num, le_rfl⟩ hx.2
      have h184 : 0 < (184 / 100 : ℝ) * deriv (besselJReal 1) (184 / 100) :=
        mul_pos (by norm_num) deriv_besselJReal_one_at_184_pos
      exact (mul_pos_iff_of_pos_left hx.1).mp (lt_of_lt_of_le h184 hle)
  by_contra! hle
  have hpos := hpos_all (firstBesselDerivZero 1)
    ⟨lt_trans one_pos (firstBesselDerivZero_gt one_pos), hle⟩
  rw [deriv_besselJReal_firstBesselDerivZero one_pos] at hpos
  exact lt_irrefl 0 hpos

/-- `firstBesselDerivZero 1 < 185 / 100`. -/
theorem firstBesselDerivZero_one_lt : firstBesselDerivZero 1 < 185 / 100 := by
  obtain ⟨z, hz_mem, hz0⟩ := intermediate_value_Icc' (by norm_num : (184 / 100 : ℝ) ≤ 185 / 100)
    ((continuousOn_deriv_besselJReal_Ioi 1).mono fun _ ht =>
      lt_of_lt_of_le (by norm_num : (0 : ℝ) < 184 / 100) ht.1)
    ⟨deriv_besselJReal_one_at_185_neg.le, deriv_besselJReal_one_at_184_pos.le⟩
  have hle : firstBesselDerivZero 1 ≤ z := csInf_le ⟨0, fun _ hy => hy.1.le⟩
    ⟨lt_of_lt_of_le (by norm_num : (0 : ℝ) < 184 / 100) hz_mem.1, hz0⟩
  refine lt_of_le_of_ne (hle.trans hz_mem.2) fun heq => ?_
  have hz_eq : z = 185 / 100 := by linarith [hz_mem.2]
  rw [hz_eq] at hz0
  linarith [deriv_besselJReal_one_at_185_neg]

/-! ### Sanity examples -/

private example : besselJReal 0 0 = 1 := by simp [besselJReal_zero]

private example (x : ℝ) : deriv (besselJReal 0) x = -besselJReal 1 x :=
  deriv_besselJReal_zero x

private example : firstBesselZero 0 ∈ Ioo (240 / 100 : ℝ) (241 / 100) :=
  ⟨firstBesselZero_zero_gt, firstBesselZero_zero_lt⟩

private example : firstBesselDerivZero 1 < firstBesselZero 1 ∧
    firstBesselZero 1 < firstBesselZero 2 := by
  refine ⟨firstBesselDerivZero_lt_firstBesselZero one_pos, ?_⟩
  simpa [one_add_one_eq_two] using firstBesselZero_lt_succ zero_le_one

end Cslib.ForMathlib.Bessel
