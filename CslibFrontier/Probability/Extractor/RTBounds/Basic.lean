/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.UnitInterval
import CslibFrontier.Foundations.BooleanAnalysis.KhintchineKahane
import CslibFrontier.Probability.BitString.Rademacher
import CslibFrontier.Probability.ChangeOfMeasure
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.Divergence.Pi
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformBridge
import CslibFrontier.Probability.Product.Estimator
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Supporting bounds for Radhakrishnan–Ta-Shma extractor and disperser lower bounds

This module provides the discrete probabilistic and combinatorial building blocks used in
`CslibFrontier.Probability.Extractor.RTBounds` to prove non-asymptotic lower bounds for dispersers
and seeded randomness extractors [RadhakrishnanTaShma2000]:

* Moments and cylinder probabilities of independent coin products (`sum_pi_coin_bitVal_mean`,
  `sum_pi_coin_bitVal_var`), built on `Cslib.Probability.PMF.sum_pi_mul_sum` and
  `Cslib.Probability.PMF.sum_pi_mul_prod`.
* KL change-of-measure lower bound (`kl_change_of_measure_lower`) via
  `Cslib.Probability.integral_le_toReal_klDiv_add_log_integral_exp`, and KL upper bound for
  coordinate-tilted fair coins (`kl_pi_coin_uniform`) via `Cslib.Probability.PMF.toReal_klDiv_pi`.
* Symmetrized Bernoulli Khintchine lower bound (`symmetrize_bernoulli_khintchine`) using
  `Cslib.BitString.expect_norm_sum_sq_le_two_mul_sq`, and the heavy/light Bernoulli square-root
  lower bound (`heavy_light_sqrt_lower`).
* Binomial ratio estimate (`choose_div_choose_le_exp`) and extractor degree/bias/deviation
  helpers (`extDeg`, `extProb`, `extBias`, `radTest`, `subsetDev`,
  `bernoulli_card_lt_half_mean_prob`, `sqrt_extDeg_le_two_mul_centered`).

## Main definitions

* `Cslib.Probability.RTBounds.extDeg`, `Cslib.Probability.RTBounds.extProb`,
  `Cslib.Probability.RTBounds.extBias`: seed multiplicity, conditional output probability, and
  uniformity bias of a seeded map.
* `Cslib.Probability.RTBounds.radTest`: signed Rademacher distinguisher test on `extBias`.
* `Cslib.Probability.RTBounds.subsetDev`: centered output count on a subset indicator.

## Main results

* `Cslib.Probability.RTBounds.kl_change_of_measure_lower`,
  `Cslib.Probability.RTBounds.kl_pi_coin_uniform`: change-of-measure and tilted-coin KL bounds.
* `Cslib.Probability.RTBounds.symmetrize_bernoulli_khintchine`,
  `Cslib.Probability.RTBounds.heavy_light_sqrt_lower`: Bernoulli deviation lower bounds.
* `Cslib.Probability.RTBounds.choose_div_choose_le_exp`: exponential bound on `C(M, t)` ratio.
* `Cslib.Probability.RTBounds.bernoulli_card_lt_half_mean_prob`,
  `Cslib.Probability.RTBounds.sqrt_extDeg_le_two_mul_centered`: subset-sampling Chebyshev tail and
  centered-degree `L²` comparison.

## References

* [J. Radhakrishnan, A. Ta-Shma, *Bounds for Dispersers, Extractors, and Depth-Two
  Superconcentrators*][RadhakrishnanTaShma2000]
-/

public section

namespace Cslib.Probability.RTBounds

open Cslib.BitString Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators

section ProductBernoulli

private lemma bitVal_real_nonneg (b : Bool) : (0 : ℝ) ≤ bitVal ℝ b := by
  cases b <;> simp only [bitVal_true, bitVal_false, le_refl, zero_le_one]

private lemma sum_pi_mul_mul_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → PMF Bool) (f : ι → Bool → ℝ) (i j : ι) (hij : i ≠ j) :
    ∑ x : ι → Bool, (PMF.pi p x).toReal * (f i (x i) * f j (x j)) =
      (∑ a : Bool, (p i a).toReal * f i a) * (∑ b : Bool, (p j b).toReal * f j b) := by
  let g : ι → Bool → ℝ := fun k b => if k = i then f i b else if k = j then f j b else 1
  have hprod_eq (x : ι → Bool) : ∏ k, g k (x k) = f i (x i) * f j (x j) := by
    rw [Finset.prod_eq_mul i j hij (fun k _ hk => by
      simp only [g, ite_eq_right hk.1, ite_eq_right hk.2])
      (fun h => absurd (Finset.mem_univ i) h) (fun h => absurd (Finset.mem_univ j) h)]
    simp only [g, ↓reduceIte, ite_eq_right hij.symm]
  have hfactor (k : ι) (hki : k ≠ i) (hkj : k ≠ j) : ∑ b : Bool, (p k b).toReal * g k b = 1 := by
    simp only [g, ite_eq_right hki, ite_eq_right hkj, mul_one, sum_toReal]
  calc ∑ x, (PMF.pi p x).toReal * (f i (x i) * f j (x j))
      = ∑ x, (PMF.pi p x).toReal * ∏ k, g k (x k) :=
        Finset.sum_congr rfl fun x _ => by rw [hprod_eq x]
    _ = ∏ k, ∑ b, (p k b).toReal * g k b := sum_pi_mul_prod p g
    _ = _ := by
        rw [Finset.prod_eq_mul i j hij (fun k _ hk => hfactor k hk.1 hk.2) (by simp) (by simp)]
        simp only [g, ↓reduceIte, ite_eq_right hij.symm]

/-- Variance of a sum of zero-mean coordinate functions under `PMF.pi p`. -/
lemma sum_pi_mul_sq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → PMF Bool) (f : ι → Bool → ℝ)
    (hf : ∀ i, ∑ b : Bool, (p i b).toReal * f i b = 0) :
    ∑ x : ι → Bool, (PMF.pi p x).toReal * (∑ i, f i (x i)) ^ 2 =
      ∑ i, ∑ b : Bool, (p i b).toReal * (f i b) ^ 2 := by
  have hexp (x : ι → Bool) : (PMF.pi p x).toReal * (∑ i, f i (x i)) ^ 2 =
      ∑ i, ∑ j, (PMF.pi p x).toReal * (f i (x i) * f j (x j)) := by
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
  have hterm (i j : ι) :
      ∑ x, (PMF.pi p x).toReal * (f i (x i) * f j (x j)) =
        if i = j then ∑ b : Bool, (p i b).toReal * (f i b) ^ 2 else 0 := by
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      simpa only [sq] using sum_pi_mul_eval p i (fun b => f i b * f i b)
    · rw [ite_eq_right hij, sum_pi_mul_mul_of_ne p f i j hij, hf i, zero_mul]
  calc ∑ x, (PMF.pi p x).toReal * (∑ i, f i (x i)) ^ 2
      = ∑ x, ∑ i, ∑ j, (PMF.pi p x).toReal * (f i (x i) * f j (x j)) :=
        Finset.sum_congr rfl fun x _ => hexp x
    _ = ∑ i, ∑ j, ∑ x, (PMF.pi p x).toReal * (f i (x i) * f j (x j)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i, ∑ j, if i = j then ∑ b : Bool, (p i b).toReal * (f i b) ^ 2 else 0 :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm i j
    _ = _ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Mean of a weighted sum of `bitVal` indicators under `PMF.pi fun _ => PMF.coin q`. -/
lemma sum_pi_coin_bitVal_mean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (w : ι → ℝ) :
    ∑ x : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
        (∑ i, w i * bitVal ℝ (x i)) =
      (q : ℝ) * ∑ i, w i := by
  rw [sum_pi_mul_sum (fun _ => PMF.coin q) (fun i b => w i * bitVal ℝ b), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  simp only [PMF.coin_apply_toReal, bitVal_true, bitVal_false, mul_one, mul_zero, add_zero,
    Bool.false_eq_true, ↓reduceIte]

/-- Variance of a weighted sum of `bitVal` indicators under `PMF.pi fun _ => PMF.coin q`. -/
lemma sum_pi_coin_bitVal_var {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (w : ι → ℝ) :
    ∑ x : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
        (∑ i, w i * (bitVal ℝ (x i) - (q : ℝ))) ^ 2 =
      (q : ℝ) * (1 - (q : ℝ)) * ∑ i, (w i) ^ 2 := by
  have hf (i : ι) : ∑ b : Bool, (PMF.coin q b).toReal * (w i * (bitVal ℝ b - (q : ℝ))) = 0 := by
    rw [Fintype.sum_bool]
    simp only [PMF.coin_apply_toReal, bitVal_true, bitVal_false, Bool.false_eq_true, ↓reduceIte]
    ring
  rw [sum_pi_mul_sq_sum (fun _ => PMF.coin q) (fun i b => w i * (bitVal ℝ b - (q : ℝ))) hf,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  simp only [PMF.coin_apply_toReal, bitVal_true, bitVal_false, Bool.false_eq_true, ↓reduceIte]
  ring

private lemma sum_pi_cylinder_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (A C : Finset ι)
    (hdisj : Disjoint A C) (x : ι → Bool) :
    ∏ i, (if i ∈ A then (if x i then (1 : ℝ) else 0)
      else if i ∈ C then (if x i then 0 else 1) else 1) =
      if (∀ i ∈ A, x i = true) ∧ (∀ i ∈ C, x i = false) then (1 : ℝ) else 0 := by
  by_cases h : (∀ i ∈ A, x i = true) ∧ (∀ i ∈ C, x i = false)
  · rw [ite_eq_left h]
    refine Finset.prod_eq_one fun i _ => ?_
    by_cases hiA : i ∈ A
    · simp only [hiA, ↓reduceIte, h.1 i hiA]
    · by_cases hiC : i ∈ C
      · simp only [hiA, hiC, ↓reduceIte, h.2 i hiC, Bool.false_eq_true]
      · simp only [hiA, hiC, ↓reduceIte]
  · rw [ite_eq_right h]
    rcases not_and_or.mp h with hA | hC
    · push Not at hA
      obtain ⟨i, hiA, hxi⟩ := hA
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (by simp only [hiA, ↓reduceIte, Bool.eq_false_iff.mpr hxi, Bool.false_eq_true])
    · push Not at hC
      obtain ⟨i, hiC, hxi⟩ := hC
      have hiA : i ∉ A := Finset.disjoint_right.mp hdisj hiC
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (by simp only [hiA, hiC, ↓reduceIte, hxi])

private lemma sum_pi_cylinder {ι : Type*} [Fintype ι] [DecidableEq ι] (q : unitInterval)
    (A C : Finset ι) (hdisj : Disjoint A C) :
    ∑ x : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
        (if (∀ i ∈ A, x i = true) ∧ (∀ i ∈ C, x i = false) then (1 : ℝ) else 0) =
      (q : ℝ) ^ A.card * (1 - q : ℝ) ^ C.card := by
  let g : ι → Bool → ℝ := fun i b =>
    if i ∈ A then (if b then 1 else 0) else if i ∈ C then (if b then 0 else 1) else 1
  have hfactor (i : ι) : ∑ b : Bool, (PMF.coin q b).toReal * g i b =
      if i ∈ A then (q : ℝ) else if i ∈ C then 1 - (q : ℝ) else 1 := by
    rw [Fintype.sum_bool]
    by_cases hiA : i ∈ A
    · simp only [g, hiA, ↓reduceIte, PMF.coin_apply_toReal, Bool.false_eq_true, mul_one, mul_zero,
        add_zero]
    · by_cases hiC : i ∈ C <;>
        simp only [g, hiA, hiC, ↓reduceIte, PMF.coin_apply_toReal, Bool.false_eq_true, mul_one,
          mul_zero, zero_add, add_sub_cancel]
  have hprod : ∑ x : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
        (if (∀ i ∈ A, x i = true) ∧ (∀ i ∈ C, x i = false) then (1 : ℝ) else 0) =
      ∏ i, (if i ∈ A then (q : ℝ) else if i ∈ C then 1 - (q : ℝ) else 1) := by
    have h1 : ∀ x : ι → Bool,
        ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
          (if (∀ i ∈ A, x i = true) ∧ (∀ i ∈ C, x i = false) then (1 : ℝ) else 0) =
        ((PMF.pi fun _ : ι => PMF.coin q) x).toReal * ∏ i, g i (x i) := fun x => by
      rw [sum_pi_cylinder_prod A C hdisj x]
    simp_rw [h1, sum_pi_mul_prod, hfactor]
  rw [hprod, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ A)]
  have h1 : ∏ x ∈ Finset.univ.filter (· ∈ A),
      (if x ∈ A then (q : ℝ) else if x ∈ C then 1 - (q : ℝ) else 1) = (q : ℝ) ^ A.card := by
    have hfilt : Finset.univ.filter (· ∈ A) = A := by ext; simp
    rw [hfilt, Finset.prod_congr rfl fun i hi => ite_eq_left hi, Finset.prod_const]
  have h2 : ∏ x ∈ Finset.univ.filter (fun i => ¬i ∈ A),
      (if x ∈ A then (q : ℝ) else if x ∈ C then 1 - (q : ℝ) else 1) =
        (1 - (q : ℝ)) ^ C.card := by
    have hcongr : ∀ x ∈ Finset.univ.filter (fun i => ¬i ∈ A),
        (if x ∈ A then (q : ℝ) else if x ∈ C then 1 - (q : ℝ) else 1) =
          if x ∈ C then 1 - (q : ℝ) else 1 := fun x hx =>
      ite_eq_right (Finset.mem_filter.mp hx).2
    rw [Finset.prod_congr rfl hcongr, Finset.prod_ite, Finset.prod_const_one, mul_one,
      Finset.prod_const]
    congr 2
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    exact fun hxC => Finset.disjoint_right.mp hdisj hxC
  rw [h1, h2]

end ProductBernoulli

section ChangeOfMeasureAndKL

open MeasureTheory ProbabilityTheory InformationTheory

open Classical in
private lemma kl_change_of_measure_case_small {α : Type*} [Fintype α]
    (Q P : PMF α) (hsupp : Q.support ⊆ P.support) (E : Finset α)
    (hQE : (1 / 2 : ℝ) ≤ ∑ a ∈ E, (Q a).toReal)
    (hpE_lt : ∑ a ∈ E, (P a).toReal < 1 / 4) :
    (1 / 4 : ℝ) *
        Real.exp (-2 * ∑ a, (Q a).toReal * Real.log ((Q a).toReal / (P a).toReal)) ≤
      ∑ a ∈ E, (P a).toReal := by
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  set KL := ∑ a, (Q a).toReal * Real.log ((Q a).toReal / (P a).toReal)
  set qE := ∑ a ∈ E, (Q a).toReal
  set pE := ∑ a ∈ E, (P a).toReal
  have hpE_pos : 0 < pE := by
    by_contra h0
    have hp0 : pE = 0 := le_antisymm (not_lt.mp h0)
      (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
    have hq0 : qE = 0 := Finset.sum_eq_zero fun a ha => by
      have haP : (P a).toReal = 0 := (Finset.sum_eq_zero_iff_of_nonneg
        fun _ _ => ENNReal.toReal_nonneg).mp hp0 a ha
      have haP0 : P a = 0 := (ENNReal.toReal_eq_zero_iff _).mp haP |>.resolve_right
        (P.apply_ne_top a)
      have haQ0 : Q a = 0 := by
        by_contra hne
        exact ((PMF.apply_eq_zero_iff P a).mp haP0) (hsupp ((PMF.mem_support_iff Q a).mpr hne))
      simp only [haQ0, ENNReal.toReal_zero]
    linarith
  let f : α → ℝ := fun a => if a ∈ E then -Real.log pE else 0
  have hcm := integral_le_toReal_klDiv_add_log_integral_exp
    (klDiv_toMeasure_ne_top_iff.mpr hsupp) (Integrable.of_finite (μ := Q.toMeasure) (f := f))
    (Integrable.of_finite (μ := P.toMeasure))
  rw [toReal_klDiv_toMeasure hsupp, PMF.integral_eq_sum, PMF.integral_eq_sum] at hcm
  have hfQ : (∑ a, (Q a).toReal • f a) = qE * (-Real.log pE) := by
    simp only [smul_eq_mul, f, mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter,
      ← Finset.sum_mul]
    rfl
  have hfP : (∑ a, (P a).toReal • Real.exp (f a)) = 2 - pE := by
    have hpt (a : α) : (P a).toReal • Real.exp (f a) =
        (P a).toReal + if a ∈ E then (P a).toReal * (pE⁻¹ - 1) else 0 := by
      by_cases ha : a ∈ E
      · simp only [smul_eq_mul, f, ha, ↓reduceIte, Real.exp_neg, Real.exp_log hpE_pos]; ring
      · simp only [smul_eq_mul, f, ha, ↓reduceIte, Real.exp_zero, mul_one, add_zero]
    simp_rw [hpt, Finset.sum_add_distrib, sum_toReal, Finset.sum_ite_mem, Finset.univ_inter,
      ← Finset.sum_mul]
    change 1 + pE * (pE⁻¹ - 1) = 2 - pE
    rw [mul_sub, mul_one, mul_inv_cancel₀ hpE_pos.ne']
    ring
  rw [hfQ, hfP] at hcm
  have hlog2 : Real.log (2 - pE) ≤ Real.log 2 := Real.log_le_log (by linarith) (by linarith)
  have hlog_neg_pos : 0 ≤ -Real.log pE := neg_nonneg.mpr (Real.log_nonpos hpE_pos.le (by linarith))
  have hhalf : (1 / 2 : ℝ) * (-Real.log pE) ≤ qE * (-Real.log pE) :=
    mul_le_mul_of_nonneg_right hQE hlog_neg_pos
  have hlog4 : Real.log (pE⁻¹) ≤ 2 * KL + Real.log 4 := by
    rw [Real.log_inv]
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      ring
    linarith
  have hexp := (Real.exp_le_exp.mpr hlog4).trans_eq
    (by rw [Real.exp_add, Real.exp_log (by norm_num)])
  rw [Real.exp_log (inv_pos.mpr hpE_pos)] at hexp
  have hexp_neg : Real.exp (-2 * KL) = (Real.exp (2 * KL))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hexp_neg]
  rw [inv_le_iff_one_le_mul₀' hpE_pos] at hexp
  have hmul := mul_le_mul_of_nonneg_right hexp (inv_nonneg.mpr (Real.exp_pos (2 * KL)).le)
  have hrw : pE * (Real.exp (2 * KL) * 4) * (Real.exp (2 * KL))⁻¹ =
      pE * 4 * (Real.exp (2 * KL) * (Real.exp (2 * KL))⁻¹) := by ring
  rw [hrw, mul_inv_cancel₀ (Real.exp_pos (2 * KL)).ne', mul_one] at hmul
  linarith

open Classical in
/-- Change-of-measure lower bound from KL divergence: if `Q.support ⊆ P.support` and
`Q(E) ≥ 1 / 2`, then `P(E) ≥ (1 / 4) * exp (-2 * KL(Q ‖ P))`. -/
lemma kl_change_of_measure_lower {α : Type*} [Fintype α] (Q P : PMF α)
    (hsupp : Q.support ⊆ P.support) (E : Finset α)
    (hQE : (1 / 2 : ℝ) ≤ ∑ a ∈ E, (Q a).toReal) :
    (1 / 4 : ℝ) *
        Real.exp (-2 * ∑ a, (Q a).toReal * Real.log ((Q a).toReal / (P a).toReal)) ≤
      ∑ a ∈ E, (P a).toReal := by
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  have hKL_nn : 0 ≤ ∑ a, (Q a).toReal * Real.log ((Q a).toReal / (P a).toReal) := by
    rw [← toReal_klDiv_toMeasure hsupp]
    exact ENNReal.toReal_nonneg
  by_cases hpE : (1 / 4 : ℝ) ≤ ∑ a ∈ E, (P a).toReal
  · have hexp : Real.exp (-2 * ∑ a, (Q a).toReal * Real.log ((Q a).toReal / (P a).toReal)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    linarith
  · exact kl_change_of_measure_case_small Q P hsupp E hQE (not_le.mp hpE)

/-- KL divergence of a product of `S`-tilted `Bern(1/2 - δ)` coins against uniform is at most
`4 * |S| * δ ^ 2`. -/
lemma kl_pi_coin_uniform {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) :
    let q : ι → unitInterval := fun i =>
      ⟨if i ∈ S then 1 / 2 - δ else 1 / 2, by split_ifs <;> constructor <;> linarith⟩
    ∑ r : ι → Bool, ((PMF.pi fun i => PMF.coin (q i)) r).toReal *
        Real.log (((PMF.pi fun i => PMF.coin (q i)) r).toReal /
          ((PMF.uniformOfFintype (ι → Bool)) r).toReal) ≤
      4 * S.card * δ ^ 2 := by
  intro q
  have hsupp (i : ι) : (PMF.coin (q i)).support ⊆ (PMF.uniformOfFintype Bool).support :=
    fun b _ => PMF.mem_support_uniformOfFintype b
  have hpi := sum_mul_log_div_pi hsupp
  rw [pi_uniformOfFintype] at hpi
  rw [hpi]
  have hcoord (i : ι) :
      ∑ b : Bool, (PMF.coin (q i) b).toReal *
          Real.log ((PMF.coin (q i) b).toReal / ((PMF.uniformOfFintype Bool) b).toReal) ≤
        if i ∈ S then 4 * δ ^ 2 else 0 := by
    rw [Fintype.sum_bool]
    have hu : ((PMF.uniformOfFintype Bool) true).toReal = 1 / 2 ∧
        ((PMF.uniformOfFintype Bool) false).toReal = 1 / 2 := by
      simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
        ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div, and_self]
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte, PMF.coin_apply_toReal, Bool.false_eq_true, hu.1, hu.2, q]
      have h1 : (1 / 2 - δ) / (1 / 2 : ℝ) = 1 - 2 * δ := by ring
      have h2 : (1 - (1 / 2 - δ)) / (1 / 2 : ℝ) = 1 + 2 * δ := by ring
      rw [h1, h2]
      have hl1 : Real.log (1 - 2 * δ) ≤ -(2 * δ) := by
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 - 2 * δ by linarith)]
      have hl2 : Real.log (1 + 2 * δ) ≤ 2 * δ := by
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 2 * δ by linarith)]
      have hm1 := mul_le_mul_of_nonneg_left hl1 (show (0 : ℝ) ≤ 1 / 2 - δ by linarith)
      have hm2 := mul_le_mul_of_nonneg_left hl2 (show (0 : ℝ) ≤ 1 - (1 / 2 - δ) by linarith)
      linarith
    · simp only [hi, ↓reduceIte, PMF.coin_apply_toReal, Bool.false_eq_true, hu.1, hu.2, q,
        sub_half, div_self (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.log_one, mul_zero, add_zero,
        le_refl]
  calc ∑ i, ∑ b : Bool, (PMF.coin (q i) b).toReal *
          Real.log ((PMF.coin (q i) b).toReal / ((PMF.uniformOfFintype Bool) b).toReal)
      ≤ ∑ i, (if i ∈ S then 4 * δ ^ 2 else 0) := Finset.sum_le_sum fun i _ => hcoord i
    _ = 4 * S.card * δ ^ 2 := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        have hfilt : Finset.univ.filter (· ∈ S) = S := by ext; simp
        rw [hfilt]
        ring

end ChangeOfMeasureAndKL

section SymmetrizationAndKhintchine

private lemma xor_coin_distrib (q : unitInterval) :
    let q2 : unitInterval := ⟨2 * (q : ℝ) * (1 - (q : ℝ)), by
      have h0 := q.property.1; have h1 := q.property.2; constructor <;> nlinarith⟩
    ∀ c : Bool,
      (∑ a : Bool, ∑ b : Bool,
        if xor a b = c then (PMF.coin q a).toReal * (PMF.coin q b).toReal else 0) =
        (PMF.coin q2 c).toReal := by
  intro q2 c
  cases c <;> simp only [Fintype.sum_bool, Bool.xor_true, Bool.xor_false, Bool.false_eq_true,
    ↓reduceIte, Bool.true_eq_false, Bool.not_true, Bool.not_false, PMF.coin_apply_toReal,
    q2] <;> ring

private lemma pi_xor_fiber_prod {ι : Type*} [Fintype ι] (q : unitInterval)
    (z x y : ι → Bool) :
    (if (fun i => xor (x i) (y i)) = z then
      ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
        ((PMF.pi fun _ : ι => PMF.coin q) y).toReal else 0) =
      ∏ i, (if xor (x i) (y i) = z i then
        (PMF.coin q (x i)).toReal * (PMF.coin q (y i)).toReal else 0) := by
  by_cases h : (fun i => xor (x i) (y i)) = z
  · rw [ite_eq_left h, PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => (ite_eq_left (congrFun h i)).symm
  · rw [ite_eq_right h]
    have hex : ∃ i, xor (x i) (y i) ≠ z i := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm

private lemma pi_xor_fiber_mass {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (z : ι → Bool) :
    let q2 : unitInterval := ⟨2 * (q : ℝ) * (1 - (q : ℝ)), by
      have h0 := q.property.1; have h1 := q.property.2; constructor <;> nlinarith⟩
    (∑ x : ι → Bool, ∑ y : ι → Bool,
      if (fun i => xor (x i) (y i)) = z then
        ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
          ((PMF.pi fun _ : ι => PMF.coin q) y).toReal else 0) =
      ((PMF.pi fun _ : ι => PMF.coin q2) z).toReal := by
  intro q2
  let e : (ι → Bool × Bool) ≃ (ι → Bool) × (ι → Bool) :=
    { toFun := fun f => (fun i => (f i).1, fun i => (f i).2)
      invFun := fun p i => (p.1 i, p.2 i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [PMF.pi_apply, ENNReal.toReal_prod]
  simp_rw [pi_xor_fiber_prod]
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e]
  change (∑ f : ι → Bool × Bool, ∏ i, if xor (f i).1 (f i).2 = z i then
    (PMF.coin q (f i).1).toReal * (PMF.coin q (f i).2).toReal else 0) = _
  rw [(Fintype.prod_sum fun i (ab : Bool × Bool) =>
    if xor ab.1 ab.2 = z i then (PMF.coin q ab.1).toReal * (PMF.coin q ab.2).toReal else 0).symm]
  exact Finset.prod_congr rfl fun i _ => by
    rw [Fintype.sum_prod_type]
    exact xor_coin_distrib q (z i)

private lemma sum_pi_xor_pushforward {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (F : (ι → Bool) → ℝ) :
    let q2 : unitInterval := ⟨2 * (q : ℝ) * (1 - (q : ℝ)), by
      have h0 := q.property.1; have h1 := q.property.2; constructor <;> nlinarith⟩
    ∑ x : ι → Bool, ∑ y : ι → Bool,
        ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
          ((PMF.pi fun _ : ι => PMF.coin q) y).toReal * F (fun i => xor (x i) (y i)) =
      ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q2) z).toReal * F z := by
  intro q2
  calc ∑ x : ι → Bool, ∑ y : ι → Bool,
          ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
            ((PMF.pi fun _ : ι => PMF.coin q) y).toReal * F (fun i => xor (x i) (y i))
      = ∑ x : ι → Bool, ∑ y : ι → Bool, ∑ z : ι → Bool,
          (if (fun i => xor (x i) (y i)) = z then
            ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
              ((PMF.pi fun _ : ι => PMF.coin q) y).toReal else 0) * F z :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
          simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    _ = ∑ x : ι → Bool, ∑ z : ι → Bool, ∑ y : ι → Bool,
          (if (fun i => xor (x i) (y i)) = z then
            ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
              ((PMF.pi fun _ : ι => PMF.coin q) y).toReal else 0) * F z :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ z : ι → Bool, (∑ x : ι → Bool, ∑ y : ι → Bool,
          if (fun i => xor (x i) (y i)) = z then
            ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
              ((PMF.pi fun _ : ι => PMF.coin q) y).toReal else 0) * F z := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun z _ => by simp_rw [Finset.sum_mul]
    _ = ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q2) z).toReal * F z :=
        Finset.sum_congr rfl fun z _ => by rw [pi_xor_fiber_mass q z]

private lemma paired_bernoulli_sign_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (c : ι → ℝ) (r : ι → Bool) :
    let π := PMF.pi fun _ : ι => PMF.coin q
    ∑ x : ι → Bool, ∑ y : ι → Bool,
        (π x).toReal * (π y).toReal * |∑ i, c i * (bitVal ℝ (x i) - bitVal ℝ (y i))| =
      ∑ x : ι → Bool, ∑ y : ι → Bool, (π x).toReal * (π y).toReal *
        |∑ i, (c i * (bitVal ℝ (x i) - bitVal ℝ (y i))) * signVal (r i)| := by
  intro π
  let sw : (ι → Bool) × (ι → Bool) → (ι → Bool) × (ι → Bool) := fun p =>
    (fun i => if r i then p.2 i else p.1 i, fun i => if r i then p.1 i else p.2 i)
  have hinv : Function.Involutive sw := fun ⟨x, y⟩ => by
    ext i <;> by_cases hr : r i <;> simp only [sw, hr, ↓reduceIte, Bool.false_eq_true]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Equiv.sum_comp hinv.toPerm]
  refine Finset.sum_congr rfl fun ⟨x, y⟩ _ => ?_
  have hprob : (π (sw (x, y)).1).toReal * (π (sw (x, y)).2).toReal =
      (π x).toReal * (π y).toReal := by
    simp only [π, PMF.pi_apply, ENNReal.toReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases hr : r i <;> simp only [sw, hr, ↓reduceIte, Bool.false_eq_true, mul_comm]
  have hsum_eq : ∑ i, c i * (bitVal ℝ ((sw (x, y)).1 i) - bitVal ℝ ((sw (x, y)).2 i)) =
      ∑ i, (c i * (bitVal ℝ (x i) - bitVal ℝ (y i))) * signVal (r i) :=
    Finset.sum_congr rfl fun i _ => by
      cases hr : r i
      · simp only [sw, hr, Bool.false_eq_true, ↓reduceIte, signVal_false, mul_one]
      · simp only [sw, hr, ↓reduceIte, signVal_true, mul_neg, mul_one]; ring
  change (π (sw (x, y)).1).toReal * (π (sw (x, y)).2).toReal *
      |∑ i, c i * (bitVal ℝ ((sw (x, y)).1 i) - bitVal ℝ ((sw (x, y)).2 i))| = _
  rw [hprob, hsum_eq]

private lemma paired_bernoulli_triangle {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (c : ι → ℝ) :
    let π := PMF.pi fun _ : ι => PMF.coin q
    ∑ x : ι → Bool, ∑ y : ι → Bool,
        (π x).toReal * (π y).toReal * |∑ i, c i * (bitVal ℝ (x i) - bitVal ℝ (y i))| ≤
      2 * ∑ x : ι → Bool, (π x).toReal * |∑ i, c i * bitVal ℝ (x i)| := by
  intro π
  have hpt (x y : ι → Bool) : |∑ i, c i * (bitVal ℝ (x i) - bitVal ℝ (y i))| ≤
      |∑ i, c i * bitVal ℝ (x i)| + |∑ i, c i * bitVal ℝ (y i)| := by
    have hsub : ∑ i, c i * (bitVal ℝ (x i) - bitVal ℝ (y i)) =
        (∑ i, c i * bitVal ℝ (x i)) - ∑ i, c i * bitVal ℝ (y i) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hsub]
    exact abs_sub _ _
  calc ∑ x, ∑ y, (π x).toReal * (π y).toReal * |∑ i, c i * (bitVal ℝ (x i) - bitVal ℝ (y i))|
      ≤ ∑ x, ∑ y, (π x).toReal * (π y).toReal *
          (|∑ i, c i * bitVal ℝ (x i)| + |∑ i, c i * bitVal ℝ (y i)|) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (hpt x y)
            (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    _ = 2 * ∑ x, (π x).toReal * |∑ i, c i * bitVal ℝ (x i)| := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        have h1 : ∑ x, ∑ y, (π x).toReal * (π y).toReal * |∑ i, c i * bitVal ℝ (x i)| =
            ∑ x, (π x).toReal * |∑ i, c i * bitVal ℝ (x i)| := Finset.sum_congr rfl fun x _ => by
          have hrw : ∀ y, (π x).toReal * (π y).toReal * |∑ i, c i * bitVal ℝ (x i)| =
              (π y).toReal * ((π x).toReal * |∑ i, c i * bitVal ℝ (x i)|) := fun y => by ring
          simp_rw [hrw, ← Finset.sum_mul, sum_toReal, one_mul]
        have h2 : ∑ x, ∑ y, (π x).toReal * (π y).toReal * |∑ i, c i * bitVal ℝ (y i)| =
            ∑ y, (π y).toReal * |∑ i, c i * bitVal ℝ (y i)| := by
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sum_toReal, one_mul]
        rw [h1, h2]
        ring

private lemma khintchine_scalar_lower {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℝ) :
    (1 / Real.sqrt 2) * Real.sqrt (∑ i, (w i) ^ 2) ≤
      ∑ r : ι → Bool, ((PMF.uniformOfFintype (ι → Bool)) r).toReal *
        |∑ i, w i * signVal (r i)| := by
  have hkk := expect_norm_sum_sq_le_two_mul_sq (V := ℝ) (ι := ι) w
  have hm2 : 𝔼 r : ι → Bool, (∑ i, w i * signVal (r i)) ^ 2 = ∑ i, (w i) ^ 2 :=
    expect_sq_sum_mul_signVal w
  have hrw1 (r : ι → Bool) : ‖∑ i, signVal (r i) • w i‖ = |∑ i, w i * signVal (r i)| := by
    rw [Real.norm_eq_abs]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
  simp_rw [hrw1, ← Real.sqrt_sq_eq_abs, Real.sq_sqrt (sq_nonneg _)] at hkk
  rw [hm2] at hkk
  simp_rw [Real.sqrt_sq_eq_abs] at hkk
  have hexp_eq := sum_uniformOfFintype_toReal_mul (fun r : ι → Bool => |∑ i, w i * signVal (r i)|)
  rw [← hexp_eq] at hkk
  set L := ∑ r : ι → Bool, ((PMF.uniformOfFintype (ι → Bool)) r).toReal *
    |∑ i, w i * signVal (r i)|
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)
  have hsq : Real.sqrt (∑ i, (w i) ^ 2) ≤ Real.sqrt 2 * L := by
    calc Real.sqrt (∑ i, (w i) ^ 2) ≤ Real.sqrt (2 * L ^ 2) := Real.sqrt_le_sqrt hkk
      _ = Real.sqrt 2 * L := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hL]
  have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [one_div, inv_mul_eq_div, div_le_iff₀ hsqrt2]
  linarith

private lemma paired_bernoulli_khintchine {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (c : ι → ℝ) :
    let π := PMF.pi fun _ : ι => PMF.coin q
    (1 / Real.sqrt 2) *
        ∑ x : ι → Bool, ∑ y : ι → Bool, (π x).toReal * (π y).toReal *
          Real.sqrt (∑ i, (c i) ^ 2 * bitVal ℝ (xor (x i) (y i))) ≤
      ∑ x : ι → Bool, ∑ y : ι → Bool,
        (π x).toReal * (π y).toReal * |∑ i, c i * (bitVal ℝ (x i) - bitVal ℝ (y i))| := by
  intro π
  have havg : ∑ x, ∑ y, (π x).toReal * (π y).toReal *
        |∑ i, c i * (bitVal ℝ (x i) - bitVal ℝ (y i))| =
      ∑ x, ∑ y, (π x).toReal * (π y).toReal *
        (∑ r : ι → Bool, ((PMF.uniformOfFintype (ι → Bool)) r).toReal *
          |∑ i, (c i * (bitVal ℝ (x i) - bitVal ℝ (y i))) * signVal (r i)|) := by
    have hcongr : ∑ r : ι → Bool, ((PMF.uniformOfFintype (ι → Bool)) r).toReal *
        (∑ x, ∑ y, (π x).toReal * (π y).toReal *
          |∑ i, (c i * (bitVal ℝ (x i) - bitVal ℝ (y i))) * signVal (r i)|) =
        ∑ r : ι → Bool, ((PMF.uniformOfFintype (ι → Bool)) r).toReal *
          (∑ x, ∑ y, (π x).toReal * (π y).toReal *
            |∑ i, c i * (bitVal ℝ (x i) - bitVal ℝ (y i))|) :=
      Finset.sum_congr rfl fun r _ => by rw [← paired_bernoulli_sign_inv q c r]
    calc ∑ x, ∑ y, (π x).toReal * (π y).toReal * |∑ i, c i * (bitVal ℝ (x i) - bitVal ℝ (y i))|
        = ∑ r : ι → Bool, ((PMF.uniformOfFintype (ι → Bool)) r).toReal *
            (∑ x, ∑ y, (π x).toReal * (π y).toReal *
              |∑ i, (c i * (bitVal ℝ (x i) - bitVal ℝ (y i))) * signVal (r i)|) := by
          rw [hcongr, ← Finset.sum_mul, sum_toReal, one_mul]
      _ = _ := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun r _ => by ring
  rw [havg, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have hsq_eq : ∑ i, (c i * (bitVal ℝ (x i) - bitVal ℝ (y i))) ^ 2 =
      ∑ i, (c i) ^ 2 * bitVal ℝ (xor (x i) (y i)) :=
    Finset.sum_congr rfl fun i _ => by
      cases x i <;> cases y i <;> simp only [bitVal_true, bitVal_false, Bool.xor_true,
        Bool.xor_false, Bool.not_true, Bool.not_false, sub_self, mul_zero,
        zero_pow (by norm_num : 2 ≠ 0), sub_zero, zero_sub, mul_one, neg_sq, mul_neg]
  have hk := khintchine_scalar_lower (fun i => c i * (bitVal ℝ (x i) - bitVal ℝ (y i)))
  rw [hsq_eq] at hk
  have hnn : 0 ≤ (π x).toReal * (π y).toReal :=
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  calc (1 / Real.sqrt 2) * ((π x).toReal * (π y).toReal *
        Real.sqrt (∑ i, (c i) ^ 2 * bitVal ℝ (xor (x i) (y i))))
      = (π x).toReal * (π y).toReal *
          ((1 / Real.sqrt 2) * Real.sqrt (∑ i, (c i) ^ 2 * bitVal ℝ (xor (x i) (y i)))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hk hnn

/-- **Symmetrization + Khintchine** for i.i.d. Bernoulli sums:
`E[|∑ c_i I_i|] ≥ (1 / (2 √2)) E_{B ~ Bern(2q(1-q))}[√(∑ c_i^2 B_i)]`. -/
lemma symmetrize_bernoulli_khintchine {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (c : ι → ℝ) :
    let q2 : unitInterval := ⟨2 * (q : ℝ) * (1 - (q : ℝ)), by
      have h0 := q.property.1; have h1 := q.property.2; constructor <;> nlinarith⟩
    (1 / (2 * Real.sqrt 2)) *
        ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q2) z).toReal *
          Real.sqrt (∑ i, (c i) ^ 2 * bitVal ℝ (z i)) ≤
      ∑ x : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
        |∑ i, c i * bitVal ℝ (x i)| := by
  intro q2
  have htri := paired_bernoulli_triangle q c
  have hkh := paired_bernoulli_khintchine q c
  dsimp only at htri hkh
  have hpush := sum_pi_xor_pushforward q (fun z => Real.sqrt (∑ i, (c i) ^ 2 * bitVal ℝ (z i)))
  dsimp only [q2] at hpush ⊢
  rw [← hpush]
  have h12 : (1 / (2 * Real.sqrt 2)) *
      ∑ x, ∑ y, ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
        ((PMF.pi fun _ : ι => PMF.coin q) y).toReal *
        Real.sqrt (∑ i, (c i) ^ 2 * bitVal ℝ (xor (x i) (y i))) =
      ((1 / Real.sqrt 2) *
        ∑ x, ∑ y, ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
          ((PMF.pi fun _ : ι => PMF.coin q) y).toReal *
          Real.sqrt (∑ i, (c i) ^ 2 * bitVal ℝ (xor (x i) (y i)))) / 2 := by ring
  linarith

end SymmetrizationAndKhintchine

section HeavyLightSqrt

private lemma sum_sq_cube_le_sum_sq_mul_fourth {α : Type*} [Fintype α] (p : PMF α)
    (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    (∑ a, (p a).toReal * f a ^ 2) ^ 3 ≤
      (∑ a, (p a).toReal * f a) ^ 2 * (∑ a, (p a).toReal * f a ^ 4) := by
  have hcs1 : (∑ a, (p a).toReal * f a ^ 2) ^ 2 ≤
      (∑ a, (p a).toReal * f a) * (∑ a, (p a).toReal * f a ^ 3) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun a => Real.sqrt ((p a).toReal * f a)) (fun a => Real.sqrt ((p a).toReal * f a ^ 3))
    have hl (a : α) : Real.sqrt ((p a).toReal * f a) * Real.sqrt ((p a).toReal * f a ^ 3) =
        (p a).toReal * f a ^ 2 := by
      have hp := ENNReal.toReal_nonneg (a := p a); have ha := hf a
      rw [← Real.sqrt_mul (by positivity),
        show (p a).toReal * f a * ((p a).toReal * f a ^ 3) = ((p a).toReal * f a ^ 2) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    simp_rw [hl, Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg (hf _)),
      Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (hf _) 3))] at h
    exact h
  have hcs2 : (∑ a, (p a).toReal * f a ^ 3) ^ 2 ≤
      (∑ a, (p a).toReal * f a ^ 2) * (∑ a, (p a).toReal * f a ^ 4) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun a => Real.sqrt ((p a).toReal * f a ^ 2)) (fun a => Real.sqrt ((p a).toReal * f a ^ 4))
    have hl (a : α) : Real.sqrt ((p a).toReal * f a ^ 2) * Real.sqrt ((p a).toReal * f a ^ 4) =
        (p a).toReal * f a ^ 3 := by
      have hp := ENNReal.toReal_nonneg (a := p a); have ha := hf a
      rw [← Real.sqrt_mul (by positivity),
        show (p a).toReal * f a ^ 2 * ((p a).toReal * f a ^ 4) =
          ((p a).toReal * f a ^ 3) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    simp_rw [hl, Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (hf _) 2)),
      Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (hf _) 4))] at h
    exact h
  set m1 := ∑ a, (p a).toReal * f a
  set m2 := ∑ a, (p a).toReal * f a ^ 2
  set m3 := ∑ a, (p a).toReal * f a ^ 3
  set m4 := ∑ a, (p a).toReal * f a ^ 4
  have hm2 : 0 ≤ m2 := Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hm4 : 0 ≤ m4 :=
    Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (hf a) 4)
  rcases hm2.eq_or_lt with h0 | hpos
  · rw [← h0, zero_pow (by norm_num)]; positivity
  · have h4 : m2 ^ 4 ≤ m1 ^ 2 * m2 * m4 := by
      calc m2 ^ 4 = (m2 ^ 2) ^ 2 := by ring
        _ ≤ (m1 * m3) ^ 2 := pow_le_pow_left₀ (by positivity) hcs1 2
        _ = m1 ^ 2 * m3 ^ 2 := by ring
        _ ≤ m1 ^ 2 * (m2 * m4) := mul_le_mul_of_nonneg_left hcs2 (sq_nonneg m1)
        _ = m1 ^ 2 * m2 * m4 := by ring
    exact le_of_mul_le_mul_right (by linarith : m2 ^ 3 * m2 ≤ m1 ^ 2 * m4 * m2) hpos

private lemma one_sub_mul_le_one_sub_pow {q : ℝ} (hq1 : q ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * q ≤ (1 - q) ^ n := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul, sub_zero, pow_zero, le_refl]
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1 : (1 - (k : ℝ) * q) * (1 - q) ≤ (1 - q) ^ k * (1 - q) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    nlinarith [mul_nonneg (Nat.cast_nonneg k) (sq_nonneg q)]

private lemma pi_coin_hit_prob_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (H : Finset ι) (hqH : (1 / 2 : ℝ) ≤ (q : ℝ) * H.card) :
    (1 / 3 : ℝ) ≤ ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
      (if ∃ i ∈ H, z i = true then (1 : ℝ) else 0) := by
  have hcompl : ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
      (if ∀ i ∈ H, z i = false then (1 : ℝ) else 0) = (1 - (q : ℝ)) ^ H.card := by
    simpa only [Finset.notMem_empty, false_imp_iff, implies_true, true_and, Finset.card_empty,
      pow_zero, one_mul] using sum_pi_cylinder q ∅ H (Finset.disjoint_empty_left H)
  have hpow : (1 - (q : ℝ)) ^ H.card ≤ 2 / 3 := by
    have h1 : (1 - (q : ℝ)) ^ H.card ≤ Real.exp (-(1 / 2 : ℝ)) := by
      calc (1 - (q : ℝ)) ^ H.card
          ≤ (Real.exp (-(q : ℝ))) ^ H.card :=
            pow_le_pow_left₀ (sub_nonneg.mpr q.property.2)
              (by linarith [Real.add_one_le_exp (-(q : ℝ))]) _
        _ = Real.exp (-((q : ℝ) * H.card)) := by rw [← Real.exp_natCast_mul]; congr 1; ring
        _ ≤ Real.exp (-(1 / 2 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    exact h1.trans h2
  have hpart (z : ι → Bool) :
      (if ∃ i ∈ H, z i = true then (1 : ℝ) else 0) +
        (if ∀ i ∈ H, z i = false then (1 : ℝ) else 0) = 1 := by
    by_cases h : ∃ i ∈ H, z i = true
    · obtain ⟨i, hi, hzi⟩ := h
      have hna : ¬∀ j ∈ H, z j = false := fun hall => by simpa [hzi] using hall i hi
      rw [ite_eq_left ⟨i, hi, hzi⟩, ite_eq_right hna]; ring
    · have hall : ∀ i ∈ H, z i = false := fun i hi => by
        cases hzi : z i
        · rfl
        · exact absurd ⟨i, hi, hzi⟩ h
      rw [ite_eq_right h, ite_eq_left hall]; ring
  have htot : ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
        (if ∃ i ∈ H, z i = true then (1 : ℝ) else 0) +
      ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
        (if ∀ i ∈ H, z i = false then (1 : ℝ) else 0) = 1 := by
    rw [← Finset.sum_add_distrib]
    simp_rw [← mul_add, hpart, mul_one, sum_toReal]
  linarith

private lemma heavy_sqrt_lower_dense {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (d : ι → ℕ)
    (hqH : (1 / 2 : ℝ) ≤ (q : ℝ) *
      (Finset.univ.filter (fun i => Real.sqrt (∑ j, (q : ℝ) * (d j : ℝ)) < (d i : ℝ))).card) :
    (1 / 4 : ℝ) * min (∑ i, (q : ℝ) * (d i : ℝ)) (Real.sqrt (∑ i, (q : ℝ) * (d i : ℝ))) ≤
      ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
        Real.sqrt (∑ i, (d i : ℝ) ^ 2 * bitVal ℝ (z i)) := by
  set s := ∑ i, (q : ℝ) * (d i : ℝ)
  set H := Finset.univ.filter (fun i => Real.sqrt s < (d i : ℝ))
  have hprob_hit := pi_coin_hit_prob_ge q H hqH
  have hpt (z : ι → Bool) :
      Real.sqrt s * (if ∃ i ∈ H, z i = true then (1 : ℝ) else 0) ≤
        Real.sqrt (∑ i, (d i : ℝ) ^ 2 * bitVal ℝ (z i)) := by
    by_cases h : ∃ i ∈ H, z i = true
    · rw [ite_eq_left h, mul_one]; obtain ⟨i, hiH, hzi⟩ := h
      have hdi : Real.sqrt s < (d i : ℝ) := (Finset.mem_filter.mp hiH).2
      have hle : (d i : ℝ) ^ 2 ≤ ∑ j, (d j : ℝ) ^ 2 * bitVal ℝ (z j) := by
        simpa only [bitVal_true, hzi, mul_one] using
          Finset.single_le_sum (f := fun j => (d j : ℝ) ^ 2 * bitVal ℝ (z j))
            (fun j _ => mul_nonneg (sq_nonneg _) (bitVal_real_nonneg _)) (Finset.mem_univ i)
      calc Real.sqrt s ≤ (d i : ℝ) := hdi.le
        _ = Real.sqrt ((d i : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
        _ ≤ Real.sqrt (∑ j, (d j : ℝ) ^ 2 * bitVal ℝ (z j)) := Real.sqrt_le_sqrt hle
    · rw [ite_eq_right h, mul_zero]; exact Real.sqrt_nonneg _
  have hlb : (1 / 3 : ℝ) * Real.sqrt s ≤
      ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
        Real.sqrt (∑ i, (d i : ℝ) ^ 2 * bitVal ℝ (z i)) := by
    calc (1 / 3 : ℝ) * Real.sqrt s
        ≤ (∑ z, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
            (if ∃ i ∈ H, z i = true then (1 : ℝ) else 0)) * Real.sqrt s :=
          mul_le_mul_of_nonneg_right hprob_hit (Real.sqrt_nonneg s)
      _ = ∑ z, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
            (Real.sqrt s * (if ∃ i ∈ H, z i = true then (1 : ℝ) else 0)) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun z _ => by ring
      _ ≤ _ := Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpt z) ENNReal.toReal_nonneg
  have hmin : min s (Real.sqrt s) ≤ Real.sqrt s := min_le_right _ _
  linarith [Real.sqrt_nonneg s]

private lemma heavy_sparse_pointwise {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℕ) (H : Finset ι) (z : ι → Bool) :
    ∑ i ∈ H, (d i : ℝ) * (if z i = true ∧ ∀ j ∈ H.erase i, z j = false then (1 : ℝ) else 0) ≤
      Real.sqrt (∑ j, (d j : ℝ) ^ 2 * bitVal ℝ (z j)) := by
  by_cases hex : ∃ i ∈ H, z i = true ∧ ∀ j ∈ H.erase i, z j = false
  · obtain ⟨i₀, hi₀H, hzi₀, hrest⟩ := hex
    rw [Finset.sum_eq_single i₀]
    · rw [ite_eq_left ⟨hzi₀, hrest⟩, mul_one]
      have hle : (d i₀ : ℝ) ^ 2 ≤ ∑ j, (d j : ℝ) ^ 2 * bitVal ℝ (z j) := by
        simpa only [bitVal_true, hzi₀, mul_one] using
          Finset.single_le_sum (f := fun j => (d j : ℝ) ^ 2 * bitVal ℝ (z j))
            (fun j _ => mul_nonneg (sq_nonneg _) (bitVal_real_nonneg _)) (Finset.mem_univ i₀)
      calc (d i₀ : ℝ) = Real.sqrt ((d i₀ : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
        _ ≤ Real.sqrt (∑ j, (d j : ℝ) ^ 2 * bitVal ℝ (z j)) := Real.sqrt_le_sqrt hle
    · intro j hjH hji₀
      have hzj : z j = false := hrest j (Finset.mem_erase.mpr ⟨hji₀, hjH⟩)
      simp only [hzj, Bool.false_eq_true, false_and, ↓reduceIte, mul_zero]
    · intro hni; exact absurd hi₀H hni
  · push Not at hex
    have hzero : ∑ i ∈ H, (d i : ℝ) *
        (if z i = true ∧ ∀ j ∈ H.erase i, z j = false then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun i hiH => by
        have hneg : ¬(z i = true ∧ ∀ j ∈ H.erase i, z j = false) := fun ⟨h1, h2⟩ =>
          hex i hiH h1 |> fun ⟨j, hj, hzj⟩ => hzj (h2 j hj)
        rw [ite_eq_right hneg, mul_zero]
    rw [hzero]; exact Real.sqrt_nonneg _

private lemma heavy_sqrt_lower_sparse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (d : ι → ℕ)
    (hH_half : (∑ i, (q : ℝ) * (d i : ℝ)) / 2 ≤
      ∑ i ∈ Finset.univ.filter (fun i => Real.sqrt (∑ j, (q : ℝ) * (d j : ℝ)) < (d i : ℝ)),
        (q : ℝ) * (d i : ℝ))
    (hqH : (q : ℝ) *
      (Finset.univ.filter (fun i => Real.sqrt (∑ j, (q : ℝ) * (d j : ℝ)) < (d i : ℝ))).card <
      1 / 2) :
    (1 / 4 : ℝ) * min (∑ i, (q : ℝ) * (d i : ℝ)) (Real.sqrt (∑ i, (q : ℝ) * (d i : ℝ))) ≤
      ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
        Real.sqrt (∑ i, (d i : ℝ) ^ 2 * bitVal ℝ (z i)) := by
  set s := ∑ i, (q : ℝ) * (d i : ℝ)
  set H := Finset.univ.filter (fun i => Real.sqrt s < (d i : ℝ))
  have hber : (1 / 2 : ℝ) ≤ (1 - (q : ℝ)) ^ (H.card - 1) := by
    have h1 := one_sub_mul_le_one_sub_pow q.property.2 (H.card - 1)
    have hsub : H.card - 1 ≤ H.card := Nat.sub_le H.card 1
    cast_nlinarith [q.property.1]
  have hcyl (i : ι) (hiH : i ∈ H) :
      ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
          (if z i = true ∧ ∀ j ∈ H.erase i, z j = false then (1 : ℝ) else 0) =
        (q : ℝ) * (1 - (q : ℝ)) ^ (H.card - 1) := by
    have hdisj : Disjoint ({i} : Finset ι) (H.erase i) := by simp
    simpa only [Finset.mem_singleton, forall_eq, Finset.card_singleton, pow_one,
      Finset.card_erase_of_mem hiH] using sum_pi_cylinder q {i} (H.erase i) hdisj
  have hlb : (1 / 4 : ℝ) * s ≤
      ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
        Real.sqrt (∑ j, (d j : ℝ) ^ 2 * bitVal ℝ (z j)) := by
    calc (1 / 4 : ℝ) * s
        ≤ (1 / 2 : ℝ) * ∑ i ∈ H, (q : ℝ) * (d i : ℝ) := by linarith
      _ ≤ (1 - (q : ℝ)) ^ (H.card - 1) * ∑ i ∈ H, (q : ℝ) * (d i : ℝ) :=
          mul_le_mul_of_nonneg_right hber
            (Finset.sum_nonneg fun _ _ => mul_nonneg q.property.1 (Nat.cast_nonneg _))
      _ = ∑ i ∈ H, (d i : ℝ) * ((q : ℝ) * (1 - (q : ℝ)) ^ (H.card - 1)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i ∈ H, (d i : ℝ) * ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
            (if z i = true ∧ ∀ j ∈ H.erase i, z j = false then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun i hi => by rw [hcyl i hi]
      _ = ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
            ∑ i ∈ H, (d i : ℝ) *
              (if z i = true ∧ ∀ j ∈ H.erase i, z j = false then (1 : ℝ) else 0) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun i _ => by ring
      _ ≤ _ := Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_left (heavy_sparse_pointwise d H z) ENNReal.toReal_nonneg
  have hmin : min s (Real.sqrt s) ≤ s := min_le_left _ _
  linarith

private lemma light_mean_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (d : ι → ℕ) (L : Finset ι) :
    ∑ i ∈ L, (q : ℝ) * (d i : ℝ) ≤
      ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
        (∑ i, (if i ∈ L then (d i : ℝ) ^ 2 else 0) * bitVal ℝ (z i)) := by
  let w : ι → ℝ := fun i => if i ∈ L then (d i : ℝ) ^ 2 else 0
  rw [sum_pi_coin_bitVal_mean q w, Finset.mul_sum]
  have h1 : ∑ i ∈ L, (q : ℝ) * (d i : ℝ) ≤ ∑ i ∈ L, (q : ℝ) * (d i : ℝ) ^ 2 :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (by simpa [sq] using (Nat.cast_le (α := ℝ)).mpr (Nat.le_mul_self (d i))) q.property.1
  have h2 : ∑ i ∈ L, (q : ℝ) * (d i : ℝ) ^ 2 = ∑ i, (q : ℝ) * w i := by
    have : ∀ i, (q : ℝ) * w i = if i ∈ L then (q : ℝ) * (d i : ℝ) ^ 2 else 0 := fun i => by
      dsimp [w]; split_ifs <;> ring
    simp_rw [this, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  linarith

private lemma light_second_moment_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (d : ι → ℕ)
    (hs_pos : 0 < ∑ i, (q : ℝ) * (d i : ℝ))
    (hL_half : (∑ i, (q : ℝ) * (d i : ℝ)) / 2 ≤
      ∑ i ∈ Finset.univ.filter (fun i => (d i : ℝ) ≤ Real.sqrt (∑ j, (q : ℝ) * (d j : ℝ))),
        (q : ℝ) * (d i : ℝ)) :
    let s := ∑ i, (q : ℝ) * (d i : ℝ)
    let L := Finset.univ.filter (fun i => (d i : ℝ) ≤ Real.sqrt s)
    let W : (ι → Bool) → ℝ := fun z => ∑ i, (if i ∈ L then (d i : ℝ) ^ 2 else 0) * bitVal ℝ (z i)
    let μ := PMF.pi fun _ : ι => PMF.coin q
    s / 2 ≤ (∑ z, (μ z).toReal * W z) ∧
      ∑ z, (μ z).toReal * (W z) ^ 2 ≤ 3 * (∑ z, (μ z).toReal * W z) ^ 2 := by
  intro s L W μ
  let w : ι → ℝ := fun i => if i ∈ L then (d i : ℝ) ^ 2 else 0
  have hE_eq : ∑ z, (μ z).toReal * W z = (q : ℝ) * ∑ i, w i := sum_pi_coin_bitVal_mean q w
  have hE_ge : s / 2 ≤ ∑ z, (μ z).toReal * W z := hL_half.trans (light_mean_ge q d L)
  refine ⟨hE_ge, ?_⟩
  set E := ∑ z, (μ z).toReal * W z
  have hE_pos : 0 < E := by linarith
  have hVar : ∑ z, (μ z).toReal * (W z - E) ^ 2 = (q : ℝ) * (1 - (q : ℝ)) * ∑ i, (w i) ^ 2 := by
    have hdiff (z : ι → Bool) : W z - E = ∑ i, w i * (bitVal ℝ (z i) - (q : ℝ)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hE_eq]; dsimp [E, W]; ring
    simp_rw [hdiff]; exact sum_pi_coin_bitVal_var q w
  have hw2 (i : ι) : (w i) ^ 2 ≤ s * w i := by
    dsimp [w]
    by_cases hi : i ∈ L
    · simp only [hi, ↓reduceIte]
      have hdi2 : (d i : ℝ) ^ 2 ≤ s :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (Finset.mem_filter.mp hi).2 2).trans_eq
          (Real.sq_sqrt hs_pos.le)
      nlinarith [sq_nonneg (d i : ℝ)]
    · simp only [hi, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, le_refl]
  have hsum_w2 : (q : ℝ) * ∑ i, (w i) ^ 2 ≤ s * E := by
    rw [hE_eq]
    calc (q : ℝ) * ∑ i, (w i) ^ 2 ≤ (q : ℝ) * ∑ i, s * w i :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hw2 i) q.property.1
      _ = s * ((q : ℝ) * ∑ i, w i) := by rw [← Finset.mul_sum]; ring
  have hVar_le : ∑ z, (μ z).toReal * (W z - E) ^ 2 ≤ 2 * E ^ 2 := by
    rw [hVar]
    have hnn : 0 ≤ (q : ℝ) * ∑ i, (w i) ^ 2 :=
      mul_nonneg q.property.1 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    calc (q : ℝ) * (1 - (q : ℝ)) * ∑ i, (w i) ^ 2
        = (1 - (q : ℝ)) * ((q : ℝ) * ∑ i, (w i) ^ 2) := by ring
      _ ≤ 1 * ((q : ℝ) * ∑ i, (w i) ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith [q.property.1]) hnn
      _ ≤ s * E := by linarith
      _ ≤ (2 * E) * E := mul_le_mul_of_nonneg_right (by linarith) hE_pos.le
      _ = 2 * E ^ 2 := by ring
  have hexp : ∑ z, (μ z).toReal * (W z - E) ^ 2 = (∑ z, (μ z).toReal * (W z) ^ 2) - E ^ 2 := by
    have hpt (z : ι → Bool) : (μ z).toReal * (W z - E) ^ 2 =
        (μ z).toReal * (W z) ^ 2 - 2 * E * ((μ z).toReal * W z) + (μ z).toReal * E ^ 2 := by
      ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, sum_toReal, one_mul]
    change _ - 2 * E * E + E ^ 2 = _; ring
  linarith

private lemma light_sqrt_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (d : ι → ℕ)
    (hs_pos : 0 < ∑ i, (q : ℝ) * (d i : ℝ))
    (hL_half : (∑ i, (q : ℝ) * (d i : ℝ)) / 2 ≤
      ∑ i ∈ Finset.univ.filter (fun i => (d i : ℝ) ≤ Real.sqrt (∑ j, (q : ℝ) * (d j : ℝ))),
        (q : ℝ) * (d i : ℝ)) :
    (1 / 4 : ℝ) * min (∑ i, (q : ℝ) * (d i : ℝ)) (Real.sqrt (∑ i, (q : ℝ) * (d i : ℝ))) ≤
      ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
        Real.sqrt (∑ i, (d i : ℝ) ^ 2 * bitVal ℝ (z i)) := by
  set s := ∑ i, (q : ℝ) * (d i : ℝ)
  set L := Finset.univ.filter (fun i => (d i : ℝ) ≤ Real.sqrt s)
  set μ := PMF.pi fun _ : ι => PMF.coin q
  let W : (ι → Bool) → ℝ := fun z => ∑ i, (if i ∈ L then (d i : ℝ) ^ 2 else 0) * bitVal ℝ (z i)
  have hW_nn (z : ι → Bool) : 0 ≤ W z :=
    Finset.sum_nonneg fun i _ => mul_nonneg (by split_ifs <;> positivity) (bitVal_real_nonneg _)
  obtain ⟨hE_ge, hE2_le⟩ := light_second_moment_le q d hs_pos hL_half
  set E := ∑ z, (μ z).toReal * W z
  have hE_pos : 0 < E := by linarith
  have hcs := sum_sq_cube_le_sum_sq_mul_fourth μ (fun z => Real.sqrt (W z))
    (fun z => Real.sqrt_nonneg _)
  have h4eq (z : ι → Bool) : Real.sqrt (W z) ^ 4 = (W z) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (hW_nn z)]
  simp_rw [Real.sq_sqrt (hW_nn _), h4eq] at hcs
  set A := ∑ z, (μ z).toReal * Real.sqrt (W z)
  have hA_nn : 0 ≤ A :=
    Finset.sum_nonneg fun z _ => mul_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _)
  have hA2 : E ≤ 3 * A ^ 2 := by
    have hcomb : E ^ 3 ≤ A ^ 2 * (3 * E ^ 2) :=
      hcs.trans (mul_le_mul_of_nonneg_left hE2_le (sq_nonneg A))
    have hE2_pos : 0 < E ^ 2 := sq_pos_of_pos hE_pos
    nlinarith
  have hA_ge : (1 / 4 : ℝ) * Real.sqrt s ≤ A := by
    have hsq : ((1 / 4 : ℝ) * Real.sqrt s) ^ 2 ≤ A ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hs_pos.le]; linarith
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq hA_nn] at h1
  have hmono : A ≤ ∑ z, (μ z).toReal * Real.sqrt (∑ i, (d i : ℝ) ^ 2 * bitVal ℝ (z i)) := by
    refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    split_ifs
    · exact le_rfl
    · simp only [zero_mul]; exact mul_nonneg (sq_nonneg _) (bitVal_real_nonneg _)
  have hmin : min s (Real.sqrt s) ≤ Real.sqrt s := min_le_right _ _
  linarith [Real.sqrt_nonneg s]

/-- **Heavy/light square-root lower bound** for integer-weighted i.i.d. Bernoulli sums:
`E[√(∑ d_i^2 B_i)] ≥ (1 / 4) * min s (√s)` where `s = ∑ q * d_i`. -/
lemma heavy_light_sqrt_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (d : ι → ℕ) :
    (1 / 4 : ℝ) * min (∑ i, (q : ℝ) * (d i : ℝ)) (Real.sqrt (∑ i, (q : ℝ) * (d i : ℝ))) ≤
      ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
        Real.sqrt (∑ i, (d i : ℝ) ^ 2 * bitVal ℝ (z i)) := by
  set s := ∑ i, (q : ℝ) * (d i : ℝ)
  have hs_nn : 0 ≤ s := Finset.sum_nonneg fun i _ => mul_nonneg q.property.1 (Nat.cast_nonneg _)
  rcases hs_nn.eq_or_lt with h0 | hs_pos
  · rw [← h0, Real.sqrt_zero, min_self, mul_zero]
    exact Finset.sum_nonneg fun z _ => mul_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _)
  · have hsplit :
        (∑ i ∈ Finset.univ.filter (fun i => Real.sqrt s < (d i : ℝ)), (q : ℝ) * (d i : ℝ)) +
        (∑ i ∈ Finset.univ.filter (fun i => (d i : ℝ) ≤ Real.sqrt s), (q : ℝ) * (d i : ℝ)) = s := by
      have hnot : Finset.univ.filter (fun i => (d i : ℝ) ≤ Real.sqrt s) =
          Finset.univ.filter (fun i => ¬(Real.sqrt s < (d i : ℝ))) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      rw [hnot, Finset.sum_filter_add_sum_filter_not]
    by_cases hH : s / 2 ≤
        ∑ i ∈ Finset.univ.filter (fun i => Real.sqrt s < (d i : ℝ)), (q : ℝ) * (d i : ℝ)
    · by_cases hqH : (1 / 2 : ℝ) ≤ (q : ℝ) *
          (Finset.univ.filter (fun i => Real.sqrt s < (d i : ℝ))).card
      · exact heavy_sqrt_lower_dense q d hqH
      · push Not at hqH; exact heavy_sqrt_lower_sparse q d hH hqH
    · exact light_sqrt_lower q d hs_pos (by linarith)

end HeavyLightSqrt

section CombinatoricsAndExtractorHelpers

variable {Input Seed Output : Type*}

private theorem choose_div_choose_le_exp_small {M D t : ℕ} (ht : 1 ≤ t)
    (hsmall : 4 * (D + t) ≤ 3 * M) :
    (Nat.choose M t : ℝ) / (Nat.choose (M - D) t : ℝ) ≤
      Real.exp (4 * (D : ℝ) * t / M) := by
  have hMpos : (0 : ℝ) < M := by cast_linarith
  have htfac_pos : (0 : ℝ) < Nat.factorial t := by exact_mod_cast Nat.factorial_pos t
  have h1 : (Nat.factorial t : ℝ) * Nat.choose M t = ∏ i ∈ Finset.range t, (M - i : ℝ) := by
    rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    exact Finset.prod_congr rfl fun i hi => Nat.cast_sub (by have := Finset.mem_range.mp hi; omega)
  have h2 : (Nat.factorial t : ℝ) * Nat.choose (M - D) t =
      ∏ i ∈ Finset.range t, (M - D - i : ℝ) := by
    rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [Nat.cast_sub (by omega : i ≤ M - D), Nat.cast_sub (by omega : D ≤ M)]
  have hratio : (Nat.choose M t : ℝ) / (Nat.choose (M - D) t : ℝ) =
      ∏ i ∈ Finset.range t, ((M - i : ℝ) / (M - D - i : ℝ)) := by
    rw [Finset.prod_div_distrib, ← h1, ← h2]
    exact (mul_div_mul_left _ _ htfac_pos.ne').symm
  rw [hratio]
  have hterm (i : ℕ) (hi : i ∈ Finset.range t) :
      (M - i : ℝ) / (M - D - i : ℝ) ≤ Real.exp (4 * (D : ℝ) / M) := by
    have hi' : i < t := Finset.mem_range.mp hi
    have hden_ge : (M : ℝ) / 4 ≤ (M : ℝ) - D - i := by cast_linarith
    have hden_pos : 0 < (M : ℝ) - D - i := by linarith
    have hsplit : (M - i : ℝ) / (M - D - i : ℝ) = 1 + (D : ℝ) / (M - D - i : ℝ) := by
      field_simp [hden_pos.ne']; ring
    rw [hsplit]
    have hfrac : (D : ℝ) / (M - D - i : ℝ) ≤ 4 * (D : ℝ) / M := by
      calc (D : ℝ) / (M - D - i : ℝ)
          ≤ (D : ℝ) / (M / 4) := by gcongr
        _ = 4 * (D : ℝ) / M := by ring
    linarith [Real.add_one_le_exp (4 * (D : ℝ) / M)]
  calc ∏ i ∈ Finset.range t, ((M - i : ℝ) / (M - D - i : ℝ))
      ≤ ∏ _i ∈ Finset.range t, Real.exp (4 * (D : ℝ) / M) := by
        refine Finset.prod_le_prod₀ (fun i hi => ?_) hterm
        have hi' : i < t := Finset.mem_range.mp hi
        exact div_nonneg (by cast_linarith) (by cast_linarith)
    _ = Real.exp (4 * (D : ℝ) * t / M) := by
        rw [Finset.prod_const, Finset.card_range, ← Real.exp_natCast_mul]; congr 1; ring

/-- Ratio of binomial coefficients bounded exponentially under `2 * D ≤ M` and `2 * t ≤ M`. -/
lemma choose_div_choose_le_exp {M D t : ℕ} (ht : 1 ≤ t) (hDM : 2 * D ≤ M) (htM : 2 * t ≤ M) :
    (Nat.choose M t : ℝ) / (Nat.choose (M - D) t : ℝ) ≤
      Real.exp (16 * (D : ℝ) * t / M) := by
  have hMposR : (0 : ℝ) < M := by cast_linarith
  by_cases hsmall : 4 * (D + t) ≤ 3 * M
  · refine (choose_div_choose_le_exp_small ht hsmall).trans (Real.exp_le_exp.mpr ?_)
    have hnn : (0 : ℝ) ≤ (D : ℝ) * t / M := by positivity
    rw [show 4 * (D : ℝ) * t / M = 4 * ((D : ℝ) * t / M) by ring,
      show 16 * (D : ℝ) * t / M = 16 * ((D : ℝ) * t / M) by ring]
    linarith
  · have hM2_lt : (M : ℝ) ≤ 16 * (D : ℝ) * t / M := by
      rw [le_div_iff₀ hMposR]; cast_nlinarith
    have hden_ge1 : (1 : ℝ) ≤ Nat.choose (M - D) t := by
      exact_mod_cast Nat.choose_pos (by omega : t ≤ M - D)
    have hch_le : (Nat.choose M t : ℝ) ≤ (2 : ℝ) ^ M := by
      exact_mod_cast Nat.choose_le_two_pow M t
    have h2_le_exp : (2 : ℝ) ^ M ≤ Real.exp M := by
      calc (2 : ℝ) ^ M ≤ (Real.exp 1) ^ M :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) M
        _ = Real.exp M := by rw [← Real.exp_natCast_mul, mul_one]
    calc (Nat.choose M t : ℝ) / (Nat.choose (M - D) t : ℝ)
        ≤ (Nat.choose M t : ℝ) / 1 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_ge1
      _ = Nat.choose M t := div_one _
      _ ≤ (2 : ℝ) ^ M := hch_le
      _ ≤ Real.exp M := h2_le_exp
      _ ≤ Real.exp (16 * (D : ℝ) * t / M) := Real.exp_le_exp.mpr hM2_lt

/-- Seed multiplicity `d_{x,y} = |{s | ext x s = y}|`. -/
@[expose] def extDeg [Fintype Seed] [DecidableEq Output]
    (ext : Input → Seed → Output) (x : Input) (y : Output) : ℕ :=
  (Finset.univ.filter fun s : Seed => ext x s = y).card

/-- Conditional output probability `extProb ext x y = d_{x,y} / |Seed|`. -/
@[expose] noncomputable def extProb [Fintype Seed] [DecidableEq Output]
    (ext : Input → Seed → Output) (x : Input) (y : Output) : ℝ :=
  (extDeg ext x y : ℝ) / Fintype.card Seed

/-- Uniformity bias `v_x(y) = extProb ext x y - 1 / |Output|`. -/
@[expose] noncomputable def extBias [Fintype Seed] [Fintype Output] [DecidableEq Output]
    (ext : Input → Seed → Output) (x : Input) (y : Output) : ℝ :=
  extProb ext x y - (Fintype.card Output : ℝ)⁻¹

/-- Signed Rademacher distinguisher test `W_x(r) = ∑_y v_x(y) * signVal (r y)`. -/
@[expose] noncomputable def radTest [Fintype Seed] [Fintype Output] [DecidableEq Output]
    (ext : Input → Seed → Output) (x : Input) (r : Output → Bool) : ℝ :=
  ∑ y : Output, extBias ext x y * signVal (r y)

private lemma extProb_eq_map_toReal [Fintype Seed] [Nonempty Seed] [DecidableEq Output]
    (ext : Input → Seed → Output) (x : Input) (y : Output) :
    (((PMF.uniformOfFintype Seed).map fun s => ext x s) y).toReal = extProb ext x y := by
  classical
  rw [toReal_uniformOfFintype_map_apply, Finset.dens_eq_card_div_card, NNRat.cast_div,
    NNRat.cast_natCast, NNRat.cast_natCast, extProb, extDeg]

/-- Row sum of `extDeg` equals `|Seed|`. -/
lemma sum_extDeg [Fintype Seed] [Fintype Output] [DecidableEq Output]
    (ext : Input → Seed → Output) (x : Input) :
    ∑ y : Output, extDeg ext x y = Fintype.card Seed := by
  simp only [extDeg, Finset.card_filter]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one]

/-- Row sum of `extProb` equals `1`. -/
lemma sum_extProb [Fintype Seed] [Nonempty Seed] [Fintype Output] [DecidableEq Output]
    (ext : Input → Seed → Output) (x : Input) :
    ∑ y : Output, extProb ext x y = 1 := by
  have hD : (Fintype.card Seed : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [extProb, ← Finset.sum_div, ← Nat.cast_sum, sum_extDeg, div_self hD]

/-- Image-restricted sum of `extProb` equals `1`. -/
lemma sum_extProb_image [Fintype Seed] [Nonempty Seed] [Finite Output] [DecidableEq Output]
    (ext : Input → Seed → Output) (x : Input) :
    ∑ y ∈ Finset.univ.image (ext x), extProb ext x y = 1 := by
  let _ := Fintype.ofFinite Output
  have hout : ∀ y ∉ Finset.univ.image (ext x), extProb ext x y = 0 := fun y hy => by
    have h0 : extDeg ext x y = 0 := by
      rw [extDeg, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro s _ hs
      exact hy (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, hs⟩)
    simp only [extProb, h0, Nat.cast_zero, zero_div]
  have hsub := Finset.sum_subset (Finset.subset_univ (Finset.univ.image (ext x)))
    (fun y _ hy => hout y hy)
  exact hsub.trans (sum_extProb ext x)

open Classical in
/-- Output probability at `y` of a uniform `A`-source equals `(∑_{x ∈ A} extProb) / |A|`. -/
lemma extDist_apply_toReal [Fintype Seed] [Nonempty Seed] [DecidableEq Output]
    (ext : Input → Seed → Output) (A : Finset Input) (hA : A.Nonempty) (y : Output) :
    (((PMF.uniformOfFinset A hA).bind fun x =>
        (PMF.uniformOfFintype Seed).map fun s => ext x s) y).toReal =
      (A.card : ℝ)⁻¹ * ∑ x ∈ A, extProb ext x y := by
  rw [PMF.bind_apply, tsum_eq_sum (s := A) fun x hx => by
      simp only [PMF.uniformOfFinset_apply, ite_eq_right hx, zero_mul],
    ENNReal.toReal_sum fun x _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ x) (PMF.apply_ne_top _ y)]
  have hsplit : ∑ x ∈ A, ((PMF.uniformOfFinset A hA x) *
        ((PMF.uniformOfFintype Seed).map fun s => ext x s) y).toReal =
      ∑ x ∈ A, (A.card : ℝ)⁻¹ * extProb ext x y :=
    Finset.sum_congr rfl fun x hx => by
      rw [ENNReal.toReal_mul, PMF.uniformOfFinset_apply, ite_eq_left hx,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, extProb_eq_map_toReal]
  rw [hsplit, ← Finset.mul_sum]

/-- Uniform-input output probability at `y` equals `(N * D)⁻¹ * ∑_x d_{x,y}`. -/
lemma uniform_output_toReal_eq [Fintype Input] [Nonempty Input]
    [Fintype Seed] [Nonempty Seed] [DecidableEq Output]
    (ext : Input → Seed → Output) (y : Output) :
    (((PMF.uniformOfFintype Input).bind fun x =>
        (PMF.uniformOfFintype Seed).map fun s => ext x s) y).toReal =
      ((Fintype.card Input : ℝ) * Fintype.card Seed)⁻¹ * ∑ x : Input, (extDeg ext x y : ℝ) := by
  rw [PMF.uniformOfFintype, extDist_apply_toReal ext Finset.univ Finset.univ_nonempty y]
  simp only [Finset.card_univ, extProb, div_eq_mul_inv, ← Finset.sum_mul]
  ring

/-- Centered output count `Z'_y(f) = ∑_x (d_{x,y} - D / M) * bitVal ℝ (f x)`. -/
@[expose] noncomputable def subsetDev [Fintype Input] [Fintype Seed] [Fintype Output]
    [DecidableEq Output] (ext : Input → Seed → Output) (y : Output) (f : Input → Bool) : ℝ :=
  ∑ x : Input, ((extDeg ext x y : ℝ) - (Fintype.card Seed : ℝ) / Fintype.card Output) *
    bitVal ℝ (f x)

/-- Rewrite `subsetDev` as a sum over the selected subset `A = {x | f x = true}`. -/
lemma subsetDev_eq_sum_filter [Fintype Input] [Fintype Seed] [Fintype Output]
    [DecidableEq Output] (ext : Input → Seed → Output) (y : Output) (f : Input → Bool) :
    subsetDev ext y f = ∑ x ∈ Finset.univ.filter (fun x : Input => f x = true),
      ((extDeg ext x y : ℝ) - (Fintype.card Seed : ℝ) / Fintype.card Output) := by
  rw [subsetDev]
  have hpt (x : Input) :
      ((extDeg ext x y : ℝ) - (Fintype.card Seed : ℝ) / Fintype.card Output) * bitVal ℝ (f x) =
      if f x = true then
        (extDeg ext x y : ℝ) - (Fintype.card Seed : ℝ) / Fintype.card Output else 0 := by
    cases f x <;> simp only [bitVal_true, bitVal_false, mul_one, mul_zero, ↓reduceIte,
      Bool.false_eq_true]
  simp_rw [hpt, Finset.sum_ite, Finset.sum_const_zero, add_zero]

/-- Triangle-inequality upper bound `∑_y |Z'_y(f)| ≤ 2 * D * |A|` for any subset indicator `f`. -/
lemma sum_abs_subsetDev_le_trivial [Fintype Input] [Fintype Seed] [Fintype Output]
    [Nonempty Output] [DecidableEq Output] (ext : Input → Seed → Output) (f : Input → Bool) :
    ∑ y : Output, |subsetDev ext y f| ≤
      2 * (Fintype.card Seed : ℝ) * (Finset.univ.filter fun x : Input => f x = true).card := by
  set A := Finset.univ.filter fun x : Input => f x = true
  have h1 (y : Output) : |subsetDev ext y f| ≤
      ∑ x ∈ A, ((extDeg ext x y : ℝ) + (Fintype.card Seed : ℝ) / Fintype.card Output) := by
    rw [subsetDev_eq_sum_filter]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    have hnn1 : (0 : ℝ) ≤ extDeg ext x y := Nat.cast_nonneg _
    have hnn2 : (0 : ℝ) ≤ (Fintype.card Seed : ℝ) / Fintype.card Output := by positivity
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg hnn1, abs_of_nonneg hnn2])
  calc ∑ y : Output, |subsetDev ext y f|
      ≤ ∑ y : Output, ∑ x ∈ A,
          ((extDeg ext x y : ℝ) + (Fintype.card Seed : ℝ) / Fintype.card Output) :=
        Finset.sum_le_sum fun y _ => h1 y
    _ = ∑ x ∈ A, ((∑ y : Output, (extDeg ext x y : ℝ)) +
          ∑ _y : Output, (Fintype.card Seed : ℝ) / Fintype.card Output) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ => Finset.sum_add_distrib
    _ = 2 * (Fintype.card Seed : ℝ) * A.card := by
        have hM0 : (Fintype.card Output : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        have hrow (x : Input) (_ : x ∈ A) : (∑ y : Output, (extDeg ext x y : ℝ)) +
            ∑ _y : Output, (Fintype.card Seed : ℝ) / Fintype.card Output =
              2 * (Fintype.card Seed : ℝ) := by
          rw [← Nat.cast_sum, sum_extDeg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            mul_div_cancel₀ _ hM0]; ring
        rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul]; ring

/-- Plain Chebyshev tail `K * Pr_π[|A| < K] ≤ 2` for `Bern(2 K / N)` subset sampling. -/
lemma bernoulli_card_lt_half_mean_prob [Fintype Input] [DecidableEq Input]
    {K : ℕ} (hK : 1 ≤ K) (hKN : 4 * K ≤ Fintype.card Input) :
    let p : unitInterval := ⟨(2 * (K : ℝ)) / Fintype.card Input, by
      have hN : (4 * K : ℝ) ≤ Fintype.card Input := by exact_mod_cast hKN
      have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
      exact ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩⟩
    (K : ℝ) * ∑ f : Input → Bool, ((PMF.pi fun _ : Input => PMF.coin p) f).toReal *
        (if (Finset.univ.filter fun x => f x = true).card < K then (1 : ℝ) else 0) ≤ 2 := by
  intro p
  set π := PMF.pi fun _ : Input => PMF.coin p
  have hNpos : (0 : ℝ) < Fintype.card Input := by cast_linarith
  have hKpos : (0 : ℝ) < K := by cast_linarith
  have hpN : (p : ℝ) * Fintype.card Input = 2 * K := by dsimp [p]; field_simp [hNpos.ne']
  have hvar := sum_pi_coin_bitVal_var p (fun _ : Input => (1 : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hvar
  have hvar_le : (p : ℝ) * (1 - (p : ℝ)) * Fintype.card Input ≤ 2 * K := by
    have : (p : ℝ) * (1 - (p : ℝ)) * Fintype.card Input = (1 - (p : ℝ)) * (2 * K) := by
      rw [← hpN]; ring
    rw [this]; nlinarith [p.property.1]
  have hpt (f : Input → Bool) :
      (K : ℝ) ^ 2 * (if (Finset.univ.filter fun x => f x = true).card < K then (1 : ℝ) else 0) ≤
        (∑ x : Input, (bitVal ℝ (f x) - (p : ℝ))) ^ 2 := by
    have hcard : ∑ x : Input, (bitVal ℝ (f x) - (p : ℝ)) =
        ((Finset.univ.filter fun x => f x = true).card : ℝ) - 2 * K := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm, hpN,
        Finset.card_filter, Nat.cast_sum]
      congr 1; exact Finset.sum_congr rfl fun x _ => by
        cases f x <;> simp only [bitVal_true, bitVal_false] <;> norm_num
    by_cases hlt : (Finset.univ.filter fun x => f x = true).card < K
    · rw [ite_eq_left hlt, mul_one, hcard]; cast_nlinarith
    · rw [ite_eq_right hlt, mul_zero]; exact sq_nonneg _
  have hcheb : (K : ℝ) ^ 2 * ∑ f : Input → Bool, (π f).toReal *
      (if (Finset.univ.filter fun x => f x = true).card < K then (1 : ℝ) else 0) ≤ 2 * K := by
    calc (K : ℝ) ^ 2 * ∑ f, (π f).toReal *
            (if (Finset.univ.filter fun x => f x = true).card < K then (1 : ℝ) else 0)
        = ∑ f, (π f).toReal * ((K : ℝ) ^ 2 *
            (if (Finset.univ.filter fun x => f x = true).card < K then (1 : ℝ) else 0)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ => by ring
      _ ≤ ∑ f, (π f).toReal * (∑ x : Input, (bitVal ℝ (f x) - (p : ℝ))) ^ 2 :=
          Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (hpt f) ENNReal.toReal_nonneg
      _ ≤ 2 * K := hvar.le.trans hvar_le
  nlinarith

/-- Comparing centered and uncentered degree `L²` norms under `2 * D ≤ M`. -/
lemma sqrt_extDeg_le_two_mul_centered [Fintype Input] [Fintype Seed] [Fintype Output]
    [Nonempty Output] [DecidableEq Output] (ext : Input → Seed → Output)
    (hDM : 2 * Fintype.card Seed ≤ Fintype.card Output) (y : Output) (z : Input → Bool) :
    (1 / 2 : ℝ) * Real.sqrt (∑ x : Input, (extDeg ext x y : ℝ) ^ 2 * bitVal ℝ (z x)) ≤
      Real.sqrt (∑ x : Input,
        ((extDeg ext x y : ℝ) - (Fintype.card Seed : ℝ) / Fintype.card Output) ^ 2 *
          bitVal ℝ (z x)) := by
  have hDM' : (2 * Fintype.card Seed : ℝ) ≤ Fintype.card Output := by exact_mod_cast hDM
  have hMpos : (0 : ℝ) < Fintype.card Output := by cast_linarith [Fintype.card_pos (α := Output)]
  have hc_le : (Fintype.card Seed : ℝ) / Fintype.card Output ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hMpos (by norm_num)]; linarith
  have hpt (x : Input) :
      ((1 / 4 : ℝ) * (extDeg ext x y : ℝ) ^ 2) * bitVal ℝ (z x) ≤
        ((extDeg ext x y : ℝ) - (Fintype.card Seed : ℝ) / Fintype.card Output) ^ 2 *
          bitVal ℝ (z x) := by
    refine mul_le_mul_of_nonneg_right ?_ (bitVal_real_nonneg _)
    rcases Nat.eq_zero_or_pos (extDeg ext x y) with h0 | hpos
    · rw [h0]; norm_num; positivity
    · cast_nlinarith
  have hsum : (1 / 4 : ℝ) * ∑ x : Input, (extDeg ext x y : ℝ) ^ 2 * bitVal ℝ (z x) ≤
      ∑ x : Input, ((extDeg ext x y : ℝ) - (Fintype.card Seed : ℝ) / Fintype.card Output) ^ 2 *
        bitVal ℝ (z x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    calc (1 / 4 : ℝ) * ((extDeg ext x y : ℝ) ^ 2 * bitVal ℝ (z x))
        = ((1 / 4 : ℝ) * (extDeg ext x y : ℝ) ^ 2) * bitVal ℝ (z x) := by ring
      _ ≤ _ := hpt x
  have hsqrt := Real.sqrt_le_sqrt hsum
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 4),
    show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hsqrt
  exact hsqrt

/-- Minimum comparison `√u / √2 ≤ min u (√u)` for `u ≥ 1 / 2`. -/
lemma min_ge_sqrt_div_sqrt_two {u : ℝ} (hu : 1 / 2 ≤ u) :
    Real.sqrt u / Real.sqrt 2 ≤ min u (Real.sqrt u) := by
  apply le_min
  · have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    rw [div_le_iff₀ hsqrt2]
    have hsq : (Real.sqrt u) ^ 2 ≤ (u * Real.sqrt 2) ^ 2 := by
      rw [Real.sq_sqrt (by linarith), mul_pow, Real.sq_sqrt (by norm_num)]
      nlinarith
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (Real.sqrt_nonneg _), Real.sqrt_sq (by positivity)] at h1
  · exact div_le_self (Real.sqrt_nonneg u) (Real.one_le_sqrt.mpr (by norm_num))

end CombinatoricsAndExtractorHelpers

end Cslib.Probability.RTBounds
