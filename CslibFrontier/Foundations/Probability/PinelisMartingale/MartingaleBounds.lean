/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Probability.PinelisMartingale.Smoothness
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Martingale.Basic

import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Probability.Process.HittingTime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximal martingale tail inequalities in `(2, D)`-smooth Banach spaces

Proves Theorems 3.1, 3.3 (corrected Bernstein denominator `B² + Γ r + B √(B² + 2 Γ r)`),
3.4 (Bennett), and 3.5 (Hoeffding) from [Pinelis1994], together with `L^q` (`q ≥ 2`) martingale
specializations.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped ENNReal Topology

namespace Cslib.ForMathlib.Probability

open PinelisInternal

/-! ### Maximal exponential, Bernstein, Bennett, and Hoeffding bounds -/

private lemma cosh_ge_half_exp (t : ℝ) : exp t / 2 ≤ cosh t := by
  rw [Real.cosh_eq]
  have := (Real.exp_pos (-t)).le
  linarith

private noncomputable def normHittingTime {Ω E : Type*} [NormedAddCommGroup E]
    (M : ℕ → Ω → E) (r : ℝ) (n : ℕ) (ω : Ω) : ℕ :=
  Function.hittingBtwn (fun i => ‖M i ω‖) (Set.Ici r) 0 n

private lemma isStoppingTime_normHittingTime {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → E}
    (hM : StronglyAdapted ℱ M) (r : ℝ) (n : ℕ) :
    IsStoppingTime ℱ (fun ω => (normHittingTime M r n ω : WithTop ℕ)) :=
  Adapted.isStoppingTime_hittingBtwn (u := fun k ω => ‖M k ω‖)
    (fun k => (continuous_norm.comp_stronglyMeasurable (hM k)).measurable) measurableSet_Ici

@[simp]
private lemma untopA_coe_nat (a : ℕ) : (a : WithTop ℕ).untopA = a := by
  rw [Nat.cast_withTop, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]

@[simp]
private lemma min_coe_untopA (a b : ℕ) :
    (min (a : WithTop ℕ) (b : WithTop ℕ)).untopA = min a b := by
  rcases le_total a b with h | h
  · have h' : (a : WithTop ℕ) ≤ b := Nat.cast_le.mpr h
    rw [min_eq_left h', untopA_coe_nat, min_eq_left h]
  · have h' : (b : WithTop ℕ) ≤ a := Nat.cast_le.mpr h
    rw [min_eq_right h', untopA_coe_nat, min_eq_right h]

private lemma prod_one_le_of_one_le {n : ℕ} {f : ℕ → ℝ} (hf : ∀ j ∈ Finset.range n, 1 ≤ f j) :
    1 ≤ ∏ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ]
    have h1 := ih fun j hj =>
      hf j (Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans (Nat.lt_succ_self k)))
    have h2 := hf k (Finset.mem_range.mpr (Nat.lt_succ_self k))
    nlinarith

private lemma stopped_diff_eq_indicator {Ω E : Type*} [NormedAddCommGroup E]
    (M : ℕ → Ω → E) (τ : Ω → ℕ) (k : ℕ) :
    (fun ω => stoppedProcess M (fun ω' => (τ ω' : WithTop ℕ)) (k + 1) ω -
        stoppedProcess M (fun ω' => (τ ω' : WithTop ℕ)) k ω) =
      Set.indicator {ω | (k : WithTop ℕ) < (τ ω : WithTop ℕ)}
        (fun ω => M (k + 1) ω - M k ω) := by
  ext ω
  simp only [stoppedProcess, Set.indicator_apply, Set.mem_ofPred_eq, Nat.cast_lt]
  split_ifs with h
  · have hk1 : ((k + 1 : ℕ) : WithTop ℕ) ≤ (τ ω : WithTop ℕ) := by exact_mod_cast h
    have hk0 : (k : WithTop ℕ) ≤ (τ ω : WithTop ℕ) := by exact_mod_cast h.le
    simp only [Nat.cast_withTop] at hk1 hk0 ⊢
    simp only [min_eq_left hk1, min_eq_left hk0,
      WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  · have hle : τ ω ≤ k := not_lt.mp h
    have hk1 : (τ ω : WithTop ℕ) ≤ ((k + 1 : ℕ) : WithTop ℕ) := by
      exact_mod_cast hle.trans (Nat.le_succ k)
    have hk0 : (τ ω : WithTop ℕ) ≤ (k : WithTop ℕ) := by exact_mod_cast hle
    simp only [Nat.cast_withTop] at hk1 hk0 ⊢
    simp only [min_eq_right hk1, min_eq_right hk0,
      WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe, sub_self]

private lemma cosh_stopped_le_of_lt {Ω E : Type*} [NormedAddCommGroup E]
    (M : ℕ → Ω → E) {lam r : ℝ} (hlam : 0 ≤ lam) (hr : 0 ≤ r) (n k : ℕ) {ω : Ω}
    (hlt : k < normHittingTime M r n ω) :
    let M' := stoppedProcess M (fun ω' => (normHittingTime M r n ω' : WithTop ℕ))
    cosh (lam * ‖M' k ω‖) ≤ cosh (lam * r) := by
  intro M'
  have hnot : ‖M k ω‖ < r :=
    not_le.mp (Function.notMem_of_lt_hittingBtwn (Nat.zero_le k) hlt)
  have hM' : M' k ω = M k ω := by simp [M', stoppedProcess, hlt.le, untopA_coe_nat]
  rw [hM', Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg hlam (norm_nonneg _)),
    abs_of_nonneg (mul_nonneg hlam hr)]
  exact mul_le_mul_of_nonneg_left hnot.le hlam

private lemma cosh_stopped_norm_le_sum {Ω E : Type*} [NormedAddCommGroup E]
    (M : ℕ → Ω → E) {lam r : ℝ} (hlam : 0 ≤ lam) (hr : 0 ≤ r) (n : ℕ)
    {ω : Ω} (h0 : M 0 ω = 0) :
    let M' := stoppedProcess M (fun ω' => (normHittingTime M r n ω' : WithTop ℕ))
    ∀ k ≤ n, cosh (lam * ‖M' k ω‖) ≤
      cosh (lam * r) * (1 + ∑ j ∈ Finset.range k, exp (lam * ‖M (j + 1) ω - M j ω‖)) := by
  intro M' k _
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range k, exp (lam * ‖M (j + 1) ω - M j ω‖) :=
    Finset.sum_nonneg fun _ _ => (exp_pos _).le
  by_cases hlt : k < normHittingTime M r n ω
  · exact (cosh_stopped_le_of_lt M hlam hr n k hlt).trans
      (le_mul_of_one_le_right (Real.cosh_pos _).le (by linarith))
  · have hle : normHittingTime M r n ω ≤ k := not_lt.mp hlt
    have hM' : M' k ω = M (normHittingTime M r n ω) ω := by
      simp [M', stoppedProcess, hle, untopA_coe_nat]
    cases ht : normHittingTime M r n ω with
    | zero =>
      have hc1 : 1 ≤ cosh (lam * r) := by
        rw [← Real.cosh_zero, Real.cosh_le_cosh, abs_zero, abs_of_nonneg (mul_nonneg hlam hr)]
        exact mul_nonneg hlam hr
      rw [hM', ht, h0, norm_zero, mul_zero, Real.cosh_zero]
      nlinarith
    | succ j =>
      have hjk : j < k := by rw [ht] at hle; exact hle
      have hjlt : j < normHittingTime M r n ω := by rw [ht]; exact Nat.lt_succ_self j
      have hnot : ‖M j ω‖ < r :=
        not_le.mp (Function.notMem_of_lt_hittingBtwn (Nat.zero_le j) hjlt)
      have hnorm : ‖M' k ω‖ ≤ r + ‖M (j + 1) ω - M j ω‖ := by
        rw [hM', ht]
        calc ‖M (j + 1) ω‖ = ‖M j ω + (M (j + 1) ω - M j ω)‖ := by simp
          _ ≤ ‖M j ω‖ + ‖M (j + 1) ω - M j ω‖ := norm_add_le _ _
          _ ≤ r + ‖M (j + 1) ω - M j ω‖ := by linarith
      have hc : cosh (lam * ‖M' k ω‖) ≤
          cosh (lam * r) * exp (lam * ‖M (j + 1) ω - M j ω‖) := by
        calc cosh (lam * ‖M' k ω‖) ≤ cosh (lam * (r + ‖M (j + 1) ω - M j ω‖)) := by
              rw [Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg hlam (norm_nonneg _)),
                abs_of_nonneg (mul_nonneg hlam (add_nonneg hr (norm_nonneg _)))]
              exact mul_le_mul_of_nonneg_left hnorm hlam
          _ = cosh (lam * r + lam * ‖M (j + 1) ω - M j ω‖) := by ring_nf
          _ ≤ cosh (lam * r) * exp (lam * ‖M (j + 1) ω - M j ω‖) :=
              cosh_add_le_cosh_mul_exp (mul_nonneg hlam hr) (mul_nonneg hlam (norm_nonneg _))
      have hmem : exp (lam * ‖M (j + 1) ω - M j ω‖) ≤
          1 + ∑ i ∈ Finset.range k, exp (lam * ‖M (i + 1) ω - M i ω‖) := by
        have hsingle := Finset.single_le_sum (f := fun i => exp (lam * ‖M (i + 1) ω - M i ω‖))
          (fun i _ => (exp_pos _).le) (Finset.mem_range.mpr hjk)
        linarith
      exact hc.trans (mul_le_mul_of_nonneg_left hmem (Real.cosh_pos _).le)

private lemma integrable_sum_range_exp {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup E]
    (M : ℕ → Ω → E) (lam r : ℝ) (n : ℕ)
    (hexp : ∀ j < n, Integrable (fun ω => exp (lam * ‖M (j + 1) ω - M j ω‖)) P) :
    ∀ k ≤ n, Integrable (fun ω =>
      cosh (lam * r) * (1 + ∑ j ∈ Finset.range k, exp (lam * ‖M (j + 1) ω - M j ω‖))) P := by
  have hsum : ∀ k ≤ n, Integrable (fun ω => ∑ j ∈ Finset.range k,
      exp (lam * ‖M (j + 1) ω - M j ω‖)) P := fun k hk => by
    induction k with
    | zero => simp
    | succ k ih =>
      simp_rw [Finset.sum_range_succ]
      exact (ih (Nat.le_of_succ_le hk)).add (hexp k hk)
  exact fun k hk => ((integrable_const 1).add (hsum k hk)).const_mul _

private lemma cosh_stopped_integrable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → E} (hM : Martingale M ℱ P)
    (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0) {lam r : ℝ} (hlam : 0 ≤ lam) (hr : 0 ≤ r) (n : ℕ)
    (hexp : ∀ j < n, Integrable (fun ω => exp (lam * ‖M (j + 1) ω - M j ω‖)) P) :
    let M' := stoppedProcess M (fun ω' => (normHittingTime M r n ω' : WithTop ℕ))
    (∀ k ≤ n, Integrable (fun ω => cosh (lam * ‖M' k ω‖)) P) ∧
      (∀ k < n, Integrable (fun ω =>
        cosh (lam * ‖M' k ω‖) * exp (lam * ‖M' (k + 1) ω - M' k ω‖)) P) := by
  intro M'
  have hM'_sm : ∀ k, StronglyMeasurable[ℱ k] (M' k) := fun k =>
    hM.stronglyAdapted.stoppedProcess_of_discrete
      (isStoppingTime_normHittingTime hM.stronglyAdapted r n) k
  have hint_sum := integrable_sum_range_exp M lam r n hexp
  refine ⟨fun k hk => (hint_sum k hk).mono' ((Real.continuous_cosh.comp
      (continuous_const.mul continuous_norm)).comp_stronglyMeasurable
      ((hM'_sm k).mono (ℱ.le k))).aestronglyMeasurable ?_, fun k hk =>
      (hint_sum (k + 1) hk).mono' ?_ ?_⟩
  · filter_upwards [hM0] with ω h0
    rw [Real.norm_of_nonneg (Real.cosh_pos _).le]
    exact cosh_stopped_norm_le_sum M hlam hr n h0 k hk
  · exact ((Real.continuous_cosh.comp
        (continuous_const.mul continuous_norm)).comp_stronglyMeasurable
        ((hM'_sm k).mono (ℱ.le k))).aestronglyMeasurable.mul
      ((Real.continuous_exp.comp (continuous_const.mul continuous_norm)).comp_stronglyMeasurable
        (((hM'_sm (k + 1)).mono (ℱ.le (k + 1))).sub
          ((hM'_sm k).mono (ℱ.le k)))).aestronglyMeasurable
  · filter_upwards [hM0] with ω h0
    have hd := congrFun (stopped_diff_eq_indicator M (normHittingTime M r n) k) ω
    rw [Real.norm_of_nonneg (mul_nonneg (Real.cosh_pos _).le (exp_pos _).le), hd]
    by_cases hlt : k < normHittingTime M r n ω
    · have hhc : cosh (lam * ‖M' k ω‖) ≤ cosh (lam * r) :=
        cosh_stopped_le_of_lt M hlam hr n k hlt
      have hmem : exp (lam * ‖M (k + 1) ω - M k ω‖) ≤
          1 + ∑ j ∈ Finset.range (k + 1), exp (lam * ‖M (j + 1) ω - M j ω‖) := by
        have := Finset.single_le_sum (f := fun j => exp (lam * ‖M (j + 1) ω - M j ω‖))
          (fun j _ => (exp_pos _).le) (Finset.mem_range.mpr (Nat.lt_succ_self k))
        linarith [Finset.sum_nonneg (s := Finset.range (k + 1))
          fun j _ => (exp_pos (lam * ‖M (j + 1) ω - M j ω‖)).le]
      have hmem_s : ω ∈ {ω | (k : WithTop ℕ) < (normHittingTime M r n ω : WithTop ℕ)} := by
        simpa [Nat.cast_lt] using hlt
      rw [Set.indicator_of_mem hmem_s]
      exact mul_le_mul hhc hmem (exp_pos _).le (Real.cosh_pos _).le
    · rw [Set.indicator_of_notMem (by simpa [Nat.cast_lt] using hlt), norm_zero, mul_zero,
        exp_zero, mul_one]
      have hle_sum : ∑ j ∈ Finset.range k, exp (lam * ‖M (j + 1) ω - M j ω‖) ≤
          ∑ j ∈ Finset.range (k + 1), exp (lam * ‖M (j + 1) ω - M j ω‖) := by
        rw [Finset.sum_range_succ]; linarith [(exp_pos (lam * ‖M (k + 1) ω - M k ω‖)).le]
      exact (cosh_stopped_norm_le_sum M hlam hr n h0 k hk.le).trans
        (mul_le_mul_of_nonneg_left (by linarith) (Real.cosh_pos _).le)

private lemma stopped_inv_prod_integrable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → E} (hM : Martingale M ℱ P)
    {lam r : ℝ} (n : ℕ) {e : ℕ → Ω → ℝ}
    (he_sm : ∀ j < n, StronglyMeasurable[ℱ j] (e j)) {k : ℕ} (hk : k ≤ n)
    (hcosh : Integrable (fun ω =>
      cosh (lam * ‖stoppedProcess M
        (fun ω' => (normHittingTime M r n ω' : WithTop ℕ)) k ω‖)) P) :
    Integrable (fun ω => (∏ j ∈ Finset.range k, (1 + max (e j ω) 0))⁻¹ *
      cosh (lam * ‖stoppedProcess M
        (fun ω' => (normHittingTime M r n ω' : WithTop ℕ)) k ω‖)) P := by
  have hτ := isStoppingTime_normHittingTime hM.stronglyAdapted r n
  have hP_ge1 : ∀ ω, 1 ≤ ∏ j ∈ Finset.range k, (1 + max (e j ω) 0) := fun ω =>
    prod_one_le_of_one_le fun j _ => by linarith [le_max_right (e j ω) 0]
  have hP_sm : StronglyMeasurable (fun ω => ∏ j ∈ Finset.range k, (1 + max (e j ω) 0)) :=
    Finset.stronglyMeasurable_fun_prod _ fun j hj => stronglyMeasurable_const.add
      (((continuous_id.max continuous_const).comp_stronglyMeasurable
        (he_sm j ((Finset.mem_range.mp hj).trans_le hk))).mono (ℱ.le j))
  refine hcosh.mono' ((hP_sm.measurable.inv.stronglyMeasurable).mul
    ((Real.continuous_cosh.comp (continuous_const.mul continuous_norm)).comp_stronglyMeasurable
    ((hM.stronglyAdapted.stoppedProcess_of_discrete hτ k).mono
      (ℱ.le k)))).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (by linarith [hP_ge1 ω]))
    (Real.cosh_pos _).le)]
  exact mul_le_of_le_one_left (Real.cosh_pos _).le (inv_le_one_of_one_le₀ (hP_ge1 ω))

private lemma stopped_cosh_inv_prod_step {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → E} (hM : Martingale M ℱ P)
    {lam r : ℝ} (n : ℕ) {e : ℕ → Ω → ℝ}
    (he_sm : ∀ j < n, StronglyMeasurable[ℱ j] (e j))
    (he_nn : ∀ j < n, ∀ᵐ ω ∂P, 0 ≤ e j ω)
    (hstep : ∀ j < n, ∀ (x : Ω → E) (s : Set Ω),
      StronglyMeasurable[ℱ j] x → MeasurableSet[ℱ j] s →
      Integrable (fun ω => cosh (lam * ‖x ω‖)) P →
      Integrable (fun ω =>
        cosh (lam * ‖x ω‖) * exp (lam * ‖s.indicator (fun ω' => M (j + 1) ω' - M j ω') ω‖)) P →
      (∀ ω ∈ s, ‖x ω‖ ≤ r) →
      P[fun ω => cosh (lam * ‖x ω + s.indicator (fun ω' => M (j + 1) ω' - M j ω') ω‖) | ℱ j] ≤ᵐ[P]
        fun ω => (1 + e j ω) * cosh (lam * ‖x ω‖)) :
    let M' := stoppedProcess M (fun ω' => (normHittingTime M r n ω' : WithTop ℕ))
    let Pprod : ℕ → Ω → ℝ := fun k ω => ∏ j ∈ Finset.range k, (1 + max (e j ω) 0)
    (∀ k ≤ n, Integrable (fun ω => cosh (lam * ‖M' k ω‖)) P) →
    (∀ k < n, Integrable (fun ω =>
      cosh (lam * ‖M' k ω‖) * exp (lam * ‖M' (k + 1) ω - M' k ω‖)) P) →
    ∀ k < n,
      ∫ ω, (Pprod (k + 1) ω)⁻¹ * cosh (lam * ‖M' (k + 1) ω‖) ∂P ≤
        ∫ ω, (Pprod k ω)⁻¹ * cosh (lam * ‖M' k ω‖) ∂P := by
  intro M' Pprod hcosh_int hprod_int k hk
  have hτ := isStoppingTime_normHittingTime hM.stronglyAdapted r n
  have hP_ge1 : ∀ m ω, 1 ≤ Pprod m ω := fun m ω =>
    prod_one_le_of_one_le fun j _ => by linarith [le_max_right (e j ω) 0]
  have hP_sm : StronglyMeasurable[ℱ k] (fun ω => (Pprod (k + 1) ω)⁻¹) := by
    have h1 : StronglyMeasurable[ℱ k] (Pprod (k + 1)) :=
      Finset.stronglyMeasurable_fun_prod _ fun j hj => by
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        exact stronglyMeasurable_const.add
          (((continuous_id.max continuous_const).comp_stronglyMeasurable
            (he_sm j (hjk.trans_lt hk))).mono (ℱ.mono hjk))
    exact h1.measurable.inv.stronglyMeasurable
  let s : Set Ω := {ω | (k : WithTop ℕ) < (normHittingTime M r n ω : WithTop ℕ)}
  have hs_meas : MeasurableSet[ℱ k] s := by
    rw [show s = {ω | (normHittingTime M r n ω : WithTop ℕ) ≤ (k : WithTop ℕ)}ᶜ from
      Set.ext fun ω => by simp [s, not_le]]
    exact (hτ k).compl
  have hs_bd : ∀ ω ∈ s, ‖M' k ω‖ ≤ r := fun ω hω => by
    have hlt : k < normHittingTime M r n ω := by simpa [s] using hω
    have hM' : M' k ω = M k ω := by simp [M', stoppedProcess, hlt.le, untopA_coe_nat]
    exact hM' ▸ (not_le.mp (Function.notMem_of_lt_hittingBtwn (Nat.zero_le k) hlt)).le
  have hprod_k : Integrable (fun ω => cosh (lam * ‖M' k ω‖) *
      exp (lam * ‖s.indicator (fun ω' => M (k + 1) ω' - M k ω') ω‖)) P :=
    (hprod_int k hk).congr (Filter.Eventually.of_forall fun ω => by
      dsimp only [M', s]
      rw [congrFun (stopped_diff_eq_indicator M (normHittingTime M r n) k) ω])
  have hstep_k := hstep k hk (M' k) s (hM.stronglyAdapted.stoppedProcess_of_discrete hτ k)
    hs_meas (hcosh_int k hk.le) hprod_k hs_bd
  have hsum_fn :
      (fun ω => cosh (lam * ‖M' k ω + s.indicator (fun ω' => M (k + 1) ω' - M k ω') ω‖)) =
      fun ω => cosh (lam * ‖M' (k + 1) ω‖) := funext fun ω => by
    dsimp only [M', s]
    rw [← congrFun (stopped_diff_eq_indicator M (normHittingTime M r n) k) ω, add_sub_cancel]
  rw [hsum_fn] at hstep_k
  have hGk1 := stopped_inv_prod_integrable hM n he_sm (k := k + 1) hk (hcosh_int (k + 1) hk)
  have hGk := stopped_inv_prod_integrable hM n he_sm (k := k) hk.le (hcosh_int k hk.le)
  have hpull := condExp_mul_of_stronglyMeasurable_left (m := ℱ k) (mΩ := mΩ) (μ := P)
    hP_sm hGk1 (hcosh_int (k + 1) hk)
  have hle_cond : P[fun ω => (Pprod (k + 1) ω)⁻¹ * cosh (lam * ‖M' (k + 1) ω‖) | ℱ k] ≤ᵐ[P]
      fun ω => (Pprod k ω)⁻¹ * cosh (lam * ‖M' k ω‖) := by
    filter_upwards [hpull, hstep_k, he_nn k hk] with ω hp1 hp2 hnn
    change P[fun ω => (Pprod (k + 1) ω)⁻¹ * cosh (lam * ‖M' (k + 1) ω‖) | ℱ k] ω =
      (Pprod (k + 1) ω)⁻¹ * P[fun ω => cosh (lam * ‖M' (k + 1) ω‖) | ℱ k] ω at hp1
    rw [hp1]
    have hmul := mul_le_mul_of_nonneg_left hp2
      (inv_nonneg.mpr (show 0 ≤ Pprod (k + 1) ω by linarith [hP_ge1 (k + 1) ω]))
    have hPr : Pprod (k + 1) ω = Pprod k ω * (1 + e k ω) := by
      simp only [Pprod, Finset.prod_range_succ, max_eq_left hnn]
    refine hmul.trans_eq ?_
    rw [hPr, mul_inv, mul_assoc, inv_mul_cancel_left₀ (by linarith)]
  exact (integral_condExp (ℱ.le k)).symm.trans_le
    (integral_mono_ae integrable_condExp hGk hle_cond)

private lemma markov_cosh_stopped_tail_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup E] (M : ℕ → Ω → E)
    (n : ℕ) {lam r K : ℝ} (hlam : 0 ≤ lam) (hr : 0 ≤ r) (hK0 : 0 ≤ K)
    (hcosh : Integrable (fun ω =>
      cosh (lam * ‖stoppedProcess M
        (fun ω' => (normHittingTime M r n ω' : WithTop ℕ)) n ω‖)) P)
    (hInt : ∫ ω, cosh (lam * ‖stoppedProcess M
      (fun ω' => (normHittingTime M r n ω' : WithTop ℕ)) n ω‖) ∂P ≤ K) :
    P.real {ω | ∃ k ≤ n, r ≤ ‖M k ω‖} ≤ 2 * exp (-lam * r) * K := by
  let M' := stoppedProcess M (fun ω' => (normHittingTime M r n ω' : WithTop ℕ))
  have hsub : {ω | ∃ k ≤ n, r ≤ ‖M k ω‖} ⊆ {ω | cosh (lam * r) ≤ cosh (lam * ‖M' n ω‖)} := by
    rintro ω ⟨k, hkn, hkr⟩
    have hit := Function.hittingBtwn_mem (f := fun i => ‖M i ω‖)
      ⟨k, ⟨Nat.zero_le k, hkn⟩, show (fun i => ‖M i ω‖) k ∈ Set.Ici r from hkr⟩
    have hτn : normHittingTime M r n ω ≤ n :=
      Function.hittingBtwn_le (f := fun i => ‖M i ω‖) (Set.Ici r) 0 n
    have hM'n : M' n ω = M (normHittingTime M r n ω) ω := by
      dsimp only [M']; simp [stoppedProcess, hτn, untopA_coe_nat]
    simp only [Set.mem_ofPred_eq, hM'n, Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg hlam hr),
      abs_of_nonneg (mul_nonneg hlam (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left hit hlam
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => (Real.cosh_pos _).le)
    hcosh (cosh (lam * r))
  have hc_pos : 0 < cosh (lam * r) := Real.cosh_pos _
  have hinv_le : (cosh (lam * r))⁻¹ ≤ 2 * exp (-lam * r) := by
    rw [show -lam * r = -(lam * r) by ring, Real.exp_neg]
    exact (inv_anti₀ (div_pos (exp_pos _) zero_lt_two) (cosh_ge_half_exp (lam * r))).trans_eq
      (by ring)
  have hmeas_le : P.real {ω | ∃ k ≤ n, r ≤ ‖M k ω‖} ≤ K * (cosh (lam * r))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hc_pos, mul_comm]
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hc_pos.le).trans (hmarkov.trans hInt)
  exact (hmeas_le.trans (mul_le_mul_of_nonneg_left hinv_le hK0)).trans_eq (by ring)

private lemma stopped_cosh_maximal_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → E} (hM : Martingale M ℱ P)
    (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0) (n : ℕ) {lam r : ℝ} (hlam : 0 ≤ lam) (hr : 0 ≤ r)
    {e : ℕ → Ω → ℝ} {K : ℝ} (he_sm : ∀ j < n, StronglyMeasurable[ℱ j] (e j))
    (he_nn : ∀ j < n, ∀ᵐ ω ∂P, 0 ≤ e j ω)
    (hK : ∀ᵐ ω ∂P, ∏ j ∈ Finset.range n, (1 + e j ω) ≤ K)
    (hexp : ∀ j < n, Integrable (fun ω => exp (lam * ‖M (j + 1) ω - M j ω‖)) P)
    (hstep : ∀ j < n, ∀ (x : Ω → E) (s : Set Ω),
      StronglyMeasurable[ℱ j] x → MeasurableSet[ℱ j] s →
      Integrable (fun ω => cosh (lam * ‖x ω‖)) P →
      Integrable (fun ω =>
        cosh (lam * ‖x ω‖) * exp (lam * ‖s.indicator (fun ω' => M (j + 1) ω' - M j ω') ω‖)) P →
      (∀ ω ∈ s, ‖x ω‖ ≤ r) →
      P[fun ω => cosh (lam * ‖x ω + s.indicator (fun ω' => M (j + 1) ω' - M j ω') ω‖) | ℱ j] ≤ᵐ[P]
        fun ω => (1 + e j ω) * cosh (lam * ‖x ω‖)) :
    P.real {ω | ∃ k ≤ n, r ≤ ‖M k ω‖} ≤ 2 * exp (-lam * r) * K := by
  let M' := stoppedProcess M (fun ω' => (normHittingTime M r n ω' : WithTop ℕ))
  let Pprod : ℕ → Ω → ℝ := fun k ω => ∏ j ∈ Finset.range k, (1 + max (e j ω) 0)
  obtain ⟨hcosh_int, hprod_int⟩ := cosh_stopped_integrable hM hM0 hlam hr n hexp
  have hG_mono := stopped_cosh_inv_prod_step hM n he_sm he_nn hstep hcosh_int hprod_int
  have hGn_le : ∫ ω, (Pprod n ω)⁻¹ * cosh (lam * ‖M' n ω‖) ∂P ≤ 1 := by
    have hind : ∀ k ≤ n, ∫ ω, (Pprod k ω)⁻¹ * cosh (lam * ‖M' k ω‖) ∂P ≤
        ∫ ω, (Pprod 0 ω)⁻¹ * cosh (lam * ‖M' 0 ω‖) ∂P := fun k hk => by
      induction k with
      | zero => exact le_rfl
      | succ k ih => exact (hG_mono k hk).trans (ih (Nat.le_of_succ_le hk))
    have hG0 : ∫ ω, (Pprod 0 ω)⁻¹ * cosh (lam * ‖M' 0 ω‖) ∂P = 1 := by
      have hae : (fun ω => (Pprod 0 ω)⁻¹ * cosh (lam * ‖M' 0 ω‖)) =ᵐ[P] fun _ => (1 : ℝ) := by
        filter_upwards [hM0] with ω h0
        simp [Pprod, M', stoppedProcess, h0]
      rw [integral_congr_ae hae, integral_const, smul_eq_mul, probReal_univ, mul_one]
    exact (hind n le_rfl).trans_eq hG0
  have hae_e : ∀ᵐ ω ∂P, ∀ j ∈ Finset.range n, max (e j ω) 0 = e j ω ∧ 0 ≤ e j ω :=
    (ae_ball_iff (Finset.finite_toSet _).countable).mpr fun j hj => by
      filter_upwards [he_nn j (Finset.mem_range.mp hj)] with ω hω
      exact ⟨max_eq_left hω, hω⟩
  have hK1 : 1 ≤ K := by
    obtain ⟨ω, hω1, hω2⟩ := (hae_e.and hK).exists
    have h1 : 1 ≤ ∏ j ∈ Finset.range n, (1 + e j ω) :=
      prod_one_le_of_one_le fun j hj => by linarith [(hω1 j hj).2]
    linarith
  have hP_ge1 : ∀ ω, 1 ≤ Pprod n ω := fun ω =>
    prod_one_le_of_one_le fun j _ => by linarith [le_max_right (e j ω) 0]
  have hG_int_n := (stopped_inv_prod_integrable hM n he_sm le_rfl (hcosh_int n le_rfl)).const_mul K
  have hGn_int_K : ∫ ω, cosh (lam * ‖M' n ω‖) ∂P ≤ K := by
    have hle : (fun ω => cosh (lam * ‖M' n ω‖)) ≤ᵐ[P]
        fun ω => K * ((Pprod n ω)⁻¹ * cosh (lam * ‖M' n ω‖)) := by
      filter_upwards [hae_e, hK] with ω hωe hωK
      have hP_eq : Pprod n ω = ∏ j ∈ Finset.range n, (1 + e j ω) :=
        Finset.prod_congr rfl fun j hj => by simp [(hωe j hj).1]
      have hP_pos : 0 < Pprod n ω := by linarith [hP_ge1 ω]
      calc cosh (lam * ‖M' n ω‖)
          = Pprod n ω * ((Pprod n ω)⁻¹ * cosh (lam * ‖M' n ω‖)) := by field_simp [hP_pos.ne']
        _ ≤ K * ((Pprod n ω)⁻¹ * cosh (lam * ‖M' n ω‖)) :=
            mul_le_mul_of_nonneg_right (hP_eq ▸ hωK)
              (mul_nonneg (inv_nonneg.mpr hP_pos.le) (Real.cosh_pos _).le)
    calc ∫ ω, cosh (lam * ‖M' n ω‖) ∂P
        ≤ ∫ ω, K * ((Pprod n ω)⁻¹ * cosh (lam * ‖M' n ω‖)) ∂P :=
          integral_mono_ae (hcosh_int n le_rfl) hG_int_n hle
      _ = K * ∫ ω, (Pprod n ω)⁻¹ * cosh (lam * ‖M' n ω‖) ∂P := integral_const_mul K _
      _ ≤ K * 1 := mul_le_mul_of_nonneg_left hGn_le (by linarith)
      _ = K := mul_one K
  exact markov_cosh_stopped_tail_le M n hlam hr (by linarith) (hcosh_int n le_rfl) hGn_int_K

private lemma condExp_indicator_martingale_diff_eq_zero {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → E} (hM : Martingale M ℱ P)
    (j : ℕ) {s : Set Ω} (hs : MeasurableSet[ℱ j] s) :
    P[s.indicator (fun ω => M (j + 1) ω - M j ω) | ℱ j] =ᵐ[P] 0 := by
  classical
  let d : Ω → E := fun ω => M (j + 1) ω - M j ω
  have hd_int : Integrable d P := (hM.integrable (j + 1)).sub (hM.integrable j)
  have hd_cond : P[d | ℱ j] =ᵐ[P] 0 := by
    have hsub := condExp_sub (hM.integrable (j + 1)) (hM.integrable j) (ℱ j)
    have hmj := condExp_of_stronglyMeasurable (ℱ.le j) (hM.stronglyAdapted j) (hM.integrable j)
    filter_upwards [hsub, hM.condExp_ae_eq (Nat.le_succ j)] with ω h1 h2
    change P[d | ℱ j] ω = 0
    change P[d | ℱ j] ω = P[M (j + 1) | ℱ j] ω - P[M j | ℱ j] ω at h1
    rw [h1, h2, hmj, sub_self]
  filter_upwards [condExp_indicator hd_int hs, hd_cond] with ω h1 h2
  rw [h1, Set.indicator_apply]
  split_ifs <;> [exact h2; rfl]

/-- **Pinelis (1994), Theorem 3.1 `(3.1)`** (p. 1684): for a martingale `M` with `M 0 = 0` a.s.
in a `(2, D)`-smooth Banach space, if `e_j := D² 𝔼[exp(λ ‖d_{j+1}‖) - 1 - λ ‖d_{j+1}‖ | ℱ_j]`
satisfies `∏_{j < n} (1 + e_j) ≤ K` a.s., then
`P(sup_{k ≤ n} ‖M k‖ ≥ r) ≤ 2 exp (-λ r) K`. -/
theorem IsTwoSmooth.measureReal_sup_norm_ge_le_exp_prod {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {D : ℝ} (hD : IsTwoSmooth E D) {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → E}
    (hM : Martingale M ℱ P) (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0) (n : ℕ) {lam r K : ℝ}
    (hlam : 0 ≤ lam) (hr : 0 ≤ r)
    (hexp : ∀ j < n, Integrable (fun ω => exp (lam * ‖M (j + 1) ω - M j ω‖)) P)
    (hK : ∀ᵐ ω ∂P, ∏ j ∈ Finset.range n, (1 + D ^ 2 * P[fun ω' =>
      exp (lam * ‖M (j + 1) ω' - M j ω'‖) - 1 - lam * ‖M (j + 1) ω' - M j ω'‖ | ℱ j] ω) ≤ K) :
    P.real {ω | ∃ k ≤ n, r ≤ ‖M k ω‖} ≤ 2 * exp (-lam * r) * K := by
  classical
  let e : ℕ → Ω → ℝ := fun j ω => D ^ 2 * P[fun ω' =>
    exp (lam * ‖M (j + 1) ω' - M j ω'‖) - 1 - lam * ‖M (j + 1) ω' - M j ω'‖ | ℱ j] ω
  have he_sm : ∀ j < n, StronglyMeasurable[ℱ j] (e j) := fun j _ =>
    stronglyMeasurable_const.mul stronglyMeasurable_condExp
  have he_nn : ∀ j < n, ∀ᵐ ω ∂P, 0 ≤ e j ω := fun j _ => by
    have hnn := condExp_nonneg (m := ℱ j) (μ := P) (Filter.Eventually.of_forall fun ω => by
      change 0 ≤ exp (lam * ‖M (j + 1) ω - M j ω‖) - 1 - lam * ‖M (j + 1) ω - M j ω‖
      linarith [Real.add_one_le_exp (lam * ‖M (j + 1) ω - M j ω‖)])
    filter_upwards [hnn] with ω hω
    exact mul_nonneg (sq_nonneg D) hω
  refine stopped_cosh_maximal_le hM hM0 n hlam hr he_sm he_nn hK hexp
    fun j hj x s hx hs _ hint_prod _ => ?_
  let d : Ω → E := fun ω => M (j + 1) ω - M j ω
  have hd_int : Integrable d P := (hM.integrable (j + 1)).sub (hM.integrable j)
  have hind_cond := condExp_indicator_martingale_diff_eq_zero hM j hs
  have h1 := hD.condExp_cosh_norm_add_le hlam hx (hd_int.indicator (ℱ.le j s hs)) hind_cond
    hint_prod
  have hmono : P[fun ω => exp (lam * ‖s.indicator d ω‖) - 1 - lam * ‖s.indicator d ω‖ | ℱ j] ≤ᵐ[P]
      P[fun ω => exp (lam * ‖d ω‖) - 1 - lam * ‖d ω‖ | ℱ j] := by
    have hint_phi_d : Integrable (fun ω => exp (lam * ‖d ω‖) - 1 - lam * ‖d ω‖) P :=
      ((hexp j hj).sub (integrable_const 1)).sub (hd_int.norm.const_mul lam)
    have hint_phi_ind : Integrable
        (fun ω => exp (lam * ‖s.indicator d ω‖) - 1 - lam * ‖s.indicator d ω‖) P :=
      hint_phi_d.mono' ((((Real.continuous_exp.comp (continuous_const.mul continuous_norm)).sub
        continuous_const).sub (continuous_const.mul continuous_norm)).comp_aestronglyMeasurable
        (hd_int.indicator (ℱ.le j s hs)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ω => by
        have hnn : 0 ≤ exp (lam * ‖s.indicator d ω‖) - 1 - lam * ‖s.indicator d ω‖ := by
          linarith [Real.add_one_le_exp (lam * ‖s.indicator d ω‖)]
        have hnn2 : 0 ≤ exp (lam * ‖d ω‖) - 1 - lam * ‖d ω‖ := by
          linarith [Real.add_one_le_exp (lam * ‖d ω‖)]
        rw [Real.norm_of_nonneg hnn]
        by_cases hω : ω ∈ s <;> simp [hω, hnn2])
    refine condExp_mono (m := ℱ j) hint_phi_ind hint_phi_d (Filter.Eventually.of_forall fun ω => ?_)
    by_cases hω : ω ∈ s
    · simp [hω]
    · simp [hω]; linarith [Real.add_one_le_exp (lam * ‖d ω‖)]
  filter_upwards [h1, hmono] with ω ha hb
  exact ha.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hb (sq_nonneg D))) (Real.cosh_pos _).le)

/-- **Pinelis (1994), Theorem 3.1 `(3.2)`** (p. 1684): for a martingale `M` with `M 0 = 0` a.s.
in a `(2, D)`-smooth Banach space, if `∑_{j < n} D² 𝔼[exp(λ ‖d_{j+1}‖) - 1 - λ ‖d_{j+1}‖ | ℱ_j] ≤ C`
a.s., then `P(sup_{k ≤ n} ‖M k‖ ≥ r) ≤ 2 exp (-λ r + C)`. -/
theorem IsTwoSmooth.measureReal_sup_norm_ge_le_exp {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {D : ℝ} (hD : IsTwoSmooth E D) {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → E}
    (hM : Martingale M ℱ P) (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0) (n : ℕ) {lam r C : ℝ}
    (hlam : 0 ≤ lam) (hr : 0 ≤ r)
    (hexp : ∀ j < n, Integrable (fun ω => exp (lam * ‖M (j + 1) ω - M j ω‖)) P)
    (hC : ∀ᵐ ω ∂P, ∑ j ∈ Finset.range n, D ^ 2 * P[fun ω' =>
      exp (lam * ‖M (j + 1) ω' - M j ω'‖) - 1 - lam * ‖M (j + 1) ω' - M j ω'‖ | ℱ j] ω ≤ C) :
    P.real {ω | ∃ k ≤ n, r ≤ ‖M k ω‖} ≤ 2 * exp (-lam * r + C) := by
  have hae_nn : ∀ᵐ ω ∂P, ∀ j ∈ Finset.range n, 0 ≤ P[fun ω' =>
      exp (lam * ‖M (j + 1) ω' - M j ω'‖) - 1 - lam * ‖M (j + 1) ω' - M j ω'‖ | ℱ j] ω :=
    (ae_ball_iff (Finset.finite_toSet _).countable).mpr fun j _ =>
      condExp_nonneg (m := ℱ j) (μ := P) (Filter.Eventually.of_forall fun ω => by
        change 0 ≤ exp (lam * ‖M (j + 1) ω - M j ω‖) - 1 - lam * ‖M (j + 1) ω - M j ω‖
        linarith [Real.add_one_le_exp (lam * ‖M (j + 1) ω - M j ω‖)])
  have hK : ∀ᵐ ω ∂P, ∏ j ∈ Finset.range n, (1 + D ^ 2 * P[fun ω' =>
      exp (lam * ‖M (j + 1) ω' - M j ω'‖) - 1 - lam * ‖M (j + 1) ω' - M j ω'‖ | ℱ j] ω) ≤
      exp C := by
    filter_upwards [hC, hae_nn] with ω hω hnn
    calc ∏ j ∈ Finset.range n, (1 + D ^ 2 * P[fun ω' =>
          exp (lam * ‖M (j + 1) ω' - M j ω'‖) - 1 - lam * ‖M (j + 1) ω' - M j ω'‖ | ℱ j] ω)
        ≤ ∏ j ∈ Finset.range n, exp (D ^ 2 * P[fun ω' =>
            exp (lam * ‖M (j + 1) ω' - M j ω'‖) - 1 - lam * ‖M (j + 1) ω' - M j ω'‖ | ℱ j] ω) :=
          Finset.prod_le_prod₀ (fun j hj => by
            nlinarith [sq_nonneg D, hnn j hj]) fun j _ => by
            linarith [Real.add_one_le_exp (D ^ 2 * P[fun ω' =>
              exp (lam * ‖M (j + 1) ω' - M j ω'‖) - 1 -
                lam * ‖M (j + 1) ω' - M j ω'‖ | ℱ j] ω)]
      _ = exp (∑ j ∈ Finset.range n, D ^ 2 * P[fun ω' =>
            exp (lam * ‖M (j + 1) ω' - M j ω'‖) - 1 - lam * ‖M (j + 1) ω' - M j ω'‖ | ℱ j] ω) :=
          (Real.exp_sum _ _).symm
      _ ≤ exp C := Real.exp_le_exp.mpr hω
  have h := hD.measureReal_sup_norm_ge_le_exp_prod hM hM0 n hlam hr hexp hK
  rwa [mul_assoc, ← Real.exp_add] at h

/-! ### Shared MGF series and optimization helpers for Theorems 3.3–3.5 and Section 8 -/

namespace PinelisInternal

/-- Power series for `exp x - 1 - x` starting at degree `2`. -/
lemma exp_sub_one_sub_hasSum (x : ℝ) :
    HasSum (fun m : ℕ => x ^ (m + 2) / (Nat.factorial (m + 2) : ℝ)) (exp x - 1 - x) := by
  have hsum : HasSum (fun n : ℕ => x ^ n / (Nat.factorial n : ℝ)) (exp x) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (NormedSpace.expSeries_div_summable x).hasSum
  have h2 := (hasSum_nat_add_iff' 2).2 hsum
  simpa [Finset.sum_range_succ, Nat.factorial, sub_sub] using h2

/-- Quadratic comparison for `exp (lam * u) - 1 - lam * u` on `0 ≤ u ≤ a`. -/
lemma exp_sub_one_sub_le_sq {a u lam : ℝ} (ha : 0 < a) (hu0 : 0 ≤ u) (hua : u ≤ a)
    (hlam : 0 ≤ lam) :
    exp (lam * u) - 1 - lam * u ≤ ((exp (lam * a) - 1 - lam * a) / a ^ 2) * u ^ 2 := by
  have hsum_eq : ∀ y : ℝ,
      HasSum (fun m : ℕ => y ^ 2 * (lam ^ 2 * (lam * y) ^ m / (Nat.factorial (m + 2) : ℝ)))
        (exp (lam * y) - 1 - lam * y) := fun y => by
    convert exp_sub_one_sub_hasSum (lam * y) using 2 with m
    simp only [mul_pow, pow_add]; ring
  have hsum_rhs : HasSum
      (fun m : ℕ => (u ^ 2 / a ^ 2) * (a ^ 2 * (lam ^ 2 * (lam * a) ^ m /
        (Nat.factorial (m + 2) : ℝ))))
      ((u ^ 2 / a ^ 2) * (exp (lam * a) - 1 - lam * a)) :=
    (hsum_eq a).mul_left (u ^ 2 / a ^ 2)
  have hle : ∑' m : ℕ, u ^ 2 * (lam ^ 2 * (lam * u) ^ m / (Nat.factorial (m + 2) : ℝ)) ≤
      ∑' m : ℕ, (u ^ 2 / a ^ 2) *
        (a ^ 2 * (lam ^ 2 * (lam * a) ^ m / (Nat.factorial (m + 2) : ℝ))) := by
    refine (hsum_eq u).summable.tsum_le_tsum (fun m => ?_) hsum_rhs.summable
    have h1 : lam ^ 2 * (lam * u) ^ m / (Nat.factorial (m + 2) : ℝ) ≤
        lam ^ 2 * (lam * a) ^ m / (Nat.factorial (m + 2) : ℝ) := by gcongr
    have h2 : u ^ 2 * (lam ^ 2 * (lam * u) ^ m / (Nat.factorial (m + 2) : ℝ)) ≤
        u ^ 2 * (lam ^ 2 * (lam * a) ^ m / (Nat.factorial (m + 2) : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 (sq_nonneg u)
    refine h2.trans_eq ?_
    field_simp [ha.ne']
  rw [← (hsum_eq u).tsum_eq]
  exact hle.trans_eq (hsum_rhs.tsum_eq.trans (by ring))

/-- Variational Bernstein exponent identity for `λ ∈ [0, 1 / Γ)`. -/
lemma pinelis_bernstein_min_eq {B Γ r : ℝ} (hB : 0 < B) (hΓ : 0 < Γ) (hr : 0 ≤ r) :
    let u := √(B ^ 2 + 2 * Γ * r)
    let lam := (u - B) / (Γ * u)
    0 ≤ lam ∧ lam * Γ < 1 ∧
      -lam * r + B ^ 2 * lam ^ 2 / (2 * (1 - lam * Γ)) =
        -(r ^ 2 / (B ^ 2 + Γ * r + B * u)) := by
  intro u lam
  have hu2 : u ^ 2 = B ^ 2 + 2 * Γ * r := Real.sq_sqrt (by positivity)
  have hu_ge : B ≤ u := by nlinarith [Real.sqrt_nonneg (B ^ 2 + 2 * Γ * r), mul_nonneg hΓ.le hr]
  have hu_pos : 0 < u := hB.trans_le hu_ge
  have hlam_nn : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hu_ge) (mul_pos hΓ hu_pos).le
  have h1_sub : 1 - lam * Γ = B / u := by dsimp [lam]; field_simp [hΓ.ne', hu_pos.ne']; ring
  have hlam_lt : lam * Γ < 1 := by
    have : 0 < B / u := div_pos hB hu_pos
    linarith
  refine ⟨hlam_nn, hlam_lt, ?_⟩
  have hr_val : r = (u ^ 2 - B ^ 2) / (2 * Γ) := by
    have : 2 * Γ * r = u ^ 2 - B ^ 2 := by linarith
    field_simp [hΓ.ne']; linarith
  have hden : B ^ 2 + Γ * r + B * u = (u + B) ^ 2 / 2 := by linarith
  rw [h1_sub, hden, hr_val]
  have huB : u + B ≠ 0 := by linarith
  dsimp [lam]
  field_simp [hΓ.ne', hB.ne', hu_pos.ne', huB]
  ring

/-- Variational Bennett exponent identity at `λ = (1 / a) log (1 + r a / b²)`. -/
lemma pinelis_bennett_min_eq {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r) :
    let lam := (1 / a) * Real.log (1 + r * a / b ^ 2)
    0 ≤ lam ∧ -lam * r + (exp (lam * a) - 1 - lam * a) * (b ^ 2 / a ^ 2) =
      r / a - (r / a + b ^ 2 / a ^ 2) * Real.log (1 + r * a / b ^ 2) := by
  intro lam
  have h1 : 1 ≤ 1 + r * a / b ^ 2 := by simp only [le_add_iff_nonneg_right]; positivity
  have hpos : 0 < 1 + r * a / b ^ 2 := by positivity
  refine ⟨mul_nonneg (one_div_nonneg.mpr ha.le) (Real.log_nonneg h1), ?_⟩
  have hla : lam * a = Real.log (1 + r * a / b ^ 2) := by dsimp [lam]; field_simp [ha.ne']
  rw [hla, Real.exp_log hpos]
  have hring : -(1 / a * Real.log (1 + r * a / b ^ 2)) * r +
      (1 + r * a / b ^ 2 - 1 - Real.log (1 + r * a / b ^ 2)) * (b ^ 2 / a ^ 2) =
      r / a - (r / a + b ^ 2 / a ^ 2) * Real.log (1 + r * a / b ^ 2) := by
    field_simp [ha.ne', hb.ne']; ring
  simpa [lam] using hring

/-- Power-form upper bound on the Bennett exponent for `r > 0`. -/
lemma pinelis_bennett_le_pow {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    exp (r / a - (r / a + b ^ 2 / a ^ 2) * Real.log (1 + r * a / b ^ 2)) ≤
      (exp 1 * b ^ 2 / (r * a)) ^ (r / a) := by
  have hbase : 0 < exp 1 * b ^ 2 / (r * a) := by positivity
  rw [Real.rpow_def_of_pos hbase, Real.exp_le_exp]
  have hlog1 : Real.log (exp 1 * b ^ 2 / (r * a)) = 1 - Real.log (r * a / b ^ 2) := by
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (exp_pos 1).ne' (pow_ne_zero 2 hb.ne'),
      Real.log_exp, Real.log_div (by positivity) (pow_ne_zero 2 hb.ne')]
    ring
  rw [hlog1]
  have hlog_mono : Real.log (r * a / b ^ 2) ≤ Real.log (1 + r * a / b ^ 2) :=
    Real.log_le_log (by positivity) (by linarith)
  have h1_le : 1 ≤ 1 + r * a / b ^ 2 := by simp only [le_add_iff_nonneg_right]; positivity
  have hlog_nn : 0 ≤ Real.log (1 + r * a / b ^ 2) := Real.log_nonneg h1_le
  have h1 : (r / a) * Real.log (r * a / b ^ 2) ≤ (r / a) * Real.log (1 + r * a / b ^ 2) :=
    mul_le_mul_of_nonneg_left hlog_mono (by positivity)
  have h2 : 0 ≤ (b ^ 2 / a ^ 2) * Real.log (1 + r * a / b ^ 2) :=
    mul_nonneg (by positivity) hlog_nn
  linarith [show r / a * (1 - Real.log (r * a / b ^ 2)) =
    r / a - (r / a) * Real.log (r * a / b ^ 2) by ring]

/-- Integrability of a nonnegative function from integrability of its square. -/
lemma integrable_of_sq_integrable_of_nonneg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : ∀ ω, 0 ≤ Y ω)
    (hint2 : Integrable (fun ω => Y ω ^ 2) P) :
    Integrable Y P := by
  have hsm : AEStronglyMeasurable Y P := by
    have hsq : (fun ω => √(Y ω ^ 2)) = Y := funext fun ω => Real.sqrt_sq (hY ω)
    rw [← hsq]
    exact Real.continuous_sqrt.comp_aestronglyMeasurable hint2.aestronglyMeasurable
  refine ((integrable_const (1 : ℝ)).add hint2).mono' hsm (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (hY ω)]
  change Y ω ≤ 1 + Y ω ^ 2
  nlinarith [sq_nonneg (Y ω - 1)]

/-- Exponential integrability from an a.s. norm bound `‖d‖ ≤ a`. -/
lemma integrable_exp_mul_norm_of_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup E] {d : Ω → E}
    (hd : AEStronglyMeasurable d P) {lam a : ℝ} (hlam : 0 ≤ lam)
    (hda : ∀ᵐ ω ∂P, ‖d ω‖ ≤ a) :
    Integrable (fun ω => exp (lam * ‖d ω‖)) P := by
  refine (integrable_const (exp (lam * a))).mono'
    ((Real.continuous_exp.comp (continuous_const.mul continuous_norm)).comp_aestronglyMeasurable
      hd) ?_
  filter_upwards [hda] with ω hω
  rw [Real.norm_of_nonneg (exp_pos _).le]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hlam)

end PinelisInternal

open PinelisInternal

private lemma exp_sub_one_sub_series_summable {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ) {Y v : Ω → ℝ} (hY : ∀ ω, 0 ≤ Y ω)
    {Γ M lam : ℝ} (hΓ : 0 < Γ) (hlam : 0 ≤ lam) (hlamΓ : lam * Γ < 1)
    (hint_m : ∀ k : ℕ, 2 ≤ k → Integrable (fun ω => Y ω ^ k) P)
    (hmom : ∀ k : ℕ, 2 ≤ k →
      P[fun ω => Y ω ^ k | m] ≤ᵐ[P] fun ω => (Nat.factorial k : ℝ) * Γ ^ (k - 2) * v ω / 2)
    (hvM : ∀ᵐ ω ∂P, v ω ≤ M) :
    let f : ℕ → Ω → ℝ := fun k ω => (lam * Y ω) ^ (k + 2) / (Nat.factorial (k + 2) : ℝ)
    (∀ k, Integrable (f k) P) ∧ (∑' k : ℕ, ∫⁻ ω, ‖f k ω‖ₑ ∂P ≠ ∞) := by
  intro f
  have hf_nn : ∀ k ω, 0 ≤ f k ω := fun k ω => by
    have := hY ω
    positivity
  have hf_eq : ∀ k, f k =
      fun ω => (lam ^ (k + 2) / (Nat.factorial (k + 2) : ℝ)) * Y ω ^ (k + 2) :=
    fun k => funext fun ω => by
      dsimp only [f]
      rw [mul_pow]
      ring
  have hf_int : ∀ k, Integrable (f k) P := fun k => by
    rw [hf_eq k]
    exact (hint_m (k + 2) (by omega)).const_mul _
  have hInt_le : ∀ k, ∫ ω, f k ω ∂P ≤ (lam ^ 2 * M / 2) * (lam * Γ) ^ k := fun k => by
    have hpow : k + 2 - 2 = k := Nat.add_sub_cancel k 2
    have hle : P[fun ω => Y ω ^ (k + 2) | m] ≤ᵐ[P]
        fun _ => (Nat.factorial (k + 2) : ℝ) * Γ ^ k * M / 2 := by
      filter_upwards [hmom (k + 2) (by omega), hvM] with ω h1 h2
      rw [hpow] at h1
      have hc : 0 ≤ (Nat.factorial (k + 2) : ℝ) * Γ ^ k := by positivity
      nlinarith
    have hYk : ∫ ω, Y ω ^ (k + 2) ∂P ≤ (Nat.factorial (k + 2) : ℝ) * Γ ^ k * M / 2 :=
      (integral_condExp hm).symm.trans_le
        ((integral_mono_ae integrable_condExp (integrable_const _) hle).trans_eq (by simp))
    rw [hf_eq k, integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hYk (by positivity)).trans_eq ?_
    have hfac : (Nat.factorial (k + 2) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
    rw [mul_pow, pow_add]
    ring
  refine ⟨hf_int, ?_⟩
  let r : ℕ → NNReal := fun k => (∫ ω, f k ω ∂P).toNNReal
  have hr_sum : Summable r := NNReal.summable_coe.mp <| by
    rw [show (fun k => (r k : ℝ)) = fun k => ∫ ω, f k ω ∂P from
      funext fun k => Real.coe_toNNReal _ (integral_nonneg (hf_nn k))]
    exact Summable.of_nonneg_of_le (fun k => integral_nonneg (hf_nn k)) hInt_le
      ((summable_geometric_of_lt_one (mul_nonneg hlam hΓ.le) hlamΓ).mul_left _)
  rw [show (fun k => ∫⁻ ω, ‖f k ω‖ₑ ∂P) = fun k => (r k : ℝ≥0∞) from funext fun k => by
    simp_rw [Real.eNorm_of_nonneg (hf_nn k _)]
    exact (ofReal_integral_eq_lintegral_ofReal (hf_int k)
      (Filter.Eventually.of_forall (hf_nn k))).symm]
  exact ENNReal.tsum_coe_ne_top_iff_summable.mpr hr_sum

namespace PinelisInternal

/-- Conditional Bernstein moment bound on `exp (λ Y) - 1 - λ Y`. -/
lemma condExp_exp_sub_one_sub_le_of_moments {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ) {Y v : Ω → ℝ} (hY : ∀ ω, 0 ≤ Y ω)
    {Γ M lam : ℝ} (hΓ : 0 < Γ) (hlam : 0 ≤ lam) (hlamΓ : lam * Γ < 1)
    (hint_m : ∀ k : ℕ, 2 ≤ k → Integrable (fun ω => Y ω ^ k) P)
    (hmom : ∀ k : ℕ, 2 ≤ k →
      P[fun ω => Y ω ^ k | m] ≤ᵐ[P] fun ω => (Nat.factorial k : ℝ) * Γ ^ (k - 2) * v ω / 2)
    (hvM : ∀ᵐ ω ∂P, v ω ≤ M) :
    Integrable (fun ω => exp (lam * Y ω)) P ∧
      P[fun ω => exp (lam * Y ω) - 1 - lam * Y ω | m] ≤ᵐ[P]
        fun ω => (v ω / 2) * (lam ^ 2 / (1 - lam * Γ)) := by
  let f : ℕ → Ω → ℝ := fun k ω => (lam * Y ω) ^ (k + 2) / (Nat.factorial (k + 2) : ℝ)
  have hY_int := integrable_of_sq_integrable_of_nonneg hY (hint_m 2 le_rfl)
  obtain ⟨hf_int, hf_lint⟩ := exp_sub_one_sub_series_summable hm hY hΓ hlam hlamΓ hint_m hmom hvM
  have htsum_eq : (fun ω => ∑' k, f k ω) = fun ω => exp (lam * Y ω) - 1 - lam * Y ω :=
    funext fun ω => (exp_sub_one_sub_hasSum (lam * Y ω)).tsum_eq
  have hexp_int : Integrable (fun ω => exp (lam * Y ω)) P := by
    let g : Ω → ℝ := fun ω => exp (lam * Y ω) - 1 - lam * Y ω
    have hg_fin : ∫⁻ ω, ‖g ω‖ₑ ∂P < ⊤ := by
      have hle : ∫⁻ ω, ‖g ω‖ₑ ∂P ≤ ∫⁻ ω, ∑' k, ‖f k ω‖ₑ ∂P := lintegral_mono fun ω => by
        dsimp only [g]
        rw [← congrFun htsum_eq ω]
        exact eNorm_tsum_le_tsum_eNorm
      rw [lintegral_tsum fun k => (hf_int k).aestronglyMeasurable.eNorm] at hle
      exact hle.trans_lt (Ne.lt_top hf_lint)
    have hg_int : Integrable g P :=
      ⟨(((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub continuous_const).sub
        (continuous_const.mul continuous_id)).comp_aestronglyMeasurable hY_int.aestronglyMeasurable,
        hg_fin⟩
    rw [show (fun ω => exp (lam * Y ω)) = fun ω => g ω + 1 + lam * Y ω from
      funext fun ω => by dsimp only [g]; ring]
    exact (hg_int.add (integrable_const 1)).add (hY_int.const_mul lam)
  have hcond_tsum := condExp_tsum (m := m) (fun k => (hf_int k).aestronglyMeasurable) hf_lint
  rw [htsum_eq] at hcond_tsum
  have hae_k : ∀ᵐ ω ∂P, ∀ k : ℕ, 0 ≤ P[f k | m] ω ∧
      P[f k | m] ω = (lam ^ (k + 2) / (Nat.factorial (k + 2) : ℝ)) *
        P[fun ω => Y ω ^ (k + 2) | m] ω ∧
      P[fun ω => Y ω ^ (k + 2) | m] ω ≤ (Nat.factorial (k + 2) : ℝ) * Γ ^ k * v ω / 2 :=
    ae_all_iff.mpr fun k => by
      have hf_nn : ∀ᵐ ω ∂P, 0 ≤ f k ω := Filter.Eventually.of_forall fun ω =>
        div_nonneg (pow_nonneg (mul_nonneg hlam (hY ω)) _) (Nat.cast_nonneg _)
      have hcs := condExp_smul (m₀ := mΩ) (μ := P)
        (lam ^ (k + 2) / (Nat.factorial (k + 2) : ℝ)) (fun ω => Y ω ^ (k + 2)) m
      rw [← show f k = (lam ^ (k + 2) / (Nat.factorial (k + 2) : ℝ)) • fun ω => Y ω ^ (k + 2) from
        funext fun ω => by
          dsimp only [f]
          simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
          ring] at hcs
      have hmk := hmom (k + 2) (by omega)
      rw [show k + 2 - 2 = k from Nat.add_sub_cancel k 2] at hmk
      filter_upwards [condExp_nonneg hf_nn, hcs, hmk] with ω h1 h2 h3
      exact ⟨h1, h2, h3⟩
  refine ⟨hexp_int, ?_⟩
  filter_upwards [hcond_tsum, hae_k] with ω hts hk
  rw [hts]
  have hterm : ∀ k : ℕ, P[f k | m] ω ≤ (v ω / 2 * lam ^ 2) * (lam * Γ) ^ k := fun k => by
    obtain ⟨_, h2, h3⟩ := hk k
    have hfac : (Nat.factorial (k + 2) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    calc P[f k | m] ω
        = (lam ^ (k + 2) / (Nat.factorial (k + 2) : ℝ)) * P[fun ω => Y ω ^ (k + 2) | m] ω := h2
      _ ≤ (lam ^ (k + 2) / (Nat.factorial (k + 2) : ℝ)) *
          ((Nat.factorial (k + 2) : ℝ) * Γ ^ k * v ω / 2) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (v ω / 2 * lam ^ 2) * (lam * Γ) ^ k := by
          field_simp
          rw [mul_pow, pow_add]
          ring
  have hgeo := (hasSum_geometric_of_lt_one (mul_nonneg hlam hΓ.le) hlamΓ).mul_left
    (v ω / 2 * lam ^ 2)
  have hsum_lhs : Summable fun k => P[f k | m] ω :=
    Summable.of_nonneg_of_le (fun k => (hk k).1) hterm hgeo.summable
  calc ∑' k, P[f k | m] ω
      ≤ ∑' k, (v ω / 2 * lam ^ 2) * (lam * Γ) ^ k :=
        hsum_lhs.tsum_le_tsum hterm hgeo.summable
    _ = (v ω / 2) * (lam ^ 2 / (1 - lam * Γ)) := by
        rw [hgeo.tsum_eq]
        ring

end PinelisInternal

/-- **Pinelis (1994), Theorem 3.3 `(3.5)`** (p. 1685, corrected Bernstein denominator):
for a martingale `M` with `M 0 = 0` a.s. in a `(2, D)`-smooth Banach space, if for every `m ≥ 2`
and `j < n` the differences satisfy `𝔼[‖d_{j+1}‖^m | ℱ_j] ≤ (m!/2) Γ^{m-2} v_j` a.s. with
`∑_{j < n} v_j ≤ b^2` a.s. (`Γ > 0`, `b > 0`, `B := D * b`), then
`P(sup_{k ≤ n} ‖M_k‖ ≥ r) ≤ 2 exp (-r^2 / (B^2 + Γ r + B √(B^2 + 2 Γ r)))`.

The published print text omits the `+ Γ r` term in `(3.5)`, writing `B² + B √(B² + 2 Γ r)` instead
of `B² + Γ r + B √(B² + 2 Γ r)`, which comes from the exact minimization of `(3.2)` over
`λ ∈ [0, 1 / Γ)`. -/
theorem IsTwoSmooth.measureReal_sup_norm_ge_le_bernstein {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {D : ℝ} (hD : IsTwoSmooth E D) {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → E}
    (hM : Martingale M ℱ P) (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0) (n : ℕ) {v : ℕ → Ω → ℝ}
    {Γ b r : ℝ} (hΓ : 0 < Γ) (hb : 0 < b) (hr : 0 ≤ r)
    (hint_m : ∀ m : ℕ, 2 ≤ m → ∀ j < n, Integrable (fun ω => ‖M (j + 1) ω - M j ω‖ ^ m) P)
    (hmom : ∀ m : ℕ, 2 ≤ m → ∀ j < n,
      P[fun ω => ‖M (j + 1) ω - M j ω‖ ^ m | ℱ j] ≤ᵐ[P]
        fun ω => (Nat.factorial m : ℝ) * Γ ^ (m - 2) * v j ω / 2)
    (hv_sum : ∀ᵐ ω ∂P, ∑ j ∈ Finset.range n, v j ω ≤ b ^ 2) :
    let B := D * b
    P.real {ω | ∃ k ≤ n, r ≤ ‖M k ω‖} ≤
      2 * exp (-(r ^ 2 / (B ^ 2 + Γ * r + B * √(B ^ 2 + 2 * Γ * r)))) := by
  intro B
  have hD_pos : 0 < D := hD.1
  have hB_pos : 0 < B := mul_pos hD_pos hb
  obtain ⟨hlam_nn, hlamΓ, hopt⟩ := pinelis_bernstein_min_eq hB_pos hΓ hr
  set lam := (√(B ^ 2 + 2 * Γ * r) - B) / (Γ * √(B ^ 2 + 2 * Γ * r))
  have hv_nn : ∀ j < n, ∀ᵐ ω ∂P, 0 ≤ v j ω := fun j hj => by
    have h2 : P[fun ω => ‖M (j + 1) ω - M j ω‖ ^ 2 | ℱ j] ≤ᵐ[P] v j := by
      filter_upwards [hmom 2 le_rfl j hj] with ω hω
      simpa using hω
    filter_upwards [condExp_nonneg (Filter.Eventually.of_forall fun ω =>
      sq_nonneg ‖M (j + 1) ω - M j ω‖), h2] with ω h1 h2
    exact h1.trans h2
  have hae_v_nn : ∀ᵐ ω ∂P, ∀ j ∈ Finset.range n, 0 ≤ v j ω :=
    (ae_ball_iff (Finset.finite_toSet _).countable).mpr fun j hj =>
      hv_nn j (Finset.mem_range.mp hj)
  have hstep : ∀ j < n, Integrable (fun ω => exp (lam * ‖M (j + 1) ω - M j ω‖)) P ∧
      P[fun ω => exp (lam * ‖M (j + 1) ω - M j ω‖) - 1 - lam * ‖M (j + 1) ω - M j ω‖ | ℱ j] ≤ᵐ[P]
        fun ω => (v j ω / 2) * (lam ^ 2 / (1 - lam * Γ)) := fun j hj => by
    have hvM : ∀ᵐ ω ∂P, v j ω ≤ b ^ 2 := by
      filter_upwards [hv_sum, hae_v_nn] with ω hs hnn
      exact (Finset.single_le_sum (fun i hi => hnn i hi) (Finset.mem_range.mpr hj)).trans hs
    exact condExp_exp_sub_one_sub_le_of_moments (ℱ.le j) (fun ω => norm_nonneg _) hΓ
      hlam_nn hlamΓ (fun m hm => hint_m m hm j hj) (fun m hm => hmom m hm j hj) hvM
  have hexp : ∀ j < n, Integrable (fun ω => exp (lam * ‖M (j + 1) ω - M j ω‖)) P :=
    fun j hj => (hstep j hj).1
  have hae_cond : ∀ᵐ ω ∂P, ∀ j ∈ Finset.range n,
      P[fun ω' => exp (lam * ‖M (j + 1) ω' - M j ω'‖) - 1 -
          lam * ‖M (j + 1) ω' - M j ω'‖ | ℱ j] ω ≤
        (v j ω / 2) * (lam ^ 2 / (1 - lam * Γ)) :=
    (ae_ball_iff (Finset.finite_toSet _).countable).mpr fun j hj =>
      (hstep j (Finset.mem_range.mp hj)).2
  have hC : ∀ᵐ ω ∂P, ∑ j ∈ Finset.range n, D ^ 2 * P[fun ω' =>
      exp (lam * ‖M (j + 1) ω' - M j ω'‖) - 1 - lam * ‖M (j + 1) ω' - M j ω'‖ | ℱ j] ω ≤
      B ^ 2 * lam ^ 2 / (2 * (1 - lam * Γ)) := by
    filter_upwards [hae_cond, hv_sum] with ω hc hs
    calc ∑ j ∈ Finset.range n, D ^ 2 * P[fun ω' =>
          exp (lam * ‖M (j + 1) ω' - M j ω'‖) - 1 - lam * ‖M (j + 1) ω' - M j ω'‖ | ℱ j] ω
        ≤ ∑ j ∈ Finset.range n, D ^ 2 * ((v j ω / 2) * (lam ^ 2 / (1 - lam * Γ))) :=
          Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hc j hj) (sq_nonneg D)
      _ = (D ^ 2 * lam ^ 2 / (2 * (1 - lam * Γ))) * ∑ j ∈ Finset.range n, v j ω := by
          have hden : 1 - lam * Γ ≠ 0 := (sub_pos.mpr hlamΓ).ne'
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by field_simp
      _ ≤ (D ^ 2 * lam ^ 2 / (2 * (1 - lam * Γ))) * b ^ 2 := by
          have hfac : 0 ≤ D ^ 2 * lam ^ 2 / (2 * (1 - lam * Γ)) := by
            have : 0 < 1 - lam * Γ := sub_pos.mpr hlamΓ
            positivity
          exact mul_le_mul_of_nonneg_left hs hfac
      _ = B ^ 2 * lam ^ 2 / (2 * (1 - lam * Γ)) := by dsimp only [B]; ring
  have htail := hD.measureReal_sup_norm_ge_le_exp hM hM0 n hlam_nn hr hexp hC
  simpa only [← hopt] using htail

/-- **Pinelis (1994), Theorem 3.4 `(3.7)`** (p. 1686, Bennett inequality):
for a martingale `M` with `M 0 = 0` a.s. in a `(2, D)`-smooth Banach space, if `‖d_{j+1}‖ ≤ a` a.s.
for `j < n` and `∑_{j < n} 𝔼[‖d_{j+1}‖² | ℱ_j] ≤ b²` a.s. (`a > 0`, `b > 0`, `B := D * b`), then
`P(sup_{k ≤ n} ‖M_k‖ ≥ r) ≤ 2 exp (r / a - (r / a + B² / a²) log (1 + r a / B²))`. -/
theorem IsTwoSmooth.measureReal_sup_norm_ge_le_bennett {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {D : ℝ} (hD : IsTwoSmooth E D) {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → E}
    (hM : Martingale M ℱ P) (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0) (n : ℕ) {a b r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r)
    (hda : ∀ j < n, ∀ᵐ ω ∂P, ‖M (j + 1) ω - M j ω‖ ≤ a)
    (hsum : ∀ᵐ ω ∂P, ∑ j ∈ Finset.range n,
      P[fun ω' => ‖M (j + 1) ω' - M j ω'‖ ^ 2 | ℱ j] ω ≤ b ^ 2) :
    let B := D * b
    P.real {ω | ∃ k ≤ n, r ≤ ‖M k ω‖} ≤
      2 * exp (r / a - (r / a + B ^ 2 / a ^ 2) * Real.log (1 + r * a / B ^ 2)) := by
  intro B
  have hD_pos : 0 < D := hD.1
  have hB_pos : 0 < B := mul_pos hD_pos hb
  obtain ⟨hlam_nn, hopt⟩ := pinelis_bennett_min_eq ha hB_pos hr
  set lam := (1 / a) * Real.log (1 + r * a / B ^ 2)
  set c := (exp (lam * a) - 1 - lam * a) / a ^ 2
  have hc0 : 0 ≤ c := div_nonneg (by linarith [Real.add_one_le_exp (lam * a)]) (sq_nonneg a)
  have hexp : ∀ j < n, Integrable (fun ω => exp (lam * ‖M (j + 1) ω - M j ω‖)) P :=
    fun j hj => integrable_exp_mul_norm_of_le
      ((hM.integrable (j + 1)).sub (hM.integrable j)).aestronglyMeasurable hlam_nn (hda j hj)
  have hcond_j : ∀ j < n, P[fun ω' => exp (lam * ‖M (j + 1) ω' - M j ω'‖) - 1 -
      lam * ‖M (j + 1) ω' - M j ω'‖ | ℱ j] ≤ᵐ[P]
        fun ω => c * P[fun ω' => ‖M (j + 1) ω' - M j ω'‖ ^ 2 | ℱ j] ω := fun j hj => by
    let d := fun ω => M (j + 1) ω - M j ω
    have hd_int : Integrable d P := (hM.integrable (j + 1)).sub (hM.integrable j)
    have hsq_int : Integrable (fun ω => ‖d ω‖ ^ 2) P := by
      refine (integrable_const (a ^ 2)).mono'
        ((continuous_norm.pow 2).comp_aestronglyMeasurable hd_int.aestronglyMeasurable) ?_
      filter_upwards [hda j hj] with ω hω
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) hω 2
    have hphi_int : Integrable (fun ω => exp (lam * ‖d ω‖) - 1 - lam * ‖d ω‖) P :=
      ((hexp j hj).sub (integrable_const 1)).sub (hd_int.norm.const_mul lam)
    have hpt : ∀ᵐ ω ∂P, exp (lam * ‖d ω‖) - 1 - lam * ‖d ω‖ ≤ c * ‖d ω‖ ^ 2 := by
      filter_upwards [hda j hj] with ω hω
      exact exp_sub_one_sub_le_sq ha (norm_nonneg _) hω hlam_nn
    have hmono := condExp_mono (m := ℱ j) hphi_int (hsq_int.const_mul c) hpt
    have hsm := condExp_smul (m₀ := mΩ) (μ := P) c (fun ω => ‖d ω‖ ^ 2) (ℱ j)
    filter_upwards [hmono, hsm] with ω h1 h2
    exact h1.trans_eq h2
  have hae_cond : ∀ᵐ ω ∂P, ∀ j ∈ Finset.range n,
      P[fun ω' => exp (lam * ‖M (j + 1) ω' - M j ω'‖) - 1 -
          lam * ‖M (j + 1) ω' - M j ω'‖ | ℱ j] ω ≤
        c * P[fun ω' => ‖M (j + 1) ω' - M j ω'‖ ^ 2 | ℱ j] ω :=
    (ae_ball_iff (Finset.finite_toSet _).countable).mpr fun j hj =>
      hcond_j j (Finset.mem_range.mp hj)
  have hC : ∀ᵐ ω ∂P, ∑ j ∈ Finset.range n, D ^ 2 * P[fun ω' =>
      exp (lam * ‖M (j + 1) ω' - M j ω'‖) - 1 - lam * ‖M (j + 1) ω' - M j ω'‖ | ℱ j] ω ≤
      (exp (lam * a) - 1 - lam * a) * (B ^ 2 / a ^ 2) := by
    filter_upwards [hae_cond, hsum] with ω hc hs
    calc ∑ j ∈ Finset.range n, D ^ 2 * P[fun ω' =>
          exp (lam * ‖M (j + 1) ω' - M j ω'‖) - 1 - lam * ‖M (j + 1) ω' - M j ω'‖ | ℱ j] ω
        ≤ ∑ j ∈ Finset.range n, (D ^ 2 * c) * P[fun ω' => ‖M (j + 1) ω' - M j ω'‖ ^ 2 | ℱ j] ω :=
          Finset.sum_le_sum fun j hj => by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hc j hj) (sq_nonneg D)
      _ = (D ^ 2 * c) * ∑ j ∈ Finset.range n,
            P[fun ω' => ‖M (j + 1) ω' - M j ω'‖ ^ 2 | ℱ j] ω := (Finset.mul_sum _ _ _).symm
      _ ≤ (D ^ 2 * c) * b ^ 2 := mul_le_mul_of_nonneg_left hs (mul_nonneg (sq_nonneg D) hc0)
      _ = (exp (lam * a) - 1 - lam * a) * (B ^ 2 / a ^ 2) := by dsimp only [c, B]; ring
  have htail := hD.measureReal_sup_norm_ge_le_exp hM hM0 n hlam_nn hr hexp hC
  simpa only [← hopt] using htail

/-- **Pinelis (1994), Theorem 3.4 `(3.8)`** (p. 1686, power-form Bennett inequality for `r > 0`). -/
theorem IsTwoSmooth.measureReal_sup_norm_ge_le_bennett_pow {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {D : ℝ} (hD : IsTwoSmooth E D) {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → E}
    (hM : Martingale M ℱ P) (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0) (n : ℕ) {a b r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (hda : ∀ j < n, ∀ᵐ ω ∂P, ‖M (j + 1) ω - M j ω‖ ≤ a)
    (hsum : ∀ᵐ ω ∂P, ∑ j ∈ Finset.range n,
      P[fun ω' => ‖M (j + 1) ω' - M j ω'‖ ^ 2 | ℱ j] ω ≤ b ^ 2) :
    let B := D * b
    P.real {ω | ∃ k ≤ n, r ≤ ‖M k ω‖} ≤ 2 * (exp 1 * B ^ 2 / (r * a)) ^ (r / a) := by
  intro B
  have hD_pos : 0 < D := hD.1
  have hB_pos : 0 < B := mul_pos hD_pos hb
  exact (hD.measureReal_sup_norm_ge_le_bennett hM hM0 n ha hb hr.le hda hsum).trans
    (mul_le_mul_of_nonneg_left (pinelis_bennett_le_pow ha hB_pos hr) zero_le_two)

private lemma measureReal_sup_norm_ge_le_zero_diffs {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E]
    (M : ℕ → Ω → E) (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0) (n : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (hdiff : ∀ j < n, ∀ᵐ ω ∂P, ‖M (j + 1) ω - M j ω‖ ≤ 0) :
    P.real {ω | ∃ k ≤ n, r ≤ ‖M k ω‖} ≤ 2 * exp 0 := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [Real.exp_zero, mul_one]
    exact (measureReal_le_one).trans (by norm_num)
  have hk_zero : ∀ k ≤ n, ∀ᵐ ω ∂P, M k ω = 0 := fun k hk => by
    induction k with
    | zero => exact hM0
    | succ k ih =>
      filter_upwards [ih (Nat.le_of_succ_le hk), hdiff k hk] with ω h1 h2
      have hsub : M (k + 1) ω - M k ω = 0 := norm_le_zero_iff.mp h2
      rwa [h1, sub_zero] at hsub
  have hall : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range (n + 1), M k ω = 0 :=
    (ae_ball_iff (Finset.finite_toSet _).countable).mpr fun k hk =>
      hk_zero k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hsub : {ω | ∃ k ≤ n, r ≤ ‖M k ω‖} ⊆ {ω | ¬ ∀ k ∈ Finset.range (n + 1), M k ω = 0} := by
    rintro ω ⟨k, hk, hkr⟩ h0
    have := h0 k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    rw [this, norm_zero] at hkr
    linarith
  have hzero : P {ω | ∃ k ≤ n, r ≤ ‖M k ω‖} = 0 :=
    measure_mono_null hsub (ae_iff.mp hall)
  rw [measureReal_def, hzero, ENNReal.toReal_zero]
  positivity

/-- **Pinelis (1994), Theorem 3.5 `(3.9)`** (p. 1687, martingale Hoeffding / Azuma inequality):
for a martingale `M` with `M 0 = 0` a.s. in a `(2, D)`-smooth Banach space, if `‖d_{j+1}‖ ≤ c_j`
a.s. for each `j < n` and `0 ≤ r`, then
`P(sup_{k ≤ n} ‖M_k‖ ≥ r) ≤ 2 exp (-r² / (2 D² ∑_{j < n} c_j²))`. -/
theorem IsTwoSmooth.measureReal_sup_norm_ge_le_hoeffding {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {D : ℝ} (hD : IsTwoSmooth E D) {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → E}
    (hM : Martingale M ℱ P) (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0) (n : ℕ) {c : ℕ → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hdc : ∀ j < n, ∀ᵐ ω ∂P, ‖M (j + 1) ω - M j ω‖ ≤ c j) :
    P.real {ω | ∃ k ≤ n, r ≤ ‖M k ω‖} ≤
      2 * exp (-(r ^ 2 / (2 * D ^ 2 * ∑ j ∈ Finset.range n, c j ^ 2))) := by
  set S := ∑ j ∈ Finset.range n, c j ^ 2
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases eq_or_lt_of_le hS0 with hS_eq | hS_pos
  · have hc_zero : ∀ j < n, c j = 0 := fun j hj => by
      have hsq : c j ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (c i)).mp hS_eq.symm j
          (Finset.mem_range.mpr hj)
      exact sq_eq_zero_iff.mp hsq
    have hdiff : ∀ j < n, ∀ᵐ ω ∂P, ‖M (j + 1) ω - M j ω‖ ≤ 0 := fun j hj => by
      simpa [hc_zero j hj] using hdc j hj
    simpa [← hS_eq] using measureReal_sup_norm_ge_le_zero_diffs M hM0 n hr hdiff
  have hD_pos : 0 < D := hD.1
  set lam := r / (D ^ 2 * S)
  have hlam : 0 ≤ lam := div_nonneg hr (mul_nonneg (sq_nonneg D) hS0)
  let e : ℕ → Ω → ℝ := fun j _ => cosh (lam * D * c j) - 1
  have he_sm : ∀ j < n, StronglyMeasurable[ℱ j] (e j) := fun _ _ => stronglyMeasurable_const
  have he_nn : ∀ j < n, ∀ᵐ ω ∂P, 0 ≤ e j ω := fun j _ =>
    Filter.Eventually.of_forall fun _ => by linarith [Real.one_le_cosh (lam * D * c j)]
  have hexp : ∀ j < n, Integrable (fun ω => exp (lam * ‖M (j + 1) ω - M j ω‖)) P :=
    fun j hj => integrable_exp_mul_norm_of_le
      ((hM.integrable (j + 1)).sub (hM.integrable j)).aestronglyMeasurable hlam (hdc j hj)
  have hK : ∀ᵐ ω ∂P, ∏ j ∈ Finset.range n, (1 + e j ω) ≤ exp (lam ^ 2 * D ^ 2 * S / 2) := by
    refine Filter.Eventually.of_forall fun ω => ?_
    calc ∏ j ∈ Finset.range n, (1 + e j ω)
        = ∏ j ∈ Finset.range n, cosh (lam * D * c j) :=
          Finset.prod_congr rfl fun j _ => by dsimp only [e]; ring
      _ ≤ ∏ j ∈ Finset.range n, exp ((lam * D * c j) ^ 2 / 2) :=
          Finset.prod_le_prod₀ (fun j _ => (Real.cosh_pos _).le)
            fun j _ => Real.cosh_le_exp_half_sq _
      _ = exp (∑ j ∈ Finset.range n, (lam * D * c j) ^ 2 / 2) := (Real.exp_sum _ _).symm
      _ = exp (lam ^ 2 * D ^ 2 * S / 2) := by
          congr 1
          dsimp only [S]
          rw [Finset.mul_sum, Finset.sum_div]
          exact Finset.sum_congr rfl fun j _ => by ring
  have hstep : ∀ j < n, ∀ (x : Ω → E) (s : Set Ω),
      StronglyMeasurable[ℱ j] x → MeasurableSet[ℱ j] s →
      Integrable (fun ω => cosh (lam * ‖x ω‖)) P →
      Integrable (fun ω =>
        cosh (lam * ‖x ω‖) * exp (lam * ‖s.indicator (fun ω' => M (j + 1) ω' - M j ω') ω‖)) P →
      (∀ ω ∈ s, ‖x ω‖ ≤ r) →
      P[fun ω => cosh (lam * ‖x ω + s.indicator (fun ω' => M (j + 1) ω' - M j ω') ω‖) | ℱ j] ≤ᵐ[P]
        fun ω => (1 + e j ω) * cosh (lam * ‖x ω‖) := by
    intro j hj x s hx hs hcx _ _
    let d := fun ω => M (j + 1) ω - M j ω
    have hind_int : Integrable (s.indicator d) P :=
      ((hM.integrable (j + 1)).sub (hM.integrable j)).indicator (ℱ.le j s hs)
    have hind_cond := condExp_indicator_martingale_diff_eq_zero hM j hs
    have hind_c : ∀ᵐ ω ∂P, ‖s.indicator d ω‖ ≤ c j := by
      filter_upwards [hdc j hj] with ω hω
      exact (norm_indicator_le_norm_self d ω).trans hω
    have hch := hD.condExp_cosh_norm_add_le_cosh hlam hx hind_int hind_cond hind_c hcx
    simpa [e] using hch
  have htail := stopped_cosh_maximal_le hM hM0 n hlam hr he_sm he_nn hK hexp hstep
  have hexp_eq : -lam * r + lam ^ 2 * D ^ 2 * S / 2 = -(r ^ 2 / (2 * D ^ 2 * S)) := by
    dsimp only [lam]
    field_simp [hD_pos.ne', hS_pos.ne']
    ring
  rwa [mul_assoc, ← Real.exp_add, hexp_eq] at htail

/-- For `2 ≤ q`, an `L^q(μ)`-valued martingale `M` satisfies the Pinelis variance bound
`𝔼‖M n‖² ≤ 𝔼‖M 0‖² + (q - 1) ∑_{k < n} 𝔼‖M (k + 1) - M k‖²`
([Pinelis1994], Proposition 2.1 & 2.5). -/
theorem lp_martingale_integral_norm_sq_le {Ω α : Type*} [MeasurableSpace α] (μ : Measure α)
    {q : ℝ} (hq : 2 ≤ q) [Fact (1 ≤ ENNReal.ofReal q)] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ}
    {M : ℕ → Ω → Lp ℝ (ENNReal.ofReal q) μ} (hM : Martingale M ℱ P) (n : ℕ)
    (hL2 : ∀ k ≤ n, Integrable (fun ω => ‖M k ω‖ ^ 2) P) :
    ∫ ω, ‖M n ω‖ ^ 2 ∂P ≤
      ∫ ω, ‖M 0 ω‖ ^ 2 ∂P + (q - 1) * ∑ k ∈ Finset.range n, ∫ ω, ‖M (k + 1) ω - M k ω‖ ^ 2 ∂P := by
  have h := (isTwoSmooth_lp μ hq).integral_norm_sq_le hM n hL2
  rwa [Real.sq_sqrt (by linarith : 0 ≤ q - 1)] at h

/-- **Pinelis (1994), Theorem 3.5 for `L^q(μ)` (`2 ≤ q`) martingales**:
if `‖M (j + 1) - M j‖ ≤ c_j` a.s. and `M 0 = 0` a.s., then
`P(sup_{k ≤ n} ‖M_k‖ ≥ r) ≤ 2 exp (-r² / (2 (q - 1) ∑_{j < n} c_j²))`. -/
theorem lp_martingale_measureReal_sup_norm_ge_le_hoeffding {Ω α : Type*} [MeasurableSpace α]
    (μ : Measure α) {q : ℝ} (hq : 2 ≤ q) [Fact (1 ≤ ENNReal.ofReal q)] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {M : ℕ → Ω → Lp ℝ (ENNReal.ofReal q) μ} (hM : Martingale M ℱ P) (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0)
    (n : ℕ) {c : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hdc : ∀ j < n, ∀ᵐ ω ∂P, ‖M (j + 1) ω - M j ω‖ ≤ c j) :
    P.real {ω | ∃ k ≤ n, r ≤ ‖M k ω‖} ≤
      2 * exp (-(r ^ 2 / (2 * (q - 1) * ∑ j ∈ Finset.range n, c j ^ 2))) := by
  have h := (isTwoSmooth_lp μ hq).measureReal_sup_norm_ge_le_hoeffding hM hM0 n hr hdc
  rwa [Real.sq_sqrt (by linarith : 0 ≤ q - 1)] at h


end Cslib.ForMathlib.Probability
