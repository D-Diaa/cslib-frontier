/-
Copyright (c) 2025 Stefan Kebekus, 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus, Matteo Cipollina, Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/Complex/EntireZeroCounting.lean`)

public import CslibFrontier.Init
public import Mathlib.Analysis.Complex.ValueDistribution.LogCounting.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Jensen zero-counting bounds and Hadamard–Borel zero-exponent summability

This file establishes Jensen's formula for `ValueDistribution.logCounting` on entire functions,
closed-ball zero-counting bounds under finite-order exponential radial-power growth
`‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ)` (`0 ≤ ρ`), and Hadamard's zero-exponent summability
theorem ([Hadamard1893], Part II, §§27–28, pp. 198–204).

Hadamard proves the root-modulus growth theorem (§27, p. 202) and deduces convergence of
`∑ ρ_p ^ (-(E + 1))` for any integer `E + 1 > λ` (§28, pp. 202–204) via Taylor-coefficient
determinants; here the same convergence-exponent conclusion for every `τ > ρ` and `n > ρ` is
obtained via Jensen's formula and dyadic-shell estimates on `(MeromorphicOn.divisor f Set.univ)`.

Adapted from `AlexKontorovich/PrimeNumberTheoremAnd` (commit
`471f10c8164d59ed782680c5cd5d884e632e43c9`, Apache-2.0; source modules
`Analysis.Complex.ValueDistribution.LogCounting.{Basic,Growth}`,
`Analysis.Complex.HadamardFactorization.Summability`, and
`Analysis.SpecialFunctions.Log.Dyadic`), reusing Mathlib's `sum_toClosedBall_le_logCounting` and
`locallyFinsuppWithin.discreteSupport`.

## Main definitions

* `Cslib.ForMathlib.Complex.massClosedBall₀`: multiplicity-weighted count of nonzero support points
  in a closed ball `closedBall 0 |R|`.

## Main results

* `Cslib.ForMathlib.Complex.massClosedBall₀_mono`: monotonicity of `massClosedBall₀` in `|R|`.
* `Cslib.ForMathlib.Complex.finite_nonzero_support_norm_le` and
  `Cslib.ForMathlib.Complex.ncard_nonzero_support_norm_le_massClosedBall₀`: finiteness and
  cardinality bound for nonzero zeros inside a closed ball.
* `Cslib.ForMathlib.Complex.jensen_formula_logCounting_eq_circleAverage_sub_log_trailingCoeff`:
  Jensen's formula for `ValueDistribution.logCounting f 0 R` of an entire function `f`.
* `Cslib.ForMathlib.Complex.log_two_mul_massClosedBall₀_le_logCounting`: Jensen counting
  inequality `Real.log 2 * massClosedBall₀ D R ≤ D.logCounting (2 * R)` for `1 ≤ R`.
* `Cslib.ForMathlib.Complex.logCounting_divisor_le_of_log_growth` and
  `Cslib.ForMathlib.Complex.massClosedBall₀_divisor_le_of_growth`: `O((1 + R) ^ ρ)` bounds under
  `‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ)`.
* `Cslib.ForMathlib.Complex.tsum_dyadicShell_divisor_norm_inv_rpow_le_geometric_of_exp_growth`:
  explicit geometric dyadic-shell upper bound.
* `Cslib.ForMathlib.Complex.summable_norm_inv_rpow_of_exp_growth`,
  `Cslib.ForMathlib.Complex.summable_norm_inv_rpow_support_of_exp_growth`, and
  `Cslib.ForMathlib.Complex.summable_norm_inv_pow_of_exp_growth`: Hadamard–Borel zero-exponent
  summability for every `τ > ρ` and integer `n > ρ` ([Hadamard1893], Part II, §§27–28).

## References

* [J. Hadamard, *Étude sur les propriétés des fonctions entières et en particulier d'une fonction
  considérée par Riemann*, J. Math. Pures Appl. (4) 9 (1893), 171–215][Hadamard1893]
-/

public section

noncomputable section

open Filter Function MeromorphicOn Metric Real Set
open scoped Topology

namespace Cslib.ForMathlib.Complex

/-! ### Closed-ball zero mass and cardinality bounds -/

open Classical in
/-- Total multiplicity of nonzero support points of `D` in `closedBall (0 : E) |R|`. -/
@[expose] def massClosedBall₀ {E : Type*} [NormedAddCommGroup E]
    (D : Function.locallyFinsupp E ℤ) (R : ℝ) : ℝ :=
  ∑ᶠ z : E, if z = 0 then (0 : ℝ) else (D.toClosedBall R z : ℝ)

open Classical in
private lemma finite_support_massClosedBall₀_term {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] (D : Function.locallyFinsupp E ℤ) (R : ℝ) :
    (Function.support fun z : E =>
      if z = 0 then (0 : ℝ) else (D.toClosedBall R z : ℝ)).Finite := by
  refine ((D.toClosedBall R).finiteSupport (isCompact_closedBall (0 : E) |R|)).subset ?_
  intro z hz
  rw [Function.mem_support] at hz ⊢
  intro hz0
  exact hz (by simp [hz0])

/-- For a non-negative `D`, `massClosedBall₀ D R` is non-negative. -/
theorem massClosedBall₀_nonneg {E : Type*} [NormedAddCommGroup E]
    {D : Function.locallyFinsupp E ℤ} (hD : 0 ≤ D) (R : ℝ) :
    0 ≤ massClosedBall₀ D R := by
  classical
  refine finsum_nonneg fun z => ?_
  by_cases hz : z = 0
  · simp [hz]
  · simp only [ite_eq_right hz]
    exact Int.cast_nonneg
      (by simpa using map_nonneg (Function.locallyFinsuppWithin.toClosedBall R) hD z)

/-- Monotonicity of `massClosedBall₀` in `|R|` for non-negative `D`. -/
theorem massClosedBall₀_mono {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {D : Function.locallyFinsupp E ℤ} (hD : 0 ≤ D) {R₁ R₂ : ℝ} (hR : |R₁| ≤ |R₂|) :
    massClosedBall₀ D R₁ ≤ massClosedBall₀ D R₂ := by
  classical
  refine finsum_le_finsum (finite_support_massClosedBall₀_term D R₁)
    (finite_support_massClosedBall₀_term D R₂) fun z => ?_
  by_cases hz0 : z = 0
  · simp [hz0]
  · simp only [ite_eq_right hz0]
    by_cases hz1 : z ∈ closedBall (0 : E) |R₁|
    · have hz2 : z ∈ closedBall (0 : E) |R₂| := closedBall_subset_closedBall hR hz1
      rw [D.toClosedBall_eval_within hz1, D.toClosedBall_eval_within hz2]
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz1, Int.cast_zero]
      exact Int.cast_nonneg
        (by simpa using map_nonneg (Function.locallyFinsuppWithin.toClosedBall R₂) hD z)

/-- Nonzero support points of `D` in the closed ball of radius `R` form a finite set. -/
theorem finite_nonzero_support_norm_le {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (D : Function.locallyFinsupp E ℤ) (R : ℝ) :
    {z : E | z ∈ D.support ∧ z ≠ 0 ∧ ‖z‖ ≤ R}.Finite := by
  refine ((D.toClosedBall R).finiteSupport (isCompact_closedBall (0 : E) |R|)).subset ?_
  rintro z ⟨hzD, -, hzR⟩
  rw [Function.mem_support, D.toClosedBall_eval_within
    (mem_closedBall_zero_iff.mpr (hzR.trans (le_abs_self R)))]
  exact hzD

private lemma tsum_divisor_norm_le_massClosedBall₀ {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] {D : Function.locallyFinsupp E ℤ} (hD : 0 ≤ D) {R : ℝ}
    {s : Set E} (hs : ∀ z ∈ s, z ∈ D.support ∧ z ≠ 0 ∧ ‖z‖ ≤ R) :
    ∑' z : s, (D z.val : ℝ) ≤ massClosedBall₀ D R := by
  classical
  have hsfin : s.Finite := (finite_nonzero_support_norm_le D R).subset hs
  have : Fintype s := hsfin.fintype
  let g : E → ℝ := fun z => if z = 0 then 0 else (D.toClosedBall R z : ℝ)
  have hg_nonneg : ∀ z, 0 ≤ g z := fun z => by
    by_cases hz : z = 0
    · simp [g, hz]
    · simp only [g, ite_eq_right hz]
      exact Int.cast_nonneg
        (by simpa using map_nonneg (Function.locallyFinsuppWithin.toClosedBall R) hD z)
  have hg_eq : ∀ z : s, (D z.val : ℝ) = g z.val := fun z => by
    obtain ⟨-, hz0, hzR⟩ := hs z.val z.property
    simp only [g, ite_eq_right hz0]
    rw [D.toClosedBall_eval_within (mem_closedBall_zero_iff.mpr (hzR.trans (le_abs_self R)))]
  have htsum : ∑' z : s, (D z.val : ℝ) = ∑ z ∈ hsfin.toFinset, g z := by
    rw [tsum_congr hg_eq, tsum_fintype]
    exact (Finset.sum_subtype hsfin.toFinset (fun z => hsfin.mem_toFinset) g).symm
  rw [htsum, massClosedBall₀]
  let F : Finset E := hsfin.toFinset ∪ (finite_support_massClosedBall₀_term D R).toFinset
  have hsub : hsfin.toFinset ⊆ F := Finset.subset_union_left
  have hsupp : Function.support g ⊆ F := fun z hz =>
    Finset.mem_union_right _ ((finite_support_massClosedBall₀_term D R).mem_toFinset.2 hz)
  rw [finsum_eq_sum_of_support_subset g hsupp]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => hg_nonneg z

/-- The number of distinct nonzero support points in a closed ball is at most `massClosedBall₀`. -/
theorem ncard_nonzero_support_norm_le_massClosedBall₀ {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] {D : Function.locallyFinsupp E ℤ} (hD : 0 ≤ D) (R : ℝ) :
    ({z : E | z ∈ D.support ∧ z ≠ 0 ∧ ‖z‖ ≤ R}.ncard : ℝ) ≤ massClosedBall₀ D R := by
  set s : Set E := {z : E | z ∈ D.support ∧ z ≠ 0 ∧ ‖z‖ ≤ R}
  have hs : s.Finite := finite_nonzero_support_norm_le D R
  have : Fintype s := hs.fintype
  have h1 : (s.ncard : ℝ) = ∑' _z : s, (1 : ℝ) := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, tsum_fintype, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [h1]
  have hle : ∑' z : s, (1 : ℝ) ≤ ∑' z : s, (D z.val : ℝ) := by
    refine Summable.tsum_le_tsum (fun z => ?_) Summable.of_finite Summable.of_finite
    have hne : D z.val ≠ 0 := z.property.1
    have h0 : 0 ≤ D z.val := hD z.val
    exact_mod_cast show (1 : ℤ) ≤ D z.val by omega
  exact hle.trans (tsum_divisor_norm_le_massClosedBall₀ hD fun _ hz => hz)

/-! ### Jensen's formula and growth bounds on integrated counting -/

private lemma logCounting_zero_eq_logCounting_divisor {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    ValueDistribution.logCounting f 0 =
      Function.locallyFinsuppWithin.logCounting (MeromorphicOn.divisor f Set.univ) := by
  have hD : 0 ≤ MeromorphicOn.divisor f Set.univ :=
    (hf.differentiableOn.analyticOnNhd isOpen_univ).divisor_nonneg
  rw [ValueDistribution.logCounting_zero, posPart_eq_self.mpr hD]

/-- Jensen's formula for `ValueDistribution.logCounting` on the zero divisor of an entire
function `f`. -/
theorem jensen_formula_logCounting_eq_circleAverage_sub_log_trailingCoeff {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {R : ℝ} (hR : R ≠ 0) :
    ValueDistribution.logCounting f 0 R =
      Real.circleAverage (fun z => Real.log ‖f z‖) 0 R -
        Real.log ‖meromorphicTrailingCoeffAt f 0‖ := by
  have hf_mero : Meromorphic f := fun z => (hf.analyticAt z).meromorphicAt
  have hD : 0 ≤ MeromorphicOn.divisor f Set.univ :=
    (hf.differentiableOn.analyticOnNhd isOpen_univ).divisor_nonneg
  have htop : ValueDistribution.logCounting f ⊤ R = 0 := by
    rw [ValueDistribution.logCounting_top, negPart_eq_zero.mpr hD, map_zero, Pi.zero_apply]
  simpa [htop] using
    ValueDistribution.logCounting_zero_sub_logCounting_top_eq_circleAverage_sub_const hf_mero hR

/-- Jensen's zero-counting inequality: for non-negative `D` on `ℂ` and `1 ≤ R`,
`Real.log 2 * massClosedBall₀ D R ≤ D.logCounting (2 * R)`. -/
theorem log_two_mul_massClosedBall₀_le_logCounting {D : Function.locallyFinsupp ℂ ℤ}
    (hD : 0 ≤ D) {R : ℝ} (hR : 1 ≤ R) :
    Real.log 2 * massClosedBall₀ D R ≤ Function.locallyFinsuppWithin.logCounting D (2 * R) := by
  classical
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hmass : massClosedBall₀ D R ≤ ∑ᶠ z : ℂ, (D.toClosedBall R z : ℝ) := by
    refine finsum_le_finsum (finite_support_massClosedBall₀_term D R)
      (((D.toClosedBall R).finiteSupport (isCompact_closedBall (0 : ℂ) |R|)).subset
        fun z hz => by simpa [Function.mem_support] using hz) fun z => ?_
    by_cases hz : z = 0
    · simp only [ite_eq_left hz]
      exact Int.cast_nonneg
        (by simpa using map_nonneg (Function.locallyFinsuppWithin.toClosedBall R) hD z)
    · simp [ite_eq_right hz]
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hdiv : (2 * R) / R = 2 := by field_simp [hRpos.ne']
  calc Real.log 2 * massClosedBall₀ D R
      ≤ (∑ᶠ z : ℂ, (D.toClosedBall R z : ℝ)) * Real.log ((2 * R) / R) := by
        rw [hdiv, mul_comm]
        exact mul_le_mul_of_nonneg_right hmass hlog2
    _ ≤ D.logCounting (2 * R) :=
        Function.locallyFinsuppWithin.sum_toClosedBall_le_logCounting hD hR (by linarith)

private lemma const_of_exp_growth_lt_zero {f : ℂ → ℂ} {ρ C : ℝ}
    (hρ : 0 ≤ ρ) (hf : Differentiable ℂ f) (hf_ne : f ≠ 0)
    (hC : ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ)) (hCneg : C < 0) :
    ρ = 0 ∧ (∃ c : ℂ, c ≠ 0 ∧ f = fun _ => c) ∧
      0 ≤ C + |Real.log ‖meromorphicTrailingCoeffAt f 0‖| := by
  have hbdd : Bornology.IsBounded (Set.range f) :=
    isBounded_iff_forall_norm_le.2 ⟨1, by
      rintro _ ⟨z, rfl⟩
      exact (hC z).trans <| Real.exp_le_one_iff.mpr <|
        mul_nonpos_of_nonpos_of_nonneg hCneg.le (by positivity)⟩
  obtain ⟨c, hc_eq⟩ := hf.exists_eq_const_of_bounded hbdd
  have hfc : f = fun _ => c := hc_eq
  subst hfc
  have hc : c ≠ 0 := fun hc0 => hf_ne (by ext; simp [hc0])
  have hρ0 : ρ = 0 := by
    by_contra hρne
    have hρpos : 0 < ρ := lt_of_le_of_ne hρ (Ne.symm hρne)
    obtain ⟨R, hR, hR1⟩ := ((tendsto_rpow_atTop hρpos).eventually_gt_atTop
      (-Real.log ‖c‖ / (-C))).and (eventually_ge_atTop (1 : ℝ)) |>.exists
    have hle := hC (R - 1 : ℝ)
    have hnorm : 1 + ‖((R - 1 : ℝ) : ℂ)‖ = R := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      ring
    rw [hnorm] at hle
    have hlog := Real.log_le_log (norm_pos_iff.mpr hc) hle
    rw [Real.log_exp] at hlog
    have hmul : -Real.log ‖c‖ < (-C) * R ^ ρ := by
      simpa [mul_comm] using (div_lt_iff₀ (neg_pos.mpr hCneg)).mp hR
    linarith
  have hc_le : ‖c‖ ≤ Real.exp C := by simpa using hC 0
  have hlogc : Real.log ‖c‖ ≤ C := (Real.log_le_iff_le_exp (norm_pos_iff.mpr hc)).2 hc_le
  refine ⟨hρ0, ⟨c, hc, rfl⟩, ?_⟩
  rw [meromorphicTrailingCoeffAt_const]
  linarith [neg_le_abs (Real.log ‖c‖)]

/-- An entire growth bound `‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ)` (`0 ≤ ρ`, `f ≠ 0`) controls
`ValueDistribution.logCounting f 0 R` by `O((1 + |R|) ^ ρ)`. -/
theorem logCounting_divisor_le_of_log_growth {f : ℂ → ℂ} {ρ C : ℝ}
    (hρ : 0 ≤ ρ) (hf : Differentiable ℂ f) (hf_ne : f ≠ 0)
    (hC : ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ)) (R : ℝ) :
    ValueDistribution.logCounting f 0 R ≤
      C * (1 + |R|) ^ ρ + |Real.log ‖meromorphicTrailingCoeffAt f 0‖| := by
  by_cases hC0 : 0 ≤ C
  · rcases eq_or_ne R 0 with rfl | hR
    · simp only [ValueDistribution.logCounting_eval_zero, abs_zero, add_zero]
      positivity
    · have hEq := jensen_formula_logCounting_eq_circleAverage_sub_log_trailingCoeff hf hR
      have hf_sphere : MeromorphicOn f (sphere (0 : ℂ) |R|) := fun z _ =>
        (hf.analyticAt z).meromorphicAt
      have hInt : CircleIntegrable (fun z : ℂ => Real.log ‖f z‖) 0 R :=
        MeromorphicOn.circleIntegrable_log_norm hf_sphere
      have hbound : ∀ z ∈ sphere (0 : ℂ) |R|, Real.log ‖f z‖ ≤ C * (1 + |R|) ^ ρ := by
        intro z hz
        have hzn : ‖z‖ = |R| := by simpa [mem_sphere, dist_zero_right] using hz
        by_cases hfz : f z = 0
        · rw [hfz, norm_zero, Real.log_zero]
          positivity
        · have hlog := Real.log_le_log (norm_pos_iff.mpr hfz) (hC z)
          rwa [Real.log_exp, hzn] at hlog
      have hAvg := circleAverage_mono_on_of_le_circle hInt hbound
      linarith [neg_le_abs (Real.log ‖meromorphicTrailingCoeffAt f 0‖)]
  · obtain ⟨hρ0, ⟨c, -, rfl⟩, hconst⟩ :=
      const_of_exp_growth_lt_zero hρ hf hf_ne hC (lt_of_not_ge hC0)
    simp only [hρ0, Real.rpow_zero, mul_one, ValueDistribution.logCounting_const, Pi.zero_apply]
    exact hconst

/-- Under `‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ)` (`0 ≤ ρ`, `f ≠ 0`), the closed-ball nonzero
divisor mass at radius `R ≥ 1` is `O((1 + R) ^ ρ)`. -/
theorem massClosedBall₀_divisor_le_of_growth {f : ℂ → ℂ} {ρ C : ℝ}
    (hρ : 0 ≤ ρ) (hf : Differentiable ℂ f) (hf_ne : f ≠ 0)
    (hC : ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ)) {R : ℝ} (hR : 1 ≤ R) :
    massClosedBall₀ (MeromorphicOn.divisor f Set.univ) R ≤
      (C * (1 + 2 * R) ^ ρ + |Real.log ‖meromorphicTrailingCoeffAt f 0‖|) / Real.log 2 := by
  have hD : 0 ≤ MeromorphicOn.divisor f Set.univ :=
    (hf.differentiableOn.analyticOnNhd isOpen_univ).divisor_nonneg
  have hlow := log_two_mul_massClosedBall₀_le_logCounting hD hR
  have hupp := logCounting_divisor_le_of_log_growth hρ hf hf_ne hC (2 * R)
  rw [logCounting_zero_eq_logCounting_divisor hf] at hupp
  have h2R : |2 * R| = 2 * R := abs_of_pos (by linarith)
  rw [h2R] at hupp
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  exact (le_div_iff₀ hlog2pos).2 (by linarith [hlow.trans hupp])

/-! ### Dyadic-shell estimates and Hadamard–Borel zero-exponent summability -/

private lemma exists_pos_le_norm_of_divisor_support {E : Type*} [NormedAddCommGroup E]
    (D : Function.locallyFinsupp E ℤ) :
    ∃ r0 : ℝ, 0 < r0 ∧ ∀ z ∈ D.support, z ≠ 0 → r0 ≤ ‖z‖ := by
  by_cases h0 : (0 : E) ∈ D.support
  · obtain ⟨r0, hr0pos, hr0⟩ :=
      Metric.exists_ball_inter_eq_singleton_of_mem_discrete D.discreteSupport h0
    refine ⟨r0, hr0pos, fun z hzD hz0 => le_of_not_gt fun hlt => ?_⟩
    have hmem : z ∈ ball (0 : E) r0 ∩ D.support :=
      ⟨by simpa [mem_ball, dist_zero_right] using hlt, hzD⟩
    rw [hr0, mem_singleton_iff] at hmem
    exact hz0 hmem
  · have hopen : IsOpen (D.support)ᶜ := (D.closedSupport isClosed_univ).isOpen_compl
    obtain ⟨r0, hr0pos, hr0⟩ := Metric.isOpen_iff.1 hopen 0 h0
    refine ⟨r0, hr0pos, fun z hzD _ => le_of_not_gt fun hlt => ?_⟩
    have hmem : z ∈ ball (0 : E) r0 := by simpa [mem_ball, dist_zero_right] using hlt
    exact hr0 hmem hzD

private lemma one_add_two_mul_dyadic_rpow_le {r0 ρ : ℝ} (hr0 : 0 < r0) (hρ : 0 ≤ ρ) (k : ℕ) :
    (1 + 2 * (r0 * (2 : ℝ) ^ (k + 1))) ^ ρ ≤ (1 + 4 * r0) ^ ρ * ((2 : ℝ) ^ ρ) ^ k := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hbase : 1 + 2 * (r0 * (2 : ℝ) ^ (k + 1)) ≤ (1 + 4 * r0) * (2 : ℝ) ^ k := by
    rw [pow_succ]
    nlinarith
  have hnonneg : 0 ≤ 1 + 2 * (r0 * (2 : ℝ) ^ (k + 1)) := by positivity
  calc (1 + 2 * (r0 * (2 : ℝ) ^ (k + 1))) ^ ρ
      ≤ ((1 + 4 * r0) * (2 : ℝ) ^ k) ^ ρ := Real.rpow_le_rpow hnonneg hbase hρ
    _ = (1 + 4 * r0) ^ ρ * ((2 : ℝ) ^ k) ^ ρ :=
        Real.mul_rpow (by positivity) (by positivity)
    _ = (1 + 4 * r0) ^ ρ * ((2 : ℝ) ^ ρ) ^ k := by
        congr 1
        rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num),
          mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]

private lemma dyadic_rpow_neg_eq (r0 τ : ℝ) (hr0 : 0 < r0) (k : ℕ) :
    (r0 * (2 : ℝ) ^ k) ^ (-τ) = r0 ^ (-τ) * ((2 : ℝ) ^ (-τ)) ^ k := by
  rw [Real.mul_rpow hr0.le (by positivity), ← Real.rpow_natCast (2 : ℝ) k,
    ← Real.rpow_mul (by norm_num), mul_comm (k : ℝ) (-τ),
    Real.rpow_mul (by norm_num), Real.rpow_natCast]

/-- Explicit geometric dyadic-shell upper bound for the weighted inverse-power sum of nonzero
zeros of an entire function `f` satisfying `‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ)`. -/
theorem tsum_dyadicShell_divisor_norm_inv_rpow_le_geometric_of_exp_growth
    {f : ℂ → ℂ} {ρ τ C r0 : ℝ}
    (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) (hf : Differentiable ℂ f) (hf_ne : f ≠ 0)
    (hC : ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ))
    (hr0 : 0 < r0) (k : ℕ) (hk : 1 ≤ r0 * (2 : ℝ) ^ (k + 1)) :
    (∑' z : {z : ℂ // z ∈ (MeromorphicOn.divisor f Set.univ).support ∧ z ≠ 0 ∧
        r0 * (2 : ℝ) ^ k ≤ ‖z‖ ∧ ‖z‖ < r0 * (2 : ℝ) ^ (k + 1)},
      ((MeromorphicOn.divisor f Set.univ z.val : ℤ) : ℝ) * ‖z.val‖ ^ (-τ)) ≤
      ((C / Real.log 2) * (1 + 4 * r0) ^ ρ * r0 ^ (-τ)) * ((2 : ℝ) ^ (ρ - τ)) ^ k +
        ((|Real.log ‖meromorphicTrailingCoeffAt f 0‖| / Real.log 2) * r0 ^ (-τ)) *
          ((2 : ℝ) ^ (-τ)) ^ k := by
  set D := MeromorphicOn.divisor f Set.univ
  have hD : 0 ≤ D := (hf.differentiableOn.analyticOnNhd isOpen_univ).divisor_nonneg
  by_cases hC0 : 0 ≤ C
  · set rk : ℝ := r0 * (2 : ℝ) ^ k
    set Rk : ℝ := r0 * (2 : ℝ) ^ (k + 1)
    set S := {z : ℂ | z ∈ D.support ∧ z ≠ 0 ∧ rk ≤ ‖z‖ ∧ ‖z‖ < Rk}
    have hSfin : S.Finite := (finite_nonzero_support_norm_le D Rk).subset fun z hz =>
      ⟨hz.1, hz.2.1, hz.2.2.2.le⟩
    have : Fintype S := hSfin.fintype
    have hrk_pos : 0 < rk := mul_pos hr0 (by positivity)
    have htsum_le : (∑' z : S, (D z.val : ℝ) * ‖z.val‖ ^ (-τ)) ≤
        (∑' z : S, (D z.val : ℝ)) * rk ^ (-τ) := by
      rw [← tsum_mul_right]
      refine Summable.tsum_le_tsum (fun z => ?_) Summable.of_finite Summable.of_finite
      have hDz : (0 : ℝ) ≤ (D z.val : ℝ) := Int.cast_nonneg (hD z.val)
      have hrpow := Real.rpow_le_rpow_of_nonpos hrk_pos z.property.2.2.1 (neg_nonpos.mpr hτ)
      exact mul_le_mul_of_nonneg_left hrpow hDz
    have hsumD : (∑' z : S, (D z.val : ℝ)) ≤ massClosedBall₀ D Rk :=
      tsum_divisor_norm_le_massClosedBall₀ hD fun z hz => ⟨hz.1, hz.2.1, hz.2.2.2.le⟩
    have hmass := massClosedBall₀_divisor_le_of_growth hρ hf hf_ne hC hk
    have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have hpoly := one_add_two_mul_dyadic_rpow_le hr0 hρ k
    have hgrowth : massClosedBall₀ D Rk ≤
        (C * ((1 + 4 * r0) ^ ρ * ((2 : ℝ) ^ ρ) ^ k) +
          |Real.log ‖meromorphicTrailingCoeffAt f 0‖|) / Real.log 2 :=
      hmass.trans (by gcongr)
    have hrpow_nonneg : 0 ≤ rk ^ (-τ) := Real.rpow_nonneg hrk_pos.le _
    have hcomb := htsum_le.trans <| mul_le_mul_of_nonneg_right (hsumD.trans hgrowth) hrpow_nonneg
    have h2sub : (2 : ℝ) ^ (ρ - τ) = (2 : ℝ) ^ ρ * (2 : ℝ) ^ (-τ) := by
      rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    refine hcomb.trans_eq ?_
    rw [dyadic_rpow_neg_eq r0 τ hr0 k, h2sub, mul_pow]
    ring
  · obtain ⟨hρ0, ⟨c, -, hc⟩, hconst⟩ :=
      const_of_exp_growth_lt_zero hρ hf hf_ne hC (lt_of_not_ge hC0)
    have hD0 : D = 0 := by simp [D, hc]
    have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have hsum0 : (∑' z : {z : ℂ // z ∈ D.support ∧ z ≠ 0 ∧
        r0 * (2 : ℝ) ^ k ≤ ‖z‖ ∧ ‖z‖ < r0 * (2 : ℝ) ^ (k + 1)},
        ((D z.val : ℤ) : ℝ) * ‖z.val‖ ^ (-τ)) = 0 := by
      simp [hD0]
    rw [hsum0, hρ0, zero_sub, Real.rpow_zero, mul_one]
    have hcoeff : 0 ≤ (C + |Real.log ‖meromorphicTrailingCoeffAt f 0‖|) / Real.log 2 :=
      div_nonneg hconst hlog2pos.le
    have hfac : 0 ≤ r0 ^ (-τ) * ((2 : ℝ) ^ (-τ)) ^ k :=
      mul_nonneg (Real.rpow_nonneg hr0.le _) (pow_nonneg (Real.rpow_nonneg (by norm_num) _) _)
    have hnonneg : 0 ≤ ((C + |Real.log ‖meromorphicTrailingCoeffAt f 0‖|) / Real.log 2) *
        (r0 ^ (-τ) * ((2 : ℝ) ^ (-τ)) ^ k) := mul_nonneg hcoeff hfac
    exact hnonneg.trans_eq (by ring)

private lemma dyadicShell_exists_unique {r0 : ℝ} (hr0 : 0 < r0) {x : ℝ} (hx : r0 ≤ x) :
    ∃! k : ℕ, r0 * (2 : ℝ) ^ k ≤ x ∧ x < r0 * (2 : ℝ) ^ (k + 1) := by
  have hx1 : 1 ≤ x / r0 := (one_le_div hr0).2 hx
  have hxpos : 0 < x / r0 := zero_lt_one.trans_le hx1
  refine ⟨⌊Real.logb 2 (x / r0)⌋₊, ⟨?_, ?_⟩, fun k hk => ?_⟩
  · have hle : (2 : ℝ) ^ (⌊Real.logb 2 (x / r0)⌋₊ : ℝ) ≤ x / r0 :=
      (Real.le_logb_iff_rpow_le (by norm_num) hxpos).1 <|
        Nat.floor_le (Real.logb_nonneg (by norm_num) hx1)
    rw [Real.rpow_natCast] at hle
    rw [mul_comm]
    exact (le_div_iff₀ hr0).1 hle
  · have hlt : x / r0 < (2 : ℝ) ^ ((⌊Real.logb 2 (x / r0)⌋₊ : ℝ) + 1) :=
      (Real.logb_lt_iff_lt_rpow (by norm_num) hxpos).1 (Nat.lt_floor_add_one _)
    have hcast : (⌊Real.logb 2 (x / r0)⌋₊ : ℝ) + 1 = ((⌊Real.logb 2 (x / r0)⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast
      rfl
    rw [hcast, Real.rpow_natCast] at hlt
    rw [mul_comm]
    exact (div_lt_iff₀ hr0).1 hlt
  · set m := ⌊Real.logb 2 (x / r0)⌋₊
    have hm1 : r0 * (2 : ℝ) ^ m ≤ x := by
      have hle : (2 : ℝ) ^ (m : ℝ) ≤ x / r0 :=
        (Real.le_logb_iff_rpow_le (by norm_num) hxpos).1 <|
          Nat.floor_le (Real.logb_nonneg (by norm_num) hx1)
      rw [Real.rpow_natCast] at hle
      rw [mul_comm]
      exact (le_div_iff₀ hr0).1 hle
    have hm2 : x < r0 * (2 : ℝ) ^ (m + 1) := by
      have hlt : x / r0 < (2 : ℝ) ^ ((m : ℝ) + 1) :=
        (Real.logb_lt_iff_lt_rpow (by norm_num) hxpos).1 (Nat.lt_floor_add_one _)
      have hcast : (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast, Real.rpow_natCast] at hlt
      rw [mul_comm]
      exact (div_lt_iff₀ hr0).1 hlt
    have h1 : (2 : ℝ) ^ k < (2 : ℝ) ^ (m + 1) :=
      lt_of_mul_lt_mul_left (hk.1.trans_lt hm2) hr0.le
    have h2 : (2 : ℝ) ^ m < (2 : ℝ) ^ (k + 1) :=
      lt_of_mul_lt_mul_left (hm1.trans_lt hk.2) hr0.le
    have hk1 : k < m + 1 := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h1
    have hk2 : m < k + 1 := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h2
    omega

private lemma summable_shell_rpow_of_exp_growth {f : ℂ → ℂ} {ρ τ C r0 : ℝ}
    (hρ : 0 ≤ ρ) (hτ : ρ < τ) (hf : Differentiable ℂ f) (hf_ne : f ≠ 0)
    (hC : ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ)) (hr0 : 0 < r0) :
    Summable fun k : ℕ =>
      ∑' a : {a : {z : ℂ // z ∈ (MeromorphicOn.divisor f Set.univ).support ∧ z ≠ 0} |
          r0 * (2 : ℝ) ^ k ≤ ‖a.val‖ ∧ ‖a.val‖ < r0 * (2 : ℝ) ^ (k + 1)},
        ((MeromorphicOn.divisor f Set.univ a.val.val : ℤ) : ℝ) * ‖a.val.val‖ ^ (-τ) := by
  set D := MeromorphicOn.divisor f Set.univ
  have hD : 0 ≤ D := (hf.differentiableOn.analyticOnNhd isOpen_univ).divisor_nonneg
  have hτpos : 0 < τ := lt_of_le_of_lt hρ hτ
  let q : ℝ := (2 : ℝ) ^ (ρ - τ)
  let qσ : ℝ := (2 : ℝ) ^ (-τ)
  have hq_lt : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.2 hτ)
  have hqσ_lt : qσ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hτpos)
  have hgeom_q : Summable fun k : ℕ => q ^ k :=
    summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _) hq_lt
  have hgeom_qσ : Summable fun k : ℕ => qσ ^ k :=
    summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _) hqσ_lt
  obtain ⟨k0, hk0⟩ := eventually_atTop.1
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_ge_atTop (1 / r0))
  let A : ℝ := (C / Real.log 2) * (1 + 4 * r0) ^ ρ * r0 ^ (-τ)
  let B : ℝ := (|Real.log ‖meromorphicTrailingCoeffAt f 0‖| / Real.log 2) * r0 ^ (-τ)
  have hmajor : Summable fun k : ℕ => (A * q ^ k0) * q ^ k + (B * qσ ^ k0) * qσ ^ k :=
    (hgeom_q.mul_left (A * q ^ k0)).add (hgeom_qσ.mul_left (B * qσ ^ k0))
  refine (summable_nat_add_iff k0).1 (hmajor.of_nonneg_of_le (fun k => tsum_nonneg fun a =>
    mul_nonneg (Int.cast_nonneg (hD a.val.val)) (Real.rpow_nonneg (norm_nonneg _) _)) fun k => ?_)
  let e : {a : {z : ℂ // z ∈ D.support ∧ z ≠ 0} |
      r0 * (2 : ℝ) ^ (k + k0) ≤ ‖a.val‖ ∧ ‖a.val‖ < r0 * (2 : ℝ) ^ (k + k0 + 1)} ≃
      {z : ℂ // z ∈ D.support ∧ z ≠ 0 ∧
        r0 * (2 : ℝ) ^ (k + k0) ≤ ‖z‖ ∧ ‖z‖ < r0 * (2 : ℝ) ^ (k + k0 + 1)} :=
    { toFun := fun a => ⟨a.val.val, a.val.property.1, a.val.property.2, a.property.1, a.property.2⟩
      invFun := fun z => ⟨⟨z.val, z.property.1, z.property.2.1⟩,
        z.property.2.2.1, z.property.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hk_ge_one : 1 ≤ r0 * (2 : ℝ) ^ (k + k0 + 1) := by
    have hpow : 1 / r0 ≤ (2 : ℝ) ^ (k + k0 + 1) := hk0 (k + k0 + 1) (by omega)
    simpa [one_div, hr0.ne'] using mul_le_mul_of_nonneg_left hpow hr0.le
  have htsum_eq :
      (∑' a : {a : {z : ℂ // z ∈ D.support ∧ z ≠ 0} |
          r0 * (2 : ℝ) ^ (k + k0) ≤ ‖a.val‖ ∧ ‖a.val‖ < r0 * (2 : ℝ) ^ (k + k0 + 1)},
        ((D a.val.val : ℤ) : ℝ) * ‖a.val.val‖ ^ (-τ)) =
      ∑' z : {z : ℂ // z ∈ D.support ∧ z ≠ 0 ∧
          r0 * (2 : ℝ) ^ (k + k0) ≤ ‖z‖ ∧ ‖z‖ < r0 * (2 : ℝ) ^ (k + k0 + 1)},
        ((D z.val : ℤ) : ℝ) * ‖z.val‖ ^ (-τ) :=
    e.tsum_eq fun z => ((D z.val : ℤ) : ℝ) * ‖z.val‖ ^ (-τ)
  rw [htsum_eq]
  refine (tsum_dyadicShell_divisor_norm_inv_rpow_le_geometric_of_exp_growth
    hρ hτpos.le hf hf_ne hC hr0 (k + k0) hk_ge_one).trans_eq ?_
  dsimp [A, B, q, qσ]
  rw [pow_add, pow_add]
  ring

/-- **Hadamard–Borel zero-exponent summability** ([Hadamard1893], Part II, §§27–28, pp. 198–204):
for an entire function `f ≠ 0` satisfying `‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ)` (`0 ≤ ρ`)
and any real exponent `τ > ρ`, the multiplicity-weighted series `∑ (divisor f univ a) * ‖a‖ ^ (-τ)`
over nonzero points `a ≠ 0` is summable. -/
theorem summable_norm_inv_rpow_of_exp_growth {f : ℂ → ℂ} {ρ τ C : ℝ}
    (hρ : 0 ≤ ρ) (hτ : ρ < τ) (hf : Differentiable ℂ f) (hf_ne : f ≠ 0)
    (hC : ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ)) :
    Summable (fun a : {z : ℂ // z ≠ 0} =>
      ((MeromorphicOn.divisor f Set.univ a.val : ℤ) : ℝ) * ‖a.val‖ ^ (-τ)) := by
  have hD : 0 ≤ MeromorphicOn.divisor f Set.univ :=
    (hf.differentiableOn.analyticOnNhd isOpen_univ).divisor_nonneg
  obtain ⟨r0, hr0pos, hr0⟩ :=
    exists_pos_le_norm_of_divisor_support (MeromorphicOn.divisor f Set.univ)
  let Z := {z : ℂ // z ∈ (MeromorphicOn.divisor f Set.univ).support ∧ z ≠ 0}
  let S : ℕ → Set Z := fun k =>
    {a : Z | r0 * (2 : ℝ) ^ k ≤ ‖a.val‖ ∧ ‖a.val‖ < r0 * (2 : ℝ) ^ (k + 1)}
  let w : Z → ℝ := fun a => ((MeromorphicOn.divisor f Set.univ a.val : ℤ) : ℝ) * ‖a.val‖ ^ (-τ)
  have hw0 : 0 ≤ w := fun a =>
    mul_nonneg (Int.cast_nonneg (hD a.val)) (Real.rpow_nonneg (norm_nonneg _) _)
  have hS : ∀ a : Z, ∃! k : ℕ, a ∈ S k := fun a =>
    dyadicShell_exists_unique hr0pos (hr0 a.val a.property.1 a.property.2)
  have hSk : ∀ k : ℕ, Summable fun a : S k => w a.val := fun k => by
    have hfin : (S k).Finite := by
      refine Set.Finite.of_finite_image ?_ Subtype.val_injective.injOn
      refine (finite_nonzero_support_norm_le (MeromorphicOn.divisor f Set.univ)
        (r0 * (2 : ℝ) ^ (k + 1))).subset ?_
      rintro z ⟨a, ha, rfl⟩
      exact ⟨a.property.1, a.property.2, ha.2.le⟩
    have : Finite (S k) := hfin.to_subtype
    exact Summable.of_finite
  have hshell : Summable fun k : ℕ => ∑' a : S k, w a.val :=
    summable_shell_rpow_of_exp_growth hρ hτ hf hf_ne hC hr0pos
  have hZ : Summable w := (summable_partition (f := w) hw0 (s := S) hS).2 ⟨hSk, hshell⟩
  let s : Set {z : ℂ // z ≠ 0} := {a | a.val ∈ (MeromorphicOn.divisor f Set.univ).support}
  let e : Z ≃ s :=
    { toFun := fun a => ⟨⟨a.val, a.property.2⟩, a.property.1⟩
      invFun := fun a => ⟨a.val.val, a.property, a.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let g : {z : ℂ // z ≠ 0} → ℝ :=
    fun a => ((MeromorphicOn.divisor f Set.univ a.val : ℤ) : ℝ) * ‖a.val‖ ^ (-τ)
  have hs : Summable fun a : s => g a.val := e.summable_iff.mp hZ
  have h_ind : Summable (s.indicator g) := (summable_subtype_iff_indicator (s := s) (f := g)).mp hs
  refine h_ind.congr fun a => ?_
  by_cases ha : a ∈ s
  · exact Set.indicator_of_mem ha g
  · have ha0 : MeromorphicOn.divisor f Set.univ a.val = 0 := Function.notMem_support.mp ha
    simp [Set.indicator_of_notMem ha, ha0]

/-- Unweighted support version of `summable_norm_inv_rpow_of_exp_growth`: for any `τ > ρ`,
`∑ ‖a‖ ^ (-τ)` over distinct nonzero zeros `a ∈ (MeromorphicOn.divisor f Set.univ).support`
(`a ≠ 0`) is summable. -/
theorem summable_norm_inv_rpow_support_of_exp_growth {f : ℂ → ℂ} {ρ τ C : ℝ}
    (hρ : 0 ≤ ρ) (hτ : ρ < τ) (hf : Differentiable ℂ f) (hf_ne : f ≠ 0)
    (hC : ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ)) :
    Summable (fun a : {z : ℂ // z ∈ (MeromorphicOn.divisor f Set.univ).support ∧ z ≠ 0} =>
      ‖a.val‖ ^ (-τ)) := by
  have hD : 0 ≤ MeromorphicOn.divisor f Set.univ :=
    (hf.differentiableOn.analyticOnNhd isOpen_univ).divisor_nonneg
  let ι : {z : ℂ // z ∈ (MeromorphicOn.divisor f Set.univ).support ∧ z ≠ 0} →
      {z : ℂ // z ≠ 0} := fun a => ⟨a.val, a.property.2⟩
  have hι : Function.Injective ι := fun _ _ hab =>
    Subtype.ext (congrArg (fun x : {z : ℂ // z ≠ 0} => x.val) hab)
  have hweighted := (summable_norm_inv_rpow_of_exp_growth hρ hτ hf hf_ne hC).comp_injective hι
  refine hweighted.of_nonneg_of_le (fun _ => Real.rpow_nonneg (norm_nonneg _) _) fun a => ?_
  have h1 : (1 : ℝ) ≤ (MeromorphicOn.divisor f Set.univ a.val : ℝ) := by
    have hne : MeromorphicOn.divisor f Set.univ a.val ≠ 0 := a.property.1
    have h0 : 0 ≤ MeromorphicOn.divisor f Set.univ a.val := hD a.val
    exact_mod_cast show (1 : ℤ) ≤ MeromorphicOn.divisor f Set.univ a.val by omega
  simpa using mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (norm_nonneg _) _)

/-- Natural-exponent form of Hadamard–Borel zero-exponent summability ([Hadamard1893], Part II,
§28, pp. 202–204): for every integer `n > ρ` (for example `n = ⌊ρ⌋₊ + 1`),
`∑ (divisor f univ a) * ‖a‖⁻¹ ^ n` over `a ≠ 0` is summable. -/
theorem summable_norm_inv_pow_of_exp_growth {f : ℂ → ℂ} {ρ C : ℝ} {n : ℕ}
    (hρ : 0 ≤ ρ) (hn : ρ < (n : ℝ)) (hf : Differentiable ℂ f) (hf_ne : f ≠ 0)
    (hC : ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ)) :
    Summable (fun a : {z : ℂ // z ≠ 0} =>
      ((MeromorphicOn.divisor f Set.univ a.val : ℤ) : ℝ) * ‖a.val‖⁻¹ ^ n) := by
  refine (summable_norm_inv_rpow_of_exp_growth hρ hn hf hf_ne hC).congr fun a => ?_
  rw [Real.rpow_neg_eq_inv_rpow, Real.rpow_natCast]

/-! ### Checked boundary and polynomial witnesses -/

/-- Simple-zero witness: `z - 1` has `1` nonzero zero in `closedBall 0 1` and satisfies
natural-exponent summability at `n = ⌊1⌋₊ + 1 = 2`. -/
private example :
    ({z : ℂ | z ∈ (MeromorphicOn.divisor (fun w : ℂ => w - 1) Set.univ).support ∧
        z ≠ 0 ∧ ‖z‖ ≤ 1}.ncard : ℝ) ≤
      massClosedBall₀ (MeromorphicOn.divisor (fun w : ℂ => w - 1) Set.univ) 1 ∧
    Summable (fun a : {z : ℂ // z ≠ 0} =>
      ((MeromorphicOn.divisor (fun w : ℂ => w - 1) Set.univ a.val : ℤ) : ℝ) *
        ‖a.val‖⁻¹ ^ (Nat.floor (1 : ℝ) + 1)) := by
  have hf : Differentiable ℂ (fun w : ℂ => w - 1) := differentiable_id.sub_const 1
  have hne : (fun w : ℂ => w - 1) ≠ 0 := fun h => by simpa using congrArg (fun g => g 0) h
  have hC : ∀ z : ℂ, ‖z - 1‖ ≤ Real.exp (1 * (1 + ‖z‖) ^ (1 : ℝ)) := fun z => by
    have htri : ‖z - 1‖ ≤ 1 + ‖z‖ := (norm_sub_le z 1).trans_eq (by rw [norm_one, add_comm])
    have hexp : 1 + ‖z‖ ≤ Real.exp (1 + ‖z‖) := by linarith [Real.add_one_le_exp (1 + ‖z‖)]
    simpa using htri.trans hexp
  refine ⟨ncard_nonzero_support_norm_le_massClosedBall₀
      (hf.differentiableOn.analyticOnNhd isOpen_univ).divisor_nonneg 1,
    summable_norm_inv_pow_of_exp_growth (by norm_num) (by simp) hf hne hC⟩

/-- Origin exclusion and negative-`C` boundary witness: `f z = z` has `massClosedBall₀ = 0`, and
constant `Real.exp (-1)` shows negative `C` is admitted when `f ≠ 0`. -/
private example :
    massClosedBall₀ (MeromorphicOn.divisor (fun w : ℂ => w) Set.univ) 1 = 0 ∧
    ValueDistribution.logCounting (fun _ : ℂ => (Real.exp (-1) : ℂ)) 0 1 ≤
      (-1 : ℝ) * (1 + |1|) ^ (0 : ℝ) +
        |Real.log ‖meromorphicTrailingCoeffAt (fun _ : ℂ => (Real.exp (-1) : ℂ)) 0‖| := by
  refine ⟨?_, ?_⟩
  · have hsupp : (MeromorphicOn.divisor (fun w : ℂ => w) Set.univ).support ⊆ ({0} : Set ℂ) := by
      intro z hz
      by_contra hz0
      have hdiv : (MeromorphicOn.divisor (fun w : ℂ => w) Set.univ) z = 0 := by
        change (MeromorphicOn.divisor id Set.univ) z = 0
        rw [MeromorphicOn.divisor_apply (fun _ _ => (analyticAt_id (𝕜 := ℂ)).meromorphicAt)
          (Set.mem_univ _), (analyticAt_id (𝕜 := ℂ)).meromorphicOrderAt_eq,
          ((analyticAt_id (𝕜 := ℂ)).analyticOrderAt_eq_zero).2 hz0]
        rfl
      exact hz hdiv
    rw [massClosedBall₀]
    refine finsum_eq_zero_of_forall_eq_zero fun z => ?_
    by_cases hz0 : z = 0
    · simp [hz0]
    · simp only [ite_eq_right hz0]
      by_cases hzb : z ∈ closedBall (0 : ℂ) |1|
      · have hznot : z ∉ (MeromorphicOn.divisor (fun w : ℂ => w) Set.univ).support :=
          fun h => hz0 (hsupp h)
        rw [Function.locallyFinsuppWithin.toClosedBall_eval_within _ hzb,
          Function.notMem_support.mp hznot, Int.cast_zero]
      · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hzb]
  · refine logCounting_divisor_le_of_log_growth (by norm_num) (differentiable_const _)
      (fun h => by simpa using congrArg (fun g => g 0) h) (fun z => ?_) 1
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    simp

/-- Counterexample showing `hR : 1 ≤ R` cannot be relaxed to `0 < R` in
`log_two_mul_massClosedBall₀_le_logCounting`, and `hf_ne : f ≠ 0` cannot be dropped in
`logCounting_divisor_le_of_log_growth`. -/
private example :
    (∃ D : Function.locallyFinsupp ℂ ℤ, 0 ≤ D ∧
      ¬ (Real.log 2 * massClosedBall₀ D (1 / 4) ≤ D.logCounting (2 * (1 / 4)))) ∧
    ¬ (ValueDistribution.logCounting (0 : ℂ → ℂ) 0 1 ≤
        (-1 : ℝ) * (1 + |1|) ^ (0 : ℝ) +
          |Real.log ‖meromorphicTrailingCoeffAt (0 : ℂ → ℂ) 0‖|) := by
  refine ⟨⟨Function.locallyFinsuppWithin.single (0 : ℂ) (2 : ℤ) +
      Function.locallyFinsuppWithin.single (1 / 4 : ℂ) (1 : ℤ), ?_, ?_⟩, ?_⟩
  · exact add_nonneg (Function.locallyFinsuppWithin.single_nonneg.2 (by norm_num))
      (Function.locallyFinsuppWithin.single_nonneg.2 (by norm_num))
  · set D := Function.locallyFinsuppWithin.single (0 : ℂ) (2 : ℤ) +
      Function.locallyFinsuppWithin.single (1 / 4 : ℂ) (1 : ℤ)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h14 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
    have hlc : D.logCounting (2 * (1 / 4)) = -Real.log 2 := by
      have h214 : (2 : ℝ) * (1 / 4) = 1 / 2 := by norm_num
      rw [h214, map_add, Pi.add_apply,
        Function.locallyFinsuppWithin.logCounting_single_eq_log_sub_const (by norm_num),
        Function.locallyFinsuppWithin.logCounting_single_eq_log_sub_const (by rw [h14]; norm_num)]
      have hl12 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
      have hl14 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
        rw [show (1 / 4 : ℝ) = (2 : ℝ)⁻¹ ^ 2 by norm_num, Real.log_pow, Real.log_inv]
        ring
      rw [norm_zero, Real.log_zero, sub_zero, h14, hl12, hl14]
      ring
    have hmass : 1 ≤ massClosedBall₀ D (1 / 4) := by
      have hle := ncard_nonzero_support_norm_le_massClosedBall₀
        (add_nonneg (Function.locallyFinsuppWithin.single_nonneg.2 (by norm_num))
          (Function.locallyFinsuppWithin.single_nonneg.2 (by norm_num)) : 0 ≤ D) (1 / 4)
      have hmem : (1 / 4 : ℂ) ∈ {z : ℂ | z ∈ D.support ∧ z ≠ 0 ∧ ‖z‖ ≤ 1 / 4} := by
        refine ⟨?_, by norm_num, by rw [h14]⟩
        rw [Function.mem_support]
        simp [D]
      have hpos : 0 < ({z : ℂ | z ∈ D.support ∧ z ≠ 0 ∧ ‖z‖ ≤ 1 / 4}).ncard :=
        (Set.ncard_pos (finite_nonzero_support_norm_le D (1 / 4))).2 ⟨1 / 4, hmem⟩
      have h1 : (1 : ℝ) ≤ ({z : ℂ | z ∈ D.support ∧ z ≠ 0 ∧ ‖z‖ ≤ 1 / 4}).ncard := by
        exact_mod_cast hpos
      exact h1.trans hle
    intro hle
    rw [hlc] at hle
    nlinarith
  · simp

end Cslib.ForMathlib.Complex
