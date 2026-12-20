/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.HurwitzZeta
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogDivLogLog
import CslibFrontier.Foundations.NumberTheory.PolyaVinogradov
import CslibFrontier.Foundations.NumberTheory.ZetaFiniteOrder
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Strip and Critical-Line Bounds for `DirichletCharacter.LFunction`

This module combines first-order Euler–Maclaurin continuation for `hurwitzZeta` with
Pólya–Vinogradov (`PolyaVinogradov.norm_sum_Icc_le`) and Abel partial summation to establish
explicit polynomial-in-`N`, polynomial-in-`|t|` strip upper bounds and right-of-line-1 lower bounds
for `DirichletCharacter.LFunction`.

## Main results

* `Cslib.ForMathlib.NumberTheory.DirichletL.hurwitzZeta_eq_eulerMaclaurin` and
  `Cslib.ForMathlib.NumberTheory.DirichletL.norm_hurwitzZeta_le_of_re_pos`: exact first-order
  Euler–Maclaurin formula and strip bound for `HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s` on
  `a ∈ Set.Ioc 0 1`, `0 < s.re`, `s ≠ 1`.
* `Cslib.ForMathlib.NumberTheory.DirichletL.norm_LFunction_triv_le_of_re_pos` and
  `Cslib.ForMathlib.NumberTheory.DirichletL.norm_LFunctionTrivChar₁_le_of_re_pos`: explicit strip
  bounds for the trivial character `L`-function and its entire pole-cleared extension
  `LFunctionTrivChar₁ N`.
* `Cslib.ForMathlib.NumberTheory.DirichletL.re_neg_logDeriv_LFunction_triv_le_riemannZeta`:
  `(-L'/L(σ, 1)).re ≤ (-ζ'/ζ(σ)).re` for real `1 < σ`, independent of the modulus `N`.
* `Cslib.ForMathlib.NumberTheory.DirichletL.LFunction_eq_abelSummation`: explicit Abel summation
  continuation of `LFunction χ s` (`χ ≠ 1`) on `{s | 0 < s.re}` with cutoff `M : ℕ`.
* `Cslib.ForMathlib.NumberTheory.DirichletL.norm_LFunction_le_strip`: for `χ ≠ 1` and
  `1 / 4 ≤ s.re ≤ 5 / 2`,
  `‖LFunction χ s‖ ≤ 18 * (Real.sqrt N * (|s.im| + 2)) ^ max (1 - s.re) 0 *
    Real.log (N * (|s.im| + 2))`,
  capturing convexity-grade `N ^ ((1 - s.re) / 2)` conductor growth on `[1/4, 1]`.
* `Cslib.ForMathlib.NumberTheory.DirichletL.norm_LFunction_three_halves_ge` and
  `Cslib.ForMathlib.NumberTheory.DirichletL.norm_LFunctionTrivChar₁_three_halves_ge`: uniform lower
  bounds at the reference line `σ = 3 / 2`.
-/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Cslib.ForMathlib.NumberTheory.DirichletL

open Complex Finset
open DirichletCharacter (LFunction LFunctionTrivChar₁)
open scoped BigOperators Topology ArithmeticFunction.Moebius

/-- Any modulus `N` carrying a nontrivial Dirichlet character `χ ≠ 1` satisfies `3 ≤ N`. -/
theorem three_le_of_dirichletCharacter_ne_one {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) : 3 ≤ N := by
  have hN0 : N ≠ 0 := NeZero.ne N
  have hN1 : N ≠ 1 := by
    rintro rfl
    exact hχ (Subsingleton.elim χ 1)
  have hN2 : N ≠ 2 := by
    rintro rfl
    apply hχ
    ext u
    rw [Subsingleton.elim u 1, Units.val_one, map_one, map_one]
  omega

/-! ### Hurwitz zeta Euler–Maclaurin continuation and trivial-character bounds -/

section HurwitzEulerMaclaurin

open MeasureTheory Filter Set
open HurwitzZeta (hurwitzZeta)

private lemma aesm_ofReal_add_cpow {a : ℝ} (ha : 0 < a) (z : ℂ) :
    AEStronglyMeasurable (fun u : ℝ => ((u + a : ℝ) : ℂ) ^ z)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
  refine ContinuousOn.aestronglyMeasurable (fun u hu => ?_) measurableSet_Ioi
  have hpos : 0 < u + a := add_pos (Set.mem_Ioi.mp hu) ha
  have hadd : ContinuousAt (fun x : ℝ => x + a) u := continuousAt_id.add continuousAt_const
  exact ((Complex.continuousAt_ofReal_cpow_const (u + a) z (Or.inr hpos.ne')).comp_of_eq
    hadd rfl).continuousWithinAt

private lemma norm_fract_add_cpow_le {a u : ℝ} (ha : 0 < a) (hu : 0 < u) (s : ℂ) :
    ‖((Int.fract u : ℝ) : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 1)‖ ≤ (u + a) ^ (-s.re - 1) := by
  have hua : 0 < u + a := add_pos hu ha
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg u),
    Complex.norm_cpow_eq_rpow_re_of_pos hua, Complex.sub_re, Complex.neg_re, Complex.one_re]
  exact mul_le_of_le_one_left (Real.rpow_nonneg hua.le _) (Int.fract_lt_one u).le

private lemma log_le_two_div_mul_rpow_half {u r : ℝ} (hu : 0 < u) (hr : 0 < r) :
    Real.log u ≤ (2 / r) * u ^ (r / 2) := by
  have h1 : (r / 2) * Real.log u ≤ u ^ (r / 2) := by
    rw [Real.rpow_def_of_pos hu]
    linarith [Real.add_one_le_exp (Real.log u * (r / 2))]
  calc Real.log u
      ≤ u ^ (r / 2) / (r / 2) := (le_div_iff₀' (half_pos hr)).mpr h1
    _ = (2 / r) * u ^ (r / 2) := by ring

private lemma abs_log_add_le_const_add_rpow {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    {u r : ℝ} (hu : 0 < u) (hr : 0 < r) :
    |Real.log (u + a)| ≤ |Real.log a| + (2 / r) * (u + a) ^ (r / 2) := by
  have hua : 0 < u + a := add_pos hu ha
  by_cases h1 : 1 ≤ u + a
  · rw [abs_of_nonneg (Real.log_nonneg h1)]
    linarith [abs_nonneg (Real.log a), log_le_two_div_mul_rpow_half hua hr]
  · have hlt : u + a < 1 := lt_of_not_ge h1
    rw [abs_of_nonpos ((Real.log_nonpos_iff hua.le).mpr hlt.le),
      abs_of_nonpos ((Real.log_nonpos_iff ha.le).mpr ha1)]
    have hlog_mono : Real.log a ≤ Real.log (u + a) := Real.log_le_log ha (by linarith)
    linarith [show (0 : ℝ) ≤ (2 / r) * (u + a) ^ (r / 2) by positivity]

private lemma integrableOn_Ioi_add_rpow {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun u : ℝ => (u + a) ^ (-r - 1)) (Set.Ioi (0 : ℝ)) volume := by
  let g : ℝ → ℝ := fun u => -(u + a) ^ (-r) / r
  have hg_deriv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt g ((u + a) ^ (-r - 1)) u := fun u hu => by
    have hua : 0 < u + a := add_pos_of_nonneg_of_pos (Set.mem_Ici.mp hu) ha
    have hadd : HasDerivAt (fun x : ℝ => x + a) 1 u := (hasDerivAt_id u).add_const a
    have hpow : HasDerivAt (fun x : ℝ => (x + a) ^ (-r)) ((-r) * (u + a) ^ (-r - 1)) u := by
      simpa only [one_mul, mul_one] using HasDerivAt.rpow_const hadd (Or.inl hua.ne') (p := -r)
    exact (hpow.neg.div_const r).congr_deriv (by field_simp [hr.ne'])
  have hg_tend : Filter.Tendsto g Filter.atTop (𝓝 0) := by
    have h1 : Filter.Tendsto (fun u : ℝ => (u + a) ^ (-r)) Filter.atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hr).comp (Filter.tendsto_id.atTop_add tendsto_const_nhds)
    simpa only [g, neg_zero, zero_div] using h1.neg.div_const r
  exact integrableOn_Ioi_deriv_of_nonneg' hg_deriv
    (fun u hu => Real.rpow_nonneg (add_pos (Set.mem_Ioi.mp hu) ha).le _) hg_tend

private lemma integral_Ioi_add_rpow {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ u in Set.Ioi (0 : ℝ), (u + a) ^ (-r - 1) = a ^ (-r) / r := by
  let g : ℝ → ℝ := fun u => -(u + a) ^ (-r) / r
  have hg_deriv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt g ((u + a) ^ (-r - 1)) u := fun u hu => by
    have hua : 0 < u + a := add_pos_of_nonneg_of_pos (Set.mem_Ici.mp hu) ha
    have hadd : HasDerivAt (fun x : ℝ => x + a) 1 u := (hasDerivAt_id u).add_const a
    have hpow : HasDerivAt (fun x : ℝ => (x + a) ^ (-r)) ((-r) * (u + a) ^ (-r - 1)) u := by
      simpa only [one_mul, mul_one] using HasDerivAt.rpow_const hadd (Or.inl hua.ne') (p := -r)
    exact (hpow.neg.div_const r).congr_deriv (by field_simp [hr.ne'])
  have hg_tend : Filter.Tendsto g Filter.atTop (𝓝 0) := by
    have h1 : Filter.Tendsto (fun u : ℝ => (u + a) ^ (-r)) Filter.atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hr).comp (Filter.tendsto_id.atTop_add tendsto_const_nhds)
    simpa only [g, neg_zero, zero_div] using h1.neg.div_const r
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' hg_deriv
    (fun u hu => Real.rpow_nonneg (add_pos (Set.mem_Ioi.mp hu) ha).le _) hg_tend
  rw [h]
  simp only [g, zero_add]
  ring

private lemma integrableOn_fract_add_cpow {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun u : ℝ => ((Int.fract u : ℝ) : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 1))
      (Set.Ioi (0 : ℝ)) volume := by
  refine (integrableOn_Ioi_add_rpow ha hs).mono' ?_ ?_
  · exact (Complex.continuous_ofReal.measurable.comp measurable_fract).aestronglyMeasurable.mul
      (aesm_ofReal_add_cpow ha (-s - 1))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact norm_fract_add_cpow_le ha (Set.mem_Ioi.mp hu) s

private lemma integrableOn_abs_log_add_mul_rpow {a r : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hr : 0 < r) :
    IntegrableOn (fun u : ℝ => |Real.log (u + a)| * (u + a) ^ (-r - 1))
      (Set.Ioi (0 : ℝ)) volume := by
  have hdom : IntegrableOn (fun u : ℝ =>
      |Real.log a| * (u + a) ^ (-r - 1) + (2 / r) * (u + a) ^ (-(r / 2) - 1))
      (Set.Ioi (0 : ℝ)) volume :=
    ((integrableOn_Ioi_add_rpow ha hr).const_mul _).add
      ((integrableOn_Ioi_add_rpow ha (half_pos hr)).const_mul _)
  refine hdom.mono' ?_ ?_
  · have hlog_aesm : AEStronglyMeasurable (fun u : ℝ => |Real.log (u + a)|)
        (volume.restrict (Set.Ioi (0 : ℝ))) := by
      refine ContinuousOn.aestronglyMeasurable (fun u hu => ?_) measurableSet_Ioi
      have hua : 0 < u + a := add_pos (Set.mem_Ioi.mp hu) ha
      have hadd : ContinuousAt (fun x : ℝ => x + a) u := continuousAt_id.add continuousAt_const
      exact ((Real.continuousAt_log hua.ne').comp_of_eq hadd rfl).abs.continuousWithinAt
    have hrpow_aesm : AEStronglyMeasurable (fun u : ℝ => (u + a) ^ (-r - 1))
        (volume.restrict (Set.Ioi (0 : ℝ))) := by
      refine ContinuousOn.aestronglyMeasurable (fun u hu => ?_) measurableSet_Ioi
      have hua : 0 < u + a := add_pos (Set.mem_Ioi.mp hu) ha
      exact ((continuousAt_id.add continuousAt_const).rpow continuousAt_const
        (Or.inl hua.ne')).continuousWithinAt
    exact hlog_aesm.mul hrpow_aesm
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := Set.mem_Ioi.mp hu
    have hua : 0 < u + a := add_pos hu0 ha
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (Real.rpow_nonneg hua.le _)]
    have hlog := abs_log_add_le_const_add_rpow ha ha1 hu0 hr
    have hrpow_eq : (u + a) ^ (r / 2) * (u + a) ^ (-r - 1) = (u + a) ^ (-(r / 2) - 1) := by
      rw [← Real.rpow_add hua]
      congr 1
      ring
    calc |Real.log (u + a)| * (u + a) ^ (-r - 1)
        ≤ (|Real.log a| + (2 / r) * (u + a) ^ (r / 2)) * (u + a) ^ (-r - 1) :=
          mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg hua.le _)
      _ = |Real.log a| * (u + a) ^ (-r - 1) + (2 / r) * (u + a) ^ (-(r / 2) - 1) := by
          rw [add_mul, mul_assoc, hrpow_eq]

private lemma integrableOn_fract_log_add_cpow {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun u : ℝ => ((Int.fract u : ℝ) : ℂ) * (Real.log (u + a) : ℂ) *
      ((u + a : ℝ) : ℂ) ^ (-s - 1)) (Set.Ioi (0 : ℝ)) volume := by
  refine (integrableOn_abs_log_add_mul_rpow ha ha1 hs).mono' ?_ ?_
  · have hm1 : AEStronglyMeasurable (fun u : ℝ => ((Int.fract u : ℝ) : ℂ))
        (volume.restrict (Set.Ioi (0 : ℝ))) :=
      (Complex.continuous_ofReal.measurable.comp measurable_fract).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun u : ℝ => (Real.log (u + a) : ℂ))
        (volume.restrict (Set.Ioi (0 : ℝ))) := by
      refine ContinuousOn.aestronglyMeasurable (fun u hu => ?_) measurableSet_Ioi
      have hua : 0 < u + a := add_pos (Set.mem_Ioi.mp hu) ha
      have hadd : ContinuousAt (fun x : ℝ => x + a) u := continuousAt_id.add continuousAt_const
      exact (Complex.continuous_ofReal.continuousAt.comp
        ((Real.continuousAt_log hua.ne').comp_of_eq hadd rfl)).continuousWithinAt
    exact (hm1.mul hm2).mul (aesm_ofReal_add_cpow ha (-s - 1))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := Set.mem_Ioi.mp hu
    rw [mul_right_comm, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_fract_add_cpow_le ha hu0 s) (abs_nonneg _)

private lemma hasDerivAt_hurwitz_antideriv {a : ℝ} (ha : 0 < a) (n : ℕ) {s : ℂ} (hs : s ≠ 1)
    {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt
      (fun x : ℝ => ((x : ℂ) - (n : ℂ)) * ((x : ℂ) + (a : ℂ)) ^ (-s) +
        ((x : ℂ) + (a : ℂ)) ^ (1 - s) / (s - 1))
      (-s * ((((u : ℝ) - (n : ℝ) : ℝ) : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 1))) u := by
  have hua : 0 < u + a := by linarith
  have hslit : (u : ℂ) + (a : ℂ) ∈ Complex.slitPlane :=
    Or.inl (by simpa only [Complex.add_re, Complex.ofReal_re] using hua)
  have hsub : HasDerivAt (fun x : ℝ => (x : ℂ) - (n : ℂ)) 1 u :=
    Complex.ofRealCLM.hasDerivAt.sub_const (n : ℂ)
  have hcp1 : HasDerivAt (fun x : ℝ => ((x : ℂ) + (a : ℂ)) ^ (-s))
      ((-s) * ((u : ℂ) + (a : ℂ)) ^ (-s - 1) * 1) u :=
    (HasDerivAt.cpow_const ((hasDerivAt_id (u : ℂ)).add_const (a : ℂ)) hslit).comp_ofReal
  have hcp2 : HasDerivAt (fun x : ℝ => ((x : ℂ) + (a : ℂ)) ^ (1 - s))
      ((1 - s) * ((u : ℂ) + (a : ℂ)) ^ (1 - s - 1) * 1) u :=
    (HasDerivAt.cpow_const ((hasDerivAt_id (u : ℂ)).add_const (a : ℂ)) hslit).comp_ofReal
  refine ((hsub.mul hcp1).add (hcp2.div_const (s - 1))).congr_deriv ?_
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  have hexp : (1 : ℂ) - s - 1 = -s := by ring
  rw [hexp, mul_one, mul_one, one_mul, Complex.ofReal_sub, Complex.ofReal_natCast,
    Complex.ofReal_add]
  have hcancel : (1 - s) * ((u : ℂ) + (a : ℂ)) ^ (-s) / (s - 1) =
      -((u : ℂ) + (a : ℂ)) ^ (-s) := by
    field_simp [hs1]
    ring
  rw [hcancel]
  ring

private lemma hurwitz_step {a : ℝ} (ha : 0 < a) (n : ℕ) {s : ℂ} (hs : s ≠ 1) :
    (((n + 1 : ℕ) : ℂ) + (a : ℂ)) ^ (-s) =
      (((n : ℂ) + (a : ℂ)) ^ (1 - s) - (((n + 1 : ℕ) : ℂ) + (a : ℂ)) ^ (1 - s)) / (s - 1) -
        s * ∫ u in (n : ℝ)..((n + 1 : ℕ) : ℝ),
          ((Int.fract u : ℝ) : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 1) := by
  have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  have hIoo_eq : ∫ u in (n : ℝ)..((n + 1 : ℕ) : ℝ),
        ((Int.fract u : ℝ) : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 1) =
      ∫ u in (n : ℝ)..((n + 1 : ℕ) : ℝ),
        (((u : ℝ) - (n : ℝ) : ℝ) : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 1) := by
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have hfl : ⌊u⌋ = (n : ℤ) := by
      rw [Int.floor_eq_iff]
      exact ⟨le_of_lt (by simpa only [Int.cast_natCast] using hu.left),
        by simpa only [Int.cast_natCast, Nat.cast_add, Nat.cast_one] using hu.right⟩
    simp only [Int.fract, hfl, Int.cast_natCast]
  rw [hIoo_eq]
  let F : ℝ → ℂ := fun x =>
    ((x : ℂ) - (n : ℂ)) * ((x : ℂ) + (a : ℂ)) ^ (-s) + ((x : ℂ) + (a : ℂ)) ^ (1 - s) / (s - 1)
  have hderiv : ∀ u ∈ Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      HasDerivAt F (-s * ((((u : ℝ) - (n : ℝ) : ℝ) : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 1))) u :=
    fun u hu => hasDerivAt_hurwitz_antideriv ha n hs (le_trans (Nat.cast_nonneg n)
      ((Set.uIcc_of_le hle ▸ hu).left))
  have hcont : ContinuousOn
      (fun u : ℝ => -s * ((((u : ℝ) - (n : ℝ) : ℝ) : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 1)))
      (Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
    rw [Set.uIcc_of_le hle]
    intro u hu
    have hua : 0 < u + a := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n), hu.left]
    have h1 : ContinuousAt (fun x : ℝ => (((x - (n : ℝ)) : ℝ) : ℂ)) u :=
      Complex.continuous_ofReal.continuousAt.comp (continuousAt_id.sub continuousAt_const)
    have hadd : ContinuousAt (fun x : ℝ => x + a) u := continuousAt_id.add continuousAt_const
    have h2 : ContinuousAt (fun x : ℝ => ((x + a : ℝ) : ℂ) ^ (-s - 1)) u :=
      (Complex.continuousAt_ofReal_cpow_const (u + a) (-s - 1) (Or.inr hua.ne')).comp_of_eq hadd rfl
    exact (continuousAt_const.mul (h1.mul h2)).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [intervalIntegral.integral_const_mul] at hftc
  dsimp only [F] at hftc
  simp only [Complex.ofReal_natCast] at hftc
  have hdiff : (((n + 1 : ℕ) : ℂ) - (n : ℂ)) = 1 := by
    push_cast
    ring
  rw [hdiff, one_mul, sub_self, zero_mul, zero_add] at hftc
  linear_combination -hftc

private lemma intervalIntegrable_fract_add_cpow {a b c : ℝ} (ha : 0 < a) (hb0 : 0 ≤ b)
    (hbc : b ≤ c) (s : ℂ) :
    IntervalIntegrable (fun u : ℝ => ((Int.fract u : ℝ) : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 1))
      volume b c := by
  have h1 : IntervalIntegrable (fun u : ℝ => ((Int.fract u : ℝ) : ℂ)) volume b c :=
    (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
      (Complex.continuous_ofReal.measurable.comp measurable_fract).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => by
        dsimp
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg u)]
        simpa using (Int.fract_lt_one u).le)
  refine h1.mul_continuousOn ?_
  rw [Set.uIcc_of_le hbc]
  intro u hu
  have hua : 0 < u + a := by linarith [hu.left]
  have hadd : ContinuousAt (fun x : ℝ => x + a) u := continuousAt_id.add continuousAt_const
  exact ((Complex.continuousAt_ofReal_cpow_const (u + a) (-s - 1) (Or.inr hua.ne')).comp_of_eq
    hadd rfl).continuousWithinAt

private lemma hurwitz_partial_sum {a : ℝ} (ha : 0 < a) (M : ℕ) {s : ℂ} (hs : s ≠ 1) :
    ∑ n ∈ Finset.range (M + 1), ((n : ℂ) + (a : ℂ)) ^ (-s) =
      (a : ℂ) ^ (-s) + ((a : ℂ) ^ (1 - s) - ((M : ℂ) + (a : ℂ)) ^ (1 - s)) / (s - 1) -
        s * ∫ u in (0 : ℝ)..(M : ℝ),
          ((Int.fract u : ℝ) : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 1) := by
  induction M with
  | zero =>
    simp only [Nat.cast_zero, zero_add, Finset.range_one, Finset.sum_singleton, sub_self, zero_div,
      add_zero, intervalIntegral.integral_same, mul_zero, sub_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, hurwitz_step ha k hs]
    have hint1 := intervalIntegrable_fract_add_cpow ha le_rfl (Nat.cast_nonneg k) s
    have hint2 := intervalIntegrable_fract_add_cpow ha (Nat.cast_nonneg k)
      (by exact_mod_cast Nat.le_succ k : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ)) s
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    ring

private lemma eulerMaclaurin_hurwitz_of_one_lt_re {a : ℝ} (ha : a ∈ Set.Ioc 0 1) {s : ℂ}
    (hs : 1 < s.re) :
    hurwitzZeta (a : UnitAddCircle) s =
      (a : ℂ) ^ (-s) + (a : ℂ) ^ (1 - s) / (s - 1) -
        s * ∫ u in Set.Ioi (0 : ℝ), ((Int.fract u : ℝ) : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 1) := by
  have ha0 : 0 < a := ha.1
  have hsne : s ≠ 1 := ne_of_apply_ne Complex.re (ne_of_gt hs)
  have hspos : 0 < s.re := lt_trans zero_lt_one hs
  have hsum := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re (Set.Ioc_subset_Icc_self ha) hs
  have hlhs : Filter.Tendsto (fun M : ℕ => ∑ n ∈ Finset.range (M + 1), ((n : ℂ) + (a : ℂ)) ^ (-s))
      Filter.atTop (𝓝 (hurwitzZeta (a : UnitAddCircle) s)) := by
    refine (hsum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)).congr fun M => ?_
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [one_div, Complex.cpow_neg]
  have hpow : Filter.Tendsto (fun M : ℕ => ((M : ℂ) + (a : ℂ)) ^ (1 - s)) Filter.atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hreal : Filter.Tendsto (fun M : ℕ => ((M : ℝ) + a) ^ (1 - s.re)) Filter.atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (sub_pos.mpr hs)).comp
        (Filter.tendsto_atTop_mono (fun M : ℕ => le_add_of_nonneg_right ha0.le)
          tendsto_natCast_atTop_atTop)).congr fun M => by
        dsimp only [Function.comp_apply]
        rw [neg_sub]
    refine hreal.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    have hpos : 0 < (M : ℝ) + a := by positivity
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_add,
      Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.sub_re, Complex.one_re]
  have hint := MeasureTheory.intervalIntegral_tendsto_integral_Ioi (0 : ℝ)
    (integrableOn_fract_add_cpow ha0 hspos) tendsto_natCast_atTop_atTop
  have hrhs : Filter.Tendsto
      (fun M : ℕ => (a : ℂ) ^ (-s) + ((a : ℂ) ^ (1 - s) - ((M : ℂ) + (a : ℂ)) ^ (1 - s)) / (s - 1) -
        s * ∫ u in (0 : ℝ)..(M : ℝ), ((Int.fract u : ℝ) : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 1))
      Filter.atTop
      (𝓝 ((a : ℂ) ^ (-s) + ((a : ℂ) ^ (1 - s) - 0) / (s - 1) -
        s * ∫ u in Set.Ioi (0 : ℝ), ((Int.fract u : ℝ) : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 1))) :=
    (tendsto_const_nhds.add ((tendsto_const_nhds.sub hpow).div_const (s - 1))).sub
      (hint.const_mul s)
  rw [sub_zero] at hrhs
  have heq : (fun M : ℕ => ∑ n ∈ Finset.range (M + 1), ((n : ℂ) + (a : ℂ)) ^ (-s)) =
      (fun M : ℕ => (a : ℂ) ^ (-s) + ((a : ℂ) ^ (1 - s) - ((M : ℂ) + (a : ℂ)) ^ (1 - s)) / (s - 1) -
        s * ∫ u in (0 : ℝ)..(M : ℝ), ((Int.fract u : ℝ) : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 1)) := by
    ext M
    exact hurwitz_partial_sum ha0 M hsne
  exact tendsto_nhds_unique (heq ▸ hlhs) hrhs

private lemma hasDerivAt_fract_add_integral {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    {s₀ : ℂ} (hs₀ : 0 < s₀.re) :
    HasDerivAt
      (fun s : ℂ => ∫ u in Set.Ioi (0 : ℝ),
        ((Int.fract u : ℝ) : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 1))
      (-∫ u in Set.Ioi (0 : ℝ), ((Int.fract u : ℝ) : ℂ) * (Real.log (u + a) : ℂ) *
        ((u + a : ℝ) : ℂ) ^ (-s₀ - 1)) s₀ := by
  set r : ℝ := s₀.re / 2 with hr_def
  have hr : 0 < r := half_pos hs₀
  set C₀ : ℝ := max 1 (a ^ (-(s₀.re + r) - 1))
  let F : ℂ → ℝ → ℂ := fun s u => ((Int.fract u : ℝ) : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 1)
  let F' : ℂ → ℝ → ℂ := fun s u =>
    -(((Int.fract u : ℝ) : ℂ) * (Real.log (u + a) : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 1))
  have hball : Metric.ball s₀ r ∈ 𝓝 s₀ := Metric.ball_mem_nhds s₀ hr
  have hre_bounds : ∀ s ∈ Metric.ball s₀ r, r < s.re ∧ s.re < s₀.re + r := fun s hs => by
    rw [Metric.mem_ball, dist_eq_norm] at hs
    have habs : |s.re - s₀.re| ≤ ‖s - s₀‖ :=
      Complex.sub_re s s₀ ▸ Complex.abs_re_le_norm (s - s₀)
    exact ⟨by linarith [(abs_sub_le_iff.mp habs).right, hr_def],
      by linarith [(abs_sub_le_iff.mp habs).left]⟩
  have hmeasF : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (F s) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    Filter.Eventually.mono hball fun s hs =>
      (integrableOn_fract_add_cpow ha (lt_trans hr (hre_bounds s hs).1)).aestronglyMeasurable
  have hbound : ∀ᵐ u ∂volume.restrict (Set.Ioi (0 : ℝ)),
      ∀ s ∈ Metric.ball s₀ r, ‖F' s u‖ ≤ C₀ * (|Real.log (u + a)| * (u + a) ^ (-r - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu s hs
    have hu0 : 0 < u := Set.mem_Ioi.mp hu
    have hua : 0 < u + a := add_pos hu0 ha
    obtain ⟨hre_lo, hre_top⟩ := hre_bounds s hs
    dsimp only [F']
    rw [norm_neg, mul_right_comm, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    have htail : (u + a) ^ (-s.re - 1) ≤ C₀ * (u + a) ^ (-r - 1) := by
      have hC0 : 0 ≤ C₀ := le_trans zero_le_one (le_max_left _ _)
      by_cases h1 : 1 ≤ u + a
      · calc (u + a) ^ (-s.re - 1)
            = 1 * (u + a) ^ (-s.re - 1) := (one_mul _).symm
          _ ≤ C₀ * (u + a) ^ (-r - 1) := mul_le_mul (le_max_left _ _)
              (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))
              (Real.rpow_nonneg hua.le _) hC0
      · have hlt : u + a < 1 := lt_of_not_ge h1
        have hge1 := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hua hlt.le
          (by linarith : -r - 1 ≤ 0)
        have hs_bd : (u + a) ^ (-s.re - 1) ≤ a ^ (-(s₀.re + r) - 1) :=
          (Real.rpow_le_rpow_of_exponent_ge hua hlt.le (by linarith)).trans
            (Real.rpow_le_rpow_of_nonpos ha (by linarith) (by linarith))
        calc (u + a) ^ (-s.re - 1)
            ≤ a ^ (-(s₀.re + r) - 1) * 1 := by linarith
          _ ≤ C₀ * (u + a) ^ (-r - 1) := mul_le_mul (le_max_right _ _) hge1 zero_le_one hC0
    calc |Real.log (u + a)| * ‖((Int.fract u : ℝ) : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 1)‖
        ≤ |Real.log (u + a)| * (u + a) ^ (-s.re - 1) :=
          mul_le_mul_of_nonneg_left (norm_fract_add_cpow_le ha hu0 s) (abs_nonneg _)
      _ ≤ |Real.log (u + a)| * (C₀ * (u + a) ^ (-r - 1)) :=
          mul_le_mul_of_nonneg_left htail (abs_nonneg _)
      _ = C₀ * (|Real.log (u + a)| * (u + a) ^ (-r - 1)) := by ring
  have hdiff : ∀ᵐ u ∂volume.restrict (Set.Ioi (0 : ℝ)),
      ∀ s ∈ Metric.ball s₀ r, HasDerivAt (fun z => F z u) (F' s u) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu s _
    have hua : 0 < u + a := add_pos (Set.mem_Ioi.mp hu) ha
    have huc0 : ((u + a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hua.ne'
    refine (((hasDerivAt_id s).neg.sub_const 1).const_cpow (Or.inl huc0) |>.const_mul
      ((Int.fract u : ℝ) : ℂ)).congr_deriv ?_
    dsimp only [F', Pi.neg_apply, id_eq]
    rw [← Complex.ofReal_log hua.le]
    ring
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le hball hmeasF
    (integrableOn_fract_add_cpow ha hs₀)
    (integrableOn_fract_log_add_cpow ha ha1 hs₀).aestronglyMeasurable.neg hbound
    ((integrableOn_abs_log_add_mul_rpow ha ha1 hr).const_mul C₀) hdiff
  have hneg : ∫ u in Set.Ioi (0 : ℝ), F' s₀ u =
      -∫ u in Set.Ioi (0 : ℝ), ((Int.fract u : ℝ) : ℂ) * (Real.log (u + a) : ℂ) *
        ((u + a : ℝ) : ℂ) ^ (-s₀ - 1) := MeasureTheory.integral_neg _
  rw [hneg] at hres
  exact hres.right

/-- **First-Order Euler–Maclaurin Continuation of `hurwitzZeta`**: exact identity on
`{s : ℂ | 0 < s.re}` with `s ≠ 1` for every `a ∈ Set.Ioc 0 1`. -/
theorem hurwitzZeta_eq_eulerMaclaurin {a : ℝ} (ha : a ∈ Set.Ioc 0 1) {s : ℂ}
    (hs : 0 < s.re) (hs1 : s ≠ 1) :
    hurwitzZeta (a : UnitAddCircle) s =
      (a : ℂ) ^ (-s) + (a : ℂ) ^ (1 - s) / (s - 1) -
        s * ∫ u in Set.Ioi (0 : ℝ), ((Int.fract u : ℝ) : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 1) := by
  have ha0 : 0 < a := ha.1
  have ha1 : a ≤ 1 := ha.2
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  let G : ℂ → ℂ := fun z =>
    (z - 1) * (a : ℂ) ^ (-z) + (a : ℂ) ^ (1 - z) -
      z * (z - 1) * ∫ u in Set.Ioi (0 : ℝ),
        ((Int.fract u : ℝ) : ℂ) * ((u + a : ℝ) : ℂ) ^ (-z - 1)
  let H : ℂ → ℂ := Function.update (fun z => (z - 1) * hurwitzZeta (a : UnitAddCircle) z) 1 1
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hac0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0.ne'
  have hG_diff : DifferentiableOn ℂ G U := fun z hz => by
    have h1 : DifferentiableAt ℂ (fun w : ℂ => w - 1) z :=
      differentiableAt_id.sub (differentiableAt_const 1)
    have hcp1 : DifferentiableAt ℂ (fun w : ℂ => (a : ℂ) ^ (-w)) z :=
      ((hasDerivAt_id z).neg.const_cpow (Or.inl hac0)).differentiableAt
    have hcp2 : DifferentiableAt ℂ (fun w : ℂ => (a : ℂ) ^ (1 - w)) z :=
      ((hasDerivAt_id z).const_sub 1).const_cpow (Or.inl hac0) |>.differentiableAt
    have hint : DifferentiableAt ℂ (fun w : ℂ => ∫ u in Set.Ioi (0 : ℝ),
        ((Int.fract u : ℝ) : ℂ) * ((u + a : ℝ) : ℂ) ^ (-w - 1)) z :=
      (hasDerivAt_fract_add_integral ha0 ha1 hz).differentiableAt
    exact (((h1.mul hcp1).add hcp2).sub
      ((differentiableAt_id.mul h1).mul hint)).differentiableWithinAt
  have hH_diff : Differentiable ℂ H := by
    rw [← differentiableOn_univ,
      ← differentiableOn_compl_singleton_and_continuousAt_iff (c := 1) Filter.univ_mem]
    refine ⟨DifferentiableOn.congr (f := fun z => (z - 1) * hurwitzZeta (a : UnitAddCircle) z)
      (fun z hz => ((differentiableAt_id.sub (differentiableAt_const 1)).mul
        (HurwitzZeta.differentiableAt_hurwitzZeta _
          (Set.mem_sdiff_singleton.mp hz).2)).differentiableWithinAt)
      fun _ hz => Function.update_of_ne (Set.mem_sdiff_singleton.mp hz).2 ..,
      continuousWithinAt_compl_self.mp ?_⟩
    simpa [H] using HurwitzZeta.hurwitzZeta_residue_one (a : UnitAddCircle)
  have hev : G =ᶠ[𝓝 (2 : ℂ)] H := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    have hz1 : z ≠ 1 := ne_of_apply_ne Complex.re (ne_of_gt hz)
    simp only [H, Function.update_of_ne hz1]
    rw [eulerMaclaurin_hurwitz_of_one_lt_re ha hz]
    dsimp only [G]
    field_simp [sub_ne_zero.mpr hz1]
  have hEq := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (hG_diff.analyticOnNhd hU_open) (hH_diff.differentiableOn.analyticOnNhd hU_open)
    (convex_halfSpace_gt Complex.reCLM.isLinear 0).isPreconnected
    (show (0 : ℝ) < (2 : ℂ).re by norm_num) hev hs
  change G s = H s at hEq
  simp only [H, Function.update_of_ne hs1] at hEq
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  apply mul_left_cancel₀ hsub
  rw [← hEq]
  dsimp only [G]
  field_simp [hsub]

/-- **First-order Euler–Maclaurin bound for `hurwitzZeta (a : UnitAddCircle) s`** on
`{s : ℂ | 0 < s.re}` (`s ≠ 1`) for `a ∈ Set.Ioc 0 1`. -/
theorem norm_hurwitzZeta_le_of_re_pos {a : ℝ} (ha : a ∈ Set.Ioc 0 1) {s : ℂ}
    (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ‖hurwitzZeta (a : UnitAddCircle) s‖ ≤
      a ^ (-s.re) + a ^ (1 - s.re) * ‖s - 1‖⁻¹ + ‖s‖ * a ^ (-s.re) / s.re := by
  have ha0 : 0 < a := ha.1
  rw [hurwitzZeta_eq_eulerMaclaurin ha hs hs1]
  set I₁ : ℂ := ∫ u in Set.Ioi (0 : ℝ),
    ((Int.fract u : ℝ) : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 1)
  have hterm1 : ‖(a : ℂ) ^ (-s)‖ = a ^ (-s.re) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ha0, Complex.neg_re]
  have hterm2 : ‖(a : ℂ) ^ (1 - s) / (s - 1)‖ = a ^ (1 - s.re) * ‖s - 1‖⁻¹ := by
    rw [norm_div, div_eq_mul_inv, Complex.norm_cpow_eq_rpow_re_of_pos ha0, Complex.sub_re,
      Complex.one_re]
  have hI_le : ‖I₁‖ ≤ a ^ (-s.re) / s.re := by
    calc ‖I₁‖
        ≤ ∫ u in Set.Ioi (0 : ℝ), ‖((Int.fract u : ℝ) : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 1)‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ u in Set.Ioi (0 : ℝ), (u + a) ^ (-s.re - 1) :=
          MeasureTheory.setIntegral_mono_on (integrableOn_fract_add_cpow ha0 hs).norm
            (integrableOn_Ioi_add_rpow ha0 hs) measurableSet_Ioi fun u hu =>
            norm_fract_add_cpow_le ha0 (Set.mem_Ioi.mp hu) s
      _ = a ^ (-s.re) / s.re := integral_Ioi_add_rpow ha0 hs
  have hterm3 : ‖s * I₁‖ ≤ ‖s‖ * a ^ (-s.re) / s.re := by
    rw [norm_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hI_le (norm_nonneg s)
  calc ‖(a : ℂ) ^ (-s) + (a : ℂ) ^ (1 - s) / (s - 1) - s * I₁‖
      ≤ ‖(a : ℂ) ^ (-s) + (a : ℂ) ^ (1 - s) / (s - 1)‖ + ‖s * I₁‖ := norm_sub_le _ _
    _ ≤ (‖(a : ℂ) ^ (-s)‖ + ‖(a : ℂ) ^ (1 - s) / (s - 1)‖) + ‖s‖ * a ^ (-s.re) / s.re :=
        add_le_add (norm_add_le _ _) hterm3
    _ = a ^ (-s.re) + a ^ (1 - s.re) * ‖s - 1‖⁻¹ + ‖s‖ * a ^ (-s.re) / s.re := by
        rw [hterm1, hterm2]

private lemma norm_eulerProduct_triv_le (N : ℕ) [NeZero N] {s : ℂ} (hs : 0 ≤ s.re) :
    ‖∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s))‖ ≤ N := by
  have hN_pos : 0 < N := NeZero.pos N
  calc ‖∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s))‖
      = ∏ p ∈ N.primeFactors, ‖1 - (p : ℂ) ^ (-s)‖ := by rw [norm_prod]
    _ ≤ ∏ p ∈ N.primeFactors, (p : ℝ) := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p hp => ?_
        have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_prime.two_le
        have hpow_le : ‖(p : ℂ) ^ (-s)‖ ≤ 1 := by
          rw [Complex.norm_natCast_cpow_of_pos hp_prime.pos, Complex.neg_re]
          exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
        calc ‖(1 : ℂ) - (p : ℂ) ^ (-s)‖
            ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ (-s)‖ := norm_sub_le _ _
          _ ≤ 2 := by
            rw [norm_one]
            linarith
          _ ≤ p := hp2
    _ = ((∏ p ∈ N.primeFactors, p : ℕ) : ℝ) := by
      push_cast
      rfl
    _ ≤ N := by exact_mod_cast Nat.le_of_dvd hN_pos (Nat.prod_primeFactors_dvd N)

/-- **Trivial-character right-half-plane strip bound**: for `0 < s.re` and `s ≠ 1`,
`‖LFunction (1 : DirichletCharacter ℂ N) s‖ ≤ N * (1 + ‖s - 1‖⁻¹ + ‖s‖ / s.re)`. -/
theorem norm_LFunction_triv_le_of_re_pos (N : ℕ) [NeZero N] {s : ℂ}
    (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ‖LFunction (1 : DirichletCharacter ℂ N) s‖ ≤ N * (1 + ‖s - 1‖⁻¹ + ‖s‖ / s.re) := by
  change ‖DirichletCharacter.LFunctionTrivChar N s‖ ≤ _
  rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hs1, norm_mul]
  exact mul_le_mul (norm_eulerProduct_triv_le N hs.le)
    (Cslib.ForMathlib.NumberTheory.norm_riemannZeta_le_of_re_pos hs hs1)
    (norm_nonneg _) (Nat.cast_nonneg N)

/-- **Pole-cleared trivial-character right-half-plane bound**: for all `s : ℂ` with `0 < s.re`,
`‖LFunctionTrivChar₁ N s‖ ≤ N * (1 + ‖s - 1‖ * (1 + ‖s‖ / s.re))`. -/
theorem norm_LFunctionTrivChar₁_le_of_re_pos (N : ℕ) [NeZero N] {s : ℂ} (hs : 0 < s.re) :
    ‖LFunctionTrivChar₁ N s‖ ≤ N * (1 + ‖s - 1‖ * (1 + ‖s‖ / s.re)) := by
  rcases eq_or_ne s 1 with rfl | hs1
  · simp only [LFunctionTrivChar₁, Function.update_self, sub_self, norm_zero, zero_mul, add_zero,
      mul_one]
    have h := norm_eulerProduct_triv_le N (show 0 ≤ (1 : ℂ).re by norm_num)
    simpa only [Complex.cpow_neg_one] using h
  · rw [LFunctionTrivChar₁, Function.update_of_ne hs1, norm_mul]
    rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hs1, norm_mul]
    have hzeta := Cslib.ForMathlib.NumberTheory.norm_riemannZeta_le_of_re_pos hs hs1
    have hmul : ‖s - 1‖ * ‖riemannZeta s‖ ≤ 1 + ‖s - 1‖ * (1 + ‖s‖ / s.re) := by
      have hsub_nz : ‖s - 1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hs1)
      calc ‖s - 1‖ * ‖riemannZeta s‖
          ≤ ‖s - 1‖ * (1 + ‖s - 1‖⁻¹ + ‖s‖ / s.re) :=
            mul_le_mul_of_nonneg_left hzeta (norm_nonneg _)
        _ = ‖s - 1‖ * ‖s - 1‖⁻¹ + ‖s - 1‖ * (1 + ‖s‖ / s.re) := by ring
        _ = 1 + ‖s - 1‖ * (1 + ‖s‖ / s.re) := by rw [mul_inv_cancel₀ hsub_nz]
    calc ‖s - 1‖ * (‖∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s))‖ * ‖riemannZeta s‖)
        = ‖∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s))‖ * (‖s - 1‖ * ‖riemannZeta s‖) := by ring
      _ ≤ N * (1 + ‖s - 1‖ * (1 + ‖s‖ / s.re)) :=
          mul_le_mul (norm_eulerProduct_triv_le N hs.le) hmul (by positivity) (Nat.cast_nonneg N)

section TrivLogDeriv
open scoped LSeries.notation
open ArithmeticFunction hiding log

/-- **Uniform real-axis comparison for `-L'/L(σ, 1)`**: for all real `σ > 1` and every
modulus `N ≥ 1`, `(-deriv (LFunction (1 : DirichletCharacter ℂ N)) σ / LFunction 1 σ).re ≤
(-deriv riemannZeta σ / riemannZeta σ).re`. -/
theorem re_neg_logDeriv_LFunction_triv_le_riemannZeta (N : ℕ) [NeZero N] {σ : ℝ} (hσ : 1 < σ) :
    (-deriv (LFunction (1 : DirichletCharacter ℂ N)) σ /
        LFunction (1 : DirichletCharacter ℂ N) σ).re ≤
      (-deriv riemannZeta σ / riemannZeta σ).re := by
  have hσc : 1 < (σ : ℂ).re := by simpa using hσ
  have hne1 : (σ : ℂ) ≠ 1 := ne_of_apply_ne Complex.re (by simpa using hσ.ne')
  have hmod1 : (fun s => LFunction (1 : DirichletCharacter ℂ 1) s) =ᶠ[𝓝 (σ : ℂ)] riemannZeta := by
    filter_upwards [isOpen_ne.mem_nhds hne1] with s hs
    change DirichletCharacter.LFunctionTrivChar 1 s = riemannZeta s
    rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hs, Nat.primeFactors_one,
      Finset.prod_empty, one_mul]
  have hderiv1 : deriv (LFunction (1 : DirichletCharacter ℂ 1)) σ = deriv riemannZeta σ :=
    hmod1.deriv_eq
  have hval1 : LFunction (1 : DirichletCharacter ℂ 1) σ = riemannZeta σ := by
    change DirichletCharacter.LFunctionTrivChar 1 σ = riemannZeta σ
    rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hne1, Nat.primeFactors_one,
      Finset.prod_empty, one_mul]
  have h1N := DirichletCharacter.LSeries_twist_vonMangoldt_eq (1 : DirichletCharacter ℂ N) hσc
  have h11 := DirichletCharacter.LSeries_twist_vonMangoldt_eq (1 : DirichletCharacter ℂ 1) hσc
  rw [← hderiv1, ← hval1,
    DirichletCharacter.deriv_LFunction_eq_deriv_LSeries _ hσc,
    DirichletCharacter.LFunction_eq_LSeries _ hσc, ← h1N,
    DirichletCharacter.deriv_LFunction_eq_deriv_LSeries _ hσc,
    DirichletCharacter.LFunction_eq_LSeries _ hσc, ← h11]
  have hsN := DirichletCharacter.LSeriesSummable_twist_vonMangoldt
    (1 : DirichletCharacter ℂ N) hσc
  have hs1 := DirichletCharacter.LSeriesSummable_twist_vonMangoldt
    (1 : DirichletCharacter ℂ 1) hσc
  unfold LSeries
  rw [Complex.re_tsum hsN, Complex.re_tsum hs1]
  refine (Complex.reCLM.summable hsN).tsum_le_tsum (fun n => ?_) (Complex.reCLM.summable hs1)
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term_zero]
  have hterm : ∀ {M : ℕ} [NeZero M],
      (LSeries.term (↗(1 : DirichletCharacter ℂ M) * ↗Λ) (σ : ℂ) n).re =
        ((1 : DirichletCharacter ℂ M) (n : ZMod M)).re * (Λ n * (n : ℝ) ^ (-σ)) :=
    fun {M} _ => by
      rw [LSeries.term_of_ne_zero hn, Pi.mul_apply, div_eq_mul_inv, ← Complex.cpow_neg,
        ← Complex.ofReal_natCast, ← Complex.ofReal_neg,
        ← Complex.ofReal_cpow (Nat.cast_nonneg n), mul_assoc, ← Complex.ofReal_mul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hu1 : IsUnit (n : ZMod 1) := isUnit_of_subsingleton _
  rw [hterm (M := N), hterm (M := 1), MulChar.one_apply hu1, Complex.one_re, one_mul]
  have hre_le : ((1 : DirichletCharacter ℂ N) (n : ZMod N)).re ≤ 1 := by
    by_cases hu : IsUnit (n : ZMod N)
    · rw [MulChar.one_apply hu, Complex.one_re]
    · rw [MulChar.map_nonunit _ hu, Complex.zero_re]
      norm_num
  exact mul_le_of_le_one_left
    (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    hre_le

end TrivLogDeriv
end HurwitzEulerMaclaurin

/-! ### Pólya–Vinogradov Abel summation and strip bounds for nontrivial characters -/

section PolyaVinogradovAbelSummation

private lemma sum_Icc_nat_eq_int {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, χ (k : ZMod N) =
      ∑ k ∈ Finset.Icc (1 : ℤ) (n : ℤ), χ (k : ZMod N) := by
  refine Finset.sum_bij (fun k _ => (k : ℤ))
    (fun k hk => Finset.mem_Icc.mpr
      ⟨by exact_mod_cast (Finset.mem_Icc.mp hk).1,
       by exact_mod_cast (Finset.mem_Icc.mp hk).2⟩)
    (fun _ _ _ _ h => Int.ofNat.inj h)
    (fun k hk => ⟨k.toNat,
      Finset.mem_Icc.mpr ⟨by
          have h1 := (Finset.mem_Icc.mp hk).1
          omega,
        by
          have h2 := (Finset.mem_Icc.mp hk).2
          omega⟩,
      by
        have h1 := (Finset.mem_Icc.mp hk).1
        omega⟩)
    (fun k _ => by simp)

private lemma norm_partialSum_le {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) (n : ℕ) :
    ‖∑ k ∈ Finset.Icc 1 n, χ (k : ZMod N)‖ ≤ 2 * Real.sqrt N * Real.log N := by
  rw [sum_Icc_nat_eq_int χ n]
  exact Cslib.ForMathlib.NumberTheory.PolyaVinogradov.norm_sum_Icc_le hχ 1 n

private lemma partial_sum_abel_identity {N : ℕ} (χ : DirichletCharacter ℂ N) (M R : ℕ)
    (hMR : M ≤ R) (s : ℂ) :
    let S : ℕ → ℂ := fun n => ∑ k ∈ Finset.Icc 1 n, χ (k : ZMod N)
    ∑ n ∈ Finset.Icc 1 R, χ (n : ZMod N) * (n : ℂ) ^ (-s) =
      (∑ n ∈ Finset.Icc 1 M, χ (n : ZMod N) * (n : ℂ) ^ (-s)) -
        S M * ((M + 1 : ℕ) : ℂ) ^ (-s) + S R * ((R + 1 : ℕ) : ℂ) ^ (-s) +
        ∑ n ∈ Finset.Icc (M + 1) R,
          S n * ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)) := by
  intro S
  induction R, hMR using Nat.le_induction with
  | base =>
    simp only [Nat.lt_succ_self, Finset.Icc_eq_empty_of_lt, Finset.sum_empty, add_zero]
    ring
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih,
      Finset.sum_Icc_succ_top (by omega : M + 1 ≤ k + 1)]
    have hdiff : χ ((k + 1 : ℕ) : ZMod N) = S (k + 1) - S k := by
      dsimp only [S]
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
      ring
    rw [hdiff]
    ring

private lemma norm_natCast_cpow_sub_succ_le {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : 0 < s.re) :
    ‖(n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)‖ ≤ ‖s‖ * (n : ℝ) ^ (-s.re - 1) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  have hderiv : ∀ t ∈ Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      HasDerivAt (fun x : ℝ => (x : ℂ) ^ (-s)) (-s * (t : ℂ) ^ (-s - 1)) t := fun t ht => by
    have ht0 : 0 < t := lt_of_lt_of_le hn0 ((Set.uIcc_of_le hn_le ▸ ht).left)
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) ^ (-s)) ((-s) * (t : ℂ) ^ (-s - 1) * 1) t :=
      (HasDerivAt.cpow_const (hasDerivAt_id (t : ℂ)) (Or.inl (by simpa using ht0))).comp_ofReal
    simpa only [mul_one] using h1
  have hcont : ContinuousOn (fun t : ℝ => -s * (t : ℂ) ^ (-s - 1))
      (Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
    rw [Set.uIcc_of_le hn_le]
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hn0 ht.left
    exact (continuousAt_const.mul
      (Complex.continuousAt_ofReal_cpow_const t (-s - 1) (Or.inr ht0.ne'))).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hsub : (n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s) =
      -∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), -s * (t : ℂ) ^ (-s - 1) := by
    rw [hftc]
    simp only [Complex.ofReal_natCast]
    ring
  rw [hsub, norm_neg]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖s‖ * (n : ℝ) ^ (-s.re - 1))
    fun t ht => ?_).trans ?_
  · rw [Set.uIoc_of_le hn_le] at ht
    have ht0 : 0 < t := lt_trans hn0 ht.left
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos ht0,
      Complex.sub_re, Complex.neg_re, Complex.one_re]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hn0 ht.left.le (by linarith)) (norm_nonneg s)
  · have hdist : |((n + 1 : ℕ) : ℝ) - (n : ℝ)| = 1 := by
      push_cast
      rw [abs_of_nonneg (by linarith)]
      ring
    rw [hdist, mul_one]

private lemma rpow_neg_sub_one_step {k : ℕ} (hk : 1 ≤ k) {σ : ℝ} (hσ : 0 < σ) :
    ((k + 1 : ℕ) : ℝ) ^ (-σ - 1) ≤
      ((k : ℝ) ^ (-σ) - ((k + 1 : ℕ) : ℝ) ^ (-σ)) / σ := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
  have hderiv : ∀ x ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ),
      HasDerivAt (fun t : ℝ => -t ^ (-σ) / σ) (x ^ (-σ - 1)) x := fun x hx => by
    have hx0 : 0 < x := lt_of_lt_of_le hk0 ((Set.uIcc_of_le hle ▸ hx).left)
    have hpow : HasDerivAt (fun t : ℝ => t ^ (-σ)) (-σ * x ^ (-σ - 1)) x := by
      simpa only [one_mul, mul_one, id_eq] using
        (hasDerivAt_id x).rpow_const (Or.inl hx0.ne') (p := -σ)
    exact (hpow.neg.div_const σ).congr_deriv (by field_simp [hσ.ne'])
  have hcont : ContinuousOn (fun x : ℝ => x ^ (-σ - 1))
      (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
    rw [Set.uIcc_of_le hle]
    intro x hx
    exact (continuousAt_id.rpow continuousAt_const
      (Or.inl (lt_of_lt_of_le hk0 hx.left).ne')).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hic : IntervalIntegrable (fun _ : ℝ => ((k + 1 : ℕ) : ℝ) ^ (-σ - 1))
      MeasureTheory.volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := intervalIntegrable_const
  have hmono := intervalIntegral.integral_mono_on hle hic hcont.intervalIntegrable
    fun x hx => Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hk0 hx.1) hx.2 (by linarith)
  rw [intervalIntegral.integral_const, smul_eq_mul, hftc] at hmono
  have hdiff : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by
    push_cast
    ring
  rw [hdiff, one_mul] at hmono
  linarith [show (-((k + 1 : ℕ) : ℝ) ^ (-σ) / σ - -(k : ℝ) ^ (-σ) / σ) =
    ((k : ℝ) ^ (-σ) - ((k + 1 : ℕ) : ℝ) ^ (-σ)) / σ by ring]

private lemma sum_Icc_rpow_neg_sub_one_le {M R : ℕ} (hM : 1 ≤ M) (hMR : M ≤ R)
    {σ : ℝ} (hσ : 0 < σ) :
    ∑ n ∈ Finset.Icc (M + 1) R, (n : ℝ) ^ (-σ - 1) ≤ (M : ℝ) ^ (-σ) / σ := by
  have htel : ∑ n ∈ Finset.Icc (M + 1) R, (n : ℝ) ^ (-σ - 1) ≤
      ((M : ℝ) ^ (-σ) - (R : ℝ) ^ (-σ)) / σ := by
    induction R, hMR using Nat.le_induction with
    | base =>
      simp only [Nat.lt_succ_self, Finset.Icc_eq_empty_of_lt, Finset.sum_empty, sub_self,
        zero_div, le_refl]
    | succ k hk ih =>
      rw [Finset.sum_Icc_succ_top (by omega : M + 1 ≤ k + 1)]
      have hstep := rpow_neg_sub_one_step (le_trans hM hk) hσ
      linarith [show ((M : ℝ) ^ (-σ) - (k : ℝ) ^ (-σ)) / σ +
          ((k : ℝ) ^ (-σ) - ((k + 1 : ℕ) : ℝ) ^ (-σ)) / σ =
        ((M : ℝ) ^ (-σ) - ((k + 1 : ℕ) : ℝ) ^ (-σ)) / σ by ring]
  refine htel.trans ?_
  have hR0 : 0 ≤ (R : ℝ) ^ (-σ) := Real.rpow_nonneg (Nat.cast_nonneg R) _
  exact div_le_div_of_nonneg_right (by linarith) hσ.le

private lemma summable_ite_rpow_neg_sub_one (M : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun n : ℕ => if M < n then (n : ℝ) ^ (-σ - 1) else 0) := by
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ (-(1 + σ))) :=
    ((Real.summable_nat_rpow_inv (p := 1 + σ)).mpr (by linarith)).congr fun n => by
      rw [Real.rpow_neg (Nat.cast_nonneg n), inv_eq_one_div, one_div]
  refine hs.of_nonneg_of_le (fun n => by split_ifs <;> positivity) fun n => ?_
  split_ifs
  · exact le_of_eq (by
      congr 1
      ring)
  · positivity

private lemma tsum_rpow_neg_sub_one_le {M : ℕ} (hM : 1 ≤ M) {σ : ℝ} (hσ : 0 < σ) :
    ∑' n : ℕ, (if M < n then (n : ℝ) ^ (-σ - 1) else 0) ≤ (M : ℝ) ^ (-σ) / σ := by
  refine (summable_ite_rpow_neg_sub_one M hσ).tsum_le_of_sum_range_le fun R => ?_
  by_cases hRM : R ≤ M + 1
  · have hzero : ∑ n ∈ Finset.range R, (if M < n then (n : ℝ) ^ (-σ - 1) else 0) = 0 :=
      Finset.sum_eq_zero fun n hn => by
        rw [Finset.mem_range] at hn
        rw [ite_eq_right_iff]
        intro h
        omega
    rw [hzero]
    positivity [Real.rpow_nonneg (Nat.cast_nonneg M) (-σ)]
  · have hdecomp : Finset.range R = Finset.range (M + 1) ∪ Finset.Ico (M + 1) R := by
      ext n
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range (M + 1)) (Finset.Ico (M + 1) R) :=
      Finset.disjoint_left.mpr fun n h1 h2 => by
        rw [Finset.mem_range] at h1
        rw [Finset.mem_Ico] at h2
        omega
    have h0 : ∑ n ∈ Finset.range (M + 1), (if M < n then (n : ℝ) ^ (-σ - 1) else 0) = 0 :=
      Finset.sum_eq_zero fun n hn => by
        rw [Finset.mem_range] at hn
        rw [ite_eq_right_iff]
        omega
    have hico : Finset.Ico (M + 1) R = Finset.Icc (M + 1) (R - 1) := by
      ext n
      simp only [Finset.mem_Ico, Finset.mem_Icc]
      omega
    rw [hdecomp, Finset.sum_union hdisj, h0, zero_add, hico]
    have heq : ∑ n ∈ Finset.Icc (M + 1) (R - 1), (if M < n then (n : ℝ) ^ (-σ - 1) else 0) =
        ∑ n ∈ Finset.Icc (M + 1) (R - 1), (n : ℝ) ^ (-σ - 1) :=
      Finset.sum_congr rfl fun n hn => by
        have hlt : M < n := (Finset.mem_Icc.mp hn).1
        simp [hlt]
    rw [heq]
    exact sum_Icc_rpow_neg_sub_one_le hM (by omega) hσ

private lemma abelSummation_differentiableOn {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (M : ℕ) :
    let S : ℕ → ℂ := fun n => ∑ k ∈ Finset.Icc 1 n, χ (k : ZMod N)
    DifferentiableOn ℂ (fun z =>
      ∑ n ∈ Finset.Icc 1 M, χ (n : ZMod N) * (n : ℂ) ^ (-z) -
        S M * ((M + 1 : ℕ) : ℂ) ^ (-z) +
        ∑' n : ℕ, if M < n then S n * ((n : ℂ) ^ (-z) - ((n + 1 : ℕ) : ℂ) ^ (-z)) else 0)
      {z : ℂ | 0 < z.re} := by
  intro S z₀ hz₀
  set r : ℝ := z₀.re / 2
  set Rmax : ℝ := ‖z₀‖ + r + 1
  set V : Set ℂ := {w : ℂ | r < w.re} ∩ Metric.ball z₀ r
  have hr : 0 < r := half_pos hz₀
  have hV_open : IsOpen V :=
    (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hz₀_V : z₀ ∈ V := ⟨by
      change r < z₀.re
      have h0 : 0 < z₀.re := hz₀
      dsimp [r]
      linarith,
    Metric.mem_ball_self hr⟩
  let u : ℕ → ℝ := fun n =>
    if M < n then (2 * Real.sqrt N * Real.log N) * Rmax * (n : ℝ) ^ (-r - 1) else 0
  have hu_sum : Summable u := by
    simpa only [u, mul_ite, mul_zero] using
      ((summable_ite_rpow_neg_sub_one M hr).mul_left ((2 * Real.sqrt N * Real.log N) * Rmax))
  let g : ℕ → ℂ → ℂ := fun n w =>
    if M < n then S n * ((n : ℂ) ^ (-w) - ((n + 1 : ℕ) : ℂ) ^ (-w)) else 0
  have hg_diff : ∀ n : ℕ, DifferentiableOn ℂ (g n) V := fun n w hw => by
    by_cases hn : M < n
    · have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn10 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h1 : DifferentiableAt ℂ (fun z : ℂ => (n : ℂ) ^ (-z)) w :=
        ((hasDerivAt_id w).neg.const_cpow (Or.inl hn0)).differentiableAt
      have h2 : DifferentiableAt ℂ (fun z : ℂ => ((n + 1 : ℕ) : ℂ) ^ (-z)) w :=
        ((hasDerivAt_id w).neg.const_cpow (Or.inl hn10)).differentiableAt
      simpa only [g, hn, ↓reduceIte] using
        ((differentiableAt_const (S n)).fun_mul (h1.fun_sub h2)).differentiableWithinAt
    · simpa only [g, hn, ↓reduceIte] using (differentiableOn_const (0 : ℂ) w hw)
  have hg_le : ∀ (n : ℕ) (w : ℂ), w ∈ V → ‖g n w‖ ≤ u n := fun n w hw => by
    by_cases hn : M < n
    · have hn1 : 1 ≤ n := by omega
      have hw1 : r < w.re := hw.1
      have hw_ball : dist w z₀ < r := Metric.mem_ball.mp hw.2
      have hw_norm : ‖w‖ ≤ Rmax := by
        have hsub : ‖w‖ - ‖z₀‖ ≤ ‖w - z₀‖ := norm_sub_norm_le w z₀
        rw [dist_eq_norm] at hw_ball
        linarith
      have hpow_le : (n : ℝ) ^ (-w.re - 1) ≤ (n : ℝ) ^ (-r - 1) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
      have hsub_le : ‖(n : ℂ) ^ (-w) - ((n + 1 : ℕ) : ℂ) ^ (-w)‖ ≤ Rmax * (n : ℝ) ^ (-r - 1) :=
        (norm_natCast_cpow_sub_succ_le hn1 (lt_trans hr hw1)).trans
          (mul_le_mul hw_norm hpow_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
            (by positivity [norm_nonneg z₀]))
      have hlogN : 0 ≤ 2 * Real.sqrt N * Real.log N :=
        mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg N))
          (Real.log_nonneg (by
            exact_mod_cast (by
                have := three_le_of_dirichletCharacter_ne_one hχ
                omega : 1 ≤ N)))
      simpa only [g, u, hn, ↓reduceIte, norm_mul, mul_assoc] using
        mul_le_mul (norm_partialSum_le hχ n) hsub_le (norm_nonneg _) hlogN
    · simp [g, u, hn]
  have htail_diff : DifferentiableOn ℂ (fun w => ∑' n, g n w) V :=
    Complex.differentiableOn_tsum_of_summable_norm hu_sum hg_diff hV_open hg_le
  have hhead_diff : DifferentiableOn ℂ (fun w =>
      ∑ n ∈ Finset.Icc 1 M, χ (n : ZMod N) * (n : ℂ) ^ (-w) -
        S M * ((M + 1 : ℕ) : ℂ) ^ (-w)) V := fun w _ => by
    have hsum_d : DifferentiableAt ℂ
        (fun w => ∑ n ∈ Finset.Icc 1 M, χ (n : ZMod N) * (n : ℂ) ^ (-w)) w :=
      DifferentiableAt.fun_sum fun n hn => (differentiableAt_const _).fun_mul
        (((hasDerivAt_id w).neg.const_cpow
          (Or.inl (Nat.cast_ne_zero.mpr (by
              rw [Finset.mem_Icc] at hn
              omega)))).differentiableAt)
    have hM_d : DifferentiableAt ℂ (fun w => S M * ((M + 1 : ℕ) : ℂ) ^ (-w)) w :=
      (differentiableAt_const _).fun_mul
        (((hasDerivAt_id w).neg.const_cpow
          (Or.inl (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M)))).differentiableAt)
    exact (hsum_d.fun_sub hM_d).differentiableWithinAt
  exact (((hhead_diff.fun_add htail_diff) z₀ hz₀_V).differentiableAt
    (hV_open.mem_nhds hz₀_V)).differentiableWithinAt

private lemma abelSummation_eq_LFunction_of_one_lt_re {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (M : ℕ) {z : ℂ} (hz : 1 < z.re) :
    let S : ℕ → ℂ := fun n => ∑ k ∈ Finset.Icc 1 n, χ (k : ZMod N)
    (∑ n ∈ Finset.Icc 1 M, χ (n : ZMod N) * (n : ℂ) ^ (-z) -
      S M * ((M + 1 : ℕ) : ℂ) ^ (-z) +
      ∑' n : ℕ, if M < n then S n * ((n : ℂ) ^ (-z) - ((n + 1 : ℕ) : ℂ) ^ (-z)) else 0) =
    LFunction χ z := by
  intro S
  have hz0 : 0 < z.re := lt_trans zero_lt_one hz
  have hsum_L := DirichletCharacter.LSeriesSummable_of_one_lt_re χ hz
  have hlhs : Filter.Tendsto (fun R : ℕ => ∑ n ∈ Finset.Icc 1 R, χ (n : ZMod N) * (n : ℂ) ^ (-z))
      Filter.atTop (𝓝 (LFunction χ z)) := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ hz]
    refine (hsum_L.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)).congr fun R => ?_
    dsimp only [Function.comp_apply]
    have hico : Finset.Ico 1 (R + 1) = Finset.Icc 1 R := by
      ext n
      simp only [Finset.mem_Ico, Finset.mem_Icc]
      omega
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_le_succ (Nat.zero_le R)), LSeries.term_zero,
      zero_add, hico]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [LSeries.term_of_ne_zero (by
        rw [Finset.mem_Icc] at hn
        omega), div_eq_mul_inv,
      ← Complex.cpow_neg]
  have hbd_rem : Filter.Tendsto (fun R : ℕ => S R * ((R + 1 : ℕ) : ℂ) ^ (-z))
      Filter.atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 := ((tendsto_rpow_neg_atTop hz0).comp
      (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))).const_mul
      (2 * Real.sqrt N * Real.log N)
    have hreal : Filter.Tendsto (fun R : ℕ => (2 * Real.sqrt N * Real.log N) *
        ((R + 1 : ℕ) : ℝ) ^ (-z.re)) Filter.atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply, Nat.cast_add, Nat.cast_one] using h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hreal
      (fun R => norm_nonneg (S R * ((R + 1 : ℕ) : ℂ) ^ (-z))) fun R => ?_
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos R), Complex.neg_re]
    exact mul_le_mul_of_nonneg_right (norm_partialSum_le hχ R)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hlogN : 0 ≤ 2 * Real.sqrt N * Real.log N :=
    mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg N))
      (Real.log_nonneg (by
        exact_mod_cast (by
            have := three_le_of_dirichletCharacter_ne_one hχ
            omega : 1 ≤ N)))
  have htail_sum : Summable (fun n : ℕ =>
      if M < n then S n * ((n : ℂ) ^ (-z) - ((n + 1 : ℕ) : ℂ) ^ (-z)) else 0) := by
    refine Summable.of_norm_bounded ((summable_ite_rpow_neg_sub_one M hz0).mul_left
      ((2 * Real.sqrt N * Real.log N) * ‖z‖)) fun n => ?_
    by_cases hn : M < n
    · simpa only [hn, ↓reduceIte, norm_mul, mul_assoc] using
        mul_le_mul (norm_partialSum_le hχ n) (norm_natCast_cpow_sub_succ_le (by omega) hz0)
          (norm_nonneg _) hlogN
    · simp [hn]
  have htail_tend : Filter.Tendsto (fun R : ℕ =>
      ∑ n ∈ Finset.Icc (M + 1) R, S n * ((n : ℂ) ^ (-z) - ((n + 1 : ℕ) : ℂ) ^ (-z)))
      Filter.atTop
      (𝓝 (∑' n : ℕ, if M < n then
        S n * ((n : ℂ) ^ (-z) - ((n + 1 : ℕ) : ℂ) ^ (-z)) else 0)) := by
    refine (htail_sum.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop M] with R hR
    dsimp only [Function.comp_apply]
    have hdecomp : Finset.range (R + 1) =
        Finset.range (M + 1) ∪ Finset.Ico (M + 1) (R + 1) := by
      ext n
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range (M + 1)) (Finset.Ico (M + 1) (R + 1)) :=
      Finset.disjoint_left.mpr fun n h1 h2 => by
        rw [Finset.mem_range] at h1
        rw [Finset.mem_Ico] at h2
        omega
    have h0 : ∑ n ∈ Finset.range (M + 1),
        (if M < n then S n * ((n : ℂ) ^ (-z) - ((n + 1 : ℕ) : ℂ) ^ (-z)) else 0) = 0 :=
      Finset.sum_eq_zero fun n hn => by
        rw [Finset.mem_range] at hn
        rw [ite_eq_right_iff]
        omega
    have hico : Finset.Ico (M + 1) (R + 1) = Finset.Icc (M + 1) R := by
      ext n
      simp only [Finset.mem_Ico, Finset.mem_Icc]
      omega
    rw [hdecomp, Finset.sum_union hdisj, h0, zero_add, hico]
    exact Finset.sum_congr rfl fun n hn => by
      have hlt : M < n := (Finset.mem_Icc.mp hn).1
      simp [hlt]
  have hrhs := ((tendsto_const_nhds.add hbd_rem).add htail_tend).congr'
    (by filter_upwards [Filter.eventually_ge_atTop M] with R hR
        exact (partial_sum_abel_identity χ M R hR z).symm)
  rw [add_zero] at hrhs
  exact tendsto_nhds_unique hrhs hlhs

/-- **Abel Partial-Summation Continuation of `LFunction χ s`**: for any non-principal character
`χ : DirichletCharacter ℂ N` (`χ ≠ 1`), any cutoff `M : ℕ`, and all `s : ℂ` with `0 < s.re`,
`LFunction χ s` equals the Abel-summed tail series starting at `M`. -/
theorem LFunction_eq_abelSummation {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) (M : ℕ) {s : ℂ} (hs : 0 < s.re) :
    LFunction χ s =
      ∑ n ∈ Finset.Icc 1 M, χ (n : ZMod N) * (n : ℂ) ^ (-s) -
        (∑ k ∈ Finset.Icc 1 M, χ (k : ZMod N)) * ((M + 1 : ℕ) : ℂ) ^ (-s) +
        ∑' n : ℕ, if M < n then
          (∑ k ∈ Finset.Icc 1 n, χ (k : ZMod N)) *
            ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)) else 0 := by
  let S : ℕ → ℂ := fun n => ∑ k ∈ Finset.Icc 1 n, χ (k : ZMod N)
  let F : ℂ → ℂ := fun z =>
    ∑ n ∈ Finset.Icc 1 M, χ (n : ZMod N) * (n : ℂ) ^ (-z) -
      S M * ((M + 1 : ℕ) : ℂ) ^ (-z) +
      ∑' n : ℕ, if M < n then S n * ((n : ℂ) ^ (-z) - ((n + 1 : ℕ) : ℂ) ^ (-z)) else 0
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hev : F =ᶠ[𝓝 (2 : ℂ)] LFunction χ := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    exact abelSummation_eq_LFunction_of_one_lt_re hχ M hz
  exact (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    ((abelSummation_differentiableOn hχ M).analyticOnNhd hU_open)
    ((DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd hU_open)
    (convex_halfSpace_gt Complex.reCLM.isLinear 0).isPreconnected
    (show (0 : ℝ) < (2 : ℂ).re by norm_num) hev hs).symm

private lemma harmonic_sum_Icc_le (M : ℕ) (hM : 1 ≤ M) :
    ∑ n ∈ Finset.Icc 1 M, (n : ℝ)⁻¹ ≤ 1 + Real.log M := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + 1)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hk0 hk1)
    rw [Real.log_div hk0.ne' hk1.ne'] at hlog
    have hinv : (((k + 1 : ℕ) : ℝ)⁻¹) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log k := by
      have hdiv : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(((k + 1 : ℕ) : ℝ)⁻¹) := by
        push_cast
        field_simp [hk1.ne']
        ring
      linarith
    linarith

private lemma norm_abel_head_le {N : ℕ} {χ : DirichletCharacter ℂ N}
    {s : ℂ} (hlo : 1 / 4 ≤ s.re) (hN3 : (3 : ℝ) ≤ N) :
    let t' : ℝ := |s.im| + 2
    let X : ℝ := Real.sqrt N * t'
    let M : ℕ := Nat.ceil X
    ‖∑ n ∈ Finset.Icc 1 M, χ (n : ZMod N) * (n : ℂ) ^ (-s)‖ ≤
      6 * X ^ max (1 - s.re) 0 * Real.log ((N : ℝ) * t') := by
  intro t' X M
  set e : ℝ := max (1 - s.re) 0
  have ht2 : 2 ≤ t' := by dsimp [t']; linarith [abs_nonneg s.im]
  have hsqrtN_le : Real.sqrt N ≤ (N : ℝ) := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg N), Real.sqrt_nonneg N]
  have hX_pos : 0 < X := by
    have : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr (by linarith)
    dsimp [X]; nlinarith
  have hM1 : 1 ≤ M := Nat.one_le_ceil_iff.mpr (by
    have : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr (by linarith)
    dsimp [X]; nlinarith)
  have hM_le_2X : (M : ℝ) ≤ 2 * X := by
    have h1 := Nat.ceil_lt_add_one hX_pos.le
    have hX1 : 1 ≤ X := by
      have : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr (by linarith)
      dsimp [X]; nlinarith
    linarith
  have hsum_le : ∑ n ∈ Finset.Icc 1 M, ‖χ (n : ZMod N) * (n : ℂ) ^ (-s)‖ ≤
      (M : ℝ) ^ e * ∑ n ∈ Finset.Icc 1 M, (n : ℝ)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnM : n ≤ M := (Finset.mem_Icc.mp hn).2
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos hn1, Complex.neg_re]
    have hpow_le : (n : ℝ) ^ (-s.re) ≤ (M : ℝ) ^ e * (n : ℝ)⁻¹ := by
      have hnr_pos : (0 : ℝ) < n := by exact_mod_cast hn1
      by_cases hle1 : s.re ≤ 1
      · rw [show e = 1 - s.re from max_eq_left (by linarith)]
        have hsplit : (n : ℝ) ^ (-s.re) = (n : ℝ) ^ (1 - s.re) * (n : ℝ)⁻¹ := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hnr_pos]
          congr 1
          ring
        rw [hsplit]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hnr_pos.le (by exact_mod_cast hnM) (by linarith)) (by positivity)
      · rw [show e = 0 from max_eq_right (by linarith), Real.rpow_zero, one_mul,
          ← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
    exact (mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (χ.norm_le_one _)).trans hpow_le
  have hMe : (M : ℝ) ^ e ≤ 2 * X ^ e := by
    calc (M : ℝ) ^ e
        ≤ (2 * X) ^ e := Real.rpow_le_rpow (Nat.cast_nonneg M) hM_le_2X (le_max_right _ _)
      _ = (2 : ℝ) ^ e * X ^ e := Real.mul_rpow zero_le_two hX_pos.le
      _ ≤ (2 : ℝ) ^ (1 : ℝ) * X ^ e :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) (max_le (by linarith) zero_le_one))
            (Real.rpow_nonneg hX_pos.le _)
      _ = 2 * X ^ e := by rw [Real.rpow_one]
  have hlog_ge1 : 1 < Real.log ((N : ℝ) * t') :=
    Cslib.ForMathlib.Real.one_lt_log_of_three_le (by nlinarith)
  have hlogM : 1 + Real.log (M : ℝ) ≤ 3 * Real.log ((N : ℝ) * t') := by
    have hM_le_2Nt : (M : ℝ) ≤ 2 * ((N : ℝ) * t') :=
      hM_le_2X.trans (by dsimp [X]; nlinarith)
    have hlog_M : Real.log (M : ℝ) ≤ Real.log 2 + Real.log ((N : ℝ) * t') :=
      (Real.log_le_log (by exact_mod_cast hM1) hM_le_2Nt).trans
        (le_of_eq (Real.log_mul (by norm_num) (by positivity)))
    have hlog2_lt : Real.log 2 < 1 := by
      have hexp := Real.exp_one_gt_d9
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (by norm_num) (by linarith)
    linarith
  calc ‖∑ n ∈ Finset.Icc 1 M, χ (n : ZMod N) * (n : ℂ) ^ (-s)‖
      ≤ ∑ n ∈ Finset.Icc 1 M, ‖χ (n : ZMod N) * (n : ℂ) ^ (-s)‖ := norm_sum_le _ _
    _ ≤ (M : ℝ) ^ e * ∑ n ∈ Finset.Icc 1 M, (n : ℝ)⁻¹ := hsum_le
    _ ≤ (2 * X ^ e) * (3 * Real.log ((N : ℝ) * t')) :=
        mul_le_mul hMe ((harmonic_sum_Icc_le M hM1).trans hlogM)
          (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    _ = 6 * X ^ e * Real.log ((N : ℝ) * t') := by ring

private lemma norm_abel_tail_le {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) {s : ℂ} (hlo : 1 / 4 ≤ s.re) (hhi : s.re ≤ 5 / 2) :
    let t' : ℝ := |s.im| + 2
    let X : ℝ := Real.sqrt N * t'
    let M : ℕ := Nat.ceil X
    ‖∑' n : ℕ, if M < n then (∑ k ∈ Finset.Icc 1 n, χ (k : ZMod N)) *
        ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)) else 0‖ ≤
      10 * X ^ max (1 - s.re) 0 * Real.log ((N : ℝ) * t') := by
  intro t' X M
  have hN3_r : (3 : ℝ) ≤ N := by exact_mod_cast three_le_of_dirichletCharacter_ne_one hχ
  have hσ_pos : 0 < s.re := by linarith
  have ht2 : 2 ≤ t' := by dsimp [t']; linarith [abs_nonneg s.im]
  have hX_pos : 0 < X := by
    have : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr (by linarith)
    dsimp [X]; nlinarith
  have hX1 : 1 ≤ X := by
    have : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr (by linarith)
    dsimp [X]; nlinarith
  have hM1 : 1 ≤ M := Nat.one_le_ceil_iff.mpr (by linarith)
  have hnorm_s_div : ‖s‖ / s.re ≤ 5 * t' := by
    have hnorm_s : ‖s‖ ≤ s.re + |s.im| := by
      calc ‖s‖ = ‖(s.re : ℂ) + (s.im : ℂ) * I‖ := by rw [Complex.re_add_im s]
        _ ≤ ‖(s.re : ℂ)‖ + ‖(s.im : ℂ) * I‖ := norm_add_le _ _
        _ = |s.re| + |s.im| := by
            rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
              Complex.norm_real, Real.norm_eq_abs]
        _ = s.re + |s.im| := by rw [abs_of_pos hσ_pos]
    have hinv : (s.re)⁻¹ ≤ 4 := (inv_le_comm₀ hσ_pos (by norm_num)).mpr (by linarith)
    rw [div_eq_mul_inv]
    calc ‖s‖ * (s.re)⁻¹
        ≤ ((5 / 4 : ℝ) * t') * 4 := mul_le_mul (by dsimp [t']; linarith) hinv
          (by positivity) (by positivity)
      _ = 5 * t' := by ring
  let B : ℝ := 2 * Real.sqrt N * Real.log N
  have hB0 : 0 ≤ B := mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg N))
    (Real.log_nonneg (by linarith : (1 : ℝ) ≤ N))
  have hterm_bd : ∀ n : ℕ, ‖if M < n then (∑ k ∈ Finset.Icc 1 n, χ (k : ZMod N)) *
      ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)) else 0‖ ≤
      B * ‖s‖ * (if M < n then (n : ℝ) ^ (-s.re - 1) else 0) := fun n => by
    by_cases hn : M < n
    · have hpow : (if M < n then (n : ℝ) ^ (-s.re - 1) else 0) = (n : ℝ) ^ (-s.re - 1) := by
        simp [hn]
      rw [hpow, show (if M < n then (∑ k ∈ Finset.Icc 1 n, χ (k : ZMod N)) *
          ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)) else 0) =
          (∑ k ∈ Finset.Icc 1 n, χ (k : ZMod N)) *
            ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)) by simp [hn], norm_mul, mul_assoc]
      exact mul_le_mul (norm_partialSum_le hχ n) (norm_natCast_cpow_sub_succ_le (by omega) hσ_pos)
        (norm_nonneg _) hB0
    · simp [hn]
  have hsum_term : Summable (fun n : ℕ => if M < n then
      (∑ k ∈ Finset.Icc 1 n, χ (k : ZMod N)) *
        ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)) else 0) :=
    Summable.of_norm_bounded ((summable_ite_rpow_neg_sub_one M hσ_pos).mul_left (B * ‖s‖))
      hterm_bd
  have hnorm_tsum : ‖∑' n : ℕ, if M < n then
      (∑ k ∈ Finset.Icc 1 n, χ (k : ZMod N)) *
        ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)) else 0‖ ≤
      B * (‖s‖ / s.re) * X ^ (-s.re) := by
    have hM_X : (M : ℝ) ^ (-s.re) ≤ X ^ (-s.re) :=
      Real.rpow_le_rpow_of_nonpos hX_pos (Nat.le_ceil X) (by linarith)
    calc ‖∑' n : ℕ, _‖
        ≤ ∑' n : ℕ, ‖if M < n then (∑ k ∈ Finset.Icc 1 n, χ (k : ZMod N)) *
            ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)) else 0‖ :=
          norm_tsum_le_tsum_norm hsum_term.norm
      _ ≤ ∑' n : ℕ, B * ‖s‖ * (if M < n then (n : ℝ) ^ (-s.re - 1) else 0) :=
          hsum_term.norm.tsum_le_tsum hterm_bd
            ((summable_ite_rpow_neg_sub_one M hσ_pos).mul_left (B * ‖s‖))
      _ = B * ‖s‖ * ∑' n : ℕ, (if M < n then (n : ℝ) ^ (-s.re - 1) else 0) := tsum_mul_left
      _ ≤ B * ‖s‖ * ((M : ℝ) ^ (-s.re) / s.re) :=
          mul_le_mul_of_nonneg_left (tsum_rpow_neg_sub_one_le hM1 hσ_pos)
            (mul_nonneg hB0 (norm_nonneg s))
      _ = B * (‖s‖ / s.re) * (M : ℝ) ^ (-s.re) := by ring
      _ ≤ B * (‖s‖ / s.re) * X ^ (-s.re) :=
          mul_le_mul_of_nonneg_left hM_X (by positivity)
  have hpowX : X * X ^ (-s.re) ≤ X ^ max (1 - s.re) 0 := by
    calc X * X ^ (-s.re)
        = X ^ (1 - s.re) := by
          nth_rw 1 [← Real.rpow_one X]
          rw [← Real.rpow_add hX_pos, sub_eq_add_neg]
      _ ≤ X ^ max (1 - s.re) 0 := Real.rpow_le_rpow_of_exponent_le hX1 (le_max_left _ _)
  have hlogN_le : Real.log N ≤ Real.log ((N : ℝ) * t') :=
    Real.log_le_log (by linarith) (by nlinarith)
  calc ‖∑' n : ℕ, _‖
      ≤ B * (‖s‖ / s.re) * X ^ (-s.re) := hnorm_tsum
    _ ≤ (2 * Real.sqrt N * Real.log N) * (5 * t') * X ^ (-s.re) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm_s_div hB0)
          (Real.rpow_nonneg hX_pos.le _)
    _ = 10 * (X * X ^ (-s.re)) * Real.log N := by dsimp [X]; ring
    _ ≤ 10 * X ^ max (1 - s.re) 0 * Real.log ((N : ℝ) * t') :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpowX (by norm_num)) hlogN_le
          (Real.log_nonneg (by linarith : (1 : ℝ) ≤ N)) (by positivity)

/-- **Explicit Pólya–Vinogradov Strip Bound for `LFunction χ s`**: for any non-principal character
`χ : DirichletCharacter ℂ N` (`χ ≠ 1`) and `1 / 4 ≤ s.re ≤ 5 / 2`,
`‖LFunction χ s‖ ≤ 18 * (Real.sqrt N * (|s.im| + 2)) ^ max (1 - s.re) 0 *
  Real.log (N * (|s.im| + 2))`.
In particular, on `[1/4, 1]` it exhibits convexity-grade `N ^ ((1 - s.re) / 2)` growth. -/
theorem norm_LFunction_le_strip {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    {s : ℂ} (hlo : 1 / 4 ≤ s.re) (hhi : s.re ≤ 5 / 2) :
    ‖LFunction χ s‖ ≤ 18 * (Real.sqrt N * (|s.im| + 2)) ^ max (1 - s.re) 0 *
      Real.log (N * (|s.im| + 2)) := by
  have hN3_r : (3 : ℝ) ≤ N := by exact_mod_cast three_le_of_dirichletCharacter_ne_one hχ
  have hσ_pos : 0 < s.re := by linarith
  set t' : ℝ := |s.im| + 2
  set X : ℝ := Real.sqrt N * t'
  set M : ℕ := Nat.ceil X
  have ht2 : 2 ≤ t' := by dsimp [t']; linarith [abs_nonneg s.im]
  have hsqrtN_ge : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr (by linarith)
  have hX1 : 1 ≤ X := by dsimp [X]; nlinarith
  have hlogN_le : Real.log N ≤ Real.log ((N : ℝ) * t') :=
    Real.log_le_log (by linarith) (by nlinarith)
  have hsqrtN_X : Real.sqrt N * X ^ (-s.re) ≤ X ^ max (1 - s.re) 0 := by
    have h1 : Real.sqrt N ≤ X := by dsimp [X]; nlinarith
    calc Real.sqrt N * X ^ (-s.re)
        ≤ X * X ^ (-s.re) := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (by positivity) _)
      _ = X ^ (1 - s.re) := by
          nth_rw 1 [← Real.rpow_one X]
          rw [← Real.rpow_add (by positivity), sub_eq_add_neg]
      _ ≤ X ^ max (1 - s.re) 0 := Real.rpow_le_rpow_of_exponent_le hX1 (le_max_left _ _)
  have hT2 : ‖(∑ k ∈ Finset.Icc 1 M, χ (k : ZMod N)) * ((M + 1 : ℕ) : ℂ) ^ (-s)‖ ≤
      2 * X ^ max (1 - s.re) 0 * Real.log ((N : ℝ) * t') := by
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos M), Complex.neg_re]
    have hMpow_le : ((M + 1 : ℕ) : ℝ) ^ (-s.re) ≤ X ^ (-s.re) :=
      Real.rpow_le_rpow_of_nonpos (by positivity)
        ((Nat.le_ceil X).trans (by exact_mod_cast Nat.le_succ M)) (by linarith)
    calc ‖∑ k ∈ Finset.Icc 1 M, χ (k : ZMod N)‖ * ((M + 1 : ℕ) : ℝ) ^ (-s.re)
        ≤ (2 * Real.sqrt N * Real.log N) * X ^ (-s.re) :=
          mul_le_mul (norm_partialSum_le hχ M) hMpow_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
            (by positivity [Real.log_nonneg (by linarith : (1 : ℝ) ≤ N)])
      _ = 2 * (Real.sqrt N * X ^ (-s.re)) * Real.log N := by ring
      _ ≤ 2 * X ^ max (1 - s.re) 0 * Real.log ((N : ℝ) * t') :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsqrtN_X zero_le_two) hlogN_le
            (Real.log_nonneg (by linarith : (1 : ℝ) ≤ N)) (by positivity)
  rw [LFunction_eq_abelSummation hχ M hσ_pos]
  have hT1 := norm_abel_head_le (χ := χ) hlo hN3_r
  have hT3 := norm_abel_tail_le hχ hlo hhi
  calc ‖∑ n ∈ Finset.Icc 1 M, χ (n : ZMod N) * (n : ℂ) ^ (-s) -
          (∑ k ∈ Finset.Icc 1 M, χ (k : ZMod N)) * ((M + 1 : ℕ) : ℂ) ^ (-s) +
          ∑' n : ℕ, if M < n then (∑ k ∈ Finset.Icc 1 n, χ (k : ZMod N)) *
            ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)) else 0‖
      ≤ ‖∑ n ∈ Finset.Icc 1 M, χ (n : ZMod N) * (n : ℂ) ^ (-s) -
          (∑ k ∈ Finset.Icc 1 M, χ (k : ZMod N)) * ((M + 1 : ℕ) : ℂ) ^ (-s)‖ +
          ‖∑' n : ℕ, if M < n then (∑ k ∈ Finset.Icc 1 n, χ (k : ZMod N)) *
            ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)) else 0‖ := norm_add_le _ _
    _ ≤ (6 * X ^ max (1 - s.re) 0 * Real.log ((N : ℝ) * t') +
          2 * X ^ max (1 - s.re) 0 * Real.log ((N : ℝ) * t')) +
          10 * X ^ max (1 - s.re) 0 * Real.log ((N : ℝ) * t') :=
        add_le_add ((norm_sub_le _ _).trans (add_le_add hT1 hT2)) hT3
    _ = 18 * X ^ max (1 - s.re) 0 * Real.log ((N : ℝ) * t') := by ring

section RefLowerBound
open scoped LSeries.notation

/-- **Uniform Reference-Line Lower Bound**: for every `χ : DirichletCharacter ℂ N` and `t : ℝ`,
`1 / 3 ≤ ‖LFunction χ (3 / 2 + t * I)‖`. -/
theorem norm_LFunction_three_halves_ge {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (t : ℝ) :
    (1 / 3 : ℝ) ≤ ‖LFunction χ ((3 / 2 : ℝ) + (t : ℂ) * I)‖ := by
  set s : ℂ := (3 / 2 : ℝ) + (t : ℂ) * I
  have hs : 1 < s.re := by simp [s]; norm_num
  have hs_eq : s.re = 3 / 2 := by simp [s]
  have hmul := DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  rw [← DirichletCharacter.LFunction_eq_LSeries χ hs] at hmul
  have hnorm1 : ‖LFunction χ s‖ * ‖LSeries (↗χ * ↗μ) s‖ = 1 := by rw [← norm_mul, hmul, norm_one]
  have hsum_mu : LSeriesSummable (↗χ * ↗μ) s :=
    DirichletCharacter.LSeriesSummable_mul χ (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs)
  have hmu_le : ‖LSeries (↗χ * ↗μ) s‖ ≤ 3 := by
    have hsplit : LSeries (↗χ * ↗μ) s = LSeries.term (↗χ * ↗μ) s 1 +
        ∑' n : ℕ, LSeries.term (↗χ * ↗μ) s (n + 2) := by
      unfold LSeries
      rw [← hsum_mu.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one,
        LSeries.term_zero, zero_add]
    have hterm1 : ‖LSeries.term (↗χ * ↗μ) s 1‖ ≤ 1 := by
      simp only [LSeries.term_of_ne_zero one_ne_zero, Pi.mul_apply, Nat.cast_one, Complex.one_cpow,
        div_one, ArithmeticFunction.moebius_apply_one, Int.cast_one, mul_one]
      exact χ.norm_le_one 1
    have htail_le : ‖∑' n : ℕ, LSeries.term (↗χ * ↗μ) s (n + 2)‖ ≤ 2 := by
      have hsum_r : Summable (fun n : ℕ => ((n + 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ) - 1)) := by
        have hbase : Summable (fun n : ℕ => (n : ℝ) ^ (-(1 / 2 : ℝ) - 1)) :=
          ((Real.summable_nat_rpow_inv (p := 3 / 2)).mpr (by norm_num)).congr fun n => by
            rw [inv_eq_one_div, one_div, ← Real.rpow_neg (Nat.cast_nonneg n)]
            congr 1
            norm_num
        exact hbase.comp_injective (add_left_injective 2)
      have hbd : ∀ n : ℕ, ‖LSeries.term (↗χ * ↗μ) s (n + 2)‖ ≤
          ((n + 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ) - 1) := fun n => by
        rw [LSeries.term_of_ne_zero (by omega), Pi.mul_apply, norm_div, norm_mul,
          Complex.norm_intCast, Complex.norm_natCast_cpow_of_pos (by omega), hs_eq,
          div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg _)]
        have hmu : |(μ (n + 2) : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n + 2)
        have hnum : ‖χ ((n + 2 : ℕ) : ZMod N)‖ * |(μ (n + 2) : ℝ)| ≤ 1 :=
          (mul_le_mul (χ.norm_le_one ((n + 2 : ℕ) : ZMod N)) hmu
            (abs_nonneg _) zero_le_one).trans (by norm_num)
        calc ‖χ ((n + 2 : ℕ) : ZMod N)‖ * |(μ (n + 2) : ℝ)| * ((n + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))
            ≤ 1 * ((n + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_right hnum (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          _ = ((n + 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ) - 1) := by
            rw [one_mul]
            congr 1
            norm_num
      have hsum_t : Summable (fun n : ℕ => LSeries.term (↗χ * ↗μ) s (n + 2)) :=
        Summable.of_norm_bounded hsum_r hbd
      have hrange_le : ∀ K : ℕ, ∑ n ∈ Finset.range K, ‖LSeries.term (↗χ * ↗μ) s (n + 2)‖ ≤ 2 :=
        fun K => by
          have h1 : ∑ n ∈ Finset.range K, ‖LSeries.term (↗χ * ↗μ) s (n + 2)‖ ≤
              ∑ n ∈ Finset.range K, ((n + 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ) - 1) :=
            Finset.sum_le_sum fun n _ => hbd n
          have h2 : ∑ n ∈ Finset.range K, ((n + 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ) - 1) =
              ∑ m ∈ Finset.Icc 2 (K + 1), (m : ℝ) ^ (-(1 / 2 : ℝ) - 1) :=
            Finset.sum_bij (fun n _ => n + 2)
              (fun n hn => Finset.mem_Icc.mpr ⟨by omega, by
                  have := Finset.mem_range.mp hn
                  omega⟩)
              (fun _ _ _ _ h => by omega)
              (fun m hm => ⟨m - 2, Finset.mem_range.mpr (by
                  have := Finset.mem_Icc.mp hm
                  omega),
                by
                  have := (Finset.mem_Icc.mp hm).1
                  omega⟩)
              (fun _ _ => rfl)
          have h3 : ∑ m ∈ Finset.Icc 2 (K + 1), (m : ℝ) ^ (-(1 / 2 : ℝ) - 1) ≤
              ((1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) / (1 / 2 : ℝ) :=
            sum_Icc_rpow_neg_sub_one_le (M := 1) le_rfl (by omega) (by norm_num)
          have h4 : ((1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) / (1 / 2 : ℝ) = 2 := by norm_num
          exact h1.trans ((h2 ▸ h3).trans h4.le)
      calc ‖∑' n : ℕ, LSeries.term (↗χ * ↗μ) s (n + 2)‖
          ≤ ∑' n : ℕ, ‖LSeries.term (↗χ * ↗μ) s (n + 2)‖ := norm_tsum_le_tsum_norm hsum_t.norm
        _ ≤ 2 := hsum_t.norm.tsum_le_of_sum_range_le hrange_le
    rw [hsplit]
    exact (norm_add_le _ _).trans (by linarith)
  have hpos : 0 < ‖LFunction χ s‖ := by
    by_contra h
    have h0 : ‖LFunction χ s‖ = 0 := le_antisymm (not_lt.mp h) (norm_nonneg _)
    rw [h0, zero_mul] at hnorm1
    norm_num at hnorm1
  nlinarith

end RefLowerBound

/-- **Uniform Reference-Line Lower Bound for `LFunctionTrivChar₁`**: for all `N ≥ 1` and `t : ℝ`,
`1 / 6 ≤ ‖LFunctionTrivChar₁ N (3 / 2 + t * I)‖`. -/
theorem norm_LFunctionTrivChar₁_three_halves_ge (N : ℕ) [NeZero N] (t : ℝ) :
    (1 / 6 : ℝ) ≤ ‖LFunctionTrivChar₁ N ((3 / 2 : ℝ) + (t : ℂ) * I)‖ := by
  set s : ℂ := (3 / 2 : ℝ) + (t : ℂ) * I
  have hs1 : s ≠ 1 := ne_of_apply_ne Complex.re (by
    simp [s]
    norm_num)
  rw [LFunctionTrivChar₁, Function.update_of_ne hs1, norm_mul]
  have hsub : (1 / 2 : ℝ) ≤ ‖s - 1‖ := by
    have hre : ((s - 1).re) = 1 / 2 := by
      simp [s]
      norm_num
    calc (1 / 2 : ℝ) = |(s - 1).re| := by
          rw [hre]
          norm_num
      _ ≤ ‖s - 1‖ := Complex.abs_re_le_norm (s - 1)
  have hL := norm_LFunction_three_halves_ge (1 : DirichletCharacter ℂ N) t
  exact (by norm_num : (1 / 6 : ℝ) = (1 / 2 : ℝ) * (1 / 3 : ℝ)) ▸
    mul_le_mul hsub hL (by norm_num) (by norm_num)

end PolyaVinogradovAbelSummation

/-! ### Non-vacuity check -/

private example :
    let χ₄ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
    ‖LFunction χ₄ ((1 / 2 : ℝ) + (3 : ℂ) * I)‖ ≤
      18 * (Real.sqrt 4 * (|(3 : ℝ)| + 2)) ^ max (1 - (1 / 2 : ℝ)) 0 *
        Real.log (4 * (|(3 : ℝ)| + 2)) ∧
    (1 / 3 : ℝ) ≤ ‖LFunction χ₄ ((3 / 2 : ℝ) + (3 : ℂ) * I)‖ := by
  intro χ₄
  have hχ₄ : χ₄ ≠ 1 := by
    intro h
    have h3 : χ₄ (3 : ZMod 4) = 1 := by
      rw [h]
      exact MulChar.one_apply (by decide : IsUnit (3 : ZMod 4))
    have hval : χ₄ (3 : ZMod 4) = -1 := by
      dsimp [χ₄]
      rw [MulChar.ringHomComp_apply]
      norm_num [show ZMod.χ₄ (3 : ZMod 4) = -1 by decide]
    rw [h3] at hval
    norm_num at hval
  have hre : ((1 / 2 : ℝ) + (3 : ℂ) * I).re = 1 / 2 := by simp
  have him : ((1 / 2 : ℝ) + (3 : ℂ) * I).im = 3 := by simp
  refine ⟨?_, norm_LFunction_three_halves_ge χ₄ 3⟩
  have hlo : (1 / 4 : ℝ) ≤ ((1 / 2 : ℝ) + (3 : ℂ) * I).re := by
    rw [hre]
    norm_num
  have hhi : ((1 / 2 : ℝ) + (3 : ℂ) * I).re ≤ 5 / 2 := by
    rw [hre]
    norm_num
  simpa only [hre, him, Nat.cast_ofNat] using norm_LFunction_le_strip hχ₄
    (s := (1 / 2 : ℝ) + (3 : ℂ) * I) hlo hhi

end Cslib.ForMathlib.NumberTheory.DirichletL
