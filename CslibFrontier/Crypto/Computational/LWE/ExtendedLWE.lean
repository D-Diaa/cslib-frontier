/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.ExtendedLWE.Defs
public import CslibFrontier.Crypto.Computational.LWE.ExtendedLWE.FirstErrorless
public import CslibFrontier.Crypto.Computational.LWE.ExtendedLWE.QualityAndPeikert

import CslibFrontier.Crypto.Computational.LWE.ExtendedLWE.RealReduction
import CslibFrontier.Crypto.Computational.LWE.ExtendedLWE.UnifReduction
import CslibFrontier.Foundations.MeasureTheory.Measure.TotalVariation.Integral
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Extended LWE Reductions ([BrakerskiLangloisPeikertRegevStehle2013], Section 4.2)

This file formalizes Extended LWE (`extLWE`, [BrakerskiLangloisPeikertRegevStehle2013],
Definition 4.4) and the two core reductions of Section 4.2:

1. **Definition 4.4 (`extLWE`)**: imported from `ExtendedLWE.Defs`.
2. **Lemma 4.7 (`firstErrorlessToExtLWE`)**: reduction from first-is-errorless LWE
   (`firstErrorlessRealVec` / `firstErrorlessUnifVec` with continuous Gaussian noise
   `torusGaussian α`) to `extLWE` (`discreteGaussian (gridLattice m q) t 0` with
   `t = √((ξ * α)^2 + s_p^2)`), given a quality-`ξ` unimodular basis `U` (`IsQualityBasis z ξ U`).
   Both real and uniform distributions match within total variation `4 * ε` (so the half-L1
   statistical advantage loss per side is at most `2 * ε`, summing to at most
   `4 * ε ≤ 9 * ε / 2 ≤ 33 * ε / 2`), covering fixed-`z` and two-stage adaptive adversaries,
   together with the log-threshold corollary (`firstErrorlessToExtLWE_of_log_le`) and binary-`z`
   specialization (`firstErrorlessToExtLWE_binary`).
3. **Lemma 4.8 (`extLWEHyb`)**: multi-secret hybrid (`t = 1 → t ≥ 1`) over any secret distribution
   `s_dist : PMF (Fin n → ZMod q)`, for both fixed-`z` and two-stage adaptive adversaries.

## References

* [BrakerskiLangloisPeikertRegevStehle2013], Section 4.2, Definition 4.4, Lemma 4.7, Lemma 4.8.
-/

open scoped BigOperators
open ProbabilityTheory MeasureTheory
open Cslib.Crypto.LWE.ModulusSwitch
open Cslib.Crypto.SIS.MR07

namespace Cslib.Crypto.LWE.ExtendedLWE

public section
/-- Pullback distinguisher on `FirstErrorless` induced by applying `extLWERedKernel` before `D`. -/
noncomputable def extLWEReduceDist {m n : ℕ} (q : ℕ) (z : Fin m → ℤ) (ξ α : ℝ) {s_p : ℝ}
    (U : Matrix (Fin m) (Fin m) ℤ) (hs_p : 0 < s_p)
    (D : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ → ℝ)
    (x_fe : Fin m → (Fin n → ZMod q) × UnitAddCircle) : ℝ :=
  ∫ y, D y ∂extLWERedKernel q z (ξ := ξ) (α := α) U hs_p x_fe

lemma measurable_extLWEReduceDist {m n : ℕ} (q : ℕ) [NeZero q] (z : Fin m → ℤ) (ξ α : ℝ)
    {s_p : ℝ} (U : Matrix (Fin m) (Fin m) ℤ) (hs_p : 0 < s_p)
    {D : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ → ℝ}
    (hD_bd : ∀ y, D y ∈ Set.Icc 0 1) :
    Measurable (extLWEReduceDist (n := n) q z ξ α U hs_p D) := by
  have heq : extLWEReduceDist (n := n) q z ξ α U hs_p D =
      fun x_fe => (∑' y : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ,
        ENNReal.ofReal (D y) *
          extLWERedKernel q z (ξ := ξ) (α := α) U hs_p x_fe {y}).toReal := by
    ext x_fe
    rw [extLWEReduceDist, integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun y => (hD_bd y).1)
      (Measurable.aestronglyMeasurable (measurable_of_countable _)), lintegral_countable']
  rw [heq]
  have hm_tsum : Measurable fun x_fe =>
      ∑' y : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ,
        ENNReal.ofReal (D y) * extLWERedKernel q z (ξ := ξ) (α := α) U hs_p x_fe {y} := by
    have hsum : ∀ x_fe, (∑' y, ENNReal.ofReal (D y) *
        extLWERedKernel q z (ξ := ξ) (α := α) U hs_p x_fe {y}) =
        ⨆ T : Finset _, ∑ y ∈ T, ENNReal.ofReal (D y) *
          extLWERedKernel q z (ξ := ξ) (α := α) U hs_p x_fe {y} := fun _ =>
      tsum_eq_iSup_sum
    simp_rw [hsum]
    refine Measurable.iSup fun T => Finset.measurable_sum T fun y _ => ?_
    exact measurable_const.mul ((Measure.measurable_coe (measurableSet_singleton y)).comp
      (measurable_extLWERedKernel q z U hs_p))
  exact hm_tsum.ennreal_toReal

lemma extLWEReduceDist_mem_Icc {m n : ℕ} (q : ℕ) [NeZero q] (z : Fin m → ℤ) (ξ α : ℝ)
    {s_p : ℝ} (U : Matrix (Fin m) (Fin m) ℤ) (hs_p : 0 < s_p)
    {D : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ → ℝ}
    (hD_bd : ∀ y, D y ∈ Set.Icc 0 1) (x_fe : Fin m → (Fin n → ZMod q) × UnitAddCircle) :
    extLWEReduceDist q z ξ α U hs_p D x_fe ∈ Set.Icc 0 1 := by
  unfold extLWEReduceDist
  refine ⟨integral_nonneg fun y => (hD_bd y).1, ?_⟩
  have hle : ∫ y, D y ∂extLWERedKernel q z (ξ := ξ) (α := α) U hs_p x_fe ≤
      ∫ _ : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ, (1 : ℝ)
        ∂extLWERedKernel q z (ξ := ξ) (α := α) U hs_p x_fe :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => (hD_bd y).1)
      (integrable_const 1) (Filter.Eventually.of_forall fun y => (hD_bd y).2)
  simpa using hle


/-! ## Section 5: Lemma 4.7 (`firstErrorlessToExtLWE`) and Lemma 4.8 (`extLWEHyb`) -/

private lemma integral_bind_extLWERedKernel {n m q : ℕ} [NeZero q]
    (z : Fin m → ℤ) {ξ α s_p : ℝ} (U : Matrix (Fin m) (Fin m) ℤ) (hs_p : 0 < s_p)
    (ρ : Measure (Fin m → (Fin n → ZMod q) × UnitAddCircle)) [IsProbabilityMeasure ρ]
    {D : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ → ℝ}
    (hD_bd : ∀ y, D y ∈ Set.Icc 0 1) :
    ∫ y, D y ∂((extLWERedKernel q z (ξ := ξ) (α := α) U hs_p) ∘ₘ ρ) =
      ∫ x, extLWEReduceDist q z ξ α U hs_p D x ∂ρ := by
  have hD_meas : Measurable D := measurable_of_countable D
  have hmeas_int : Measurable fun x => extLWEReduceDist q z ξ α U hs_p D x :=
    measurable_extLWEReduceDist q z ξ α U hs_p hD_bd
  have hLHS : ∫ y, D y ∂((extLWERedKernel q z (ξ := ξ) (α := α) U hs_p) ∘ₘ ρ) =
      (∫⁻ y, ENNReal.ofReal (D y)
        ∂((extLWERedKernel q z (ξ := ξ) (α := α) U hs_p) ∘ₘ ρ)).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun y => (hD_bd y).1)
      hD_meas.aestronglyMeasurable
  have hD_int (x : Fin m → (Fin n → ZMod q) × UnitAddCircle) :
      Integrable D (extLWERedKernel q z (ξ := ξ) (α := α) U hs_p x) := by
    refine Integrable.of_bound hD_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hD_bd y).1]; exact (hD_bd y).2
  have hRHS_int : Integrable (fun x => extLWEReduceDist q z ξ α U hs_p D x) ρ :=
    Integrable.of_bound hmeas_int.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
      have hx := extLWEReduceDist_mem_Icc q z ξ α U hs_p hD_bd x
      rw [Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2)
  have hmD : Measurable fun y => ENNReal.ofReal (D y) := ENNReal.measurable_ofReal.comp hD_meas
  rw [hLHS, Measure.lintegral_bind (measurable_extLWERedKernel q z U hs_p).aemeasurable
    hmD.aemeasurable]
  have hcongr :
      (∫⁻ x, ∫⁻ y, ENNReal.ofReal (D y) ∂extLWERedKernel q z (ξ := ξ) (α := α) U hs_p x ∂ρ) =
        ∫⁻ x, ENNReal.ofReal (extLWEReduceDist q z ξ α U hs_p D x) ∂ρ := by
    refine lintegral_congr fun x => ?_
    exact (ofReal_integral_eq_lintegral_ofReal (hD_int x)
      (Filter.Eventually.of_forall fun y => (hD_bd y).1)).symm
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hRHS_int
      (Filter.Eventually.of_forall fun x =>
        (extLWEReduceDist_mem_Icc q z ξ α U hs_p hD_bd x).1),
    ENNReal.toReal_ofReal (integral_nonneg fun x =>
      (extLWEReduceDist_mem_Icc q z ξ α U hs_p hD_bd x).1)]

/-- **Lemma 4.7 (Fixed secret & fixed `z`, [BrakerskiLangloisPeikertRegevStehle2013],
p. 13–14)**: reduction from first-is-errorless LWE with noise `torusGaussian α` to `extLWE` with
discrete Gaussian error `discreteGaussian (gridLattice m q) t 0` where
`t = √((ξ * α) ^ 2 + s_p ^ 2)`.
Both real and uniform distributions are within `4 * ε` in full-L1 `tvDist` (`≤ 2 * ε` statistical
loss per side), so the advantage loss is at most `4 * ε ≤ 9 * ε / 2 ≤ 33 * ε / 2`. -/
theorem firstErrorlessToExtLWE {n m q : ℕ} [NeZero q] [NeZero m] (s : Fin n → ZMod q)
    {z : Fin m → ℤ} {ξ α s_p ε : ℝ} (hξ : 0 < ξ) (hα : 0 < α) (hs_p : 0 < s_p)
    (hε : 0 < ε) (hεhalf : ε ≤ 1 / 2)
    (hη_s : ZLattice.smoothingParameter (gridLattice m q) ε ≤ s_p)
    (hη_α : 1 < m → ZLattice.smoothingParameter (gridLattice (m - 1) q) ε ≤ α)
    (U : Matrix (Fin m) (Fin m) ℤ) (hU : IsQualityBasis z ξ U)
    {D : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ → ℝ}
    (hD_bd : ∀ y, D y ∈ Set.Icc 0 1) :
    let t := √((ξ * α) ^ 2 + s_p ^ 2)
    have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
    |∫ y, D y ∂extLWERealSample m q s ht z - ∫ y, D y ∂extLWEUnifSample n m q ht z| ≤
      |∫ x, extLWEReduceDist q z ξ α U hs_p D x
          ∂firstErrorlessRealVec m q s (torusGaussian α) -
        ∫ x, extLWEReduceDist q z ξ α U hs_p D x
          ∂firstErrorlessUnifVec n m q| + 4 * ε := by
  intro t ht
  have hD_meas : Measurable D := measurable_of_countable D
  let μ_r := (extLWERedKernel q z (ξ := ξ) (α := α) U hs_p) ∘ₘ
    (firstErrorlessRealVec m q s (torusGaussian α))
  let μ_u := (extLWERedKernel q z (ξ := ξ) (α := α) U hs_p) ∘ₘ (firstErrorlessUnifVec n m q)
  have _ : IsProbabilityMeasure μ_r := by
    refine ⟨?_⟩
    rw [Measure.bind_apply MeasurableSet.univ (measurable_extLWERedKernel q z U hs_p).aemeasurable]
    simp
  have _ : IsProbabilityMeasure μ_u := by
    refine ⟨?_⟩
    rw [Measure.bind_apply MeasurableSet.univ (measurable_extLWERedKernel q z U hs_p).aemeasurable]
    simp
  have h1 : |∫ y, D y ∂extLWERealSample m q s ht z - ∫ y, D y ∂μ_r| ≤ 2 * ε := by
    have htv := tvDist_extLWERedKernel_real_le s hξ hα hs_p hε hεhalf hη_s U hU
    dsimp only at htv
    rw [MeasureTheory.tvDist_comm] at htv
    have hbd := Cslib.ForMathlib.MeasureTheory.abs_integral_sub_le_tvDist_div_two
      (extLWERealSample m q s ht z) μ_r hD_meas hD_bd
    linarith
  have h2 : |∫ y, D y ∂μ_u - ∫ y, D y ∂extLWEUnifSample n m q ht z| ≤ 2 * ε := by
    have htv := tvDist_extLWERedKernel_unif_le (n := n) hξ hα hs_p hε hεhalf hη_s hη_α U hU
    have hbd := Cslib.ForMathlib.MeasureTheory.abs_integral_sub_le_tvDist_div_two
      μ_u (extLWEUnifSample n m q ht z) hD_meas hD_bd
    linarith
  rw [← integral_bind_extLWERedKernel z U hs_p (firstErrorlessRealVec m q s (torusGaussian α))
      hD_bd,
    ← integral_bind_extLWERedKernel z U hs_p (firstErrorlessUnifVec n m q) hD_bd]
  linarith [abs_sub_le (∫ y, D y ∂extLWERealSample m q s ht z) (∫ y, D y ∂μ_r)
    (∫ y, D y ∂extLWEUnifSample n m q ht z),
    abs_sub_le (∫ y, D y ∂μ_r) (∫ y, D y ∂μ_u) (∫ y, D y ∂extLWEUnifSample n m q ht z)]

private lemma pmf_bind_fintype_integral {α Ω : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace Ω] (p : PMF α) (κ : α → Measure Ω)
    (hκ : ∀ a, IsProbabilityMeasure (κ a)) (hmκ : Measurable κ) {D : Ω → ℝ}
    (hD_meas : Measurable D) (hD_bd : ∀ y, D y ∈ Set.Icc 0 1) :
    ∫ y, D y ∂(κ ∘ₘ p.toMeasure) = ∑ a : α, (p a).toReal * ∫ y, D y ∂κ a := by
  have _ := hκ
  have _ : IsProbabilityMeasure (κ ∘ₘ p.toMeasure) := ⟨by
    rw [Measure.bind_apply MeasurableSet.univ hmκ.aemeasurable]
    simp [fun a => (hκ a).measure_univ]⟩
  have hLHS : ∫ y, D y ∂(κ ∘ₘ p.toMeasure) =
      (∫⁻ y, ENNReal.ofReal (D y) ∂(κ ∘ₘ p.toMeasure)).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun y => (hD_bd y).1)
      hD_meas.aestronglyMeasurable
  have hmD : Measurable fun y => ENNReal.ofReal (D y) := ENNReal.measurable_ofReal.comp hD_meas
  have hD_int (a : α) : Integrable D (κ a) := by
    refine Integrable.of_bound hD_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hD_bd y).1]; exact (hD_bd y).2)
  rw [hLHS, Measure.lintegral_bind hmκ.aemeasurable hmD.aemeasurable, lintegral_fintype]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  have hcongr (a : α) :
      (∫⁻ y, ENNReal.ofReal (D y) ∂κ a) * p a =
        ENNReal.ofReal ((p a).toReal * ∫ y, D y ∂κ a) := by
    conv_lhs =>
      rw [← ofReal_integral_eq_lintegral_ofReal (hD_int a)
          (Filter.Eventually.of_forall fun y => (hD_bd y).1),
        mul_comm,
        ← ENNReal.ofReal_toReal
          (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one p a)),
        ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  simp_rw [hcongr]
  rw [← ENNReal.ofReal_sum_of_nonneg fun a _ =>
      mul_nonneg ENNReal.toReal_nonneg (integral_nonneg fun y => (hD_bd y).1),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun a _ =>
      mul_nonneg ENNReal.toReal_nonneg (integral_nonneg fun y => (hD_bd y).1))]

private lemma firstErrorlessToExtLWE_kernel_bounds {n m q : ℕ} [NeZero q] [NeZero m]
    (s_dist : PMF (Fin n → ZMod q)) {z : Fin m → ℤ} {ξ α s_p ε : ℝ} (hξ : 0 < ξ) (hα : 0 < α)
    (hs_p : 0 < s_p) (hε : 0 < ε) (hεhalf : ε ≤ 1 / 2)
    (hη_s : ZLattice.smoothingParameter (gridLattice m q) ε ≤ s_p)
    (hη_α : 1 < m → ZLattice.smoothingParameter (gridLattice (m - 1) q) ε ≤ α)
    (U : Matrix (Fin m) (Fin m) ℤ) (hU : IsQualityBasis z ξ U)
    {D : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ → ℝ}
    (hD_bd : ∀ y, D y ∈ Set.Icc 0 1) :
    let t := √((ξ * α) ^ 2 + s_p ^ 2)
    have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
    let μ_fe_real := (fun s => firstErrorlessRealVec m q s (torusGaussian α)) ∘ₘ s_dist.toMeasure
    let B := extLWEReduceDist (n := n) q z ξ α U hs_p D
    |∫ y, D y ∂extLWERealAvg m q s_dist ht z - ∫ x, B x ∂μ_fe_real| ≤ 2 * ε ∧
    |∫ y, D y ∂extLWEUnifSample n m q ht z -
        ∫ x, B x ∂firstErrorlessUnifVec n m q| ≤ 2 * ε := by
  intro t ht μ_fe_real B
  have hD_meas : Measurable D := measurable_of_countable D
  let μ_r_avg := (extLWERedKernel q z (ξ := ξ) (α := α) U hs_p) ∘ₘ μ_fe_real
  let μ_u := (extLWERedKernel q z (ξ := ξ) (α := α) U hs_p) ∘ₘ (firstErrorlessUnifVec n m q)
  let κ₁ : (Fin n → ZMod q) → Measure ((Fin m → (Fin n → ZMod q) × ZMod q) × ℤ) :=
    fun s => (extLWERedKernel q z (ξ := ξ) (α := α) U hs_p) ∘ₘ
      (firstErrorlessRealVec m q s (torusGaussian α))
  let κ₂ : (Fin n → ZMod q) → Measure ((Fin m → (Fin n → ZMod q) × ZMod q) × ℤ) :=
    fun s => extLWERealSample m q s ht z
  have _ : IsProbabilityMeasure μ_fe_real := ⟨by
    rw [Measure.bind_apply MeasurableSet.univ (measurable_of_countable _).aemeasurable]; simp⟩
  have _ : IsProbabilityMeasure μ_u := ⟨by
    rw [Measure.bind_apply MeasurableSet.univ (measurable_extLWERedKernel q z U hs_p).aemeasurable]
    simp⟩
  have h1 : |∫ y, D y ∂extLWERealAvg m q s_dist ht z - ∫ y, D y ∂μ_r_avg| ≤ 2 * ε := by
    have hcomp : μ_r_avg = κ₁ ∘ₘ s_dist.toMeasure := Measure.bind_bind
      (measurable_of_countable _).aemeasurable (measurable_extLWERedKernel q z U hs_p).aemeasurable
    have _ : ∀ s, IsProbabilityMeasure (κ₁ s) := fun s => ⟨by
      rw [Measure.bind_apply MeasurableSet.univ
        (measurable_extLWERedKernel q z U hs_p).aemeasurable]
      simp⟩
    rw [hcomp, show extLWERealAvg m q s_dist ht z = κ₂ ∘ₘ s_dist.toMeasure from rfl,
      pmf_bind_fintype_integral s_dist κ₂ (fun _ => inferInstance)
        (measurable_of_countable _) hD_meas hD_bd,
      pmf_bind_fintype_integral s_dist κ₁ inferInstance
        (measurable_of_countable _) hD_meas hD_bd,
      ← Finset.sum_sub_distrib]
    have hs_bd (s : Fin n → ZMod q) : |∫ y, D y ∂κ₂ s - ∫ y, D y ∂κ₁ s| ≤ 2 * ε := by
      have htv := tvDist_extLWERedKernel_real_le s hξ hα hs_p hε hεhalf hη_s U hU
      dsimp only at htv
      rw [MeasureTheory.tvDist_comm] at htv
      linarith [Cslib.ForMathlib.MeasureTheory.abs_integral_sub_le_tvDist_div_two
        (κ₂ s) (κ₁ s) hD_meas hD_bd]
    have hsum_w : ∑ s : Fin n → ZMod q, (s_dist s).toReal = 1 := by
      have hcoe := s_dist.tsum_coe
      rw [tsum_fintype] at hcoe
      ennreal_to_real using hcoe
    calc |∑ s : Fin n → ZMod q,
          ((s_dist s).toReal * ∫ y, D y ∂κ₂ s - (s_dist s).toReal * ∫ y, D y ∂κ₁ s)|
        ≤ ∑ s : Fin n → ZMod q,
            |(s_dist s).toReal * ∫ y, D y ∂κ₂ s - (s_dist s).toReal * ∫ y, D y ∂κ₁ s| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s : Fin n → ZMod q, (s_dist s).toReal * |∫ y, D y ∂κ₂ s - ∫ y, D y ∂κ₁ s| :=
          Finset.sum_congr rfl fun s _ => by
            rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      _ ≤ ∑ s : Fin n → ZMod q, (s_dist s).toReal * (2 * ε) :=
          Finset.sum_le_sum fun s _ =>
            mul_le_mul_of_nonneg_left (hs_bd s) ENNReal.toReal_nonneg
      _ = 2 * ε := by rw [← Finset.sum_mul, hsum_w, one_mul]
  have h2 : |∫ y, D y ∂μ_u - ∫ y, D y ∂extLWEUnifSample n m q ht z| ≤ 2 * ε := by
    have htv_u := tvDist_extLWERedKernel_unif_le (n := n) hξ hα hs_p hε hεhalf hη_s hη_α U hU
    linarith [Cslib.ForMathlib.MeasureTheory.abs_integral_sub_le_tvDist_div_two
      μ_u (extLWEUnifSample n m q ht z) hD_meas hD_bd]
  rw [integral_bind_extLWERedKernel z U hs_p μ_fe_real hD_bd] at h1
  rw [integral_bind_extLWERedKernel z U hs_p (firstErrorlessUnifVec n m q) hD_bd] at h2
  exact ⟨h1, abs_sub_comm (∫ x, B x ∂firstErrorlessUnifVec n m q) _ ▸ h2⟩

private lemma firstErrorlessToExtLWE_avg_witness {n m q : ℕ} [NeZero q] [NeZero m]
    (s_dist : PMF (Fin n → ZMod q)) {z : Fin m → ℤ} {ξ α s_p ε : ℝ} (hξ : 0 < ξ) (hα : 0 < α)
    (hs_p : 0 < s_p) (hε : 0 < ε) (hεhalf : ε ≤ 1 / 2)
    (hη_s : ZLattice.smoothingParameter (gridLattice m q) ε ≤ s_p)
    (hη_α : 1 < m → ZLattice.smoothingParameter (gridLattice (m - 1) q) ε ≤ α)
    (U : Matrix (Fin m) (Fin m) ℤ) (hU : IsQualityBasis z ξ U)
    {D : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ → ℝ}
    (hD_bd : ∀ y, D y ∈ Set.Icc 0 1) :
    let t := √((ξ * α) ^ 2 + s_p ^ 2)
    have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
    let B := extLWEReduceDist (n := n) q z ξ α U hs_p D
    extLWEAdvantage m q s_dist ht z D ≤
      |∫ x, B x ∂((fun s => firstErrorlessRealVec m q s (torusGaussian α)) ∘ₘ s_dist.toMeasure) -
        ∫ x, B x ∂firstErrorlessUnifVec n m q| + 4 * ε := by
  intro t ht B
  obtain ⟨h1, h2⟩ := firstErrorlessToExtLWE_kernel_bounds s_dist hξ hα hs_p hε hεhalf hη_s hη_α U
    hU hD_bd
  rw [extLWEAdvantage]
  let μ_fe_real :=
    (fun s => firstErrorlessRealVec m q s (torusGaussian α)) ∘ₘ s_dist.toMeasure
  have h2' : |∫ x, B x ∂firstErrorlessUnifVec n m q -
      ∫ y, D y ∂extLWEUnifSample n m q ht z| ≤ 2 * ε := by
    rw [abs_sub_comm]; exact h2
  calc |∫ y, D y ∂extLWERealAvg m q s_dist ht z - ∫ y, D y ∂extLWEUnifSample n m q ht z|
      ≤ |∫ y, D y ∂extLWERealAvg m q s_dist ht z - ∫ x, B x ∂μ_fe_real| +
          |∫ x, B x ∂μ_fe_real - ∫ y, D y ∂extLWEUnifSample n m q ht z| := abs_sub_le _ _ _
    _ ≤ 2 * ε + (|∫ x, B x ∂μ_fe_real - ∫ x, B x ∂firstErrorlessUnifVec n m q| +
          |∫ x, B x ∂firstErrorlessUnifVec n m q - ∫ y, D y ∂extLWEUnifSample n m q ht z|) :=
          add_le_add h1 (abs_sub_le _ _ _)
    _ ≤ 2 * ε + (|∫ x, B x ∂μ_fe_real - ∫ x, B x ∂firstErrorlessUnifVec n m q| + 2 * ε) :=
          add_le_add le_rfl (add_le_add le_rfl h2')
    _ = |∫ x, B x ∂μ_fe_real - ∫ x, B x ∂firstErrorlessUnifVec n m q| + 4 * ε := by ring

/-- **Lemma 4.7 (Averaged over arbitrary `s_dist`, [BrakerskiLangloisPeikertRegevStehle2013],
p. 13–14)**: for any secret distribution `s_dist : PMF (Fin n → ZMod q)` and
`HasBasisQuality z ξ`, `extLWEAdvantage` is bounded by the averaged `FirstErrorless`
distinguishing advantage plus `4 * ε ≤ 9 * ε / 2`. -/
theorem firstErrorlessToExtLWE_avg {n m q : ℕ} [NeZero q] [NeZero m]
    (s_dist : PMF (Fin n → ZMod q)) {z : Fin m → ℤ} {ξ α s_p ε : ℝ} (hξ : 0 < ξ) (hα : 0 < α)
    (hs_p : 0 < s_p) (hε : 0 < ε) (hεhalf : ε ≤ 1 / 2)
    (hη_s : ZLattice.smoothingParameter (gridLattice m q) ε ≤ s_p)
    (hη_α : 1 < m → ZLattice.smoothingParameter (gridLattice (m - 1) q) ε ≤ α)
    (hz : HasBasisQuality z ξ)
    {D : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ → ℝ}
    (hD_bd : ∀ y, D y ∈ Set.Icc 0 1) :
    let t := √((ξ * α) ^ 2 + s_p ^ 2)
    have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
    ∃ B : (Fin m → (Fin n → ZMod q) × UnitAddCircle) → ℝ,
      Measurable B ∧ (∀ x, B x ∈ Set.Icc 0 1) ∧
      extLWEAdvantage m q s_dist ht z D ≤
        |∫ x, B x ∂((fun s => firstErrorlessRealVec m q s (torusGaussian α)) ∘ₘ s_dist.toMeasure) -
          ∫ x, B x ∂firstErrorlessUnifVec n m q| + 4 * ε := by
  classical
  obtain ⟨U, hU⟩ := hz
  exact ⟨extLWEReduceDist (n := n) q z ξ α U hs_p D,
    measurable_extLWEReduceDist q z ξ α U hs_p hD_bd,
    extLWEReduceDist_mem_Icc q z ξ α U hs_p hD_bd,
    firstErrorlessToExtLWE_avg_witness s_dist hξ hα hs_p hε hεhalf hη_s hη_α U hU hD_bd⟩

private lemma measurable_eval_countable {Γ α β : Type*} [MeasurableSpace Γ]
    [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (stage2 : Γ → β → ℝ) (h2_meas : Measurable (Function.uncurry stage2))
    (h2_bd : ∀ γ y, stage2 γ y ∈ Set.Icc 0 1)
    (ρ_of : α → Measure β) (hρ : ∀ a, IsProbabilityMeasure (ρ_of a)) :
    Measurable fun p : α × Γ => ∫ y, stage2 p.snd y ∂ρ_of p.fst := by
  have heq : (fun p : α × Γ => ∫ y, stage2 p.snd y ∂ρ_of p.fst) =
      fun p => (∑' y : β, ENNReal.ofReal (stage2 p.snd y) * ρ_of p.fst {y}).toReal := by
    ext p
    have _ := hρ p.fst
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun y => (h2_bd p.snd y).1)
      (measurable_of_countable _).aestronglyMeasurable, lintegral_countable']
  rw [heq]
  refine Measurable.ennreal_toReal ?_
  have hsup (p : α × Γ) : (∑' y : β, ENNReal.ofReal (stage2 p.snd y) * ρ_of p.fst {y}) =
      ⨆ T : Finset β, ∑ y ∈ T, ENNReal.ofReal (stage2 p.snd y) * ρ_of p.fst {y} :=
    tsum_eq_iSup_sum
  simp_rw [hsup]
  refine Measurable.iSup fun T => Finset.measurable_sum T fun y _ => ?_
  exact (ENNReal.measurable_ofReal.comp
    ((h2_meas.comp (measurable_id.prodMk measurable_const)).comp measurable_snd)).mul
    ((measurable_of_countable fun a => ρ_of a {y}).comp measurable_fst)

private lemma measurable_prod_countable_fst {α β γ : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSpace γ]
    (f : α → β → γ) (hf : ∀ a, Measurable (f a)) :
    Measurable fun p : α × β => f p.fst p.snd := by
  intro S hS
  rw [show (fun p : α × β => f p.fst p.snd) ⁻¹' S = ⋃ a : α, {a} ×ˢ (f a ⁻¹' S) from by
    ext ⟨a, b⟩; simp]
  exact MeasurableSet.iUnion fun a => (measurableSet_singleton a).prod (hf a hS)

/-- **Lemma 4.7 (Two-stage adaptive `z`, [BrakerskiLangloisPeikertRegevStehle2013],
pp. 15–16)**: if stage 1 outputs `(z, st)` satisfying `HasBasisQuality z ξ` almost surely,
the adaptive distinguishing advantage reduces to first-is-errorless LWE via a single `[0, 1]`-valued
distinguisher `B` with statistical advantage loss at most `4 * ε ≤ 9 * ε / 2 ≤ 33 * ε / 2`. -/
theorem firstErrorlessToExtLWE_adaptive {n m q : ℕ} [NeZero q] [NeZero m] {Γ : Type*}
    [MeasurableSpace Γ] (s_dist : PMF (Fin n → ZMod q)) {ξ α s_p ε : ℝ} (hξ : 0 < ξ)
    (hα : 0 < α) (hs_p : 0 < s_p) (hε : 0 < ε) (hεhalf : ε ≤ 1 / 2)
    (hη_s : ZLattice.smoothingParameter (gridLattice m q) ε ≤ s_p)
    (hη_α : 1 < m → ZLattice.smoothingParameter (gridLattice (m - 1) q) ε ≤ α)
    (stage1 : Measure ((Fin m → ℤ) × Γ)) [IsProbabilityMeasure stage1]
    (hqual : ∀ᵐ p ∂stage1, HasBasisQuality p.fst ξ)
    (stage2 : Γ → (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ → ℝ)
    (h2_meas : Measurable (Function.uncurry stage2))
    (h2_bd : ∀ γ y, stage2 γ y ∈ Set.Icc 0 1) :
    let t := √((ξ * α) ^ 2 + s_p ^ 2)
    have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
    ∃ B : (Fin m → (Fin n → ZMod q) × UnitAddCircle) → ℝ,
      Measurable B ∧ (∀ x, B x ∈ Set.Icc 0 1) ∧
      extLWEAdaptiveAdvantage s_dist ht stage1 stage2 ≤
        |∫ x, B x ∂((fun s => firstErrorlessRealVec m q s (torusGaussian α)) ∘ₘ
            s_dist.toMeasure) -
          ∫ x, B x ∂firstErrorlessUnifVec n m q| + 4 * ε := by
  classical
  have ht : 0 < √((ξ * α) ^ 2 + s_p ^ 2) := Real.sqrt_pos.mpr (by positivity)
  let K_of (z : Fin m → ℤ) : (Fin m → (Fin n → ZMod q) × UnitAddCircle) →
      Measure ((Fin m → (Fin n → ZMod q) × ZMod q) × ℤ) :=
    if h : HasBasisQuality z ξ then extLWERedKernel q z (ξ := ξ) (α := α) (Classical.choose h) hs_p
    else fun _ => 0
  let B_pos (p : (Fin m → ℤ) × Γ) (x : Fin m → (Fin n → ZMod q) × UnitAddCircle) : ℝ :=
    if h : HasBasisQuality p.fst ξ then
      extLWEReduceDist q p.fst ξ α (Classical.choose h) hs_p (stage2 p.snd) x else 0
  let B_avg (x : Fin m → (Fin n → ZMod q) × UnitAddCircle) : ℝ := ∫ p, B_pos p x ∂stage1
  have hm_joint : Measurable (Function.uncurry B_pos) := by
    rw [show Function.uncurry B_pos = fun q => (⨆ T : Finset _, ∑ y ∈ T,
        ENNReal.ofReal (stage2 q.fst.snd y) * K_of q.fst.fst q.snd {y}).toReal from
      funext fun ⟨p, x⟩ => by
        rw [← tsum_eq_iSup_sum]
        dsimp only [Function.uncurry]
        by_cases h : HasBasisQuality p.fst ξ
        · simp only [B_pos, K_of, h, ↓reduceDIte, extLWEReduceDist]
          rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun y => (h2_bd p.snd y).1)
            (measurable_of_countable _).aestronglyMeasurable, lintegral_countable']
        · simp [B_pos, K_of, h]]
    refine Measurable.ennreal_toReal (Measurable.iSup fun T => Finset.measurable_sum T fun y _ =>
      (ENNReal.measurable_ofReal.comp ((h2_meas.comp (measurable_id.prodMk measurable_const)).comp
        (measurable_snd.comp measurable_fst))).mul
        ((measurable_prod_countable_fst (fun z x => K_of z x {y}) fun z => by
          by_cases h : HasBasisQuality z ξ
          · simp only [K_of, h, ↓reduceDIte]
            exact (Measure.measurable_coe (measurableSet_singleton y)).comp
              (measurable_extLWERedKernel q z _ hs_p)
          · simp only [K_of, h, ↓reduceDIte]
            exact measurable_const).comp
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
  have hB_pos_bd (p x) : B_pos p x ∈ Set.Icc 0 1 := by
    by_cases h : HasBasisQuality p.fst ξ
    · simpa [B_pos, h] using extLWEReduceDist_mem_Icc q p.fst ξ α _ hs_p (h2_bd p.snd) x
    · simp [B_pos, h]
  have hB_avg_bd (x) : B_avg x ∈ Set.Icc 0 1 := ⟨integral_nonneg fun p => (hB_pos_bd p x).1,
    (integral_mono_of_nonneg (.of_forall fun p => (hB_pos_bd p x).1) (integrable_const 1)
      (.of_forall fun p => (hB_pos_bd p x).2)).trans_eq (by simp)⟩
  refine ⟨B_avg, hm_joint.stronglyMeasurable.integral_prod_left.measurable, hB_avg_bd, ?_⟩
  have hprob_bind {β : Type} [MeasurableSpace β] (κ : (Fin n → ZMod q) → Measure β)
      [∀ s, IsProbabilityMeasure (κ s)] : IsProbabilityMeasure (κ ∘ₘ s_dist.toMeasure) :=
    ⟨by simp [Measure.bind_apply MeasurableSet.univ (measurable_of_countable _).aemeasurable]⟩
  let μ_fe_real := (fun s => firstErrorlessRealVec m q s (torusGaussian α)) ∘ₘ s_dist.toMeasure
  have _ : IsProbabilityMeasure μ_fe_real := hprob_bind _
  let f1 (p : (Fin m → ℤ) × Γ) : ℝ := ∫ y, stage2 p.snd y ∂extLWERealAvg m q s_dist ht p.fst
  let f2 (p : (Fin m → ℤ) × Γ) : ℝ := ∫ y, stage2 p.snd y ∂extLWEUnifSample n m q ht p.fst
  let g1 (p : (Fin m → ℤ) × Γ) : ℝ := ∫ x, B_pos p x ∂μ_fe_real
  let g2 (p : (Fin m → ℤ) × Γ) : ℝ := ∫ x, B_pos p x ∂firstErrorlessUnifVec n m q
  have h_int_bd {γ : Type} [MeasurableSpace γ] (ρ : Measure γ) [IsProbabilityMeasure ρ]
      (φ : γ → ℝ) (hφ : ∀ y, φ y ∈ Set.Icc 0 1) : ‖∫ y, φ y ∂ρ‖ ≤ 1 :=
    (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
      (.of_forall fun _ => norm_nonneg _) (integrable_const 1) (.of_forall fun y => by
        simpa [Real.norm_eq_abs, abs_of_nonneg (hφ y).1] using (hφ y).2)).trans_eq (by simp))
  have hf_int (κ : (Fin m → ℤ) → Measure ((Fin m → (Fin n → ZMod q) × ZMod q) × ℤ))
      (hκ : ∀ z, IsProbabilityMeasure (κ z)) :
      Integrable (fun p : (Fin m → ℤ) × Γ => ∫ y, stage2 p.snd y ∂κ p.fst) stage1 :=
    Integrable.of_bound
      (measurable_eval_countable stage2 h2_meas h2_bd κ hκ).aestronglyMeasurable 1
      (.of_forall fun p => @h_int_bd _ _ _ (hκ p.fst) _ (h2_bd p.snd))
  have hf1_int : Integrable f1 stage1 := hf_int _ fun _ => hprob_bind _
  have hf2_int : Integrable f2 stage1 := hf_int _ fun _ => inferInstance
  have hg_int (ρ : Measure (Fin m → (Fin n → ZMod q) × UnitAddCircle)) [IsProbabilityMeasure ρ] :
      Integrable (fun p => ∫ x, B_pos p x ∂ρ) stage1 := Integrable.of_bound
    hm_joint.stronglyMeasurable.integral_prod_right.aestronglyMeasurable 1
    (.of_forall fun p => h_int_bd ρ (B_pos p) (hB_pos_bd p))
  have hg1_int : Integrable g1 stage1 := hg_int μ_fe_real
  have hg2_int : Integrable g2 stage1 := hg_int (firstErrorlessUnifVec n m q)
  have hg_sub_int : Integrable (fun p => g1 p - g2 p) stage1 := hg1_int.sub hg2_int
  have hswap (ρ : Measure (Fin m → (Fin n → ZMod q) × UnitAddCircle)) [IsProbabilityMeasure ρ] :
      ∫ p, (∫ x, B_pos p x ∂ρ) ∂stage1 = ∫ x, B_avg x ∂ρ :=
    MeasureTheory.integral_integral_swap (Integrable.of_bound hm_joint.aestronglyMeasurable 1
      (.of_forall fun ⟨p, x⟩ => by
        simpa [Real.norm_eq_abs, abs_of_nonneg (hB_pos_bd p x).1] using (hB_pos_bd p x).2))
  have hae : ∀ᵐ p ∂stage1, |(f1 p - f2 p) - (g1 p - g2 p)| ≤ 4 * ε := hqual.mono fun p hp => by
    obtain ⟨h1, h2⟩ := firstErrorlessToExtLWE_kernel_bounds s_dist hξ hα hs_p hε hεhalf hη_s hη_α
      (Classical.choose hp) (Classical.choose_spec hp) (h2_bd p.snd)
    have hB_eq : B_pos p = extLWEReduceDist q p.fst ξ α (Classical.choose hp) hs_p
        (stage2 p.snd) := funext fun x => by
      dsimp only [B_pos]
      split_ifs
      rfl
    rw [show (f1 p - f2 p) - (g1 p - g2 p) = (f1 p - g1 p) - (f2 p - g2 p) by ring]
    exact (abs_sub _ _).trans ((add_le_add (by simpa only [f1, g1, hB_eq] using h1)
      (by simpa only [f2, g2, hB_eq] using h2)).trans_eq (by ring))
  have hdiff_sub_int : Integrable (fun p => (f1 p - f2 p) - (g1 p - g2 p)) stage1 :=
    (hf1_int.sub hf2_int).sub hg_sub_int
  have hmain : |∫ p, (f1 p - f2 p) ∂stage1| ≤
      |∫ p, (g1 p - g2 p) ∂stage1| + ∫ p, |(f1 p - f2 p) - (g1 p - g2 p)| ∂stage1 := by
    rw [show (fun p => f1 p - f2 p) = fun p => (g1 p - g2 p) + ((f1 p - f2 p) - (g1 p - g2 p))
        from funext fun _ => by ring,
      integral_add hg_sub_int hdiff_sub_int]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_integral_le_integral_abs
      (f := fun p => (f1 p - f2 p) - (g1 p - g2 p))))
  rw [extLWEAdaptiveAdvantage, ← integral_sub hf1_int hf2_int]
  refine hmain.trans ?_
  rw [integral_sub hg1_int hg2_int, hswap μ_fe_real, hswap (firstErrorlessUnifVec n m q)]
  exact add_le_add le_rfl
    ((integral_mono_ae hdiff_sub_int.abs (integrable_const _) hae).trans_eq (by simp))

/-- **Lemma 4.7 (`Lemma 2.5` log-threshold corollary,
[BrakerskiLangloisPeikertRegevStehle2013], p. 7 & 13–14)**:
replaces the lattice smoothing parameter assumptions with the single explicit logarithmic threshold
`√(log (2 * m * (1 + 1 / ε)) / π) / q ≤ min α s_p`. -/
theorem firstErrorlessToExtLWE_of_log_le {n m q : ℕ} [NeZero q] [NeZero m]
    (s_dist : PMF (Fin n → ZMod q)) {z : Fin m → ℤ} {ξ α s_p ε : ℝ} (hξ : 0 < ξ) (hα : 0 < α)
    (hs_p : 0 < s_p) (hε : 0 < ε) (hεhalf : ε ≤ 1 / 2)
    (hlog : √(Real.log (2 * (m : ℝ) * (1 + 1 / ε)) / Real.pi) / (q : ℝ) ≤ min α s_p)
    (hz : HasBasisQuality z ξ)
    {D : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ → ℝ}
    (hD_bd : ∀ y, D y ∈ Set.Icc 0 1) :
    let t := √((ξ * α) ^ 2 + s_p ^ 2)
    have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
    ∃ B : (Fin m → (Fin n → ZMod q) × UnitAddCircle) → ℝ,
      Measurable B ∧ (∀ x, B x ∈ Set.Icc 0 1) ∧
      extLWEAdvantage m q s_dist ht z D ≤
        |∫ x, B x ∂((fun s => firstErrorlessRealVec m q s (torusGaussian α)) ∘ₘ s_dist.toMeasure) -
          ∫ x, B x ∂firstErrorlessUnifVec n m q| + 4 * ε := by
  have hη_s : ZLattice.smoothingParameter (gridLattice m q) ε ≤ s_p :=
    (smoothingParameter_gridLattice_le m q hε).trans (hlog.trans (min_le_right α s_p))
  have hη_α : 1 < m → ZLattice.smoothingParameter (gridLattice (m - 1) q) ε ≤ α := by
    intro hm_gt
    have : NeZero (m - 1) := ⟨by omega⟩
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hle_m : 2 * ((m - 1 : ℕ) : ℝ) * (1 + 1 / ε) ≤ 2 * (m : ℝ) * (1 + 1 / ε) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le m 1)) (by norm_num))
        (by positivity)
    have hlog_pos : 0 < 2 * ((m - 1 : ℕ) : ℝ) * (1 + 1 / ε) := by positivity
    have hlog_le := Real.log_le_log hlog_pos hle_m
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
    have hsqrt_le :
        √(Real.log (2 * ((m - 1 : ℕ) : ℝ) * (1 + 1 / ε)) / Real.pi) / (q : ℝ) ≤
          √(Real.log (2 * (m : ℝ) * (1 + 1 / ε)) / Real.pi) / (q : ℝ) := by
      gcongr
    exact (smoothingParameter_gridLattice_le (m - 1) q hε).trans
      (hsqrt_le.trans (hlog.trans (min_le_left α s_p)))
  exact firstErrorlessToExtLWE_avg s_dist hξ hα hs_p hε hεhalf hη_s hη_α hz hD_bd

/-- **Lemma 4.7 for binary hint vectors `z ∈ {0, 1}^m` (`Claim 4.6` + `Lemma 4.7`)**: binary `z`
automatically enjoys basis quality `ξ = 2`. -/
theorem firstErrorlessToExtLWE_binary {n m q : ℕ} [NeZero q] [NeZero m]
    (s_dist : PMF (Fin n → ZMod q)) {z : Fin m → ℤ} (hz : ∀ i : Fin m, z i ∈ ({0, 1} : Set ℤ))
    {α s_p ε : ℝ} (hα : 0 < α) (hs_p : 0 < s_p) (hε : 0 < ε) (hεhalf : ε ≤ 1 / 2)
    (hlog : √(Real.log (2 * (m : ℝ) * (1 + 1 / ε)) / Real.pi) / (q : ℝ) ≤ min α s_p)
    {D : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ → ℝ}
    (hD_bd : ∀ y, D y ∈ Set.Icc 0 1) :
    let t := √((2 * α) ^ 2 + s_p ^ 2)
    have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
    ∃ B : (Fin m → (Fin n → ZMod q) × UnitAddCircle) → ℝ,
      Measurable B ∧ (∀ x, B x ∈ Set.Icc 0 1) ∧
      extLWEAdvantage m q s_dist ht z D ≤
        |∫ x, B x ∂((fun s => firstErrorlessRealVec m q s (torusGaussian α)) ∘ₘ s_dist.toMeasure) -
          ∫ x, B x ∂firstErrorlessUnifVec n m q| + 4 * ε :=
  firstErrorlessToExtLWE_of_log_le s_dist (by norm_num) hα hs_p hε hεhalf hlog
    (hasBasisQuality_binary z hz) hD_bd

private noncomputable def extColReal {n m q : ℕ} (s_dist : PMF (Fin n → ZMod q))
    {r : ℝ} (hr : 0 < r) (z : Fin m → ℤ) (A : Fin m → Fin n → ZMod q) :
    Measure ((Fin m → ZMod q) × ℤ) :=
  (s_dist.toMeasure.prod (discreteGaussianGridPMF m q hr).toMeasure).map
    fun p => (fun i => A i ⬝ᵥ p.fst + gridMod q p.snd.val i, extHint q z p.snd.val)

private noncomputable def extColUnif (m q : ℕ) [NeZero q] {r : ℝ} (hr : 0 < r)
    (z : Fin m → ℤ) : Measure ((Fin m → ZMod q) × ℤ) :=
  ((Cslib.Probability.PMF.uniformOfFintype (Fin m → ZMod q)).toMeasure.prod
    (discreteGaussianGridPMF m q hr).toMeasure).map
    fun p => (p.fst, extHint q z p.snd.val)

private instance instIsProbabilityMeasure_extColReal {n m q : ℕ} [NeZero q]
    (s_dist : PMF (Fin n → ZMod q)) {r : ℝ} (hr : 0 < r) (z : Fin m → ℤ)
    (A : Fin m → Fin n → ZMod q) :
    IsProbabilityMeasure (extColReal s_dist hr z A) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr inferInstance

private instance instIsProbabilityMeasure_extColUnif (m q : ℕ) [NeZero q] {r : ℝ} (hr : 0 < r)
    (z : Fin m → ℤ) :
    IsProbabilityMeasure (extColUnif m q hr z) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr inferInstance

/-- Hybrid distribution `H_k` (`0 ≤ k ≤ t`) for Lemma 4.8: columns `l < k` are uniform
(`extColUnif`), while columns `l ≥ k` follow real `extLWE` (`extColReal A`) sharing `A`. -/
private noncomputable def multiExtLWEHybrid (k t n m q : ℕ) [NeZero q]
    (s_dist : PMF (Fin n → ZMod q)) {r : ℝ} (hr : 0 < r) (z : Fin m → ℤ) :
    Measure ((Fin m → Fin n → ZMod q) × (Fin t → (Fin m → ZMod q) × ℤ)) :=
  ((Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure).bind fun A =>
    (Measure.pi fun l : Fin t =>
      if l.val < k then extColUnif m q hr z else extColReal s_dist hr z A).map
      fun cols => (A, cols)

private instance instIsProbabilityMeasure_multiExtLWEHybrid (k t n m q : ℕ) [NeZero q]
    (s_dist : PMF (Fin n → ZMod q)) {r : ℝ} (hr : 0 < r) (z : Fin m → ℤ) :
    IsProbabilityMeasure (multiExtLWEHybrid k t n m q s_dist hr z) := by
  refine ⟨?_⟩
  rw [multiExtLWEHybrid, Measure.bind_apply MeasurableSet.univ
    (measurable_of_countable _).aemeasurable]
  simp

private lemma multiExtLWEHybrid_zero_eq_real (t n m q : ℕ) [NeZero q]
    (s_dist : PMF (Fin n → ZMod q)) {r : ℝ} (hr : 0 < r) (z : Fin m → ℤ) :
    multiExtLWEHybrid 0 t n m q s_dist hr z = multiExtLWERealSample t n m q s_dist hr z := by
  let μ_se := s_dist.toMeasure.prod (discreteGaussianGridPMF m q hr).toMeasure
  have hpi (A : Fin m → Fin n → ZMod q) :
      (Measure.pi fun l : Fin t =>
        if l.val < 0 then extColUnif m q hr z else extColReal s_dist hr z A) =
      (Measure.pi fun _ : Fin t => μ_se).map
        (fun p j => (fun i => A i ⬝ᵥ (p j).fst + gridMod q (p j).snd.val i,
          extHint q z (p j).snd.val)) := by
    have hpi_if : (Measure.pi fun l : Fin t =>
        if l.val < 0 then extColUnif m q hr z else extColReal s_dist hr z A) =
        Measure.pi fun _ : Fin t => extColReal s_dist hr z A := by
      simp only [Nat.not_lt_zero, ↓reduceIte]
    rw [hpi_if]
    unfold extColReal
    rw [← Measure.pi_map_pi (fun _ => (measurable_of_countable _).aemeasurable)]
  unfold multiExtLWEHybrid multiExtLWERealSample
  ext S hS
  rw [Measure.bind_apply hS (measurable_of_countable _).aemeasurable,
    Measure.map_apply (measurable_of_countable _) hS,
    Measure.prod_apply ((measurable_of_countable _) hS)]
  refine lintegral_congr fun A => ?_
  rw [hpi A, Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    Measure.map_apply (measurable_of_countable _) hS]
  rfl

private lemma multiExtLWEHybrid_self_eq_unif (t n m q : ℕ) [NeZero q]
    (s_dist : PMF (Fin n → ZMod q)) {r : ℝ} (hr : 0 < r) (z : Fin m → ℤ) :
    multiExtLWEHybrid t t n m q s_dist hr z = multiExtLWEUnifSample t n m q hr z := by
  let μ_ue := ((Cslib.Probability.PMF.uniformOfFintype (Fin m → ZMod q)).toMeasure).prod
    (discreteGaussianGridPMF m q hr).toMeasure
  unfold multiExtLWEHybrid multiExtLWEUnifSample
  ext S hS
  rw [Measure.bind_apply hS (measurable_of_countable _).aemeasurable,
    Measure.map_apply (measurable_of_countable _) hS,
    Measure.prod_apply ((measurable_of_countable _) hS)]
  refine lintegral_congr fun A => ?_
  have hpiA : (Measure.pi fun l : Fin t =>
      if l.val < t then extColUnif m q hr z else extColReal s_dist hr z A) =
      (Measure.pi fun _ : Fin t => μ_ue).map
        (fun p j => ((p j).fst, extHint q z (p j).snd.val)) := by
    have hpi_if : (Measure.pi fun l : Fin t =>
        if l.val < t then extColUnif m q hr z else extColReal s_dist hr z A) =
        Measure.pi fun _ : Fin t => extColUnif m q hr z := by
      simp only [Fin.isLt, ↓reduceIte]
    rw [hpi_if]
    unfold extColUnif
    rw [← Measure.pi_map_pi (fun _ => (measurable_of_countable _).aemeasurable)]
  rw [hpiA, Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    Measure.map_apply (measurable_of_countable _) hS]
  rfl

/-- Single-secret reduction distinguisher for hybrid step `j : Fin t` in Lemma 4.8: places the
single-secret challenge `(A, col_j)` at coordinate `j`, fills `l < j` with `extColUnif` and
`l > j` with `extColReal s_dist hr z A`, and evaluates `D`. -/
noncomputable def multiExtLWEHybDist (t n m q : ℕ) [NeZero q]
    (s_dist : PMF (Fin n → ZMod q)) {r : ℝ} (hr : 0 < r) (z : Fin m → ℤ)
    (D : (Fin m → Fin n → ZMod q) × (Fin t → (Fin m → ZMod q) × ℤ) → ℝ)
    (j : Fin t) :
    (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ → ℝ :=
  fun y =>
    let A : Fin m → Fin n → ZMod q := fun i => (y.fst i).fst
    let col_j : (Fin m → ZMod q) × ℤ := (fun i => (y.fst i).snd, y.snd)
    match t, j with
    | 0, j0 => Fin.elim0 j0
    | t' + 1, j0 =>
        ∫ rest, D (A, (Fin.insertNthEquiv (fun _ => (Fin m → ZMod q) × ℤ) j0) (col_j, rest))
          ∂(Measure.pi fun l' : Fin t' =>
            if (j0.succAbove l').val < j0.val then extColUnif m q hr z
            else extColReal s_dist hr z A)

lemma multiExtLWEHybDist_mem_Icc (t n m q : ℕ) [NeZero q]
    (s_dist : PMF (Fin n → ZMod q)) {r : ℝ} (hr : 0 < r) (z : Fin m → ℤ)
    {D : (Fin m → Fin n → ZMod q) × (Fin t → (Fin m → ZMod q) × ℤ) → ℝ}
    (hD_bd : ∀ y, D y ∈ Set.Icc 0 1) (j : Fin t)
    (y : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ) :
    multiExtLWEHybDist t n m q s_dist hr z D j y ∈ Set.Icc 0 1 := by
  cases t with
  | zero => exact Fin.elim0 j
  | succ t' =>
    unfold multiExtLWEHybDist
    refine ⟨integral_nonneg fun rest => (hD_bd _).1, ?_⟩
    let μ_rest := Measure.pi fun l' : Fin t' =>
      if (j.succAbove l').val < j.val then extColUnif m q hr z
      else extColReal s_dist hr z (fun i => (y.fst i).fst)
    exact (integral_mono_of_nonneg (μ := μ_rest)
      (Filter.Eventually.of_forall fun rest => (hD_bd _).1)
      (integrable_const (1 : ℝ)) (Filter.Eventually.of_forall fun rest => (hD_bd _).2)).trans_eq
      (by simp)

private lemma singleExt_real_eq_bind_colReal {n m q : ℕ} [NeZero q]
    (s_dist : PMF (Fin n → ZMod q)) {r : ℝ} (hr : 0 < r) (z : Fin m → ℤ) :
    (extLWERealAvg m q s_dist hr z).map
        (fun y => (fun i => (y.fst i).fst, (fun i => (y.fst i).snd, y.snd))) =
      ((Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure).bind
        fun A => (extColReal s_dist hr z A).map fun col => (A, col) := by
  let μ_A := (Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure
  ext S hS
  rw [Measure.map_apply (measurable_of_countable _) hS,
    Measure.bind_apply hS (measurable_of_countable _).aemeasurable, extLWERealAvg,
    Measure.bind_apply ((measurable_of_countable _) hS) (measurable_of_countable _).aemeasurable,
    lintegral_congr fun s => by
      rw [extLWERealSample, Measure.map_apply (measurable_of_countable _)
        ((measurable_of_countable _) hS), Measure.prod_apply ((measurable_of_countable _)
        ((measurable_of_countable _) hS))],
    lintegral_fintype, Finset.sum_congr rfl fun s _ => by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), lintegral_fintype,
        Finset.sum_mul],
    Finset.sum_comm]
  rw [lintegral_fintype]
  refine Finset.sum_congr rfl fun A _ => ?_
  simp_rw [mul_right_comm _ _ (s_dist _)]
  rw [← Finset.sum_mul, Measure.map_apply (measurable_of_countable _) hS, extColReal,
    Measure.map_apply (measurable_of_countable _) ((measurable_of_countable _) hS),
    Measure.prod_apply ((measurable_of_countable _) ((measurable_of_countable _) hS)),
    lintegral_fintype]
  refine congrArg (· * _) (Finset.sum_congr rfl fun s _ => congrArg₂ (· * ·)
    (congrArg _ (by ext g; rfl))
    (PMF.toMeasure_apply_singleton _ s (measurableSet_singleton _)).symm)

private lemma singleExt_unif_eq_bind_colUnif (n m q : ℕ) [NeZero q] {r : ℝ} (hr : 0 < r)
    (z : Fin m → ℤ) :
    (extLWEUnifSample n m q hr z).map
        (fun y => (fun i => (y.fst i).fst, (fun i => (y.fst i).snd, y.snd))) =
      ((Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure).bind
        fun A => (extColUnif m q hr z).map fun col => (A, col) := by
  let μ_A := (Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure
  let μ_u := (Cslib.Probability.PMF.uniformOfFintype (Fin m → ZMod q)).toMeasure
  let e_au :=
    (Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => Fin n → ZMod q) (fun _ => ZMod q)).symm
  have hpi_split : (Cslib.Probability.PMF.uniformOfFintype
      (Fin m → (Fin n → ZMod q) × ZMod q)).toMeasure = (μ_A.prod μ_u).map e_au := by
    refine Measure.ext_of_singleton fun au => ?_
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
      show e_au ⁻¹' {au} = {e_au.symm au} from by ext ⟨A, u⟩; simp [e_au.eq_symm_apply],
      ← Set.singleton_prod_singleton, Measure.prod_prod]
    simp only [μ_A, μ_u, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_pi, Fintype.card_prod,
      ZMod.card, Finset.prod_const, Finset.card_fin]
    rw [mul_pow, Nat.cast_mul, ENNReal.mul_inv (by simp) (by simp)]
  ext S hS
  rw [extLWEUnifSample, Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    Measure.bind_apply hS (measurable_of_countable _).aemeasurable, hpi_split,
    prod_map_left (μ_A.prod μ_u) _ (measurable_of_countable _),
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    Measure.map_apply (measurable_of_countable _) hS,
    Measure.prod_apply ((measurable_of_countable _) hS),
    lintegral_prod _ (measurable_of_countable _).aemeasurable, lintegral_fintype, lintegral_fintype]
  refine Finset.sum_congr rfl fun A _ => congrArg (· * _) ?_
  rw [extColUnif, Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    Measure.map_apply (measurable_of_countable _) hS,
    Measure.prod_apply ((measurable_of_countable _) hS), lintegral_fintype, lintegral_fintype]
  exact Finset.sum_congr rfl fun x _ =>
    congrArg (· * μ_u {x}) (congrArg _ (by ext g; simp [e_au]))

private lemma integral_hybrid_step_eq {t' n m q : ℕ} [NeZero q] (s_dist : PMF (Fin n → ZMod q))
    {r : ℝ} (hr : 0 < r) (z : Fin m → ℤ)
    {D : (Fin m → Fin n → ZMod q) × (Fin (t' + 1) → (Fin m → ZMod q) × ℤ) → ℝ}
    (hD_bd : ∀ y, D y ∈ Set.Icc 0 1) (j : Fin (t' + 1)) (k : ℕ)
    (hk_rest : ∀ l' : Fin t', ((j.succAbove l').val < k) ↔ ((j.succAbove l').val < j.val))
    (singleM : Measure ((Fin m → (Fin n → ZMod q) × ZMod q) × ℤ))
    (hsingle : singleM.map
        (fun y => (fun i => (y.fst i).fst, (fun i => (y.fst i).snd, y.snd))) =
      ((Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure).bind
        fun A => (if j.val < k then extColUnif m q hr z else extColReal s_dist hr z A).map
          fun col => (A, col)) :
    ∫ y, D y ∂multiExtLWEHybrid k (t' + 1) n m q s_dist hr z =
      ∫ y, multiExtLWEHybDist (t' + 1) n m q s_dist hr z D j y ∂singleM := by
  let μ_A := (Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure
  let restM (A : Fin m → Fin n → ZMod q) : Measure (Fin t' → (Fin m → ZMod q) × ℤ) :=
    Measure.pi fun l' : Fin t' =>
      if (j.succAbove l').val < j.val then extColUnif m q hr z else extColReal s_dist hr z A
  let col_j (A : Fin m → Fin n → ZMod q) : Measure ((Fin m → ZMod q) × ℤ) :=
    if j.val < k then extColUnif m q hr z else extColReal s_dist hr z A
  let e := (Fin.insertNthEquiv (fun _ : Fin (t' + 1) => (Fin m → ZMod q) × ℤ) j).symm
  let κ : (Fin m → Fin n → ZMod q) × ((Fin m → ZMod q) × ℤ) →
      Measure ((Fin m → Fin n → ZMod q) × (Fin (t' + 1) → (Fin m → ZMod q) × ℤ)) :=
    fun p => (restM p.fst).map fun rest => (p.fst, e.symm (p.snd, rest))
  let μ_base := μ_A.bind fun A => (col_j A).map fun c => (A, c)
  have hmulti_eq : (multiExtLWEHybrid k (t' + 1) n m q s_dist hr z) = μ_base.bind κ := by
    have hpi_eq (A : Fin m → Fin n → ZMod q) :
        (Measure.pi fun l : Fin (t' + 1) =>
          if l.val < k then extColUnif m q hr z else extColReal s_dist hr z A) =
        ((col_j A).prod (restM A)).map e.symm := by
      have hmp := (measurePreserving_piFinSuccAbove
        (fun l : Fin (t' + 1) =>
          if l.val < k then extColUnif m q hr z else extColReal s_dist hr z A) j).symm
      rw [show (Measure.pi fun l' : Fin t' =>
          if (j.succAbove l').val < k then extColUnif m q hr z else extColReal s_dist hr z A) =
          restM A from congrArg Measure.pi (funext fun l' => by
            by_cases hlt : (j.succAbove l').val < j.val
            · simp [hlt, (hk_rest l').mpr hlt]
            · have hnot : ¬ (j.succAbove l').val < k := fun h => hlt ((hk_rest l').mp h)
              simp [hlt, hnot])] at hmp
      exact hmp.map_eq.symm
    ext S hS
    have hmκ : Measurable fun a : (Fin m → Fin n → ZMod q) × ((Fin m → ZMod q) × ℤ) =>
        (κ a) S := measurable_of_countable _
    rw [multiExtLWEHybrid, Measure.bind_apply hS (measurable_of_countable _).aemeasurable,
      Measure.bind_apply hS (measurable_of_countable _).aemeasurable,
      Measure.lintegral_bind (measurable_of_countable _).aemeasurable hmκ.aemeasurable]
    refine lintegral_congr fun A => ?_
    rw [lintegral_map hmκ (measurable_of_countable _), hpi_eq A,
      Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
      Measure.map_apply (measurable_of_countable _) hS,
      Measure.prod_apply ((measurable_of_countable _) hS)]
    exact lintegral_congr fun c => (Measure.map_apply (measurable_of_countable _) hS).symm
  have _ : IsProbabilityMeasure μ_base := ⟨by
    rw [Measure.bind_apply MeasurableSet.univ (measurable_of_countable _).aemeasurable]; simp⟩
  have hprob_κ (p : (Fin m → Fin n → ZMod q) × ((Fin m → ZMod q) × ℤ)) :
      IsProbabilityMeasure (κ p) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
      inferInstance
  have hD_int (p) : Integrable D (κ p) := by
    have _ := hprob_κ p
    exact Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (.of_forall fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (hD_bd y).1]; exact (hD_bd y).2)
  have hRHS_int : Integrable (fun p => ∫ y, D y ∂κ p) μ_base :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1 (.of_forall fun p => by
      have _ := hprob_κ p
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun y => (hD_bd y).1)]
      simpa using integral_mono_of_nonneg (μ := κ p)
        (.of_forall fun y => (hD_bd y).1) (integrable_const 1) (.of_forall fun y => (hD_bd y).2))
  have hbind : ∫ y, D y ∂(μ_base.bind κ) = ∫ p, (∫ y, D y ∂κ p) ∂μ_base := by
    have hmD : Measurable fun y => ENNReal.ofReal (D y) :=
      ENNReal.measurable_ofReal.comp (measurable_of_countable _)
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun y => (hD_bd y).1)
        (measurable_of_countable _).aestronglyMeasurable,
      Measure.lintegral_bind (measurable_of_countable _).aemeasurable hmD.aemeasurable,
      lintegral_congr fun p => by
        have _ := hprob_κ p
        exact (ofReal_integral_eq_lintegral_ofReal (hD_int p)
          (.of_forall fun y => (hD_bd y).1)).symm,
      ← ofReal_integral_eq_lintegral_ofReal hRHS_int
        (.of_forall fun p => integral_nonneg fun y => (hD_bd y).1),
      ENNReal.toReal_ofReal (integral_nonneg fun p => integral_nonneg fun y => (hD_bd y).1)]
  rw [hmulti_eq, hbind]
  dsimp only [μ_base, col_j, μ_A]
  rw [← hsingle, integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  exact integral_congr_ae (.of_forall fun y =>
    integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable)

private lemma multiExtLWEHybrid_step_integrals {t' n m q : ℕ} [NeZero q]
    (s_dist : PMF (Fin n → ZMod q)) {r : ℝ} (hr : 0 < r) (z : Fin m → ℤ)
    {D : (Fin m → Fin n → ZMod q) × (Fin (t' + 1) → (Fin m → ZMod q) × ℤ) → ℝ}
    (hD_bd : ∀ y, D y ∈ Set.Icc 0 1) (j : Fin (t' + 1)) :
    ∫ y, D y ∂multiExtLWEHybrid j.val (t' + 1) n m q s_dist hr z =
      ∫ y, multiExtLWEHybDist (t' + 1) n m q s_dist hr z D j y ∂extLWERealAvg m q s_dist hr z ∧
    ∫ y, D y ∂multiExtLWEHybrid (j.val + 1) (t' + 1) n m q s_dist hr z =
      ∫ y, multiExtLWEHybDist (t' + 1) n m q s_dist hr z D j y ∂extLWEUnifSample n m q hr z := by
  refine ⟨integral_hybrid_step_eq s_dist hr z hD_bd j j.val (fun _ => Iff.rfl)
      (extLWERealAvg m q s_dist hr z) (by simpa using singleExt_real_eq_bind_colReal s_dist hr z),
    integral_hybrid_step_eq s_dist hr z hD_bd j (j.val + 1) (fun l' => by
        have := Fin.val_ne_of_ne (Fin.succAbove_ne j l')
        omega)
      (extLWEUnifSample n m q hr z) (by simpa using singleExt_unif_eq_bind_colUnif n m q hr z)⟩

private lemma multiExtLWEHyb_step (t n m q : ℕ) [NeZero q]
    (s_dist : PMF (Fin n → ZMod q)) {r : ℝ} (hr : 0 < r) (z : Fin m → ℤ)
    {D : (Fin m → Fin n → ZMod q) × (Fin t → (Fin m → ZMod q) × ℤ) → ℝ}
    (hD_bd : ∀ y, D y ∈ Set.Icc 0 1) (j : Fin t) :
    |∫ y, D y ∂multiExtLWEHybrid j.val t n m q s_dist hr z -
      ∫ y, D y ∂multiExtLWEHybrid (j.val + 1) t n m q s_dist hr z| =
      extLWEAdvantage m q s_dist hr z (multiExtLWEHybDist t n m q s_dist hr z D j) := by
  cases t with
  | zero => exact Fin.elim0 j
  | succ t' =>
    obtain ⟨hL, hR⟩ := multiExtLWEHybrid_step_integrals s_dist hr z hD_bd j
    rw [hL, hR, extLWEAdvantage]

private lemma fin_sum_sub_succ : ∀ (t : ℕ) (f : ℕ → ℝ),
    ∑ j : Fin t, (f j.val - f (j.val + 1)) = f 0 - f t
  | 0, f => by simp
  | t + 1, f => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [fin_sum_sub_succ t f]
    ring

/-- **Lemma 4.8 (Multi-secret `extLWE` hybrid, [BrakerskiLangloisPeikertRegevStehle2013],
p. 14)**: for any `t ≥ 0` and any secret distribution `s_dist : PMF (Fin n → ZMod q)`, the
multi-secret `extLWE` advantage of `D` is bounded by the sum of `t` single-secret `extLWE`
advantages of `multiExtLWEHybDist`. -/
theorem extLWEHyb (t n m q : ℕ) [NeZero q] (s_dist : PMF (Fin n → ZMod q))
    {r : ℝ} (hr : 0 < r) (z : Fin m → ℤ)
    {D : (Fin m → Fin n → ZMod q) × (Fin t → (Fin m → ZMod q) × ℤ) → ℝ}
    (hD_bd : ∀ y, D y ∈ Set.Icc 0 1) :
    multiExtLWEAdvantage t n m q s_dist hr z D ≤
      ∑ j : Fin t,
        extLWEAdvantage m q s_dist hr z (multiExtLWEHybDist t n m q s_dist hr z D j) := by
  unfold multiExtLWEAdvantage
  rw [← multiExtLWEHybrid_zero_eq_real t n m q s_dist hr z,
    ← multiExtLWEHybrid_self_eq_unif t n m q s_dist hr z,
    ← fin_sum_sub_succ t fun k => ∫ y, D y ∂multiExtLWEHybrid k t n m q s_dist hr z]
  calc |∑ j : Fin t, (∫ y, D y ∂multiExtLWEHybrid j.val t n m q s_dist hr z -
        ∫ y, D y ∂multiExtLWEHybrid (j.val + 1) t n m q s_dist hr z)|
      ≤ ∑ j : Fin t, |∫ y, D y ∂multiExtLWEHybrid j.val t n m q s_dist hr z -
          ∫ y, D y ∂multiExtLWEHybrid (j.val + 1) t n m q s_dist hr z| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin t, extLWEAdvantage m q s_dist hr z
          (multiExtLWEHybDist t n m q s_dist hr z D j) :=
        Finset.sum_congr rfl fun j _ => multiExtLWEHyb_step t n m q s_dist hr z hD_bd j

/-- **Lemma 4.8 (`t`-times advantage bound)**: if every `[0, 1]`-bounded single-secret
distinguisher has advantage at most `δ`, any `[0, 1]`-bounded `t`-secret distinguisher has
advantage at most `t * δ`. -/
theorem extLWEHyb_le_mul (t n m q : ℕ) [NeZero q] (s_dist : PMF (Fin n → ZMod q))
    {r : ℝ} (hr : 0 < r) (z : Fin m → ℤ) {δ : ℝ}
    (hsingle : ∀ B : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ → ℝ,
      Measurable B → (∀ y, B y ∈ Set.Icc 0 1) → extLWEAdvantage m q s_dist hr z B ≤ δ)
    {D : (Fin m → Fin n → ZMod q) × (Fin t → (Fin m → ZMod q) × ℤ) → ℝ}
    (hD_bd : ∀ y, D y ∈ Set.Icc 0 1) :
    multiExtLWEAdvantage t n m q s_dist hr z D ≤ (t : ℝ) * δ := by
  calc multiExtLWEAdvantage t n m q s_dist hr z D
      ≤ ∑ j : Fin t, extLWEAdvantage m q s_dist hr z
          (multiExtLWEHybDist t n m q s_dist hr z D j) := extLWEHyb t n m q s_dist hr z hD_bd
    _ ≤ ∑ _j : Fin t, δ := Finset.sum_le_sum fun j _ =>
          hsingle _ (measurable_of_countable _)
            (multiExtLWEHybDist_mem_Icc t n m q s_dist hr z hD_bd j)
    _ = (t : ℝ) * δ := by simp

private lemma multiExtLWEHybDist_stage2_meas (t n m q : ℕ) [NeZero q] {Γ : Type*}
    [MeasurableSpace Γ] (s_dist : PMF (Fin n → ZMod q)) {r : ℝ} (hr : 0 < r)
    (stage2 : Γ → (Fin m → Fin n → ZMod q) × (Fin t → (Fin m → ZMod q) × ℤ) → ℝ)
    (h2_meas : Measurable (Function.uncurry stage2))
    (h2_bd : ∀ γ y, stage2 γ y ∈ Set.Icc 0 1) (j : Fin t) :
    Measurable (Function.uncurry fun (p : (Fin m → ℤ) × Γ)
      (y : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ) =>
      multiExtLWEHybDist t n m q s_dist hr p.fst (stage2 p.snd) j y) := by
  cases t with
  | zero => exact Fin.elim0 j
  | succ t' =>
    let restM (z : Fin m → ℤ) (A : Fin m → Fin n → ZMod q) :
        Measure (Fin t' → (Fin m → ZMod q) × ℤ) :=
      Measure.pi fun l' : Fin t' =>
        if (j.succAbove l').val < j.val then extColUnif m q hr z else extColReal s_dist hr z A
    have hrest_prob (z : Fin m → ℤ) (A : Fin m → Fin n → ZMod q) :
        IsProbabilityMeasure (restM z A) := Measure.pi.instIsProbabilityMeasure _
    have heq : (Function.uncurry fun (p : (Fin m → ℤ) × Γ)
          (y : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ) =>
          multiExtLWEHybDist (t' + 1) n m q s_dist hr p.fst (stage2 p.snd) j y) =
        fun q' => (∑' rest, ENNReal.ofReal (stage2 q'.fst.snd
          ((fun i => (q'.snd.fst i).fst),
            Fin.insertNthEquiv (fun _ => (Fin m → ZMod q) × ℤ) j
              ((fun i => (q'.snd.fst i).snd, q'.snd.snd), rest))) *
          restM q'.fst.fst (fun i => (q'.snd.fst i).fst) {rest}).toReal := by
      ext q'
      have _ := hrest_prob q'.fst.fst (fun i => (q'.snd.fst i).fst)
      change ∫ rest, stage2 q'.fst.snd _ ∂(restM q'.fst.fst _) = _
      rw [integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ => (h2_bd _ _).1)
        (measurable_of_countable _).aestronglyMeasurable, lintegral_countable']
    rw [heq]; refine Measurable.ennreal_toReal ?_
    have hsup (q' : ((Fin m → ℤ) × Γ) × ((Fin m → (Fin n → ZMod q) × ZMod q) × ℤ)) :
        (∑' rest, ENNReal.ofReal (stage2 q'.fst.snd
          ((fun i => (q'.snd.fst i).fst),
            Fin.insertNthEquiv (fun _ => (Fin m → ZMod q) × ℤ) j
              ((fun i => (q'.snd.fst i).snd, q'.snd.snd), rest))) *
          restM q'.fst.fst (fun i => (q'.snd.fst i).fst) {rest}) =
        ⨆ T : Finset _, ∑ rest ∈ T, ENNReal.ofReal (stage2 q'.fst.snd
          ((fun i => (q'.snd.fst i).fst),
            Fin.insertNthEquiv (fun _ => (Fin m → ZMod q) × ℤ) j
              ((fun i => (q'.snd.fst i).snd, q'.snd.snd), rest))) *
          restM q'.fst.fst (fun i => (q'.snd.fst i).fst) {rest} :=
      tsum_eq_iSup_sum
    simp_rw [hsup]
    refine Measurable.iSup fun T => Finset.measurable_sum T fun rest _ => ?_
    have hm_y : Measurable fun y : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ =>
        ((fun i => (y.fst i).fst),
          Fin.insertNthEquiv (fun _ : Fin (t' + 1) => (Fin m → ZMod q) × ℤ) j
            ((fun i => (y.fst i).snd, y.snd), rest)) :=
      measurable_of_countable _
    have hm1 : Measurable fun q' : ((Fin m → ℤ) × Γ) ×
          ((Fin m → (Fin n → ZMod q) × ZMod q) × ℤ) =>
        ENNReal.ofReal (stage2 q'.fst.snd ((fun i => (q'.snd.fst i).fst),
          Fin.insertNthEquiv (fun _ => (Fin m → ZMod q) × ℤ) j
            ((fun i => (q'.snd.fst i).snd, q'.snd.snd), rest))) :=
      ENNReal.measurable_ofReal.comp
        (h2_meas.comp ((measurable_snd.comp measurable_fst).prodMk (hm_y.comp measurable_snd)))
    refine hm1.mul ?_
    exact (measurable_of_countable fun z_y : (Fin m → ℤ) ×
        ((Fin m → (Fin n → ZMod q) × ZMod q) × ℤ) =>
      restM z_y.fst (fun i => (z_y.snd.fst i).fst) {rest}).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)

private lemma extLWEHyb_adaptive_step (t n m q : ℕ) [NeZero q] {Γ : Type*} [MeasurableSpace Γ]
    (s_dist : PMF (Fin n → ZMod q)) {r : ℝ} (hr : 0 < r)
    (stage1 : Measure ((Fin m → ℤ) × Γ))
    (stage2 : Γ → (Fin m → Fin n → ZMod q) × (Fin t → (Fin m → ZMod q) × ℤ) → ℝ)
    (h2_meas : Measurable (Function.uncurry stage2))
    (h2_bd : ∀ γ y, stage2 γ y ∈ Set.Icc 0 1) (j : Fin t) :
    let B : (Fin m → ℤ) × Γ → (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ → ℝ :=
      fun p y => multiExtLWEHybDist t n m q s_dist hr p.fst (stage2 p.snd) j y
    |∫ p, (∫ y, stage2 p.snd y ∂multiExtLWEHybrid j.val t n m q s_dist hr p.fst) ∂stage1 -
      ∫ p, (∫ y, stage2 p.snd y ∂multiExtLWEHybrid (j.val + 1) t n m q s_dist hr p.fst) ∂stage1| =
      extLWEAdaptiveAdvantage s_dist hr (stage1.map fun p => (p.fst, p)) B := by
  intro B
  cases t with
  | zero => exact Fin.elim0 j
  | succ t' =>
    have hL (p : (Fin m → ℤ) × Γ) :=
      (multiExtLWEHybrid_step_integrals s_dist hr p.fst (h2_bd p.snd) j).1
    have hR (p : (Fin m → ℤ) × Γ) :=
      (multiExtLWEHybrid_step_integrals s_dist hr p.fst (h2_bd p.snd) j).2
    have hB_meas := multiExtLWEHybDist_stage2_meas (t' + 1) n m q s_dist hr stage2 h2_meas h2_bd j
    have hB_bd (p : (Fin m → ℤ) × Γ) (y : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ) :
        B p y ∈ Set.Icc 0 1 :=
      multiExtLWEHybDist_mem_Icc (t' + 1) n m q s_dist hr p.fst (h2_bd p.snd) j y
    simp_rw [hL, hR]
    have hmap_int (ρ_of : (Fin m → ℤ) → Measure ((Fin m → (Fin n → ZMod q) × ZMod q) × ℤ))
        (hρ : ∀ z, IsProbabilityMeasure (ρ_of z)) :
        ∫ q' : (Fin m → ℤ) × ((Fin m → ℤ) × Γ), (∫ y, B q'.snd y ∂ρ_of q'.fst)
            ∂(stage1.map fun p => (p.fst, p)) =
          ∫ p, (∫ y, B p y ∂ρ_of p.fst) ∂stage1 :=
      integral_map (measurable_fst.prodMk measurable_id).aemeasurable
        (measurable_eval_countable B hB_meas hB_bd ρ_of hρ).aestronglyMeasurable
    rw [extLWEAdaptiveAdvantage,
      hmap_int (fun z => extLWERealAvg m q s_dist hr z) (fun _ => inferInstance),
      hmap_int (fun z => extLWEUnifSample n m q hr z) (fun _ => inferInstance)]

/-- **Lemma 4.8 (Two-stage adaptive multi-secret hybrid,
[BrakerskiLangloisPeikertRegevStehle2013], p. 14)**: for any stage-1 distribution `stage1`
producing `(z, st)` and `[0, 1]`-bounded stage-2 distinguisher `stage2`, the multi-secret adaptive
advantage is at most `t` times the single-secret adaptive advantage against
`stage1.map (fun p => (p.fst, p))` (forwarding `z` inside stage-1 state `(z, st)`). -/
theorem extLWEHyb_adaptive (t n m q : ℕ) [NeZero q] {Γ : Type*} [MeasurableSpace Γ]
    (s_dist : PMF (Fin n → ZMod q)) {r : ℝ} (hr : 0 < r)
    (stage1 : Measure ((Fin m → ℤ) × Γ))
    (stage2 : Γ → (Fin m → Fin n → ZMod q) × (Fin t → (Fin m → ZMod q) × ℤ) → ℝ)
    (h2_meas : Measurable (Function.uncurry stage2))
    (h2_bd : ∀ γ y, stage2 γ y ∈ Set.Icc 0 1) {δ : ℝ}
    (hsingle : ∀ B : (Fin m → ℤ) × Γ → (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ → ℝ,
      (∀ p y, B p y ∈ Set.Icc 0 1) → Measurable (Function.uncurry B) →
      extLWEAdaptiveAdvantage s_dist hr (stage1.map fun p => (p.fst, p)) B ≤ δ) :
    multiExtLWEAdaptiveAdvantage t n m q s_dist hr stage1 stage2 ≤ (t : ℝ) * δ := by
  let H (k : ℕ) : ℝ :=
    ∫ p, (∫ y, stage2 p.snd y ∂multiExtLWEHybrid k t n m q s_dist hr p.fst) ∂stage1
  have hH0 : H 0 = ∫ p, (∫ y, stage2 p.snd y ∂multiExtLWERealSample t n m q s_dist hr p.fst)
      ∂stage1 := by
    simp only [H, multiExtLWEHybrid_zero_eq_real]
  have hHt : H t = ∫ p, (∫ y, stage2 p.snd y ∂multiExtLWEUnifSample t n m q hr p.fst) ∂stage1 := by
    simp only [H, multiExtLWEHybrid_self_eq_unif]
  rw [multiExtLWEAdaptiveAdvantage, ← hH0, ← hHt, ← fin_sum_sub_succ t H]
  calc |∑ j : Fin t, (H j.val - H (j.val + 1))|
      ≤ ∑ j : Fin t, |H j.val - H (j.val + 1)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin t, extLWEAdaptiveAdvantage s_dist hr (stage1.map fun p => (p.fst, p))
          (fun p y => multiExtLWEHybDist t n m q s_dist hr p.fst (stage2 p.snd) j y) :=
        Finset.sum_congr rfl fun j _ =>
          extLWEHyb_adaptive_step t n m q s_dist hr stage1 stage2 h2_meas h2_bd j
    _ ≤ ∑ _j : Fin t, δ := Finset.sum_le_sum fun j _ => hsingle _
        (fun p y => multiExtLWEHybDist_mem_Icc t n m q s_dist hr p.fst (h2_bd p.snd) j y)
        (multiExtLWEHybDist_stage2_meas t n m q s_dist hr stage2 h2_meas h2_bd j)
    _ = (t : ℝ) * δ := by simp

/-! ## Section 6: Concrete Inline Examples (`n = 2, m = 3, q = 15, z = ![1, 0, 1]`) -/

private example : HasBasisQuality (![1, 0, 1] : Fin 3 → ℤ) 2 := by
  refine hasBasisQuality_binary (![1, 0, 1] : Fin 3 → ℤ) fun i => ?_
  fin_cases i <;> simp

private example (s_dist : PMF (Fin 2 → ZMod 15))
    (D : (Fin 3 → (Fin 2 → ZMod 15) × ZMod 15) × ℤ → ℝ)
    (hD_bd : ∀ y, D y ∈ Set.Icc 0 1) :
    let z : Fin 3 → ℤ := ![1, 0, 1]
    let t := √((2 * (1 : ℝ)) ^ 2 + (1 : ℝ) ^ 2)
    have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
    ∃ B : (Fin 3 → (Fin 2 → ZMod 15) × UnitAddCircle) → ℝ,
      Measurable B ∧ (∀ x, B x ∈ Set.Icc 0 1) ∧
      extLWEAdvantage 3 15 s_dist ht z D ≤
        |∫ x, B x ∂((fun s => firstErrorlessRealVec 3 15 s (torusGaussian 1)) ∘ₘ
            s_dist.toMeasure) -
          ∫ x, B x ∂firstErrorlessUnifVec 2 3 15| + 4 * (1 / 16 : ℝ) := by
  have hlog_le : √(Real.log (2 * (3 : ℝ) * (1 + 1 / (1 / 16 : ℝ))) / Real.pi) / (15 : ℝ) ≤
      min (1 : ℝ) 1 := by
    rw [min_self]
    have hlog102 : Real.log (2 * (3 : ℝ) * (1 + 1 / (1 / 16 : ℝ))) ≤ 102 - 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 102)
      linarith
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hdiv : Real.log (2 * (3 : ℝ) * (1 + 1 / (1 / 16 : ℝ))) / Real.pi ≤ 225 := by
      rw [div_le_iff₀ (Real.pi_pos)]
      nlinarith
    rw [div_le_one (by norm_num), Real.sqrt_le_iff]
    exact ⟨by norm_num, by linarith⟩
  exact firstErrorlessToExtLWE_binary s_dist (fun i => by fin_cases i <;> simp)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlog_le hD_bd

private example (s_dist : PMF (Fin 2 → ZMod 15)) {δ : ℝ}
    (hsingle : ∀ B : (Fin 3 → (Fin 2 → ZMod 15) × ZMod 15) × ℤ → ℝ,
      Measurable B → (∀ y, B y ∈ Set.Icc 0 1) →
      extLWEAdvantage 3 15 s_dist (by norm_num : (0 : ℝ) < √5) (![1, 0, 1] : Fin 3 → ℤ) B ≤ δ)
    (D : (Fin 3 → Fin 2 → ZMod 15) × (Fin 2 → (Fin 3 → ZMod 15) × ℤ) → ℝ)
    (hD_bd : ∀ y, D y ∈ Set.Icc 0 1) :
    multiExtLWEAdvantage 2 2 3 15 s_dist (by norm_num : (0 : ℝ) < √5)
      (![1, 0, 1] : Fin 3 → ℤ) D ≤ 2 * δ := by
  simpa using extLWEHyb_le_mul 2 2 3 15 s_dist (by norm_num : (0 : ℝ) < √5)
    (![1, 0, 1] : Fin 3 → ℤ) hsingle hD_bd

end

end Cslib.Crypto.LWE.ExtendedLWE
