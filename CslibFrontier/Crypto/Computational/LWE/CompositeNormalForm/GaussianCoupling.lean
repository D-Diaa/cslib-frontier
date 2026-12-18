/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.ModulusSwitch.Core
public import CslibFrontier.Foundations.Probability.Gaussian.Discrete
public import CslibFrontier.Foundations.Probability.Gaussian.SmoothingParameter
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

import CslibFrontier.Foundations.Probability.Gaussian.Measure
import CslibFrontier.Foundations.Probability.Gaussian.ShiftBounds
import CslibFrontier.Foundations.Probability.Gaussian.SuccessiveMinimum
import CslibFrontier.Probability.StatisticalDistance.TotalVariation

/-!
# Grid Smoothing Parameter and Continuous-Plus-Discrete Gaussian Coupling

This module proves the two lattice-Gaussian tools needed for composite-modulus LWE normal form
([BrakerskiLangloisPeikertRegevStehle2013], Lemma 2.5 & Lemma 2.10, pp. 7–8):

* `smoothingParameter_gridLattice_le`: specialization of [GentryPeikertVaikuntanathan2008]
  Lemma 3.1 / [BrakerskiLangloisPeikertRegevStehle2013] Lemma 2.5 to the scaled integer grid
  `gridLattice n q = (1 / q) ℤⁿ`, giving
  `smoothingParameter (gridLattice n q) ε ≤ √(ln (2 n (1 + 1 / ε)) / π) / q` for `n, q ≥ 1`.
* `gaussianAddDiscreteMeasure`: the `Measure L` formed by sampling continuous `x ~ D_r`
  (`volume.withDensity (gaussianWeight r / r^dim)`) and then `z ~ discreteGaussian L s x`
  (equivalently `x + y` with `y ← D_{L - x, s}`).
* `closeTo_gaussianAddDiscretePMF` and `tvDist_gaussianAddDiscreteMeasure_le`:
  Peikert (2010, Theorem 3.1) / [BrakerskiLangloisPeikertRegevStehle2013] Lemma 2.10: for
  `0 < ε ≤ 1 / 2` and `smoothingParameter L ε ≤ s`, `gaussianAddDiscreteMeasure L r s hr hs` is
  within half-L¹ statistical distance `2 * ε ≤ 8 * ε` (full-L¹ `tvDist ≤ 4 * ε ≤ 16 * ε`) of
  `discreteGaussian L √(r² + s²) ht 0`.

## References

* [BrakerskiLangloisPeikertRegevStehle2013], Lemma 2.5 and Lemma 2.10 (p. 7, citing
  Peikert 2010, Theorem 3.1).
-/

public section

noncomputable section

namespace Cslib.Crypto.LWE.CompositeNormalForm

open MeasureTheory ProbabilityTheory Module ZLattice Cslib.Crypto.SIS.MR07 Cslib.Probability
open scoped BigOperators ENNReal RealInnerProductSpace

section GridSmoothingParameter

/-- The `n`-th successive minimum of `ℤⁿ` (`intLattice 1`) is at most `1`. -/
theorem successiveMinimum_intLattice_one_le_one (n : ℕ) :
    smoothingParameter (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) 1 ≥ 0 ∧
      successiveMinimum (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) n ≤ 1 := by
  refine ⟨smoothingParameter_nonneg _ _, ?_⟩
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hv_mem (j : Fin n) : b j ∈ intLattice (1 : Matrix (Fin n) (Fin n) ℤ) := by
    have heq : b j = intCol (1 : Matrix (Fin n) (Fin n) ℤ) j := by
      ext i
      simp [b, intCol, EuclideanSpace.basisFun_apply, Matrix.one_apply, eq_comm]
    rw [heq]
    exact Submodule.subset_span ⟨j, rfl⟩
  have hnorm (j : Fin n) : ‖b j‖ ≤ 1 := by
    rw [b.orthonormal.norm_eq_one j]
  exact successiveMinimum_le_of_linearIndependent
    b.toBasis.linearIndependent hv_mem zero_le_one hnorm

/-- [GentryPeikertVaikuntanathan2008] Lemma 3.1 / [BrakerskiLangloisPeikertRegevStehle2013]
Lemma 2.5 specialized to `gridLattice n q = (1 / q) ℤⁿ` for `n, q ≥ 1`:
`η_ε((1 / q) ℤⁿ) ≤ √(ln (2 n (1 + 1 / ε)) / π) / q`. -/
theorem smoothingParameter_gridLattice_le (n q : ℕ) [NeZero n] [NeZero q] {ε : ℝ}
    (hε : 0 < ε) :
    smoothingParameter (gridLattice n q) ε ≤
      Real.sqrt (Real.log (2 * (n : ℝ) * (1 + 1 / ε)) / Real.pi) / (q : ℝ) := by
  have hn_pos : 0 < n := NeZero.pos n
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (hfin ▸ hn_pos)
  let L1 : Submodule ℤ (EuclideanSpace ℝ (Fin n)) := intLattice (1 : Matrix (Fin n) (Fin n) ℤ)
  have h1_det : (1 : Matrix (Fin n) (Fin n) ℤ).det ≠ 0 := by simp
  have : DiscreteTopology L1 := discreteTopology_intLattice 1
  have : IsZLattice ℝ L1 := isZLattice_intLattice h1_det
  have hsm : smoothingParameter L1 ε ≤
      Real.sqrt (Real.log (2 * (n : ℝ) * (1 + 1 / ε)) / Real.pi) *
        successiveMinimum L1 n := by
    simpa [hfin] using smoothingParameter_le_sqrt_log_mul_successiveMinimum L1 ε hε
  have hlam := (successiveMinimum_intLattice_one_le_one n).2
  have hpos_sqrt : 0 ≤ Real.sqrt (Real.log (2 * (n : ℝ) * (1 + 1 / ε)) / Real.pi) :=
    Real.sqrt_nonneg _
  have hsm1 : smoothingParameter L1 ε ≤
      Real.sqrt (Real.log (2 * (n : ℝ) * (1 + 1 / ε)) / Real.pi) :=
    hsm.trans (by simpa using mul_le_mul_of_nonneg_left hlam hpos_sqrt)
  rw [Cslib.Crypto.LWE.ModulusSwitch.smoothingParameter_gridLattice q hε]
  calc
    (q : ℝ)⁻¹ * smoothingParameter L1 ε
        ≤ (q : ℝ)⁻¹ * Real.sqrt (Real.log (2 * (n : ℝ) * (1 + 1 / ε)) / Real.pi) :=
      mul_le_mul_of_nonneg_left hsm1 (by positivity)
    _ = Real.sqrt (Real.log (2 * (n : ℝ) * (1 + 1 / ε)) / Real.pi) / (q : ℝ) := by ring

end GridSmoothingParameter

section PeikertCoupling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma gaussianWeight_mul_complete_square (r s t : ℝ)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (ht2 : t ^ 2 = r ^ 2 + s ^ 2) (x y : E) :
    gaussianWeight r y * gaussianWeight s (x - y) =
      gaussianWeight t x * gaussianWeight (r * s / t) (y - (r / t) ^ 2 • x) := by
  unfold gaussianWeight
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, inner_smul_right, real_inner_comm y x]
  field_simp
  rw [ht2]
  ring

/-- Continuous spherical Gaussian measure with parameter `r` on `E`. -/
@[expose] def continuousGaussianMeasure (r : ℝ) : Measure E :=
  volume.withDensity (fun x : E ↦ ENNReal.ofReal (gaussianWeight r x / r ^ finrank ℝ E))

/-- Sampling `x ~ ν_r` continuously and then `z ~ discreteGaussian L s x` yields `x + y ∈ L`
for `y ← D_{L - x, s}` ([BrakerskiLangloisPeikertRegevStehle2013], Lemma 2.10, p. 7;
citing Peikert 2010, Theorem 3.1). -/
@[expose] def gaussianAddDiscreteMeasure (L : Submodule ℤ E) [DiscreteTopology L]
    (r s : ℝ) (_hr : 0 < r) (hs : 0 < s) : Measure L :=
  (continuousGaussianMeasure r).bind (fun x ↦ (discreteGaussian L s hs x).toMeasure)

/-- Measurability of the map `x ↦ (discreteGaussian L s hs x).toMeasure` into `Measure L`. -/
lemma measurable_discreteGaussian_toMeasure (L : Submodule ℤ E) [DiscreteTopology L]
    (s : ℝ) (hs : 0 < s) :
    Measurable (fun x : E ↦ (discreteGaussian L s hs x).toMeasure) := by
  classical
  have _ : Countable L := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  have hdisj : ∀ x : E, (discreteGaussian L s hs x).toMeasure A =
      ∑' z : L, if z ∈ A then discreteGaussian L s hs x z else 0 := by
    intro x
    rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hA, PMF.toOuterMeasure_apply]
    exact tsum_congr fun z ↦ Set.indicator_apply A (fun z ↦ discreteGaussian L s hs x z) z
  simp_rw [hdisj, tsum_eq_iSup_sum]
  refine Measurable.iSup fun F ↦ Finset.measurable_sum F fun z _ ↦ ?_
  by_cases hz : z ∈ A
  · simp only [hz, ↓reduceIte, discreteGaussian_apply]
    have hnum : Measurable fun x : E ↦ ENNReal.ofReal (gaussianWeight s ((z : E) - x)) :=
      ((continuous_gaussianWeight s).comp
        (continuous_const.sub continuous_id)).measurable.ennreal_ofReal
    have hden : Measurable fun x : E ↦ ENNReal.ofReal (gaussianMass L s x) :=
      (continuous_gaussianMass L s hs).measurable.ennreal_ofReal
    exact hnum.div hden
  · simp only [hz, ↓reduceIte, measurable_const]

instance isProbabilityMeasure_gaussianAddDiscreteMeasure (L : Submodule ℤ E) [DiscreteTopology L]
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    IsProbabilityMeasure (gaussianAddDiscreteMeasure L r s hr hs) := by
  have : IsProbabilityMeasure (continuousGaussianMeasure (E := E) r) :=
    isProbabilityMeasure_gaussianWeight (E := E) r hr
  have : ∀ x : E, IsProbabilityMeasure ((discreteGaussian L s hs x).toMeasure) := fun x ↦
    PMF.toMeasure.isProbabilityMeasure _
  refine ⟨?_⟩
  rw [gaussianAddDiscreteMeasure, Measure.bind_apply MeasurableSet.univ
    (measurable_discreteGaussian_toMeasure L s hs).aemeasurable]
  simp [measure_univ]

private lemma lintegral_gaussianWeight_shifted (h : ℝ) (hh : 0 < h) (c : E) :
    (∫⁻ x : E, ENNReal.ofReal (gaussianWeight h (x - c) / h ^ finrank ℝ E) ∂volume) = 1 := by
  have hprob : IsProbabilityMeasure
      (volume.withDensity
        (fun x : E ↦ ENNReal.ofReal (gaussianWeight h (x - c) / h ^ finrank ℝ E))) := by
    rw [← map_add_gaussianWeight_withDensity h c]
    have := isProbabilityMeasure_gaussianWeight (E := E) h hh
    exact Measure.isProbabilityMeasure_of_map (measurable_add_const c).aemeasurable
  simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using
    (measure_univ (μ := volume.withDensity
      (fun x : E ↦ ENNReal.ofReal (gaussianWeight h (x - c) / h ^ finrank ℝ E))))

private lemma gaussianAddDiscreteMeasure_singleton_eq
    (L : Submodule ℤ E) [DiscreteTopology L] (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (z : L) :
    gaussianAddDiscreteMeasure L r s hr hs {z} =
      ∫⁻ x : E, ENNReal.ofReal (gaussianWeight r x / r ^ finrank ℝ E *
        (gaussianWeight s ((z : E) - x) / gaussianMass L s x)) ∂volume := by
  rw [gaussianAddDiscreteMeasure, Measure.bind_apply (measurableSet_singleton z)
    (measurable_discreteGaussian_toMeasure L s hs).aemeasurable]
  have hsing (x : E) : (discreteGaussian L s hs x).toMeasure {z} =
      ENNReal.ofReal (gaussianWeight s ((z : E) - x) / gaussianMass L s x) := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton z), discreteGaussian_apply,
      ← ENNReal.ofReal_div_of_pos (gaussianMass_pos L s hs x)]
  simp_rw [hsing, continuousGaussianMeasure]
  have hf_meas : Measurable (fun x : E ↦ ENNReal.ofReal (gaussianWeight r x / r ^ finrank ℝ E)) :=
    ((continuous_gaussianWeight r).div_const _).measurable.ennreal_ofReal
  have hg_meas : Measurable
      (fun x : E ↦ ENNReal.ofReal (gaussianWeight s ((z : E) - x) / gaussianMass L s x)) :=
    (((continuous_gaussianWeight s).comp (continuous_const.sub continuous_id)).div
      (continuous_gaussianMass L s hs)
      (fun x ↦ (gaussianMass_pos L s hs x).ne')).measurable.ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul volume hf_meas hg_meas]
  refine lintegral_congr fun x ↦ ?_
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (div_nonneg (gaussianWeight_pos _ _).le (pow_pos hr _).le)]

private lemma gaussianWeight_pointwise_bounds (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (r s ε t h : ℝ) (hr : 0 < r) (hs : 0 < s) (hε : 0 < ε)
    (hε_le : ε ≤ 1 / 2) (ht : 0 < t) (hh : 0 < h) (ht2 : t ^ 2 = r ^ 2 + s ^ 2)
    (hh_eq : h = r * s / t) (hη : smoothingParameter L ε ≤ s) (z : L) (x : E) :
    ENNReal.ofReal (covolume L / (t ^ finrank ℝ E * (1 + ε)) * gaussianWeight t (z : E) *
      (gaussianWeight h (x - (r / t) ^ 2 • (z : E)) / h ^ finrank ℝ E)) ≤
    ENNReal.ofReal (gaussianWeight r x / r ^ finrank ℝ E *
      (gaussianWeight s ((z : E) - x) / gaussianMass L s x)) ∧
    ENNReal.ofReal (gaussianWeight r x / r ^ finrank ℝ E *
      (gaussianWeight s ((z : E) - x) / gaussianMass L s x)) ≤
    ENNReal.ofReal (covolume L / (t ^ finrank ℝ E * (1 - ε)) * gaussianWeight t (z : E) *
      (gaussianWeight h (x - (r / t) ^ 2 • (z : E)) / h ^ finrank ℝ E)) := by
  let c : E := (r / t) ^ 2 • (z : E)
  have hc : 0 < covolume L := covolume_pos L volume
  have h1me : 0 < 1 - ε := by linarith
  have h1pe : 0 < 1 + ε := by linarith
  have hconst_pow :
      h ^ finrank ℝ E / (r ^ finrank ℝ E * s ^ finrank ℝ E) = (t ^ finrank ℝ E)⁻¹ := by
    simp only [hh_eq, div_pow, mul_pow]
    field_simp
  have hms := gaussianMass_mem_Icc_of_smoothingParameter_le L s hs ε hε hη x
  have hsq : gaussianWeight r x * gaussianWeight s ((z : E) - x) =
      gaussianWeight t (z : E) * gaussianWeight h (x - c) := by
    simpa [c, hh_eq] using gaussianWeight_mul_complete_square r s t hr hs ht ht2 (z : E) x
  have heq_prod :
      gaussianWeight r x / r ^ finrank ℝ E *
        (gaussianWeight s ((z : E) - x) / gaussianMass L s x) =
      (covolume L * (s ^ finrank ℝ E / covolume L / gaussianMass L s x) / t ^ finrank ℝ E) *
        gaussianWeight t (z : E) * (gaussianWeight h (x - c) / h ^ finrank ℝ E) := by
    have hgm := (gaussianMass_pos L s hs x).ne'
    calc
      gaussianWeight r x / r ^ finrank ℝ E *
          (gaussianWeight s ((z : E) - x) / gaussianMass L s x)
          = (gaussianWeight r x * gaussianWeight s ((z : E) - x)) /
              (r ^ finrank ℝ E * gaussianMass L s x) := by ring
      _ = (gaussianWeight t (z : E) * gaussianWeight h (x - c)) /
            (r ^ finrank ℝ E * gaussianMass L s x) := by rw [hsq]
      _ = (covolume L * (s ^ finrank ℝ E / covolume L / gaussianMass L s x) *
            (h ^ finrank ℝ E / (r ^ finrank ℝ E * s ^ finrank ℝ E))) *
            gaussianWeight t (z : E) * (gaussianWeight h (x - c) / h ^ finrank ℝ E) := by
          field_simp
      _ = _ := by rw [hconst_pow]; ring
  have hr1 : (1 + ε)⁻¹ ≤ s ^ finrank ℝ E / covolume L / gaussianMass L s x := by
    rw [le_div_iff₀ (gaussianMass_pos L s hs x), mul_comm, ← div_eq_mul_inv, div_le_iff₀ h1pe]
    exact hms.2
  have hr2 : s ^ finrank ℝ E / covolume L / gaussianMass L s x ≤ (1 - ε)⁻¹ := by
    rw [div_le_iff₀ (gaussianMass_pos L s hs x), mul_comm, ← div_eq_mul_inv, le_div_iff₀ h1me]
    exact hms.1
  have hwt : 0 ≤ gaussianWeight t (z : E) := (gaussianWeight_pos _ _).le
  have hwh : 0 ≤ gaussianWeight h (x - c) / h ^ finrank ℝ E :=
    div_nonneg (gaussianWeight_pos _ _).le (pow_pos hh _).le
  have ht_ne : (t ^ finrank ℝ E) ≠ 0 := (pow_pos ht _).ne'
  have hdiv_lb :
      covolume L / (t ^ finrank ℝ E * (1 + ε)) = covolume L * (1 + ε)⁻¹ / t ^ finrank ℝ E := by
    field_simp
  have hdiv_ub :
      covolume L * (1 - ε)⁻¹ / t ^ finrank ℝ E = covolume L / (t ^ finrank ℝ E * (1 - ε)) := by
    field_simp
  refine ⟨ENNReal.ofReal_le_ofReal ?_, ENNReal.ofReal_le_ofReal ?_⟩
  · rw [heq_prod, hdiv_lb]
    gcongr
  · rw [heq_prod, ← hdiv_ub]
    gcongr

private lemma gaussianAddDiscreteMeasure_singleton_bounds_aux (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (r s ε t h : ℝ) (hr : 0 < r) (hs : 0 < s)
    (hε : 0 < ε) (hε_le : ε ≤ 1 / 2) (ht : 0 < t) (hh : 0 < h) (ht2 : t ^ 2 = r ^ 2 + s ^ 2)
    (hh_eq : h = r * s / t) (hs_le_t : s ≤ t) (hη : smoothingParameter L ε ≤ s) (z : L) :
    ((1 - ε) / (1 + ε)) * (discreteGaussian L t ht 0 z).toReal ≤
      (gaussianAddDiscreteMeasure L r s hr hs {z}).toReal ∧
    (gaussianAddDiscreteMeasure L r s hr hs {z}).toReal ≤
      ((1 + ε) / (1 - ε)) * (discreteGaussian L t ht 0 z).toReal := by
  have hc : 0 < covolume L := covolume_pos L volume
  have h1me : 0 < 1 - ε := by linarith
  have h1pe : 0 < 1 + ε := by linarith
  have hmt := gaussianMass_mem_Icc_of_smoothingParameter_le L t ht ε hε (hη.trans hs_le_t) 0
  let c : E := (r / t) ^ 2 • (z : E)
  let wL : ℝ := covolume L / (t ^ finrank ℝ E * (1 + ε)) * gaussianWeight t (z : E)
  let wU : ℝ := covolume L / (t ^ finrank ℝ E * (1 - ε)) * gaussianWeight t (z : E)
  have hwL_nn : 0 ≤ wL :=
    mul_nonneg (div_nonneg hc.le (mul_nonneg (pow_nonneg ht.le _) h1pe.le))
      (gaussianWeight_pos _ _).le
  have hwU_nn : 0 ≤ wU :=
    mul_nonneg (div_nonneg hc.le (mul_nonneg (pow_nonneg ht.le _) h1me.le))
      (gaussianWeight_pos _ _).le
  let k (x : E) : ℝ := gaussianWeight h (x - c) / h ^ finrank ℝ E
  have hk_meas : Measurable (fun x : E ↦ ENNReal.ofReal (k x)) :=
    (((continuous_gaussianWeight h).comp
      (continuous_id.sub continuous_const)).div_const _).measurable.ennreal_ofReal
  have hk_int : (∫⁻ x : E, ENNReal.ofReal (k x) ∂volume) = 1 :=
    lintegral_gaussianWeight_shifted h hh c
  have hpt (x : E) := gaussianWeight_pointwise_bounds L r s ε t h hr hs hε hε_le ht hh ht2
    hh_eq hη z x
  have hL : ENNReal.ofReal wL ≤ gaussianAddDiscreteMeasure L r s hr hs {z} := by
    rw [gaussianAddDiscreteMeasure_singleton_eq]
    calc
      ENNReal.ofReal wL = ENNReal.ofReal wL * ∫⁻ x : E, ENNReal.ofReal (k x) ∂volume := by
            rw [hk_int, mul_one]
      _ = ∫⁻ x : E, ENNReal.ofReal (wL * k x) ∂volume := by
            rw [← lintegral_const_mul _ hk_meas]
            refine lintegral_congr fun x ↦ ?_
            rw [← ENNReal.ofReal_mul hwL_nn]
      _ ≤ _ := lintegral_mono fun x ↦ (hpt x).1
  have hU : gaussianAddDiscreteMeasure L r s hr hs {z} ≤ ENNReal.ofReal wU := by
    rw [gaussianAddDiscreteMeasure_singleton_eq]
    calc
      _ ≤ ∫⁻ x : E, ENNReal.ofReal (wU * k x) ∂volume := lintegral_mono fun x ↦ (hpt x).2
      _ = ENNReal.ofReal wU * ∫⁻ x : E, ENNReal.ofReal (k x) ∂volume := by
            rw [← lintegral_const_mul _ hk_meas]
            refine lintegral_congr fun x ↦ ?_
            rw [← ENNReal.ofReal_mul hwU_nn]
      _ = ENNReal.ofReal wU := by rw [hk_int, mul_one]
  have hL_real := ENNReal.toReal_mono (measure_ne_top _ _) hL
  have hU_real := ENNReal.toReal_mono ENNReal.ofReal_ne_top hU
  rw [ENNReal.toReal_ofReal hwL_nn] at hL_real
  rw [ENNReal.toReal_ofReal hwU_nn] at hU_real
  rw [discreteGaussian_apply_toReal, sub_zero]
  have hm_pos : 0 < gaussianMass L t 0 := gaussianMass_pos L t ht 0
  have hq_lb :
      ((1 - ε) / (1 + ε)) * (gaussianWeight t (z : E) / gaussianMass L t 0) ≤ wL := by
    rw [mul_div_assoc', div_le_iff₀ hm_pos]
    calc
      (1 - ε) / (1 + ε) * gaussianWeight t (z : E)
          = wL * (t ^ finrank ℝ E / covolume L * (1 - ε)) := by dsimp only [wL]; field_simp
      _ ≤ wL * gaussianMass L t 0 := mul_le_mul_of_nonneg_left hmt.1 hwL_nn
  have hq_ub :
      wU ≤ ((1 + ε) / (1 - ε)) * (gaussianWeight t (z : E) / gaussianMass L t 0) := by
    rw [mul_div_assoc', le_div_iff₀ hm_pos]
    calc
      wU * gaussianMass L t 0
          ≤ wU * (t ^ finrank ℝ E / covolume L * (1 + ε)) := mul_le_mul_of_nonneg_left hmt.2 hwU_nn
      _ = (1 + ε) / (1 - ε) * gaussianWeight t (z : E) := by dsimp only [wU]; field_simp
  exact ⟨hq_lb.trans hL_real, hU_real.trans hq_ub⟩

private lemma gaussianAddDiscreteMeasure_singleton_bounds
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (r s ε : ℝ) (hr : 0 < r) (hs : 0 < s) (hε : 0 < ε) (hε_le : ε ≤ 1 / 2)
    (hη : smoothingParameter L ε ≤ s) (z : L) :
    ((1 - ε) / (1 + ε)) * (discreteGaussian L (Real.sqrt (r ^ 2 + s ^ 2))
        (Real.sqrt_pos.mpr (by positivity)) 0 z).toReal ≤
      (gaussianAddDiscreteMeasure L r s hr hs {z}).toReal ∧
    (gaussianAddDiscreteMeasure L r s hr hs {z}).toReal ≤
      ((1 + ε) / (1 - ε)) * (discreteGaussian L (Real.sqrt (r ^ 2 + s ^ 2))
        (Real.sqrt_pos.mpr (by positivity)) 0 z).toReal :=
  gaussianAddDiscreteMeasure_singleton_bounds_aux L r s ε
    (Real.sqrt (r ^ 2 + s ^ 2)) (r * s / Real.sqrt (r ^ 2 + s ^ 2)) hr hs hε hε_le
    (Real.sqrt_pos.mpr (by positivity))
    (div_pos (mul_pos hr hs) (Real.sqrt_pos.mpr (by positivity)))
    (Real.sq_sqrt (by positivity)) rfl
    (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg r])) hη z

/-- PMF representation of `gaussianAddDiscreteMeasure`. -/
@[expose] def gaussianAddDiscretePMF (L : Submodule ℤ E) [DiscreteTopology L]
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s) : PMF L :=
  ⟨fun z ↦ gaussianAddDiscreteMeasure L r s hr hs {z}, by
    have _ : Countable L := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
    have hdisj : Pairwise (fun x y : L ↦ Disjoint ({x} : Set L) {y}) := fun x y hxy ↦
      Set.disjoint_singleton.mpr hxy
    have hU : (⋃ z : L, ({z} : Set L)) = Set.univ := by ext z; simp
    have htsum : ∑' z : L, gaussianAddDiscreteMeasure L r s hr hs {z} = 1 := by
      rw [← measure_iUnion hdisj (fun z ↦ measurableSet_singleton z), hU]
      exact measure_univ
    rw [← htsum]
    exact Summable.hasSum CompleteLattice.summable⟩

/-- `gaussianAddDiscretePMF` induces `gaussianAddDiscreteMeasure`. -/
theorem gaussianAddDiscretePMF_toMeasure (L : Submodule ℤ E) [DiscreteTopology L]
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    (gaussianAddDiscretePMF L r s hr hs).toMeasure =
      gaussianAddDiscreteMeasure L r s hr hs := by
  classical
  have _ : Countable L := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  ext A hA
  rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hA, PMF.toOuterMeasure_apply]
  have hdisj : Pairwise (fun x y : L ↦
      Disjoint (if x ∈ A then ({x} : Set L) else ∅) (if y ∈ A then {y} else ∅)) := by
    intro x y hxy
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [hx, hy, hxy]
  have hm : ∀ z : L, MeasurableSet (if z ∈ A then ({z} : Set L) else ∅) := fun z ↦ by
    by_cases hz : z ∈ A <;> simp [hz]
  have hU : (⋃ z : L, if z ∈ A then ({z} : Set L) else ∅) = A := by
    ext z
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨w, hw⟩; by_cases hwa : w ∈ A <;> simp_all
    · intro hza; exact ⟨z, by simp [hza]⟩
  have hts :
      (∑' z : L, Set.indicator A (⇑(gaussianAddDiscretePMF L r s hr hs)) z) =
        ∑' z : L, gaussianAddDiscreteMeasure L r s hr hs (if z ∈ A then {z} else ∅) := by
    refine tsum_congr fun z ↦ ?_
    by_cases hz : z ∈ A
    · simp only [hz, Set.indicator_of_mem, ↓reduceIte]
      rfl
    · simp only [hz, not_false_eq_true, Set.indicator_of_notMem, ↓reduceIte, measure_empty]
  rw [hts, ← measure_iUnion hdisj hm, hU]

/-- [BrakerskiLangloisPeikertRegevStehle2013] Lemma 2.10 (Peikert 2010, Thm. 3.1; half-L¹
`CloseTo` form): for `0 < ε ≤ 1 / 2` and `η_ε(L) ≤ s`, `gaussianAddDiscretePMF L r s hr hs` is
within half-L¹ statistical distance `2 * ε ≤ 8 * ε` of `discreteGaussian L √(r² + s²) ht 0`. -/
theorem closeTo_gaussianAddDiscretePMF (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (r s ε : ℝ) (hr : 0 < r) (hs : 0 < s) (hε : 0 < ε) (hε_le : ε ≤ 1 / 2)
    (hη : smoothingParameter L ε ≤ s) :
    CloseTo (gaussianAddDiscretePMF L r s hr hs)
      (discreteGaussian L (Real.sqrt (r ^ 2 + s ^ 2)) (Real.sqrt_pos.mpr (by positivity)) 0)
      (ENNReal.ofReal (8 * ε)) := by
  let t := Real.sqrt (r ^ 2 + s ^ 2)
  have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
  let Q := discreteGaussian L t ht 0
  let P := gaussianAddDiscretePMF L r s hr hs
  have h2_le_8 : ENNReal.ofReal (2 * ε) ≤ ENNReal.ofReal (8 * ε) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  refine CloseTo.mono ?_ h2_le_8
  refine CloseTo.symm ?_
  rw [closeTo_iff_tsum_tsub_le]
  have hpt (z : L) : Q z - P z ≤ ENNReal.ofReal (2 * ε) * Q z := by
    have hlb := (gaussianAddDiscreteMeasure_singleton_bounds L r s ε hr hs hε hε_le hη z).1
    have hP_ne : P z ≠ ⊤ := PMF.apply_ne_top P z
    have hQ_ne : Q z ≠ ⊤ := PMF.apply_ne_top Q z
    have hdiff : (Q z).toReal - (P z).toReal ≤ 2 * ε * (Q z).toReal := by
      have hratio : 1 - (1 - ε) / (1 + ε) ≤ 2 * ε := by
        have h1pe : 0 < 1 + ε := by linarith
        rw [one_sub_div h1pe.ne']
        have hnum : 1 + ε - (1 - ε) = 2 * ε := by ring
        rw [hnum, div_le_iff₀ h1pe]
        nlinarith
      have hQ_nn : 0 ≤ (Q z).toReal := ENNReal.toReal_nonneg
      calc
        (Q z).toReal - (P z).toReal ≤ (Q z).toReal - (1 - ε) / (1 + ε) * (Q z).toReal :=
          sub_le_sub_left hlb _
        _ = (1 - (1 - ε) / (1 + ε)) * (Q z).toReal := by ring
        _ ≤ 2 * ε * (Q z).toReal := mul_le_mul_of_nonneg_right hratio hQ_nn
    rcases le_total (Q z) (P z) with hle | hle
    · simp [tsub_eq_zero_of_le hle]
    · have hle_real : (P z).toReal ≤ (Q z).toReal := ENNReal.toReal_mono hQ_ne hle
      rw [← ENNReal.ofReal_toReal hQ_ne, ← ENNReal.ofReal_toReal hP_ne,
        ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hdiff
  calc
    ∑' z : L, (Q z - P z) ≤ ∑' z : L, ENNReal.ofReal (2 * ε) * Q z := tsum_le_tsum hpt
    _ = ENNReal.ofReal (2 * ε) * ∑' z : L, Q z := ENNReal.tsum_mul_left
    _ = ENNReal.ofReal (2 * ε) := by rw [Q.tsum_coe, mul_one]

/-- [BrakerskiLangloisPeikertRegevStehle2013] Lemma 2.10 (Peikert 2010, Thm. 3.1; full-L¹
`tvDist` form): `tvDist` between `gaussianAddDiscreteMeasure` and `discreteGaussian` is at most
`16 * ε`. -/
theorem tvDist_gaussianAddDiscreteMeasure_le (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (r s ε : ℝ) (hr : 0 < r) (hs : 0 < s) (hε : 0 < ε) (hε_le : ε ≤ 1 / 2)
    (hη : smoothingParameter L ε ≤ s) :
    tvDist (gaussianAddDiscreteMeasure L r s hr hs)
      (discreteGaussian L (Real.sqrt (r ^ 2 + s ^ 2))
        (Real.sqrt_pos.mpr (by positivity)) 0).toMeasure ≤ 16 * ε := by
  rw [← gaussianAddDiscretePMF_toMeasure L r s hr hs]
  have hclose := closeTo_gaussianAddDiscretePMF L r s ε hr hs hε hε_le hη
  simpa only [show 2 * (8 * ε) = 16 * ε by ring] using
    (closeTo_ofReal_iff_tvDist_le (by positivity)).mp hclose

end PeikertCoupling

end Cslib.Crypto.LWE.CompositeNormalForm
