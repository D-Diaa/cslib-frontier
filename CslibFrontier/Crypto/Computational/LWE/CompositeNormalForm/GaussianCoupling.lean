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
([BrakerskiLangloisPeikertRegevStehle2013], Lemma 2.5 & Lemma 2.10, p. 7).

## Main definitions

* `Cslib.Crypto.LWE.CompositeNormalForm.continuousGaussianMeasure`: continuous spherical Gaussian
  measure `volume.withDensity (gaussianWeight r / r ^ finrank ℝ E)` on `E`.
* `Cslib.Crypto.LWE.CompositeNormalForm.gaussianAddDiscreteMeasure`: the `Measure L` formed by
  sampling continuous `x ~ D_r` and then `z ~ discreteGaussian L s x` (equivalently `x + y` with
  `y ← D_{L - x, s}`).
* `Cslib.Crypto.LWE.CompositeNormalForm.gaussianAddDiscretePMF`: `PMF` representation of
  `gaussianAddDiscreteMeasure`.

## Main results

* `Cslib.Crypto.LWE.CompositeNormalForm.smoothingParameter_gridLattice_le`: specialization of
  [GentryPeikertVaikuntanathan2008] Lemma 3.1 / [BrakerskiLangloisPeikertRegevStehle2013]
  Lemma 2.5 to `gridLattice n q = (1 / q) ℤⁿ`, giving
  `smoothingParameter (gridLattice n q) ε ≤ √(ln (2 n (1 + 1 / ε)) / π) / q` for `n, q ≥ 1`.
* `Cslib.Crypto.LWE.CompositeNormalForm.closeTo_gaussianAddDiscretePMF` and
  `Cslib.Crypto.LWE.CompositeNormalForm.tvDist_gaussianAddDiscreteMeasure_le`:
  Peikert (2010, Theorem 3.1) / [BrakerskiLangloisPeikertRegevStehle2013] Lemma 2.10: for `0 < ε`
  and `smoothingParameter L ε ≤ s`, `gaussianAddDiscreteMeasure L r s hr hs` is within half-L¹
  statistical distance `2 * ε ≤ 8 * ε` (full-L¹ `tvDist ≤ 4 * ε ≤ 16 * ε`) of
  `discreteGaussian L √(r² + s²) ht 0`. (The source restricts to `ε ≤ 1 / 2`, where the bound is
  nontrivial; the lower-bound proof requires only `0 < ε`.)

## References

* [BrakerskiLangloisPeikertRegevStehle2013], Lemma 2.5 and Lemma 2.10 (p. 7, citing
  [GentryPeikertVaikuntanathan2008] Lemma 3.1 and Peikert 2010, Theorem 3.1).
-/

public section

noncomputable section

namespace Cslib.Crypto.LWE.CompositeNormalForm

open MeasureTheory ProbabilityTheory Module ZLattice Cslib.Crypto.SIS.MR07 Cslib.Probability
open scoped BigOperators ENNReal RealInnerProductSpace

section GridSmoothingParameter

private lemma successiveMinimum_intLattice_one_le_one (n : ℕ) :
    successiveMinimum (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) n ≤ 1 := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  refine successiveMinimum_le_of_linearIndependent b.toBasis.linearIndependent (fun j ↦ ?_)
    zero_le_one (fun j ↦ (b.orthonormal.norm_eq_one j).le)
  refine Submodule.subset_span ⟨j, ?_⟩
  ext i
  simp [b, intCol, EuclideanSpace.basisFun_apply, Matrix.one_apply, eq_comm]

/-- [GentryPeikertVaikuntanathan2008] Lemma 3.1 / [BrakerskiLangloisPeikertRegevStehle2013]
Lemma 2.5 specialized to `gridLattice n q = (1 / q) ℤⁿ` for `n, q ≥ 1`:
`η_ε((1 / q) ℤⁿ) ≤ √(ln (2 n (1 + 1 / ε)) / π) / q`. -/
theorem smoothingParameter_gridLattice_le (n q : ℕ) [NeZero n] [NeZero q] {ε : ℝ}
    (hε : 0 < ε) :
    smoothingParameter (gridLattice n q) ε ≤
      Real.sqrt (Real.log (2 * (n : ℝ) * (1 + 1 / ε)) / Real.pi) / (q : ℝ) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (hfin ▸ NeZero.pos n)
  let L1 : Submodule ℤ (EuclideanSpace ℝ (Fin n)) := intLattice (1 : Matrix (Fin n) (Fin n) ℤ)
  have : DiscreteTopology L1 := discreteTopology_intLattice 1
  have : IsZLattice ℝ L1 := isZLattice_intLattice (by simp)
  have hsm := smoothingParameter_le_sqrt_log_mul_successiveMinimum L1 ε hε
  rw [hfin] at hsm
  have hsm1 := hsm.trans <| mul_le_of_le_one_right (Real.sqrt_nonneg _)
    (successiveMinimum_intLattice_one_le_one n)
  rw [Cslib.Crypto.LWE.ModulusSwitch.smoothingParameter_gridLattice q hε, inv_mul_eq_div]
  gcongr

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

private instance countable_discreteSubmodule (L : Submodule ℤ E) [DiscreteTopology L] :
    Countable L :=
  TopologicalSpace.separableSpace_iff_countable.mp inferInstance

/-- Measurability of the map `x ↦ (discreteGaussian L s hs x).toMeasure` into `Measure L`. -/
lemma measurable_discreteGaussian_toMeasure (L : Submodule ℤ E) [DiscreteTopology L]
    (s : ℝ) (hs : 0 < s) :
    Measurable (fun x : E ↦ (discreteGaussian L s hs x).toMeasure) := by
  classical
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  have hdisj (x : E) : (discreteGaussian L s hs x).toMeasure A =
      ∑' z : L, if z ∈ A then discreteGaussian L s hs x z else 0 := by
    rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hA, PMF.toOuterMeasure_apply]
    exact tsum_congr fun z ↦ Set.indicator_apply A _ z
  simp_rw [hdisj, tsum_eq_iSup_sum]
  refine Measurable.iSup fun F ↦ Finset.measurable_sum F fun z _ ↦ ?_
  by_cases hz : z ∈ A
  · simp only [hz, ↓reduceIte, discreteGaussian_apply]
    exact (((continuous_gaussianWeight s).comp
      (continuous_const.sub continuous_id)).measurable.ennreal_ofReal).div
      (continuous_gaussianMass L s hs).measurable.ennreal_ofReal
  · simp [hz]

instance isProbabilityMeasure_gaussianAddDiscreteMeasure (L : Submodule ℤ E) [DiscreteTopology L]
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    IsProbabilityMeasure (gaussianAddDiscreteMeasure L r s hr hs) := by
  have : IsProbabilityMeasure (continuousGaussianMeasure (E := E) r) :=
    isProbabilityMeasure_gaussianWeight (E := E) r hr
  refine ⟨?_⟩
  rw [gaussianAddDiscreteMeasure, Measure.bind_apply MeasurableSet.univ
    (measurable_discreteGaussian_toMeasure L s hs).aemeasurable]
  simp [measure_univ]

private lemma lintegral_gaussianWeight_shifted (h : ℝ) (hh : 0 < h) (c : E) :
    (∫⁻ x : E, ENNReal.ofReal (gaussianWeight h (x - c) / h ^ finrank ℝ E) ∂volume) = 1 := by
  have : IsProbabilityMeasure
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
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton z), discreteGaussian_apply,
    ← ENNReal.ofReal_div_of_pos (gaussianMass_pos L s hs _), continuousGaussianMeasure]
  have hf : Measurable fun x : E ↦ ENNReal.ofReal (gaussianWeight r x / r ^ finrank ℝ E) :=
    ((continuous_gaussianWeight r).div_const _).measurable.ennreal_ofReal
  have hg : Measurable fun x : E ↦
      ENNReal.ofReal (gaussianWeight s ((z : E) - x) / gaussianMass L s x) :=
    (((continuous_gaussianWeight s).comp (continuous_const.sub continuous_id)).div
      (continuous_gaussianMass L s hs)
      fun x ↦ (gaussianMass_pos L s hs x).ne').measurable.ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul volume hf hg]
  exact lintegral_congr fun x ↦
    (ENNReal.ofReal_mul (div_nonneg (gaussianWeight_pos _ _).le (pow_pos hr _).le)).symm

private lemma gaussianAddDiscreteMeasure_singleton_ge (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (r s ε : ℝ) (hr : 0 < r) (hs : 0 < s) (hε : 0 < ε)
    (hη : smoothingParameter L ε ≤ s) (z : L) :
    ((1 - ε) / (1 + ε)) * (discreteGaussian L (Real.sqrt (r ^ 2 + s ^ 2))
        (Real.sqrt_pos.mpr (by positivity)) 0 z).toReal ≤
      (gaussianAddDiscreteMeasure L r s hr hs {z}).toReal := by
  set t := Real.sqrt (r ^ 2 + s ^ 2)
  set h := r * s / t
  have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have hh : 0 < h := by positivity
  have ht2 : t ^ 2 = r ^ 2 + s ^ 2 := Real.sq_sqrt (by positivity)
  have hc : 0 < covolume L := covolume_pos L volume
  set c : E := (r / t) ^ 2 • (z : E)
  set wL : ℝ := covolume L / (t ^ finrank ℝ E * (1 + ε)) * gaussianWeight t (z : E)
  have hwL_nn : 0 ≤ wL := mul_nonneg (by positivity) (gaussianWeight_pos _ _).le
  set k : E → ℝ := fun x ↦ gaussianWeight h (x - c) / h ^ finrank ℝ E
  have hk_meas : Measurable (fun x : E ↦ ENNReal.ofReal (k x)) :=
    (((continuous_gaussianWeight h).comp
      (continuous_id.sub continuous_const)).div_const _).measurable.ennreal_ofReal
  have hpt (x : E) : ENNReal.ofReal (wL * k x) ≤
      ENNReal.ofReal (gaussianWeight r x / r ^ finrank ℝ E *
        (gaussianWeight s ((z : E) - x) / gaussianMass L s x)) := by
    refine ENNReal.ofReal_le_ofReal ?_
    have hms' : gaussianMass L s x * covolume L ≤ s ^ finrank ℝ E * (1 + ε) := by
      have := (gaussianMass_mem_Icc_of_smoothingParameter_le L s hs ε hε hη x).2
      rw [div_mul_eq_mul_div, le_div_iff₀ hc] at this
      exact this
    have hpow : h ^ finrank ℝ E = r ^ finrank ℝ E * s ^ finrank ℝ E / t ^ finrank ℝ E := by
      simp [h, div_pow, mul_pow]
    dsimp only [wL, k]
    rw [hpow, ← mul_div_mul_comm, gaussianWeight_mul_complete_square r s t hr hs ht ht2 (z : E) x]
    change covolume L / (t ^ finrank ℝ E * (1 + ε)) * gaussianWeight t (z : E) *
        (gaussianWeight h (x - c) / (r ^ finrank ℝ E * s ^ finrank ℝ E / t ^ finrank ℝ E)) ≤
      gaussianWeight t (z : E) * gaussianWeight h (x - c) / (r ^ finrank ℝ E * gaussianMass L s x)
    have hgm := gaussianMass_pos L s hs x
    have hlhs : covolume L volume / (t ^ finrank ℝ E * (1 + ε)) * gaussianWeight t (z : E) *
        (gaussianWeight h (x - c) / (r ^ finrank ℝ E * s ^ finrank ℝ E / t ^ finrank ℝ E)) =
        gaussianWeight t (z : E) * gaussianWeight h (x - c) * covolume L volume /
          (r ^ finrank ℝ E * (s ^ finrank ℝ E * (1 + ε))) := by field_simp
    rw [hlhs, div_le_div_iff₀ (by positivity) (by positivity)]
    have hw : 0 ≤ gaussianWeight t (z : E) * gaussianWeight h (x - c) * r ^ finrank ℝ E :=
      mul_nonneg (mul_nonneg (gaussianWeight_pos _ _).le (gaussianWeight_pos _ _).le)
        (by positivity)
    linarith [mul_le_mul_of_nonneg_left hms' hw]
  have hL : ENNReal.ofReal wL ≤ gaussianAddDiscreteMeasure L r s hr hs {z} := by
    rw [gaussianAddDiscreteMeasure_singleton_eq, ← mul_one (ENNReal.ofReal wL),
      ← lintegral_gaussianWeight_shifted h hh c, ← lintegral_const_mul _ hk_meas]
    refine lintegral_mono fun x ↦ ?_
    rw [← ENNReal.ofReal_mul hwL_nn]
    exact hpt x
  have hL_real : wL ≤ (gaussianAddDiscreteMeasure L r s hr hs {z}).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hL
  have hmt := (gaussianMass_mem_Icc_of_smoothingParameter_le L t ht ε hε
    (hη.trans (Real.le_sqrt_of_sq_le (by nlinarith))) 0).1
  rw [discreteGaussian_apply_toReal, sub_zero]
  refine le_trans ?_ hL_real
  rw [mul_div_assoc', div_le_iff₀ (gaussianMass_pos L t ht 0)]
  refine (mul_le_mul_of_nonneg_left hmt hwL_nn).trans' (le_of_eq ?_)
  dsimp only [wL]
  change (1 - ε) / (1 + ε) * gaussianWeight t (z : E) = _
  field_simp

/-- PMF representation of `gaussianAddDiscreteMeasure`. -/
@[expose] def gaussianAddDiscretePMF (L : Submodule ℤ E) [DiscreteTopology L]
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s) : PMF L :=
  ⟨fun z ↦ gaussianAddDiscreteMeasure L r s hr hs {z}, by
    have hU : (⋃ z : L, ({z} : Set L)) = Set.univ := by ext z; simp
    have htsum : ∑' z : L, gaussianAddDiscreteMeasure L r s hr hs {z} = 1 := by
      rw [← measure_iUnion (fun x y h ↦ Set.disjoint_singleton.mpr h) measurableSet_singleton, hU]
      exact measure_univ
    exact htsum ▸ Summable.hasSum CompleteLattice.summable⟩

/-- `gaussianAddDiscretePMF` induces `gaussianAddDiscreteMeasure`. -/
theorem gaussianAddDiscretePMF_toMeasure (L : Submodule ℤ E) [DiscreteTopology L]
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    (gaussianAddDiscretePMF L r s hr hs).toMeasure =
      gaussianAddDiscreteMeasure L r s hr hs := by
  classical
  ext A hA
  rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hA, PMF.toOuterMeasure_apply]
  have hts :
      (∑' z : L, Set.indicator A (⇑(gaussianAddDiscretePMF L r s hr hs)) z) =
        ∑' z : L, gaussianAddDiscreteMeasure L r s hr hs (if z ∈ A then {z} else ∅) := by
    refine tsum_congr fun z ↦ ?_
    by_cases hz : z ∈ A
    · simp only [hz, Set.indicator_of_mem, ↓reduceIte]
      rfl
    · simp [hz]
  rw [hts, ← measure_iUnion]
  · congr 1
    ext z
    simp
  · intro x y hxy
    dsimp only [Function.onFun]
    by_cases hx : x ∈ A
    · by_cases hy : y ∈ A <;> simp [hx, hy, hxy]
    · simp [hx]
  · intro z
    split_ifs
    · exact measurableSet_singleton z
    · exact MeasurableSet.empty

/-- [BrakerskiLangloisPeikertRegevStehle2013] Lemma 2.10 (Peikert 2010, Thm. 3.1; half-L¹
`CloseTo` form): for `0 < ε` and `η_ε(L) ≤ s`, `gaussianAddDiscretePMF L r s hr hs` is within
half-L¹ statistical distance `2 * ε ≤ 8 * ε` of `discreteGaussian L √(r² + s²) ht 0`. -/
theorem closeTo_gaussianAddDiscretePMF (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (r s ε : ℝ) (hr : 0 < r) (hs : 0 < s) (hε : 0 < ε)
    (hη : smoothingParameter L ε ≤ s) :
    CloseTo (gaussianAddDiscretePMF L r s hr hs)
      (discreteGaussian L (Real.sqrt (r ^ 2 + s ^ 2)) (Real.sqrt_pos.mpr (by positivity)) 0)
      (ENNReal.ofReal (8 * ε)) := by
  let t := Real.sqrt (r ^ 2 + s ^ 2)
  let Q := discreteGaussian L t (Real.sqrt_pos.mpr (by positivity)) 0
  let P := gaussianAddDiscretePMF L r s hr hs
  have hle : ENNReal.ofReal (2 * ε) ≤ ENNReal.ofReal (8 * ε) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  refine CloseTo.mono (CloseTo.symm ?_) hle
  rw [closeTo_iff_tsum_tsub_le]
  have hpt (z : L) : Q z - P z ≤ ENNReal.ofReal (2 * ε) * Q z := by
    have hlb : ((1 - ε) / (1 + ε)) * (Q z).toReal ≤ (P z).toReal :=
      gaussianAddDiscreteMeasure_singleton_ge L r s ε hr hs hε hη z
    have hratio : 1 - (1 - ε) / (1 + ε) ≤ 2 * ε := by
      rw [one_sub_div (by positivity), div_le_iff₀ (by positivity)]
      nlinarith
    have hdiff : (Q z).toReal - (P z).toReal ≤ 2 * ε * (Q z).toReal := by
      have h1 := mul_le_mul_of_nonneg_right hratio (ENNReal.toReal_nonneg (a := Q z))
      linarith
    rcases le_total (Q z) (P z) with hle | _
    · simp [tsub_eq_zero_of_le hle]
    · rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top Q z),
        ← ENNReal.ofReal_toReal (PMF.apply_ne_top P z),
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
    [IsZLattice ℝ L] (r s ε : ℝ) (hr : 0 < r) (hs : 0 < s) (hε : 0 < ε)
    (hη : smoothingParameter L ε ≤ s) :
    tvDist (gaussianAddDiscreteMeasure L r s hr hs)
      (discreteGaussian L (Real.sqrt (r ^ 2 + s ^ 2))
        (Real.sqrt_pos.mpr (by positivity)) 0).toMeasure ≤ 16 * ε := by
  rw [← gaussianAddDiscretePMF_toMeasure L r s hr hs]
  simpa only [show 2 * (8 * ε) = 16 * ε by ring] using
    (closeTo_ofReal_iff_tvDist_le (by positivity)).mp
      (closeTo_gaussianAddDiscretePMF L r s ε hr hs hε hη)

end PeikertCoupling

end Cslib.Crypto.LWE.CompositeNormalForm
