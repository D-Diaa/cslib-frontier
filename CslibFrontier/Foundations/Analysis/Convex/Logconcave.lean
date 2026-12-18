/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Real
import CslibFrontier.Foundations.Probability.Gaussian.LipschitzConcentration
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Geometry of log-concave functions

This module formalizes log-concave functions on real vector spaces and their core geometric
properties from Lovász–Vempala [LovaszVempala2007] (author-hosted March 2005 version, §§2.1, 5.1,
5.2, and 5.4):

* `Cslib.ForMathlib.Analysis.IsLogconcave`: nonnegative `f : E → ℝ` satisfying
  `f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) • x + t • y)` for all `x, y` and `t ∈ [0, 1]`, equivalent
  to convexity of `Function.support f` together with concavity of `Real.log ∘ f` on it.
* Closure under nonnegative scalar multiplication, products, pointwise minima, restriction to
  convex sets, precomposition with affine maps, and automatic null-measurability with respect to
  additive Haar measures in finite dimensions.
* Theorem 5.1 (via `MeasureTheory.prekopa_leindler`, imported privately): log-concavity is
  preserved by marginals, convolutions, convex-set translates, multivariate distribution functions
  `z ↦ ∫ x in Set.Iic z, f x`, exponential-scale superlevel volumes
  `u ↦ μ.real {x | Real.exp u ≤ f x}`, and pushforwards under surjective affine maps.
* Exponential tail decay for integrable 1D log-concave functions and existence of the centroid
  `∫ x, f x • x ∂μ` in finite dimensions.
* Lemma 5.4 and Lemma 5.12 (Grünbaum's inequality): every closed halfspace containing the centroid
  of a log-concave probability density has probability at least `Real.exp (-1)`.

All theorems about integration and measure are stated for arbitrary finite-dimensional real normed
spaces equipped with additive Haar measures, without requiring an inner product structure.

## Main definitions

* `Cslib.ForMathlib.Analysis.IsLogconcave`: log-concavity of a real-valued function on a real
  module.

## Main results

* `Cslib.ForMathlib.Analysis.isLogconcave_iff_convex_support_concaveOn_log`: equivalence with
  convex support and concavity of `Real.log ∘ f` on the support ([LovaszVempala2007], §2.1, p. 3).
* `Cslib.ForMathlib.Analysis.IsLogconcave.marginal`: log-concavity of marginals
  ([LovaszVempala2007], Theorem 5.1, p. 14).
* `Cslib.ForMathlib.Analysis.IsLogconcave.convolution`: log-concavity of convolutions of integrable
  log-concave functions ([LovaszVempala2007], Theorem 5.1, p. 14).
* `Cslib.ForMathlib.Analysis.IsLogconcave.setIntegral_Iic`: log-concavity of the distribution
  function `z ↦ ∫ x in Set.Iic z, f x ∂μ` ([LovaszVempala2007], Theorem 5.1, pp. 13–14).
* `Cslib.ForMathlib.Analysis.IsLogconcave.exists_density_map_affineMap`: pushforward of a
  log-concave measure under a surjective affine map admits an integrable log-concave density.
* `Cslib.ForMathlib.Analysis.IsLogconcave.exists_exp_decay`: global exponential decay of integrable
  1D log-concave functions.
* `Cslib.ForMathlib.Analysis.IsLogconcave.exp_neg_one_le_setIntegral_Iic_mean` and
  `Cslib.ForMathlib.Analysis.IsLogconcave.exp_neg_one_le_setIntegral_Ici_mean`: 1D halfline lower
  bound `Real.exp (-1)` at the mean ([LovaszVempala2007], Lemma 5.4, p. 16).
* `Cslib.ForMathlib.Analysis.IsLogconcave.exp_neg_one_le_setIntegral_halfspace`: finite-dimensional
  halfspace lower bound `Real.exp (-1)` around the centroid ([LovaszVempala2007], Lemma 5.12,
  p. 24).

## References

* [LovaszVempala2007] L. Lovász and S. Vempala, *The Geometry of Logconcave Functions and Sampling
  Algorithms*, *Random Structures & Algorithms* 30(3), 307–358, 2007 (author-hosted March 2005
  version, §§2.1, 5.1, 5.2, 5.4).
-/

public section

open MeasureTheory Real Set Filter Topology
open scoped ENNReal NNReal Pointwise

namespace Cslib.ForMathlib.Analysis

section Basic

variable {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

/-- A function `f : E → ℝ` is *log-concave* if it is nonnegative and satisfies
`f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) • x + t • y)` for all `x, y : E` and `t ∈ Set.Icc 0 1`
([LovaszVempala2007], §2.1, p. 3, written with `α = 1 - t`). -/
structure IsLogconcave (f : E → ℝ) : Prop where
  /-- A log-concave function takes nonnegative values. -/
  nonneg : ∀ x, 0 ≤ f x
  /-- Pointwise geometric-mean inequality along every line segment. -/
  rpow_mul_le : ∀ x y, ∀ t ∈ Icc (0 : ℝ) 1, f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) • x + t • y)

private theorem isLogconcave_of_Ioo {f : E → ℝ} (hnn : ∀ x, 0 ≤ f x)
    (h : ∀ x y, ∀ t ∈ Ioo (0 : ℝ) 1, f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) • x + t • y)) :
    IsLogconcave f := by
  refine ⟨hnn, fun x y t ht => ?_⟩
  rcases ht.1.eq_or_lt with rfl | ht0
  · simp
  rcases ht.2.eq_or_lt with rfl | ht1
  · simp
  exact h x y t ⟨ht0, ht1⟩

private theorem isLogconcave_zero : IsLogconcave (fun _ : E => (0 : ℝ)) :=
  isLogconcave_of_Ioo (fun _ => le_rfl) fun _ _ t ht => by
    rw [zero_rpow (sub_pos.2 ht.2).ne', zero_mul]

/-- A nonnegative function is log-concave iff its support is convex and `Real.log ∘ f` is concave on
its support ([LovaszVempala2007], §2.1, p. 3). -/
theorem isLogconcave_iff_convex_support_concaveOn_log {f : E → ℝ} :
    IsLogconcave f ↔ (∀ x, 0 ≤ f x) ∧ Convex ℝ (Function.support f) ∧
      ConcaveOn ℝ (Function.support f) (fun x => log (f x)) := by
  constructor
  · intro hf
    have hpos {x : E} (hx : x ∈ Function.support f) : 0 < f x :=
      lt_of_le_of_ne (hf.nonneg x) (Ne.symm hx)
    have hsupp : Convex ℝ (Function.support f) := by
      intro x hx y hy a b ha hb hab
      have hle := hf.rpow_mul_le x y b ⟨hb, by linarith⟩
      rw [show 1 - b = a by linarith] at hle
      exact (lt_of_lt_of_le (mul_pos (rpow_pos_of_pos (hpos hx) a) (rpow_pos_of_pos (hpos hy) b))
        hle).ne'
    refine ⟨hf.nonneg, hsupp, hsupp, fun x hx y hy a b ha hb hab => ?_⟩
    have hle := hf.rpow_mul_le x y b ⟨hb, by linarith⟩
    rw [show 1 - b = a by linarith] at hle
    have hl := log_le_log (mul_pos (rpow_pos_of_pos (hpos hx) a) (rpow_pos_of_pos (hpos hy) b)) hle
    rwa [log_mul (rpow_pos_of_pos (hpos hx) a).ne' (rpow_pos_of_pos (hpos hy) b).ne',
      log_rpow (hpos hx), log_rpow (hpos hy)] at hl
  · rintro ⟨hnn, hsupp, hconc⟩
    refine isLogconcave_of_Ioo hnn fun x y t ht => ?_
    have h1 : 0 < 1 - t := sub_pos.2 ht.2
    rcases (hnn x).eq_or_lt with hx0 | hx
    · rw [← hx0, zero_rpow h1.ne', zero_mul]
      exact hnn _
    rcases (hnn y).eq_or_lt with hy0 | hy
    · rw [← hy0, zero_rpow ht.1.ne', mul_zero]
      exact hnn _
    have hlog := hconc.2 hx.ne' hy.ne' h1.le ht.1.le (sub_add_cancel 1 t)
    have hmem := hsupp hx.ne' hy.ne' h1.le ht.1.le (sub_add_cancel 1 t)
    have hxy : 0 < f ((1 - t) • x + t • y) := lt_of_le_of_ne (hnn _) (Ne.symm hmem)
    rw [← log_le_log_iff (mul_pos (rpow_pos_of_pos hx _) (rpow_pos_of_pos hy _)) hxy,
      log_mul (rpow_pos_of_pos hx _).ne' (rpow_pos_of_pos hy _).ne', log_rpow hx, log_rpow hy]
    simpa [smul_eq_mul] using hlog

/-- Every superlevel set `{x | c ≤ f x}` of a log-concave function is convex
([LovaszVempala2007], §2.1, p. 4). -/
theorem IsLogconcave.convex_superlevel {f : E → ℝ} (hf : IsLogconcave f) (c : ℝ) :
    Convex ℝ {x | c ≤ f x} := by
  intro x hx y hy a b ha hb hab
  rcases le_or_gt c 0 with hc | hc
  · exact hc.trans (hf.nonneg _)
  have hle := hf.rpow_mul_le x y b ⟨hb, by linarith⟩
  rw [show 1 - b = a by linarith] at hle
  calc c = c ^ (a + b) := by rw [hab, rpow_one]
    _ = c ^ a * c ^ b := rpow_add hc a b
    _ ≤ f x ^ a * f y ^ b := mul_le_mul (rpow_le_rpow hc.le hx ha) (rpow_le_rpow hc.le hy hb)
        (rpow_nonneg hc.le _) (rpow_nonneg (hf.nonneg x) _)
    _ ≤ f (a • x + b • y) := hle

/-- Restricting a log-concave function to a convex set preserves log-concavity. -/
theorem IsLogconcave.indicator {f : E → ℝ} (hf : IsLogconcave f) {s : Set E} (hs : Convex ℝ s) :
    IsLogconcave (s.indicator f) := by
  refine isLogconcave_of_Ioo (fun x => Set.indicator_nonneg (fun y _ => hf.nonneg y) x)
    fun x y t ht => ?_
  by_cases hx : x ∈ s
  · by_cases hy : y ∈ s
    · simp only [indicator_of_mem hx, indicator_of_mem hy,
        indicator_of_mem (hs hx hy (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t))]
      exact hf.rpow_mul_le x y t ⟨ht.1.le, ht.2.le⟩
    · rw [indicator_of_notMem hy, zero_rpow ht.1.ne', mul_zero]
      exact Set.indicator_nonneg (fun z _ => hf.nonneg z) _
  · rw [indicator_of_notMem hx, zero_rpow (sub_pos.2 ht.2).ne', zero_mul]
    exact Set.indicator_nonneg (fun z _ => hf.nonneg z) _

/-- The indicator of a convex set times `exp ∘ g` for a concave function `g` is log-concave. -/
theorem isLogconcave_indicator_exp {s : Set E} {g : E → ℝ} (hg : ConcaveOn ℝ s g) :
    IsLogconcave (s.indicator (fun x => exp (g x))) := by
  refine isLogconcave_iff_convex_support_concaveOn_log.2 ?_
  have hsupp : Function.support (s.indicator (fun x => exp (g x))) = s := by
    ext x
    by_cases hx : x ∈ s <;> simp [hx, (exp_pos _).ne']
  rw [hsupp]
  exact ⟨fun x => indicator_nonneg (fun _ _ => (exp_pos _).le) x, hg.1,
    hg.congr fun x hx => by simp [hx]⟩

private theorem isLogconcave_indicator_one {s : Set E} (hs : Convex ℝ s) :
    IsLogconcave (s.indicator (fun _ => (1 : ℝ))) := by
  simpa using isLogconcave_indicator_exp (g := fun _ => (0 : ℝ)) (concaveOn_const 0 hs)

/-- Scaling a log-concave function by a nonnegative constant preserves log-concavity. -/
theorem IsLogconcave.const_mul {f : E → ℝ} (hf : IsLogconcave f) {c : ℝ} (hc : 0 ≤ c) :
    IsLogconcave (fun x => c * f x) := by
  refine isLogconcave_of_Ioo (fun x => mul_nonneg hc (hf.nonneg x)) fun x y t ht => ?_
  rw [mul_rpow hc (hf.nonneg x), mul_rpow hc (hf.nonneg y), mul_mul_mul_comm]
  rcases hc.eq_or_lt with rfl | hc'
  · rw [zero_rpow (sub_pos.2 ht.2).ne', zero_mul, zero_mul, zero_mul]
  rw [← rpow_add hc', sub_add_cancel, rpow_one]
  exact mul_le_mul_of_nonneg_left (hf.rpow_mul_le x y t ⟨ht.1.le, ht.2.le⟩) hc

/-- The pointwise product of two log-concave functions is log-concave
([LovaszVempala2007], §5.1, p. 14). -/
theorem IsLogconcave.mul {f g : E → ℝ} (hf : IsLogconcave f) (hg : IsLogconcave g) :
    IsLogconcave (fun x => f x * g x) := by
  refine ⟨fun x => mul_nonneg (hf.nonneg x) (hg.nonneg x), fun x y t ht => ?_⟩
  rw [mul_rpow (hf.nonneg x) (hg.nonneg x), mul_rpow (hf.nonneg y) (hg.nonneg y),
    mul_mul_mul_comm]
  exact mul_le_mul (hf.rpow_mul_le x y t ht) (hg.rpow_mul_le x y t ht)
    (mul_nonneg (rpow_nonneg (hg.nonneg x) _) (rpow_nonneg (hg.nonneg y) _)) (hf.nonneg _)

/-- The pointwise minimum of two log-concave functions is log-concave
([LovaszVempala2007], §5.1, p. 14). -/
theorem IsLogconcave.min {f g : E → ℝ} (hf : IsLogconcave f) (hg : IsLogconcave g) :
    IsLogconcave (fun x => min (f x) (g x)) := by
  refine ⟨fun x => le_min (hf.nonneg x) (hg.nonneg x), fun x y t ht => ?_⟩
  have h1 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  refine le_min ?_ ?_
  · exact (mul_le_mul (rpow_le_rpow (le_min (hf.nonneg x) (hg.nonneg x)) (min_le_left _ _) h1)
      (rpow_le_rpow (le_min (hf.nonneg y) (hg.nonneg y)) (min_le_left _ _) ht.1)
      (rpow_nonneg (le_min (hf.nonneg y) (hg.nonneg y)) _) (rpow_nonneg (hf.nonneg x) _)).trans
      (hf.rpow_mul_le x y t ht)
  · exact (mul_le_mul (rpow_le_rpow (le_min (hf.nonneg x) (hg.nonneg x)) (min_le_right _ _) h1)
      (rpow_le_rpow (le_min (hf.nonneg y) (hg.nonneg y)) (min_le_right _ _) ht.1)
      (rpow_nonneg (le_min (hf.nonneg y) (hg.nonneg y)) _) (rpow_nonneg (hg.nonneg x) _)).trans
      (hg.rpow_mul_le x y t ht)

/-- Precomposing a log-concave function with an affine map preserves log-concavity. -/
theorem IsLogconcave.comp_affineMap {E' F' : Type*} [AddCommGroup E'] [Module ℝ E']
    [AddCommGroup F'] [Module ℝ F'] {f : F' → ℝ} (hf : IsLogconcave f) (φ : E' →ᵃ[ℝ] F') :
    IsLogconcave (f ∘ φ) := by
  refine ⟨fun x => hf.nonneg (φ x), fun x y t ht => ?_⟩
  have hmap : φ ((1 - t) • x + t • y) = (1 - t) • φ x + t • φ y := by
    simpa [AffineMap.lineMap_apply_module] using φ.apply_lineMap x y t
  simpa only [Function.comp_apply, hmap] using hf.rpow_mul_le (φ x) (φ y) t ht

end Basic

section HaarPrekopa

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- Every log-concave function on a finite-dimensional real normed space is null-measurable with
respect to any additive Haar measure, since its superlevel sets are convex. -/
theorem IsLogconcave.nullMeasurable {f : E → ℝ} (hf : IsLogconcave f) (μ : Measure E)
    [μ.IsAddHaarMeasure] : NullMeasurable f μ := by
  intro s hs
  rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_Ici] at hs
  induction s, hs using MeasurableSpace.generateFrom_induction with
  | hC u hu =>
    rcases hu with ⟨c, rfl⟩
    exact (hf.convex_superlevel c).nullMeasurableSet μ
  | empty => exact nullMeasurableSet_empty
  | compl u _ ih => exact ih.compl
  | iUnion u _ ih =>
    simpa only [preimage_iUnion] using NullMeasurableSet.iUnion ih

private theorem prekopa_leindler_addHaar (μ : Measure F) [μ.IsAddHaarMeasure]
    {f g h : F → ℝ≥0∞} (hh : AEMeasurable h μ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) (combo : ∀ x y, f x ^ a * g y ^ b ≤ h (a • x + b • y)) :
    (∫⁻ x, f x ∂μ) ^ a * (∫⁻ x, g x ∂μ) ^ b ≤ ∫⁻ x, h x ∂μ := by
  let e : EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) ≃L[ℝ] F :=
    (PiLp.continuousLinearEquiv 2 ℝ _).trans (Module.finBasis ℝ F).equivFunL.symm
  have : (volume.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map volume
  let c : ℝ≥0 := Measure.addHaarScalarFactor μ (volume.map e)
  have hc0 : (c : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.2 (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne'
  have hμ : μ = (c : ℝ≥0∞) • volume.map e := Measure.isAddLeftInvariant_eq_smul μ (volume.map e)
  have he : MeasurePreserving e volume (volume.map e) := e.continuous.measurable.measurePreserving _
  have hac : volume.map e ≪ μ := by
    rw [hμ]
    exact Measure.absolutelyContinuous_smul hc0
  have hhm : AEMeasurable (h ∘ e) volume := by
    obtain ⟨h', hh'm, hh'ae⟩ := hh.mono_ac hac
    exact ⟨h' ∘ e, hh'm.comp e.continuous.measurable, he.quasiMeasurePreserving.ae_eq_comp hh'ae⟩
  have hpl := MeasureTheory.prekopa_leindler hhm ha hb hab fun x y => by
    simpa [Function.comp_apply, map_add, map_smul] using combo (e x) (e y)
  have hlin (u : F → ℝ≥0∞) : ∫⁻ x, u x ∂μ = (c : ℝ≥0∞) * ∫⁻ x, u (e x) := by
    rw [hμ, lintegral_smul_measure, smul_eq_mul]
    congr 1
    exact e.toHomeomorph.toMeasurableEquiv.measurableEmbedding.lintegral_map u
  rw [hlin f, hlin g, hlin h, ENNReal.mul_rpow_of_nonneg _ _ ha.le,
    ENNReal.mul_rpow_of_nonneg _ _ hb.le, mul_mul_mul_comm,
    ← ENNReal.rpow_add a b hc0 ENNReal.coe_ne_top, hab, ENNReal.rpow_one]
  exact mul_le_mul_right hpl _

private theorem IsLogconcave.lintegral_marginal {G : Type*} [AddCommGroup G] [Module ℝ G]
    {f : G × F → ℝ} (hf : IsLogconcave f) (ν : Measure F) [ν.IsAddHaarMeasure]
    (x y : G) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (∫⁻ z, ENNReal.ofReal (f (x, z)) ∂ν) ^ (1 - t) *
      (∫⁻ z, ENNReal.ofReal (f (y, z)) ∂ν) ^ t ≤
      ∫⁻ z, ENNReal.ofReal (f ((1 - t) • x + t • y, z)) ∂ν := by
  have hslice (w : G) : IsLogconcave (fun z => f (w, z)) :=
    hf.comp_affineMap ((AffineMap.const ℝ F w).prod (AffineMap.id ℝ F))
  have hh : AEMeasurable (fun z => ENNReal.ofReal (f ((1 - t) • x + t • y, z))) ν :=
    ((hslice _).nullMeasurable ν).aemeasurable.ennreal_ofReal
  refine prekopa_leindler_addHaar ν hh (sub_pos.2 ht.2) ht.1 (sub_add_cancel 1 t) fun z w => ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (hf.nonneg (x, z)) (sub_pos.2 ht.2).le,
    ENNReal.ofReal_rpow_of_nonneg (hf.nonneg (y, w)) ht.1.le,
    ← ENNReal.ofReal_mul (rpow_nonneg (hf.nonneg (x, z)) _)]
  exact ENNReal.ofReal_le_ofReal (hf.rpow_mul_le (x, z) (y, w) t ⟨ht.1.le, ht.2.le⟩)

/-- **Lovász–Vempala Theorem 5.1 (marginals)**: if `f : G × F → ℝ` is log-concave and every fiber
`y ↦ f (x, y)` is integrable with respect to an additive Haar measure `ν`, then the marginal
`x ↦ ∫ y, f (x, y) ∂ν` is log-concave ([LovaszVempala2007], Theorem 5.1, p. 14). -/
theorem IsLogconcave.marginal {G : Type*} [AddCommGroup G] [Module ℝ G]
    {f : G × F → ℝ} (hf : IsLogconcave f) {ν : Measure F} [ν.IsAddHaarMeasure]
    (hint : ∀ x, Integrable (fun y => f (x, y)) ν) :
    IsLogconcave (fun x => ∫ y, f (x, y) ∂ν) := by
  have hnn (x : G) : 0 ≤ ∫ y, f (x, y) ∂ν := integral_nonneg fun y => hf.nonneg (x, y)
  refine isLogconcave_of_Ioo hnn fun x y t ht => ?_
  rw [← ENNReal.ofReal_le_ofReal_iff (hnn _),
    ENNReal.ofReal_mul (rpow_nonneg (hnn x) _),
    ← ENNReal.ofReal_rpow_of_nonneg (hnn x) (sub_pos.2 ht.2).le,
    ← ENNReal.ofReal_rpow_of_nonneg (hnn y) ht.1.le,
    ofReal_integral_eq_lintegral_ofReal (hint x) (.of_forall fun _ => hf.nonneg _),
    ofReal_integral_eq_lintegral_ofReal (hint y) (.of_forall fun _ => hf.nonneg _),
    ofReal_integral_eq_lintegral_ofReal (hint _) (.of_forall fun _ => hf.nonneg _)]
  exact hf.lintegral_marginal ν x y ht

/-- If a log-concave function `f : E × F → ℝ` is integrable with strictly positive total integral,
then every fiber `y ↦ f (x, y)` is integrable (not merely almost every fiber). -/
theorem IsLogconcave.integrable_prod_right {f : E × F → ℝ} (hf : IsLogconcave f)
    {μ : Measure E} {ν : Measure F} [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    (hint : Integrable f (μ.prod ν)) (hpos : 0 < ∫ p, f p ∂(μ.prod ν)) (x : E) :
    Integrable (fun y => f (x, y)) ν := by
  have hslice : IsLogconcave (fun y => f (x, y)) :=
    hf.comp_affineMap ((AffineMap.const ℝ F x).prod (AffineMap.id ℝ F))
  refine ⟨(hslice.nullMeasurable ν).aemeasurable.aestronglyMeasurable, ?_⟩
  let g : E → ℝ≥0∞ := fun u => ∫⁻ y, ENNReal.ofReal (f (u, y)) ∂ν
  have hfm : AEMeasurable (fun p => ENNReal.ofReal (f p)) (μ.prod ν) :=
    (hf.nullMeasurable (μ.prod ν)).aemeasurable.ennreal_ofReal
  have hg_meas : AEMeasurable g μ := hfm.lintegral_prod_right'
  have hg_int : ∫⁻ u, g u ∂μ < ⊤ := by
    rw [← lintegral_prod _ hfm]
    exact (hasFiniteIntegral_iff_ofReal (.of_forall hf.nonneg)).1 hint.hasFiniteIntegral
  have hg_pos : μ {u | 0 < g u} ≠ 0 := by
    intro h0
    have hae : g =ᵐ[μ] 0 := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with u hu
      exact nonpos_iff_eq_zero.1 (not_lt.1 hu)
    have hlt := ofReal_integral_eq_lintegral_ofReal hint (.of_forall hf.nonneg)
    rw [lintegral_prod _ hfm, lintegral_congr_ae hae] at hlt
    simp only [Pi.zero_apply, lintegral_zero] at hlt
    exact (ENNReal.ofReal_pos.2 hpos).ne' hlt
  have hfin : g x ≠ ⊤ := by
    intro htop
    have hsub : (fun u => (2 : ℝ)⁻¹ • (x + u)) '' {u | 0 < g u} ⊆ {w | g w = ⊤} := by
      rintro _ ⟨u, hu, rfl⟩
      have hmid := hf.lintegral_marginal ν x u (t := (2 : ℝ)⁻¹) (by norm_num)
      have heq : (1 - (2 : ℝ)⁻¹) • x + (2 : ℝ)⁻¹ • u = (2 : ℝ)⁻¹ • (x + u) := by
        rw [smul_add]
        congr 2
        norm_num
      rw [heq] at hmid
      have hlhs : g x ^ (1 - (2 : ℝ)⁻¹) * g u ^ (2 : ℝ)⁻¹ = ⊤ := by
        rw [htop, ENNReal.top_rpow_of_pos (by norm_num), ENNReal.top_mul]
        exact (ENNReal.rpow_pos_of_nonneg hu (by norm_num)).ne'
      exact top_unique (hlhs ▸ hmid)
    have himg : 0 < μ {w | g w = ⊤} := by
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      have himg_eq : (fun u => (2 : ℝ)⁻¹ • (x + u)) '' {u | 0 < g u} =
          (2 : ℝ)⁻¹ • ((fun u => x + u) '' {u | 0 < g u}) := by
        ext w
        constructor
        · rintro ⟨u, hu, rfl⟩
          exact ⟨x + u, ⟨u, hu, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
          exact ⟨u, hu, rfl⟩
      rw [himg_eq, Measure.addHaar_smul, image_add_left, measure_preimage_add]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne' hg_pos
    exact (measure_eq_top_of_lintegral_ne_top hg_meas hg_int.ne).not_gt himg
  exact (hasFiniteIntegral_iff_ofReal (.of_forall fun _ => hf.nonneg _)).2 hfin.lt_top

/-- **Lovász–Vempala Theorem 5.1 (convolutions)**: the convolution of two integrable log-concave
functions with respect to an additive Haar measure `μ` is log-concave
([LovaszVempala2007], Theorem 5.1, p. 14). -/
theorem IsLogconcave.convolution {f g : E → ℝ} (hf : IsLogconcave f) (hg : IsLogconcave g)
    {μ : Measure E} [μ.IsAddHaarMeasure] (hfi : Integrable f μ) (hgi : Integrable g μ) :
    IsLogconcave (fun z => ∫ x, f x * g (z - x) ∂μ) := by
  have hf_nn : 0 ≤ ∫ x, f x ∂μ := integral_nonneg hf.nonneg
  rcases hf_nn.eq_or_lt with hf0 | hfpos
  · have hz (z : E) : ∫ x, f x * g (z - x) ∂μ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [(integral_eq_zero_iff_of_nonneg hf.nonneg hfi).1 hf0.symm] with x hx
      simp [hx]
    simpa only [hz] using isLogconcave_zero
  have hg_nn : 0 ≤ ∫ x, g x ∂μ := integral_nonneg hg.nonneg
  rcases hg_nn.eq_or_lt with hg0 | hgpos
  · have hz (z : E) : ∫ x, f x * g (z - x) ∂μ = 0 := by
      refine integral_eq_zero_of_ae ?_
      have hsub : MeasurePreserving (fun x : E => z - x) μ μ := by
        simpa [Function.comp_def, sub_eq_add_neg] using
          (measurePreserving_add_left μ z).comp (Measure.measurePreserving_neg μ)
      have hae := hsub.quasiMeasurePreserving.ae_eq_comp
        ((integral_eq_zero_iff_of_nonneg hg.nonneg hgi).1 hg0.symm)
      filter_upwards [hae] with x hx
      dsimp only [Function.comp_apply, Pi.zero_apply] at hx ⊢
      rw [hx, mul_zero]
    simpa only [hz] using isLogconcave_zero
  let k : E × E → ℝ := fun p => f p.2 * g (p.1 - p.2)
  have hk_lc : IsLogconcave k :=
    (hf.comp_affineMap (LinearMap.snd ℝ E E).toAffineMap).mul
      (hg.comp_affineMap (LinearMap.fst ℝ E E - LinearMap.snd ℝ E E).toAffineMap)
  let ψ : (E × E) ≃ᵐ (E × E) :=
    { toFun := fun p => (p.1 - p.2, p.2)
      invFun := fun p => (p.1 + p.2, p.2)
      left_inv := fun ⟨a, b⟩ => by simp
      right_inv := fun ⟨a, b⟩ => by simp
      measurable_toFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd
      measurable_invFun := (measurable_fst.add measurable_snd).prodMk measurable_snd }
  have hmp : MeasurePreserving ψ (μ.prod μ) (μ.prod μ) := measurePreserving_sub_prod μ μ
  have hk_int : Integrable k (μ.prod μ) := by
    refine ⟨(hk_lc.nullMeasurable _).aemeasurable.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall hk_lc.nonneg)).2 ?_⟩
    have hfin := (hasFiniteIntegral_iff_ofReal
      (.of_forall fun p : E × E => mul_nonneg (hg.nonneg p.1) (hf.nonneg p.2))).1
      (hgi.mul_prod hfi).hasFiniteIntegral
    have hlin := hmp.lintegral_comp_emb ψ.measurableEmbedding
      (fun p : E × E => ENNReal.ofReal (g p.1 * f p.2))
    simpa only [k, ψ, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, mul_comm (g _)] using
      hlin.trans_lt hfin
  have hk_pos : 0 < ∫ p, k p ∂(μ.prod μ) := by
    have hprod_eq : ∫ p, k p ∂(μ.prod μ) = ∫ p, g p.1 * f p.2 ∂(μ.prod μ) := by
      simpa only [k, ψ, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, mul_comm (g _)] using
        hmp.integral_comp ψ.measurableEmbedding (fun p : E × E => g p.1 * f p.2)
    rw [hprod_eq, integral_prod_mul]
    exact mul_pos hgpos hfpos
  exact hk_lc.marginal (hk_lc.integrable_prod_right hk_int hk_pos)

/-- Integrating an integrable log-concave function over translates `{x | z - x ∈ s}` of a convex
set `s` yields a log-concave function of `z`. -/
theorem IsLogconcave.setIntegral_sub_mem {f : E → ℝ} (hf : IsLogconcave f) {μ : Measure E}
    [μ.IsAddHaarMeasure] (hfi : Integrable f μ) {s : Set E} (hs : Convex ℝ s) :
    IsLogconcave (fun z => ∫ x in {x | z - x ∈ s}, f x ∂μ) := by
  let k : E × E → ℝ := fun p => s.indicator (fun _ => (1 : ℝ)) (p.1 - p.2) * f p.2
  have hk : IsLogconcave k :=
    ((isLogconcave_indicator_one hs).comp_affineMap
      (LinearMap.fst ℝ E E - LinearMap.snd ℝ E E).toAffineMap).mul
      (hf.comp_affineMap (LinearMap.snd ℝ E E).toAffineMap)
  have hint (z : E) : Integrable (fun x => k (z, x)) μ := by
    have hslice := hk.comp_affineMap ((AffineMap.const ℝ E z).prod (AffineMap.id ℝ E))
    refine hfi.mono' (hslice.nullMeasurable μ).aemeasurable.aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (hk.nonneg (z, x))]
    dsimp only [k]
    by_cases hx : z - x ∈ s <;> simp [hx, hf.nonneg x]
  have heq (z : E) : ∫ x, k (z, x) ∂μ = ∫ x in {x | z - x ∈ s}, f x ∂μ := by
    have hnm : NullMeasurableSet {x | z - x ∈ s} μ :=
      (hs.affine_preimage (AffineMap.const ℝ E z - AffineMap.id ℝ E)).nullMeasurableSet μ
    rw [← integral_indicator₀ hnm]
    congr 1
    ext x
    by_cases hx : z - x ∈ s <;> simp [k, hx]
  simpa only [heq] using hk.marginal hint

/-- **Lovász–Vempala Theorem 5.1 (distribution function)**: for an integrable log-concave function
`f`, its cumulative distribution function `z ↦ ∫ x in Set.Iic z, f x ∂μ` is log-concave
([LovaszVempala2007], Theorem 5.1, pp. 13–14). -/
theorem IsLogconcave.setIntegral_Iic [PartialOrder E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E]
    {f : E → ℝ} (hf : IsLogconcave f) {μ : Measure E} [μ.IsAddHaarMeasure] (hfi : Integrable f μ) :
    IsLogconcave (fun z => ∫ x in Iic z, f x ∂μ) := by
  have h := hf.setIntegral_sub_mem hfi (convex_Ici (0 : E))
  have heq (z : E) : {x : E | z - x ∈ Ici (0 : E)} = Iic z := by
    ext x
    simp [sub_nonneg]
  simpa only [heq] using h

/-- For a log-concave function `f`, the volume `u ↦ μ.real {x | Real.exp u ≤ f x}` of its
exponential-scale superlevel sets is log-concave, provided each such superlevel set has finite
measure (ruling out the `ENNReal.toReal ⊤ = 0` convention). -/
theorem IsLogconcave.measureReal_superlevel_exp {f : E → ℝ} (hf : IsLogconcave f)
    {μ : Measure E} [μ.IsAddHaarMeasure] (hfin : ∀ u : ℝ, μ {x | exp u ≤ f x} ≠ ⊤) :
    IsLogconcave (fun u : ℝ => μ.real {x | exp u ≤ f x}) := by
  let S : Set (ℝ × E) := {p | exp p.1 ≤ f p.2}
  have hS : Convex ℝ S := by
    rintro ⟨u, x⟩ hu ⟨v, y⟩ hv a b ha hb hab
    have hle := hf.rpow_mul_le x y b ⟨hb, by linarith⟩
    rw [show 1 - b = a by linarith] at hle
    change exp (a * u + b * v) ≤ f (a • x + b • y)
    calc exp (a * u + b * v) = exp u ^ a * exp v ^ b := by
          rw [exp_add, ← exp_mul, ← exp_mul, mul_comm u, mul_comm v]
      _ ≤ f x ^ a * f y ^ b := mul_le_mul (rpow_le_rpow (exp_pos u).le hu ha)
          (rpow_le_rpow (exp_pos v).le hv hb) (rpow_nonneg (exp_pos v).le _)
          (rpow_nonneg (hf.nonneg x) _)
      _ ≤ f (a • x + b • y) := hle
  have hfun (u : ℝ) : (fun x => S.indicator (fun _ => (1 : ℝ)) (u, x)) =
      {x | exp u ≤ f x}.indicator (fun _ => (1 : ℝ)) := by
    ext x
    by_cases hx : exp u ≤ f x <;> simp [S, hx]
  have hint (u : ℝ) : Integrable (fun x => S.indicator (fun _ => (1 : ℝ)) (u, x)) μ := by
    rw [hfun u]
    exact (integrableOn_const (C := (1 : ℝ)) (hfin u)).integrable_indicator₀
      ((hf.convex_superlevel (exp u)).nullMeasurableSet μ)
  have heq (u : ℝ) : ∫ x, S.indicator (fun _ => (1 : ℝ)) (u, x) ∂μ = μ.real {x | exp u ≤ f x} := by
    rw [hfun u, integral_indicator₀ ((hf.convex_superlevel (exp u)).nullMeasurableSet μ),
      setIntegral_const, smul_eq_mul, mul_one]
  simpa only [heq] using (isLogconcave_indicator_one hS).marginal hint

/-- Pushforward of an integrable log-concave measure along a surjective affine map admits an
integrable log-concave density with respect to any additive Haar measure on the codomain. -/
theorem IsLogconcave.exists_density_map_affineMap {f : E → ℝ} (hf : IsLogconcave f)
    {μ : Measure E} {ν : Measure F} [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    (hfi : Integrable f μ) (φ : E →ᵃ[ℝ] F) (hφ : Function.Surjective φ) :
    ∃ g : F → ℝ, IsLogconcave g ∧ Integrable g ν ∧
      (μ.withDensity (fun x => ENNReal.ofReal (f x))).map φ =
        ν.withDensity (fun y => ENNReal.ofReal (g y)) := by
  have hφ_eq (x : E) : φ x = φ.linear x + φ 0 := by
    simpa [vadd_eq_add] using φ.map_vadd 0 x
  have hφ_cont : Continuous φ := by
    rw [show (φ : E → F) = fun x => φ.linear x + φ 0 from funext hφ_eq]
    exact (LinearMap.continuous_of_finiteDimensional φ.linear).add continuous_const
  have hf_nn : 0 ≤ ∫ x, f x ∂μ := integral_nonneg hf.nonneg
  rcases hf_nn.eq_or_lt with hf0 | hfpos
  · refine ⟨fun _ => 0, isLogconcave_zero, integrable_zero _ _ _, ?_⟩
    have hae : (fun x => ENNReal.ofReal (f x)) =ᵐ[μ] 0 := by
      filter_upwards [(integral_eq_zero_iff_of_nonneg hf.nonneg hfi).1 hf0.symm] with x hx
      simp [hx]
    simp [withDensity_congr_ae hae]
  have hLsurj : Function.Surjective φ.linear := fun y => by
    obtain ⟨x, hx⟩ := hφ (y + φ 0)
    exact ⟨x, add_right_cancel (by rwa [← hφ_eq x])⟩
  let K : Submodule ℝ E := LinearMap.ker φ.linear
  obtain ⟨T, hT⟩ := Submodule.exists_isCompl K
  let M : (T × K) ≃L[ℝ] E := (Submodule.prodEquivOfIsCompl T K hT.symm).toContinuousLinearEquiv
  have hbij : Function.Bijective (φ.linear.domRestrict T) :=
    ⟨LinearMap.injective_domRestrict_iff.2 hT.symm.disjoint,
      (LinearMap.surjective_domRestrict_iff hLsurj).2 hT.symm.codisjoint⟩
  let L' : T ≃L[ℝ] F := (LinearEquiv.ofBijective _ hbij).toContinuousLinearEquiv
  let e : (F × K) ≃L[ℝ] E := (L'.symm.prodCongr (ContinuousLinearEquiv.refl ℝ K)).trans M
  let μK : Measure K := Measure.addHaar
  have : ((ν.prod μK).map e).IsAddHaarMeasure := e.isAddHaarMeasure_map (ν.prod μK)
  let c : ℝ≥0 := Measure.addHaarScalarFactor μ ((ν.prod μK).map e)
  have hcpos : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  have hμ : μ = (c : ℝ≥0∞) • (ν.prod μK).map e := Measure.isAddLeftInvariant_eq_smul _ _
  have hfe_lc : IsLogconcave (fun p : F × K => f (e p)) := hf.comp_affineMap e.toAffineMap
  have he_mp : MeasurePreserving e (ν.prod μK) ((ν.prod μK).map e) :=
    e.continuous.measurable.measurePreserving _
  have hfe_int : Integrable (fun p : F × K => f (e p)) (ν.prod μK) := by
    refine ⟨(hfe_lc.nullMeasurable _).aemeasurable.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall hfe_lc.nonneg)).2 ?_⟩
    have hfin := (hasFiniteIntegral_iff_ofReal (.of_forall hf.nonneg)).1 hfi.hasFiniteIntegral
    rw [hμ, lintegral_smul_measure, smul_eq_mul,
      ← he_mp.lintegral_comp_emb e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
        (fun x => ENNReal.ofReal (f x))] at hfin
    exact lt_top_iff_ne_top.2 fun htop =>
      hfin.ne (by rw [htop, ENNReal.mul_top (ENNReal.coe_ne_zero.2 hcpos.ne')])
  have hfe_pos : 0 < ∫ p, f (e p) ∂(ν.prod μK) := by
    rw [hμ, integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul,
      ← he_mp.integral_comp e.toHomeomorph.toMeasurableEquiv.measurableEmbedding f] at hfpos
    exact pos_of_mul_pos_right hfpos c.coe_nonneg
  let h : F → ℝ := fun w => ∫ z, f (e (w, z)) ∂μK
  have hfib := hfe_lc.integrable_prod_right hfe_int hfe_pos
  have hh_lc : IsLogconcave h := hfe_lc.marginal hfib
  let g : F → ℝ := fun y => (c : ℝ) * h (y - φ 0)
  have hg_lc : IsLogconcave g :=
    (hh_lc.comp_affineMap (AffineMap.id ℝ F - AffineMap.const ℝ F (φ 0))).const_mul c.coe_nonneg
  have hg_int : Integrable g ν := (hfe_int.integral_prod_left.comp_sub_right (φ 0)).const_mul c
  refine ⟨g, hg_lc, hg_int, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hφ_cont.measurable hs, withDensity_apply _ (hs.preimage hφ_cont.measurable),
    withDensity_apply _ hs, hμ, Measure.restrict_smul, lintegral_smul_measure,
    ← he_mp.setLIntegral_comp_preimage_emb e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun x => ENNReal.ofReal (f x)) (φ ⁻¹' s)]
  have hpre : e ⁻¹' (φ ⁻¹' s) = ((fun y => y + φ 0) ⁻¹' s) ×ˢ (univ : Set K) := by
    ext ⟨w, z⟩
    have hφe : φ (e (w, z)) = w + φ 0 := by
      have he_val : e (w, z) = ((L'.symm w : T) : E) + (z : E) := rfl
      have hL_val : φ.linear ((L'.symm w : T) : E) = w := L'.apply_symm_apply w
      rw [hφ_eq, he_val, map_add, hL_val, LinearMap.mem_ker.1 z.property, add_zero]
    simp [hφe]
  rw [hpre, ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod _ ((hfe_lc.nullMeasurable (ν.prod μK)).aemeasurable.ennreal_ofReal.mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl))]
  simp_rw [← ofReal_integral_eq_lintegral_ofReal (hfib _) (.of_forall fun _ => hf.nonneg _)]
  change (c : ℝ≥0∞) * ∫⁻ w in (fun y => y + φ 0) ⁻¹' s, ENNReal.ofReal (h w) ∂ν = _
  rw [← lintegral_const_mul'' _ (hh_lc.nullMeasurable ν).aemeasurable.ennreal_ofReal.restrict]
  have hshift := (measurePreserving_add_right ν (φ 0)).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.addRight (φ 0)).measurableEmbedding
    (fun y => (c : ℝ≥0∞) * ENNReal.ofReal (h (y - φ 0))) s
  rw [show ∫⁻ w in (fun y => y + φ 0) ⁻¹' s, (c : ℝ≥0∞) * ENNReal.ofReal (h w) ∂ν =
      ∫⁻ w in (fun y => y + φ 0) ⁻¹' s, (c : ℝ≥0∞) * ENNReal.ofReal (h (w + φ 0 - φ 0)) ∂ν by
        simp only [add_sub_cancel_right], hshift]
  refine setLIntegral_congr_fun hs fun y _ => ?_
  simp [g, ENNReal.ofReal_mul c.coe_nonneg]

end HaarPrekopa

section DecayAndCentroid

private theorem exists_right_exp_decay {f : ℝ → ℝ} (hf : IsLogconcave f) (hfi : Integrable f)
    {a : ℝ} (ha : 0 < f a) :
    ∃ R c : ℝ, 0 < R ∧ 0 < c ∧ ∀ x, a + R ≤ x → f x ≤ f a * exp (-c * (x - a)) := by
  let R : ℝ := 2 * (∫ t, f t) / f a + 1
  have hR : 0 < R := by
    have : 0 ≤ ∫ t, f t := integral_nonneg fun t => hf.nonneg t
    positivity
  have hlt : f (a + R) < f a / 2 := by
    by_contra hge
    push Not at hge
    have hlow : ∀ x ∈ Icc a (a + R), f a / 2 ≤ f x := fun x hx => by
      have ht : (x - a) / R ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith [hx.1]) hR.le,
        (div_le_one hR).2 (by linarith [hx.2])⟩
      have hpt : (1 - (x - a) / R) • a + ((x - a) / R) • (a + R) = x := by
        simp only [smul_eq_mul]
        field_simp
        ring
      exact hpt ▸ hf.convex_superlevel (f a / 2) (by dsimp; linarith) hge (sub_nonneg.2 ht.2) ht.1
        (sub_add_cancel 1 _)
    have hint_le : ∫ _ in Icc a (a + R), f a / 2 ≤ ∫ t, f t :=
      (setIntegral_mono_on integrableOn_const hfi.integrableOn measurableSet_Icc hlow).trans
        (setIntegral_le_integral hfi (.of_forall hf.nonneg))
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)] at hint_le
    dsimp only [R] at hint_le
    field_simp at hint_le
    linarith
  refine ⟨R, log 2 / R, hR, div_pos (log_pos one_lt_two) hR, fun x hx => ?_⟩
  rcases (hf.nonneg x).eq_or_lt with hx0 | hxpos
  · rw [← hx0]
    positivity
  have hxa : 0 < x - a := by linarith
  let t : ℝ := R / (x - a)
  have ht_pos : 0 < t := div_pos hR hxa
  have ht_le : t ≤ 1 := (div_le_one hxa).2 (by linarith)
  have hpt : (1 - t) • a + t • x = a + R := by
    simp only [smul_eq_mul, t]
    field_simp
    ring
  have hcombo := hf.rpow_mul_le a x t ⟨ht_pos.le, ht_le⟩
  rw [hpt] at hcombo
  have h1 : f (a + R) < f a * exp (-log 2) := by rwa [exp_neg, exp_log two_pos, ← div_eq_mul_inv]
  have hp := mul_pos (rpow_pos_of_pos ha (1 - t)) (rpow_pos_of_pos hxpos t)
  have hl := log_le_log hp (hcombo.trans h1.le)
  rw [log_mul (rpow_pos_of_pos ha _).ne' (rpow_pos_of_pos hxpos _).ne', log_rpow ha, log_rpow hxpos,
    log_mul ha.ne' (exp_pos _).ne', log_exp] at hl
  rw [← log_le_log_iff hxpos (mul_pos ha (exp_pos _)), log_mul ha.ne' (exp_pos _).ne', log_exp]
  have hdiv : log (f x) - log (f a) ≤ -log 2 / t := (le_div_iff₀ ht_pos).2 (by linarith)
  calc log (f x) ≤ log (f a) + -log 2 / t := by linarith
    _ = log (f a) + -(log 2 / R) * (x - a) := by
        dsimp only [t]
        field_simp

private theorem le_of_dist_pos_of_isLogconcave {f : ℝ → ℝ} (hf : IsLogconcave f)
    (hfi : Integrable f) {δ m x p : ℝ} (hδ : 0 < δ) (hm : 0 < m)
    (hle : m < f x) (hdist : δ ≤ |x - p|) (hfp : m ≤ f p) :
    f x ≤ (2 * (∫ t, f t) / δ) ^ 2 / m := by
  have hmid : √(m * f x) ≤ f ((p + x) / 2) := by
    have hcombo := hf.rpow_mul_le p x (2⁻¹ : ℝ) (by norm_num)
    rw [show (1 - (2⁻¹ : ℝ)) • p + (2⁻¹ : ℝ) • x = (p + x) / 2 by simp [smul_eq_mul]; ring]
      at hcombo
    rw [sqrt_eq_rpow, mul_rpow hm.le (hf.nonneg x)]
    have h2 : (1 : ℝ) / 2 = 2⁻¹ := one_div 2
    rw [show 1 - (2⁻¹ : ℝ) = (2⁻¹ : ℝ) by norm_num] at hcombo
    rw [h2]
    exact (mul_le_mul_of_nonneg_right (rpow_le_rpow hm.le hfp (by norm_num))
      (rpow_nonneg (hf.nonneg x) _)).trans hcombo
  have hseg : ∀ y ∈ uIcc ((p + x) / 2) x, √(m * f x) ≤ f y := fun y hy => by
    have hfx_ge : √(m * f x) ≤ f x := by
      rw [sqrt_le_left (hf.nonneg x)]
      nlinarith
    have hconv : Convex ℝ {z | √(m * f x) ≤ f z} := hf.convex_superlevel _
    exact hconv.ordConnected.uIcc_subset hmid hfx_ge hy
  have hint_le : ∫ _ in uIcc ((p + x) / 2) x, √(m * f x) ≤ ∫ t, f t :=
    (setIntegral_mono_on integrableOn_const hfi.integrableOn measurableSet_Icc hseg).trans
      (setIntegral_le_integral hfi (.of_forall hf.nonneg))
  have hvol : δ / 2 ≤ volume.real (uIcc ((p + x) / 2) x) := by
    rw [Measure.real, uIcc, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith [min_le_max (a := (p + x) / 2) (b := x)])]
    rcases le_total p x with hpx | hpx
    · rw [max_eq_right (by linarith), min_eq_left (by linarith)]
      rw [abs_of_nonneg (by linarith)] at hdist
      linarith
    · rw [max_eq_left (by linarith), min_eq_right (by linarith)]
      rw [abs_of_nonpos (by linarith)] at hdist
      linarith
  rw [setIntegral_const, smul_eq_mul] at hint_le
  have hsq : √(m * f x) ≤ 2 * (∫ t, f t) / δ := by
    rw [le_div_iff₀ hδ]
    linarith [mul_le_mul_of_nonneg_right hvol (sqrt_nonneg (m * f x))]
  rw [le_div_iff₀ hm, mul_comm]
  simpa [sq_sqrt (mul_nonneg hm.le (hf.nonneg x))] using
    pow_le_pow_left₀ (sqrt_nonneg _) hsq 2

private theorem exists_bddAbove_of_integrable {f : ℝ → ℝ} (hf : IsLogconcave f)
    (hfi : Integrable f) : BddAbove (range f) := by
  by_cases h0 : ∃ x₁ x₂, x₁ < x₂ ∧ 0 < f x₁ ∧ 0 < f x₂
  · rcases h0 with ⟨x₁, x₂, h12, hf1, hf2⟩
    let δ : ℝ := (x₂ - x₁) / 2
    let m : ℝ := min (f x₁) (f x₂)
    have hδ : 0 < δ := half_pos (sub_pos.2 h12)
    have hm : 0 < m := lt_min hf1 hf2
    refine ⟨max m ((2 * (∫ t, f t) / δ) ^ 2 / m), ?_⟩
    rintro _ ⟨x, rfl⟩
    by_cases hle : f x ≤ m
    · exact hle.trans (le_max_left _ _)
    push Not at hle
    refine le_trans ?_ (le_max_right _ _)
    by_cases hx : x₁ + δ ≤ x
    · exact le_of_dist_pos_of_isLogconcave hf hfi hδ hm hle
        (by rw [abs_of_nonneg (by linarith)]; linarith) (min_le_left _ _)
    · exact le_of_dist_pos_of_isLogconcave hf hfi hδ hm hle
        (by dsimp only [δ] at hx ⊢; rw [abs_of_neg (by linarith)]; linarith) (min_le_right _ _)
  · by_cases h1 : ∃ x₁, 0 < f x₁
    · rcases h1 with ⟨x₁, hx₁⟩
      refine ⟨f x₁, ?_⟩
      rintro _ ⟨x, rfl⟩
      rcases lt_trichotomy x x₁ with h | rfl | h
      · exact le_of_not_gt fun hx => h0 ⟨x, x₁, h, by linarith, hx₁⟩
      · exact le_rfl
      · exact le_of_not_gt fun hx => h0 ⟨x₁, x, h, hx₁, by linarith⟩
    · exact ⟨0, by rintro _ ⟨x, rfl⟩; exact le_of_not_gt fun hx => h1 ⟨x, hx⟩⟩

/-- Every integrable 1D log-concave function decays exponentially at infinity: there exist
`C ≥ 0` and `c > 0` such that `f x ≤ C * Real.exp (-c * |x|)` for all `x : ℝ`. -/
theorem IsLogconcave.exists_exp_decay {f : ℝ → ℝ} (hf : IsLogconcave f) (hfi : Integrable f) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ x : ℝ, f x ≤ C * exp (-c * |x|) := by
  by_cases ha : ∃ a, 0 < f a
  · rcases ha with ⟨a, hfa⟩
    obtain ⟨R₁, c₁, hR₁, hc₁, hd₁⟩ := exists_right_exp_decay hf hfi hfa
    have hneg_lc : IsLogconcave (fun x => f (-x)) :=
      hf.comp_affineMap (-(LinearMap.id (R := ℝ) (M := ℝ))).toAffineMap
    obtain ⟨R₂, c₂, hR₂, hc₂, hd₂⟩ := exists_right_exp_decay hneg_lc hfi.comp_neg
      (a := -a) (by simpa using hfa)
    obtain ⟨M, hM⟩ := exists_bddAbove_of_integrable hf hfi
    let R : ℝ := max R₁ R₂
    let c : ℝ := Min.min c₁ c₂
    have hR : 0 < R := lt_max_of_lt_left hR₁
    have hc : 0 < c := lt_min hc₁ hc₂
    have hMnn : 0 ≤ M := (hf.nonneg a).trans (hM ⟨a, rfl⟩)
    let C : ℝ := max M (f a) * exp (c * (|a| + R))
    refine ⟨C, c, by positivity, hc, fun x => ?_⟩
    by_cases hx : R ≤ |x - a|
    · have hxa : |x| - |a| ≤ |x - a| := abs_sub_abs_le_abs_sub x a
      have hexp : exp (-c * |x - a|) ≤ exp (c * (|a| + R)) * exp (-c * |x|) := by
        rw [← exp_add]
        exact exp_le_exp.2 (by nlinarith)
      have hdecay : f x ≤ f a * exp (-c * |x - a|) := by
        rcases le_or_gt a x with hax | hax
        · have h1 : a + R₁ ≤ x := by
            rw [abs_of_nonneg (by linarith)] at hx
            linarith [le_max_left R₁ R₂]
          have hc1 : c ≤ c₁ := min_le_left c₁ c₂
          rw [abs_of_nonneg (by linarith)]
          exact (hd₁ x h1).trans
            (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith)) hfa.le)
        · have h2 : -a + R₂ ≤ -x := by
            rw [abs_of_neg (by linarith)] at hx
            linarith [le_max_right R₁ R₂]
          have hc2 : c ≤ c₂ := min_le_right c₁ c₂
          have h2' : f x ≤ f a * exp (-c₂ * (-x - -a)) := by simpa using hd₂ (-x) h2
          rw [abs_of_neg (by linarith)]
          exact h2'.trans
            (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith)) hfa.le)
      calc f x ≤ f a * (exp (c * (|a| + R)) * exp (-c * |x|)) :=
            hdecay.trans (mul_le_mul_of_nonneg_left hexp hfa.le)
        _ = f a * exp (c * (|a| + R)) * exp (-c * |x|) := (mul_assoc ..).symm
        _ ≤ C * exp (-c * |x|) := by
            dsimp only [C]
            gcongr
            exact le_max_right _ _
    · push Not at hx
      have habs : |x| ≤ |a| + R := by linarith [abs_sub_abs_le_abs_sub x a]
      have h1 : (1 : ℝ) ≤ exp (c * (|a| + R)) * exp (-c * |x|) := by
        rw [← exp_add, one_le_exp_iff]
        nlinarith
      calc f x ≤ M * 1 := by simpa using hM ⟨x, rfl⟩
        _ ≤ M * (exp (c * (|a| + R)) * exp (-c * |x|)) := mul_le_mul_of_nonneg_left h1 hMnn
        _ = M * exp (c * (|a| + R)) * exp (-c * |x|) := (mul_assoc ..).symm
        _ ≤ C * exp (-c * |x|) := by
            dsimp only [C]
            gcongr
            exact le_max_left _ _
  · exact ⟨0, 1, le_rfl, one_pos, fun x => by simp [le_of_not_gt fun hx => ha ⟨x, hx⟩]⟩

private theorem integrable_abs_mul_of_isLogconcave {f : ℝ → ℝ} (hf : IsLogconcave f)
    (hfi : Integrable f) : Integrable (fun x => |x| * f x) := by
  obtain ⟨C, c, hC, hc, hdec⟩ := hf.exists_exp_decay hfi
  let c' : ℝ := c / 2
  have hc' : 0 < c' := half_pos hc
  have hpos : IntegrableOn (fun x : ℝ => exp (-c' * |x|)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hc') 0).congr_fun
      (fun x hx => by rw [abs_of_pos hx]) measurableSet_Ioi
  have hneg : IntegrableOn (fun x : ℝ => exp (-c' * |x|)) (Iic 0) :=
    (integrableOn_exp_mul_Iic hc' 0).congr_fun
      (fun x hx => by rw [abs_of_nonpos hx, mul_neg, neg_mul, neg_neg]) measurableSet_Iic
  have hdom : Integrable (fun x : ℝ => C / c' * exp (-c' * |x|)) := by
    have hall : IntegrableOn (fun x : ℝ => exp (-c' * |x|)) univ := by
      rw [← Iic_union_Ioi (a := (0 : ℝ))]
      exact hneg.union hpos
    exact (integrableOn_univ.1 hall).const_mul _
  refine hdom.mono' (continuous_abs.aestronglyMeasurable.mul
    (hf.nullMeasurable volume).aemeasurable.aestronglyMeasurable) (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg x) (hf.nonneg x))]
  have hlin : |x| ≤ exp (c' * |x|) / c' :=
    (le_div_iff₀ hc').2 (by linarith [add_one_le_exp (c' * |x|)])
  calc |x| * f x ≤ (exp (c' * |x|) / c') * (C * exp (-c * |x|)) :=
        mul_le_mul hlin (hdec x) (hf.nonneg x) (by positivity)
    _ = C / c' * exp (-c' * |x|) := by
        rw [show (exp (c' * |x|) / c') * (C * exp (-c * |x|)) =
          C / c' * (exp (c' * |x|) * exp (-c * |x|)) by ring, ← exp_add]
        congr 2
        dsimp only [c']
        ring

private theorem linearMap_toAffineMap_surjective {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ℓ : E →ₗ[ℝ] ℝ} (h0 : ℓ ≠ 0) : Function.Surjective ℓ.toAffineMap := by
  obtain ⟨v, hv⟩ : ∃ v, ℓ v ≠ 0 := by
    by_contra h
    exact h0 (LinearMap.ext fun x => by_contra fun hx => h ⟨x, hx⟩)
  exact fun r => ⟨(r / ℓ v) • v, by simp [map_smul, div_mul_cancel₀ r hv]⟩

private theorem integrable_abs_linear_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : IsLogconcave f) {μ : Measure E} [μ.IsAddHaarMeasure]
    (hfi : Integrable f μ) (ℓ : E →ₗ[ℝ] ℝ) : Integrable (fun x => |ℓ x| * f x) μ := by
  by_cases h0 : ℓ = 0
  · simp [h0]
  obtain ⟨g, hg_lc, hg_int, hmap⟩ := hf.exists_density_map_affineMap (ν := volume) hfi
    ℓ.toAffineMap (linearMap_toAffineMap_surjective h0)
  have hℓ_cont : Continuous ℓ := LinearMap.continuous_of_finiteDimensional ℓ
  have hfin := (hasFiniteIntegral_iff_ofReal
    (.of_forall fun t => mul_nonneg (abs_nonneg t) (hg_lc.nonneg t))).1
    (integrable_abs_mul_of_isLogconcave hg_lc hg_int).hasFiniteIntegral
  refine ⟨(continuous_abs.comp hℓ_cont).aestronglyMeasurable.mul
    (hf.nullMeasurable μ).aemeasurable.aestronglyMeasurable, ?_⟩
  refine (hasFiniteIntegral_iff_ofReal
    (.of_forall fun x => mul_nonneg (abs_nonneg _) (hf.nonneg x))).2 ?_
  have hfm : AEMeasurable (fun x => ENNReal.ofReal (f x)) μ :=
    (hf.nullMeasurable μ).aemeasurable.ennreal_ofReal
  have hgm : AEMeasurable (fun t => ENNReal.ofReal (g t)) volume :=
    (hg_lc.nullMeasurable volume).aemeasurable.ennreal_ofReal
  have h1 : ∫⁻ t, ENNReal.ofReal |t| ∂((μ.withDensity (fun x => ENNReal.ofReal (f x))).map ℓ) =
      ∫⁻ x, ENNReal.ofReal |ℓ x| ∂(μ.withDensity (fun x => ENNReal.ofReal (f x))) :=
    lintegral_map (ENNReal.measurable_ofReal.comp continuous_abs.measurable) hℓ_cont.measurable
  change ∫⁻ t, ENNReal.ofReal |t| ∂((μ.withDensity (fun x => ENNReal.ofReal (f x))).map
      ℓ.toAffineMap) = _ at h1
  rw [hmap] at h1
  have h1l : ∫⁻ t, ENNReal.ofReal |t| ∂(volume.withDensity (fun t => ENNReal.ofReal (g t))) =
      ∫⁻ t, ENNReal.ofReal (g t) * ENNReal.ofReal |t| :=
    lintegral_withDensity_eq_lintegral_mul₀' hgm (by fun_prop)
  have h1r : ∫⁻ x, ENNReal.ofReal |ℓ x| ∂(μ.withDensity (fun x => ENNReal.ofReal (f x))) =
      ∫⁻ x, ENNReal.ofReal (f x) * ENNReal.ofReal |ℓ x| ∂μ :=
    lintegral_withDensity_eq_lintegral_mul₀' hfm (by fun_prop)
  rw [h1l, h1r] at h1
  calc ∫⁻ x, ENNReal.ofReal (|ℓ x| * f x) ∂μ
      = ∫⁻ x, ENNReal.ofReal (f x) * ENNReal.ofReal |ℓ x| ∂μ := by
        simp_rw [ENNReal.ofReal_mul (abs_nonneg _), mul_comm]
    _ = ∫⁻ t, ENNReal.ofReal (g t) * ENNReal.ofReal |t| := h1.symm
    _ = ∫⁻ t, ENNReal.ofReal (|t| * g t) := by
        simp_rw [ENNReal.ofReal_mul (abs_nonneg _), mul_comm]
    _ < ⊤ := hfin

/-- Every integrable log-concave function on a finite-dimensional real normed space has an
integrable first moment `x ↦ f x • x`, so its centroid exists ([LovaszVempala2007], §2.1, p. 4). -/
theorem IsLogconcave.integrable_smul_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : IsLogconcave f) {μ : Measure E} [μ.IsAddHaarMeasure] (hfi : Integrable f μ) :
    Integrable (fun x => f x • x) μ := by
  let b := Module.finBasis ℝ E
  let C : ℝ := ‖b.equivFunL.symm.toContinuousLinearMap‖
  have hsum : Integrable (fun x => C * ∑ i, |b.coord i x| * f x) μ := by
    have hs : ∀ s : Finset (Fin (Module.finrank ℝ E)),
        Integrable (fun x => ∑ i ∈ s, |b.coord i x| * f x) μ := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        exact ((integrable_abs_linear_mul hf hfi (b.coord a)).add ih).congr
          (.of_forall fun x => by dsimp only [Pi.add_apply]; rw [Finset.sum_insert ha])
    exact (hs Finset.univ).const_mul C
  refine hsum.mono' ((hf.nullMeasurable μ).aemeasurable.aestronglyMeasurable.smul
    continuous_id.aestronglyMeasurable) (.of_forall fun x => ?_)
  rw [norm_smul, Real.norm_of_nonneg (hf.nonneg x)]
  have hpi : ‖b.equivFunL x‖ ≤ ∑ i, |b.coord i x| :=
    (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2 fun i => by
      simpa [Real.norm_eq_abs] using
        Finset.single_le_sum (f := fun j => |b.coord j x|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ i)
  have hnx : ‖x‖ ≤ C * ∑ i, |b.coord i x| := by
    calc ‖x‖ = ‖b.equivFunL.symm.toContinuousLinearMap (b.equivFunL x)‖ := by simp
      _ ≤ C * ‖b.equivFunL x‖ := b.equivFunL.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ C * ∑ i, |b.coord i x| := mul_le_mul_of_nonneg_left hpi (norm_nonneg _)
  rw [← Finset.sum_mul, mul_comm (f x), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hnx (hf.nonneg x)

end DecayAndCentroid

section Grunbaum

private theorem lintegral_cdf_Iic_zero {f : ℝ → ℝ} (hnn : ∀ x, 0 ≤ f x) (hfi : Integrable f) :
    ∫⁻ x in Iic (0 : ℝ), ENNReal.ofReal (∫ t in Iic x, f t) =
      ∫⁻ t in Iic (0 : ℝ), ENNReal.ofReal (-t) * ENNReal.ofReal (f t) := by
  have hmeas : AEMeasurable (fun p : ℝ × ℝ =>
      (if p.2 ≤ p.1 then (1 : ℝ≥0∞) else 0) * ENNReal.ofReal (f p.2))
      ((volume.restrict (Iic 0)).prod (volume.restrict (Iic 0))) :=
    (Measurable.ite (measurableSet_le measurable_snd measurable_fst) measurable_const
      measurable_const).aemeasurable.mul
      ((hfi.aemeasurable.ennreal_ofReal.mono_measure Measure.restrict_le_self)
        |>.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  calc ∫⁻ x in Iic (0 : ℝ), ENNReal.ofReal (∫ t in Iic x, f t)
      = ∫⁻ x in Iic (0 : ℝ),
          ∫⁻ t in Iic (0 : ℝ), (if t ≤ x then (1 : ℝ≥0∞) else 0) * ENNReal.ofReal (f t) := by
        refine setLIntegral_congr_fun measurableSet_Iic fun x hx => ?_
        rw [ofReal_integral_eq_lintegral_ofReal hfi.integrableOn (.of_forall hnn),
          ← lintegral_indicator measurableSet_Iic, ← lintegral_indicator measurableSet_Iic]
        refine lintegral_congr fun t => ?_
        by_cases ht : t ≤ x
        · simp [ht, ht.trans hx]
        · simp [ht, indicator_apply]
    _ = ∫⁻ t in Iic (0 : ℝ),
          ∫⁻ x in Iic (0 : ℝ), (if t ≤ x then (1 : ℝ≥0∞) else 0) * ENNReal.ofReal (f t) :=
        lintegral_lintegral_swap hmeas
    _ = ∫⁻ t in Iic (0 : ℝ), ENNReal.ofReal (-t) * ENNReal.ofReal (f t) := by
        refine setLIntegral_congr_fun measurableSet_Iic fun t _ => ?_
        rw [show (fun x => (if t ≤ x then (1 : ℝ≥0∞) else 0) * ENNReal.ofReal (f t)) =
            (Ici t).indicator (fun _ => ENNReal.ofReal (f t)) by
              ext x
              by_cases hx : t ≤ x <;> simp [hx],
          lintegral_indicator measurableSet_Ici, lintegral_const, Measure.restrict_apply_univ,
          Measure.restrict_apply measurableSet_Ici, Ici_inter_Iic, Real.volume_Icc, zero_sub,
          mul_comm]

private theorem lintegral_Ioi_zero_eq_Iic_neg (u : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioi (0 : ℝ), u x = ∫⁻ x in Iic (0 : ℝ), u (-x) := by
  have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding u (Ioi (0 : ℝ))
  have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by
    ext x
    simp
  rw [hpre] at hmp
  exact hmp.symm.trans (setLIntegral_congr Iio_ae_eq_Iic)

private theorem lintegral_cdf_balance {f : ℝ → ℝ} (hnn : ∀ x, 0 ≤ f x) (hfi : Integrable f)
    (hxm : Integrable (fun x => x * f x)) (hf1 : ∫ t, f t = 1) (hmean : ∫ t, t * f t = 0) :
    ∫⁻ x in Iic (0 : ℝ), ENNReal.ofReal (∫ t in Iic x, f t) =
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (1 - ∫ t in Iic x, f t) := by
  have hccdf (x : ℝ) : 1 - ∫ t in Iic x, f t = ∫ t in Iic (-x), f (-t) := by
    rw [integral_comp_neg_Iic, neg_neg]
    have hadd := integral_add_compl (s := Iic x) measurableSet_Iic hfi
    rw [compl_Iic, hf1] at hadd
    linarith
  have hrhs : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (1 - ∫ t in Iic x, f t) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal t * ENNReal.ofReal (f t) := by
    calc _ = ∫⁻ x in Iic (0 : ℝ), ENNReal.ofReal (∫ t in Iic x, f (-t)) := by
          rw [lintegral_Ioi_zero_eq_Iic_neg]
          simp_rw [hccdf, neg_neg]
      _ = ∫⁻ t in Iic (0 : ℝ), ENNReal.ofReal (-t) * ENNReal.ofReal (f (-t)) :=
          lintegral_cdf_Iic_zero (fun x => hnn (-x)) hfi.comp_neg
      _ = _ := (lintegral_Ioi_zero_eq_Iic_neg
          fun t => ENNReal.ofReal t * ENNReal.ofReal (f t)).symm
  rw [lintegral_cdf_Iic_zero hnn hfi, hrhs]
  have hsplit := integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic hxm
  rw [compl_Iic, hmean] at hsplit
  have hxm_neg : Integrable (fun t => (-t) * f t) (volume.restrict (Iic (0 : ℝ))) :=
    hxm.neg.integrableOn.congr_fun (fun t _ => (neg_mul t (f t)).symm) measurableSet_Iic
  have hl := ofReal_integral_eq_lintegral_ofReal hxm_neg
    ((ae_restrict_mem measurableSet_Iic).mono fun t ht => mul_nonneg (neg_nonneg.2 ht.out) (hnn t))
  have hr := ofReal_integral_eq_lintegral_ofReal hxm.integrableOn
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => mul_nonneg ht.out.le (hnn t))
  rw [setLIntegral_congr_fun measurableSet_Iic fun t ht =>
        (ENNReal.ofReal_mul (neg_nonneg.2 ht)).symm,
    setLIntegral_congr_fun measurableSet_Ioi fun t ht =>
        (ENNReal.ofReal_mul ht.le).symm, ← hl, ← hr]
  congr 1
  simp only [neg_mul, integral_neg]
  linarith

private theorem exists_cdf_exp_upper {G : ℝ → ℝ} (hG_lc : IsLogconcave G)
    (hG_mono : Monotone G) (hG0_pos : 0 < G 0) (hG0_lt : G 0 < 1)
    (hG_neg : ∃ a < 0, 0 < G a) (hG_top : Tendsto G atTop (𝓝 1)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, G x ≤ G 0 * exp (c * x) := by
  let S : Set ℝ := Function.support G
  have hconv : ConvexOn ℝ S (fun x => -log (G x)) :=
    (isLogconcave_iff_convex_support_concaveOn_log.1 hG_lc).2.2.neg
  have hslope_le {a y : ℝ} (ha : a < 0) (haS : a ∈ S) (hy : 0 < y) :
      (log (G y) - log (G 0)) / y ≤ (log (G 0) - log (G a)) / (-a) := by
    have hyS : y ∈ S := (hG0_pos.trans_le (hG_mono hy.le)).ne'
    have hsm := hconv.slope_mono_adjacent haS hyS ha hy
    linarith [show (-log (G 0) - -log (G a)) / (0 - a) = -((log (G 0) - log (G a)) / -a) by ring,
      show (-log (G y) - -log (G 0)) / (y - 0) = -((log (G y) - log (G 0)) / y) by ring]
  let Rset : Set ℝ := {s | ∃ y > 0, s = (log (G y) - log (G 0)) / y}
  have hne : Rset.Nonempty := ⟨(log (G 1) - log (G 0)) / 1, 1, one_pos, rfl⟩
  obtain ⟨a₀, ha₀, hGa₀⟩ := hG_neg
  have hbdd : BddAbove Rset := ⟨(log (G 0) - log (G a₀)) / (-a₀), by
    rintro _ ⟨y, hy, rfl⟩
    exact hslope_le ha₀ hGa₀.ne' hy⟩
  let c : ℝ := sSup Rset
  have hc_pos : 0 < c := by
    obtain ⟨y, hy⟩ := ((hG_top.eventually (Ioi_mem_nhds hG0_lt)).and (eventually_gt_atTop 0)).exists
    exact lt_of_lt_of_le (div_pos (sub_pos.2 (log_lt_log hG0_pos hy.1)) hy.2)
      (le_csSup hbdd ⟨y, hy.2, rfl⟩)
  refine ⟨c, hc_pos, fun x => ?_⟩
  rcases (hG_lc.nonneg x).eq_or_lt with hx0 | hxpos
  · rw [← hx0]
    positivity
  rw [← log_le_log_iff hxpos (mul_pos hG0_pos (exp_pos _)), log_mul hG0_pos.ne' (exp_pos _).ne',
    log_exp]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hle : c ≤ (log (G 0) - log (G x)) / (-x) := csSup_le hne fun _ ⟨y, hy, heq⟩ =>
      heq ▸ hslope_le hx hxpos.ne' hy
    rw [le_div_iff₀ (neg_pos.2 hx)] at hle
    linarith
  · simp
  · have hle := (div_le_iff₀ hx).1 (le_csSup hbdd ⟨x, hx, rfl⟩)
    linarith

private theorem setIntegral_Iic_zero_pos_of_mean_zero {f : ℝ → ℝ} (hnn : ∀ x, 0 ≤ f x)
    (hfi : Integrable f) (hxm : Integrable (fun x => x * f x))
    (hf1 : ∫ x, f x = 1) (hmean : ∫ x, x * f x = 0) : 0 < ∫ x in Iic (0 : ℝ), f x := by
  refine lt_of_le_of_ne (integral_nonneg hnn) fun h0 => ?_
  have hae_le : ∀ᵐ t ∂(volume.restrict (Iic (0 : ℝ))), f t = 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae (.of_forall hnn) hfi.integrableOn).1 h0.symm
  have h0_le : ∫ t in Iic (0 : ℝ), t * f t = 0 :=
    integral_eq_zero_of_ae (hae_le.mono fun t ht => by
      dsimp only [Pi.zero_apply]
      rw [ht, mul_zero])
  have h0_gt : ∫ t in Ioi (0 : ℝ), t * f t = 0 := by
    have hadd := integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic hxm
    rw [compl_Iic, hmean, h0_le, zero_add] at hadd
    exact hadd
  have hae_gt : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), t * f t = 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => mul_nonneg ht.out.le (hnn t))
      hxm.integrableOn).1 h0_gt
  have hae_f : f =ᵐ[volume] 0 := by
    filter_upwards [(ae_restrict_iff' measurableSet_Iic).1 hae_le,
      (ae_restrict_iff' measurableSet_Ioi).1 hae_gt] with t h1 h2
    by_cases ht : t ≤ 0
    · exact h1 ht
    · exact (mul_eq_zero.1 (h2 (not_le.1 ht))).resolve_left (not_le.1 ht).ne'
  linarith [integral_eq_zero_of_ae hae_f]

private theorem integral_neg_real (u : ℝ → ℝ) : ∫ x, u (-x) = ∫ x, u x :=
  (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (MeasurableEquiv.neg ℝ).measurableEmbedding u

private theorem exp_neg_one_le_setIntegral_Iic_zero {f : ℝ → ℝ} (hf : IsLogconcave f)
    (hfi : Integrable f) (hf1 : ∫ x, f x = 1) (hmean : ∫ x, x * f x = 0) :
    exp (-1) ≤ ∫ x in Iic (0 : ℝ), f x := by
  let G : ℝ → ℝ := fun x => ∫ t in Iic x, f t
  have hG_lc : IsLogconcave G := hf.setIntegral_Iic hfi
  have hG_mono : Monotone G := fun x y hxy =>
    setIntegral_mono_set hfi.integrableOn (.of_forall hf.nonneg)
      (.of_forall fun _ ht => ht.trans hxy)
  have hG_le1 (x : ℝ) : G x ≤ 1 :=
    (setIntegral_le_integral hfi (.of_forall hf.nonneg)).trans_eq hf1
  have hxm : Integrable (fun x => x * f x) := by
    simpa [smul_eq_mul, mul_comm] using hf.integrable_smul_id hfi
  have hG0_pos : 0 < G 0 := setIntegral_Iic_zero_pos_of_mean_zero hf.nonneg hfi hxm hf1 hmean
  have hG0_lt : G 0 < 1 := by
    have hneg_pos := setIntegral_Iic_zero_pos_of_mean_zero (f := fun x => f (-x))
      (fun x => hf.nonneg (-x)) hfi.comp_neg
      (by simpa [neg_mul] using hxm.neg.comp_neg)
      ((integral_neg_real f).trans hf1)
      (by simpa [neg_mul, integral_neg, hmean] using integral_neg_real (fun t => (-t) * f t))
    rw [integral_comp_neg_Iic, neg_zero] at hneg_pos
    have hadd := integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic hfi
    rw [compl_Iic, hf1] at hadd
    change G 0 + ∫ t in Ioi (0 : ℝ), f t = 1 at hadd
    linarith
  have hG_neg : ∃ a < 0, 0 < G a := by
    let s : ℕ → Set ℝ := fun n => Iic (-((n : ℝ) + 1)⁻¹)
    have hunion : (⋃ n : ℕ, s n) = Iio (0 : ℝ) := by
      ext t
      simp only [mem_iUnion, mem_Iic, mem_Iio, s]
      refine ⟨fun ⟨n, hn⟩ => hn.trans_lt (neg_lt_zero.2 (by positivity)), fun ht => ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.2 ht)
      exact ⟨n, by linarith [one_div ((n : ℝ) + 1)]⟩
    have hmono_s : Monotone s := fun m n hmn x hx =>
      hx.trans (neg_le_neg (inv_anti₀ (by positivity) (by gcongr)))
    have hint_s : IntegrableOn f (⋃ n, s n) := by
      rw [hunion]
      exact hfi.integrableOn
    have hlim := tendsto_setIntegral_of_monotone (fun _ => measurableSet_Iic) hmono_s hint_s
    rw [hunion, ← integral_Iic_eq_integral_Iio] at hlim
    obtain ⟨n, hn⟩ := (hlim.eventually (Ioi_mem_nhds hG0_pos)).exists
    exact ⟨-((n : ℝ) + 1)⁻¹, neg_lt_zero.2 (by positivity), hn⟩
  have hG_top : Tendsto G atTop (𝓝 1) := by
    have hlim := tendsto_integral_filter_of_dominated_convergence (fun t => f t)
      (.of_forall fun _ =>
        (hf.nullMeasurable volume).aemeasurable.aestronglyMeasurable.indicator measurableSet_Iic)
      (.of_forall fun x => .of_forall fun t => by
        rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ => hf.nonneg _) t)]
        exact indicator_le_self' (fun _ _ => hf.nonneg _) t)
      hfi
      (.of_forall fun t => tendsto_const_nhds.congr'
        ((eventually_ge_atTop t).mono fun x hx => (indicator_of_mem hx f).symm))
    simpa only [G, integral_indicator measurableSet_Iic, hf1] using hlim
  obtain ⟨c, hc, hG_exp⟩ := exists_cdf_exp_upper hG_lc hG_mono hG0_pos hG0_lt hG_neg hG_top
  let r : ℝ := c⁻¹
  have hr : 0 < r := inv_pos.2 hc
  have h1G_meas : AEMeasurable (fun x => ENNReal.ofReal (1 - G x)) volume :=
    (aemeasurable_const.sub (hG_lc.nullMeasurable volume).aemeasurable).ennreal_ofReal
  have hlow : ENNReal.ofReal r ≤ ∫⁻ x in Iic r, ENNReal.ofReal (G x) := by
    rw [← Iic_union_Ioc_eq_Iic hr.le, lintegral_union measurableSet_Ioc (Iic_disjoint_Ioc le_rfl),
      lintegral_cdf_balance hf.nonneg hfi hxm hf1 hmean,
      ← Ioc_union_Ioi_eq_Ioi hr.le, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
      add_right_comm, ← lintegral_add_left' h1G_meas.restrict]
    refine le_trans (le_of_eq ?_) le_self_add
    calc ENNReal.ofReal r = ∫⁻ _ in Ioc 0 r, (1 : ℝ≥0∞) := by simp [Real.volume_Ioc]
      _ = ∫⁻ x in Ioc 0 r, (ENNReal.ofReal (1 - G x) + ENNReal.ofReal (G x)) := by
          refine setLIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
          rw [← ENNReal.ofReal_add (sub_nonneg.2 (hG_le1 x)) (hG_lc.nonneg x)]
          simp
  have hup : ∫⁻ x in Iic r, ENNReal.ofReal (G x) ≤ ENNReal.ofReal (G 0 * exp 1 / c) := by
    calc ∫⁻ x in Iic r, ENNReal.ofReal (G x)
        ≤ ∫⁻ x in Iic r, ENNReal.ofReal (G 0 * exp (c * x)) :=
          setLIntegral_mono_ae' measurableSet_Iic (.of_forall fun x _ =>
            ENNReal.ofReal_le_ofReal (hG_exp x))
      _ = ENNReal.ofReal (∫ x in Iic r, G 0 * exp (c * x)) :=
          (ofReal_integral_eq_lintegral_ofReal
            ((integrableOn_exp_mul_Iic hc r).const_mul (G 0))
            (.of_forall fun _ => by positivity)).symm
      _ = ENNReal.ofReal (G 0 * exp 1 / c) := by
          rw [integral_const_mul, integral_exp_mul_Iic hc r, mul_inv_cancel₀ hc.ne', mul_div_assoc]
  have hineq := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (hlow.trans hup)
  rw [show r = 1 / c from (one_div c).symm, div_le_div_iff_of_pos_right hc] at hineq
  rw [exp_neg]
  exact (inv_le_iff_one_le_mul₀ (exp_pos 1)).2 (by linarith)

/-- **Lovász–Vempala Lemma 5.4 (1D lower tail)**: for every integrable log-concave probability
density `f : ℝ → ℝ`, the left halfline `(-∞, μ]` ending at the mean `μ = ∫ t, t * f t` carries
mass at least `Real.exp (-1)` ([LovaszVempala2007], Lemma 5.4, p. 16). -/
theorem IsLogconcave.exp_neg_one_le_setIntegral_Iic_mean {f : ℝ → ℝ} (hf : IsLogconcave f)
    (hfi : Integrable f) (hf1 : ∫ x, f x = 1) :
    exp (-1) ≤ ∫ x in Iic (∫ t, t * f t), f x := by
  let m : ℝ := ∫ t, t * f t
  let g : ℝ → ℝ := fun x => f (x + m)
  have hg_lc : IsLogconcave g :=
    hf.comp_affineMap (AffineMap.id ℝ ℝ + AffineMap.const ℝ ℝ m)
  have hg_int : Integrable g := hfi.comp_add_right m
  have hg1 : ∫ x, g x = 1 := (integral_add_right_eq_self f m).trans hf1
  have hxm : Integrable (fun t => t * f t) := by
    simpa [smul_eq_mul, mul_comm] using hf.integrable_smul_id hfi
  have hg_mean : ∫ x, x * g x = 0 := by
    have hshift : ∫ x, (x + m - m) * f (x + m) = ∫ t, (t - m) * f t :=
      integral_add_right_eq_self (fun t => (t - m) * f t) m
    simp only [add_sub_cancel_right] at hshift
    rw [hshift, show (fun t => (t - m) * f t) = fun t => t * f t - m * f t by ext; ring,
      integral_sub hxm (hfi.const_mul m), integral_const_mul, hf1, mul_one, sub_self]
  have hshift_Iic : ∫ x in Iic (0 : ℝ), g x = ∫ x in Iic m, f x := by
    rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic,
      ← integral_add_right_eq_self ((Iic m).indicator f) m]
    congr 1
    ext x
    by_cases hx : x ≤ 0
    · simp [g, hx, show x + m ≤ m by linarith]
    · simp [g, hx, show ¬ x + m ≤ m by linarith]
  exact hshift_Iic ▸ exp_neg_one_le_setIntegral_Iic_zero hg_lc hg_int hg1 hg_mean

/-- **Lovász–Vempala Lemma 5.4 (1D upper tail)**: for every integrable log-concave probability
density `f : ℝ → ℝ`, the right halfline `[μ, ∞)` starting at the mean `μ = ∫ t, t * f t` carries
mass at least `Real.exp (-1)` ([LovaszVempala2007], Lemma 5.4, p. 16). -/
theorem IsLogconcave.exp_neg_one_le_setIntegral_Ici_mean {f : ℝ → ℝ} (hf : IsLogconcave f)
    (hfi : Integrable f) (hf1 : ∫ x, f x = 1) :
    exp (-1) ≤ ∫ x in Ici (∫ t, t * f t), f x := by
  let g : ℝ → ℝ := fun x => f (-x)
  have hg_lc : IsLogconcave g :=
    hf.comp_affineMap (-(LinearMap.id (R := ℝ) (M := ℝ))).toAffineMap
  have hg_int : Integrable g := hfi.comp_neg
  have hg1 : ∫ x, g x = 1 := (integral_neg_real f).trans hf1
  have hgm : ∫ t, t * g t = -(∫ t, t * f t) := by
    simpa [g, neg_mul, integral_neg] using integral_neg_real (fun t => (-t) * f t)
  have hres := hg_lc.exp_neg_one_le_setIntegral_Iic_mean hg_int hg1
  rw [hgm, integral_comp_neg_Iic, neg_neg] at hres
  exact hres.trans_eq integral_Ici_eq_integral_Ioi.symm

/-- **Lovász–Vempala Lemma 5.12 (Grünbaum's inequality)**: for every integrable log-concave
probability density `f : E → ℝ` on a finite-dimensional real normed space (with additive Haar
measure `μ`), any closed halfspace `{x | c ≤ ℓ x}` containing the centroid `∫ y, f y • y ∂μ` has
integral at least `Real.exp (-1)` ([LovaszVempala2007], Lemma 5.12, p. 24). -/
theorem IsLogconcave.exp_neg_one_le_setIntegral_halfspace {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {f : E → ℝ} (hf : IsLogconcave f)
    {μ : Measure E} [μ.IsAddHaarMeasure] (hfi : Integrable f μ) (hf1 : ∫ x, f x ∂μ = 1)
    (ℓ : E →ₗ[ℝ] ℝ) {c : ℝ} (hc : c ≤ ℓ (∫ y, f y • y ∂μ)) :
    exp (-1) ≤ ∫ x in {x | c ≤ ℓ x}, f x ∂μ := by
  have hmono : ∫ x in {x | ℓ (∫ y, f y • y ∂μ) ≤ ℓ x}, f x ∂μ ≤ ∫ x in {x | c ≤ ℓ x}, f x ∂μ :=
    setIntegral_mono_set hfi.integrableOn (.of_forall hf.nonneg)
      (.of_forall fun _ hx => hc.trans hx)
  refine le_trans ?_ hmono
  by_cases h0 : ℓ = 0
  · simp only [h0, LinearMap.zero_apply, le_refl, ofPred_true, Measure.restrict_univ, hf1]
    exact exp_le_one_iff.2 (by norm_num)
  obtain ⟨g, hg_lc, hg_int, hmap⟩ := hf.exists_density_map_affineMap (ν := volume) hfi
    ℓ.toAffineMap (linearMap_toAffineMap_surjective h0)
  have hℓ_cont : Continuous ℓ := LinearMap.continuous_of_finiteDimensional ℓ
  let νf := μ.withDensity (fun x => ENNReal.ofReal (f x))
  let νg := volume.withDensity (fun t => ENNReal.ofReal (g t))
  have hmap' : νf.map ℓ = νg := hmap
  have hfm : AEMeasurable (fun x => ENNReal.ofReal (f x)) μ :=
    (hf.nullMeasurable μ).aemeasurable.ennreal_ofReal
  have hgm : AEMeasurable (fun t => ENNReal.ofReal (g t)) volume :=
    (hg_lc.nullMeasurable volume).aemeasurable.ennreal_ofReal
  have hset (s : Set ℝ) (hs : MeasurableSet s) :
      ∫ t in s, g t = ∫ x in ℓ ⁻¹' s, f x ∂μ := by
    have hm_eq := congrArg (fun m => m s) hmap'
    rw [Measure.map_apply hℓ_cont.measurable hs, withDensity_apply _ hs,
      withDensity_apply _ (hs.preimage hℓ_cont.measurable)] at hm_eq
    rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hg_lc.nonneg)
      (integral_nonneg hf.nonneg),
      ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn (.of_forall hg_lc.nonneg),
      ofReal_integral_eq_lintegral_ofReal hfi.integrableOn (.of_forall hf.nonneg)]
    exact hm_eq.symm
  have hg1 : ∫ t, g t = 1 := by simpa [hf1] using hset univ MeasurableSet.univ
  have hg_mean : ∫ t, t * g t = ℓ (∫ y, f y • y ∂μ) := by
    have hcomp := (LinearMap.toContinuousLinearMap ℓ).integral_comp_comm
      (hf.integrable_smul_id hfi)
    have h1 : ∫ t, t ∂νg = ∫ x, ℓ x ∂νf := by
      rw [← hmap']
      exact integral_map hℓ_cont.aemeasurable aestronglyMeasurable_id
    have h2 : ∫ t, t ∂νg = ∫ t, t * g t := by
      rw [integral_withDensity_eq_integral_toReal_smul₀ hgm
        (.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (.of_forall fun t => ?_)
      simp [ENNReal.toReal_ofReal (hg_lc.nonneg t), mul_comm]
    have h3 : ∫ x, ℓ x ∂νf = ∫ x, f x * ℓ x ∂μ := by
      rw [integral_withDensity_eq_integral_toReal_smul₀ hfm
        (.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp [ENNReal.toReal_ofReal (hf.nonneg x)]
    calc ∫ t, t * g t = ∫ x, f x * ℓ x ∂μ := h2.symm.trans (h1.trans h3)
      _ = ∫ x, (LinearMap.toContinuousLinearMap ℓ) (f x • x) ∂μ := by
          simp [map_smul, smul_eq_mul]
      _ = ℓ (∫ y, f y • y ∂μ) := hcomp
  have h1d := hg_lc.exp_neg_one_le_setIntegral_Ici_mean hg_int hg1
  rw [hg_mean, hset (Ici _) measurableSet_Ici] at h1d
  exact h1d

end Grunbaum

section Witnesses

private example : IsLogconcave ((Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ))) :=
  isLogconcave_indicator_one (convex_Icc 0 1)

private example : ¬ IsLogconcave (fun x : ℝ => x ^ 2) := by
  intro h
  have hmid := h.rpow_mul_le (-1) 1 (2⁻¹ : ℝ) (by norm_num)
  norm_num at hmid

private example : ¬ IsLogconcave (fun _ : ℝ => (-1 : ℝ)) := fun h => by
  linarith [h.nonneg 0]

private example :
    let f : ℝ → ℝ := (Ici (-1 : ℝ)).indicator (fun x => exp (-(x + 1)))
    IsLogconcave f ∧ ∫ x, f x = 1 ∧ ∫ x, x * f x = 0 ∧
      ∫ x in Ici (0 : ℝ), f x = exp (-1) := by
  intro f
  have hconc : ConcaveOn ℝ (Ici (-1 : ℝ)) (fun x => -(x + 1)) :=
    ((convexOn_id (convex_Ici _)).add (convexOn_const 1 (convex_Ici _))).neg
  have hlc : IsLogconcave f := isLogconcave_indicator_exp hconc
  have heq_exp (x : ℝ) : exp (-(x + 1)) = exp (-1) * exp ((-1) * x) := by
    rw [← exp_add]
    congr 1
    ring
  have hint_tail (a : ℝ) : ∫ x in Ioi a, exp (-(x + 1)) = exp (-(a + 1)) := by
    simp_rw [heq_exp]
    rw [integral_const_mul, integral_exp_mul_Ioi (a := -1) (by norm_num) a]
    simp only [neg_mul, one_mul, div_neg, div_one, neg_neg, ← exp_add]
  have hf1 : ∫ x, f x = 1 := by
    rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, hint_tail]
    simp
  have htail : ∫ x in Ici (0 : ℝ), f x = exp (-1) := by
    have hcongr : ∫ x in Ici (0 : ℝ), f x = ∫ x in Ici (0 : ℝ), exp (-(x + 1)) :=
      setIntegral_congr_fun measurableSet_Ici fun x hx =>
        indicator_of_mem (show (-1 : ℝ) ≤ x by linarith [mem_Ici.1 hx]) _
    rw [hcongr, integral_Ici_eq_integral_Ioi, hint_tail]
    simp
  have hmean : ∫ x, x * f x = 0 := by
    have hfi : Integrable f := by
      rw [integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
      have hi := (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) (-1 : ℝ)).const_mul (exp (-1))
      simpa only [IntegrableOn, heq_exp] using hi
    have hxm : IntegrableOn (fun x => x * exp (-(x + 1))) (Ioi (-1)) :=
      (hlc.integrable_smul_id hfi).integrableOn.congr_fun
        (fun x hx => by simp [f, show (-1 : ℝ) ≤ x by linarith [mem_Ioi.1 hx], mul_comm])
        measurableSet_Ioi
    rw [show (fun x => x * f x) = (Ici (-1 : ℝ)).indicator (fun x => x * exp (-(x + 1))) by
          ext x
          by_cases hx : (-1 : ℝ) ≤ x <;> simp [f, hx],
      integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
    have hlim := intervalIntegral_tendsto_integral_Ioi (-1 : ℝ) hxm tendsto_id
    have heval (b : ℝ) : ∫ x in (-1 : ℝ)..b, x * exp (-(x + 1)) = -(b + 1) * exp (-(b + 1)) := by
      have hd : ∀ x ∈ uIcc (-1 : ℝ) b,
          HasDerivAt (fun t => -(t + 1) * exp (-(t + 1))) (x * exp (-(x + 1))) x := fun x _ => by
        have h1 : HasDerivAt (fun t => -(t + 1)) (-1) x := ((hasDerivAt_id x).add_const 1).neg
        exact (h1.mul h1.exp).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_id.mul (by fun_prop)).intervalIntegrable _ _)]
      simp
    simp_rw [heval] at hlim
    have h0 : Tendsto (fun u : ℝ => u * exp (-u)) atTop (𝓝 0) := by
      simpa using tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hshift : Tendsto (fun x : ℝ => x + 1) atTop atTop :=
      tendsto_id.atTop_add tendsto_const_nhds
    have h0' : Tendsto (fun x : ℝ => -(x + 1) * exp (-(x + 1))) atTop (𝓝 0) := by
      have ht := (h0.comp hshift).neg
      rw [neg_zero] at ht
      exact ht.congr fun x => by dsimp only [Function.comp_apply, Pi.neg_apply]; rw [neg_mul]
    exact tendsto_nhds_unique hlim h0'
  exact ⟨hlc, hf1, hmean, htail⟩

end Witnesses

end Cslib.ForMathlib.Analysis
