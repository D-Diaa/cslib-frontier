/-
Copyright (c) 2026 Axiom Math, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.NumberTheory.NumberFieldTheta.FractionalIdealShapeLattice
public import CslibFrontier.Foundations.NumberTheory.NumberFieldTheta.UnitSlabIntegration

/-!
# Centered fractional ideal theta series and Poisson transformation

Normalizes `fractionalShapeIdealTheta K I q hq` along the covolume-`t` slice `mixedThetaShape`
and establishes Hecke's centered theta transformation formula
`mixedRadialTheta K I (1 / t) u = (t : ℂ) * mixedRadialTheta K (traceDualIdealUnit K I) t (-u)`
and its angular average over the fundamental log-unit cube `unitAngularParamSet K`
([Hecke1917Zeta, §2, pp. 82–84; §3, pp. 86–87]).

## Main definitions

* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.mixedThetaCovolume`: the base ideal lattice
  covolume `absNorm I * √|discr K|`.
* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.mixedThetaShape`: place-wise radial scale
  `q(I, t, u)` making `shapeIdealLattice K I q hq` have covolume `t`.
* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.mixedRadialTheta`: the centered fractional ideal
  theta series at volume parameter `t` and unit-cube angle `u`.
* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.mixedAngularAverage` and
  `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.mixedNegAngularAverage`: angular integrals of
  `mixedRadialTheta` over `unitAngularParamSet K`.

## Main results

* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.covolume_shapeIdealLattice_mixedThetaShape`:
  for `0 < t`, `ZLattice.covolume (shapeIdealLattice K I (mixedThetaShape K I t u) _) = t`.
* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.mixedRadialTheta_poisson`:
  pointwise centered theta transformation formula ([Hecke1917Zeta, §2, pp. 83–84]).
* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.mixedAngularAverage_poisson`:
  angular-averaged centered theta transformation formula ([Hecke1917Zeta, §3, pp. 86–87]).

## References

* E. Hecke, *Über die Zetafunktion beliebiger algebraischer Zahlkörper* [Hecke1917Zeta], §§2–3,
  pp. 82–87.
* Ported and consolidated from `AxiomMath/DedekindZetaZeroFree` commit
  `15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4` (`MixedThetaDefinitions.lean` and
  `CenteredPoissonSummation.lean`, Apache-2.0).
-/

public section

noncomputable section

open Complex MeasureTheory Module NumberField NumberField.InfinitePlace NumberField.Units
  NumberField.Units.dirichletUnitTheorem mixedEmbedding mixedEmbedding.fundamentalCone
open scoped nonZeroDivisors

namespace Cslib.ForMathlib.NumberTheory.NumberFieldTheta

variable (K : Type*) [Field K] [NumberField K]

/-- Base ideal lattice covolume `absNorm I * √|discr K|` ([Hecke1917Zeta, §1, p. 81]). -/
@[expose] def mixedThetaCovolume (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : ℝ :=
  (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) * Real.sqrt |(discr K : ℝ)|

private theorem mixedThetaCovolume_pos (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    0 < mixedThetaCovolume K I := by
  have hnorm : (0 : ℝ) < FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) := by
    exact_mod_cast (FractionalIdeal.absNorm_nonneg _).lt_of_ne'
      (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero I))
  have hdisc : 0 < Real.sqrt |(discr K : ℝ)| :=
    Real.sqrt_pos.mpr (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))
  exact mul_pos hnorm hdisc

private theorem mixedThetaCovolume_traceDualIdealUnit (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    mixedThetaCovolume K (traceDualIdealUnit K I) = (mixedThetaCovolume K I)⁻¹ := by
  have hnorm := congrArg (Rat.cast (K := ℝ)) (absNorm_traceDualIdealUnit K I)
  have hone := congrArg (Rat.cast (K := ℝ)) (absNorm_traceDual_one K)
  rw [Rat.cast_mul, Rat.cast_inv] at hnorm
  rw [Rat.cast_inv, Rat.cast_abs, Rat.cast_intCast] at hone
  rw [mixedThetaCovolume, mixedThetaCovolume, hnorm, hone]
  have hsqrt : Real.sqrt |(discr K : ℝ)| ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K))))
  have hmul : |(discr K : ℝ)|⁻¹ * Real.sqrt |(discr K : ℝ)| =
      (Real.sqrt |(discr K : ℝ)|)⁻¹ := by
    field_simp [hsqrt]
    grind [Real.sq_sqrt (abs_nonneg (discr K : ℝ))]
  calc
    ((|(discr K : ℝ)|)⁻¹ * (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ)⁻¹) *
        Real.sqrt |(discr K : ℝ)| =
      (|(discr K : ℝ)|⁻¹ * Real.sqrt |(discr K : ℝ)|) *
        (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ)⁻¹ := by ring
    _ = (Real.sqrt |(discr K : ℝ)|)⁻¹ *
        (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ)⁻¹ := by rw [hmul]
    _ = ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
        Real.sqrt |(discr K : ℝ)|)⁻¹ := by rw [mul_inv, mul_comm]

/-- Place-wise scaling vector `q(I, t, u)` giving `shapeIdealLattice` covolume `t`
([Hecke1917Zeta, §§2–3, pp. 82–87]). -/
@[expose] def mixedThetaShape (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : ℝ)
    (u : {w : InfinitePlace K // w ≠ w₀} → ℝ) : InfinitePlace K → ℝ :=
  expMapBasis
    (unitSlabCoordinates
      ((Real.log t - Real.log (mixedThetaCovolume K I)) / (Module.finrank ℚ K : ℝ)) u)

/-- Every coordinate of `mixedThetaShape K I t u` is strictly positive. -/
theorem mixedThetaShape_pos (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : ℝ)
    (u : {w : InfinitePlace K // w ≠ w₀} → ℝ) (w : InfinitePlace K) :
    0 < mixedThetaShape K I t u w :=
  expMapBasis_pos _ w

private theorem expMapBasis_neg_apply (x : realSpace K) (w : InfinitePlace K) :
    expMapBasis (-x) w = (expMapBasis x w)⁻¹ := by
  classical
  rw [expMapBasis_apply', expMapBasis_apply']
  simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Real.exp_neg]
  have hprod :
      (∏ i : {w : InfinitePlace K // w ≠ w₀},
          w (fundSystem K ((Units.equivFinRank K).symm i)) ^ (-x i)) =
        (∏ i : {w : InfinitePlace K // w ≠ w₀},
          w (fundSystem K ((Units.equivFinRank K).symm i)) ^ x i)⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact Real.rpow_neg (apply_nonneg _ _) _
  rw [hprod, mul_inv]

private theorem mixedThetaShape_inv_eq (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    {t : ℝ} (ht : 0 < t) (u : {w : InfinitePlace K // w ≠ w₀} → ℝ) :
    (fun w ↦ (mixedThetaShape K I (1 / t) u w)⁻¹) =
      mixedThetaShape K (traceDualIdealUnit K I) t (-u) := by
  have hrad :
      -((Real.log (1 / t) - Real.log (mixedThetaCovolume K I)) / (Module.finrank ℚ K : ℝ)) =
        (Real.log t - Real.log (mixedThetaCovolume K (traceDualIdealUnit K I))) /
          (Module.finrank ℚ K : ℝ) := by
    have ht0 : t ≠ 0 := ne_of_gt ht
    have hcov0 : mixedThetaCovolume K I ≠ 0 := ne_of_gt (mixedThetaCovolume_pos K I)
    rw [one_div, Real.log_inv, mixedThetaCovolume_traceDualIdealUnit, Real.log_inv]
    field_simp
    ring
  ext w
  rw [mixedThetaShape, mixedThetaShape, ← expMapBasis_neg_apply, ← unitSlabCoordinates_neg, hrad]

open Classical in
private theorem prod_places_sq_eq_prod_mult (q : InfinitePlace K → ℝ) :
    (∏ w : {w : InfinitePlace K // IsReal w}, q w.val) *
      ∏ w : {w : InfinitePlace K // IsComplex w}, (q w.val) ^ 2 =
      ∏ w : InfinitePlace K, q w ^ w.mult := by
  classical
  rw [← Fintype.prod_subtype_mul_prod_subtype (p := fun w : InfinitePlace K ↦ IsReal w)
    (fun w ↦ q w ^ w.mult)]
  congr 1
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    simp
  · rw [Fintype.prod_equiv
      (Equiv.subtypeEquivRight fun w : InfinitePlace K ↦ not_isReal_iff_isComplex)]
    intro w
    simp [InfinitePlace.IsComplex.mult_eq_two (not_isReal_iff_isComplex.mp w.property)]

open Classical in
/-- For `0 < t`, `shapeIdealLattice K I (mixedThetaShape K I t u)` has covolume `t`. -/
theorem covolume_shapeIdealLattice_mixedThetaShape (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    {t : ℝ} (ht : 0 < t) (u : {w : InfinitePlace K // w ≠ w₀} → ℝ) :
    ZLattice.covolume
        (shapeIdealLattice K I (mixedThetaShape K I t u)
          (fun w ↦ ne_of_gt (mixedThetaShape_pos K I t u w))) = t := by
  rw [covolume_shapeIdealLattice, prod_places_sq_eq_prod_mult, mixedThetaShape,
    prod_expMapBasis_pow, unitSlabCoordinates_apply_w₀]
  have hfin : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hcov : 0 < mixedThetaCovolume K I := mixedThetaCovolume_pos K I
  have hexp :
      Real.exp ((Real.log t - Real.log (mixedThetaCovolume K I)) / (Module.finrank ℚ K : ℝ)) ^
          Module.finrank ℚ K =
        t / mixedThetaCovolume K I := by
    rw [← Real.exp_natCast_mul]
    have harg : (Module.finrank ℚ K : ℝ) *
        ((Real.log t - Real.log (mixedThetaCovolume K I)) / (Module.finrank ℚ K : ℝ)) =
        Real.log t - Real.log (mixedThetaCovolume K I) := by
      field_simp [hfin]
    rw [harg, Real.exp_sub, Real.exp_log ht, Real.exp_log hcov]
  rw [hexp, abs_of_pos (div_pos ht hcov)]
  change (t / mixedThetaCovolume K I) * mixedThetaCovolume K I = t
  exact div_mul_cancel₀ t (ne_of_gt hcov)

/-- Centered fractional ideal theta series `ϑ(I, t, u)` ([Hecke1917Zeta, §§2–3, pp. 82–87]). -/
@[expose] def mixedRadialTheta (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : ℝ)
    (u : {w : InfinitePlace K // w ≠ w₀} → ℝ) : ℂ :=
  fractionalShapeIdealTheta K I (mixedThetaShape K I t u)
    (fun w ↦ ne_of_gt (mixedThetaShape_pos K I t u w))

/-- Centered theta transformation formula:
`mixedRadialTheta K I (1 / t) u = t * mixedRadialTheta K (traceDualIdealUnit K I) t (-u)`
([Hecke1917Zeta, §2, pp. 83–84]). -/
theorem mixedRadialTheta_poisson (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {t : ℝ} (ht : 0 < t)
    (u : {w : InfinitePlace K // w ≠ w₀} → ℝ) :
    mixedRadialTheta K I (1 / t) u =
      (t : ℂ) * mixedRadialTheta K (traceDualIdealUnit K I) t (-u) := by
  rw [mixedRadialTheta,
    fractionalShapeIdealTheta_poissonSummation K I (mixedThetaShape K I (1 / t) u)
      (fun w ↦ ne_of_gt (mixedThetaShape_pos K I (1 / t) u w)),
    covolume_shapeIdealLattice_mixedThetaShape K I (one_div_pos.mpr ht) u]
  have hcov : (((1 / t : ℝ) : ℂ))⁻¹ = (t : ℂ) := by
    push_cast
    simp
  have hshape : (fun w ↦ (mixedThetaShape K I (1 / t) u w)⁻¹) =
      mixedThetaShape K (traceDualIdealUnit K I) t (-u) :=
    mixedThetaShape_inv_eq K I ht u
  rw [hcov]
  congr 1
  simp_rw [hshape]
  rfl

open Classical in
/-- Angular average of `mixedRadialTheta K I t` over the fundamental unit cube
`unitAngularParamSet K` ([Hecke1917Zeta, §3, pp. 86–87]). -/
@[expose] def mixedAngularAverage (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : ℝ) : ℂ :=
  ∫ u in unitAngularParamSet K, mixedRadialTheta K I t u

open Classical in
/-- Reflected angular average `∫ u in unitAngularParamSet K, mixedRadialTheta K I t (-u)`. -/
@[expose] def mixedNegAngularAverage (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : ℝ) : ℂ :=
  ∫ u in unitAngularParamSet K, mixedRadialTheta K I t (-u)

open Classical in
/-- Angular-averaged centered theta transformation identity:
`mixedAngularAverage K I (1 / t) = t * mixedNegAngularAverage K (traceDualIdealUnit K I) t`
([Hecke1917Zeta, §3, pp. 86–87]). -/
theorem mixedAngularAverage_poisson (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {t : ℝ} (ht : 0 < t) :
    mixedAngularAverage K I (1 / t) =
      (t : ℂ) * mixedNegAngularAverage K (traceDualIdealUnit K I) t := by
  rw [mixedAngularAverage, mixedNegAngularAverage]
  calc
    (∫ u in unitAngularParamSet K, mixedRadialTheta K I (1 / t) u) =
        ∫ u in unitAngularParamSet K,
          (t : ℂ) * mixedRadialTheta K (traceDualIdealUnit K I) t (-u) :=
      setIntegral_congr_fun measurableSet_unitAngularParamSet
        fun u _ ↦ mixedRadialTheta_poisson K I ht u
    _ = (t : ℂ) * ∫ u in unitAngularParamSet K,
          mixedRadialTheta K (traceDualIdealUnit K I) t (-u) := by
      simpa [smul_eq_mul] using
        (integral_smul (𝕜 := ℂ) (t : ℂ)
          (fun u ↦ mixedRadialTheta K (traceDualIdealUnit K I) t (-u))
          (μ := volume.restrict (unitAngularParamSet K)))

private example (t : ℝ) (ht : 0 < t) :
    mixedRadialTheta ℚ 1 (1 / t) 0 =
      (t : ℂ) * mixedRadialTheta ℚ (traceDualIdealUnit ℚ 1) t (-0) :=
  mixedRadialTheta_poisson ℚ 1 ht 0

private example : mixedThetaCovolume ℚ 1 = 1 := by
  simp [mixedThetaCovolume]

end Cslib.ForMathlib.NumberTheory.NumberFieldTheta

end
