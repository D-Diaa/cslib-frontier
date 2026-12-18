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
public import CslibFrontier.Crypto.Computational.LWE.ExtendedLWE.ReductionHelpers

import CslibFrontier.Crypto.Computational.LWE.ExtendedLWE.EllipsoidTiling
import CslibFrontier.Foundations.MeasureTheory.Measure.TotalVariation.Integral
import CslibFrontier.Foundations.MeasureTheory.Measure.TotalVariation.Map
import CslibFrontier.Foundations.Probability.Gaussian.Measure
import CslibFrontier.Foundations.Probability.Gaussian.ShiftBounds
import CslibFrontier.Probability.StatisticalDistance.TotalVariation

/-!
# Extended LWE Uniform-Distribution Reduction (Internal)

Total-variation bound between the pushed-forward uniform `FirstErrorless` distribution under
`extLWERedKernel` and `extLWEUnifSample`.
-/

open scoped Matrix Matrix.Norms.L2Operator BigOperators
open ProbabilityTheory MeasureTheory
open Cslib.Crypto.LWE.ModulusSwitch
open Cslib.Crypto.SIS.MR07

namespace Cslib.Crypto.LWE.ExtendedLWE

public section
private lemma closeTo_of_singleton_le {Ω : Type*} [Countable Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ ν : Measure Ω) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {δ : ℝ} (hδ : 0 ≤ δ)
    (hle : ∀ ω : Ω, ENNReal.ofReal (1 - δ) * ν {ω} ≤ μ {ω}) :
    tvDist μ ν ≤ 2 * δ := by
  have hc : Cslib.Probability.CloseTo μ.toPMF ν.toPMF (ENNReal.ofReal δ) := by
    refine Cslib.Probability.CloseTo.of_le_apply hδ fun ω => ?_
    simpa only [Measure.toPMF_apply] using hle ω
  rw [Cslib.Probability.closeTo_ofReal_iff_tvDist_le hδ, Measure.toPMF_toMeasure,
    Measure.toPMF_toMeasure] at hc
  exact hc

private lemma extLWERedBtilde_unif_eq {m n : ℕ} (q : ℕ) [NeZero q] [NeZero m]
    (U : Matrix (Fin m) (Fin m) ℤ) (a' : Fin m → Fin n → ZMod q) (u0 : ZMod q)
    (u' : Fin (m - 1) → UnitAddCircle) (g' : Fin (m - 1) → ℝ) (f : Fin m → ℝ) (i : Fin m) :
    let b' : Fin m → UnitAddCircle := fun j =>
      if hj : j.val = 0 then zmodToCircle q u0
      else u' ⟨j.val - 1, by omega⟩ + ((g' ⟨j.val - 1, by omega⟩ : ℝ) : UnitAddCircle)
    let x_fe : Fin m → (Fin n → ZMod q) × UnitAddCircle := fun j => (a' j, b' j)
    let w0 : EuclideanSpace ℝ (Fin m) :=
      fracVecLin q fun k => U k ⟨0, NeZero.pos m⟩ * (u0.val : ℤ)
    let Tu' : EuclideanSpace ℝ (Fin m) :=
      WithLp.toLp 2 ((castRealMat (dropFirstCol U)) *ᵥ fun k => liftCircle (u' k))
    let x : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 ((castRealMat (dropFirstCol U)) *ᵥ g' + f)
    ((extLWERedBtilde U x_fe f) i : UnitAddCircle) =
      ((w0 i + Tu' i + x i : ℝ) : UnitAddCircle) := by
  intro b' x_fe w0 Tu' x
  have hsplit : ∑ j : Fin m, (U i j) • b' j =
      (U i ⟨0, NeZero.pos m⟩) • zmodToCircle q u0 +
      (∑ k : Fin (m - 1), (U i ⟨k.val + 1, by omega⟩) • u' k) +
      (∑ k : Fin (m - 1), (U i ⟨k.val + 1, by omega⟩) • ((g' k : ℝ) : UnitAddCircle)) := by
    rw [← Equiv.sum_comp (unitFinPredEquiv m), Fintype.sum_sum_type, Finset.univ_unique]
    simp [unitFinPredEquiv, b', Finset.sum_add_distrib, add_assoc]
  have hs1 : (U i ⟨0, NeZero.pos m⟩) • zmodToCircle q u0 = ((w0 i : ℝ) : UnitAddCircle) := by
    unfold zmodToCircle
    simp only [w0, fracVecLin, LinearMap.coe_mk, AddHom.coe_mk, PiLp.smul_apply, smul_eq_mul,
      toVecℤ]
    change (U i ⟨0, NeZero.pos m⟩) • (((u0.val : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle) = _
    rw [← QuotientAddGroup.mk_int_mul]
    congr 1
    push_cast
    ring
  have hs2 : (∑ k : Fin (m - 1), (U i ⟨k.val + 1, by omega⟩) • u' k) =
      ((Tu' i : ℝ) : UnitAddCircle) := by
    have hsub (k : Fin (m - 1)) : (U i ⟨k.val + 1, by omega⟩) • u' k =
        (((U i ⟨k.val + 1, by omega⟩ : ℝ) * liftCircle (u' k) : ℝ) : UnitAddCircle) := by
      conv_lhs => rw [← coe_liftCircle (u' k)]
      rw [← QuotientAddGroup.mk_zsmul]
      congr 1
      simp [zsmul_eq_mul]
    simp_rw [hsub, ← QuotientAddGroup.mk_sum]
    congr 1
  have hs3 : (∑ k : Fin (m - 1), (U i ⟨k.val + 1, by omega⟩) • ((g' k : ℝ) : UnitAddCircle)) =
      (((castRealMat (dropFirstCol U) *ᵥ g') i : ℝ) : UnitAddCircle) := by
    simp_rw [← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_sum, zsmul_eq_mul]
    congr 1
  calc ((extLWERedBtilde U x_fe f) i : UnitAddCircle)
      = (∑ j, (U i j) • b' j) + (f i : UnitAddCircle) := coe_liftCircle _
    _ = ((w0 i + Tu' i + x i : ℝ) : UnitAddCircle) := by
          rw [hsplit, hs1, hs2, hs3, ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add,
            ← QuotientAddGroup.mk_add]
          congr 1
          simp [x]
          ring

private lemma extLWERedOut_shift_unif {m n : ℕ} (q : ℕ) [NeZero q] [NeZero m]
    {z : Fin m → ℤ} {ξ : ℝ} {U : Matrix (Fin m) (Fin m) ℤ} (hU : IsQualityBasis z ξ U)
    (a' : Fin m → Fin n → ZMod q) (u0 : ZMod q) (u' : Fin (m - 1) → UnitAddCircle)
    (g' : Fin (m - 1) → ℝ) (f : Fin m → ℝ) :
    let b' : Fin m → UnitAddCircle := fun j =>
      if hj : j.val = 0 then zmodToCircle q u0
      else u' ⟨j.val - 1, by omega⟩ + ((g' ⟨j.val - 1, by omega⟩ : ℝ) : UnitAddCircle)
    let x_fe : Fin m → (Fin n → ZMod q) × UnitAddCircle := fun j => (a' j, b' j)
    let a_out : Fin m → Fin n → ZMod q := fun i => ∑ j : Fin m, (U i j : ZMod q) • a' j
    let u'_lift : Fin (m - 1) → ℝ := fun j => liftCircle (u' j)
    let x : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 ((castRealMat (dropFirstCol U)) *ᵥ g' + f)
    let Tu' : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 ((castRealMat (dropFirstCol U)) *ᵥ u'_lift)
    ∃ v_0 : ↥(gridLattice m q),
      extLWERedBtilde U x_fe f = (Tu' + x) + v_0.val ∧
      ∀ y : ↥(gridLattice m q),
        extLWERedOut q U z x_fe f (y + v_0) =
          (fun i => (a_out i, (U i ⟨0, NeZero.pos m⟩ : ZMod q) * u0 + gridMod q y.val i),
            extHint q z y.val) := by
  intro b' x_fe a_out u'_lift x Tu'
  have htx : WithLp.toLp 2 (castRealMat (dropFirstCol U) *ᵥ (u'_lift + g') + f) = Tu' + x := by
    ext i
    simp only [Tu', x, PiLp.add_apply, Matrix.mulVec_add, Pi.add_apply]
    ring
  simpa only [htx] using extLWERedOut_shift q hU x_fe
    (fun k => U k ⟨0, NeZero.pos m⟩ * (u0.val : ℤ))
    (fun k => (U k ⟨0, NeZero.pos m⟩ : ZMod q) * u0) (fun _ => by push_cast; simp)
    u'_lift g' f fun i => by
      rw [extLWERedBtilde_unif_eq q U a' u0 u' g' f i, htx, PiLp.add_apply, add_assoc]

private lemma measurable_unif_red_kernel {n m q : ℕ} [NeZero q] [NeZero m]
    (z : Fin m → ℤ) {s_p : ℝ} (U : Matrix (Fin m) (Fin m) ℤ) (hs_p : 0 < s_p) :
    Measurable fun p : (Fin m → Fin n → ZMod q) × (ZMod q × ((Fin (m - 1) → ℝ) ×
        EuclideanSpace ℝ (Fin m))) =>
      ((ZLattice.discreteGaussian (gridLattice m q) s_p hs_p
        (WithLp.toLp 2 ((castRealMat (dropFirstCol U)) *ᵥ p.snd.snd.fst) +
          p.snd.snd.snd)).toMeasure).map
        fun y =>
          (fun i => (p.fst i, (U i ⟨0, NeZero.pos m⟩ : ZMod q) * p.snd.fst +
            gridMod q y.val i), extHint q z y.val) :=
  measurable_discreteGaussian_map (gridLattice m q) s_p hs_p
    (fun p : (Fin m → Fin n → ZMod q) × (ZMod q × ((Fin (m - 1) → ℝ) ×
        EuclideanSpace ℝ (Fin m))) => (p.fst, p.snd.fst))
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    (fun p : (Fin m → Fin n → ZMod q) × (ZMod q × ((Fin (m - 1) → ℝ) ×
        EuclideanSpace ℝ (Fin m))) =>
      WithLp.toLp 2 ((castRealMat (dropFirstCol U)) *ᵥ p.snd.snd.fst) + p.snd.snd.snd)
    (((PiLp.continuous_toLp 2 _).measurable.comp
      ((continuous_mulVec_const _).measurable.comp
        (measurable_fst.comp (measurable_snd.comp measurable_snd)))).add
      (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    (fun (p : ((Fin m → Fin n → ZMod q) × ZMod q) × ↥(gridLattice m q)) =>
      (fun i => (p.fst.fst i, (U i ⟨0, NeZero.pos m⟩ : ZMod q) * p.fst.snd +
        gridMod q p.snd.val i), extHint q z p.snd.val))

/-- Uniform-case reduction kernel composed with `firstErrorlessUnifVec`, expressed as a `bind`
over `(a', u0, u', x)`. -/
lemma extLWERedKernel_comp_firstErrorlessUnifVec {n m q : ℕ} [NeZero q] [NeZero m]
    {z : Fin m → ℤ} {ξ α s_p : ℝ} (hξ : 0 < ξ) (hα : 0 < α) (hs_p : 0 < s_p)
    (U : Matrix (Fin m) (Fin m) ℤ) (hU : IsQualityBasis z ξ U) :
    (extLWERedKernel q z (ξ := ξ) (α := α) U hs_p) ∘ₘ (firstErrorlessUnifVec n m q) =
      (((Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure).prod
        ((Cslib.Probability.PMF.uniformOfFintype (ZMod q)).toMeasure.prod
          ((Measure.pi fun _ : Fin (m - 1) => volume.restrict (Set.Ioc (0 : ℝ) 1)).prod
            (volume.withDensity fun x : EuclideanSpace ℝ (Fin m) =>
              ENNReal.ofReal (gaussianWeight (ξ * α) x /
                (ξ * α) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m))))))).bind
        fun (a', (u0, (u', x))) =>
          ((ZLattice.discreteGaussian (gridLattice m q) s_p hs_p
              (WithLp.toLp 2 ((castRealMat (dropFirstCol U)) *ᵥ u') + x)).toMeasure).map
            fun y =>
              (fun i => (a' i, (U i ⟨0, NeZero.pos m⟩ : ZMod q) * u0 +
                gridMod q y.val i), extHint q z y.val) := by
  let μ_a := (Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure
  let μ_u0 := (Cslib.Probability.PMF.uniformOfFintype (ZMod q)).toMeasure
  let μ_h := Measure.pi fun _ : Fin (m - 1) => (volume : Measure UnitAddCircle)
  let μ_ioc := Measure.pi fun _ : Fin (m - 1) => volume.restrict (Set.Ioc (0 : ℝ) 1)
  let μ_g := Measure.pi fun _ : Fin (m - 1) => gaussianReal 0 (α ^ 2 / (2 * Real.pi)).toNNReal
  let ν_f := gaussianVec (sigmaF ξ α U)
  have _ : IsProbabilityMeasure ν_f :=
    ProbabilityTheory.isProbabilityMeasure_gaussianVec (sigmaF ξ α U)
  have _ := isProbabilityMeasure_restrict_Ioc_zero_one
  have _ : IsProbabilityMeasure μ_ioc := inferInstance
  have hre : firstErrorlessUnifVec n m q =
      (μ_a.prod (μ_u0.prod (μ_h.prod μ_g))).map
        (fun p j => (p.fst j, if hj : j.val = 0 then zmodToCircle q p.snd.fst
          else p.snd.snd.fst ⟨j.val - 1, by omega⟩ +
            ((p.snd.snd.snd ⟨j.val - 1, by omega⟩ : ℝ) : UnitAddCircle))) := by
    have _ : IsProbabilityMeasure (μ_h.prod μ_g) := inferInstance
    rw [firstErrorlessUnifVec_eq_map, ← map_haar_add_pi_eq_haar μ_g,
      prod_map_right _ (μ_h.prod μ_g) (by fun_prop),
      prod_map_right _ (μ_u0.prod (μ_h.prod μ_g)) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  let Ψ_a : (Fin m → Fin n → ZMod q) → (Fin m → Fin n → ZMod q) :=
    fun a' i => ∑ j, (U i j : ZMod q) • a' j
  let Ψ_u' : (Fin (m - 1) → UnitAddCircle) → Fin (m - 1) → ℝ := fun u' j => liftCircle (u' j)
  let Ψ_x : (Fin (m - 1) → ℝ) × (Fin m → ℝ) → EuclideanSpace ℝ (Fin m) :=
    fun p => WithLp.toLp 2 ((castRealMat (dropFirstCol U)) *ᵥ p.fst + p.snd)
  have hm_u' : Measurable Ψ_u' := measurable_pi_iff.mpr fun j =>
    liftCircle_measurable.comp (measurable_pi_apply j)
  have hm_x : Measurable Ψ_x := by dsimp only [Ψ_x]; fun_prop
  have hmap_mid : (μ_a.prod (μ_u0.prod (μ_h.prod (μ_g.prod ν_f)))).map
      (fun p => (Ψ_a p.fst, (p.snd.fst, (Ψ_u' p.snd.snd.fst, Ψ_x p.snd.snd.snd)))) =
      μ_a.prod (μ_u0.prod (μ_ioc.prod
        (volume.withDensity fun x : EuclideanSpace ℝ (Fin m) =>
          ENNReal.ofReal (gaussianWeight (ξ * α) x /
            (ξ * α) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))))) := by
    have hmap_u' : Measure.map Ψ_u' μ_h = μ_ioc := by
      change Measure.map (fun u' j => liftCircle (u' j))
        (Measure.pi fun _ => (volume : Measure UnitAddCircle)) = _
      rw [Measure.pi_map_pi (fun _ => liftCircle_measurable.aemeasurable), liftCircle_map_volume]
    have h4 : (μ_h.prod (μ_g.prod ν_f)).map (Prod.map Ψ_u' Ψ_x) =
        μ_ioc.prod (volume.withDensity fun x : EuclideanSpace ℝ (Fin m) =>
          ENNReal.ofReal (gaussianWeight (ξ * α) x /
            (ξ * α) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))) := by
      have h5 : Measure.map Ψ_x (μ_g.prod ν_f) = _ :=
        gaussianVec_ellipsoid_add_eq_gaussianWeight (castRealMat (dropFirstCol U)) hξ hα
          hU.right.right
      rw [← Measure.map_prod_map _ _ hm_u' hm_x, hmap_u', h5]
    have _ : IsProbabilityMeasure (μ_h.prod (μ_g.prod ν_f)) := inferInstance
    have h3 := prod_map_right μ_u0 (μ_h.prod (μ_g.prod ν_f)) (hm_u'.prodMap hm_x)
    rw [h4] at h3
    change (μ_a.prod (μ_u0.prod (μ_h.prod (μ_g.prod ν_f)))).map
      (Prod.map Ψ_a (Prod.map id (Prod.map Ψ_u' Ψ_x))) = _
    rw [← Measure.map_prod_map _ _ (measurable_of_countable Ψ_a)
        (measurable_id.prodMap (hm_u'.prodMap hm_x)),
      show Measure.map Ψ_a μ_a = μ_a from map_zmodMat_uniform (n := n) q U hU.left, h3]
  have _ : IsProbabilityMeasure (μ_u0.prod (μ_h.prod (μ_g.prod ν_f))) := inferInstance
  have _ : IsProbabilityMeasure ((μ_u0.prod (μ_h.prod μ_g)).prod ν_f) := inferInstance
  have hassoc_inner : ((μ_u0.prod (μ_h.prod μ_g)).prod ν_f) =
      (μ_u0.prod (μ_h.prod (μ_g.prod ν_f))).map
        (fun p : ZMod q × ((Fin (m - 1) → UnitAddCircle) × ((Fin (m - 1) → ℝ) × (Fin m → ℝ))) =>
          ((p.fst, (p.snd.fst, p.snd.snd.fst)), p.snd.snd.snd)) := by
    rw [← map_prod_assoc_symm μ_u0 (μ_h.prod μ_g) ν_f, ← map_prod_assoc_symm μ_h μ_g ν_f,
      prod_map_right μ_u0 (μ_h.prod (μ_g.prod ν_f)) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [extLWERedKernel_bind_eq, hre,
    prod_map_left (μ_a.prod (μ_u0.prod (μ_h.prod μ_g))) ν_f (by fun_prop),
    ← map_prod_assoc_symm μ_a (μ_u0.prod (μ_h.prod μ_g)) ν_f, hassoc_inner,
    prod_map_right μ_a (μ_u0.prod (μ_h.prod (μ_g.prod ν_f))) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop),
    Measure.bind_map (by fun_prop) (measurable_extLWERedStep q z U hs_p).aemeasurable,
    ← hmap_mid, Measure.bind_map (by fun_prop) (measurable_unif_red_kernel z U hs_p).aemeasurable]
  congr 1
  funext ⟨a', ⟨u0, ⟨u', ⟨g', f⟩⟩⟩⟩
  obtain ⟨v_0, hbt, hout⟩ := extLWERedOut_shift_unif q hU a' u0 u' g' f
  dsimp only [Function.comp_apply, Prod.map_apply, id_eq, extLWERedStep, Ψ_a, Ψ_u', Ψ_x]
  rw [hbt, ← ZLattice.map_add_discreteGaussian (gridLattice m q) s_p hs_p _ v_0,
    ← PMF.toMeasure_map _ _ (measurable_of_countable _),
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  exact congrArg (fun f => Measure.map f _) (funext hout)

/-- Equivalence between integer coordinates `(y0, y')` in the `U`-basis and `gridLattice m q`. -/
noncomputable def latticeUCoordsEquiv {m : ℕ} (q : ℕ) [NeZero q] [NeZero m]
    (U : Matrix (Fin m) (Fin m) ℤ) (hU : IsUnit U.det) :
    (ℤ × (Fin (m - 1) → ℤ)) ≃ ↥(gridLattice m q) :=
  let V := U⁻¹
  { toFun := fun p =>
      ⟨fracVecLin q (U *ᵥ finProdTailSplit m p), (ModulusSwitch.mem_gridLattice_iff _).mpr ⟨_, rfl⟩⟩
    invFun := fun y => (finProdTailSplit m).symm (V *ᵥ gridCoord q y.val)
    left_inv := fun p => by
      have hV := Matrix.nonsing_inv_mul U hU
      simp [V, gridCoord_fracVecLin, Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
    right_inv := fun y => by
      dsimp only
      have hUinv := Matrix.mul_nonsing_inv U hU
      rw [Equiv.apply_symm_apply, Matrix.mulVec_mulVec, hUinv, Matrix.one_mulVec]
      exact Subtype.ext (fracVecLin_gridCoord_of_mem q y.property) }

private lemma latticeUCoordsEquiv_hint_and_mod {m : ℕ} (q : ℕ) [NeZero q] [NeZero m]
    {z : Fin m → ℤ} {ξ : ℝ} {U : Matrix (Fin m) (Fin m) ℤ} (hU : IsQualityBasis z ξ U)
    (y0 : ℤ) (y' : Fin (m - 1) → ℤ) :
    let e := latticeUCoordsEquiv q U hU.left
    let c0 : ℤ := ∑ i : Fin m, U i ⟨0, NeZero.pos m⟩ * z i
    extHint q z (e (y0, y')).val = c0 * y0 ∧
      gridMod q (e (y0, y')).val =
        (zmodMat q U) *ᵥ finProdTailSplit m ((y0 : ZMod q), fun j => (y' j : ZMod q)) := by
  intro e c0
  have h_orth := hU.right.left
  refine ⟨?_, ?_⟩
  · change extHint q z (fracVecLin q (U *ᵥ finProdTailSplit m (y0, y'))) = c0 * y0
    rw [extHint_fracVecLin]
    simp_rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hsplit := sum_mul_finProdTailSplit m (fun j => ∑ i : Fin m, U i j * z i) y0 y'
    calc ∑ j : Fin m, ∑ i : Fin m, U i j * finProdTailSplit m (y0, y') j * z i
        = ∑ j : Fin m, (∑ i : Fin m, U i j * z i) * finProdTailSplit m (y0, y') j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = c0 * y0 + ∑ k : Fin (m - 1), (∑ i : Fin m, U i ⟨k.val + 1, by omega⟩ * z i) * y' k :=
            hsplit
      _ = c0 * y0 := by
            have hz0 : ∑ k : Fin (m - 1),
                (∑ i : Fin m, U i ⟨k.val + 1, by omega⟩ * z i) * y' k = 0 :=
              Finset.sum_eq_zero fun k _ => by
                have hk := h_orth k
                have hk' : ∑ i : Fin m, U i ⟨k.val + 1, by omega⟩ * z i = 0 := by
                  simpa [dropFirstCol, mul_comm] using hk
                rw [hk', zero_mul]
            rw [hz0, add_zero]
  · change gridMod q (fracVecLin q (U *ᵥ finProdTailSplit m (y0, y'))) = _
    rw [gridMod_fracVecLin]
    ext i
    simp only [zmodMat, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1; by_cases hj : j = 0 <;> simp [hj, finProdTailSplit]

/-- Singleton probability formula for `extLWEUnifSample` in `U`-basis lattice coordinates. -/
lemma extLWEUnifSample_singleton_eq {n m q : ℕ} [NeZero q] [NeZero m]
    {z : Fin m → ℤ} {ξ t : ℝ} {U : Matrix (Fin m) (Fin m) ℤ} (hU : IsQualityBasis z ξ U)
    (ht : 0 < t) (ω : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ) :
    let eL := latticeUCoordsEquiv q U hU.left
    let c0 : ℤ := ∑ i : Fin m, U i ⟨0, NeZero.pos m⟩ * z i
    let a_vec : Fin m → Fin n → ZMod q := fun i => (ω.fst i).fst
    extLWEUnifSample n m q ht z {ω} =
      (Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure {a_vec} *
        ((q : ENNReal)⁻¹ ^ m *
          ∑' y0 : ℤ, if c0 * y0 = ω.snd then
            ∑' y' : Fin (m - 1) → ℤ, (discreteGaussianGridPMF m q ht) (eL (y0, y')) else 0) := by
  intro eL c0 a_vec
  have _ : Countable ↥(gridLattice m q) :=
    TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  unfold extLWEUnifSample
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton ω),
    Measure.prod_apply ((measurable_of_countable _) (measurableSet_singleton ω))]
  have hslice (au : Fin m → (Fin n → ZMod q) × ZMod q) :
      ((discreteGaussianGridPMF m q ht).toMeasure
        (Prod.mk au ⁻¹' ((fun p => (p.fst, extHint q z p.snd.val)) ⁻¹' {ω}))) =
        if au = ω.fst then ∑' y : ↥(gridLattice m q), if extHint q z y.val = ω.snd then
          (discreteGaussianGridPMF m q ht) y else 0 else 0 := by
    by_cases hau : au = ω.fst
    · simp only [hau, ↓reduceIte]
      have hpre : Prod.mk ω.fst ⁻¹' ((fun p : (Fin m → (Fin n → ZMod q) × ZMod q) ×
            ↥(gridLattice m q) => (p.fst, extHint q z p.snd.val)) ⁻¹' {ω}) =
          (fun y : ↥(gridLattice m q) => extHint q z y.val) ⁻¹' {ω.snd} := by
        ext y; simp [Prod.ext_iff]
      rw [hpre, PMF.toMeasure_apply _ ((measurable_of_countable
        fun y : ↥(gridLattice m q) => extHint q z y.val) (measurableSet_singleton ω.snd))]
      exact tsum_congr fun y => by by_cases hy : extHint q z y.val = ω.snd <;> simp [hy]
    · simp only [hau, ↓reduceIte]
      have h0 : Prod.mk au ⁻¹' ((fun p : (Fin m → (Fin n → ZMod q) × ZMod q) ×
            ↥(gridLattice m q) => (p.fst, extHint q z p.snd.val)) ⁻¹' {ω}) = ∅ := by
        ext y
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        exact fun h => hau (congrArg Prod.fst h)
      rw [h0, measure_empty]
  simp_rw [hslice]
  rw [lintegral_fintype]
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  have hcard_ab :
      (Cslib.Probability.PMF.uniformOfFintype (Fin m → (Fin n → ZMod q) × ZMod q)) ω.fst =
        (Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure {a_vec} *
          (q : ENNReal)⁻¹ ^ m := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      Cslib.Probability.PMF.uniformOfFintype_apply, Cslib.Probability.PMF.uniformOfFintype_apply]
    simp only [Fintype.card_pi, Fintype.card_prod, ZMod.card, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, ENNReal.inv_pow, mul_pow]
    rw [ENNReal.mul_inv
          (Or.inl (pow_ne_zero _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q)))))
        (Or.inl (ENNReal.pow_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top q)))),
      ENNReal.inv_pow, ENNReal.inv_pow, ENNReal.inv_pow]
  rw [hcard_ab, PMF.toMeasure_apply_singleton _ a_vec (measurableSet_singleton _),
    mul_comm _ (_ * _), mul_assoc]
  congr 2
  rw [← eL.tsum_eq, tsum_prod']
  refine tsum_congr fun y0 => ?_
  have hterm (y' : Fin (m - 1) → ℤ) :
      (if extHint q z (eL (y0, y')).val = ω.snd then (discreteGaussianGridPMF m q ht) (eL (y0, y'))
        else 0) =
        if c0 * y0 = ω.snd then (discreteGaussianGridPMF m q ht) (eL (y0, y')) else 0 := by
    rw [(latticeUCoordsEquiv_hint_and_mod q hU y0 y').1]
  simp_rw [hterm]
  by_cases hy0 : c0 * y0 = ω.snd <;> simp [hy0]

/-- Fiber sum over `gridLattice m q` matching `(U_0 * u0 + y mod q) = b_vec` and `⟨z, y⟩ = h`,
partitioned by `y0 : ℤ` and residue-class lift `q * k' + v'`. -/
lemma unif_fiber_indicator_sum {m q : ℕ} [NeZero q] [NeZero m]
    {z : Fin m → ℤ} {ξ s_p : ℝ} (hs_p : 0 < s_p) (U : Matrix (Fin m) (Fin m) ℤ)
    (hU : IsQualityBasis z ξ U) (u0 : ZMod q) (b_vec : Fin m → ZMod q) (h : ℤ)
    (c_ctr : EuclideanSpace ℝ (Fin m)) :
    let eL := latticeUCoordsEquiv q U hU.left
    let c0 : ℤ := ∑ i : Fin m, U i ⟨0, NeZero.pos m⟩ * z i
    let v_pair := (finProdTailSplit m).symm ((zmodMat q U)⁻¹ *ᵥ b_vec)
    ∑' y : ↥(gridLattice m q),
        (if (fun i => (U i ⟨0, NeZero.pos m⟩ : ZMod q) * u0 + gridMod q y.val i) = b_vec ∧
            extHint q z y.val = h then
          (ZLattice.discreteGaussian (gridLattice m q) s_p hs_p c_ctr) y else 0) =
      ∑' y0 : ℤ, if c0 * y0 = h ∧ u0 + (y0 : ZMod q) = v_pair.fst then
        ∑' k' : Fin (m - 1) → ℤ,
          (ZLattice.discreteGaussian (gridLattice m q) s_p hs_p c_ctr)
            (eL (y0, fun j => q * k' j + (v_pair.snd j).val))
        else 0 := by
  intro eL c0 v_pair
  have hb_iff (y0 : ℤ) (y' : Fin (m - 1) → ℤ) :
      ((fun i => (U i ⟨0, NeZero.pos m⟩ : ZMod q) * u0 + gridMod q (eL (y0, y')).val i) = b_vec) ↔
        u0 + (y0 : ZMod q) = v_pair.fst ∧ (fun j => (y' j : ZMod q)) = v_pair.snd := by
    have hUcol : (fun i => (U i ⟨0, NeZero.pos m⟩ : ZMod q) * u0) =
        (zmodMat q U) *ᵥ finProdTailSplit m (u0, 0) := by
      ext i
      have hs := sum_mul_finProdTailSplit m (fun j => (U i j : ZMod q)) u0 0
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at hs
      simpa [zmodMat, Matrix.mulVec, dotProduct] using hs.symm
    have hsum_fin : finProdTailSplit m (u0, 0) +
        finProdTailSplit m ((y0 : ZMod q), fun j => (y' j : ZMod q)) =
        finProdTailSplit m (u0 + (y0 : ZMod q), fun j => (y' j : ZMod q)) := by
      ext j
      by_cases hj : j = 0
      · subst hj; simp [finProdTailSplit]
      · simp [finProdTailSplit, hj]
    rw [show (fun i => (U i ⟨0, NeZero.pos m⟩ : ZMod q) * u0 + gridMod q (eL (y0, y')).val i) =
        (fun i => (U i ⟨0, NeZero.pos m⟩ : ZMod q) * u0) + gridMod q (eL (y0, y')).val from rfl,
      (latticeUCoordsEquiv_hint_and_mod q hU y0 y').2, hUcol, ← Matrix.mulVec_add, hsum_fin]
    change (zmodMatEquiv q U hU.left) (finProdTailSplit m (u0 + (y0 : ZMod q),
      fun j => (y' j : ZMod q))) = b_vec ↔ _
    rw [← Equiv.eq_symm_apply (zmodMatEquiv q U hU.left),
      ← Equiv.eq_symm_apply (finProdTailSplit m)]
    exact Prod.ext_iff
  rw [← eL.tsum_eq, tsum_prod']
  refine tsum_congr fun y0 => ?_
  refine Eq.trans (tsum_congr fun y' => if_congr (and_congr (hb_iff y0 y') (iff_of_eq (congrArg
    (· = h) (show extHint q z (eL (y0, y')).val = c0 * y0 from
      (latticeUCoordsEquiv_hint_and_mod q hU y0 y').1)))) rfl rfl) ?_
  by_cases hy0 : c0 * y0 = h ∧ u0 + (y0 : ZMod q) = v_pair.fst
  · simp only [hy0, true_and, and_true, ↓reduceIte]
    let emb : (Fin (m - 1) → ℤ) → (Fin (m - 1) → ℤ) := fun k' j => q * k' j + (v_pair.snd j).val
    have hemb_inj : Function.Injective emb := fun k₁ k₂ hkeq => funext fun j =>
      mul_left_cancel₀ (Int.ofNat_ne_zero.mpr (NeZero.ne q)) (by linarith [congrFun hkeq j])
    have hrange (y' : Fin (m - 1) → ℤ) :
        (fun j => (y' j : ZMod q)) = v_pair.snd ↔ y' ∈ Set.range emb := by
      refine ⟨fun hy' => ?_, fun ⟨k', hk'⟩ => hk' ▸ funext fun j => by simp [emb]⟩
      have hdvd (j : Fin (m - 1)) : (q : ℤ) ∣ (y' j - (v_pair.snd j).val) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simp [congrFun hy' j]
      choose k' hk' using hdvd
      exact ⟨k', funext fun j => by linarith [hk' j]⟩
    have hsupp : Function.support (fun w : Fin (m - 1) → ℤ =>
        if (fun j => (w j : ZMod q)) = v_pair.snd then
          (ZLattice.discreteGaussian (gridLattice m q) s_p hs_p c_ctr) (eL (y0, w)) else 0) ⊆
        Set.range emb := fun y' hy' => (hrange y').mp (by
      rw [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hy'; exact hy'.1)
    rw [← hemb_inj.tsum_eq hsupp]
    exact tsum_congr fun k' => by simp [emb]
  · simp [hy0, show ∀ y' : Fin (m - 1) → ℤ,
      ¬((u0 + (y0 : ZMod q) = v_pair.fst ∧ (fun j => (y' j : ZMod q)) = v_pair.snd) ∧
        c0 * y0 = h) from fun _ hbad => hy0 ⟨hbad.2, hbad.1.1⟩]

/-- Uniform-reduction slice probability when the output matrix matches `a_vec`. -/
lemma extLWERedKernel_unif_slice_eq_of_eq {n m q : ℕ} [NeZero q] [NeZero m]
    {z : Fin m → ℤ} {ξ α s_p : ℝ} (hξ : 0 < ξ) (hα : 0 < α) (hs_p : 0 < s_p)
    (U : Matrix (Fin m) (Fin m) ℤ) (hU : IsQualityBasis z ξ U)
    (ω : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ) :
    let eL := latticeUCoordsEquiv q U hU.left
    let c0 : ℤ := ∑ i : Fin m, U i ⟨0, NeZero.pos m⟩ * z i
    let a_vec : Fin m → Fin n → ZMod q := fun i => (ω.fst i).fst
    let b_vec : Fin m → ZMod q := fun i => (ω.fst i).snd
    let v' := ((finProdTailSplit m).symm ((zmodMat q U)⁻¹ *ᵥ b_vec)).snd
    let μ_u0 := (Cslib.Probability.PMF.uniformOfFintype (ZMod q)).toMeasure
    let μ_ioc := Measure.pi fun _ : Fin (m - 1) => volume.restrict (Set.Ioc (0 : ℝ) 1)
    let ν_x : Measure (EuclideanSpace ℝ (Fin m)) :=
      volume.withDensity fun x : EuclideanSpace ℝ (Fin m) =>
        ENNReal.ofReal (gaussianWeight (ξ * α) x /
          (ξ * α) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))
    (∫⁻ u0, ∫⁻ p : (Fin (m - 1) → ℝ) × EuclideanSpace ℝ (Fin m),
      ((ZLattice.discreteGaussian (gridLattice m q) s_p hs_p
        (WithLp.toLp 2 ((castRealMat (dropFirstCol U)) *ᵥ p.fst) + p.snd)).toMeasure.map
          fun y => (fun i => (a_vec i, (U i ⟨0, NeZero.pos m⟩ : ZMod q) * u0 +
            gridMod q y.val i), extHint q z y.val)) {ω} ∂(μ_ioc.prod ν_x) ∂μ_u0) =
      (q : ENNReal)⁻¹ * ∑' y0 : ℤ, if c0 * y0 = ω.snd then
        ∫⁻ u' : Fin (m - 1) → ℝ, ∑' k' : Fin (m - 1) → ℤ,
          ∫⁻ x : EuclideanSpace ℝ (Fin m),
            (ZLattice.discreteGaussian (gridLattice m q) s_p hs_p
              (WithLp.toLp 2 ((castRealMat (dropFirstCol U)) *ᵥ u') + x))
              (eL (y0, fun j => q * k' j + (v' j).val)) *
              ENNReal.ofReal (gaussianWeight (ξ * α) x /
                (ξ * α) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) ∂volume ∂μ_ioc
        else 0 := by
  classical
  intro eL c0 a_vec b_vec v' μ_u0 μ_ioc ν_x
  have _ : Countable ↥(gridLattice m q) :=
    TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  have _ := isProbabilityMeasure_restrict_Ioc_zero_one
  have _ : IsProbabilityMeasure μ_ioc := inferInstance
  have _ : IsProbabilityMeasure ν_x :=
    ProbabilityTheory.isProbabilityMeasure_gaussianWeight (ξ * α) (mul_pos hξ hα)
  let v0 := ((finProdTailSplit m).symm ((zmodMat q U)⁻¹ *ᵥ b_vec)).fst
  rw [lintegral_fintype]
  have hterm_u0 (u0 : ZMod q) :
      (∫⁻ p : (Fin (m - 1) → ℝ) × EuclideanSpace ℝ (Fin m),
        ((ZLattice.discreteGaussian (gridLattice m q) s_p hs_p
          (WithLp.toLp 2 ((castRealMat (dropFirstCol U)) *ᵥ p.fst) + p.snd)).toMeasure.map
            fun y => (fun i => (a_vec i, (U i ⟨0, NeZero.pos m⟩ : ZMod q) * u0 +
              gridMod q y.val i), extHint q z y.val)) {ω} ∂(μ_ioc.prod ν_x)) * μ_u0 {u0} =
        (q : ENNReal)⁻¹ * ∫⁻ p : (Fin (m - 1) → ℝ) × EuclideanSpace ℝ (Fin m),
          ∑' y0 : ℤ, if c0 * y0 = ω.snd ∧ u0 + (y0 : ZMod q) = v0 then
            ∑' k' : Fin (m - 1) → ℤ,
              (ZLattice.discreteGaussian (gridLattice m q) s_p hs_p
                (WithLp.toLp 2 ((castRealMat (dropFirstCol U)) *ᵥ p.fst) + p.snd))
                (eL (y0, fun j => q * k' j + (v' j).val))
            else 0 ∂(μ_ioc.prod ν_x) := by
    rw [show μ_u0 {u0} = (q : ENNReal)⁻¹ by
      simp [μ_u0, Cslib.Probability.PMF.uniformOfFintype_apply, ZMod.card], mul_comm]
    refine congrArg ((q : ENNReal)⁻¹ * ·) (lintegral_congr fun p => ?_)
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton ω),
      PMF.toMeasure_apply _ ((measurable_of_countable _) (measurableSet_singleton ω))]
    simp_rw [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, Prod.ext_iff,
      show ∀ y : ↥(gridLattice m q), ((fun i => (a_vec i, (U i ⟨0, NeZero.pos m⟩ : ZMod q) * u0 +
          gridMod q y.val i)) = ω.fst) ↔
          ((fun i => (U i ⟨0, NeZero.pos m⟩ : ZMod q) * u0 + gridMod q y.val i) = b_vec) from
        fun _ => by simp [funext_iff, Prod.ext_iff, a_vec, b_vec]]
    exact unif_fiber_indicator_sum hs_p U hU u0 b_vec ω.snd _
  rw [Finset.sum_congr rfl fun u0 _ => hterm_u0 u0, ← Finset.mul_sum]
  congr 1
  have hm_pt (y : ↥(gridLattice m q)) :
      Measurable fun p : (Fin (m - 1) → ℝ) × EuclideanSpace ℝ (Fin m) =>
        (ZLattice.discreteGaussian (gridLattice m q) s_p hs_p
          (WithLp.toLp 2 ((castRealMat (dropFirstCol U)) *ᵥ p.fst) + p.snd)) y := by
    simpa only [Function.comp_def, Pi.add_apply,
        PMF.toMeasure_apply_singleton _ y (measurableSet_singleton y)]
      using (Measure.measurable_coe (measurableSet_singleton y)).comp
        ((measurable_discreteGaussian_toMeasure (gridLattice m q) s_p hs_p).comp
          (((PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).measurable.comp
            ((continuous_mulVec_const (castRealMat (dropFirstCol U))).measurable.comp
              measurable_fst)).add
            (measurable_snd : Measurable (Prod.snd : _ × EuclideanSpace ℝ (Fin m) → _))))
  let w : EuclideanSpace ℝ (Fin m) → ENNReal := fun x => ENNReal.ofReal
    (gaussianWeight (ξ * α) x / (ξ * α) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))
  have hm_w : Measurable w := ENNReal.measurable_ofReal.comp
    ((ProbabilityTheory.continuous_gaussianWeight _).measurable.div_const _)
  dsimp only [ν_x]
  have _ : SFinite (volume.withDensity w) := (inferInstance : SFinite ν_x)
  convert sum_lintegral_prod_withDensity_collapse μ_ioc w hm_w
    (fun y0 => c0 * y0 = ω.snd) v0 (Int.cast (R := ZMod q))
    (fun p y => (ZLattice.discreteGaussian (gridLattice m q) s_p hs_p
      (WithLp.toLp 2 ((castRealMat (dropFirstCol U)) *ᵥ p.fst) + p.snd)) y)
    (fun y0 (k' : Fin (m - 1) → ℤ) => eL (y0, fun j => q * k' j + (v' j).val)) hm_pt using 1

/-- Uniform-reduction slice probability for an arbitrary matrix `a` (zero if `a ≠ a_vec`). -/
lemma extLWERedKernel_unif_slice_eq {n m q : ℕ} [NeZero q] [NeZero m]
    {z : Fin m → ℤ} {ξ α s_p : ℝ} (hξ : 0 < ξ) (hα : 0 < α) (hs_p : 0 < s_p)
    (U : Matrix (Fin m) (Fin m) ℤ) (hU : IsQualityBasis z ξ U)
    (ω : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ) (a : Fin m → Fin n → ZMod q) :
    let eL := latticeUCoordsEquiv q U hU.left
    let c0 : ℤ := ∑ i : Fin m, U i ⟨0, NeZero.pos m⟩ * z i
    let a_vec : Fin m → Fin n → ZMod q := fun i => (ω.fst i).fst
    let b_vec : Fin m → ZMod q := fun i => (ω.fst i).snd
    let v' := ((finProdTailSplit m).symm ((zmodMat q U)⁻¹ *ᵥ b_vec)).snd
    let μ_u0 := (Cslib.Probability.PMF.uniformOfFintype (ZMod q)).toMeasure
    let μ_ioc := Measure.pi fun _ : Fin (m - 1) => volume.restrict (Set.Ioc (0 : ℝ) 1)
    let ν_x : Measure (EuclideanSpace ℝ (Fin m)) :=
      volume.withDensity fun x : EuclideanSpace ℝ (Fin m) =>
        ENNReal.ofReal (gaussianWeight (ξ * α) x /
          (ξ * α) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))
    (∫⁻ u0, ∫⁻ p : (Fin (m - 1) → ℝ) × EuclideanSpace ℝ (Fin m),
      ((ZLattice.discreteGaussian (gridLattice m q) s_p hs_p
        (WithLp.toLp 2 ((castRealMat (dropFirstCol U)) *ᵥ p.fst) + p.snd)).toMeasure.map
          fun y => (fun i => (a i, (U i ⟨0, NeZero.pos m⟩ : ZMod q) * u0 +
            gridMod q y.val i), extHint q z y.val)) {ω} ∂(μ_ioc.prod ν_x) ∂μ_u0) =
      if a = a_vec then
        (q : ENNReal)⁻¹ * ∑' y0 : ℤ, if c0 * y0 = ω.snd then
          ∫⁻ u' : Fin (m - 1) → ℝ, ∑' k' : Fin (m - 1) → ℤ,
            ∫⁻ x : EuclideanSpace ℝ (Fin m),
              (ZLattice.discreteGaussian (gridLattice m q) s_p hs_p
                (WithLp.toLp 2 ((castRealMat (dropFirstCol U)) *ᵥ u') + x))
                (eL (y0, fun j => q * k' j + (v' j).val)) *
                ENNReal.ofReal (gaussianWeight (ξ * α) x /
                  (ξ * α) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) ∂volume ∂μ_ioc
          else 0
      else 0 := by
  classical
  intro eL c0 a_vec b_vec v' μ_u0 μ_ioc ν_x
  by_cases ha : a = a_vec
  · subst ha
    simpa only [↓reduceIte] using extLWERedKernel_unif_slice_eq_of_eq hξ hα hs_p U hU ω
  · simp only [ha, ↓reduceIte]
    have h0 (u0 : ZMod q) (c : EuclideanSpace ℝ (Fin m)) :
        ((ZLattice.discreteGaussian (gridLattice m q) s_p hs_p c).toMeasure.map fun y =>
          (fun i => (a i, (U i ⟨0, NeZero.pos m⟩ : ZMod q) * u0 + gridMod q y.val i),
            extHint q z y.val)) {ω} = 0 := by
      rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton ω)]
      have hpre : ((fun y : ↥(gridLattice m q) =>
          (fun i => (a i, (U i ⟨0, NeZero.pos m⟩ : ZMod q) * u0 + gridMod q y.val i),
            extHint q z y.val)) ⁻¹' {ω}) = ∅ := by
        ext y
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        intro heq
        apply ha
        ext i l
        exact congrFun (congrArg Prod.fst (congrFun (congrArg Prod.fst heq) i)) l
      rw [hpre, measure_empty]
    simp only [h0, lintegral_zero]

/-- Singleton probability formula for the uniform-case pushed-forward kernel `extLWERedKernel`. -/
lemma extLWERedKernel_unif_singleton_eq {n m q : ℕ} [NeZero q] [NeZero m]
    {z : Fin m → ℤ} {ξ α s_p : ℝ} (hξ : 0 < ξ) (hα : 0 < α) (hs_p : 0 < s_p)
    (U : Matrix (Fin m) (Fin m) ℤ) (hU : IsQualityBasis z ξ U)
    (ω : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ) :
    let eL := latticeUCoordsEquiv q U hU.left
    let c0 : ℤ := ∑ i : Fin m, U i ⟨0, NeZero.pos m⟩ * z i
    let a_vec : Fin m → Fin n → ZMod q := fun i => (ω.fst i).fst
    let b_vec : Fin m → ZMod q := fun i => (ω.fst i).snd
    let v' := ((finProdTailSplit m).symm ((zmodMat q U)⁻¹ *ᵥ b_vec)).snd
    ((extLWERedKernel q z (ξ := ξ) (α := α) U hs_p) ∘ₘ (firstErrorlessUnifVec n m q)) {ω} =
      (Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure {a_vec} *
        ((q : ENNReal)⁻¹ * ∑' y0 : ℤ, if c0 * y0 = ω.snd then
          ∫⁻ u' : Fin (m - 1) → ℝ, ∑' k' : Fin (m - 1) → ℤ,
            ∫⁻ x : EuclideanSpace ℝ (Fin m),
              (ZLattice.discreteGaussian (gridLattice m q) s_p hs_p
                (WithLp.toLp 2 ((castRealMat (dropFirstCol U)) *ᵥ u') + x))
                (eL (y0, fun j => q * k' j + (v' j).val)) *
                ENNReal.ofReal (gaussianWeight (ξ * α) x /
                  (ξ * α) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) ∂volume
            ∂(Measure.pi fun _ : Fin (m - 1) => volume.restrict (Set.Ioc (0 : ℝ) 1))
          else 0) := by
  classical
  intro eL c0 a_vec b_vec v'
  let μ_a := (Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure
  let μ_u0 := (Cslib.Probability.PMF.uniformOfFintype (ZMod q)).toMeasure
  let μ_ioc := Measure.pi fun _ : Fin (m - 1) => volume.restrict (Set.Ioc (0 : ℝ) 1)
  let ν_x : Measure (EuclideanSpace ℝ (Fin m)) :=
    volume.withDensity fun x : EuclideanSpace ℝ (Fin m) =>
      ENNReal.ofReal (gaussianWeight (ξ * α) x /
        (ξ * α) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))
  have _ := isProbabilityMeasure_restrict_Ioc_zero_one
  have _ : IsProbabilityMeasure μ_ioc := inferInstance
  have _ : IsProbabilityMeasure ν_x :=
    ProbabilityTheory.isProbabilityMeasure_gaussianWeight (ξ * α) (mul_pos hξ hα)
  rw [extLWERedKernel_comp_firstErrorlessUnifVec hξ hα hs_p U hU,
    Measure.bind_apply (measurableSet_singleton ω)
      (measurable_unif_red_kernel z U hs_p).aemeasurable]
  have hm_coe : Measurable fun p : (Fin m → Fin n → ZMod q) × (ZMod q × ((Fin (m - 1) → ℝ) ×
      EuclideanSpace ℝ (Fin m))) =>
      (((ZLattice.discreteGaussian (gridLattice m q) s_p hs_p
        (WithLp.toLp 2 ((castRealMat (dropFirstCol U)) *ᵥ p.snd.snd.fst) +
          p.snd.snd.snd)).toMeasure).map
        fun y =>
          (fun i => (p.fst i, (U i ⟨0, NeZero.pos m⟩ : ZMod q) * p.snd.fst +
            gridMod q y.val i), extHint q z y.val)) {ω} :=
    (Measure.measurable_coe (measurableSet_singleton ω)).comp
      (measurable_unif_red_kernel (n := n) (q := q) z U hs_p)
  rw [lintegral_prod _ hm_coe.aemeasurable, lintegral_fintype]
  have hslice (a : Fin m → Fin n → ZMod q) :
      (∫⁻ y : ZMod q × ((Fin (m - 1) → ℝ) × EuclideanSpace ℝ (Fin m)),
        (((ZLattice.discreteGaussian (gridLattice m q) s_p hs_p
          (WithLp.toLp 2 ((castRealMat (dropFirstCol U)) *ᵥ (a, y).snd.snd.fst) +
            (a, y).snd.snd.snd)).toMeasure).map
          fun y_1 => (fun i => ((a, y).fst i, (U i ⟨0, NeZero.pos m⟩ : ZMod q) * (a, y).snd.fst +
            gridMod q y_1.val i), extHint q z y_1.val)) {ω} ∂(μ_u0.prod (μ_ioc.prod ν_x))) =
        if a = a_vec then
          (q : ENNReal)⁻¹ * ∑' y0 : ℤ, if c0 * y0 = ω.snd then
            ∫⁻ u' : Fin (m - 1) → ℝ, ∑' k' : Fin (m - 1) → ℤ,
              ∫⁻ x : EuclideanSpace ℝ (Fin m),
                (ZLattice.discreteGaussian (gridLattice m q) s_p hs_p
                  (WithLp.toLp 2 ((castRealMat (dropFirstCol U)) *ᵥ u') + x))
                  (eL (y0, fun j => q * k' j + (v' j).val)) *
                  ENNReal.ofReal (gaussianWeight (ξ * α) x /
                    (ξ * α) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) ∂volume ∂μ_ioc
          else 0
        else 0 := by
    have hm_slice : Measurable fun y : ZMod q × ((Fin (m - 1) → ℝ) × EuclideanSpace ℝ (Fin m)) =>
        (((ZLattice.discreteGaussian (gridLattice m q) s_p hs_p
          (WithLp.toLp 2 ((castRealMat (dropFirstCol U)) *ᵥ (a, y).snd.snd.fst) +
            (a, y).snd.snd.snd)).toMeasure).map
          fun y_1 => (fun i => ((a, y).fst i, (U i ⟨0, NeZero.pos m⟩ : ZMod q) * (a, y).snd.fst +
            gridMod q y_1.val i), extHint q z y_1.val)) {ω} :=
      hm_coe.comp measurable_prodMk_left
    rw [lintegral_prod _ hm_slice.aemeasurable]
    exact extLWERedKernel_unif_slice_eq hξ hα hs_p U hU ω a
  rw [Finset.sum_congr rfl fun a _ => congrArg (· * μ_a {a}) (hslice a)]
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [mul_comm]

/-- Tiling identity for `(0, 1]^(m-1)` lattice-sum integrals as `ℝ^(m-1)` integrals. -/
lemma unif_red_tiling_eq {m q : ℕ} [NeZero q] [NeZero m]
    {t c : ℝ} (hc : 0 ≤ c) (U : Matrix (Fin m) (Fin m) ℤ) (hU : IsUnit U.det)
    (y0 : ℤ) (v' : Fin (m - 1) → ZMod q) :
    let eL := latticeUCoordsEquiv q U hU
    let col0 : Fin m → ℝ := fun i => (U i ⟨0, NeZero.pos m⟩ : ℝ)
    let U' := castRealMat (dropFirstCol U)
    (∫⁻ u' : Fin (m - 1) → ℝ, ∑' k' : Fin (m - 1) → ℤ,
      ENNReal.ofReal (c * gaussianWeight t ((eL (y0, fun j => q * k' j + (v' j).val)).val -
        WithLp.toLp 2 (U' *ᵥ u')))
      ∂(Measure.pi fun _ : Fin (m - 1) => volume.restrict (Set.Ioc (0 : ℝ) 1))) =
      ENNReal.ofReal c *
        ∫⁻ w' : Fin (m - 1) → ℝ, ENNReal.ofReal (gaussianWeight t
          (WithLp.toLp 2 ((y0 / (q : ℝ)) • col0 + U' *ᵥ w'))) ∂volume := by
  intro eL col0 U'
  have heq (u' : Fin (m - 1) → ℝ) (k' : Fin (m - 1) → ℤ) :
      ENNReal.ofReal (c * gaussianWeight t ((eL (y0, fun j => q * k' j + (v' j).val)).val -
        WithLp.toLp 2 (U' *ᵥ u'))) =
        ENNReal.ofReal c *
          ENNReal.ofReal (gaussianWeight t (WithLp.toLp 2 ((y0 / (q : ℝ)) • col0 +
            U' *ᵥ fun j => (k' j : ℝ) + (v' j).val / q - u' j))) := by
    rw [← ENNReal.ofReal_mul hc]
    congr 2
    congr 1
    ext i
    change (q : ℝ)⁻¹ * ((∑ j : Fin m,
      U i j * finProdTailSplit m (y0, fun j => q * k' j + (v' j).val) j : ℤ) : ℝ) -
      ∑ j : Fin (m - 1), (castRealMat (dropFirstCol U) i j) * u' j =
      (y0 : ℝ) / q * (U i ⟨0, NeZero.pos m⟩ : ℝ) +
      ∑ j : Fin (m - 1), (U i ⟨j.val + 1, by omega⟩ : ℝ) *
        ((k' j : ℝ) + ((v' j).val : ℝ) / q - u' j)
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    have hsum_int : (∑ j : Fin m,
        U i j * finProdTailSplit m (y0, fun j => q * k' j + (v' j).val) j) =
        U i ⟨0, NeZero.pos m⟩ * y0 +
          ∑ j : Fin (m - 1), U i ⟨j.val + 1, by omega⟩ * (q * k' j + (v' j).val) :=
      sum_mul_finProdTailSplit m (fun j => U i j) y0 _
    rw [hsum_int]
    push_cast
    rw [mul_add, Finset.mul_sum, add_sub_assoc, ← Finset.sum_sub_distrib]
    simp only [castRealMat, Matrix.map_apply, dropFirstCol]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      field_simp
  simp_rw [heq, ENNReal.tsum_mul_left]
  have hmeas_sum : Measurable fun u' : Fin (m - 1) → ℝ => ∑' k' : Fin (m - 1) → ℤ,
      ENNReal.ofReal (gaussianWeight t (WithLp.toLp 2 ((y0 / (q : ℝ)) • col0 +
        U' *ᵥ fun j => (k' j : ℝ) + (v' j).val / q - u' j))) :=
    Measurable.tsum fun k' =>
      ENNReal.measurable_ofReal.comp
        ((ProbabilityTheory.continuous_gaussianWeight t).measurable.comp
          ((PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).measurable.comp (measurable_const.add
            ((continuous_mulVec_const U').measurable.comp (measurable_pi_iff.mpr fun j =>
              measurable_const.sub (measurable_pi_apply j))))))
  rw [lintegral_const_mul _ hmeas_sum]
  congr 1
  exact torus_tiling_pi (fun w' => ENNReal.ofReal (gaussianWeight t
    (WithLp.toLp 2 ((y0 / (q : ℝ)) • col0 + U' *ᵥ w'))))
    (ENNReal.measurable_ofReal.comp
      ((ProbabilityTheory.continuous_gaussianWeight t).measurable.comp
        ((PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).measurable.comp (measurable_const.add
          (continuous_mulVec_const U').measurable)))) (fun j => ((v' j).val : ℝ) / q)

/-- Smoothing-parameter constant inequality used in `unif_red_y0_le`. -/
lemma unif_red_const_le (m q : ℕ) [NeZero q] [NeZero m] {t ε : ℝ}
    (ht : 0 < t) (hε : 0 < ε) (hεhalf : ε ≤ 1 / 2)
    (hmass0_ge : t ^ m / ZLattice.covolume (gridLattice m q) volume ≤
      ZLattice.gaussianMass (gridLattice m q) t 0) :
    let L := gridLattice m q
    ENNReal.ofReal (1 - 2 * ε) * (q : ENNReal)⁻¹ ^ m *
      ENNReal.ofReal ((ZLattice.gaussianMass L t 0)⁻¹ * ((1 + ε) * (q : ℝ) ^ (m - 1))) ≤
      (q : ENNReal)⁻¹ * ENNReal.ofReal (ZLattice.covolume L volume / (t ^ m * (1 + ε))) := by
  intro L
  have _ : IsZLattice ℝ L := isZLattice_gridLattice (NeZero.pos q)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have h12 : 1 - 2 * ε ≤ 1 / (1 + ε) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos (by linarith : (0 : ℝ) < 1 + ε))]
    nlinarith [sq_nonneg ε, mul_nonneg hε.le (sq_nonneg ε)]
  have hmass_t_pos := ZLattice.gaussianMass_pos L t ht 0
  have hqinv : (q : ENNReal)⁻¹ = ENNReal.ofReal (q : ℝ)⁻¹ := by
    rw [← ENNReal.ofReal_natCast q, ENNReal.ofReal_inv_of_pos hq_pos]
  rw [hqinv, ← ENNReal.ofReal_pow (inv_nonneg.mpr hq_pos.le),
    ← ENNReal.ofReal_mul (by linarith),
    ← ENNReal.ofReal_mul (mul_nonneg (by linarith) (by positivity)),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hq_pos.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hmass_inv : (ZLattice.gaussianMass L t 0)⁻¹ ≤ ZLattice.covolume L volume / t ^ m := by
    rw [inv_eq_one_div, div_le_div_iff₀ hmass_t_pos (pow_pos ht m)]
    have := mul_le_mul_of_nonneg_right hmass0_ge (ZLattice.covolume_pos L volume).le
    rw [div_mul_cancel₀ _ (ZLattice.covolume_pos L volume).ne'] at this
    linarith
  calc (1 - 2 * ε) * (q : ℝ)⁻¹ ^ m *
        ((ZLattice.gaussianMass L t 0)⁻¹ * ((1 + ε) * (q : ℝ) ^ (m - 1)))
      ≤ (1 / (1 + ε) ^ 2) * (q : ℝ)⁻¹ ^ m *
          ((ZLattice.covolume L volume / t ^ m) * ((1 + ε) * (q : ℝ) ^ (m - 1))) := by gcongr
    _ = (q : ℝ)⁻¹ * (ZLattice.covolume L volume / (t ^ m * (1 + ε))) := by
          have hm1 : 1 ≤ m := NeZero.pos m
          have hqpow : (q : ℝ)⁻¹ ^ m = (q : ℝ)⁻¹ * (q : ℝ)⁻¹ ^ (m - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ']
          rw [hqpow]
          simp only [inv_pow]
          field_simp [hq_pos.ne', ht.ne', (by linarith : (1 + ε) ≠ 0)]

/-- Per-`y0` fiber lower bound for the uniform-case smoothing reduction (`Lemma 4.7`). -/
lemma unif_red_y0_le {m q : ℕ} [NeZero q] [NeZero m]
    {z : Fin m → ℤ} {ξ α s_p ε : ℝ} (hξ : 0 < ξ) (hα : 0 < α) (hs_p : 0 < s_p)
    (hε : 0 < ε) (hεhalf : ε ≤ 1 / 2)
    (hη_s : ZLattice.smoothingParameter (gridLattice m q) ε ≤ s_p)
    (hη_α : 1 < m → ZLattice.smoothingParameter (gridLattice (m - 1) q) ε ≤ α)
    (U : Matrix (Fin m) (Fin m) ℤ) (hU : IsQualityBasis z ξ U)
    (v' : Fin (m - 1) → ZMod q) (y0 : ℤ) :
    let t := √((ξ * α) ^ 2 + s_p ^ 2)
    have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
    let L := gridLattice m q
    let eL := latticeUCoordsEquiv q U hU.left
    let U' := castRealMat (dropFirstCol U)
    ENNReal.ofReal (1 - 2 * ε) * ((q : ENNReal)⁻¹ ^ m *
        ∑' y' : Fin (m - 1) → ℤ, (discreteGaussianGridPMF m q ht) (eL (y0, y'))) ≤
      (q : ENNReal)⁻¹ *
        ∫⁻ u' : Fin (m - 1) → ℝ, ∑' k' : Fin (m - 1) → ℤ,
          ∫⁻ x : EuclideanSpace ℝ (Fin m),
            (ZLattice.discreteGaussian L s_p hs_p
              (WithLp.toLp 2 (U' *ᵥ u') + x))
              (eL (y0, fun j => q * k' j + (v' j).val)) *
              ENNReal.ofReal (gaussianWeight (ξ * α) x /
                (ξ * α) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) ∂volume
          ∂(Measure.pi fun _ : Fin (m - 1) => volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  intro t ht L eL U'
  have ht2 : t ^ 2 = (ξ * α) ^ 2 + s_p ^ 2 := Real.sq_sqrt (by positivity)
  have hr : 0 < ξ * α := mul_pos hξ hα
  have _ : IsZLattice ℝ L := isZLattice_gridLattice (NeZero.pos q)
  let col0 : Fin m → ℝ := fun i => (U i ⟨0, NeZero.pos m⟩ : ℝ)
  have hpeikert (u' : Fin (m - 1) → ℝ) (k' : Fin (m - 1) → ℤ) :
      ENNReal.ofReal (ZLattice.covolume L volume / (t ^ m * (1 + ε)) *
        gaussianWeight t ((eL (y0, fun j => q * k' j + (v' j).val)).val -
          WithLp.toLp 2 (U' *ᵥ u'))) ≤
        ∫⁻ x : EuclideanSpace ℝ (Fin m),
          (ZLattice.discreteGaussian L s_p hs_p (WithLp.toLp 2 (U' *ᵥ u') + x))
            (eL (y0, fun j => q * k' j + (v' j).val)) *
            ENNReal.ofReal (gaussianWeight (ξ * α) x /
              (ξ * α) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) ∂volume := by
    simpa only [finrank_euclideanSpace_fin] using
      peikert_sample_lower_bound_center L hr hs_p ht ht2 hε hη_s (WithLp.toLp 2 (U' *ᵥ u'))
        (eL (y0, fun j => q * k' j + (v' j).val))
  have hmass_t_pos := ZLattice.gaussianMass_pos L t ht 0
  have hsum_disc : (∑' y' : Fin (m - 1) → ℤ, (discreteGaussianGridPMF m q ht) (eL (y0, y'))) =
      ENNReal.ofReal (ZLattice.gaussianMass L t 0)⁻¹ *
        ∑' y' : Fin (m - 1) → ℤ, ENNReal.ofReal (gaussianWeight t (eL (y0, y')).val) := by
    have hterm (y' : Fin (m - 1) → ℤ) : (discreteGaussianGridPMF m q ht) (eL (y0, y')) =
        ENNReal.ofReal (ZLattice.gaussianMass L t 0)⁻¹ *
          ENNReal.ofReal (gaussianWeight t (eL (y0, y')).val) := by
      rw [discreteGaussianGridPMF, ZLattice.discreteGaussian_apply, sub_zero,
        ← ENNReal.ofReal_div_of_pos hmass_t_pos, div_eq_inv_mul,
        ENNReal.ofReal_mul (inv_nonneg.mpr hmass_t_pos.le)]
    simp_rw [hterm, ENNReal.tsum_mul_left]
  calc ENNReal.ofReal (1 - 2 * ε) * ((q : ENNReal)⁻¹ ^ m *
        ∑' y' : Fin (m - 1) → ℤ, (discreteGaussianGridPMF m q ht) (eL (y0, y')))
      ≤ ENNReal.ofReal (1 - 2 * ε) * ((q : ENNReal)⁻¹ ^ m *
          (ENNReal.ofReal (ZLattice.gaussianMass L t 0)⁻¹ *
            (ENNReal.ofReal ((1 + ε) * (q : ℝ) ^ (m - 1)) * ∫⁻ w' : Fin (m - 1) → ℝ,
              ENNReal.ofReal (gaussianWeight t
                (WithLp.toLp 2 ((y0 / (q : ℝ)) • col0 + U' *ᵥ w'))) ∂volume))) := by
          rw [hsum_disc]
          gcongr
          exact ellipsoid_riemann_sum_le hξ hα hs_p hε hη_α hU y0
    _ = (ENNReal.ofReal (1 - 2 * ε) * (q : ENNReal)⁻¹ ^ m *
          ENNReal.ofReal ((ZLattice.gaussianMass L t 0)⁻¹ * ((1 + ε) * (q : ℝ) ^ (m - 1)))) *
          ∫⁻ w' : Fin (m - 1) → ℝ, ENNReal.ofReal (gaussianWeight t
            (WithLp.toLp 2 ((y0 / (q : ℝ)) • col0 + U' *ᵥ w'))) ∂volume := by
          rw [ENNReal.ofReal_mul (inv_nonneg.mpr hmass_t_pos.le)]; ring
    _ ≤ (q : ENNReal)⁻¹ * (ENNReal.ofReal (ZLattice.covolume L volume / (t ^ m * (1 + ε))) *
          ∫⁻ w' : Fin (m - 1) → ℝ, ENNReal.ofReal (gaussianWeight t
            (WithLp.toLp 2 ((y0 / (q : ℝ)) • col0 + U' *ᵥ w'))) ∂volume) := by
          calc _ ≤ ((q : ENNReal)⁻¹ *
              ENNReal.ofReal (ZLattice.covolume L volume / (t ^ m * (1 + ε)))) * _ :=
              mul_le_mul_of_nonneg_right
                (unif_red_const_le m q ht hε hεhalf (gridLattice_gaussianMass_zero_ge m q ht))
                zero_le
            _ = _ := by ring
    _ ≤ _ := by
          rw [← unif_red_tiling_eq
            (div_nonneg (ZLattice.covolume_pos L volume).le (by positivity)) U hU.left y0 v']
          exact mul_le_mul_of_nonneg_left (lintegral_mono fun u' =>
            tsum_le_tsum fun k' => hpeikert u' k') zero_le

/-- Pointwise singleton lower bound for the uniform-case pushed-forward kernel against
`extLWEUnifSample`. -/
lemma extLWERedKernel_unif_singleton_ge {n m q : ℕ} [NeZero q] [NeZero m]
    {z : Fin m → ℤ} {ξ α s_p ε : ℝ} (hξ : 0 < ξ) (hα : 0 < α) (hs_p : 0 < s_p)
    (hε : 0 < ε) (hεhalf : ε ≤ 1 / 2)
    (hη_s : ZLattice.smoothingParameter (gridLattice m q) ε ≤ s_p)
    (hη_α : 1 < m → ZLattice.smoothingParameter (gridLattice (m - 1) q) ε ≤ α)
    (U : Matrix (Fin m) (Fin m) ℤ) (hU : IsQualityBasis z ξ U)
    (ω : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ) :
    let t := √((ξ * α) ^ 2 + s_p ^ 2)
    have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
    ENNReal.ofReal (1 - 2 * ε) * extLWEUnifSample n m q ht z {ω} ≤
      ((extLWERedKernel q z (ξ := ξ) (α := α) U hs_p) ∘ₘ (firstErrorlessUnifVec n m q)) {ω} := by
  intro t ht
  let v' := ((finProdTailSplit m).symm ((zmodMat q U)⁻¹ *ᵥ fun i => (ω.fst i).snd)).snd
  rw [extLWEUnifSample_singleton_eq hU ht ω,
    extLWERedKernel_unif_singleton_eq hξ hα hs_p U hU ω,
    ← mul_assoc, mul_comm (ENNReal.ofReal (1 - 2 * ε)), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  simp only [← ENNReal.tsum_mul_left, mul_ite, mul_zero]
  refine tsum_le_tsum fun y0 => ?_
  by_cases hy0 : (∑ i : Fin m, U i ⟨0, NeZero.pos m⟩ * z i) * y0 = ω.snd
  · simp only [hy0, ↓reduceIte]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    exact unif_red_y0_le hξ hα hs_p hε hεhalf hη_s hη_α U hU v' y0
  · simp only [hy0, ↓reduceIte, le_refl]

lemma tvDist_extLWERedKernel_unif_le {n m q : ℕ} [NeZero q] [NeZero m]
    {z : Fin m → ℤ} {ξ α s_p ε : ℝ} (hξ : 0 < ξ) (hα : 0 < α) (hs_p : 0 < s_p)
    (hε : 0 < ε) (hεhalf : ε ≤ 1 / 2)
    (hη_s : ZLattice.smoothingParameter (gridLattice m q) ε ≤ s_p)
    (hη_α : 1 < m → ZLattice.smoothingParameter (gridLattice (m - 1) q) ε ≤ α)
    (U : Matrix (Fin m) (Fin m) ℤ) (hU : IsQualityBasis z ξ U) :
    let t := √((ξ * α) ^ 2 + s_p ^ 2)
    have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
    tvDist ((extLWERedKernel q z (ξ := ξ) (α := α) U hs_p) ∘ₘ (firstErrorlessUnifVec n m q))
      (extLWEUnifSample n m q ht z) ≤ 4 * ε := by
  intro t ht
  have _ : IsProbabilityMeasure
      ((extLWERedKernel q z (ξ := ξ) (α := α) U hs_p) ∘ₘ (firstErrorlessUnifVec n m q)) := by
    refine ⟨?_⟩
    rw [Measure.bind_apply MeasurableSet.univ
      (measurable_extLWERedKernel q z U hs_p).aemeasurable]
    simp
  have hle := extLWERedKernel_unif_singleton_ge (n := n) hξ hα hs_p hε hεhalf hη_s hη_α U hU
  have htv := closeTo_of_singleton_le _ _ (by linarith : (0 : ℝ) ≤ 2 * ε) hle
  linarith

end

end Cslib.Crypto.LWE.ExtendedLWE
