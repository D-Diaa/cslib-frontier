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
public import CslibFrontier.Crypto.Computational.LWE.ExtendedLWE.Quality
public import CslibFrontier.Crypto.Computational.LWE.ExtendedLWE.ReductionHelpers

import CslibFrontier.Crypto.Computational.LWE.ExtendedLWE.EllipsoidTiling
import CslibFrontier.Foundations.MeasureTheory.Measure.TotalVariation.Map
import CslibFrontier.Foundations.MeasureTheory.Measure.TotalVariation.Prod
import CslibFrontier.Foundations.Probability.Gaussian.Measure
import CslibFrontier.Foundations.Probability.Gaussian.PeikertCoupling
import CslibFrontier.Foundations.Probability.Gaussian.PeikertSample
import CslibFrontier.Foundations.Probability.Gaussian.Periodization
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Extended LWE Uniform-Distribution Reduction (Internal)

Total-variation bound between the pushed-forward uniform `FirstErrorless` distribution under
`extLWERedKernel` and `extLWEUnifSample`.
-/

open scoped Matrix Matrix.Norms.L2Operator BigOperators
open ProbabilityTheory MeasureTheory
open Cslib.Crypto.LWE.ModulusSwitch
open Cslib.Crypto.SIS.MR07
open Cslib.ForMathlib.MeasureTheory
open Cslib.ForMathlib.ProbabilityTheory
open Cslib.ForMathlib.ZLattice

namespace Cslib.Crypto.LWE.ExtendedLWE

public section
/-! ## Uniform `FirstErrorless` Pushforward and TV Bound -/

private lemma isProbabilityMeasure_restrict_Ioc_zero_one :
    IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
  ⟨by simp⟩

private lemma extLWERedBtilde_unif_eq {m n : ℕ} (q : ℕ) [NeZero q] [NeZero m]
    (U : Matrix (Fin m) (Fin m) ℤ) (a' : Fin m → Fin n → ZMod q) (u0 : ZMod q)
    (u' : Fin (m - 1) → UnitAddCircle) (g' : Fin (m - 1) → ℝ) (f : Fin m → ℝ) (i : Fin m) :
    let b' : Fin m → UnitAddCircle := fun j =>
      if hj : j.val = 0 then ZMod.toAddCircle u0
      else u' ⟨j.val - 1, by omega⟩ + ((g' ⟨j.val - 1, by omega⟩ : ℝ) : UnitAddCircle)
    let x_fe : Fin m → (Fin n → ZMod q) × UnitAddCircle := fun j => (a' j, b' j)
    let w0 : EuclideanSpace ℝ (Fin m) :=
      fracVecLin q fun k => U k ⟨0, NeZero.pos m⟩ * (u0.val : ℤ)
    let x : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2
      ((dropFirstCol U).map (Int.cast : ℤ → ℝ) *ᵥ ((fun k => liftCircle (u' k)) + g') + f)
    ((extLWERedBtilde U x_fe f) i : UnitAddCircle) = ((w0 i + x i : ℝ) : UnitAddCircle) := by
  intro b' x_fe w0 x
  rw [show ((extLWERedBtilde U x_fe f) i : UnitAddCircle) =
      (∑ j, (U i j) • (x_fe j).snd) + (f i : UnitAddCircle) from coe_liftCircle _]
  rw [← Equiv.sum_comp (unitFinPredEquiv m), Fintype.sum_sum_type, Finset.univ_unique,
    Finset.sum_singleton]
  dsimp only [unitFinPredEquiv, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]
  have hs0 : (U i ⟨0, NeZero.pos m⟩) • (x_fe ⟨0, NeZero.pos m⟩).snd =
      (((fracVecLin q fun k => U k ⟨0, NeZero.pos m⟩ * (u0.val : ℤ)) i : ℝ) : UnitAddCircle) := by
    simp only [x_fe, b', ↓reduceDIte, ZMod.toAddCircle_apply, ← QuotientAddGroup.mk_zsmul]
    congr 1; simp [fracVecLin, toVecℤ, zsmul_eq_mul]; ring
  have hs1 (k : Fin (m - 1)) : (U i ⟨k.val + 1, by omega⟩) • (x_fe ⟨k.val + 1, by omega⟩).snd =
      (((U i ⟨k.val + 1, by omega⟩ : ℝ) * (liftCircle (u' k) + g' k) : ℝ) : UnitAddCircle) := by
    simp only [x_fe, b', Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
      add_tsub_cancel_right]
    conv_lhs => rw [← coe_liftCircle (u' k), ← QuotientAddGroup.mk_add,
      ← QuotientAddGroup.mk_zsmul]
    congr 1; simp [zsmul_eq_mul]; ring
  rw [hs0]
  simp_rw [hs1]
  rw [← QuotientAddGroup.mk_sum, add_assoc, ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add]
  congr 1

private noncomputable def latticeUCoordsEquiv {m : ℕ} (q : ℕ) [NeZero q] [NeZero m]
    (U : Matrix (Fin m) (Fin m) ℤ) (hU : IsUnit U.det) :
    (ℤ × (Fin (m - 1) → ℤ)) ≃ ↥(gridLattice m q) :=
  let V := U⁻¹
  { toFun := fun p =>
      ⟨fracVecLin q (U *ᵥ finProdTailSplit m p), (ModulusSwitch.mem_gridLattice_iff _).mpr ⟨_, rfl⟩⟩
    invFun := fun y => (finProdTailSplit m).symm (V *ᵥ gridCoord q y.val)
    left_inv := fun p => by
      simp [V, gridCoord_fracVecLin, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul U hU]
    right_inv := fun y => by
      dsimp only
      rw [Equiv.apply_symm_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv U hU,
        Matrix.one_mulVec]
      exact Subtype.ext (fracVecLin_gridCoord_of_mem q y.property) }

private lemma latticeUCoordsEquiv_hint_and_mod {m : ℕ} (q : ℕ) [NeZero q] [NeZero m]
    {z : Fin m → ℤ} {ξ : ℝ} {U : Matrix (Fin m) (Fin m) ℤ} (hU : IsQualityBasis z ξ U)
    (y0 : ℤ) (y' : Fin (m - 1) → ℤ) :
    let e := latticeUCoordsEquiv q U hU.left
    let c0 : ℤ := ∑ i : Fin m, U i ⟨0, NeZero.pos m⟩ * z i
    extHint q z (e (y0, y')).val = c0 * y0 ∧
      gridMod q (e (y0, y')).val =
        (U.map (Int.cast : ℤ → ZMod q)) *ᵥ
          finProdTailSplit m ((y0 : ZMod q), fun j => (y' j : ZMod q)) := by
  intro e c0
  refine ⟨?_, ?_⟩
  · change extHint q z (fracVecLin q (U *ᵥ finProdTailSplit m (y0, y'))) = c0 * y0
    simp only [extHint, gridCoord_fracVecLin, Matrix.mulVec, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc ∑ j : Fin m, ∑ i : Fin m, U i j * finProdTailSplit m (y0, y') j * z i
        = ∑ j : Fin m, (∑ i : Fin m, U i j * z i) * finProdTailSplit m (y0, y') j :=
          Finset.sum_congr rfl fun j _ => by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => by ring
      _ = c0 * y0 + ∑ k : Fin (m - 1), (∑ i : Fin m, U i ⟨k.val + 1, by omega⟩ * z i) * y' k :=
          sum_mul_finProdTailSplit m (fun j => ∑ i : Fin m, U i j * z i) y0 y'
      _ = c0 * y0 := by
          have hz0 : ∑ k : Fin (m - 1),
              (∑ i : Fin m, U i ⟨k.val + 1, by omega⟩ * z i) * y' k = 0 :=
            Finset.sum_eq_zero fun k _ => by
              have hk' : ∑ i : Fin m, U i ⟨k.val + 1, by omega⟩ * z i = 0 := by
                simpa [dropFirstCol, mul_comm] using hU.right.left k
              rw [hk', zero_mul]
          rw [hz0, add_zero]
  · change gridMod q (fracVecLin q (U *ᵥ finProdTailSplit m (y0, y'))) = _
    rw [gridMod_fracVecLin]
    ext i
    simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = 0 <;> simp [finProdTailSplit, hj]

private noncomputable def unifOutMap {m n : ℕ} (q : ℕ) [NeZero m]
    (U : Matrix (Fin m) (Fin m) ℤ) (hU : IsUnit U.det)
    (p : (Fin m → Fin n → ZMod q) × (ZMod q × ((Fin (m - 1) → ZMod q) × ℤ))) :
    (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ :=
  (fun i => (p.1 i, zmodMatEquiv q U hU (finProdTailSplit m (p.2.1, p.2.2.1)) i), p.2.2.2)

private noncomputable def unifRedFullKernel {m : ℕ} (q : ℕ) [NeZero q] [NeZero m]
    (z : Fin m → ℤ) {ξ s_p : ℝ} (U : Matrix (Fin m) (Fin m) ℤ) (hU : IsQualityBasis z ξ U)
    (hs_p : 0 < s_p) (ux : (Fin (m - 1) → ℝ) × EuclideanSpace ℝ (Fin m)) :
    Measure (ZMod q × ((Fin (m - 1) → ZMod q) × ℤ)) :=
  let U' := (dropFirstCol U).map (Int.cast : ℤ → ℝ)
  let eL := latticeUCoordsEquiv q U hU.left
  let c0 : ℤ := ∑ i : Fin m, U i ⟨0, NeZero.pos m⟩ * z i
  ((ZLattice.discreteGaussian (gridLattice m q) s_p hs_p
      (WithLp.toLp 2 (U' *ᵥ ux.1) + ux.2)).toMeasure).map
    fun y => let p := eL.symm y; ((p.fst : ZMod q), (fun j => (p.snd j : ZMod q), c0 * p.fst))

private noncomputable def unifMidOutKernel {m n : ℕ} (q : ℕ) [NeZero q] [NeZero m]
    (z : Fin m → ℤ) {ξ s_p : ℝ} (U : Matrix (Fin m) (Fin m) ℤ) (hU : IsQualityBasis z ξ U)
    (hs_p : 0 < s_p) (p : (Fin m → Fin n → ZMod q) × (ZMod q × ((Fin (m - 1) → ℝ) ×
      EuclideanSpace ℝ (Fin m)))) : Measure ((Fin m → (Fin n → ZMod q) × ZMod q) × ℤ) :=
  (unifRedFullKernel q z U hU hs_p p.2.2).map fun r =>
    unifOutMap q U hU.left (p.1, (p.2.1 + r.1, r.2))

private noncomputable def unifRedTail {m : ℕ} (q : ℕ) [NeZero q] [NeZero m]
    (z : Fin m → ℤ) (ξ α : ℝ) {s_p : ℝ} (U : Matrix (Fin m) (Fin m) ℤ)
    (hU : IsQualityBasis z ξ U) (hs_p : 0 < s_p) :
    Measure ((Fin (m - 1) → ZMod q) × ℤ) :=
  let μ_ioc := Measure.pi fun _ : Fin (m - 1) => volume.restrict (Set.Ioc (0 : ℝ) 1)
  let ν_cont : Measure (EuclideanSpace ℝ (Fin m)) := continuousGaussianMeasure (ξ * α)
  ((μ_ioc.prod ν_cont).bind (unifRedFullKernel q z U hU hs_p)).map Prod.snd

private noncomputable def unifIdealTail (m q : ℕ) [NeZero q] {t : ℝ} (ht : 0 < t)
    (z : Fin m → ℤ) : Measure ((Fin (m - 1) → ZMod q) × ℤ) :=
  ((Cslib.Probability.PMF.uniformOfFintype (Fin (m - 1) → ZMod q)).toMeasure.prod
    (ZLattice.discreteGaussian (gridLattice m q) t ht 0).toMeasure).map
    fun p => (p.fst, extHint q z p.snd.val)

private lemma measurable_unifRedFullKernel {m : ℕ} (q : ℕ) [NeZero q] [NeZero m]
    (z : Fin m → ℤ) {ξ s_p : ℝ} (U : Matrix (Fin m) (Fin m) ℤ) (hU : IsQualityBasis z ξ U)
    (hs_p : 0 < s_p) : Measurable (unifRedFullKernel q z U hU hs_p) :=
  measurable_discreteGaussian_map (gridLattice m q) s_p hs_p (fun _ => ()) measurable_const
    (fun ux : (Fin (m - 1) → ℝ) × EuclideanSpace ℝ (Fin m) =>
      WithLp.toLp 2 (((dropFirstCol U).map (Int.cast : ℤ → ℝ)) *ᵥ ux.1) + ux.2)
    (by fun_prop)
    fun p : Unit × ↥(gridLattice m q) =>
      let r := (latticeUCoordsEquiv q U hU.left).symm p.2
      ((r.1 : ZMod q), (fun j => (r.2 j : ZMod q), (∑ i, U i ⟨0, NeZero.pos m⟩ * z i) * r.1))

private lemma measurable_unifMidOutKernel {m n : ℕ} (q : ℕ) [NeZero q] [NeZero m]
    (z : Fin m → ℤ) {ξ s_p : ℝ} (U : Matrix (Fin m) (Fin m) ℤ) (hU : IsQualityBasis z ξ U)
    (hs_p : 0 < s_p) : Measurable (unifMidOutKernel (n := n) q z U hU hs_p) := by
  unfold unifMidOutKernel unifRedFullKernel
  simp_rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  exact measurable_discreteGaussian_map (gridLattice m q) s_p hs_p (fun p => (p.1, p.2.1))
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    (fun p : (Fin m → Fin n → ZMod q) × (ZMod q × ((Fin (m - 1) → ℝ) ×
        EuclideanSpace ℝ (Fin m))) =>
      WithLp.toLp 2 (((dropFirstCol U).map (Int.cast : ℤ → ℝ)) *ᵥ p.2.2.1) + p.2.2.2)
    (by fun_prop)
    fun q' : ((Fin m → Fin n → ZMod q) × ZMod q) × ↥(gridLattice m q) =>
      let r := (latticeUCoordsEquiv q U hU.left).symm q'.2
      unifOutMap q U hU.left (q'.1.1, (q'.1.2 + (r.1 : ZMod q), (fun j => (r.2 j : ZMod q),
        (∑ i, U i ⟨0, NeZero.pos m⟩ * z i) * r.1)))

private lemma isProbabilityMeasure_unifRedFullKernel {m : ℕ} (q : ℕ) [NeZero q] [NeZero m]
    (z : Fin m → ℤ) {ξ s_p : ℝ} (U : Matrix (Fin m) (Fin m) ℤ) (hU : IsQualityBasis z ξ U)
    (hs_p : 0 < s_p) (ux : (Fin (m - 1) → ℝ) × EuclideanSpace ℝ (Fin m)) :
    IsProbabilityMeasure (unifRedFullKernel q z U hU hs_p ux) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr inferInstance

private lemma prod_uniform_add_map {α β : Type*} [Fintype α] [AddCommGroup α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β] (ρ : Measure (α × β))
    [IsProbabilityMeasure ρ] :
    let μ := (Cslib.Probability.PMF.uniformOfFintype α).toMeasure
    (μ.prod ρ).map (fun p : α × (α × β) => (p.1 + p.2.1, p.2.2)) = μ.prod (ρ.map Prod.snd) := by
  intro μ
  have _ : IsProbabilityMeasure (ρ.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  have hm_add : Measurable fun p : α × (α × β) => (p.1 + p.2.1, p.2.2) :=
    ((measurable_of_countable (fun q : α × α => q.1 + q.2)).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (measurable_snd.comp measurable_snd)
  refine (Measure.prod_eq fun A B hA hB => ?_).symm
  rw [← Measure.prod_swap (μ := ρ) (ν := μ), Measure.map_map hm_add measurable_swap,
    Measure.map_apply (hm_add.comp measurable_swap) (hA.prod hB),
    Measure.prod_apply ((hA.prod hB).preimage (hm_add.comp measurable_swap)),
    Measure.map_apply measurable_snd hB, ← setLIntegral_const (Prod.snd ⁻¹' B) (μ A),
    ← lintegral_indicator (measurable_snd hB)]
  refine lintegral_congr fun p => ?_
  by_cases hb : p.2 ∈ B
  · rw [Set.indicator_of_mem (Set.mem_preimage.mpr hb)]
    have hunif : μ.map (fun u => u + p.1) = μ := by
      rw [PMF.toMeasure_map _ _ (measurable_of_countable _)]
      congr 1; ext v; rw [PMF.map_apply, tsum_eq_single (v - p.1)]
      · simp [Cslib.Probability.PMF.uniformOfFintype_apply]
      · intro u hu; simp [show v ≠ u + p.1 from fun h => hu (eq_sub_of_add_eq h.symm)]
    rw [show Prod.mk p ⁻¹' ((fun q : α × (α × β) => (q.1 + q.2.1, q.2.2)) ∘ Prod.swap ⁻¹' A ×ˢ B) =
        (fun u => u + p.1) ⁻¹' A from Set.ext fun u => by simp [hb],
      ← Measure.map_apply (measurable_of_countable _) hA, hunif]
  · rw [Set.indicator_of_notMem (fun h => hb (Set.mem_preimage.mp h)),
      show Prod.mk p ⁻¹' ((fun q : α × (α × β) => (q.1 + q.2.1, q.2.2)) ∘ Prod.swap ⁻¹' A ×ˢ B) =
        ∅ from Set.ext fun u => by simp [hb],
      measure_empty]

private lemma prod_bind_map {α β δ γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace δ] [MeasurableSpace γ] (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure ν] (κ : β → Measure δ) (hmκ : Measurable κ)
    [∀ x, IsProbabilityMeasure (κ x)] (F : α × δ → γ) (hmF : Measurable F)
    (hm_bind : Measurable fun p : α × β => (κ p.2).map fun y => F (p.1, y)) :
    (μ.prod (ν.bind κ)).map F = (μ.prod ν).bind fun p => (κ p.2).map fun y => F (p.1, y) := by
  have _ : IsProbabilityMeasure (ν.bind κ) :=
    isProbabilityMeasure_bind hmκ.aemeasurable (.of_forall fun _ => inferInstance)
  ext S hS
  rw [Measure.map_apply hmF hS, Measure.prod_apply (hmF hS),
    Measure.bind_apply hS hm_bind.aemeasurable]
  rw [lintegral_prod (fun p : α × β => ((κ p.2).map fun y => F (p.1, y)) S)
    ((Measure.measurable_coe hS).comp hm_bind).aemeasurable]
  refine lintegral_congr fun a => ?_
  rw [Measure.bind_apply ((hmF hS).preimage measurable_prodMk_left) hmκ.aemeasurable]
  refine lintegral_congr fun x => ?_
  exact (Measure.map_apply (hmF.comp (measurable_const.prodMk measurable_id)) hS).symm

private lemma extLWERedStep_unif_eq {n m q : ℕ} [NeZero q] [NeZero m]
    {z : Fin m → ℤ} {ξ s_p : ℝ} (hs_p : 0 < s_p) (U : Matrix (Fin m) (Fin m) ℤ)
    (hU : IsQualityBasis z ξ U) (a' : Fin m → Fin n → ZMod q) (u0 : ZMod q)
    (u' : Fin (m - 1) → UnitAddCircle) (g' : Fin (m - 1) → ℝ) (f : Fin m → ℝ) :
    let U' := (dropFirstCol U).map (Int.cast : ℤ → ℝ)
    let b' : Fin m → UnitAddCircle := fun j =>
      if hj : j.val = 0 then ZMod.toAddCircle u0
      else u' ⟨j.val - 1, by omega⟩ + ((g' ⟨j.val - 1, by omega⟩ : ℝ) : UnitAddCircle)
    extLWERedStep q z U hs_p (fun j => (a' j, b' j), f) = unifMidOutKernel q z U hU hs_p
      (fun i => ∑ j, (U i j : ZMod q) • a' j, u0,
        (fun j => liftCircle (u' j)), WithLp.toLp 2 (U' *ᵥ g' + f)) := by
  intro U' b'
  have htx : WithLp.toLp 2 (U' *ᵥ ((fun j => liftCircle (u' j)) + g') + f) =
      WithLp.toLp 2 (U' *ᵥ (fun j => liftCircle (u' j))) + WithLp.toLp 2 (U' *ᵥ g' + f) := by
    rw [Matrix.mulVec_add]
    ext i
    simp [add_assoc]
  obtain ⟨v_0, hbt, hout⟩ := extLWERedOut_shift q hU (fun j => (a' j, b' j))
    (fun k => U k ⟨0, NeZero.pos m⟩ * (u0.val : ℤ))
    (fun k => (U k ⟨0, NeZero.pos m⟩ : ZMod q) * u0) (fun _ => by simp)
    (fun j => liftCircle (u' j)) g' f (extLWERedBtilde_unif_eq q U a' u0 u' g' f)
  rw [extLWERedStep, hbt, htx, ← ZLattice.map_add_discreteGaussian (gridLattice m q) s_p hs_p _ v_0,
    ← PMF.toMeasure_map _ _ (measurable_of_countable _), Measure.map_map (measurable_of_countable _)
    (measurable_of_countable _), unifMidOutKernel, unifRedFullKernel,
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  refine congrArg (fun fn => Measure.map fn _) (funext fun y => ?_)
  dsimp only [Function.comp_apply]
  rw [hout y]
  dsimp only [unifOutMap, zmodMatEquiv, Equiv.coe_fn_mk]
  obtain ⟨hh, hm⟩ := latticeUCoordsEquiv_hint_and_mod q hU
    ((latticeUCoordsEquiv q U hU.left).symm y).1 ((latticeUCoordsEquiv q U hU.left).symm y).2
  rw [Equiv.apply_symm_apply] at hh hm
  refine Prod.ext (funext fun i => Prod.ext rfl ?_) ?_
  · rw [hm]
    dsimp only [Matrix.mulVec, dotProduct]
    rw [sum_mul_finProdTailSplit, sum_mul_finProdTailSplit]
    simp only [Matrix.map_apply]
    ring
  · exact hh

private lemma extLWERedKernel_comp_unif_mid {n m q : ℕ} [NeZero q] [NeZero m]
    {z : Fin m → ℤ} {ξ α s_p : ℝ} (hξ : 0 < ξ) (hα : 0 < α) (hs_p : 0 < s_p)
    (U : Matrix (Fin m) (Fin m) ℤ) (hU : IsQualityBasis z ξ U) :
    let μ_a := (Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure
    let μ_u0 := (Cslib.Probability.PMF.uniformOfFintype (ZMod q)).toMeasure
    let μ_ioc := Measure.pi fun _ : Fin (m - 1) => volume.restrict (Set.Ioc (0 : ℝ) 1)
    let ν_cont : Measure (EuclideanSpace ℝ (Fin m)) := continuousGaussianMeasure (ξ * α)
    (extLWERedKernel q z ξ α U hs_p) ∘ₘ (firstErrorlessUnifVec n m q) =
      (μ_a.prod (μ_u0.prod (μ_ioc.prod ν_cont))).bind (unifMidOutKernel q z U hU hs_p) := by
  intro μ_a μ_u0 μ_ioc ν_cont
  have _ := isProbabilityMeasure_restrict_Ioc_zero_one
  have _ := isProbabilityMeasure_volume_unitAddCircle
  let U' := (dropFirstCol U).map (Int.cast : ℤ → ℝ)
  let Fmid := Prod.map (fun (a' : Fin m → Fin n → ZMod q) i => ∑ j, (U i j : ZMod q) • a' j)
    (Prod.map (@id (ZMod q)) (Prod.map
      (fun (u' : Fin (m - 1) → UnitAddCircle) j => liftCircle (u' j))
      fun gf : (Fin (m - 1) → ℝ) × (Fin m → ℝ) => WithLp.toLp 2 (U' *ᵥ gf.1 + gf.2)))
  have hm_u' : Measurable (fun (u' : Fin (m - 1) → UnitAddCircle) j => liftCircle (u' j)) :=
    measurable_pi_iff.mpr fun j => liftCircle_measurable.comp (measurable_pi_apply j)
  have hm_fe : Measurable fun p : (Fin m → Fin n → ZMod q) × (ZMod q × ((Fin (m - 1) →
      UnitAddCircle) × ((Fin (m - 1) → ℝ) × (Fin m → ℝ)))) =>
      (fun j : Fin m => (p.1 j, if hj : j.val = 0 then ZMod.toAddCircle p.2.1
        else p.2.2.1 ⟨j.val - 1, by omega⟩ + ((p.2.2.2.1 ⟨j.val - 1, by omega⟩ : ℝ) :
          UnitAddCircle)), p.2.2.2.2) :=
    (measurable_pi_iff.mpr fun j => ((measurable_pi_apply j).comp measurable_fst).prodMk (by
      by_cases hj : j.val = 0 <;> simp only [hj, ↓reduceDIte]
      · exact (measurable_of_countable _).comp (measurable_fst.comp measurable_snd)
      · fun_prop)).prodMk (by fun_prop)
  have hmid : (μ_a.prod (μ_u0.prod ((Measure.pi fun _ : Fin (m - 1) =>
      (volume : Measure UnitAddCircle)).prod ((Measure.pi fun _ : Fin (m - 1) =>
      gaussianReal 0 (α ^ 2 / (2 * Real.pi)).toNNReal).prod (gaussianVec (sigmaF ξ α U)))))).map
      Fmid = μ_a.prod (μ_u0.prod (μ_ioc.prod ν_cont)) := by
    rw [← Measure.map_prod_map _ _ (measurable_of_countable _)
        (measurable_id.prodMap (hm_u'.prodMap (by fun_prop))),
      map_zmodMat_uniform (n := n) q U hU.left,
      ← Measure.map_prod_map _ _ measurable_id (hm_u'.prodMap (by fun_prop)), Measure.map_id,
      ← Measure.map_prod_map _ _ hm_u' (by fun_prop),
      Measure.pi_map_pi (f := fun _ => liftCircle) fun _ => liftCircle_measurable.aemeasurable,
      liftCircle_map_volume]
    dsimp only [ν_cont, sigmaF]
    rw [gaussianVec_ellipsoid_add_eq_gaussianWeight U' hξ hα hU.right.right]
    rfl
  rw [extLWERedKernel_bind_eq, firstErrorlessUnifVec_prod_eq α (gaussianVec (sigmaF ξ α U)),
    Measure.bind_map hm_fe.aemeasurable (measurable_extLWERedStep q z U hs_p).aemeasurable,
    ← hmid, Measure.bind_map ((measurable_of_countable _).prodMap
      (measurable_id.prodMap (hm_u'.prodMap (by fun_prop)))).aemeasurable
      (measurable_unifMidOutKernel q z U hU hs_p).aemeasurable]
  refine congrArg (Measure.bind _) (funext fun ⟨a', u0, u', g', f⟩ => ?_)
  exact extLWERedStep_unif_eq hs_p U hU a' u0 u' g' f

private lemma unifOutMap_prod_redTail_eq {n m q : ℕ} [NeZero q] [NeZero m]
    {z : Fin m → ℤ} {ξ α s_p : ℝ} (hξ : 0 < ξ) (hα : 0 < α) (hs_p : 0 < s_p)
    (U : Matrix (Fin m) (Fin m) ℤ) (hU : IsQualityBasis z ξ U) :
    let μ_a := (Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure
    let μ_u0 := (Cslib.Probability.PMF.uniformOfFintype (ZMod q)).toMeasure
    let μ_ioc := Measure.pi fun _ : Fin (m - 1) => volume.restrict (Set.Ioc (0 : ℝ) 1)
    let ν_cont : Measure (EuclideanSpace ℝ (Fin m)) := continuousGaussianMeasure (ξ * α)
    (μ_a.prod (μ_u0.prod (unifRedTail q z ξ α U hU hs_p))).map (unifOutMap q U hU.left) =
      (μ_a.prod (μ_u0.prod (μ_ioc.prod ν_cont))).bind (unifMidOutKernel q z U hU hs_p) := by
  intro μ_a μ_u0 μ_ioc ν_cont
  have _ := isProbabilityMeasure_restrict_Ioc_zero_one
  have _ : IsProbabilityMeasure ν_cont :=
    ProbabilityTheory.isProbabilityMeasure_gaussianWeight (ξ * α) (mul_pos hξ hα)
  have hm_full := measurable_unifRedFullKernel q z U hU hs_p
  have _ := isProbabilityMeasure_unifRedFullKernel q z U hU hs_p
  have _ : IsProbabilityMeasure ((μ_ioc.prod ν_cont).bind (unifRedFullKernel q z U hU hs_p)) :=
    isProbabilityMeasure_bind hm_full.aemeasurable (.of_forall fun _ => inferInstance)
  let κ_u (p : ZMod q × ((Fin (m - 1) → ℝ) × EuclideanSpace ℝ (Fin m))) :=
    (unifRedFullKernel q z U hU hs_p p.2).map fun r => (p.1 + r.1, r.2)
  have hm_u : Measurable κ_u := by
    dsimp only [κ_u]
    simp_rw [unifRedFullKernel,
      Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
    exact measurable_discreteGaussian_map (gridLattice m q) s_p hs_p Prod.fst measurable_fst
      (fun p : ZMod q × ((Fin (m - 1) → ℝ) × EuclideanSpace ℝ (Fin m)) =>
        WithLp.toLp 2 (((dropFirstCol U).map (Int.cast : ℤ → ℝ)) *ᵥ p.2.1) + p.2.2) (by fun_prop)
      fun q' : ZMod q × ↥(gridLattice m q) =>
        let r := (latticeUCoordsEquiv q U hU.left).symm q'.2
        (q'.1 + (r.1 : ZMod q), (fun j => (r.2 j : ZMod q),
          (∑ i, U i ⟨0, NeZero.pos m⟩ * z i) * r.1))
  have _ : ∀ p, IsProbabilityMeasure (κ_u p) := fun _ =>
    (Measure.isProbabilityMeasure_map_iff
      (measurable_of_countable _).aemeasurable).mpr inferInstance
  have hshift : μ_u0.prod (unifRedTail q z ξ α U hU hs_p) =
      (μ_u0.prod (μ_ioc.prod ν_cont)).bind κ_u :=
    (prod_uniform_add_map ((μ_ioc.prod ν_cont).bind (unifRedFullKernel q z U hU hs_p))).symm.trans
      (prod_bind_map μ_u0 (μ_ioc.prod ν_cont) (unifRedFullKernel q z U hU hs_p) hm_full
        (fun p => (p.1 + p.2.1, p.2.2)) (measurable_of_countable _) hm_u)
  rw [hshift, prod_bind_map μ_a (μ_u0.prod (μ_ioc.prod ν_cont)) κ_u hm_u (unifOutMap q U hU.left)
    (measurable_of_countable _) (by
      simp only [κ_u, Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
      exact measurable_unifMidOutKernel q z U hU hs_p)]
  exact congrArg (Measure.bind _) (funext fun p =>
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _))

private lemma extLWEUnifSample_eq_map {n m q : ℕ} [NeZero q] [NeZero m] {t : ℝ} (ht : 0 < t)
    (z : Fin m → ℤ) (U : Matrix (Fin m) (Fin m) ℤ) (hU : IsUnit U.det) :
    extLWEUnifSample n m q ht z =
      (((Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure).prod
        ((Cslib.Probability.PMF.uniformOfFintype (ZMod q)).toMeasure.prod
          (unifIdealTail m q ht z))).map (unifOutMap q U hU) := by
  let eAU : (Fin m → Fin n → ZMod q) × (ZMod q × (Fin (m - 1) → ZMod q)) ≃
      (Fin m → (Fin n → ZMod q) × ZMod q) :=
    ((Equiv.refl (Fin m → Fin n → ZMod q)).prodCongr
      ((finProdTailSplit m).trans (zmodMatEquiv q U hU))).trans
      (Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => Fin n → ZMod q) (fun _ => ZMod q)).symm
  refine Measure.ext_of_singleton fun ⟨ab, h⟩ => ?_
  have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel (NeZero.pos m)
  rw [extLWEUnifSample, map_prod_fintype_apply_eq_single _ _ _ (measurableSet_singleton _) ab
      (fun _ hne => Set.ext fun _ => by simp [hne]),
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    Measure.prod_apply ((measurable_of_countable _) (measurableSet_singleton _)),
    lintegral_fintype, Finset.sum_eq_single (eAU.symm ab).1]
  · rw [show Prod.mk (eAU.symm ab).1 ⁻¹' (unifOutMap q U hU ⁻¹' {(ab, h)}) =
        {(eAU.symm ab).2.1} ×ˢ {((eAU.symm ab).2.2, h)} from Set.ext fun ⟨u0, v', h'⟩ => by
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, Prod.ext_iff, unifOutMap]
      change (eAU ((eAU.symm ab).1, u0, v') = ab ∧ h' = h) ↔
        u0 = (eAU.symm ab).2.1 ∧ v' = (eAU.symm ab).2.2 ∧ h' = h
      rw [← eAU.eq_symm_apply, Prod.ext_iff, Prod.ext_iff]; tauto,
      Measure.prod_prod, unifIdealTail, map_prod_fintype_apply_eq_single _ _ _
        (measurableSet_singleton _) (eAU.symm ab).2.2 (fun _ hne => Set.ext fun _ => by simp [hne])]
    simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_pi, Fintype.card_prod, ZMod.card,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_mul, ← pow_mul,
      mul_pow]
    have hqm : ((q : ENNReal) ^ m)⁻¹ = (q : ENNReal)⁻¹ * ((q : ENNReal) ^ (m - 1))⁻¹ := by
      rw [← hm1, pow_succ', ENNReal.mul_inv (by simp) (by simp)]
      simp
    rw [ENNReal.mul_inv (by simp) (by simp), hqm,
      show Prod.mk ab ⁻¹' (fun p : (Fin m → (Fin n → ZMod q) × ZMod q) × ↥(gridLattice m q) =>
          (p.1, extHint q z p.2.val)) ⁻¹' {(ab, h)} = {g | extHint q z g.val = h} from
        Set.ext fun _ => by simp [Prod.ext_iff],
      show Prod.mk (eAU.symm ab).2.2 ⁻¹' (fun p : (Fin (m - 1) → ZMod q) × ↥(gridLattice m q) =>
          (p.1, extHint q z p.2.val)) ⁻¹' {((eAU.symm ab).2.2, h)} =
          {g | extHint q z g.val = h} from Set.ext fun _ => by simp [Prod.ext_iff]]
    ring
  · intro a _ ha
    rw [show Prod.mk a ⁻¹' (unifOutMap q U hU ⁻¹' {(ab, h)}) = ∅ from Set.ext fun p => by
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
        Prod.ext_iff]
      intro ⟨hab, _⟩
      exact ha (congrArg Prod.fst ((eAU.eq_symm_apply).mpr
        (show eAU (a, p.1, p.2.1) = ab from hab))),
      measure_empty, zero_mul]
  · exact fun h0 => absurd (Finset.mem_univ _) h0

private lemma unifRedFullKernel_preimage_eq {m q : ℕ} [NeZero q] [NeZero m]
    {z : Fin m → ℤ} {ξ s_p : ℝ} (U : Matrix (Fin m) (Fin m) ℤ) (hU : IsQualityBasis z ξ U)
    (hs_p : 0 < s_p) (ω : (Fin (m - 1) → ZMod q) × ℤ)
    (ux : (Fin (m - 1) → ℝ) × EuclideanSpace ℝ (Fin m)) :
    let U' := (dropFirstCol U).map (Int.cast : ℤ → ℝ)
    let eL := latticeUCoordsEquiv q U hU.left
    let c0 : ℤ := ∑ i : Fin m, U i ⟨0, NeZero.pos m⟩ * z i
    unifRedFullKernel q z U hU hs_p ux (Prod.snd ⁻¹' {ω}) = ∑' y0 : ℤ, if c0 * y0 = ω.2 then
      ∑' k' : Fin (m - 1) → ℤ, (ZLattice.discreteGaussian (gridLattice m q) s_p hs_p
        (WithLp.toLp 2 (U' *ᵥ ux.1) + ux.2)) (eL (y0, fun j => q * k' j + (ω.1 j).val))
      else 0 := by
  intro U' eL c0
  let emb : (Fin (m - 1) → ℤ) → Fin (m - 1) → ℤ := fun k' j => q * k' j + (ω.1 j).val
  have hemb_inj : Function.Injective emb := fun k₁ k₂ h => funext fun j =>
    mul_left_cancel₀ (Int.natCast_ne_zero.mpr (NeZero.ne q)) (by linarith [congrFun h j])
  have hrange (y' : Fin (m - 1) → ℤ) :
      (fun j => (y' j : ZMod q)) = ω.1 ↔ y' ∈ Set.range emb := by
    refine ⟨fun hy => ⟨fun j => (y' j - (ω.1 j).val) / q, funext fun j => ?_⟩,
      fun ⟨k', hk'⟩ => hk' ▸ funext fun j => by simp [emb]⟩
    have hd : (q : ℤ) ∣ (y' j - (ω.1 j).val) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; simp [congrFun hy j])
    dsimp only [emb]
    rw [Int.mul_ediv_cancel' hd]
    ring
  rw [unifRedFullKernel, Measure.map_apply (measurable_of_countable _)
      (measurable_snd (measurableSet_singleton _)),
    PMF.toMeasure_apply _ (((measurableSet_singleton ω).preimage measurable_snd).preimage
      (measurable_of_countable _)), ← eL.tsum_eq, tsum_prod']
  refine tsum_congr fun y0 => ?_
  by_cases hy0 : c0 * y0 = ω.2
  · simp only [hy0, ↓reduceIte]
    rw [← hemb_inj.tsum_eq fun b hb => (hrange b).mp ?_]
    · exact tsum_congr fun k' => Set.indicator_of_mem
        (by simpa [Set.mem_preimage, Prod.ext_iff, emb, eL, c0] using hy0) _
    · have hm := Set.mem_of_indicator_ne_zero (Function.mem_support.mp hb)
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.ext_iff, eL,
        Equiv.symm_apply_apply] at hm
      exact hm.1
  · simp only [hy0, ↓reduceIte]
    refine (tsum_congr fun b => Set.indicator_of_notMem (fun hm => ?_) _).trans tsum_zero
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.ext_iff, eL,
      Equiv.symm_apply_apply] at hm
    exact hy0 hm.2

private lemma unifRedTail_singleton_eq {m q : ℕ} [NeZero q] [NeZero m]
    {z : Fin m → ℤ} {ξ α s_p : ℝ} {U : Matrix (Fin m) (Fin m) ℤ} (hU : IsQualityBasis z ξ U)
    (hs_p : 0 < s_p) (ω : (Fin (m - 1) → ZMod q) × ℤ) :
    let U' := (dropFirstCol U).map (Int.cast : ℤ → ℝ)
    let eL := latticeUCoordsEquiv q U hU.left
    let c0 : ℤ := ∑ i : Fin m, U i ⟨0, NeZero.pos m⟩ * z i
    unifRedTail q z ξ α U hU hs_p {ω} = ∑' y0 : ℤ, if c0 * y0 = ω.2 then
      ∫⁻ u' : Fin (m - 1) → ℝ, ∑' k' : Fin (m - 1) → ℤ, ∫⁻ x : EuclideanSpace ℝ (Fin m),
        (ZLattice.discreteGaussian (gridLattice m q) s_p hs_p (WithLp.toLp 2 (U' *ᵥ u') + x))
          (eL (y0, fun j => q * k' j + (ω.1 j).val)) *
          ENNReal.ofReal (gaussianWeight (ξ * α) x /
            (ξ * α) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) ∂volume
        ∂(Measure.pi fun _ : Fin (m - 1) => volume.restrict (Set.Ioc (0 : ℝ) 1)) else 0 := by
  intro U' eL c0
  have _ : SFinite (continuousGaussianMeasure (E := EuclideanSpace ℝ (Fin m)) (ξ * α)) := by
    rw [continuousGaussianMeasure]
    infer_instance
  have hm_g (y0 : ℤ) (k' : Fin (m - 1) → ℤ) : Measurable fun ux :
      (Fin (m - 1) → ℝ) × EuclideanSpace ℝ (Fin m) =>
      (ZLattice.discreteGaussian (gridLattice m q) s_p hs_p (WithLp.toLp 2 (U' *ᵥ ux.1) + ux.2))
        (eL (y0, fun j => q * k' j + (ω.1 j).val)) := by
    simpa only [Function.comp_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      using (Measure.measurable_coe
          (measurableSet_singleton (eL (y0, fun j => q * k' j + (ω.1 j).val)))).comp
        ((Cslib.ForMathlib.ZLattice.measurable_discreteGaussian_toMeasure (gridLattice m q) s_p
          hs_p).comp (by fun_prop : Measurable fun ux :
            (Fin (m - 1) → ℝ) × EuclideanSpace ℝ (Fin m) => WithLp.toLp 2 (U' *ᵥ ux.1) + ux.2))
  rw [unifRedTail, Measure.map_apply measurable_snd (measurableSet_singleton _),
    Measure.bind_apply (measurable_snd (measurableSet_singleton _))
      (measurable_unifRedFullKernel q z U hU hs_p).aemeasurable]
  simp_rw [unifRedFullKernel_preimage_eq U hU hs_p ω]
  have hm_w : Measurable fun x : EuclideanSpace ℝ (Fin m) => ENNReal.ofReal
      (gaussianWeight (ξ * α) x / (ξ * α) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) :=
    ENNReal.measurable_ofReal.comp ((continuous_gaussianWeight (ξ * α)).measurable.div_const _)
  have hm_row (y0 : ℤ) : Measurable fun ux : (Fin (m - 1) → ℝ) × EuclideanSpace ℝ (Fin m) =>
      if c0 * y0 = ω.2 then ∑' k' : Fin (m - 1) → ℤ, (ZLattice.discreteGaussian (gridLattice m q)
        s_p hs_p (WithLp.toLp 2 (U' *ᵥ ux.1) + ux.2)) (eL (y0, fun j => q * k' j + (ω.1 j).val))
      else 0 := by
    by_cases hy0 : c0 * y0 = ω.2
    · simp only [hy0, ↓reduceIte]
      exact Measurable.tsum (hm_g y0)
    · simp only [hy0, ↓reduceIte, measurable_const]
  rw [lintegral_tsum fun y0 => (hm_row y0).aemeasurable]
  refine tsum_congr fun y0 => ?_
  by_cases hy0 : c0 * y0 = ω.2
  · simp only [hy0, ↓reduceIte]
    rw [lintegral_prod _ (Measurable.tsum (hm_g y0)).aemeasurable]
    refine lintegral_congr fun u' => ?_
    dsimp only
    have hm_slice (k' : Fin (m - 1) → ℤ) : Measurable fun x : EuclideanSpace ℝ (Fin m) =>
        (ZLattice.discreteGaussian (gridLattice m q) s_p hs_p (WithLp.toLp 2 (U' *ᵥ u') + x))
          (eL (y0, fun j => q * k' j + (ω.1 j).val)) :=
      (hm_g y0 k').comp (measurable_const.prodMk measurable_id)
    rw [lintegral_tsum fun k' => (hm_slice k').aemeasurable]
    refine tsum_congr fun k' => ?_
    dsimp only [continuousGaussianMeasure]
    rw [lintegral_withDensity_eq_lintegral_mul volume hm_w (hm_slice k')]
    exact lintegral_congr fun _ => mul_comm _ _
  · simp [hy0]

private lemma unif_red_y0_le {m q : ℕ} [NeZero q] [NeZero m]
    {z : Fin m → ℤ} {ξ α s_p ε : ℝ} (hξ : 0 < ξ) (hα : 0 < α) (hs_p : 0 < s_p)
    (hε : 0 < ε) (hεhalf : ε ≤ 1 / 2)
    (hη_s : ZLattice.smoothingParameter (gridLattice m q) ε ≤ s_p)
    (hη_α : ZLattice.smoothingParameter (gridLattice (m - 1) q) ε ≤ α)
    (U : Matrix (Fin m) (Fin m) ℤ) (hU : IsQualityBasis z ξ U)
    (v' : Fin (m - 1) → ZMod q) (y0 : ℤ) :
    let t := √((ξ * α) ^ 2 + s_p ^ 2)
    have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
    let L := gridLattice m q
    let eL := latticeUCoordsEquiv q U hU.left
    let U' := (dropFirstCol U).map (Int.cast : ℤ → ℝ)
    ENNReal.ofReal (1 - 2 * ε) * (q : ENNReal)⁻¹ ^ (m - 1) *
        ∑' y' : Fin (m - 1) → ℤ, (ZLattice.discreteGaussian L t ht 0) (eL (y0, y')) ≤
      ∫⁻ u' : Fin (m - 1) → ℝ, ∑' k' : Fin (m - 1) → ℤ, ∫⁻ x : EuclideanSpace ℝ (Fin m),
        (ZLattice.discreteGaussian L s_p hs_p (WithLp.toLp 2 (U' *ᵥ u') + x))
          (eL (y0, fun j => q * k' j + (v' j).val)) *
          ENNReal.ofReal (gaussianWeight (ξ * α) x /
            (ξ * α) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) ∂volume
        ∂(Measure.pi fun _ : Fin (m - 1) => volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  intro t ht L eL U'
  have _ : IsZLattice ℝ L := isZLattice_gridLattice (NeZero.pos q)
  have hmass_pos := ZLattice.gaussianMass_pos L t ht 0
  have hcov_pos : 0 < ZLattice.covolume L volume := ZLattice.covolume_pos L volume
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  let c_p : ℝ := ZLattice.covolume L volume / (t ^ m * (1 + ε))
  have hconst : ENNReal.ofReal (1 - 2 * ε) * (q : ENNReal)⁻¹ ^ (m - 1) *
      (ENNReal.ofReal (ZLattice.gaussianMass L t 0)⁻¹ *
        ENNReal.ofReal ((1 + ε) * (q : ℝ) ^ (m - 1))) ≤ ENNReal.ofReal c_p := by
    rw [← ENNReal.ofReal_natCast q, ← ENNReal.ofReal_inv_of_pos hq_pos,
      ← ENNReal.ofReal_pow (inv_nonneg.mpr hq_pos.le), ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hmass_pos.le),
      ← ENNReal.ofReal_mul (mul_nonneg (by linarith) (by positivity))]
    refine ENNReal.ofReal_le_ofReal ?_
    have h12 : 1 - 2 * ε ≤ 1 / (1 + ε) ^ 2 := (le_div_iff₀ (sq_pos_of_pos (by linarith))).mpr
      (by nlinarith [sq_nonneg ε, mul_nonneg hε.le (sq_nonneg ε)])
    have hmass_inv : (ZLattice.gaussianMass L t 0)⁻¹ ≤ ZLattice.covolume L volume / t ^ m := by
      rw [inv_eq_one_div, div_le_div_iff₀ hmass_pos (pow_pos ht m), one_mul, mul_comm]
      exact (div_le_iff₀ hcov_pos).mp (gridLattice_gaussianMass_zero_ge m q ht)
    exact (mul_le_mul (mul_le_mul_of_nonneg_right h12 (by positivity))
      (mul_le_mul_of_nonneg_right hmass_inv (by positivity)) (by positivity)
      (by positivity)).trans (le_of_eq (by
        dsimp only [c_p]; rw [inv_pow]
        field_simp [hq_pos.ne', ht.ne', (by linarith : (1 + ε) ≠ 0)]))
  have hm_t (k' : Fin (m - 1) → ℤ) : Measurable fun u' : Fin (m - 1) → ℝ =>
      ENNReal.ofReal (gaussianWeight t
        ((eL (y0, fun j => q * k' j + (v' j).val)).val - WithLp.toLp 2 (U' *ᵥ u'))) :=
    ENNReal.measurable_ofReal.comp ((continuous_gaussianWeight t).measurable.comp
      (continuous_const.sub ((PiLp.continuous_toLp 2 _).comp
        (LinearMap.continuous_on_pi U'.mulVecLin))).measurable)
  have h_ell := ellipsoid_discrete_le_tiling hξ hα hs_p hε hη_α hU v' y0
  calc ENNReal.ofReal (1 - 2 * ε) * (q : ENNReal)⁻¹ ^ (m - 1) *
        ∑' y' : Fin (m - 1) → ℤ, (ZLattice.discreteGaussian L t ht 0) (eL (y0, y'))
      = ENNReal.ofReal (1 - 2 * ε) * (q : ENNReal)⁻¹ ^ (m - 1) *
          (ENNReal.ofReal (ZLattice.gaussianMass L t 0)⁻¹ *
            ∑' y' : Fin (m - 1) → ℤ, ENNReal.ofReal (gaussianWeight t (eL (y0, y')).val)) := by
        simp_rw [ZLattice.discreteGaussian_apply, sub_zero, div_eq_mul_inv,
          ← ENNReal.ofReal_inv_of_pos hmass_pos,
          mul_comm _ (ENNReal.ofReal (ZLattice.gaussianMass L t 0)⁻¹)]
        rw [ENNReal.tsum_mul_left]
    _ ≤ (ENNReal.ofReal (1 - 2 * ε) * (q : ENNReal)⁻¹ ^ (m - 1) *
          (ENNReal.ofReal (ZLattice.gaussianMass L t 0)⁻¹ *
            ENNReal.ofReal ((1 + ε) * (q : ℝ) ^ (m - 1)))) *
          ∫⁻ u' : Fin (m - 1) → ℝ, ∑' k' : Fin (m - 1) → ℤ, ENNReal.ofReal (gaussianWeight t
            ((eL (y0, fun j => q * k' j + (v' j).val)).val - WithLp.toLp 2 (U' *ᵥ u')))
            ∂(Measure.pi fun _ : Fin (m - 1) => volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
        rw [mul_assoc (ENNReal.ofReal (1 - 2 * ε) * (q : ENNReal)⁻¹ ^ (m - 1)),
          mul_assoc (ENNReal.ofReal (ZLattice.gaussianMass L t 0)⁻¹)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_ell zero_le) zero_le
    _ ≤ ENNReal.ofReal c_p * _ := mul_le_mul_of_nonneg_right hconst zero_le
    _ ≤ _ := by
        rw [← lintegral_const_mul _ (Measurable.tsum hm_t)]
        refine lintegral_mono fun u' => ?_
        rw [← ENNReal.tsum_mul_left]
        refine tsum_le_tsum fun k' => ?_
        rw [← ENNReal.ofReal_mul (div_nonneg hcov_pos.le (by positivity))]
        simpa only [finrank_euclideanSpace_fin, L, eL, c_p] using
          peikert_sample_lower_bound_center L (mul_pos hξ hα) hs_p ht (Real.sq_sqrt (by positivity))
            hε hη_s (WithLp.toLp 2 (U' *ᵥ u')) (eL (y0, fun j => q * k' j + (v' j).val))

private lemma unif_red_pointwise_le {m q : ℕ} [NeZero q] [NeZero m]
    {z : Fin m → ℤ} {ξ α s_p ε : ℝ} (hξ : 0 < ξ) (hα : 0 < α) (hs_p : 0 < s_p)
    (hε : 0 < ε) (hεhalf : ε ≤ 1 / 2)
    (hη_s : ZLattice.smoothingParameter (gridLattice m q) ε ≤ s_p)
    (hη_α : ZLattice.smoothingParameter (gridLattice (m - 1) q) ε ≤ α)
    (U : Matrix (Fin m) (Fin m) ℤ) (hU : IsQualityBasis z ξ U)
    (ω : (Fin (m - 1) → ZMod q) × ℤ) :
    let t := √((ξ * α) ^ 2 + s_p ^ 2)
    have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
    ENNReal.ofReal (1 - 2 * ε) * unifIdealTail m q ht z {ω} ≤
      unifRedTail q z ξ α U hU hs_p {ω} := by
  intro t ht
  let L := gridLattice m q
  let eL := latticeUCoordsEquiv q U hU.left
  let c0 : ℤ := ∑ i : Fin m, U i ⟨0, NeZero.pos m⟩ * z i
  have hideal : unifIdealTail m q ht z {ω} = (q : ENNReal)⁻¹ ^ (m - 1) * ∑' y0 : ℤ,
      if c0 * y0 = ω.2 then
        ∑' y' : Fin (m - 1) → ℤ, (ZLattice.discreteGaussian L t ht 0) (eL (y0, y'))
      else 0 := by
    rw [unifIdealTail, map_prod_fintype_apply_eq_single _ _ _ (measurableSet_singleton _) ω.1
        (fun _ hne => Set.ext fun _ => by
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
            Prod.ext_iff]
          exact fun h => hne h.1),
      show Prod.mk ω.1 ⁻¹' (fun p : (Fin (m - 1) → ZMod q) × ↥(gridLattice m q) =>
          (p.1, extHint q z p.2.val)) ⁻¹' {ω} = {g | extHint q z g.val = ω.2} from
        Set.ext fun _ => by simp [Prod.ext_iff],
      Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_pi, ZMod.card, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Nat.cast_pow, ENNReal.inv_pow,
      PMF.toMeasure_apply _ (show MeasurableSet {g : ↥L | extHint q z g.val = ω.2} from
        (measurable_of_countable fun g : ↥L => extHint q z g.val)
          (measurableSet_singleton ω.2)), ← eL.tsum_eq, tsum_prod', mul_comm]
    refine congrArg (_ * ·) (tsum_congr fun y0 => ?_)
    have hpt (y' : Fin (m - 1) → ℤ) : ({g : ↥L | extHint q z g.val = ω.2}.indicator
        (fun g => (ZLattice.discreteGaussian L t ht 0) g) (eL (y0, y'))) =
        if c0 * y0 = ω.2 then (ZLattice.discreteGaussian L t ht 0) (eL (y0, y')) else 0 := by
      have hh := (latticeUCoordsEquiv_hint_and_mod q hU y0 y').1
      by_cases hc : c0 * y0 = ω.2
      · have hmem : eL (y0, y') ∈ {g : ↥L | extHint q z g.val = ω.2} :=
          Set.mem_ofPred_eq.mpr (hh ▸ hc)
        rw [Set.indicator_of_mem hmem]
        simp only [hc, ↓reduceIte]
      · have hnot : eL (y0, y') ∉ {g : ↥L | extHint q z g.val = ω.2} :=
          fun h => hc (hh ▸ Set.mem_ofPred_eq.mp h)
        rw [Set.indicator_of_notMem hnot]
        simp only [hc, ↓reduceIte]
    refine (tsum_congr fun y' => hpt y').trans ?_
    by_cases hy0 : c0 * y0 = ω.2
    · simp only [hy0, ↓reduceIte]
    · simp only [hy0, ↓reduceIte, tsum_zero]
  rw [hideal, unifRedTail_singleton_eq hU hs_p ω, ← mul_assoc, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun y0 => ?_
  by_cases hy0 : c0 * y0 = ω.2
  · simp only [hy0, ↓reduceIte]
    have hy0' : (∑ i, U i ⟨0, NeZero.pos m⟩ * z i) * y0 = ω.2 := hy0
    simp only [hy0', ↓reduceIte]
    convert unif_red_y0_le hξ hα hs_p hε hεhalf hη_s hη_α U hU ω.1 y0
  · simp [hy0]

/-- Total-variation bound between the pushed-forward uniform `FirstErrorless` distribution under
`extLWERedKernel` and `extLWEUnifSample` ([BrakerskiLangloisPeikertRegevStehle2013],
Lemma 4.7 proof, pp. 15-16). -/
lemma tvDist_extLWERedKernel_unif_le {n m q : ℕ} [NeZero q] [NeZero m]
    {z : Fin m → ℤ} {ξ α s_p ε : ℝ} (hξ : 0 < ξ) (hα : 0 < α) (hs_p : 0 < s_p)
    (hε : 0 < ε) (hη_s : ZLattice.smoothingParameter (gridLattice m q) ε ≤ s_p)
    (hη_α : ZLattice.smoothingParameter (gridLattice (m - 1) q) ε ≤ α)
    (U : Matrix (Fin m) (Fin m) ℤ) (hU : IsQualityBasis z ξ U) :
    let t := √((ξ * α) ^ 2 + s_p ^ 2)
    have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
    tvDist ((extLWERedKernel q z ξ α U hs_p) ∘ₘ (firstErrorlessUnifVec n m q))
      (extLWEUnifSample n m q ht z) ≤ 4 * ε := by
  intro t ht
  have _ : IsProbabilityMeasure
      ((extLWERedKernel q z ξ α U hs_p) ∘ₘ (firstErrorlessUnifVec n m q)) :=
    isProbabilityMeasure_bind (measurable_extLWERedKernel q z ξ α U hs_p).aemeasurable
      (.of_forall fun _ => inferInstance)
  have _ := isProbabilityMeasure_restrict_Ioc_zero_one
  have _ : IsProbabilityMeasure
      (continuousGaussianMeasure (E := EuclideanSpace ℝ (Fin m)) (ξ * α)) :=
    ProbabilityTheory.isProbabilityMeasure_gaussianWeight (ξ * α) (mul_pos hξ hα)
  have _ := isProbabilityMeasure_unifRedFullKernel q z U hU hs_p
  have _ : IsProbabilityMeasure ((Measure.pi fun _ : Fin (m - 1) =>
      volume.restrict (Set.Ioc (0 : ℝ) 1)).prod
      (continuousGaussianMeasure (E := EuclideanSpace ℝ (Fin m)) (ξ * α)) |>.bind
      (unifRedFullKernel q z U hU hs_p)) :=
    isProbabilityMeasure_bind (measurable_unifRedFullKernel q z U hU hs_p).aemeasurable
      (.of_forall fun _ => inferInstance)
  have _ : IsProbabilityMeasure (unifRedTail q z ξ α U hU hs_p) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (unifIdealTail m q ht z) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
      inferInstance
  by_cases hεhalf : ε ≤ 1 / 2
  · rw [extLWERedKernel_comp_unif_mid hξ hα hs_p U hU, ← unifOutMap_prod_redTail_eq hξ hα hs_p U hU,
      extLWEUnifSample_eq_map ht z U hU.left]
    refine (Cslib.ForMathlib.MeasureTheory.tvDist_map_le _ _ (measurable_of_countable _)).trans ?_
    refine (MeasureTheory.tvDist_prod_le _ _ _ _).trans ?_
    rw [tvDist_self, zero_add]
    refine (MeasureTheory.tvDist_prod_le _ _ _ _).trans ?_
    rw [tvDist_self, zero_add]
    have hc : Cslib.Probability.CloseTo (unifRedTail q z ξ α U hU hs_p).toPMF
        (unifIdealTail m q ht z).toPMF (ENNReal.ofReal (2 * ε)) :=
      Cslib.Probability.CloseTo.of_le_apply (by linarith : (0 : ℝ) ≤ 2 * ε) fun ω => by
        simpa only [Measure.toPMF_apply] using
          unif_red_pointwise_le hξ hα hs_p hε hεhalf hη_s hη_α U hU ω
    rw [Cslib.Probability.closeTo_ofReal_iff_tvDist_le (by linarith : (0 : ℝ) ≤ 2 * ε),
      Measure.toPMF_toMeasure, Measure.toPMF_toMeasure] at hc
    linarith
  · refine tvDist_le_add.trans ?_
    rw [probReal_univ, probReal_univ]
    linarith [not_le.mp hεhalf]

end

end Cslib.Crypto.LWE.ExtendedLWE
