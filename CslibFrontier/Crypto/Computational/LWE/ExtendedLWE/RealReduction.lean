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

import CslibFrontier.Foundations.MeasureTheory.Measure.TotalVariation.Map
import CslibFrontier.Foundations.MeasureTheory.Measure.TotalVariation.Prod
import CslibFrontier.Foundations.Probability.Gaussian.Measure

/-!
# Extended LWE Real-Distribution Reduction (Internal)

Total-variation bound between the pushed-forward real `FirstErrorless` distribution under
`extLWERedKernel` and `extLWERealSample`.
-/

open scoped Matrix Matrix.Norms.L2Operator BigOperators
open ProbabilityTheory MeasureTheory
open Cslib.Crypto.LWE.ModulusSwitch
open Cslib.Crypto.SIS.MR07

namespace Cslib.Crypto.LWE.ExtendedLWE

public section
private lemma measurable_discreteGaussian_map_const {α β E : Type*} [MeasurableSpace α]
    [Countable α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (L : Submodule ℤ E) [DiscreteTopology ↥L] (s : ℝ) (hs : 0 < s)
    (F : α × ↥L → β) :
    Measurable fun p : α × E =>
      ((ZLattice.discreteGaussian L s hs p.snd).toMeasure).map (fun y => F (p.fst, y)) := by
  classical
  have _ : Countable ↥L := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have heq : (fun p : α × E =>
      ((ZLattice.discreteGaussian L s hs p.snd).toMeasure).map (fun y => F (p.fst, y)) S) =
      fun p => ⨆ T : Finset ↥L, ∑ y ∈ T,
        if F (p.fst, y) ∈ S then (ZLattice.discreteGaussian L s hs p.snd) y else 0 := by
    ext p
    rw [Measure.map_apply (measurable_of_countable _) hS, ← tsum_eq_iSup_sum,
      PMF.toMeasure_apply _ ((measurable_of_countable _) hS)]
    exact tsum_congr fun y => by simp [Set.indicator_apply]
  rw [heq]
  refine Measurable.iSup fun T => Finset.measurable_sum T fun y _ => ?_
  refine Measurable.ite (((measurable_of_countable fun a => F (a, y)).comp measurable_fst) hS)
    ?_ measurable_const
  have hd : Measurable fun p : α × E =>
      (ZLattice.discreteGaussian L s hs p.snd).toMeasure {y} :=
    (Measure.measurable_coe (measurableSet_singleton y)).comp
      ((measurable_discreteGaussian_toMeasure L s hs).comp measurable_snd)
  simp only [PMF.toMeasure_apply_singleton _ y (measurableSet_singleton y)] at hd
  exact hd

private lemma bind_prod_discreteGaussian_map_eq {α β E : Type*} [MeasurableSpace α]
    [Countable α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (L : Submodule ℤ E) [DiscreteTopology ↥L] (s : ℝ) (hs : 0 < s)
    (μ : Measure α) (ν : Measure E) [IsProbabilityMeasure ν]
    (F : α × ↥L → β) :
    (μ.prod (ν.bind fun x => (ZLattice.discreteGaussian L s hs x).toMeasure)).map F =
      (μ.prod ν).bind fun p =>
        ((ZLattice.discreteGaussian L s hs p.snd).toMeasure).map fun y => F (p.fst, y) := by
  have _ : Countable ↥L := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  have hmG : Measurable fun x : E => (ZLattice.discreteGaussian L s hs x).toMeasure :=
    measurable_discreteGaussian_toMeasure L s hs
  have hmK := measurable_discreteGaussian_map_const L s hs F
  have _ : IsProbabilityMeasure
      (ν.bind fun x => (ZLattice.discreteGaussian L s hs x).toMeasure) := by
    refine ⟨?_⟩
    rw [Measure.bind_apply MeasurableSet.univ hmG.aemeasurable]; simp
  ext S hS
  rw [Measure.map_apply (measurable_of_countable F) hS,
    Measure.bind_apply hS hmK.aemeasurable,
    Measure.prod_apply ((measurable_of_countable F) hS),
    lintegral_prod
      (fun p => ((ZLattice.discreteGaussian L s hs p.snd).toMeasure.map
        fun y => F (p.fst, y)) S)
      ((Measure.measurable_coe hS).comp hmK).aemeasurable]
  refine lintegral_congr fun a => ?_
  have hpre_meas : MeasurableSet (Prod.mk a ⁻¹' (F ⁻¹' S)) :=
    (measurable_of_countable fun y => F (a, y)) hS
  rw [Measure.bind_apply hpre_meas hmG.aemeasurable]
  refine lintegral_congr fun x => ?_
  rw [Measure.map_apply (measurable_of_countable _) hS]
  rfl

private lemma extLWERedBtilde_real_eq {m n : ℕ} (q : ℕ) [NeZero q] [NeZero m]
    (U : Matrix (Fin m) (Fin m) ℤ) (s : Fin n → ZMod q) (a' : Fin m → Fin n → ZMod q)
    (g' : Fin (m - 1) → ℝ) (f : Fin m → ℝ) (i : Fin m) :
    let x_fe : Fin m → (Fin n → ZMod q) × UnitAddCircle := fun j =>
      (a' j, zmodToCircle q (a' j ⬝ᵥ s) +
        if hj : j.val = 0 then 0 else ((g' ⟨j.val - 1, by omega⟩ : ℝ) : UnitAddCircle))
    let a_out : Fin m → Fin n → ZMod q := fun k => ∑ j : Fin m, (U k j : ZMod q) • a' j
    let w : EuclideanSpace ℝ (Fin m) := fracVecLin q fun k => ((a_out k ⬝ᵥ s).val : ℤ)
    let x : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 ((castRealMat (dropFirstCol U)) *ᵥ g' + f)
    ((extLWERedBtilde U x_fe f) i : UnitAddCircle) = ((w i + x i : ℝ) : UnitAddCircle) := by
  intro x_fe a_out w x
  have hdot : ∑ j : Fin m, (U i j) • zmodToCircle q (a' j ⬝ᵥ s) =
      zmodToCircle q (a_out i ⬝ᵥ s) := by
    simp_rw [← map_zsmul (zmodToCircle q), ← map_sum (zmodToCircle q)]
    congr 1
    simp only [a_out, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, zsmul_eq_mul,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hUg : ∑ j : Fin m, (U i j) •
      (if hj : j.val = 0 then (0 : UnitAddCircle)
        else ((g' ⟨j.val - 1, by omega⟩ : ℝ) : UnitAddCircle)) =
      (((castRealMat (dropFirstCol U) *ᵥ g') i : ℝ) : UnitAddCircle) := by
    have hsub := sum_mul_finProdTailSplit m (fun j => (U i j : ℝ)) 0 g'
    simp only [mul_zero, zero_add] at hsub
    have hcoe : (∑ j : Fin m, (U i j) •
        (if hj : j.val = 0 then (0 : UnitAddCircle)
          else ((g' ⟨j.val - 1, by omega⟩ : ℝ) : UnitAddCircle))) =
        ((∑ j : Fin m, (U i j : ℝ) * finProdTailSplit m (0, g') j : ℝ) : UnitAddCircle) := by
      rw [← Equiv.sum_comp (unitFinPredEquiv m), ← Equiv.sum_comp (unitFinPredEquiv m),
        Fintype.sum_sum_type, Fintype.sum_sum_type, Finset.univ_unique]
      simp [unitFinPredEquiv, finProdTailSplit, QuotientAddGroup.mk_sum]
    rw [hcoe, hsub]; congr 1
  calc ((extLWERedBtilde U x_fe f) i : UnitAddCircle)
      = (∑ j, (U i j) • (x_fe j).snd) + (f i : UnitAddCircle) := coe_liftCircle _
    _ = (∑ j, (U i j) • zmodToCircle q (a' j ⬝ᵥ s)) +
          (∑ j, (U i j) • (if hj : j.val = 0 then (0 : UnitAddCircle)
            else ((g' ⟨j.val - 1, by omega⟩ : ℝ) : UnitAddCircle))) +
          (f i : UnitAddCircle) := by
          simp_rw [x_fe, zsmul_add, Finset.sum_add_distrib]
    _ = zmodToCircle q (a_out i ⬝ᵥ s) +
          (((castRealMat (dropFirstCol U) *ᵥ g') i + f i : ℝ) : UnitAddCircle) := by
          rw [hdot, hUg, add_assoc, ← QuotientAddGroup.mk_add]
    _ = ((w i + x i : ℝ) : UnitAddCircle) := by
          unfold zmodToCircle
          simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
          rw [← QuotientAddGroup.mk_add]
          congr 1
          simp [w, x, fracVecLin, toVecℤ, div_eq_inv_mul, Pi.add_apply]

private lemma extLWERedOut_shift_real {m n : ℕ} (q : ℕ) [NeZero q] [NeZero m]
    {z : Fin m → ℤ} {ξ : ℝ} {U : Matrix (Fin m) (Fin m) ℤ} (hU : IsQualityBasis z ξ U)
    (s : Fin n → ZMod q) (a' : Fin m → Fin n → ZMod q) (g' : Fin (m - 1) → ℝ)
    (f : Fin m → ℝ) :
    let x_fe : Fin m → (Fin n → ZMod q) × UnitAddCircle := fun j =>
      (a' j, zmodToCircle q (a' j ⬝ᵥ s) +
        if hj : j.val = 0 then 0 else ((g' ⟨j.val - 1, by omega⟩ : ℝ) : UnitAddCircle))
    let a_out : Fin m → Fin n → ZMod q := fun i => ∑ j : Fin m, (U i j : ZMod q) • a' j
    let x : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 ((castRealMat (dropFirstCol U)) *ᵥ g' + f)
    ∃ v_lat : ↥(gridLattice m q),
      extLWERedBtilde U x_fe f = x + v_lat.val ∧
      ∀ y : ↥(gridLattice m q),
        extLWERedOut q U z x_fe f (y + v_lat) =
          (fun i => (a_out i, a_out i ⬝ᵥ s + gridMod q y.val i), extHint q z y.val) := by
  intro x_fe a_out x
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  let w : EuclideanSpace ℝ (Fin m) := fracVecLin q fun i => ((a_out i ⬝ᵥ s).val : ℤ)
  have hw_mem : w ∈ gridLattice m q := (ModulusSwitch.mem_gridLattice_iff w).mpr ⟨_, rfl⟩
  have hk_exists : ∀ i : Fin m, ∃ k : ℤ, (extLWERedBtilde U x_fe f) i - (w i + x i) = k := by
    intro i
    have h0 : (((extLWERedBtilde U x_fe f) i - (w i + x i) : ℝ) : UnitAddCircle) = 0 := by
      rw [QuotientAddGroup.mk_sub, extLWERedBtilde_real_eq q U s a' g' f i, sub_self]
    rw [QuotientAddGroup.eq_zero_iff] at h0
    rcases h0 with ⟨k, hk⟩; exact ⟨k, by simpa using hk.symm⟩
  choose k hk using hk_exists
  let v_vec : EuclideanSpace ℝ (Fin m) := w + fracVecLin q (fun i => q * k i)
  have hv_mem : v_vec ∈ gridLattice m q :=
    add_mem hw_mem ((ModulusSwitch.mem_gridLattice_iff _).mpr ⟨fun i => q * k i, rfl⟩)
  refine ⟨⟨v_vec, hv_mem⟩, ?_, ?_⟩
  · ext i
    have hqi : (fracVecLin q (fun j => q * k j)) i = (k i : ℝ) := by
      simp [fracVecLin, toVecℤ, inv_mul_cancel_left₀ hq]
    have hki := hk i; simp [v_vec, hqi]; linarith
  · intro y
    have hbt_eq (i : Fin m) : (extLWERedBtilde U x_fe f) i = x i + v_vec i := by
      have hqi : (fracVecLin q (fun j => q * k j)) i = (k i : ℝ) := by
        simp [fracVecLin, toVecℤ, inv_mul_cancel_left₀ hq]
      have hki := hk i; simp [v_vec, hqi]; linarith
    refine Prod.ext ?_ ?_
    · ext i
      · rfl
      · dsimp only [extLWERedOut]
        rw [Submodule.coe_add, gridMod_add_of_mem q y.property hv_mem]
        have hmod_v : gridMod q v_vec i = a_out i ⬝ᵥ s := by
          have hve : v_vec = fracVecLin q fun i => ((a_out i ⬝ᵥ s).val : ℤ) + q * k i := by
            ext j
            simp only [v_vec, w, fracVecLin, LinearMap.coe_mk, AddHom.coe_mk,
              PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toVecℤ,
              Int.cast_add, Int.cast_mul, mul_add]
          rw [hve, gridMod_fracVecLin]; simp
        rw [Pi.add_apply, hmod_v, add_comm]
    · dsimp only [extLWERedOut]
      have hU_orth := hU.right.left
      have hsum_orth : ∑ i : Fin m, ((castRealMat (dropFirstCol U) *ᵥ g') i) * (z i : ℝ) = 0 := by
        simp_rw [Matrix.mulVec, dotProduct, castRealMat, Matrix.map_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hj := congrArg (Int.cast (R := ℝ)) (hU_orth j); push_cast at hj
        calc ∑ i : Fin m, ((dropFirstCol U i j : ℤ) : ℝ) * g' j * (z i : ℝ)
            = (∑ i : Fin m, (z i : ℝ) * ((dropFirstCol U i j : ℤ) : ℝ)) * g' j := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
          _ = 0 * g' j := by rw [hj]
          _ = 0 := zero_mul _
      have hy_eq : ∀ i, (q : ℝ) * y.val i = (gridCoord q y.val i : ℝ) := fun i => by
        conv_lhs => rw [← fracVecLin_gridCoord_of_mem q y.property]
        simp [fracVecLin, toVecℤ, mul_inv_cancel_left₀ hq]
      have hsum_eq : (q : ℝ) * ∑ i : Fin m,
          ((y + ⟨v_vec, hv_mem⟩).val i - (extLWERedBtilde U x_fe f) i + f i) * (z i : ℝ) =
          ((extHint q z y.val : ℤ) : ℝ) := by
        have hpt (i : Fin m) :
            ((y + ⟨v_vec, hv_mem⟩).val i - (extLWERedBtilde U x_fe f) i + f i) =
              y.val i - (castRealMat (dropFirstCol U) *ᵥ g') i := by
          rw [Submodule.coe_add, PiLp.add_apply, hbt_eq i]; simp [x]; ring
        simp_rw [hpt, sub_mul, Finset.sum_sub_distrib, hsum_orth, sub_zero, Finset.mul_sum]
        push_cast [extHint]
        refine Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, hy_eq i]
      rw [hsum_eq, round_intCast]

private lemma extLWERedKernel_comp_firstErrorlessRealVec {n m q : ℕ} [NeZero q] [NeZero m]
    (s : Fin n → ZMod q) {z : Fin m → ℤ} {ξ α s_p : ℝ} (hξ : 0 < ξ) (hα : 0 < α)
    (hs_p : 0 < s_p) (U : Matrix (Fin m) (Fin m) ℤ) (hU : IsQualityBasis z ξ U) :
    (extLWERedKernel q z (ξ := ξ) (α := α) U hs_p) ∘ₘ
        (firstErrorlessRealVec m q s (torusGaussian α)) =
      (((Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure).prod
        (peikertSampleMeasure (gridLattice m q) (ξ * α) s_p hs_p)).map
        fun p =>
          (fun i => (p.fst i, p.fst i ⬝ᵥ s + gridMod q p.snd.val i), extHint q z p.snd.val) := by
  let μ_a := (Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure
  let μ_g := Measure.pi fun _ : Fin (m - 1) => gaussianReal 0 (α ^ 2 / (2 * Real.pi)).toNNReal
  let ν_f := gaussianVec (sigmaF ξ α U)
  have _ : IsProbabilityMeasure ν_f :=
    ProbabilityTheory.isProbabilityMeasure_gaussianVec (sigmaF ξ α U)
  let Φ_fe : (Fin m → Fin n → ZMod q) × (Fin (m - 1) → ℝ) →
      Fin m → (Fin n → ZMod q) × UnitAddCircle :=
    fun p j => (p.fst j, zmodToCircle q (p.fst j ⬝ᵥ s) +
      if hj : j.val = 0 then 0 else ((p.snd ⟨j.val - 1, by omega⟩ : ℝ) : UnitAddCircle))
  let F : (Fin m → Fin n → ZMod q) × ↥(gridLattice m q) →
      (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ :=
    fun p => (fun i => (p.fst i, p.fst i ⬝ᵥ s + gridMod q p.snd.val i), extHint q z p.snd.val)
  let ν_cont : Measure (EuclideanSpace ℝ (Fin m)) :=
    volume.withDensity fun x : EuclideanSpace ℝ (Fin m) =>
      ENNReal.ofReal (gaussianWeight (ξ * α) x /
        (ξ * α) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))
  have _ : IsProbabilityMeasure ν_cont :=
    ProbabilityTheory.isProbabilityMeasure_gaussianWeight (ξ * α) (mul_pos hξ hα)
  rw [extLWERedKernel_bind_eq, firstErrorlessRealVec_eq_map s α]
  have hL : (Measure.map Φ_fe (μ_a.prod μ_g)).prod ν_f =
      ((μ_a.prod μ_g).prod ν_f).map (Prod.map Φ_fe id) :=
    prod_map_left (μ_a.prod μ_g) ν_f (by fun_prop)
  dsimp only [μ_a, μ_g, ν_f, Φ_fe] at hL
  have hm_step : Measurable (fun a : ((Fin m → Fin n → ZMod q) × (Fin (m - 1) → ℝ)) × (Fin m → ℝ) =>
      extLWERedStep q z U hs_p (Prod.map Φ_fe id a)) :=
    (measurable_extLWERedStep q z U hs_p).comp
      ((by fun_prop : Measurable Φ_fe).prodMap measurable_id)
  rw [hL, Measure.bind_map (by fun_prop) (measurable_extLWERedStep q z U hs_p).aemeasurable,
    ← map_prod_assoc_symm _ _ _,
    Measure.bind_map (by fun_prop) hm_step.aemeasurable]
  have hinner (a' : Fin m → Fin n → ZMod q) (gf : (Fin (m - 1) → ℝ) × (Fin m → ℝ)) :
      extLWERedStep q z U hs_p (Φ_fe (a', gf.fst), gf.snd) =
        ((ZLattice.discreteGaussian (gridLattice m q) s_p hs_p
          (WithLp.toLp 2 ((castRealMat (dropFirstCol U)) *ᵥ gf.fst + gf.snd))).toMeasure).map
          fun y => F (fun i => ∑ j, (U i j : ZMod q) • a' j, y) := by
    obtain ⟨v_lat, hbt, hout⟩ := extLWERedOut_shift_real q hU s a' gf.fst gf.snd
    unfold extLWERedStep
    rw [hbt, ← ZLattice.map_add_discreteGaussian (gridLattice m q) s_p hs_p _ v_lat,
      ← PMF.toMeasure_map _ _ (measurable_of_countable _),
      Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
    congr 1; funext y; exact hout y
  dsimp only [Function.comp_apply, Prod.map_apply, id_eq]
  simp_rw [hinner]
  let Ψ_a : (Fin m → Fin n → ZMod q) → Fin m → Fin n → ZMod q :=
    fun a' i => ∑ j, (U i j : ZMod q) • a' j
  let Ψ_x : (Fin (m - 1) → ℝ) × (Fin m → ℝ) → EuclideanSpace ℝ (Fin m) :=
    fun p => WithLp.toLp 2 ((castRealMat (dropFirstCol U)) *ᵥ p.fst + p.snd)
  have hm_Ψx : Measurable Ψ_x := by fun_prop
  have hmap_a : Measure.map Ψ_a μ_a = μ_a := map_zmodMat_uniform (n := n) q U hU.left
  have hmap_x : Measure.map Ψ_x (μ_g.prod ν_f) = ν_cont := by
    dsimp only [μ_g, ν_f, sigmaF, ν_cont, Ψ_x]
    exact gaussianVec_ellipsoid_add_eq_gaussianWeight (castRealMat (dropFirstCol U)) hξ hα
      hU.right.right
  have hprod : (μ_a.prod (μ_g.prod ν_f)).map (Prod.map Ψ_a Ψ_x) = μ_a.prod ν_cont := by
    rw [← Measure.map_prod_map _ _ (measurable_of_countable _) hm_Ψx, hmap_a, hmap_x]
  have hm_K := measurable_discreteGaussian_map_const (gridLattice m q) s_p hs_p F
  have hbind : ((μ_a.prod (μ_g.prod ν_f)).map (Prod.map Ψ_a Ψ_x)).bind
      (fun p => ((ZLattice.discreteGaussian (gridLattice m q) s_p hs_p p.snd).toMeasure).map
        fun y => F (p.fst, y)) =
      (μ_a.prod (μ_g.prod ν_f)).bind
        ((fun p => ((ZLattice.discreteGaussian (gridLattice m q) s_p hs_p p.snd).toMeasure).map
          fun y => F (p.fst, y)) ∘ Prod.map Ψ_a Ψ_x) :=
    Measure.bind_map ((measurable_of_countable Ψ_a).prodMap hm_Ψx).aemeasurable hm_K.aemeasurable
  rw [hprod] at hbind
  symm
  rw [show Measure.map (fun p => (fun i => (p.fst i, p.fst i ⬝ᵥ s + gridMod q p.snd.val i),
      extHint q z p.snd.val))
      (μ_a.prod (peikertSampleMeasure (gridLattice m q) (ξ * α) s_p hs_p)) =
    Measure.map F (μ_a.prod (ν_cont.bind fun x =>
      (ZLattice.discreteGaussian (gridLattice m q) s_p hs_p x).toMeasure)) from rfl]
  rw [bind_prod_discreteGaussian_map_eq (gridLattice m q) s_p hs_p μ_a ν_cont F, hbind]
  rfl

lemma tvDist_extLWERedKernel_real_le {n m q : ℕ} [NeZero q] [NeZero m]
    (s : Fin n → ZMod q) {z : Fin m → ℤ} {ξ α s_p ε : ℝ} (hξ : 0 < ξ) (hα : 0 < α)
    (hs_p : 0 < s_p) (hε : 0 < ε) (hεhalf : ε ≤ 1 / 2)
    (hη : ZLattice.smoothingParameter (gridLattice m q) ε ≤ s_p)
    (U : Matrix (Fin m) (Fin m) ℤ) (hU : IsQualityBasis z ξ U) :
    let t := √((ξ * α) ^ 2 + s_p ^ 2)
    have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
    tvDist ((extLWERedKernel q z (ξ := ξ) (α := α) U hs_p) ∘ₘ
        (firstErrorlessRealVec m q s (torusGaussian α)))
      (extLWERealSample m q s ht z) ≤ 4 * ε := by
  intro t ht
  have ht2 : t ^ 2 = (ξ * α) ^ 2 + s_p ^ 2 := Real.sq_sqrt (by positivity)
  have hr : 0 < ξ * α := mul_pos hξ hα
  have _ : IsZLattice ℝ (gridLattice m q) := isZLattice_gridLattice (NeZero.pos q)
  have _ : IsProbabilityMeasure (peikertSampleMeasure (gridLattice m q) (ξ * α) s_p hs_p) := by
    refine ⟨?_⟩
    have hprob_w := ProbabilityTheory.isProbabilityMeasure_gaussianWeight
      (E := EuclideanSpace ℝ (Fin m)) (ξ * α) hr
    rw [peikertSampleMeasure, Measure.bind_apply MeasurableSet.univ
      (measurable_discreteGaussian_toMeasure (gridLattice m q) s_p hs_p).aemeasurable]
    have hprob_w_univ : ∫⁻ x : EuclideanSpace ℝ (Fin m), ENNReal.ofReal (gaussianWeight (ξ * α) x /
        (ξ * α) ^ m) ∂volume = 1 := by
      simpa [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ] using
        hprob_w.measure_univ
    simp [hprob_w_univ]
  rw [extLWERedKernel_comp_firstErrorlessRealVec s hξ hα hs_p U hU]
  unfold extLWERealSample
  refine (Cslib.ForMathlib.MeasureTheory.tvDist_map_le _ _ (measurable_of_countable _)).trans ?_
  refine (MeasureTheory.tvDist_prod_le _ _ _ _).trans ?_
  rw [tvDist_self, zero_add]
  exact peikert_sample_tvDist_le (gridLattice m q) hr hs_p ht ht2 hε hεhalf hη

end

end Cslib.Crypto.LWE.ExtendedLWE
