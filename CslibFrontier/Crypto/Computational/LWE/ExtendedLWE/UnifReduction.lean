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
    congr 1; push_cast; ring
  have hs2 : (∑ k : Fin (m - 1), (U i ⟨k.val + 1, by omega⟩) • u' k) =
      ((Tu' i : ℝ) : UnitAddCircle) := by
    have hsub (k : Fin (m - 1)) : (U i ⟨k.val + 1, by omega⟩) • u' k =
        (((U i ⟨k.val + 1, by omega⟩ : ℝ) * liftCircle (u' k) : ℝ) : UnitAddCircle) := by
      conv_lhs => rw [← coe_liftCircle (u' k)]
      rw [← QuotientAddGroup.mk_zsmul]; congr 1; simp [zsmul_eq_mul]
    simp_rw [hsub, ← QuotientAddGroup.mk_sum]; congr 1
  have hs3 : (∑ k : Fin (m - 1), (U i ⟨k.val + 1, by omega⟩) • ((g' k : ℝ) : UnitAddCircle)) =
      (((castRealMat (dropFirstCol U) *ᵥ g') i : ℝ) : UnitAddCircle) := by
    simp_rw [← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_sum, zsmul_eq_mul]; congr 1
  calc ((extLWERedBtilde U x_fe f) i : UnitAddCircle)
      = (∑ j, (U i j) • b' j) + (f i : UnitAddCircle) := coe_liftCircle _
    _ = ((w0 i + Tu' i + x i : ℝ) : UnitAddCircle) := by
          rw [hsplit, hs1, hs2, hs3, ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add,
            ← QuotientAddGroup.mk_add]; congr 1; simp [x]; ring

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
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  let w0 : EuclideanSpace ℝ (Fin m) :=
    fracVecLin q fun i => U i ⟨0, NeZero.pos m⟩ * (u0.val : ℤ)
  have hw0_mem : w0 ∈ gridLattice m q := (ModulusSwitch.mem_gridLattice_iff w0).mpr ⟨_, rfl⟩
  have hk_exists : ∀ i : Fin m, ∃ k : ℤ,
      (extLWERedBtilde U x_fe f) i - (w0 i + Tu' i + x i) = k := by
    intro i
    have h0 : (((extLWERedBtilde U x_fe f) i - (w0 i + Tu' i + x i) : ℝ) : UnitAddCircle) = 0 := by
      rw [QuotientAddGroup.mk_sub, extLWERedBtilde_unif_eq q U a' u0 u' g' f i, sub_self]
    rw [QuotientAddGroup.eq_zero_iff] at h0
    rcases h0 with ⟨k, hk⟩; exact ⟨k, by simpa using hk.symm⟩
  choose k hk using hk_exists
  let v_vec : EuclideanSpace ℝ (Fin m) := w0 + fracVecLin q (fun i => q * k i)
  have hv_mem : v_vec ∈ gridLattice m q :=
    add_mem hw0_mem ((ModulusSwitch.mem_gridLattice_iff _).mpr ⟨fun i => q * k i, rfl⟩)
  refine ⟨⟨v_vec, hv_mem⟩, ?_, ?_⟩
  · ext i
    have hqi : (fracVecLin q (fun j => q * k j)) i = (k i : ℝ) := by
      simp [fracVecLin, toVecℤ, inv_mul_cancel_left₀ hq]
    have hki := hk i; simp [v_vec, hqi]; linarith
  · intro y
    have hbt_eq (i : Fin m) : (extLWERedBtilde U x_fe f) i = (Tu' + x) i + v_vec i := by
      have hqi : (fracVecLin q (fun j => q * k j)) i = (k i : ℝ) := by
        simp [fracVecLin, toVecℤ, inv_mul_cancel_left₀ hq]
      have hki := hk i; simp [v_vec, hqi]; linarith
    refine Prod.ext ?_ ?_
    · ext i
      · rfl
      · dsimp only [extLWERedOut]
        rw [Submodule.coe_add, gridMod_add_of_mem q y.property hv_mem]
        have hmod_v : gridMod q v_vec i = (U i ⟨0, NeZero.pos m⟩ : ZMod q) * u0 := by
          have hve : v_vec =
              fracVecLin q fun i => U i ⟨0, NeZero.pos m⟩ * (u0.val : ℤ) + q * k i := by
            ext j
            simp only [v_vec, w0, fracVecLin, LinearMap.coe_mk, AddHom.coe_mk,
              PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toVecℤ,
              Int.cast_add, Int.cast_mul, mul_add]
          rw [hve, gridMod_fracVecLin]; simp
        rw [Pi.add_apply, hmod_v, add_comm]
    · dsimp only [extLWERedOut]
      have hU_orth := hU.right.left
      have hsum_orth (v : Fin (m - 1) → ℝ) :
          ∑ i : Fin m, ((castRealMat (dropFirstCol U) *ᵥ v) i) * (z i : ℝ) = 0 := by
        simp_rw [Matrix.mulVec, dotProduct, castRealMat, Matrix.map_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hj := congrArg (Int.cast (R := ℝ)) (hU_orth j); push_cast at hj
        calc ∑ i : Fin m, ((dropFirstCol U i j : ℤ) : ℝ) * v j * (z i : ℝ)
            = (∑ i : Fin m, (z i : ℝ) * ((dropFirstCol U i j : ℤ) : ℝ)) * v j := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
          _ = 0 * v j := by rw [hj]
          _ = 0 := zero_mul _
      have hy_eq : ∀ i, (q : ℝ) * y.val i = (gridCoord q y.val i : ℝ) := fun i => by
        conv_lhs => rw [← fracVecLin_gridCoord_of_mem q y.property]
        simp [fracVecLin, toVecℤ, mul_inv_cancel_left₀ hq]
      have hsum_eq : (q : ℝ) * ∑ i : Fin m,
          ((y + ⟨v_vec, hv_mem⟩).val i - (extLWERedBtilde U x_fe f) i + f i) * (z i : ℝ) =
          ((extHint q z y.val : ℤ) : ℝ) := by
        have hpt (i : Fin m) :
            ((y + ⟨v_vec, hv_mem⟩).val i - (extLWERedBtilde U x_fe f) i + f i) =
              y.val i - (castRealMat (dropFirstCol U) *ᵥ (u'_lift + g')) i := by
          rw [Submodule.coe_add, PiLp.add_apply, hbt_eq i]
          simp [Tu', x, Matrix.mulVec_add]; ring
        simp_rw [hpt, sub_mul, Finset.sum_sub_distrib, hsum_orth, sub_zero, Finset.mul_sum]
        push_cast [extHint]
        refine Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, hy_eq i]
      rw [hsum_eq, round_intCast]

private lemma map_haar_add_pi_eq_haar {d : ℕ}
    (ν : Measure (Fin d → ℝ)) [IsProbabilityMeasure ν] :
    ((Measure.pi fun _ : Fin d => (volume : Measure UnitAddCircle)).prod ν).map
        (fun p : (Fin d → UnitAddCircle) × (Fin d → ℝ) =>
          fun j => p.fst j + ((p.snd j : ℝ) : UnitAddCircle)) =
      Measure.pi fun _ : Fin d => (volume : Measure UnitAddCircle) := by
  let μ_h := Measure.pi fun _ : Fin d => (volume : Measure UnitAddCircle)
  let f : (Fin d → UnitAddCircle) × (Fin d → ℝ) → Fin d → UnitAddCircle :=
    fun p j => p.fst j + ((p.snd j : ℝ) : UnitAddCircle)
  have hf : Measurable f := measurable_pi_iff.mpr fun j =>
    ((measurable_pi_apply j).comp measurable_fst).add
      (QuotientAddGroup.continuous_mk.measurable.comp ((measurable_pi_apply j).comp measurable_snd))
  ext S hS
  rw [Measure.map_apply hf hS, Measure.prod_apply_symm (hf hS)]
  have hslice (g' : Fin d → ℝ) :
      μ_h ((fun u' j => u' j + ((g' j : ℝ) : UnitAddCircle)) ⁻¹' S) = μ_h S := by
    let T : (Fin d → UnitAddCircle) → Fin d → UnitAddCircle :=
      fun u' j => u' j + ((g' j : ℝ) : UnitAddCircle)
    have hpi : Measure.map T μ_h = μ_h := by
      change Measure.map (fun u' j => u' j + ((g' j : ℝ) : UnitAddCircle))
        (Measure.pi fun _ => (volume : Measure UnitAddCircle)) = _
      rw [Measure.pi_map_pi (ι := Fin d) (μ := fun _ => (volume : Measure UnitAddCircle))
          (f := fun j x => x + ((g' j : ℝ) : UnitAddCircle))
          (fun _ => (continuous_add_const _).measurable.aemeasurable)]
      congr 1; funext j
      exact (measurePreserving_add_right (volume : Measure UnitAddCircle) _).map_eq
    have hmT : Measurable T := measurable_pi_iff.mpr fun j =>
      (continuous_add_const _).measurable.comp (measurable_pi_apply j)
    change μ_h (T ⁻¹' S) = μ_h S
    rw [← Measure.map_apply hmT hS]
    exact congrArg (· S) hpi
  dsimp only [μ_h] at hslice
  have hpre_eq (g' : Fin d → ℝ) :
      (fun x : Fin d → UnitAddCircle => (x, g')) ⁻¹' (f ⁻¹' S) =
        (fun u' j => u' j + ((g' j : ℝ) : UnitAddCircle)) ⁻¹' S := rfl
  simp_rw [hpre_eq, hslice]
  simp

private lemma measurable_unif_red_kernel {n m q : ℕ} [NeZero q] [NeZero m]
    (z : Fin m → ℤ) {s_p : ℝ} (U : Matrix (Fin m) (Fin m) ℤ) (hs_p : 0 < s_p) :
    Measurable fun p : (Fin m → Fin n → ZMod q) × (ZMod q × ((Fin (m - 1) → ℝ) ×
        EuclideanSpace ℝ (Fin m))) =>
      ((ZLattice.discreteGaussian (gridLattice m q) s_p hs_p
        (WithLp.toLp 2 ((castRealMat (dropFirstCol U)) *ᵥ p.snd.snd.fst) +
          p.snd.snd.snd)).toMeasure).map
        fun y =>
          (fun i => (p.fst i, (U i ⟨0, NeZero.pos m⟩ : ZMod q) * p.snd.fst +
            gridMod q y.val i), extHint q z y.val) := by
  classical
  have _ : Countable ↥(gridLattice m q) :=
    TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have heq : (fun p : (Fin m → Fin n → ZMod q) × (ZMod q × ((Fin (m - 1) → ℝ) ×
      EuclideanSpace ℝ (Fin m))) =>
      ((ZLattice.discreteGaussian (gridLattice m q) s_p hs_p
        (WithLp.toLp 2 ((castRealMat (dropFirstCol U)) *ᵥ p.snd.snd.fst) +
          p.snd.snd.snd)).toMeasure).map
        (fun y => (fun i => (p.fst i, (U i ⟨0, NeZero.pos m⟩ : ZMod q) * p.snd.fst +
          gridMod q y.val i), extHint q z y.val)) S) =
      fun p => ⨆ T : Finset ↥(gridLattice m q), ∑ y ∈ T,
        if (fun i => (p.fst i, (U i ⟨0, NeZero.pos m⟩ : ZMod q) * p.snd.fst +
            gridMod q y.val i), extHint q z y.val) ∈ S then
          (ZLattice.discreteGaussian (gridLattice m q) s_p hs_p
            (WithLp.toLp 2 ((castRealMat (dropFirstCol U)) *ᵥ p.snd.snd.fst) +
              p.snd.snd.snd)) y else 0 := by
    ext p
    rw [Measure.map_apply (measurable_of_countable _) hS, ← tsum_eq_iSup_sum,
      PMF.toMeasure_apply _ ((measurable_of_countable _) hS)]
    exact tsum_congr fun y => by simp [Set.indicator_apply, Set.mem_preimage]; rfl
  rw [heq]
  refine Measurable.iSup fun T => Finset.measurable_sum T fun y _ => ?_
  refine Measurable.ite (((measurable_of_countable fun p1 : (Fin m → Fin n → ZMod q) × ZMod q =>
    (fun i => (p1.fst i, (U i ⟨0, NeZero.pos m⟩ : ZMod q) * p1.snd + gridMod q y.val i),
      extHint q z y.val)).comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))) hS) ?_ measurable_const
  have hm_ctr : Measurable fun p : (Fin m → Fin n → ZMod q) × (ZMod q × ((Fin (m - 1) → ℝ) ×
      EuclideanSpace ℝ (Fin m))) =>
      WithLp.toLp 2 ((castRealMat (dropFirstCol U)) *ᵥ p.snd.snd.fst) + p.snd.snd.snd :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).measurable.comp
      ((continuous_mulVec_const (castRealMat (dropFirstCol U))).measurable.comp
        (measurable_fst.comp (measurable_snd.comp measurable_snd)))).add
      (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hd := (Measure.measurable_coe (measurableSet_singleton y)).comp
    ((measurable_discreteGaussian_toMeasure (gridLattice m q) s_p hs_p).comp hm_ctr)
  have hpt : (fun p : (Fin m → Fin n → ZMod q) × (ZMod q × ((Fin (m - 1) → ℝ) ×
      EuclideanSpace ℝ (Fin m))) =>
      (ZLattice.discreteGaussian (gridLattice m q) s_p hs_p
        (WithLp.toLp 2 ((castRealMat (dropFirstCol U)) *ᵥ p.snd.snd.fst) +
          p.snd.snd.snd)).toMeasure {y}) =
      fun p =>
        (ZLattice.discreteGaussian (gridLattice m q) s_p hs_p
          (WithLp.toLp 2 ((castRealMat (dropFirstCol U)) *ᵥ p.snd.snd.fst) +
            p.snd.snd.snd)) y :=
    funext fun _ => PMF.toMeasure_apply_singleton _ y (measurableSet_singleton y)
  simpa only [Function.comp_def, hpt] using hd

private lemma extLWERedKernel_comp_firstErrorlessUnifVec {n m q : ℕ} [NeZero q] [NeZero m]
    {z : Fin m → ℤ} {ξ α s_p : ℝ} (hξ : 0 < ξ) (hα : 0 < α) (hs_p : 0 < s_p)
    (U : Matrix (Fin m) (Fin m) ℤ) (hU : IsQualityBasis z ξ U) :
    (extLWERedKernel q z (ξ := ξ) (α := α) U hs_p) ∘ₘ (firstErrorlessUnifVec n m q) =
      (((Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure).prod
        ((Cslib.Probability.PMF.uniformOfFintype (ZMod q)).toMeasure.prod
          ((Measure.pi fun _ : Fin (m - 1) => volume.restrict (Set.Ioc (0 : ℝ) 1)).prod
            (volume.withDensity fun x : EuclideanSpace ℝ (Fin m) =>
              ENNReal.ofReal (gaussianWeight (ξ * α) x /
                (ξ * α) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m))))))).bind
        fun p =>
          ((ZLattice.discreteGaussian (gridLattice m q) s_p hs_p
              (WithLp.toLp 2 ((castRealMat (dropFirstCol U)) *ᵥ p.snd.snd.fst) +
                p.snd.snd.snd)).toMeasure).map
            fun y =>
              (fun i => (p.fst i, (U i ⟨0, NeZero.pos m⟩ : ZMod q) * p.snd.fst +
                gridMod q y.val i), extHint q z y.val) := by
  let μ_a := (Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure
  let μ_u0 := (Cslib.Probability.PMF.uniformOfFintype (ZMod q)).toMeasure
  let μ_h := Measure.pi fun _ : Fin (m - 1) => (volume : Measure UnitAddCircle)
  let μ_ioc := Measure.pi fun _ : Fin (m - 1) => volume.restrict (Set.Ioc (0 : ℝ) 1)
  let μ_g := Measure.pi fun _ : Fin (m - 1) => gaussianReal 0 (α ^ 2 / (2 * Real.pi)).toNNReal
  let ν_f := gaussianVec (sigmaF ξ α U)
  have _ : IsProbabilityMeasure ν_f :=
    ProbabilityTheory.isProbabilityMeasure_gaussianVec (sigmaF ξ α U)
  have _ : IsProbabilityMeasure μ_ioc := by
    have _ := isProbabilityMeasure_restrict_Ioc_zero_one; infer_instance
  have hre : firstErrorlessUnifVec n m q =
      (μ_a.prod (μ_u0.prod (μ_h.prod μ_g))).map
        (fun p j => (p.fst j, if hj : j.val = 0 then zmodToCircle q p.snd.fst
          else p.snd.snd.fst ⟨j.val - 1, by omega⟩ +
            ((p.snd.snd.snd ⟨j.val - 1, by omega⟩ : ℝ) : UnitAddCircle))) := by
    have _ : IsProbabilityMeasure (μ_h.prod μ_g) := inferInstance
    have _ : IsProbabilityMeasure μ_u0 :=
      inferInstanceAs
        (IsProbabilityMeasure (Cslib.Probability.PMF.uniformOfFintype (ZMod q)).toMeasure)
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
  have hmap_u' : Measure.map Ψ_u' μ_h = μ_ioc := by
    change Measure.map (fun u' j => liftCircle (u' j))
      (Measure.pi fun _ => (volume : Measure UnitAddCircle)) = _
    rw [Measure.pi_map_pi (fun _ => liftCircle_measurable.aemeasurable), liftCircle_map_volume]
  have hmap_x := gaussianVec_ellipsoid_add_eq_gaussianWeight (castRealMat (dropFirstCol U))
    hξ hα hU.right.right
  have hm_K := measurable_unif_red_kernel (n := n) (q := q) z U hs_p
  have hmap_mid : (μ_a.prod (μ_u0.prod (μ_h.prod (μ_g.prod ν_f)))).map
      (fun p => (Ψ_a p.fst, (p.snd.fst, (Ψ_u' p.snd.snd.fst, Ψ_x p.snd.snd.snd)))) =
      μ_a.prod (μ_u0.prod (μ_ioc.prod
        (volume.withDensity fun x : EuclideanSpace ℝ (Fin m) =>
          ENNReal.ofReal (gaussianWeight (ξ * α) x /
            (ξ * α) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))))) := by
    have h4 : (μ_h.prod (μ_g.prod ν_f)).map (Prod.map Ψ_u' Ψ_x) =
        μ_ioc.prod (volume.withDensity fun x : EuclideanSpace ℝ (Fin m) =>
          ENNReal.ofReal (gaussianWeight (ξ * α) x /
            (ξ * α) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))) := by
      rw [← Measure.map_prod_map _ _ hm_u' (by fun_prop), hmap_u']
      dsimp only [Ψ_x, μ_g, ν_f, sigmaF]
      rw [hmap_x]
    have _ : IsProbabilityMeasure (μ_h.prod (μ_g.prod ν_f)) := inferInstance
    have h3 : (μ_u0.prod (μ_h.prod (μ_g.prod ν_f))).map (Prod.map id (Prod.map Ψ_u' Ψ_x)) =
        μ_u0.prod (μ_ioc.prod (volume.withDensity fun x : EuclideanSpace ℝ (Fin m) =>
          ENNReal.ofReal (gaussianWeight (ξ * α) x /
            (ξ * α) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m))))) := by
      rw [← prod_map_right μ_u0 (μ_h.prod (μ_g.prod ν_f)) (hm_u'.prodMap (by fun_prop)), h4]
    have hm_a : Measure.map Ψ_a μ_a = μ_a := by
      dsimp only [Ψ_a, μ_a]; exact map_zmodMat_uniform (n := n) q U hU.left
    have _ : IsProbabilityMeasure (μ_u0.prod (μ_h.prod (μ_g.prod ν_f))) := inferInstance
    rw [← h3]
    nth_rw 2 [← hm_a]
    rw [Measure.map_prod_map _ _ (measurable_of_countable _)
      (measurable_id.prodMap (hm_u'.prodMap (by fun_prop)))]
    rfl
  have hassoc_inner_symm : (μ_u0.prod (μ_h.prod (μ_g.prod ν_f))).map
      (fun p : ZMod q × ((Fin (m - 1) → UnitAddCircle) × ((Fin (m - 1) → ℝ) × (Fin m → ℝ))) =>
        ((p.fst, (p.snd.fst, p.snd.snd.fst)), p.snd.snd.snd)) =
      (μ_u0.prod (μ_h.prod μ_g)).prod ν_f := by
    have _ : IsProbabilityMeasure ((μ_h.prod μ_g).prod ν_f) := inferInstance
    have _ : IsProbabilityMeasure (μ_h.prod (μ_g.prod ν_f)) := inferInstance
    symm
    rw [← map_prod_assoc_symm μ_u0 (μ_h.prod μ_g) ν_f,
      ← map_prod_assoc_symm μ_h μ_g ν_f,
      prod_map_right μ_u0 (μ_h.prod (μ_g.prod ν_f)) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have _ : IsProbabilityMeasure (μ_u0.prod (μ_h.prod (μ_g.prod ν_f))) := inferInstance
  have _ : IsProbabilityMeasure ((μ_u0.prod (μ_h.prod μ_g)).prod ν_f) := inferInstance
  rw [extLWERedKernel_bind_eq, hre,
    prod_map_left (μ_a.prod (μ_u0.prod (μ_h.prod μ_g))) ν_f (by fun_prop),
    ← map_prod_assoc_symm μ_a (μ_u0.prod (μ_h.prod μ_g)) ν_f,
    ← hassoc_inner_symm,
    prod_map_right μ_a (μ_u0.prod (μ_h.prod (μ_g.prod ν_f))) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.bind_map (by fun_prop) (measurable_extLWERedStep q z U hs_p).aemeasurable,
    ← hmap_mid, Measure.bind_map (by fun_prop) hm_K.aemeasurable]
  congr 1; funext ⟨a', ⟨u0, ⟨u', ⟨g', f⟩⟩⟩⟩
  obtain ⟨v_0, hbt, hout⟩ := extLWERedOut_shift_unif q hU a' u0 u' g' f
  dsimp only [Function.comp_apply, Prod.map_apply, id_eq, extLWERedStep, Ψ_a, Ψ_u', Ψ_x]
  rw [hbt, ← ZLattice.map_add_discreteGaussian (gridLattice m q) s_p hs_p _ v_0,
    ← PMF.toMeasure_map _ _ (measurable_of_countable _),
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  congr 1; funext y; exact hout y

private noncomputable def latticeUCoordsEquiv {m : ℕ} (q : ℕ) [NeZero q] [NeZero m]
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

private lemma extLWEUnifSample_singleton_eq {n m q : ℕ} [NeZero q] [NeZero m]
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

private lemma unif_fiber_indicator_sum {m q : ℕ} [NeZero q] [NeZero m]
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
    have hmod := (latticeUCoordsEquiv_hint_and_mod q hU y0 y').2
    have hUcol : (fun i => (U i ⟨0, NeZero.pos m⟩ : ZMod q) * u0) =
        (zmodMat q U) *ᵥ finProdTailSplit m (u0, 0) := by
      ext i
      have hs := sum_mul_finProdTailSplit m (fun j => (U i j : ZMod q)) u0 0
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at hs
      simpa [zmodMat, Matrix.mulVec, dotProduct] using hs.symm
    rw [show (fun i => (U i ⟨0, NeZero.pos m⟩ : ZMod q) * u0 + gridMod q (eL (y0, y')).val i) =
        (fun i => (U i ⟨0, NeZero.pos m⟩ : ZMod q) * u0) + gridMod q (eL (y0, y')).val from rfl,
      hmod, hUcol, ← Matrix.mulVec_add]
    have hsum_fin : finProdTailSplit m (u0, 0) +
        finProdTailSplit m ((y0 : ZMod q), fun j => (y' j : ZMod q)) =
        finProdTailSplit m (u0 + (y0 : ZMod q), fun j => (y' j : ZMod q)) := by
      ext j
      by_cases hj : j.val = 0
      · have hj0 : j = 0 := Fin.ext hj; subst hj0; simp [finProdTailSplit]
      · have hj0 : j ≠ 0 := fun h => hj (congrArg Fin.val h)
        simp only [Pi.add_apply, finProdTailSplit, Equiv.coe_fn_mk, hj, ↓reduceDIte,
          Pi.zero_apply, zero_add]
    rw [hsum_fin]
    let heqv := zmodMatEquiv q U hU.left
    have hmul_iff (w : Fin m → ZMod q) :
        (zmodMat q U) *ᵥ w = b_vec ↔ w = (zmodMat q U)⁻¹ *ᵥ b_vec := by
      rw [show (zmodMat q U) *ᵥ w = heqv w from rfl,
        show (zmodMat q U)⁻¹ *ᵥ b_vec = heqv.symm b_vec from rfl]
      exact (Equiv.eq_symm_apply heqv).symm
    rw [hmul_iff, (Equiv.eq_symm_apply (finProdTailSplit m)).symm]
    exact Prod.ext_iff
  rw [← eL.tsum_eq, tsum_prod']
  refine tsum_congr fun y0 => ?_
  have hpair (y' : Fin (m - 1) → ℤ) :
      ((fun i => (U i ⟨0, NeZero.pos m⟩ : ZMod q) * u0 + gridMod q (eL (y0, y')).val i) = b_vec ∧
          extHint q z (eL (y0, y')).val = h) ↔
        (c0 * y0 = h ∧ u0 + (y0 : ZMod q) = v_pair.fst) ∧
          (fun j => (y' j : ZMod q)) = v_pair.snd := by
    rw [hb_iff, (latticeUCoordsEquiv_hint_and_mod q hU y0 y').1]; tauto
  simp_rw [hpair]
  by_cases hy0 : c0 * y0 = h ∧ u0 + (y0 : ZMod q) = v_pair.fst
  · simp only [hy0, true_and, ↓reduceIte]
    let emb : (Fin (m - 1) → ℤ) → (Fin (m - 1) → ℤ) := fun k' j => q * k' j + (v_pair.snd j).val
    have hemb_inj : Function.Injective emb := by
      intro k₁ k₂ hkeq; ext j
      have hj := congrFun hkeq j
      have hq_ne : (q : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (NeZero.ne q)
      exact mul_left_cancel₀ hq_ne (by linarith [hj])
    have hrange (y' : Fin (m - 1) → ℤ) :
        (fun j => (y' j : ZMod q)) = v_pair.snd ↔ y' ∈ Set.range emb := by
      constructor
      · intro hy'
        have hdvd (j : Fin (m - 1)) : (q : ℤ) ∣ (y' j - (v_pair.snd j).val) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
          simp [congrFun hy' j]
        choose k' hk' using hdvd
        exact ⟨k', funext fun j => by linarith [hk' j]⟩
      · rintro ⟨k', rfl⟩; ext j; simp [emb]
    let g_fn : (Fin (m - 1) → ℤ) → ENNReal := fun w =>
      if (fun j => (w j : ZMod q)) = v_pair.snd then
        (ZLattice.discreteGaussian (gridLattice m q) s_p hs_p c_ctr) (eL (y0, w)) else 0
    have hsupp : Function.support g_fn ⊆ Set.range emb := by
      intro y' hy'
      rw [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hy'
      exact (hrange y').mp hy'.1
    change (∑' y' : Fin (m - 1) → ℤ, g_fn y') = _
    rw [← hemb_inj.tsum_eq hsupp]
    refine tsum_congr fun k' => ?_
    simp [g_fn, emb]
  · simp [hy0]

private lemma sum_lintegral_prod_withDensity_collapse {G U' E K I : Type*}
    [AddCommGroup G] [Fintype G] [Countable K]
    [MeasurableSpace U'] [MeasureSpace E]
    (μ : Measure U') (w : E → ENNReal) (hm_w : Measurable w)
    [SFinite (volume.withDensity w)]
    (P : ℤ → Prop) (v0 : G) (f : ℤ → G)
    [d1 : ∀ u0 y0, Decidable (P y0 ∧ u0 + f y0 = v0)] [d2 : DecidablePred P]
    (W : U' × E → I → ENNReal) (idx : ℤ → K → I)
    (hm_W : ∀ y : I, Measurable fun p : U' × E => W p y) :
    (∑ u0 : G, ∫⁻ p : U' × E, ∑' y0 : ℤ,
      @ite ENNReal (P y0 ∧ u0 + f y0 = v0) (d1 u0 y0) (∑' k : K, W p (idx y0 k)) 0
        ∂(μ.prod (volume.withDensity w))) =
      ∑' y0 : ℤ, @ite ENNReal (P y0) (d2 y0) (∫⁻ u' : U', ∑' k : K,
        ∫⁻ x : E, W (u', x) (idx y0 k) * w x ∂volume ∂μ) 0 := by
  have hm_T (y0 : ℤ) (k : K) : Measurable fun p : U' × E => W p (idx y0 k) :=
    hm_W (idx y0 k)
  have hm_u0 (u0 : G) : Measurable fun p : U' × E =>
      ∑' y0 : ℤ, @ite ENNReal (P y0 ∧ u0 + f y0 = v0) (d1 u0 y0)
        (∑' k : K, W p (idx y0 k)) 0 := by
    refine Measurable.tsum fun y0 => ?_
    by_cases hy0 : P y0 ∧ u0 + f y0 = v0
    · simp only [ite_eq_left_of_eq_true _ _ (eq_true hy0)]; exact Measurable.tsum fun k => hm_T y0 k
    · simp only [ite_eq_right_of_eq_false _ _ (eq_false hy0)]; exact measurable_const
  rw [← lintegral_finsetSum _ fun u0 _ => hm_u0 u0]
  have hcollapse (p : U' × E) :
      (∑ u0 : G, ∑' y0 : ℤ,
        @ite ENNReal (P y0 ∧ u0 + f y0 = v0) (d1 u0 y0) (∑' k : K, W p (idx y0 k)) 0) =
        ∑' y0 : ℤ, @ite ENNReal (P y0) (d2 y0) (∑' k : K, W p (idx y0 k)) 0 := by
    have hts : (∑ u0 : G, ∑' y0 : ℤ,
        @ite ENNReal (P y0 ∧ u0 + f y0 = v0) (d1 u0 y0) (∑' k : K, W p (idx y0 k)) 0) =
        ∑' u0 : G, ∑' y0 : ℤ,
          @ite ENNReal (P y0 ∧ u0 + f y0 = v0) (d1 u0 y0) (∑' k : K, W p (idx y0 k)) 0 :=
      (tsum_fintype fun u0 : G => ∑' y0 : ℤ,
        @ite ENNReal (P y0 ∧ u0 + f y0 = v0) (d1 u0 y0) (∑' k : K, W p (idx y0 k)) 0).symm
    rw [hts, tsum_comm]
    refine tsum_congr fun y0 => ?_
    rw [tsum_fintype]
    by_cases hy0 : P y0
    · have hpt : P y0 ∧ (v0 - f y0) + f y0 = v0 := ⟨hy0, sub_add_cancel _ _⟩
      simp only [ite_eq_left_of_eq_true _ _ (eq_true hy0)]
      rw [Finset.sum_eq_single (v0 - f y0)]
      · simp only [ite_eq_left_of_eq_true _ _ (eq_true hpt)]
      · intro u0 _ hne
        have hfalse : ¬ (P y0 ∧ u0 + f y0 = v0) := fun h => hne (eq_sub_of_add_eq h.2)
        simp only [ite_eq_right_of_eq_false _ _ (eq_false hfalse)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hfalse : ∀ u0 : G, ¬ (P y0 ∧ u0 + f y0 = v0) := fun _ h => hy0 h.1
      simp only [ite_eq_right_of_eq_false _ _ (eq_false hy0),
        ite_eq_right_of_eq_false _ _ (eq_false (hfalse _)), Finset.sum_const_zero]
  simp_rw [hcollapse]
  rw [lintegral_tsum fun y0 => by
    by_cases hy0 : P y0
    · simp only [ite_eq_left_of_eq_true _ _ (eq_true hy0)]
      exact (Measurable.tsum fun k => hm_T y0 k).aemeasurable
    · simp only [ite_eq_right_of_eq_false _ _ (eq_false hy0)]; exact aemeasurable_const]
  refine tsum_congr fun y0 => ?_
  by_cases hy0 : P y0
  · simp only [ite_eq_left_of_eq_true _ _ (eq_true hy0)]
    rw [lintegral_prod _ (Measurable.tsum fun k => hm_T y0 k).aemeasurable]
    refine lintegral_congr fun u' => ?_
    have hm_x (k : K) : Measurable fun x : E => W (u', x) (idx y0 k) :=
      (hm_T y0 k).comp (measurable_const.prodMk measurable_id)
    rw [lintegral_tsum fun k => (hm_x k).aemeasurable]
    refine tsum_congr fun k => ?_
    rw [lintegral_withDensity_eq_lintegral_mul volume hm_w (hm_x k)]
    exact lintegral_congr fun x => mul_comm _ _
  · simp only [ite_eq_right_of_eq_false _ _ (eq_false hy0), lintegral_zero]

private lemma extLWERedKernel_unif_slice_eq {n m q : ℕ} [NeZero q] [NeZero m]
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
    (∫⁻ p, ((ZLattice.discreteGaussian (gridLattice m q) s_p hs_p
      (WithLp.toLp 2 ((castRealMat (dropFirstCol U)) *ᵥ p.snd.fst) + p.snd.snd)).toMeasure.map
        fun y => (fun i => (a i, (U i ⟨0, NeZero.pos m⟩ : ZMod q) * p.fst +
          gridMod q y.val i), extHint q z y.val)) {ω} ∂(μ_u0.prod (μ_ioc.prod ν_x))) =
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
  have _ : Countable ↥(gridLattice m q) :=
    TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  have _ : IsProbabilityMeasure μ_ioc := by
    have _ := isProbabilityMeasure_restrict_Ioc_zero_one; infer_instance
  have _ : IsProbabilityMeasure ν_x :=
    ProbabilityTheory.isProbabilityMeasure_gaussianWeight (ξ * α) (mul_pos hξ hα)
  let v0 := ((finProdTailSplit m).symm ((zmodMat q U)⁻¹ *ᵥ b_vec)).fst
  by_cases ha : a = a_vec
  · simp only [ha, ↓reduceIte]
    have hm_sub : Measurable fun p : ZMod q × ((Fin (m - 1) → ℝ) ×
        EuclideanSpace ℝ (Fin m)) =>
        ((ZLattice.discreteGaussian (gridLattice m q) s_p hs_p
          (WithLp.toLp 2 ((castRealMat (dropFirstCol U)) *ᵥ p.snd.fst) + p.snd.snd)).toMeasure.map
            fun y => (fun i => (a_vec i, (U i ⟨0, NeZero.pos m⟩ : ZMod q) * p.fst +
              gridMod q y.val i), extHint q z y.val)) {ω} :=
      (Measure.measurable_coe (measurableSet_singleton ω)).comp
        ((measurable_unif_red_kernel (n := n) (q := q) z U hs_p).comp
          (measurable_const.prodMk measurable_id))
    rw [lintegral_prod _ hm_sub.aemeasurable, lintegral_fintype]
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
      have hmu0 : μ_u0 {u0} = (q : ENNReal)⁻¹ := by
        simp [μ_u0, Cslib.Probability.PMF.uniformOfFintype_apply, ZMod.card]
      rw [hmu0, mul_comm]; congr 1; refine lintegral_congr fun p => ?_
      rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton ω),
        PMF.toMeasure_apply _ ((measurable_of_countable fun y : ↥(gridLattice m q) =>
          (fun i => (a_vec i, (U i ⟨0, NeZero.pos m⟩ : ZMod q) * u0 + gridMod q y.val i),
            extHint q z y.val)) (measurableSet_singleton ω))]
      have hsum_y : (∑' y : ↥(gridLattice m q), (((fun y : ↥(gridLattice m q) =>
          (fun i => (a_vec i, (U i ⟨0, NeZero.pos m⟩ : ZMod q) * u0 + gridMod q y.val i),
            extHint q z y.val)) ⁻¹' {ω}).indicator
          (ZLattice.discreteGaussian (gridLattice m q) s_p hs_p
            (WithLp.toLp 2 ((castRealMat (dropFirstCol U)) *ᵥ p.fst) + p.snd))) y) =
          ∑' y : ↥(gridLattice m q),
            if (fun i => (U i ⟨0, NeZero.pos m⟩ : ZMod q) * u0 + gridMod q y.val i) =
              b_vec ∧ extHint q z y.val = ω.snd then
            (ZLattice.discreteGaussian (gridLattice m q) s_p hs_p
              (WithLp.toLp 2 ((castRealMat (dropFirstCol U)) *ᵥ p.fst) + p.snd)) y else 0 := by
        refine tsum_congr fun y => ?_
        simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, Prod.ext_iff,
          funext_iff, a_vec, b_vec, true_and]
      rw [hsum_y]
      exact unif_fiber_indicator_sum hs_p U hU u0 b_vec ω.snd _
    refine Eq.trans (Finset.sum_congr rfl fun u0 _ => hterm_u0 u0) ?_
    rw [← Finset.mul_sum]; congr 1
    have hm_ctr : Measurable fun p : (Fin (m - 1) → ℝ) × EuclideanSpace ℝ (Fin m) =>
        WithLp.toLp 2 ((castRealMat (dropFirstCol U)) *ᵥ p.fst) + p.snd :=
      ((PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).measurable.comp
        ((continuous_mulVec_const (castRealMat (dropFirstCol U))).measurable.comp
          measurable_fst)).add measurable_snd
    have hm_pt (y : ↥(gridLattice m q)) :
        Measurable fun p : (Fin (m - 1) → ℝ) × EuclideanSpace ℝ (Fin m) =>
          (ZLattice.discreteGaussian (gridLattice m q) s_p hs_p
            (WithLp.toLp 2 ((castRealMat (dropFirstCol U)) *ᵥ p.fst) + p.snd)) y := by
      have hd := (Measure.measurable_coe (measurableSet_singleton y)).comp
        ((measurable_discreteGaussian_toMeasure (gridLattice m q) s_p hs_p).comp hm_ctr)
      dsimp only [Function.comp_def] at hd
      simp only [PMF.toMeasure_apply_singleton _ y (measurableSet_singleton y)] at hd
      exact hd
    let w : EuclideanSpace ℝ (Fin m) → ENNReal := fun x =>
      ENNReal.ofReal (gaussianWeight (ξ * α) x /
        (ξ * α) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))
    have hm_w : Measurable w :=
      ENNReal.measurable_ofReal.comp
        ((ProbabilityTheory.continuous_gaussianWeight _).measurable.div_const _)
    dsimp only [ν_x]
    have _ : SFinite (volume.withDensity w) := by change SFinite ν_x; infer_instance
    have hcoll := sum_lintegral_prod_withDensity_collapse μ_ioc w hm_w
      (fun y0 => c0 * y0 = ω.snd) v0 (Int.cast (R := ZMod q))
      (fun p y => (ZLattice.discreteGaussian (gridLattice m q) s_p hs_p
        (WithLp.toLp 2 ((castRealMat (dropFirstCol U)) *ᵥ p.fst) + p.snd)) y)
      (fun y0 (k' : Fin (m - 1) → ℤ) => eL (y0, fun j => q * k' j + (v' j).val))
      hm_pt
    convert hcoll using 1
  · simp only [ha, ↓reduceIte]
    have h0 (u0 : ZMod q) (c : EuclideanSpace ℝ (Fin m)) :
        ((ZLattice.discreteGaussian (gridLattice m q) s_p hs_p c).toMeasure.map fun y =>
          (fun i => (a i, (U i ⟨0, NeZero.pos m⟩ : ZMod q) * u0 + gridMod q y.val i),
            extHint q z y.val)) {ω} = 0 := by
      rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton ω)]
      have hpre : ((fun y : ↥(gridLattice m q) =>
          (fun i => (a i, (U i ⟨0, NeZero.pos m⟩ : ZMod q) * u0 + gridMod q y.val i),
            extHint q z y.val)) ⁻¹' {ω}) = ∅ := by
        ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false]
        intro heq; apply ha; ext i l
        exact congrFun (congrArg Prod.fst (congrFun (congrArg Prod.fst heq) i)) l
      rw [hpre, measure_empty]
    simp only [h0, lintegral_zero]

private lemma extLWERedKernel_unif_singleton_eq {n m q : ℕ} [NeZero q] [NeZero m]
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
  have _ : IsProbabilityMeasure μ_ioc := by
    have _ := isProbabilityMeasure_restrict_Ioc_zero_one; infer_instance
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
  refine Eq.trans (Finset.sum_congr rfl fun a _ =>
    congrArg (· * μ_a {a}) (extLWERedKernel_unif_slice_eq hξ hα hs_p U hU ω a)) ?_
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [mul_comm]

private lemma gridLattice_gaussianMass_zero_ge (m q : ℕ) [NeZero q] {t : ℝ} (ht : 0 < t) :
    t ^ m / ZLattice.covolume (gridLattice m q) volume ≤
      ZLattice.gaussianMass (gridLattice m q) t 0 := by
  let L := gridLattice m q
  have _ : IsZLattice ℝ L := isZLattice_gridLattice (NeZero.pos q)
  have _ := ZLattice.discreteTopology_dualSubmodule L
  have hp := ZLattice.gaussianMass_zero_poisson_eq L t ht
  have hdual : 1 ≤ ZLattice.gaussianMass
      (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin m))) L) (1 / t) 0 := by
    have := ZLattice.gaussianMass_zero_sub_one_nonneg
      (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin m))) L) (1 / t)
      (one_div_pos.mpr ht)
    linarith
  rw [finrank_euclideanSpace_fin] at hp
  calc t ^ m / ZLattice.covolume L volume
      = (t ^ m / ZLattice.covolume L volume) * 1 := (mul_one _).symm
    _ ≤ (t ^ m / ZLattice.covolume L volume) * _ :=
        mul_le_mul_of_nonneg_left hdual
          (div_nonneg (pow_nonneg ht.le m) (ZLattice.covolume_pos L volume).le)
    _ = ZLattice.gaussianMass L t 0 := hp.symm

private lemma unif_red_tiling_eq {m q : ℕ} [NeZero q] [NeZero m]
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
    congr 2; congr 1; ext i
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
    rw [hsum_int]; push_cast
    rw [mul_add, Finset.mul_sum, add_sub_assoc, ← Finset.sum_sub_distrib]
    simp only [castRealMat, Matrix.map_apply, dropFirstCol]
    congr 1; · ring
    · refine Finset.sum_congr rfl fun j _ => ?_; field_simp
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

private lemma unif_red_const_le (m q : ℕ) [NeZero q] [NeZero m] {t ε : ℝ}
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
          rw [hqpow]; simp only [inv_pow]
          field_simp [hq_pos.ne', ht.ne', (by linarith : (1 + ε) ≠ 0)]

private lemma extLWERedKernel_unif_singleton_ge {n m q : ℕ} [NeZero q] [NeZero m]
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
  have ht2 : t ^ 2 = (ξ * α) ^ 2 + s_p ^ 2 := Real.sq_sqrt (by positivity)
  have hr : 0 < ξ * α := mul_pos hξ hα
  let L := gridLattice m q
  have _ : IsZLattice ℝ L := isZLattice_gridLattice (NeZero.pos q)
  let eL := latticeUCoordsEquiv q U hU.left
  let v' := ((finProdTailSplit m).symm ((zmodMat q U)⁻¹ *ᵥ fun i => (ω.fst i).snd)).snd
  let col0 : Fin m → ℝ := fun i => (U i ⟨0, NeZero.pos m⟩ : ℝ)
  let U' := castRealMat (dropFirstCol U)
  have hmass0_ge := gridLattice_gaussianMass_zero_ge m q ht
  have hy0_bd (y0 : ℤ) :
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
    have hstep1 :
        (q : ENNReal)⁻¹ * (ENNReal.ofReal (ZLattice.covolume L volume / (t ^ m * (1 + ε))) *
          ∫⁻ w' : Fin (m - 1) → ℝ, ENNReal.ofReal (gaussianWeight t
            (WithLp.toLp 2 ((y0 / (q : ℝ)) • col0 + U' *ᵥ w'))) ∂volume) ≤
          (q : ENNReal)⁻¹ *
            ∫⁻ u' : Fin (m - 1) → ℝ, ∑' k' : Fin (m - 1) → ℤ,
              ∫⁻ x : EuclideanSpace ℝ (Fin m),
                (ZLattice.discreteGaussian L s_p hs_p
                  (WithLp.toLp 2 (U' *ᵥ u') + x))
                  (eL (y0, fun j => q * k' j + (v' j).val)) *
                  ENNReal.ofReal (gaussianWeight (ξ * α) x /
                    (ξ * α) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) ∂volume
              ∂(Measure.pi fun _ : Fin (m - 1) => volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
      rw [← unif_red_tiling_eq
        (div_nonneg (ZLattice.covolume_pos L volume).le (by positivity)) U hU.left y0 v']
      exact mul_le_mul_of_nonneg_left (lintegral_mono fun u' =>
        tsum_le_tsum fun k' => hpeikert u' k') zero_le
    refine le_trans ?_ hstep1
    have hriem := ellipsoid_riemann_sum_le hξ hα hs_p hε hη_α hU y0
    have hmass_t_pos := ZLattice.gaussianMass_pos L t ht 0
    have hconst_le := unif_red_const_le m q ht hε hεhalf hmass0_ge
    have hsum_disc : (∑' y' : Fin (m - 1) → ℤ, (discreteGaussianGridPMF m q ht) (eL (y0, y'))) =
        ENNReal.ofReal (ZLattice.gaussianMass L t 0)⁻¹ *
          ∑' y' : Fin (m - 1) → ℤ, ENNReal.ofReal (gaussianWeight t (eL (y0, y')).val) := by
      have hterm (y' : Fin (m - 1) → ℤ) :
          (discreteGaussianGridPMF m q ht) (eL (y0, y')) =
            ENNReal.ofReal (ZLattice.gaussianMass L t 0)⁻¹ *
              ENNReal.ofReal (gaussianWeight t (eL (y0, y')).val) := by
        rw [discreteGaussianGridPMF, ZLattice.discreteGaussian_apply, sub_zero,
          ← ENNReal.ofReal_div_of_pos hmass_t_pos, div_eq_inv_mul,
          ENNReal.ofReal_mul (inv_nonneg.mpr hmass_t_pos.le)]
      simp_rw [hterm, ENNReal.tsum_mul_left]
    rw [hsum_disc]
    calc ENNReal.ofReal (1 - 2 * ε) *
          ((q : ENNReal)⁻¹ ^ m * (ENNReal.ofReal (ZLattice.gaussianMass L t 0)⁻¹ *
            ∑' y' : Fin (m - 1) → ℤ, ENNReal.ofReal (gaussianWeight t (eL (y0, y')).val)))
        ≤ ENNReal.ofReal (1 - 2 * ε) *
            ((q : ENNReal)⁻¹ ^ m * (ENNReal.ofReal (ZLattice.gaussianMass L t 0)⁻¹ *
              (ENNReal.ofReal ((1 + ε) * (q : ℝ) ^ (m - 1)) *
                ∫⁻ w' : Fin (m - 1) → ℝ, ENNReal.ofReal (gaussianWeight t
                  (WithLp.toLp 2 ((y0 / (q : ℝ)) • col0 + U' *ᵥ w'))) ∂volume))) := by
            gcongr; exact hriem
      _ = (ENNReal.ofReal (1 - 2 * ε) * (q : ENNReal)⁻¹ ^ m *
            ENNReal.ofReal ((ZLattice.gaussianMass L t 0)⁻¹ * ((1 + ε) * (q : ℝ) ^ (m - 1)))) *
            ∫⁻ w' : Fin (m - 1) → ℝ, ENNReal.ofReal (gaussianWeight t
              (WithLp.toLp 2 ((y0 / (q : ℝ)) • col0 + U' *ᵥ w'))) ∂volume := by
            rw [ENNReal.ofReal_mul (inv_nonneg.mpr hmass_t_pos.le)]; ring
      _ ≤ ((q : ENNReal)⁻¹ * ENNReal.ofReal (ZLattice.covolume L volume / (t ^ m * (1 + ε)))) *
            ∫⁻ w' : Fin (m - 1) → ℝ, ENNReal.ofReal (gaussianWeight t
              (WithLp.toLp 2 ((y0 / (q : ℝ)) • col0 + U' *ᵥ w'))) ∂volume := by
            gcongr
      _ = (q : ENNReal)⁻¹ * (ENNReal.ofReal (ZLattice.covolume L volume / (t ^ m * (1 + ε))) *
            ∫⁻ w' : Fin (m - 1) → ℝ, ENNReal.ofReal (gaussianWeight t
              (WithLp.toLp 2 ((y0 / (q : ℝ)) • col0 + U' *ᵥ w'))) ∂volume) := by ring
  rw [extLWEUnifSample_singleton_eq hU ht ω,
    extLWERedKernel_unif_singleton_eq hξ hα hs_p U hU ω]
  rw [← mul_assoc, mul_comm (ENNReal.ofReal (1 - 2 * ε)), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  dsimp only [eL, v', L] at hy0_bd
  simp only [← ENNReal.tsum_mul_left, mul_ite, mul_zero]
  refine tsum_le_tsum fun y0 => ?_
  by_cases hy0 : (∑ i : Fin m, U i ⟨0, NeZero.pos m⟩ * z i) * y0 = ω.snd
  · simp only [hy0, ↓reduceIte]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    exact hy0_bd y0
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
