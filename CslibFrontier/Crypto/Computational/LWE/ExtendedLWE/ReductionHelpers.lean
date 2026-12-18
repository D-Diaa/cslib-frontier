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

import CslibFrontier.Foundations.MeasureTheory.Measure.TotalVariation.Integral
import CslibFrontier.Foundations.MeasureTheory.Measure.TotalVariation.Map
import CslibFrontier.Foundations.Probability.Gaussian.ShiftBounds
import Mathlib.MeasureTheory.Function.Floor

/-!
# Extended LWE Reduction Helpers (Internal)

Shared lattice-coordinate, ZMod matrix, measure-product, and kernel helpers used by the real and
uniform `extLWE` reductions.
-/

open scoped Matrix Matrix.Norms.L2Operator BigOperators
open ProbabilityTheory MeasureTheory
open Cslib.Crypto.LWE.ModulusSwitch
open Cslib.Crypto.SIS.MR07

namespace Cslib.Crypto.LWE.ExtendedLWE

public section
instance countable_gridLattice (m q : ℕ) : Countable (gridLattice m q) :=
  TopologicalSpace.separableSpace_iff_countable.mp inferInstance

/-! ## Section 2: Unimodular Basis, Grid Lattice, and Measure Product Helpers -/

/-- Canonical representative of a `UnitAddCircle` element in `(0, 1]`. -/
@[expose] noncomputable def liftCircle : UnitAddCircle → ℝ :=
  fun c => (AddCircle.measurableEquivIoc 1 0 c : ℝ)

lemma liftCircle_measurable : Measurable liftCircle :=
  measurable_subtypeVal.comp (AddCircle.measurableEquivIoc 1 0).measurable

lemma coe_liftCircle (c : UnitAddCircle) : ((liftCircle c : ℝ) : UnitAddCircle) = c :=
  AddCircle.coe_equivIoc

lemma liftCircle_map_volume :
    Measure.map liftCircle (volume : Measure UnitAddCircle) =
      volume.restrict (Set.Ioc (0 : ℝ) 1) := by
  have he : Measure.map (AddCircle.measurableEquivIoc (1 : ℝ) 0)
      (volume : Measure UnitAddCircle) = Measure.comap Subtype.val volume :=
    (AddCircle.measurePreserving_equivIoc (1 : ℝ) (a := 0)).map_eq
  have hcomp : liftCircle = Subtype.val ∘ ⇑(AddCircle.measurableEquivIoc (1 : ℝ) 0) := rfl
  rw [hcomp, ← Measure.map_map measurable_subtypeVal
      (AddCircle.measurableEquivIoc 1 0).measurable,
    he, (MeasurableEmbedding.subtypeVal measurableSet_Ioc).map_comap volume,
    Subtype.range_coe, zero_add]

lemma isProbabilityMeasure_restrict_Ioc_zero_one :
    IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc, sub_zero,
    ENNReal.ofReal_one]

lemma gridCoord_fracVecLin {m : ℕ} (q : ℕ) [NeZero q] (u : Fin m → ℤ) :
    gridCoord q (fracVecLin q u) = u := by
  ext i
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  change ⌊(q : ℝ) * ((q : ℝ)⁻¹ * (u i : ℝ))⌋ = u i
  rw [← mul_assoc, mul_inv_cancel₀ hq, one_mul, Int.floor_intCast]

lemma fracVecLin_gridCoord_of_mem {m : ℕ} (q : ℕ) [NeZero q]
    {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ gridLattice m q) :
    fracVecLin q (gridCoord q y) = y := by
  obtain ⟨u, rfl⟩ := (ModulusSwitch.mem_gridLattice_iff y).mp hy
  rw [gridCoord_fracVecLin]

lemma extHint_fracVecLin {m : ℕ} (q : ℕ) [NeZero q] (z u : Fin m → ℤ) :
    extHint q z (fracVecLin q u) = ∑ i : Fin m, u i * z i := by
  simp [extHint, gridCoord_fracVecLin]

lemma gridMod_add_of_mem {m : ℕ} (q : ℕ) [NeZero q] {y v : EuclideanSpace ℝ (Fin m)}
    (hy : y ∈ gridLattice m q) (hv : v ∈ gridLattice m q) :
    gridMod q (y + v) = gridMod q y + gridMod q v := by
  obtain ⟨u, rfl⟩ := (ModulusSwitch.mem_gridLattice_iff y).mp hy
  obtain ⟨w, rfl⟩ := (ModulusSwitch.mem_gridLattice_iff v).mp hv
  rw [← map_add (fracVecLin q), gridMod_fracVecLin, gridMod_fracVecLin, gridMod_fracVecLin]
  ext i; simp [Pi.add_apply]

lemma covolume_gridLattice_eq (k q : ℕ) [NeZero q] :
    ZLattice.covolume (gridLattice k q) volume = (q : ℝ)⁻¹ ^ k := by
  have hq : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have _ := isZLattice_intLattice (n := k) (B := 1) (by simp)
  have _ := discreteTopology_intLattice (n := k)
  have hcov1 : ZLattice.covolume (intLattice (1 : Matrix (Fin k) (Fin k) ℤ)) volume = 1 := by
    rw [covolume_intLattice (by simp), Matrix.det_one, Int.cast_one, abs_one]
  rw [gridLattice_eq_smul_intLattice q,
    ZLattice.covolume_smul (intLattice (1 : Matrix (Fin k) (Fin k) ℤ))
      (inv_ne_zero hq.ne') volume, hcov1,
    abs_of_pos (inv_pos.mpr hq), mul_one, finrank_euclideanSpace_fin]

/-- Reduction of an integer matrix modulo `q`. -/
@[expose] def zmodMat {m : ℕ} (q : ℕ) (U : Matrix (Fin m) (Fin m) ℤ) :
    Matrix (Fin m) (Fin m) (ZMod q) :=
  U.map Int.cast

private lemma isUnit_det_zmodMat {m : ℕ} (q : ℕ) (U : Matrix (Fin m) (Fin m) ℤ)
    (hU : IsUnit U.det) : IsUnit (zmodMat q U).det := by
  have hdet : (zmodMat q U).det = (Int.castRingHom (ZMod q)) U.det := by
    simpa [zmodMat] using (RingHom.map_det (Int.castRingHom (ZMod q)) U).symm
  rw [hdet]
  exact hU.map (Int.castRingHom (ZMod q))

/-- Linear bijection on `Fin m → ZMod q` induced by a unimodular integer matrix `U`. -/
@[expose] noncomputable def zmodMatEquiv {m : ℕ} (q : ℕ) (U : Matrix (Fin m) (Fin m) ℤ)
    (hU : IsUnit U.det) :
    (Fin m → ZMod q) ≃ (Fin m → ZMod q) :=
  let Uq := zmodMat q U
  let Vq := Uq⁻¹
  { toFun := fun v => Uq *ᵥ v
    invFun := fun v => Vq *ᵥ v
    left_inv := fun v => by
      dsimp only
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Uq (isUnit_det_zmodMat q U hU),
        Matrix.one_mulVec]
    right_inv := fun v => by
      dsimp only
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Uq (isUnit_det_zmodMat q U hU),
        Matrix.one_mulVec] }

private noncomputable def zmodMatVecEquiv {m n : ℕ} (q : ℕ) (U : Matrix (Fin m) (Fin m) ℤ)
    (hU : IsUnit U.det) :
    (Fin m → Fin n → ZMod q) ≃ (Fin m → Fin n → ZMod q) :=
  let Uq := zmodMat q U
  let Vq := Uq⁻¹
  { toFun := fun a i => ∑ j, Uq i j • a j
    invFun := fun a i => ∑ j, Vq i j • a j
    left_inv := fun a => by
      have hV := Matrix.nonsing_inv_mul Uq (isUnit_det_zmodMat q U hU)
      ext i l
      simp only [Vq, Uq, smul_eq_mul, Finset.sum_apply, Pi.smul_apply]
      calc ∑ j, (Vq i j * ∑ k, Uq j k * a k l)
          = ∑ k, (∑ j, Vq i j * Uq j k) * a k l := by
              simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
              exact Finset.sum_comm
        _ = ∑ k, (1 : Matrix (Fin m) (Fin m) (ZMod q)) i k * a k l := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [← Matrix.mul_apply, hV]
        _ = a i l := by simp [Matrix.one_apply]
    right_inv := fun a => by
      have hUinv := Matrix.mul_nonsing_inv Uq (isUnit_det_zmodMat q U hU)
      ext i l
      simp only [Vq, Uq, smul_eq_mul, Finset.sum_apply, Pi.smul_apply]
      calc ∑ j, (Uq i j * ∑ k, Vq j k * a k l)
          = ∑ k, (∑ j, Uq i j * Vq j k) * a k l := by
              simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
              exact Finset.sum_comm
        _ = ∑ k, (1 : Matrix (Fin m) (Fin m) (ZMod q)) i k * a k l := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [← Matrix.mul_apply, hUinv]
        _ = a i l := by simp [Matrix.one_apply] }

lemma map_zmodMat_uniform {m n : ℕ} (q : ℕ) [NeZero q] (U : Matrix (Fin m) (Fin m) ℤ)
    (hU : IsUnit U.det) :
    Measure.map (fun a : Fin m → Fin n → ZMod q => fun i => ∑ j, (U i j : ZMod q) • a j)
        (Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure =
      (Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure := by
  let e := zmodMatVecEquiv (n := n) q U hU
  change Measure.map e _ = _
  rw [PMF.toMeasure_map (⇑e) _ (measurable_of_countable _)]
  congr 1; ext a
  rw [PMF.map_apply, tsum_eq_single (e.symm a)]
  · simp [Cslib.Probability.PMF.uniformOfFintype_apply]
  · intro b hb
    have hne : a ≠ e b := fun h => hb (by rw [h, e.symm_apply_apply])
    simp [hne]

private lemma map_prod_assoc {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ₁ : Measure α) (μ₂ : Measure β) (μ₃ : Measure γ)
    [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μ₃] :
    ((μ₁.prod μ₂).prod μ₃).map (fun p : (α × β) × γ => (p.fst.fst, (p.fst.snd, p.snd))) =
      μ₁.prod (μ₂.prod μ₃) := by
  classical
  let swap : (α × β) × γ → α × (β × γ) := fun p => (p.fst.fst, (p.fst.snd, p.snd))
  have hswap : Measurable swap := by fun_prop
  refine (Measure.prod_eq fun A B hA hB => ?_).symm
  rw [Measure.map_apply hswap (hA.prod hB), Measure.prod_apply (hswap (hA.prod hB))]
  have hs : (fun p : α × β => μ₃ (Prod.mk p ⁻¹' (swap ⁻¹' (A ×ˢ B)))) =
      fun p => if p.fst ∈ A then μ₃ (Prod.mk p.snd ⁻¹' B) else 0 := by
    ext p
    by_cases hp : p.fst ∈ A
    · simp only [hp, ↓reduceIte]; congr 1; ext c; simp [swap, hp]
    · simp only [hp, ↓reduceIte]
      have h0 : Prod.mk p ⁻¹' (swap ⁻¹' (A ×ˢ B)) = ∅ := by ext c; simp [swap, hp]
      rw [h0, measure_empty]
  have hm_slice : Measurable fun p : α × β => μ₃ (Prod.mk p ⁻¹' (swap ⁻¹' (A ×ˢ B))) :=
    measurable_measure_prodMk_left (hswap (hA.prod hB))
  rw [hs] at hm_slice ⊢
  rw [lintegral_prod _ hm_slice.aemeasurable]
  have hin : (fun a : α => ∫⁻ b : β, (if a ∈ A then μ₃ (Prod.mk b ⁻¹' B) else 0) ∂μ₂) =
      Set.indicator A (fun _ => (μ₂.prod μ₃) B) := by
    ext a
    by_cases ha : a ∈ A
    · simp [ha, Measure.prod_apply hB]
    · simp [ha]
  rw [hin, lintegral_indicator hA, setLIntegral_const, mul_comm]

instance instIsProbabilityMeasureVolumeUnitAddCircle :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨by simp [AddCircle.measure_univ]⟩

lemma map_prod_assoc_symm {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ₁ : Measure α) (μ₂ : Measure β) (μ₃ : Measure γ)
    [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μ₃] :
    (μ₁.prod (μ₂.prod μ₃)).map (fun ⟨a, b, c⟩ => ((a, b), c)) =
      (μ₁.prod μ₂).prod μ₃ := by
  rw [← map_prod_assoc μ₁ μ₂ μ₃, Measure.map_map (by fun_prop) (by fun_prop)]
  exact Measure.map_id

private lemma map_prod_swap_mid {α₁ α₂ β₁ β₂ : Type*} [MeasurableSpace α₁] [MeasurableSpace α₂]
    [MeasurableSpace β₁] [MeasurableSpace β₂] (μ₁ : Measure α₁) (μ₂ : Measure α₂)
    (ν₁ : Measure β₁) (ν₂ : Measure β₂) [SigmaFinite μ₁] [SigmaFinite μ₂]
    [SigmaFinite ν₁] [SigmaFinite ν₂] :
    ((μ₁.prod ν₁).prod (μ₂.prod ν₂)).map
        (fun p : (α₁ × β₁) × (α₂ × β₂) => ((p.fst.fst, p.snd.fst), (p.fst.snd, p.snd.snd))) =
      (μ₁.prod μ₂).prod (ν₁.prod ν₂) := by
  let f : (α₁ × β₁) × (α₂ × β₂) → (α₁ × α₂) × (β₁ × β₂) :=
    fun p => ((p.fst.fst, p.snd.fst), (p.fst.snd, p.snd.snd))
  have hf : Measurable f := by fun_prop
  refine (Measure.prod_eq fun A B hA hB => ?_).symm
  rw [Measure.map_apply hf (hA.prod hB), Measure.prod_apply (hf (hA.prod hB))]
  have h1 : ∀ x : α₁ × β₁, (μ₂.prod ν₂) (Prod.mk x ⁻¹' (f ⁻¹' (A ×ˢ B))) =
      μ₂ (Prod.mk x.fst ⁻¹' A) * ν₂ (Prod.mk x.snd ⁻¹' B) := by
    intro x
    have hpre : Prod.mk x ⁻¹' (f ⁻¹' (A ×ˢ B)) =
        (Prod.mk x.fst ⁻¹' A) ×ˢ (Prod.mk x.snd ⁻¹' B) := by
      ext q; simp [f]
    rw [hpre, Measure.prod_prod]
  simp_rw [h1]
  rw [lintegral_prod_mul (measurable_measure_prodMk_left hA).aemeasurable
    (measurable_measure_prodMk_left hB).aemeasurable,
    ← Measure.prod_apply hA, ← Measure.prod_apply hB]

lemma prod_map_right {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure ν]
    {g : β → γ} (hg : Measurable g) :
    μ.prod (ν.map g) = (μ.prod ν).map (Prod.map id g) := by
  have _ : IsProbabilityMeasure (ν.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  rw [← Measure.map_prod_map μ ν measurable_id hg, Measure.map_id]

lemma prod_map_left {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure ν]
    {f : α → γ} (hf : Measurable f) :
    (μ.map f).prod ν = (μ.prod ν).map (Prod.map f id) := by
  rw [← Measure.map_prod_map μ ν hf measurable_id, Measure.map_id]

lemma lintegral_pi_prod_eq_prod {α : Type*} [MeasurableSpace α] :
    ∀ {d : ℕ} (μ : Fin d → Measure α) [∀ i, SigmaFinite (μ i)]
      (f : Fin d → α → ENNReal), (∀ i, Measurable (f i)) →
      ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ t, f i t ∂μ i
  | 0, _, _, _, _ => by simp
  | d + 1, μ, _, f, hf => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => α) 0
    have hmp := (measurePreserving_piFinSuccAbove μ 0).symm
    let F : (Fin (d + 1) → α) → ENNReal := fun x => ∏ i, f i (x i)
    have hF : Measurable F :=
      Finset.measurable_prod Finset.univ fun i _ => (hf i).comp (measurable_pi_apply i)
    have heq' : ∀ p : α × (Fin d → α),
        F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => α) 0).symm p) =
          f 0 p.fst * ∏ j : Fin d, f j.succ (p.snd j) := by
      intro p
      dsimp only [F]
      rw [Fin.prod_univ_succ]
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.cons_succ]
    change ∫⁻ x, F x ∂Measure.pi μ = _
    rw [← hmp.lintegral_comp hF]
    simp_rw [heq']
    simp only [Fin.succAbove_zero]
    rw [lintegral_prod_mul (f := fun x => f 0 x)
        (g := fun y : Fin d → α => ∏ j : Fin d, f j.succ (y j))
        (hf 0).aemeasurable
        ((Finset.measurable_prod Finset.univ fun j _ =>
          (hf j.succ).comp (measurable_pi_apply j)).aemeasurable),
      lintegral_pi_prod_eq_prod (fun j => μ j.succ) (fun j => f j.succ) (fun j => hf j.succ),
      Fin.prod_univ_succ]

private lemma pi_prod_eq_map_pi_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {d : ℕ} (μ : Fin d → Measure α) (ν : Fin d → Measure β)
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)] :
    Measure.pi (fun i : Fin d => (μ i).prod (ν i)) =
      ((Measure.pi μ).prod (Measure.pi ν)).map (fun p i => (p.fst i, p.snd i)) := by
  let f : (Fin d → α) × (Fin d → β) → Fin d → α × β := fun p i => (p.fst i, p.snd i)
  have hf : Measurable f := by fun_prop
  refine Measure.pi_eq fun S hS => ?_
  rw [Measure.map_apply hf (MeasurableSet.univ_pi hS)]
  have hpre : f ⁻¹' Set.univ.pi S =
      {p : (Fin d → α) × (Fin d → β) | ∀ i, (p.fst i, p.snd i) ∈ S i} := by
    ext p; simp [f]
  have hm_pre : MeasurableSet {p : (Fin d → α) × (Fin d → β) | ∀ i, (p.fst i, p.snd i) ∈ S i} :=
    hpre ▸ hf (MeasurableSet.univ_pi hS)
  rw [hpre, Measure.prod_apply hm_pre]
  have hslice : (fun x : Fin d → α =>
      (Measure.pi ν) (Prod.mk x ⁻¹' {p | ∀ i, (p.fst i, p.snd i) ∈ S i})) =
      fun x => ∏ i, ν i (Prod.mk (x i) ⁻¹' S i) := by
    ext x
    have hset : Prod.mk x ⁻¹' {p : (Fin d → α) × (Fin d → β) | ∀ i, (p.fst i, p.snd i) ∈ S i} =
        Set.univ.pi fun i => Prod.mk (x i) ⁻¹' S i := by
      ext y; simp
    rw [hset, Measure.pi_pi]
  rw [hslice, lintegral_pi_prod_eq_prod _ _ fun i => measurable_measure_prodMk_left (hS i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Measure.prod_apply (hS i)]

/-- Equivalence splitting `Fin m → α` into head (`j = 0`) and tail (`Fin (m - 1)`). -/
@[expose] noncomputable def finProdTailSplit {α : Type*} (m : ℕ) [NeZero m] :
    (α × (Fin (m - 1) → α)) ≃ (Fin m → α) :=
  { toFun := fun p j => if hj : j.val = 0 then p.fst else p.snd ⟨j.val - 1, by omega⟩
    invFun := fun a => (a ⟨0, NeZero.pos m⟩, fun k => a ⟨k.val + 1, by omega⟩)
    left_inv := fun ⟨a0, ar⟩ => by
      ext k
      · rfl
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
          Nat.add_sub_cancel, Fin.eta]
    right_inv := fun a => by
      ext j; have hlt := j.isLt
      by_cases hj : j.val = 0 <;> simp only [hj, ↓reduceDIte]
      · congr 1; exact Fin.ext hj.symm
      · congr 1; exact Fin.ext (by dsimp; omega) }

/-- Sum equivalence splitting `Fin m` into `0` (`Unit`) and `Fin (m - 1)`. -/
@[expose] noncomputable def unitFinPredEquiv (m : ℕ) [NeZero m] : Unit ⊕ Fin (m - 1) ≃ Fin m where
  toFun := Sum.elim (fun _ => ⟨0, NeZero.pos m⟩) (fun k => ⟨k.val + 1, by omega⟩)
  invFun j := if hj : j.val = 0 then Sum.inl () else Sum.inr ⟨j.val - 1, by omega⟩
  left_inv x := by rcases x with _ | k <;> simp
  right_inv j := by
    by_cases hj : j.val = 0 <;> simp only [hj, ↓reduceDIte, Sum.elim_inl, Sum.elim_inr]
    · exact Fin.ext hj.symm
    · exact Fin.ext (by dsimp; omega)

lemma sum_mul_finProdTailSplit {R : Type*} [Semiring R] (m : ℕ) [NeZero m]
    (f : Fin m → R) (x0 : R) (x' : Fin (m - 1) → R) :
    ∑ j : Fin m, f j * finProdTailSplit m (x0, x') j =
      f ⟨0, NeZero.pos m⟩ * x0 + ∑ k : Fin (m - 1), f ⟨k.val + 1, by omega⟩ * x' k := by
  rw [← Equiv.sum_comp (unitFinPredEquiv m), Fintype.sum_sum_type, Finset.univ_unique]
  simp [unitFinPredEquiv, finProdTailSplit]

private lemma map_finProdTailSplit_uniform {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (m : ℕ) [NeZero m] :
    Measure.map (finProdTailSplit (α := α) m)
        ((Cslib.Probability.PMF.uniformOfFintype α).toMeasure.prod
          (Measure.pi fun _ : Fin (m - 1) =>
            (Cslib.Probability.PMF.uniformOfFintype α).toMeasure)) =
      (Cslib.Probability.PMF.uniformOfFintype (Fin m → α)).toMeasure := by
  let e := finProdTailSplit (α := α) m
  let μ0 := (Cslib.Probability.PMF.uniformOfFintype α).toMeasure
  have hprod_pi : μ0.prod (Measure.pi fun _ : Fin (m - 1) => μ0) =
      (Cslib.Probability.PMF.uniformOfFintype (α × (Fin (m - 1) → α))).toMeasure := by
    refine Measure.ext_of_singleton fun ⟨x, y⟩ => ?_
    rw [PMF.toMeasure_apply_singleton _ (x, y) (measurableSet_singleton _),
      ← Set.singleton_prod_singleton, Measure.prod_prod, Measure.pi_singleton,
      PMF.toMeasure_apply_singleton _ x (measurableSet_singleton _)]
    dsimp only [μ0]
    simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Fintype.card_prod, Fintype.card_pi, Nat.cast_mul, Nat.cast_pow,
      ← ENNReal.inv_pow]
    rw [ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _))]
  rw [hprod_pi, PMF.toMeasure_map (⇑e) _ (measurable_of_countable _)]
  congr 1; ext a
  rw [PMF.map_apply, tsum_eq_single (e.symm a)]
  · have hm : 1 ≤ m := NeZero.one_le
    simp [Cslib.Probability.PMF.uniformOfFintype_apply, ← pow_succ', Nat.sub_add_cancel hm]
  · intro b hb
    have hne : a ≠ e b := fun h => hb (by rw [h, e.symm_apply_apply])
    simp [hne]

lemma firstErrorlessRealVec_eq_map {n m q : ℕ} [NeZero q] [NeZero m]
    (s : Fin n → ZMod q) (α : ℝ) :
    firstErrorlessRealVec m q s (torusGaussian α) =
      (((Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure).prod
        (Measure.pi fun _ : Fin (m - 1) =>
          gaussianReal 0 (α ^ 2 / (2 * Real.pi)).toNNReal)).map
        fun p j =>
          (p.fst j, zmodToCircle q (p.fst j ⬝ᵥ s) +
            if hj : j.val = 0 then 0
            else ((p.snd ⟨j.val - 1, by omega⟩ : ℝ) : UnitAddCircle)) := by
  let μ_a0 := (Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod q)).toMeasure
  let μ_a_rest := Measure.pi fun _ : Fin (m - 1) => μ_a0
  let μ_g := Measure.pi fun _ : Fin (m - 1) => gaussianReal 0 (α ^ 2 / (2 * Real.pi)).toNNReal
  have h1 : torusLWELaw q s (torusGaussian α) =
      (μ_a0.prod (gaussianReal 0 (α ^ 2 / (2 * Real.pi)).toNNReal)).map
        (fun p => (p.fst, zmodToCircle q (p.fst ⬝ᵥ s) + (p.snd : UnitAddCircle))) := by
    unfold torusLWELaw torusGaussian
    rw [prod_map_right]
    · rw [Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    · exact QuotientAddGroup.continuous_mk.measurable
  have hpi_torus : (Measure.pi fun _ : Fin (m - 1) => torusLWELaw q s (torusGaussian α)) =
      (μ_a_rest.prod μ_g).map
        (fun p k => (p.fst k, zmodToCircle q (p.fst k ⬝ᵥ s) + (p.snd k : UnitAddCircle))) := by
    rw [show (Measure.pi fun _ : Fin (m - 1) => torusLWELaw q s (torusGaussian α)) =
        Measure.pi fun _ : Fin (m - 1) => (μ_a0.prod
          (gaussianReal 0 (α ^ 2 / (2 * Real.pi)).toNNReal)).map
            (fun p => (p.fst, zmodToCircle q (p.fst ⬝ᵥ s) + (p.snd : UnitAddCircle))) from
        congrArg Measure.pi (funext fun _ => h1),
      ← Measure.pi_map_pi (fun _ => by fun_prop)]
    have hpi2 := pi_prod_eq_map_pi_prod (fun _ : Fin (m - 1) => μ_a0)
      (fun _ => gaussianReal 0 (α ^ 2 / (2 * Real.pi)).toNNReal)
    dsimp only [μ_a_rest, μ_g]
    rw [hpi2, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have h_mid : firstErrorlessReal (m - 1) q s (torusGaussian α) =
      ((μ_a0.prod μ_a_rest).prod μ_g).map
        (fun q_pair => ((q_pair.fst.fst, zmodToCircle q (q_pair.fst.fst ⬝ᵥ s)),
          fun k => (q_pair.fst.snd k, zmodToCircle q (q_pair.fst.snd k ⬝ᵥ s) +
            (q_pair.snd k : UnitAddCircle)))) := by
    have h0_law : torusLWELaw q s (Measure.dirac 0) =
        μ_a0.map (fun a0 => (a0, zmodToCircle q (a0 ⬝ᵥ s))) := by
      rw [torusLWELaw, Measure.prod_dirac, Measure.map_map (by fun_prop) (by fun_prop)]
      exact congrArg (Measure.map · μ_a0) (funext fun a0 => by simp)
    rw [firstErrorlessReal, h0_law, hpi_torus, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      ← map_prod_assoc μ_a0 μ_a_rest μ_g, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [firstErrorlessRealVec, h_mid, Measure.map_map (by fun_prop) (by fun_prop)]
  symm
  rw [← map_finProdTailSplit_uniform (α := Fin n → ZMod q) m]
  change (Measure.map (fun p j => (p.fst j, zmodToCircle q (p.fst j ⬝ᵥ s) +
      if hj : j.val = 0 then 0 else ((p.snd ⟨j.val - 1, by omega⟩ : ℝ) : UnitAddCircle)))
    (((μ_a0.prod μ_a_rest).map (finProdTailSplit m)).prod μ_g)) = _
  rw [prod_map_left (μ_a0.prod μ_a_rest) μ_g (measurable_of_countable _),
    Measure.map_map (by fun_prop) (by fun_prop)]
  refine congrArg (Measure.map · _) (funext fun p => funext fun j => ?_)
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := Fin.ext hj
    subst hj0
    simp [finProdTailSplit]
  · have hj0 : j ≠ 0 := fun h => hj (congrArg Fin.val h)
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq, finProdTailSplit,
      Equiv.coe_fn_mk, hj, ↓reduceDIte]

lemma firstErrorlessUnifVec_eq_map (n m q : ℕ) [NeZero q] [NeZero m] :
    firstErrorlessUnifVec n m q =
      (((Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure).prod
        ((Cslib.Probability.PMF.uniformOfFintype (ZMod q)).toMeasure.prod
          (Measure.pi fun _ : Fin (m - 1) => (volume : Measure UnitAddCircle)))).map
        fun ⟨a, u0, rest⟩ j =>
          (a j, if hj : j.val = 0 then zmodToCircle q u0
            else rest ⟨j.val - 1, by omega⟩) := by
  let μ_a0 := (Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod q)).toMeasure
  let μ_u0 := (Cslib.Probability.PMF.uniformOfFintype (ZMod q)).toMeasure
  let μ_a_rest := Measure.pi fun _ : Fin (m - 1) => μ_a0
  let μ_haar := Measure.pi fun _ : Fin (m - 1) => (volume : Measure UnitAddCircle)
  have _ : IsProbabilityMeasure μ_u0 :=
    inferInstanceAs
      (IsProbabilityMeasure (Cslib.Probability.PMF.uniformOfFintype (ZMod q)).toMeasure)
  have _ : IsProbabilityMeasure μ_haar :=
    inferInstanceAs
      (IsProbabilityMeasure (Measure.pi fun _ : Fin (m - 1) => (volume : Measure UnitAddCircle)))
  have hpi_unif : (Measure.pi fun _ : Fin (m - 1) => unifTorusMeasure n q) =
      (μ_a_rest.prod μ_haar).map (fun p k => (p.fst k, p.snd k)) := by
    unfold unifTorusMeasure
    exact pi_prod_eq_map_pi_prod (fun _ => μ_a0) (fun _ => (volume : Measure UnitAddCircle))
  have hfirst : firstErrorlessFirstUnif n q =
      (μ_a0.prod μ_u0).map (fun p => (p.fst, zmodToCircle q p.snd)) := by
    unfold firstErrorlessFirstUnif
    rw [prod_map_right μ_a0 μ_u0 (measurable_of_countable _)]
    rfl
  have h_mid : firstErrorlessUnif n (m - 1) q =
      ((μ_a0.prod μ_a_rest).prod (μ_u0.prod μ_haar)).map
        (fun q_pair => ((q_pair.fst.fst, zmodToCircle q q_pair.snd.fst),
          fun k => (q_pair.fst.snd k, q_pair.snd.snd k))) := by
    unfold firstErrorlessUnif
    rw [hfirst, hpi_unif, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      ← map_prod_swap_mid μ_a0 μ_a_rest μ_u0 μ_haar,
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  unfold firstErrorlessUnifVec
  rw [h_mid, Measure.map_map (by fun_prop) (by fun_prop)]
  have hsplit_a : ((μ_a0.prod μ_a_rest).map (finProdTailSplit m)) =
      (Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure :=
    map_finProdTailSplit_uniform (α := Fin n → ZMod q) m
  symm
  rw [← hsplit_a, prod_map_left (μ_a0.prod μ_a_rest) (μ_u0.prod μ_haar)
      (measurable_of_countable _),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; funext p; funext j
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := Fin.ext hj; subst hj0
    simp [finProdTailSplit]
  · have hj0 : j ≠ 0 := fun h => hj (congrArg Fin.val h)
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq, finProdTailSplit,
      Equiv.coe_fn_mk, hj, ↓reduceDIte]

lemma norm_mulVec_dropFirstCol_le {m : ℕ} {z : Fin m → ℤ} {ξ : ℝ}
    (hξ : 0 ≤ ξ) {U : Matrix (Fin m) (Fin m) ℤ} (hU : IsQualityBasis z ξ U)
    (v : Fin (m - 1) → ℝ) :
    ‖WithLp.toLp 2 ((castRealMat (dropFirstCol U)) *ᵥ v)‖ ≤ ξ * ‖WithLp.toLp 2 v‖ := by
  let U' := castRealMat (dropFirstCol U)
  have hpsd := (isQualityBasis_iff_posSemidef z hξ U).mp hU |>.right.right
  let w : Fin m → ℝ := U' *ᵥ v
  have hnonneg := hpsd.dotProduct_mulVec_nonneg w
  have hdot : w ⬝ᵥ (ξ ^ 2 • 1 - U' * U'ᵀ) *ᵥ w =
      ξ ^ 2 * (w ⬝ᵥ w) - (U'ᵀ *ᵥ w) ⬝ᵥ (U'ᵀ *ᵥ w) := by
    have hsub2 : w ⬝ᵥ (U' * U'ᵀ) *ᵥ w = (U'ᵀ *ᵥ w) ⬝ᵥ (U'ᵀ *ᵥ w) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec w, ← Matrix.mulVec_transpose]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, hsub2]
  rw [star_trivial, hdot, sub_nonneg] at hnonneg
  have hUtw : ‖WithLp.toLp 2 (U'ᵀ *ᵥ w)‖ ≤ ξ * ‖WithLp.toLp 2 w‖ := by
    have h1 : ‖WithLp.toLp 2 (U'ᵀ *ᵥ w)‖ ^ 2 = (U'ᵀ *ᵥ w) ⬝ᵥ (U'ᵀ *ᵥ w) := by
      simpa [EuclideanSpace.norm_sq_eq, dotProduct, sq] using
        EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (U'ᵀ *ᵥ w))
    have h2 : ‖WithLp.toLp 2 w‖ ^ 2 = w ⬝ᵥ w := by
      simpa [EuclideanSpace.norm_sq_eq, dotProduct, sq] using
        EuclideanSpace.norm_sq_eq (WithLp.toLp 2 w)
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hξ (norm_nonneg _)), mul_pow, h1, h2]
    exact hnonneg
  have hsq : ‖WithLp.toLp 2 w‖ ^ 2 ≤ (ξ * ‖WithLp.toLp 2 v‖) * ‖WithLp.toLp 2 w‖ := by
    calc ‖WithLp.toLp 2 w‖ ^ 2
        = inner ℝ (WithLp.toLp 2 w) (WithLp.toLp 2 (U' *ᵥ v)) := by
            simp [w, inner_self_eq_norm_sq_to_K]
      _ = inner ℝ (WithLp.toLp 2 (U'ᵀ *ᵥ w)) (WithLp.toLp 2 v) := by
            simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
            change w ⬝ᵥ (U' *ᵥ v) = v ⬝ᵥ (U'ᵀ *ᵥ w)
            rw [dotProduct_comm w (U' *ᵥ v), ← Matrix.vecMul_transpose U' v,
              ← Matrix.dotProduct_mulVec]
      _ ≤ ‖WithLp.toLp 2 (U'ᵀ *ᵥ w)‖ * ‖WithLp.toLp 2 v‖ := real_inner_le_norm _ _
      _ ≤ (ξ * ‖WithLp.toLp 2 w‖) * ‖WithLp.toLp 2 v‖ :=
            mul_le_mul_of_nonneg_right hUtw (norm_nonneg _)
      _ = (ξ * ‖WithLp.toLp 2 v‖) * ‖WithLp.toLp 2 w‖ := by ring
  by_cases hw : ‖WithLp.toLp 2 w‖ = 0
  · rw [hw]; exact mul_nonneg hξ (norm_nonneg _)
  · exact le_of_mul_le_mul_right (by simpa [sq] using hsq)
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw))

lemma dropFirstCol_mulVec_inj {m : ℕ} {U : Matrix (Fin m) (Fin m) ℤ}
    (hU : IsUnit U.det) (v : Fin (m - 1) → ℝ)
    (hv : (castRealMat (dropFirstCol U)) *ᵥ v = 0) : v = 0 := by
  by_cases hm : m = 0
  · subst hm; exact funext fun k => Fin.elim0 k
  · have : NeZero m := ⟨hm⟩
    let x : Fin m → ℝ := finProdTailSplit m (0, v)
    have hx : (castRealMat U) *ᵥ x = 0 := by
      ext i
      have hsum := sum_mul_finProdTailSplit m (fun j => ((U i j : ℤ) : ℝ)) 0 v
      have hvi := congrFun hv i
      simp only [Matrix.mulVec, dotProduct, castRealMat, Matrix.map_apply, dropFirstCol,
        Pi.zero_apply] at hvi ⊢
      rw [hsum, mul_zero, zero_add]
      exact hvi
    have hdet : IsUnit (castRealMat U).det := by
      have hd : (castRealMat U).det = ((U.det : ℤ) : ℝ) := by
        simpa [castRealMat] using (RingHom.map_det (Int.castRingHom ℝ) U).symm
      rw [hd]
      exact hU.map (Int.castRingHom ℝ)
    have hx0 : x = 0 := by
      have h := congrArg ((castRealMat U)⁻¹ *ᵥ ·) hx
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h
      exact h
    ext k
    have hk := congrFun hx0 ⟨k.val + 1, by omega⟩
    simpa [x, finProdTailSplit] using hk

/-! ## Section 3: Reduction Kernel `extLWERedKernel` and `Real` TV Bound -/

/-- Covariance matrix `(α ^ 2 / (2 * π)) • (ξ ^ 2 • I - U' * U'ᵀ)` for the continuous Gaussian
perturbation `f`. -/
@[expose] noncomputable def sigmaF {m : ℕ} (ξ α : ℝ)
    (U : Matrix (Fin m) (Fin m) ℤ) : Matrix (Fin m) (Fin m) ℝ :=
  (α ^ 2 / (2 * Real.pi)) •
    (ξ ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ) -
      (castRealMat (dropFirstCol U)) * (castRealMat (dropFirstCol U))ᵀ)

/-- Shifted lattice target `U * b' + f` lifted into `EuclideanSpace ℝ (Fin m)`. -/
@[expose] noncomputable def extLWERedBtilde {m n q : ℕ} (U : Matrix (Fin m) (Fin m) ℤ)
    (x_fe : Fin m → (Fin n → ZMod q) × UnitAddCircle) (f : Fin m → ℝ) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i =>
    liftCircle ((∑ j : Fin m, (U i j) • (x_fe j).snd) + (f i : UnitAddCircle))

/-- Output map producing `(a, b mod q, hint)` from a sampled lattice point `y_shift`. -/
@[expose] noncomputable def extLWERedOut {m n : ℕ} (q : ℕ) (U : Matrix (Fin m) (Fin m) ℤ)
    (z : Fin m → ℤ) (x_fe : Fin m → (Fin n → ZMod q) × UnitAddCircle) (f : Fin m → ℝ)
    (y_shift : ↥(gridLattice m q)) :
    (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ :=
  (fun i => (∑ j : Fin m, (U i j : ZMod q) • (x_fe j).fst, gridMod q y_shift.val i),
    round ((q : ℝ) * ∑ i : Fin m,
      (y_shift.val i - (extLWERedBtilde U x_fe f) i + f i) * (z i : ℝ)))

private lemma measurable_extLWERedBtilde {m n q : ℕ} (U : Matrix (Fin m) (Fin m) ℤ) :
    Measurable fun p : (Fin m → (Fin n → ZMod q) × UnitAddCircle) × (Fin m → ℝ) =>
      extLWERedBtilde U p.fst p.snd := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun i => ?_)
  refine liftCircle_measurable.comp (Measurable.add ?_ ?_)
  · refine Finset.measurable_sum Finset.univ fun j _ => ?_
    exact (continuous_zsmul (U i j)).measurable.comp
      (measurable_snd.comp ((measurable_pi_apply j).comp measurable_fst))
  · exact QuotientAddGroup.continuous_mk.measurable.comp
      ((measurable_pi_apply i).comp measurable_snd)

private lemma measurable_extLWERedOut_joint {m n : ℕ} (q : ℕ) [NeZero q]
    (U : Matrix (Fin m) (Fin m) ℤ) (z : Fin m → ℤ) (y : ↥(gridLattice m q)) :
    Measurable fun p : (Fin m → (Fin n → ZMod q) × UnitAddCircle) × (Fin m → ℝ) =>
      extLWERedOut q U z p.fst p.snd y := by
  refine Measurable.prodMk ?_ ?_
  · refine (measurable_of_countable (fun a : Fin m → Fin n → ZMod q =>
        fun i => (∑ j, (U i j : ZMod q) • a j, gridMod q y.val i))).comp
      (measurable_pi_iff.mpr fun j =>
        measurable_fst.comp ((measurable_pi_apply j).comp measurable_fst))
  · have hm_round : Measurable (fun x : ℝ => round x) := by
      simp_rw [round_eq]
      exact Int.measurable_floor.comp (measurable_id.add_const (1 / 2))
    refine Measurable.comp hm_round (measurable_const.mul ?_)
    refine Finset.measurable_sum Finset.univ fun i _ => ?_
    refine Measurable.mul (Measurable.add (Measurable.sub measurable_const ?_) ?_) measurable_const
    · exact (PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) i).measurable.comp
        (measurable_extLWERedBtilde U)
    · exact (measurable_pi_apply i).comp measurable_snd

/-- Single-step discrete-Gaussian rounding kernel conditioned on perturbation `f`. -/
@[expose] noncomputable def extLWERedStep {m n : ℕ} (q : ℕ) (z : Fin m → ℤ)
    {s_p : ℝ} (U : Matrix (Fin m) (Fin m) ℤ) (hs_p : 0 < s_p)
    (p : (Fin m → (Fin n → ZMod q) × UnitAddCircle) × (Fin m → ℝ)) :
    Measure ((Fin m → (Fin n → ZMod q) × ZMod q) × ℤ) :=
  ((ZLattice.discreteGaussian (gridLattice m q) s_p hs_p
      (extLWERedBtilde U p.fst p.snd)).toMeasure).map
    (extLWERedOut q U z p.fst p.snd)

lemma measurable_extLWERedStep {m n : ℕ} (q : ℕ) [NeZero q] (z : Fin m → ℤ)
    {s_p : ℝ} (U : Matrix (Fin m) (Fin m) ℤ) (hs_p : 0 < s_p) :
    Measurable (extLWERedStep (n := n) q z U hs_p) := by
  classical
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have heq : (fun p : (Fin m → (Fin n → ZMod q) × UnitAddCircle) × (Fin m → ℝ) =>
      extLWERedStep q z U hs_p p S) =
      fun p => ⨆ T : Finset ↥(gridLattice m q), ∑ y ∈ T,
        if extLWERedOut q U z p.fst p.snd y ∈ S then
          (ZLattice.discreteGaussian (gridLattice m q) s_p hs_p
            (extLWERedBtilde U p.fst p.snd)) y else 0 := by
    ext p
    rw [extLWERedStep, Measure.map_apply (measurable_of_countable _) hS,
      ← tsum_eq_iSup_sum, PMF.toMeasure_apply _ ((measurable_of_countable _) hS)]
    exact tsum_congr fun y => by simp [Set.indicator_apply]
  rw [heq]
  refine Measurable.iSup fun T => Finset.measurable_sum T fun y _ => ?_
  refine Measurable.ite ((measurable_extLWERedOut_joint q U z y) hS) ?_ measurable_const
  have hd : Measurable fun p : (Fin m → (Fin n → ZMod q) × UnitAddCircle) × (Fin m → ℝ) =>
      (ZLattice.discreteGaussian (gridLattice m q) s_p hs_p
        (extLWERedBtilde U p.fst p.snd)).toMeasure {y} :=
    (Measure.measurable_coe (measurableSet_singleton y)).comp
      ((measurable_discreteGaussian_toMeasure (gridLattice m q) s_p hs_p).comp
        (measurable_extLWERedBtilde U))
  simp only [PMF.toMeasure_apply_singleton _ y (measurableSet_singleton y)] at hd
  exact hd

private lemma isProbabilityMeasure_extLWERedStep {m n : ℕ} (q : ℕ) (z : Fin m → ℤ)
    {s_p : ℝ} (U : Matrix (Fin m) (Fin m) ℤ) (hs_p : 0 < s_p)
    (p : (Fin m → (Fin n → ZMod q) × UnitAddCircle) × (Fin m → ℝ)) :
    IsProbabilityMeasure (extLWERedStep q z U hs_p p) := by
  unfold extLWERedStep
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
    inferInstance

/-- Reduction Markov kernel mapping first-is-errorless LWE samples `(a'_j, b'_j)_{j < m}` to
`extLWE` samples `(a_i, b_i)_{i < m}, hint` using quality-`ξ` unimodular basis `U`. -/
@[expose] noncomputable def extLWERedKernel {m n : ℕ} (q : ℕ) (_z : Fin m → ℤ)
    {ξ α s_p : ℝ} (U : Matrix (Fin m) (Fin m) ℤ) (hs_p : 0 < s_p)
    (x_fe : Fin m → (Fin n → ZMod q) × UnitAddCircle) :
    Measure ((Fin m → (Fin n → ZMod q) × ZMod q) × ℤ) :=
  (gaussianVec (sigmaF ξ α U)).bind fun f => extLWERedStep q _z U hs_p (x_fe, f)

lemma measurable_extLWERedKernel {m n : ℕ} (q : ℕ) [NeZero q] (z : Fin m → ℤ)
    {ξ α s_p : ℝ} (U : Matrix (Fin m) (Fin m) ℤ) (hs_p : 0 < s_p) :
    Measurable (extLWERedKernel (n := n) q z (ξ := ξ) (α := α) U hs_p) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have hm := measurable_extLWERedStep (n := n) q z U hs_p
  have hcur : ∀ x_fe, extLWERedKernel q z (ξ := ξ) (α := α) U hs_p x_fe S =
      ∫⁻ f, extLWERedStep q z U hs_p (x_fe, f) S ∂gaussianVec (sigmaF ξ α U) := fun x_fe => by
    have hfx : Measurable fun f : Fin m → ℝ => extLWERedStep (n := n) q z U hs_p (x_fe, f) :=
      hm.comp (measurable_const.prodMk measurable_id)
    rw [extLWERedKernel, Measure.bind_apply hS hfx.aemeasurable]
  simp_rw [hcur]
  exact Measurable.lintegral_prod_right ((Measure.measurable_coe hS).comp hm)

instance instIsProbabilityMeasure_extLWERedKernel {m n : ℕ} (q : ℕ) [NeZero q] (z : Fin m → ℤ)
    {ξ α s_p : ℝ} (U : Matrix (Fin m) (Fin m) ℤ) (hs_p : 0 < s_p)
    (x_fe : Fin m → (Fin n → ZMod q) × UnitAddCircle) :
    IsProbabilityMeasure (extLWERedKernel q z (ξ := ξ) (α := α) U hs_p x_fe) := by
  refine ⟨?_⟩
  have hm : Measurable fun f : Fin m → ℝ => extLWERedStep (n := n) q z U hs_p (x_fe, f) :=
    (measurable_extLWERedStep (n := n) q z U hs_p).comp
      (measurable_const.prodMk measurable_id)
  have _ := fun f => isProbabilityMeasure_extLWERedStep (n := n) q z U hs_p (x_fe, f)
  rw [extLWERedKernel, Measure.bind_apply MeasurableSet.univ hm.aemeasurable]
  simp

lemma extLWERedKernel_bind_eq {m n : ℕ} (q : ℕ) [NeZero q] (z : Fin m → ℤ)
    {ξ α s_p : ℝ} (U : Matrix (Fin m) (Fin m) ℤ) (hs_p : 0 < s_p)
    (μ : Measure (Fin m → (Fin n → ZMod q) × UnitAddCircle)) :
    (extLWERedKernel q z (ξ := ξ) (α := α) U hs_p) ∘ₘ μ =
      (μ.prod (gaussianVec (sigmaF ξ α U))).bind (extLWERedStep q z U hs_p) := by
  ext S hS
  have hm_step := measurable_extLWERedStep (n := n) q z U hs_p
  rw [Measure.bind_apply hS (measurable_extLWERedKernel q z U hs_p).aemeasurable,
    Measure.bind_apply hS hm_step.aemeasurable,
    lintegral_prod (fun p => extLWERedStep q z U hs_p p S)
      ((Measure.measurable_coe hS).comp hm_step).aemeasurable]
  refine lintegral_congr fun x_fe => ?_
  have hfx : Measurable fun f : Fin m → ℝ => extLWERedStep (n := n) q z U hs_p (x_fe, f) :=
    hm_step.comp (measurable_const.prodMk measurable_id)
  rw [extLWERedKernel, Measure.bind_apply hS hfx.aemeasurable]

/-- Measurability of pushing a discrete Gaussian sample through a function of countable base
data and the lattice point. -/
lemma measurable_discreteGaussian_map {γ α β E : Type*} [MeasurableSpace γ]
    [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (L : Submodule ℤ E) [DiscreteTopology ↥L] (s : ℝ) (hs : 0 < s)
    (a_of : γ → α) (ha : Measurable a_of) (c : γ → E) (hc : Measurable c)
    (F : α × ↥L → β) :
    Measurable fun g : γ =>
      ((ZLattice.discreteGaussian L s hs (c g)).toMeasure).map (fun y => F (a_of g, y)) := by
  classical
  have _ : Countable ↥L := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have heq : (fun g : γ =>
      ((ZLattice.discreteGaussian L s hs (c g)).toMeasure).map (fun y => F (a_of g, y)) S) =
      fun g => ⨆ T : Finset ↥L, ∑ y ∈ T,
        if F (a_of g, y) ∈ S then (ZLattice.discreteGaussian L s hs (c g)) y else 0 := by
    ext g
    rw [Measure.map_apply (measurable_of_countable _) hS, ← tsum_eq_iSup_sum,
      PMF.toMeasure_apply _ ((measurable_of_countable _) hS)]
    exact tsum_congr fun y => by simp [Set.indicator_apply]
  rw [heq]
  refine Measurable.iSup fun T => Finset.measurable_sum T fun y _ => ?_
  refine Measurable.ite (((measurable_of_countable fun a => F (a, y)).comp ha) hS)
    ?_ measurable_const
  have hd := (Measure.measurable_coe (measurableSet_singleton y)).comp
    ((measurable_discreteGaussian_toMeasure L s hs).comp hc)
  simpa only [Function.comp_def, PMF.toMeasure_apply_singleton _ y (measurableSet_singleton y)]
    using hd

/-- Product-form measurability of mapping a discrete Gaussian over `(a, x) : α × E`. -/
lemma measurable_discreteGaussian_map_const {α β E : Type*} [MeasurableSpace α]
    [Countable α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (L : Submodule ℤ E) [DiscreteTopology ↥L] (s : ℝ) (hs : 0 < s)
    (F : α × ↥L → β) :
    Measurable fun p : α × E =>
      ((ZLattice.discreteGaussian L s hs p.snd).toMeasure).map (fun y => F (p.fst, y)) :=
  measurable_discreteGaussian_map L s hs Prod.fst measurable_fst Prod.snd measurable_snd F

/-- Commutes `Measure.map F` into a `bind` over a randomized discrete Gaussian center. -/
lemma bind_prod_discreteGaussian_map_eq {α β E : Type*} [MeasurableSpace α]
    [Countable α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (L : Submodule ℤ E) [DiscreteTopology ↥L] (s : ℝ) (hs : 0 < s)
    (μ : Measure α) (ν : Measure E) [IsProbabilityMeasure ν] (F : α × ↥L → β) :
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
    rw [Measure.bind_apply MeasurableSet.univ hmG.aemeasurable]
    simp
  ext S hS
  rw [Measure.map_apply (measurable_of_countable F) hS, Measure.bind_apply hS hmK.aemeasurable,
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

/-- Adding an independent `ℝ`-valued vector mod `1` preserves Haar measure on `UnitAddCircle^d`. -/
lemma map_haar_add_pi_eq_haar {d : ℕ}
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
      congr 1
      funext j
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

/-- Collapses a finite group sum over `u0 : G` matching `u0 + f y0 = v0` with a product
`lintegral` against `volume.withDensity w`. -/
lemma sum_lintegral_prod_withDensity_collapse {G U' E K I : Type*}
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
  have hm_T (y0 : ℤ) (k : K) : Measurable fun p : U' × E => W p (idx y0 k) := hm_W (idx y0 k)
  have hm_u0 (u0 : G) : Measurable fun p : U' × E =>
      ∑' y0 : ℤ, @ite ENNReal (P y0 ∧ u0 + f y0 = v0) (d1 u0 y0)
        (∑' k : K, W p (idx y0 k)) 0 := by
    refine Measurable.tsum fun y0 => ?_
    by_cases hy0 : P y0 ∧ u0 + f y0 = v0
    · simp only [ite_eq_left_of_eq_true _ _ (eq_true hy0)]
      exact Measurable.tsum fun k => hm_T y0 k
    · simp only [ite_eq_right_of_eq_false _ _ (eq_false hy0)]
      exact measurable_const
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
    · simp only [ite_eq_right_of_eq_false _ _ (eq_false hy0)]
      exact aemeasurable_const]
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

/-- Poisson lower bound `t ^ m / covolume (gridLattice m q) ≤ gaussianMass (gridLattice m q) t 0`.
-/
lemma gridLattice_gaussianMass_zero_ge (m q : ℕ) [NeZero q] {t : ℝ} (ht : 0 < t) :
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
        mul_le_mul_of_nonneg_left hdual (div_nonneg (pow_nonneg ht.le m)
          (ZLattice.covolume_pos L volume).le)
    _ = ZLattice.gaussianMass L t 0 := by
        rw [hp]

private lemma dropFirstCol_mulVec_dotProduct_zero {m : ℕ} {z : Fin m → ℤ} {ξ : ℝ}
    {U : Matrix (Fin m) (Fin m) ℤ} (hU : IsQualityBasis z ξ U) (v : Fin (m - 1) → ℝ) :
    ∑ i : Fin m, ((castRealMat (dropFirstCol U) *ᵥ v) i) * (z i : ℝ) = 0 := by
  simp_rw [Matrix.mulVec, dotProduct, castRealMat, Matrix.map_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hj := congrArg (Int.cast (R := ℝ)) (hU.right.left j)
  push_cast at hj
  calc ∑ i : Fin m, ((dropFirstCol U i j : ℤ) : ℝ) * v j * (z i : ℝ)
      = (∑ i : Fin m, (z i : ℝ) * ((dropFirstCol U i j : ℤ) : ℝ)) * v j := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
    _ = 0 * v j := by rw [hj]
    _ = 0 := zero_mul _

/-- Common lattice-shift normalization for `extLWERedOut`: shifting by `v_lat ∈ gridLattice m q`
cancels the mod-`q` residue `w_int` in `extLWERedBtilde` and projects orthogonally onto
`extHint q z y.val`. -/
lemma extLWERedOut_shift {m n : ℕ} (q : ℕ) [NeZero q]
    {z : Fin m → ℤ} {ξ : ℝ} {U : Matrix (Fin m) (Fin m) ℤ} (hU : IsQualityBasis z ξ U)
    (x_fe : Fin m → (Fin n → ZMod q) × UnitAddCircle)
    (w_int : Fin m → ℤ) (b_shift : Fin m → ZMod q)
    (hb_shift : ∀ i : Fin m, (w_int i : ZMod q) = b_shift i)
    (u'_vec g' : Fin (m - 1) → ℝ) (f : Fin m → ℝ)
    (hmk : ∀ i : Fin m,
      ((extLWERedBtilde U x_fe f) i : UnitAddCircle) =
        ((fracVecLin q w_int i +
          WithLp.toLp 2 (castRealMat (dropFirstCol U) *ᵥ (u'_vec + g') + f) i : ℝ) :
          UnitAddCircle)) :
    let x : EuclideanSpace ℝ (Fin m) :=
      WithLp.toLp 2 (castRealMat (dropFirstCol U) *ᵥ (u'_vec + g') + f)
    ∃ v_lat : ↥(gridLattice m q),
      extLWERedBtilde U x_fe f = x + v_lat.val ∧
      ∀ y : ↥(gridLattice m q),
        extLWERedOut q U z x_fe f (y + v_lat) =
          (fun i => (∑ j : Fin m, (U i j : ZMod q) • (x_fe j).fst,
            b_shift i + gridMod q y.val i), extHint q z y.val) := by
  intro x
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  let w : EuclideanSpace ℝ (Fin m) := fracVecLin q w_int
  have hw_mem : w ∈ gridLattice m q := (ModulusSwitch.mem_gridLattice_iff w).mpr ⟨w_int, rfl⟩
  have hk_exists : ∀ i : Fin m, ∃ k : ℤ, (extLWERedBtilde U x_fe f) i - (w i + x i) = k := by
    intro i
    have h0 : (((extLWERedBtilde U x_fe f) i - (w i + x i) : ℝ) : UnitAddCircle) = 0 := by
      rw [QuotientAddGroup.mk_sub, hmk i, sub_self]
    rw [QuotientAddGroup.eq_zero_iff] at h0
    rcases h0 with ⟨k, hk⟩
    exact ⟨k, by simpa using hk.symm⟩
  choose k hk using hk_exists
  let v_vec : EuclideanSpace ℝ (Fin m) := w + fracVecLin q (fun i => q * k i)
  have hv_mem : v_vec ∈ gridLattice m q :=
    add_mem hw_mem ((ModulusSwitch.mem_gridLattice_iff _).mpr ⟨fun i => q * k i, rfl⟩)
  have hbt_eq (i : Fin m) : (extLWERedBtilde U x_fe f) i = x i + v_vec i := by
    have hqi : (fracVecLin q (fun j => q * k j)) i = (k i : ℝ) := by
      simp [fracVecLin, toVecℤ, inv_mul_cancel_left₀ hq]
    have hki := hk i
    simp only [v_vec, PiLp.add_apply, hqi] at hki ⊢
    linarith
  refine ⟨⟨v_vec, hv_mem⟩, by ext i; exact hbt_eq i, fun y => Prod.ext ?_ ?_⟩
  · ext i
    · rfl
    · dsimp only [extLWERedOut]
      rw [Submodule.coe_add, gridMod_add_of_mem q y.property hv_mem]
      have hve : v_vec = fracVecLin q (fun i => w_int i + q * k i) := by
        ext j
        simp [v_vec, w, fracVecLin, toVecℤ, mul_add]
      rw [Pi.add_apply, hve, gridMod_fracVecLin, add_comm]
      congr 1
      simp [hb_shift i]
  · dsimp only [extLWERedOut]
    have hsum_orth := dropFirstCol_mulVec_dotProduct_zero hU (u'_vec + g')
    have hy_eq (i : Fin m) : (q : ℝ) * y.val i = (gridCoord q y.val i : ℝ) := by
      conv_lhs => rw [← fracVecLin_gridCoord_of_mem q y.property]
      simp [fracVecLin, toVecℤ, mul_inv_cancel_left₀ hq]
    have hpt (i : Fin m) :
        ((y + ⟨v_vec, hv_mem⟩).val i - (extLWERedBtilde U x_fe f) i + f i) =
          y.val i - (castRealMat (dropFirstCol U) *ᵥ (u'_vec + g')) i := by
      rw [Submodule.coe_add, PiLp.add_apply, hbt_eq i]
      simp only [x, Pi.add_apply]
      ring
    have hsum_eq : (q : ℝ) * ∑ i : Fin m,
        ((y + ⟨v_vec, hv_mem⟩).val i - (extLWERedBtilde U x_fe f) i + f i) * (z i : ℝ) =
        ((extHint q z y.val : ℤ) : ℝ) := by
      simp_rw [hpt, sub_mul, Finset.sum_sub_distrib, hsum_orth, sub_zero, Finset.mul_sum]
      push_cast [extHint]
      exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, hy_eq i]
    rw [hsum_eq, round_intCast]

end

end Cslib.Crypto.LWE.ExtendedLWE
