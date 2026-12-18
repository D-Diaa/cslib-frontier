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
    · rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
    · exact QuotientAddGroup.continuous_mk.measurable
  have hpi_torus : (Measure.pi fun _ : Fin (m - 1) => torusLWELaw q s (torusGaussian α)) =
      (μ_a_rest.prod μ_g).map
        (fun p k => (p.fst k, zmodToCircle q (p.fst k ⬝ᵥ s) + (p.snd k : UnitAddCircle))) := by
    have hpi_fun : (Measure.pi fun _ : Fin (m - 1) => torusLWELaw q s (torusGaussian α)) =
        Measure.pi fun _ : Fin (m - 1) =>
          (μ_a0.prod (gaussianReal 0 (α ^ 2 / (2 * Real.pi)).toNNReal)).map
            (fun p => (p.fst, zmodToCircle q (p.fst ⬝ᵥ s) + (p.snd : UnitAddCircle))) := by
      congr 1; funext _; exact h1
    rw [hpi_fun, ← Measure.pi_map_pi (fun _ => by fun_prop)]
    have hpi2 := pi_prod_eq_map_pi_prod (fun _ : Fin (m - 1) => μ_a0)
      (fun _ => gaussianReal 0 (α ^ 2 / (2 * Real.pi)).toNNReal)
    dsimp only [μ_a_rest, μ_g]
    rw [hpi2, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have h0_law : torusLWELaw q s (Measure.dirac 0) =
      μ_a0.map (fun a0 => (a0, zmodToCircle q (a0 ⬝ᵥ s))) := by
    unfold torusLWELaw
    rw [Measure.prod_dirac, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; funext a0; simp
  have h_mid : firstErrorlessReal (m - 1) q s (torusGaussian α) =
      ((μ_a0.prod μ_a_rest).prod μ_g).map
        (fun q_pair => ((q_pair.fst.fst, zmodToCircle q (q_pair.fst.fst ⬝ᵥ s)),
          fun k => (q_pair.fst.snd k, zmodToCircle q (q_pair.fst.snd k ⬝ᵥ s) +
            (q_pair.snd k : UnitAddCircle)))) := by
    unfold firstErrorlessReal
    rw [h0_law, hpi_torus, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      ← map_prod_assoc μ_a0 μ_a_rest μ_g, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  unfold firstErrorlessRealVec
  rw [h_mid, Measure.map_map (by fun_prop) (by fun_prop)]
  have hsplit_a : ((μ_a0.prod μ_a_rest).map (finProdTailSplit m)) =
      (Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure :=
    map_finProdTailSplit_uniform (α := Fin n → ZMod q) m
  symm
  rw [← hsplit_a]
  change (Measure.map (fun p j => (p.fst j, zmodToCircle q (p.fst j ⬝ᵥ s) +
      if hj : j.val = 0 then 0 else ((p.snd ⟨j.val - 1, by omega⟩ : ℝ) : UnitAddCircle)))
    (((μ_a0.prod μ_a_rest).map (finProdTailSplit m)).prod μ_g)) = _
  rw [prod_map_left (μ_a0.prod μ_a_rest) μ_g (measurable_of_countable _),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; funext p; funext j
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := Fin.ext hj; subst hj0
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

end

end Cslib.Crypto.LWE.ExtendedLWE
