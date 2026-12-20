/-
Copyright (c) 2026 Cslib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: D-Diaa
-/
module

-- upstream: candidate
public import CslibFrontier.Foundations.Analysis.Lattice.Minimum
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Minkowski's Second Theorem on Successive Minima

This file proves Minkowski's second theorem for a full `ℤ`-lattice `L` in a finite-dimensional
real normed space `E` and any definite seminorm `p : Seminorm ℝ E`, together with its
specialization to `ZLattice.successiveMinimum`.

## Main results

* `Cslib.ForMathlib.Seminorm.successiveMinimum`: the `k`-th successive minimum of a lattice `L`
  with respect to a seminorm `p`.
* `Cslib.ForMathlib.Seminorm.prod_successiveMinimum_mul_volume_le`: Minkowski's second theorem for a
  definite seminorm `p`.
* `Cslib.ForMathlib.ZLattice.prod_successiveMinimum_mul_volume_closedBall_le`: specialization to
  `Metric.closedBall 0 1` and `ZLattice.successiveMinimum`.
* `Cslib.ForMathlib.ZLattice.prod_successiveMinimum_mul_volume_ball_le`: specialization to
  `Metric.ball 0 1`.
-/

open MeasureTheory MeasureTheory.Measure Bornology Metric Set Filter
open scoped Topology ENNReal Pointwise

section Centroid

private lemma centroid_mem_interior_of_convex_bounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {A : Set E} (hconv : Convex ℝ A)
    (hbdd : IsBounded A) (hpos : 0 < μ A) :
    (μ.real A)⁻¹ • ∫ x in A, x ∂μ ∈ interior A := by
  have hfin : μ A ≠ ∞ := hbdd.measure_lt_top.ne
  have hreal_pos : 0 < μ.real A := ENNReal.toReal_pos hpos.ne' hfin
  have hspan : affineSpan ℝ A = ⊤ := by
    by_contra hne
    have hzero : μ A ≤ 0 := (measure_mono (subset_affineSpan ℝ A)).trans
      (Measure.addHaar_affineSubspace μ _ hne).le
    exact hpos.not_ge hzero
  have hint_pos : 0 < μ (interior A) := by
    have hcl : μ A ≤ μ (interior A) := calc
      μ A ≤ μ (closure A) := measure_mono subset_closure
      _ = μ (interior A ∪ frontier A) := by rw [closure_eq_interior_union_frontier]
      _ ≤ μ (interior A) + μ (frontier A) := measure_union_le _ _
      _ = μ (interior A) := by rw [hconv.addHaar_frontier μ, add_zero]
    exact hpos.trans_le hcl
  by_contra hc
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hconv.interior isOpen_interior hc
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : E)
  have hint_id : IntegrableOn (fun x : E => x) A μ :=
    (continuousOn_id.integrableOn_compact (isCompact_closedBall 0 R)).mono_set hR
  have hint_f : IntegrableOn (fun x => f x) A μ :=
    (f.continuous.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set hR
  set c : E := (μ.real A)⁻¹ • ∫ x in A, x ∂μ
  have hint_const : IntegrableOn (fun _ => f c) A μ :=
    (continuousOn_const.integrableOn_compact (isCompact_closedBall 0 R)).mono_set hR
  have hae_int : ∀ᵐ x ∂(μ.restrict A), x ∈ interior A := by
    rw [ae_iff, Measure.restrict_apply₀' (hconv.nullMeasurableSet μ)]
    have hsub : {x | x ∉ interior A} ∩ A ⊆ frontier A := fun x hx => ⟨subset_closure hx.2, hx.1⟩
    exact measure_mono_null hsub (hconv.addHaar_frontier μ)
  have hae_nonneg : 0 ≤ᵐ[μ.restrict A] fun x => f c - f x :=
    hae_int.mono fun x hx => (sub_pos.mpr (hf x hx)).le
  have hpos_int : 0 < ∫ x in A, (f c - f x) ∂μ := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae hae_nonneg (hint_const.sub hint_f)]
    have hsub : interior A ⊆ Function.support (fun x => f c - f x) ∩ A := fun x hx =>
      ⟨sub_ne_zero.mpr (hf x hx).ne', interior_subset hx⟩
    exact hint_pos.trans_le (measure_mono hsub)
  have hzero_int : ∫ x in A, (f c - f x) ∂μ = 0 := by
    rw [integral_sub hint_const hint_f, setIntegral_const, smul_eq_mul,
      f.integral_comp_comm hint_id]
    simp only [c, map_smul, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hreal_pos.ne', one_mul, sub_self]
  exact hpos_int.ne' hzero_int

end Centroid

section SeminormEquiv

private lemma seminorm_sum_le {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : Seminorm ℝ E) (s : Finset ι) (f : ι → E) :
    p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (map_add_le_add p _ _).trans (add_le_add le_rfl ih)

private lemma seminorm_le_const_mul_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (p : Seminorm ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : E, p x ≤ C * ‖x‖ := by
  let b := Module.finBasis ℝ E
  let C : ℝ := 1 + ∑ i, ‖(b.coord i).toContinuousLinearMap‖ * p (b i)
  have hC_pos : 0 < C := by
    have hsum : 0 ≤ ∑ i, ‖(b.coord i).toContinuousLinearMap‖ * p (b i) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (apply_nonneg p _)
    linarith
  refine ⟨C, hC_pos, fun x => ?_⟩
  have hx : ∑ i, b.coord i x • b i = x := by
    simpa only [Module.Basis.coord_apply] using b.sum_repr x
  calc p x = p (∑ i, b.coord i x • b i) := by rw [hx]
    _ ≤ ∑ i, p (b.coord i x • b i) := seminorm_sum_le p _ _
    _ = ∑ i, ‖b.coord i x‖ * p (b i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul_eq_mul, Real.norm_eq_abs]
    _ ≤ ∑ i, (‖(b.coord i).toContinuousLinearMap‖ * ‖x‖) * p (b i) := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (apply_nonneg p _)
        exact (b.coord i).toContinuousLinearMap.le_opNorm x
    _ = (∑ i, ‖(b.coord i).toContinuousLinearMap‖ * p (b i)) * ‖x‖ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
    _ ≤ C * ‖x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x)

private lemma seminorm_continuous_of_finiteDimensional {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : Seminorm ℝ E) : Continuous p := by
  obtain ⟨C, _, hC⟩ := seminorm_le_const_mul_norm p
  refine continuous_iff_continuousAt.mpr fun x => Metric.continuousAt_iff.mpr fun ε hε => ?_
  refine ⟨ε / max C 1, div_pos hε (lt_of_lt_of_le zero_lt_one (le_max_right C 1)), fun y hy => ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hy
  have h1 : |p y - p x| ≤ p (y - x) := abs_sub_map_le_sub p y x
  have h2 : p (y - x) ≤ C * ‖y - x‖ := hC (y - x)
  have h3 : C * ‖y - x‖ < max C 1 * (ε / max C 1) := calc
    C * ‖y - x‖ ≤ max C 1 * ‖y - x‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    _ < max C 1 * (ε / max C 1) :=
        mul_lt_mul_of_pos_left hy (lt_of_lt_of_le zero_lt_one (le_max_right C 1))
  rw [mul_div_cancel₀ _ (lt_of_lt_of_le zero_lt_one (le_max_right C 1)).ne'] at h3
  exact (h1.trans h2).trans_lt h3

private lemma exists_pos_mul_norm_le_seminorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (p : Seminorm ℝ E) (hp : ∀ x : E, p x = 0 → x = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : E, c * ‖x‖ ≤ p x := by
  by_cases hsub : Subsingleton E
  · refine ⟨1, zero_lt_one, fun x => ?_⟩
    simp [Subsingleton.elim x 0]
  rw [not_subsingleton_iff_nontrivial] at hsub
  have hne : (Metric.sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  have hcont : Continuous p := seminorm_continuous_of_finiteDimensional p
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
    (isCompact_sphere (0 : E) 1).exists_isMinOn hne hcont.continuousOn
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hx₀_mem
    exact zero_ne_one hx₀_mem
  have hc_pos : 0 < p x₀ :=
    lt_of_le_of_ne (apply_nonneg p x₀) (Ne.symm (fun h => hx₀_ne (hp x₀ h)))
  refine ⟨p x₀, hc_pos, fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  have hunit : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hle : p x₀ ≤ p (‖x‖⁻¹ • x) := hx₀_min hunit
  rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x))] at hle
  calc p x₀ * ‖x‖ ≤ (‖x‖⁻¹ * p x) * ‖x‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg x)
    _ = p x := by
        rw [mul_comm (‖x‖⁻¹), mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx), mul_one]

private lemma finite_lattice_seminorm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {p : Seminorm ℝ E} (hp : ∀ x : E, p x = 0 → x = 0)
    (L : Submodule ℤ E) [DiscreteTopology L] (r : ℝ) :
    Set.Finite {v : E | v ∈ L ∧ p v ≤ r} := by
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_mul_norm_le_seminorm p hp
  have hsub : {v : E | v ∈ L ∧ p v ≤ r} ⊆ Metric.closedBall (0 : E) (r / c) ∩ L := by
    intro v ⟨hvL, hvp⟩
    refine ⟨?_, hvL⟩
    rw [mem_closedBall_zero_iff, le_div_iff₀ hc_pos, mul_comm]
    exact (hc v).trans hvp
  refine Set.Finite.subset ?_ hsub
  change (Metric.closedBall (0 : E) (r / c) ∩ (L.toAddSubgroup : Set E)).Finite
  exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete isBounded_closedBall
    AddSubgroup.isClosed_of_discreteTopology

private lemma seminorm_ball_isBounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {p : Seminorm ℝ E} (hp : ∀ x : E, p x = 0 → x = 0) (r : ℝ) :
    IsBounded {x : E | p x ≤ r} := by
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_mul_norm_le_seminorm p hp
  refine (isBounded_closedBall (x := (0 : E)) (r := r / c)).subset fun x hx => ?_
  rw [mem_closedBall_zero_iff, le_div_iff₀ hc_pos, mul_comm]
  exact (hc x).trans hx

private lemma seminorm_lt_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : Seminorm ℝ E) (r : ℝ) : Convex ℝ {x : E | p x < r} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  calc p (a • x + b • y) ≤ p (a • x) + p (b • y) := map_add_le_add p _ _
    _ = a * p x + b * p y := by
        rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ < a * r + b * r := by
        rcases eq_or_lt_of_le ha with rfl | ha'
        · rw [zero_add] at hab; subst hab; simpa using hy
        · rcases eq_or_lt_of_le hb with rfl | hb'
          · rw [add_zero] at hab; subst hab; simpa using hx
          · exact add_lt_add (mul_lt_mul_of_pos_left hx ha') (mul_lt_mul_of_pos_left hy hb')
    _ = r := by rw [← add_mul, hab, one_mul]

private lemma seminorm_le_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : Seminorm ℝ E) (r : ℝ) : Convex ℝ {x : E | p x ≤ r} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  calc p (a • x + b • y) ≤ p (a • x) + p (b • y) := map_add_le_add p _ _
    _ = a * p x + b * p y := by
        rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * r + b * r :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = r := by rw [← add_mul, hab, one_mul]

end SeminormEquiv

section SuccessiveMinimum

/-- The `k`-th successive minimum of a `ℤ`-lattice `L` in `E` with respect to a seminorm `p`. -/
@[expose] public noncomputable def Cslib.ForMathlib.Seminorm.successiveMinimum {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Seminorm ℝ E) (L : Submodule ℤ E) (k : ℕ) :
    ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ k ≤ Module.finrank ℝ ↥(Submodule.span ℝ {v : E | v ∈ L ∧ p v ≤ r})}

private lemma exists_min_outside_span {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {p : Seminorm ℝ E} (hp : ∀ x : E, p x = 0 → x = 0)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {k : ℕ}
    (hk : k < Module.finrank ℝ E) (v : Fin k → E) (hv : LinearIndependent ℝ v) :
    ∃ u ∈ L, u ∉ Submodule.span ℝ (Set.range v) ∧
      ∀ w ∈ L, w ∉ Submodule.span ℝ (Set.range v) → p u ≤ p w := by
  let W := Submodule.span ℝ (Set.range v)
  have hW_ne : W ≠ ⊤ := by
    intro htop
    have hdim : Module.finrank ℝ W = k := by simp [W, finrank_span_eq_card hv]
    rw [htop, finrank_top] at hdim
    omega
  have hne : ∃ w₀ ∈ L, w₀ ∉ W := by
    by_contra hall
    push Not at hall
    have hle : Submodule.span ℝ (L : Set E) ≤ W := Submodule.span_le.mpr hall
    rw [IsZLattice.span_top (K := ℝ) (L := L)] at hle
    exact hW_ne (top_le_iff.mp hle)
  obtain ⟨w₀, hw₀L, hw₀W⟩ := hne
  classical
  let S : Finset E := (finite_lattice_seminorm_le hp L (p w₀)).toFinset.filter (· ∉ W)
  have hw₀S : w₀ ∈ S := by
    rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨⟨hw₀L, le_rfl⟩, hw₀W⟩
  obtain ⟨u, huS, hu_min⟩ := S.exists_min_image p ⟨w₀, hw₀S⟩
  rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at huS
  refine ⟨u, huS.1.1, huS.2, fun w hwL hwW => ?_⟩
  by_cases hpw : p w ≤ p w₀
  · apply hu_min
    rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨⟨hwL, hpw⟩, hwW⟩
  · exact (hu_min w₀ hw₀S).trans (le_of_not_ge hpw)

private lemma min_outside_span_eq_successiveMinimum {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {p : Seminorm ℝ E}
    (L : Submodule ℤ E) {k : ℕ} (v : Fin k → E) (hv : LinearIndependent ℝ v)
    (hvL : ∀ i : Fin k, v i ∈ L) {u : E} (huL : u ∈ L)
    (huW : u ∉ Submodule.span ℝ (Set.range v))
    (hmin : ∀ w ∈ L, w ∉ Submodule.span ℝ (Set.range v) → p u ≤ p w)
    (hle : ∀ i : Fin k, p (v i) ≤ p u) :
    p u = Cslib.ForMathlib.Seminorm.successiveMinimum p L (k + 1) := by
  let W := Submodule.span ℝ (Set.range v)
  have hfinW : Module.finrank ℝ W = k := by simp [W, finrank_span_eq_card hv]
  let v' : Fin (k + 1) → E := Fin.snoc v u
  have hv' : LinearIndependent ℝ v' :=
    linearIndependent_finSnoc.mpr ⟨hv, huW⟩
  have hv'sub : Set.range v' ⊆ {w : E | w ∈ L ∧ p w ≤ p u} := by
    rintro _ ⟨i, rfl⟩
    refine Fin.lastCases (motive := fun i => v' i ∈ L ∧ p (v' i) ≤ p u)
      ⟨by simpa only [v', Fin.snoc_last] using huL, by simp [v']⟩ (fun j => ?_) i
    simpa only [v', Fin.snoc_castSucc] using ⟨hvL j, hle j⟩
  have hmem : p u ∈ {r : ℝ | 0 ≤ r ∧
      k + 1 ≤ Module.finrank ℝ ↥(Submodule.span ℝ {w : E | w ∈ L ∧ p w ≤ r})} := by
    refine ⟨apply_nonneg p u, ?_⟩
    have hcard : k + 1 = Module.finrank ℝ ↥(Submodule.span ℝ (Set.range v')) := by
      rw [finrank_span_eq_card hv', Fintype.card_fin]
    rw [hcard]
    exact Submodule.finrank_mono (Submodule.span_mono hv'sub)
  refine le_antisymm (le_csInf ⟨p u, hmem⟩ fun r ⟨_, hr⟩ => ?_)
    (csInf_le ⟨0, fun _ ⟨hr, _⟩ => hr⟩ hmem)
  have hnot : ¬ {w : E | w ∈ L ∧ p w ≤ r} ⊆ W := by
    intro hsub
    have hdim := Submodule.finrank_mono (Submodule.span_le.mpr hsub)
    rw [hfinW] at hdim
    omega
  rw [Set.not_subset] at hnot
  obtain ⟨w, ⟨hwL, hwr⟩, hwW⟩ := hnot
  exact (hmin w hwL hwW).trans hwr

private lemma exists_filtrationBasis_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {p : Seminorm ℝ E} (hp : ∀ x : E, p x = 0 → x = 0)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∀ k : ℕ, k ≤ Module.finrank ℝ E →
      ∃ v : Fin k → E, LinearIndependent ℝ v ∧ (∀ i, v i ∈ L) ∧
        (∀ i : Fin k, p (v i) = Cslib.ForMathlib.Seminorm.successiveMinimum p L (i.val + 1)) ∧
        (∀ i : Fin k, 0 < p (v i)) ∧
        Monotone (fun i : Fin k => p (v i)) ∧
        (∀ (i : Fin k) (w : E), w ∈ L → p w < p (v i) →
          w ∈ Submodule.span ℝ (Set.range fun j : Fin i.val => v ⟨j.val, j.isLt.trans i.isLt⟩))
  | 0, _ => ⟨Fin.elim0, linearIndependent_empty_type, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i _ _ => i.elim0, fun i => i.elim0⟩
  | k + 1, hk => by
    obtain ⟨v, hv, hvL, hv_eq, hv_pos, hv_mono, hv_filt⟩ :=
      exists_filtrationBasis_aux hp L k (Nat.le_of_succ_le hk)
    obtain ⟨u, huL, huW, hmin⟩ := exists_min_outside_span hp L hk v hv
    have hle_prev : ∀ i : Fin k, p (v i) ≤ p u := by
      intro i
      by_contra hlt
      push Not at hlt
      have hu_in := hv_filt i u huL hlt
      have hsub : Submodule.span ℝ (Set.range fun j : Fin i.val =>
          v ⟨j.val, j.isLt.trans i.isLt⟩) ≤ Submodule.span ℝ (Set.range v) :=
        Submodule.span_mono (Set.range_subset_iff.mpr fun j => Set.mem_range_self _)
      exact huW (hsub hu_in)
    have hu_eq : p u = Cslib.ForMathlib.Seminorm.successiveMinimum p L (k + 1) :=
      min_outside_span_eq_successiveMinimum L v hv hvL huL huW hmin hle_prev
    have hu_ne : u ≠ 0 := fun h0 => huW (h0 ▸ Submodule.zero_mem _)
    have hu_pos : 0 < p u :=
      lt_of_le_of_ne (apply_nonneg p u) (Ne.symm (fun h => hu_ne (hp u h)))
    let v' : Fin (k + 1) → E := Fin.snoc v u
    refine ⟨v', linearIndependent_finSnoc.mpr ⟨hv, huW⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases (motive := fun i => v' i ∈ L)
        (by simpa only [v', Fin.snoc_last] using huL) (fun j => ?_) i
      simpa only [v', Fin.snoc_castSucc] using hvL j
    · intro i
      refine Fin.lastCases
        (motive := fun i =>
          p (v' i) = Cslib.ForMathlib.Seminorm.successiveMinimum p L (i.val + 1))
        ?_ (fun j => ?_) i
      · simpa only [v', Fin.snoc_last, Fin.val_last] using hu_eq
      · simpa only [v', Fin.snoc_castSucc, Fin.val_castSucc] using hv_eq j
    · intro i
      refine Fin.lastCases (motive := fun i => 0 < p (v' i)) ?_ (fun j => ?_) i
      · simpa only [v', Fin.snoc_last] using hu_pos
      · simpa only [v', Fin.snoc_castSucc] using hv_pos j
    · intro a b hab
      refine Fin.lastCases (motive := fun a => ∀ b, a ≤ b → p (v' a) ≤ p (v' b))
        (fun b hb => ?_) (fun a' b hab' => ?_) a b hab
      · have hb' : b = Fin.last k := Fin.eq_last_of_not_lt (fun h => hb.not_gt h)
        subst hb'; rfl
      · refine Fin.lastCases (motive := fun b => a'.castSucc ≤ b → p (v' a'.castSucc) ≤ p (v' b))
          (fun _ => ?_) (fun b' hab'' => ?_) b hab'
        · simpa only [v', Fin.snoc_castSucc, Fin.snoc_last] using hle_prev a'
        · simpa only [v', Fin.snoc_castSucc] using hv_mono (Fin.castSucc_le_castSucc_iff.mp hab'')
    · intro i
      refine Fin.lastCases (motive := fun i => ∀ w ∈ L, p w < p (v' i) →
          w ∈ Submodule.span ℝ (Set.range fun j : Fin i.val => v' ⟨j.val, j.isLt.trans i.isLt⟩))
        (fun w hwL hpw => ?_) (fun i' w hwL hpw => ?_) i
      · have hpw' : p w < p u := by simpa only [v', Fin.snoc_last] using hpw
        have hwW : w ∈ Submodule.span ℝ (Set.range v) := by
          by_contra hw_not
          exact hpw'.not_ge (hmin w hwL hw_not)
        have hsub : Set.range v = Set.range fun j : Fin (Fin.last k).val =>
            v' ⟨j.val, j.isLt.trans (Fin.last k).isLt⟩ := by
          ext y
          simp only [Set.mem_range]
          constructor
          · rintro ⟨j, rfl⟩
            exact ⟨⟨j.val, j.isLt⟩, Fin.snoc_castSucc (α := fun _ => E) u v j⟩
          · rintro ⟨j, rfl⟩
            exact ⟨⟨j.val, j.isLt⟩, (Fin.snoc_castSucc (α := fun _ => E) u v ⟨j.val, j.isLt⟩).symm⟩
        rwa [← hsub]
      · have hpw' : p w < p (v i') := by simpa only [v', Fin.snoc_castSucc] using hpw
        have hmem := hv_filt i' w hwL hpw'
        have hsub : (Set.range fun j : Fin i'.val => v ⟨j.val, j.isLt.trans i'.isLt⟩) =
            (Set.range fun j : Fin i'.castSucc.val =>
              v' ⟨j.val, j.isLt.trans i'.castSucc.isLt⟩) := by
          ext y
          simp only [Set.mem_range]
          constructor
          · rintro ⟨j, rfl⟩
            exact ⟨⟨j.val, j.isLt⟩,
              Fin.snoc_castSucc (α := fun _ => E) u v ⟨j.val, j.isLt.trans i'.isLt⟩⟩
          · rintro ⟨j, rfl⟩
            exact ⟨⟨j.val, j.isLt⟩,
              (Fin.snoc_castSucc (α := fun _ => E) u v ⟨j.val, j.isLt.trans i'.isLt⟩).symm⟩
        simpa only [← hsub] using hmem

end SuccessiveMinimum

section Compression

private noncomputable def sliceEquiv (n k : ℕ) :
    (Fin n → ℝ) ≃ᵐ ({j : Fin n // j.val < k} → ℝ) × ({j : Fin n // ¬ j.val < k} → ℝ) :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ => ℝ) (fun j : Fin n => j.val < k)

private lemma sliceEquiv_symm_apply (n k : ℕ) (x : {j : Fin n // j.val < k} → ℝ)
    (z : {j : Fin n // ¬ j.val < k} → ℝ) (j : Fin n) :
    (sliceEquiv n k).symm (x, z) j = if hj : j.val < k then x ⟨j, hj⟩ else z ⟨j, hj⟩ :=
  Equiv.piEquivPiSubtypeProd_symm_apply (fun j : Fin n => j.val < k) (fun _ => ℝ) (x, z) j

private lemma sliceEquiv_fst_apply (n k : ℕ) (y : Fin n → ℝ) (j : {j : Fin n // j.val < k}) :
    (sliceEquiv n k y).1 j = y j.val := rfl

private def sliceFiber (n k : ℕ) (U : Set (Fin n → ℝ))
    (z : {j : Fin n // ¬ j.val < k} → ℝ) : Set ({j : Fin n // j.val < k} → ℝ) :=
  {x | (sliceEquiv n k).symm (x, z) ∈ U}

private noncomputable def sliceCentroid (n k : ℕ) (U : Set (Fin n → ℝ))
    (z : {j : Fin n // ¬ j.val < k} → ℝ) : {j : Fin n // j.val < k} → ℝ :=
  (volume.real (sliceFiber n k U z))⁻¹ • ∫ x in sliceFiber n k U z, x

private noncomputable def compressStep (n k : ℕ) (r : ℝ) (U : Set (Fin n → ℝ)) :
    Set (Fin n → ℝ) :=
  {y | 0 < volume (sliceFiber n k U (sliceEquiv n k y).2) ∧
    (sliceEquiv n k).symm
      (sliceCentroid n k U (sliceEquiv n k y).2 +
        r⁻¹ • ((sliceEquiv n k y).1 - sliceCentroid n k U (sliceEquiv n k y).2),
      (sliceEquiv n k y).2) ∈ U}

private lemma sliceFiber_measurable {n k : ℕ} {U : Set (Fin n → ℝ)} (hU : MeasurableSet U)
    (z : {j : Fin n // ¬ j.val < k} → ℝ) : MeasurableSet (sliceFiber n k U z) :=
  hU.preimage ((sliceEquiv n k).symm.measurable.comp measurable_prodMk_right)

private lemma sliceFiber_isBounded {n k : ℕ} {U : Set (Fin n → ℝ)} (hU : IsBounded U)
    (z : {j : Fin n // ¬ j.val < k} → ℝ) : IsBounded (sliceFiber n k U z) := by
  obtain ⟨R, hR⟩ := hU.subset_closedBall (0 : Fin n → ℝ)
  refine (isBounded_closedBall (x := (0 : {j : Fin n // j.val < k} → ℝ)) (r := max R 0)).subset
    fun x hx => ?_
  have hmem := mem_closedBall_zero_iff.mp (hR hx)
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (le_max_right R 0)]
  intro j
  calc ‖x j‖ = ‖(sliceEquiv n k).symm (x, z) j.val‖ := by
        rw [sliceEquiv_symm_apply]; simp [j.property]
    _ ≤ ‖(sliceEquiv n k).symm (x, z)‖ := norm_le_pi_norm _ _
    _ ≤ R := hmem
    _ ≤ max R 0 := le_max_left R 0

private lemma measurable_volume_sliceFiber {n k : ℕ} {U : Set (Fin n → ℝ)}
    (hU : MeasurableSet U) : Measurable (fun z => volume (sliceFiber n k U z)) := by
  have hpre : MeasurableSet ((sliceEquiv n k).symm ⁻¹' U) :=
    hU.preimage (sliceEquiv n k).symm.measurable
  have heq : (fun z => volume (sliceFiber n k U z)) =
      fun z => ∫⁻ x, ((sliceEquiv n k).symm ⁻¹' U).indicator 1 (x, z) := by
    ext z
    rw [← lintegral_indicator_one (sliceFiber_measurable hU z)]
    refine lintegral_congr fun x => ?_
    change (sliceFiber n k U z).indicator (fun _ => (1 : ℝ≥0∞)) x =
      ((sliceEquiv n k).symm ⁻¹' U).indicator 1 (x, z)
    rfl
  rw [heq]
  exact (Measurable.indicator measurable_const hpre).lintegral_prod_left'

private lemma sliceCentroid_measurable {n k : ℕ} {U : Set (Fin n → ℝ)} (hU : MeasurableSet U) :
    Measurable (sliceCentroid n k U) := by
  have hpre : MeasurableSet ((sliceEquiv n k).symm ⁻¹' U) :=
    hU.preimage (sliceEquiv n k).symm.measurable
  have hint_meas : Measurable (fun z => ∫ x in sliceFiber n k U z, x) := by
    have heq : (fun z => ∫ x in sliceFiber n k U z, x) =
        fun z => ∫ x, ((sliceEquiv n k).symm ⁻¹' U).indicator Prod.fst (x, z) := by
      funext z
      rw [← integral_indicator (sliceFiber_measurable hU z)]
      have h_ind : (fun x => (sliceFiber n k U z).indicator (fun x => x) x) =
          fun x => ((sliceEquiv n k).symm ⁻¹' U).indicator Prod.fst (x, z) := by
        funext x; rfl
      rw [h_ind]
    rw [heq]
    have hfun : Measurable (fun p : ({j : Fin n // j.val < k} → ℝ) ×
        ({j : Fin n // ¬ j.val < k} → ℝ) =>
        ((sliceEquiv n k).symm ⁻¹' U).indicator Prod.fst p) :=
      Measurable.indicator measurable_fst hpre
    exact (hfun.stronglyMeasurable.integral_prod_left').measurable
  refine ((measurable_volume_sliceFiber hU).ennreal_toReal.inv).smul hint_meas

private lemma compressStep_measurable {n k : ℕ} {r : ℝ} {U : Set (Fin n → ℝ)}
    (hU : MeasurableSet U) : MeasurableSet (compressStep n k r U) := by
  have hvol_meas := measurable_volume_sliceFiber (n := n) (k := k) hU
  have hm1 : MeasurableSet {y : Fin n → ℝ | 0 < volume (sliceFiber n k U (sliceEquiv n k y).2)} :=
    measurableSet_lt measurable_const
      (hvol_meas.comp (measurable_snd.comp (sliceEquiv n k).measurable))
  have hc := (sliceCentroid_measurable hU).comp (measurable_snd.comp (sliceEquiv n k).measurable)
  have hx := measurable_fst.comp (sliceEquiv n k).measurable
  have hmap : Measurable (fun y : Fin n → ℝ => (sliceEquiv n k).symm
      (sliceCentroid n k U (sliceEquiv n k y).2 +
        r⁻¹ • ((sliceEquiv n k y).1 - sliceCentroid n k U (sliceEquiv n k y).2),
      (sliceEquiv n k y).2)) :=
    (sliceEquiv n k).symm.measurable.comp
      ((hc.add ((hx.sub hc).const_smul r⁻¹)).prodMk
        (measurable_snd.comp (sliceEquiv n k).measurable))
  exact hm1.inter (hU.preimage hmap)

private lemma volume_eq_lintegral_sliceFiber {n k : ℕ} {S : Set (Fin n → ℝ)}
    (hS : MeasurableSet S) :
    volume S = ∫⁻ z : {j : Fin n // ¬ j.val < k} → ℝ, volume (sliceFiber n k S z) := by
  have hp := volume_preserving_piEquivPiSubtypeProd (fun _ : Fin n => ℝ)
    (fun j : Fin n => j.val < k)
  change MeasurePreserving (sliceEquiv n k) volume volume at hp
  have heq : volume S = (volume.prod volume) ((sliceEquiv n k).symm ⁻¹' S) :=
    (hp.symm.measure_preimage hS.nullMeasurableSet).symm
  rw [heq, Measure.prod_apply_symm (hS.preimage (sliceEquiv n k).symm.measurable)]
  rfl

private lemma compressStep_volume {n k : ℕ} (hk : k ≤ n) {r : ℝ} (hr : 0 < r)
    {U : Set (Fin n → ℝ)} (hU : MeasurableSet U) :
    volume (compressStep n k r U) = ENNReal.ofReal (r ^ k) * volume U := by
  rw [volume_eq_lintegral_sliceFiber (compressStep_measurable hU),
    volume_eq_lintegral_sliceFiber hU,
    ← lintegral_const_mul' (ENNReal.ofReal (r ^ k)) _ ENNReal.ofReal_ne_top]
  · refine lintegral_congr fun z => ?_
    by_cases hz : volume (sliceFiber n k U z) = 0
    · have hempty : sliceFiber n k (compressStep n k r U) z = ∅ := by
        ext x
        have hsimp : (sliceEquiv n k) ((sliceEquiv n k).symm (x, z)) = (x, z) :=
          (sliceEquiv n k).apply_symm_apply (x, z)
        simp only [sliceFiber, compressStep, hsimp, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro hpos
        exact (hz ▸ hpos).false.elim
      rw [hempty, measure_empty, hz, mul_zero]
    · have hpos : 0 < volume (sliceFiber n k U z) := pos_iff_ne_zero.mpr hz
      set c := sliceCentroid n k U z
      have hset : sliceFiber n k (compressStep n k r U) z =
          (c +ᵥ ·) '' ((r • ·) '' ((-c +ᵥ ·) '' sliceFiber n k U z)) := by
        ext x
        have hsimp : (sliceEquiv n k) ((sliceEquiv n k).symm (x, z)) = (x, z) :=
          (sliceEquiv n k).apply_symm_apply (x, z)
        simp only [sliceFiber, compressStep, hsimp, Set.mem_ofPred_eq, Set.mem_image, vadd_eq_add]
        constructor
        · rintro ⟨_, hx⟩
          refine ⟨r • (-c + (c + r⁻¹ • (x - c))), ⟨-c + (c + r⁻¹ • (x - c)),
            ⟨c + r⁻¹ • (x - c), hx, rfl⟩, rfl⟩, ?_⟩
          have h1 : -c + (c + r⁻¹ • (x - c)) = r⁻¹ • (x - c) := by abel
          rw [h1, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
          abel
        · rintro ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
          refine ⟨hpos, ?_⟩
          have h1 : c + r • (-c + w) - c = r • (w - c) := by module
          rw [h1, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
          have h2 : c + (w - c) = w := by abel
          change (sliceEquiv n k).symm (c + (w - c), z) ∈ U
          rw [h2]
          exact hw
      rw [hset, Set.image_vadd, measure_vadd, Set.image_smul, Measure.addHaar_smul,
        Set.image_vadd, measure_vadd, Module.finrank_pi, Fintype.card_subtype]
      have hcard : (Finset.univ.filter fun x : Fin n => x.val < k).card = k := by
        have heq : {x : Fin n // x.val < k} ≃ Fin k :=
          ⟨fun a => ⟨a.val.val, a.property⟩, fun i => ⟨⟨i.val, i.isLt.trans_le hk⟩, i.isLt⟩,
            fun _ => rfl, fun _ => rfl⟩
        rw [← Fintype.card_subtype, Fintype.card_congr heq, Fintype.card_fin]
      rw [hcard, abs_of_pos (pow_pos hr k)]

private lemma compressStep_subset {n k : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    {U : Set (Fin n → ℝ)} (hU_bdd : IsBounded U)
    (hU_conv : ∀ z, Convex ℝ (sliceFiber n k U z)) :
    compressStep n k r U ⊆ U := by
  intro y hy
  rcases hy with ⟨hpos, hw⟩
  set z := (sliceEquiv n k y).2
  set c := sliceCentroid n k U z
  have hc_mem : c ∈ sliceFiber n k U z :=
    interior_subset (centroid_mem_interior_of_convex_bounded (hU_conv z)
      (sliceFiber_isBounded hU_bdd z) hpos)
  set w := c + r⁻¹ • ((sliceEquiv n k y).1 - c)
  have hw_mem : w ∈ sliceFiber n k U z := by simpa [sliceFiber, w, c, z] using hw
  have hy_eq : (sliceEquiv n k y).1 = (1 - r) • c + r • w := by
    simp only [w, smul_add, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul, sub_smul]
    abel
  have hmem : (sliceEquiv n k y).1 ∈ sliceFiber n k U z := by
    rw [hy_eq]
    exact hU_conv z hc_mem hw_mem (sub_nonneg.mpr hr1) hr0.le (by ring)
  change (sliceEquiv n k).symm ((sliceEquiv n k y).1, z) ∈ U at hmem
  simpa [z] using hmem

private lemma compressStep_convex_fiber {n k : ℕ} {r : ℝ} {U : Set (Fin n → ℝ)}
    (hU_conv : ∀ z, Convex ℝ (sliceFiber n k U z)) :
    ∀ z, Convex ℝ (sliceFiber n k (compressStep n k r U) z) := by
  intro z
  by_cases hz : volume (sliceFiber n k U z) = 0
  · have hempty : sliceFiber n k (compressStep n k r U) z = ∅ := by
      ext x
      have hsimp : (sliceEquiv n k) ((sliceEquiv n k).symm (x, z)) = (x, z) :=
        (sliceEquiv n k).apply_symm_apply (x, z)
      simp only [sliceFiber, compressStep, hsimp, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hpos
      exact (hz ▸ hpos).false.elim
    rw [hempty]; exact convex_empty
  · have hpos : 0 < volume (sliceFiber n k U z) := pos_iff_ne_zero.mpr hz
    intro x₁ hx₁ x₂ hx₂ a b ha hb hab
    have hsimp1 : (sliceEquiv n k) ((sliceEquiv n k).symm (x₁, z)) = (x₁, z) :=
      (sliceEquiv n k).apply_symm_apply (x₁, z)
    have hsimp2 : (sliceEquiv n k) ((sliceEquiv n k).symm (x₂, z)) = (x₂, z) :=
      (sliceEquiv n k).apply_symm_apply (x₂, z)
    have hsimp3 : (sliceEquiv n k) ((sliceEquiv n k).symm (a • x₁ + b • x₂, z)) =
        (a • x₁ + b • x₂, z) := (sliceEquiv n k).apply_symm_apply (a • x₁ + b • x₂, z)
    simp only [sliceFiber, compressStep, hsimp1, hsimp2, hsimp3, Set.mem_ofPred_eq] at hx₁ hx₂ ⊢
    refine ⟨hpos, ?_⟩
    set c := sliceCentroid n k U z
    have hcomb : c + r⁻¹ • (a • x₁ + b • x₂ - c) =
        a • (c + r⁻¹ • (x₁ - c)) + b • (c + r⁻¹ • (x₂ - c)) := by
      have hc : c = (a + b) • c := by rw [hab, one_smul]
      conv_lhs => rw [hc]
      module
    change c + r⁻¹ • (a • x₁ + b • x₂ - c) ∈ sliceFiber n k U z
    rw [hcomb]
    exact hU_conv z hx₁.2 hx₂.2 ha hb hab

private lemma sliceEquiv_symm_combine {n k : ℕ} (a b : ℝ) (hab : a + b = 1)
    (x₁ x₂ : {j : Fin n // j.val < k} → ℝ) (z : {j : Fin n // ¬ j.val < k} → ℝ) :
    (sliceEquiv n k).symm (a • x₁ + b • x₂, z) =
      a • (sliceEquiv n k).symm (x₁, z) + b • (sliceEquiv n k).symm (x₂, z) := by
  ext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sliceEquiv_symm_apply]
  split_ifs with hj
  · rfl
  · calc z ⟨j, hj⟩ = (a + b) * z ⟨j, hj⟩ := by rw [hab, one_mul]
      _ = a * z ⟨j, hj⟩ + b * z ⟨j, hj⟩ := add_mul _ _ _

private lemma convex_fiber_pred {n k : ℕ} {U : Set (Fin n → ℝ)}
    (hU_conv : ∀ z, Convex ℝ (sliceFiber n (k + 1) U z)) :
    ∀ z, Convex ℝ (sliceFiber n k U z) := by
  intro z x₁ hx₁ x₂ hx₂ a b ha hb hab
  let z' : {j : Fin n // ¬ j.val < k + 1} → ℝ :=
    fun j => z ⟨j.val, fun h => j.property (Nat.lt_succ_of_lt h)⟩
  let x₁' : {j : Fin n // j.val < k + 1} → ℝ := fun j => (sliceEquiv n k).symm (x₁, z) j.val
  let x₂' : {j : Fin n // j.val < k + 1} → ℝ := fun j => (sliceEquiv n k).symm (x₂, z) j.val
  have h1 : (sliceEquiv n (k + 1)).symm (x₁', z') = (sliceEquiv n k).symm (x₁, z) := by
    ext j
    rw [sliceEquiv_symm_apply, sliceEquiv_symm_apply]
    by_cases hj1 : j.val < k <;> by_cases hj2 : j.val < k + 1 <;>
      simp [x₁', z', sliceEquiv_symm_apply, hj1, hj2]
    omega
  have h2 : (sliceEquiv n (k + 1)).symm (x₂', z') = (sliceEquiv n k).symm (x₂, z) := by
    ext j
    rw [sliceEquiv_symm_apply, sliceEquiv_symm_apply]
    by_cases hj1 : j.val < k <;> by_cases hj2 : j.val < k + 1 <;>
      simp [x₂', z', sliceEquiv_symm_apply, hj1, hj2]
    omega
  have hcomb : (sliceEquiv n (k + 1)).symm (a • x₁' + b • x₂', z') =
      (sliceEquiv n k).symm (a • x₁ + b • x₂, z) := by
    rw [sliceEquiv_symm_combine a b hab, sliceEquiv_symm_combine a b hab, h1, h2]
  change (sliceEquiv n k).symm (a • x₁ + b • x₂, z) ∈ U
  rw [← hcomb]
  exact hU_conv z' (by change (sliceEquiv n (k + 1)).symm (x₁', z') ∈ U; rw [h1]; exact hx₁)
    (by change (sliceEquiv n (k + 1)).symm (x₂', z') ∈ U; rw [h2]; exact hx₂) ha hb hab

private lemma compressStep_diff {n k : ℕ} {r : ℝ} (hr : r ≠ 0) {U : Set (Fin n → ℝ)}
    {y₁ y₂ : Fin n → ℝ} (hy₁ : y₁ ∈ compressStep n k r U) (hy₂ : y₂ ∈ compressStep n k r U)
    (hagree : ∀ j : Fin n, k ≤ j.val → y₁ j = y₂ j) :
    ∃ u₁ ∈ U, ∃ u₂ ∈ U, (∀ j : Fin n, k ≤ j.val → u₁ j = u₂ j) ∧ y₁ - y₂ = r • (u₁ - u₂) := by
  have hz : (sliceEquiv n k y₁).2 = (sliceEquiv n k y₂).2 := by
    ext j
    exact hagree j.val (Nat.le_of_not_lt j.property)
  set z := (sliceEquiv n k y₁).2
  set c := sliceCentroid n k U z
  let u₁ := (sliceEquiv n k).symm (c + r⁻¹ • ((sliceEquiv n k y₁).1 - c), z)
  let u₂ := (sliceEquiv n k).symm (c + r⁻¹ • ((sliceEquiv n k y₂).1 - c), z)
  refine ⟨u₁, hy₁.2, u₂, ?_, ?_, ?_⟩
  · have h2 := hy₂.2
    simpa only [z, ← hz] using h2
  · intro j hj
    have hnj : ¬ j.val < k := Nat.not_lt.mpr hj
    simp [u₁, u₂, sliceEquiv_symm_apply, hnj]
  · ext j
    simp only [u₁, u₂, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sliceEquiv_symm_apply]
    by_cases hj : j.val < k
    · simp only [hj, dite_true, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        sliceEquiv_fst_apply]
      field_simp [hr]
      ring
    · have h0 : y₁ j - y₂ j = 0 := sub_eq_zero.mpr (hagree j (Nat.le_of_not_lt hj))
      simp [hj, h0]

private noncomputable def compressChain (n : ℕ) (lam : Fin n → ℝ) (U₀ : Set (Fin n → ℝ)) :
    ℕ → Set (Fin n → ℝ)
  | 0 => U₀
  | d + 1 =>
      if h : d + 1 < n then
        compressStep n (n - (d + 1))
          (lam ⟨n - (d + 1) - 1, by omega⟩ / lam ⟨n - (d + 1), by omega⟩)
          (compressChain n lam U₀ d)
      else compressChain n lam U₀ d

private lemma compressChain_props {n : ℕ} (hn : 0 < n) {p' : Seminorm ℝ (Fin n → ℝ)}
    (hp' : ∀ y, p' y = 0 → y = 0) {lam : Fin n → ℝ} (hlam_pos : ∀ i, 0 < lam i)
    (hlam_mono : Monotone lam) (d : ℕ) (hd : d < n) :
    let U₀ := {y : Fin n → ℝ | p' y < lam ⟨n - 1, Nat.pred_lt hn.ne'⟩ / 2}
    MeasurableSet (compressChain n lam U₀ d) ∧
      IsBounded (compressChain n lam U₀ d) ∧
      (∀ z, Convex ℝ (sliceFiber n (n - d) (compressChain n lam U₀ d) z)) := by
  intro U₀
  induction d with
  | zero =>
    have hcont := seminorm_continuous_of_finiteDimensional p'
    refine ⟨(isOpen_lt hcont continuous_const).measurableSet, ?_, ?_⟩
    · exact (seminorm_ball_isBounded hp' (lam ⟨n - 1, Nat.pred_lt hn.ne'⟩ / 2)).subset
        fun y (hy : p' y < _) => le_of_lt hy
    · intro z x₁ hx₁ x₂ hx₂ a b ha hb hab
      change (sliceEquiv n (n - 0)).symm (a • x₁ + b • x₂, z) ∈ U₀
      rw [sliceEquiv_symm_combine a b hab]
      exact seminorm_lt_convex p' _ hx₁ hx₂ ha hb hab
  | succ d ih =>
    obtain ⟨hm, hbdd, hconv⟩ := ih (Nat.lt_of_succ_lt hd)
    simp only [compressChain, hd, ↓reduceDIte]
    have hsub_eq : n - d = n - (d + 1) + 1 := by omega
    rw [hsub_eq] at hconv
    have hconv_pred := convex_fiber_pred hconv
    set r := lam ⟨n - (d + 1) - 1, by omega⟩ / lam ⟨n - (d + 1), by omega⟩
    have hr0 : 0 < r := div_pos (hlam_pos _) (hlam_pos _)
    have hr1 : r ≤ 1 := (div_le_one (hlam_pos _)).mpr (hlam_mono (Fin.mk_le_mk.mpr (by omega)))
    refine ⟨compressStep_measurable hm, ?_, compressStep_convex_fiber hconv_pred⟩
    exact hbdd.subset (compressStep_subset hr0 hr1 hbdd hconv_pred)

private lemma compressChain_mono {n : ℕ} (hn : 0 < n) {p' : Seminorm ℝ (Fin n → ℝ)}
    (hp' : ∀ y, p' y = 0 → y = 0) {lam : Fin n → ℝ} (hlam_pos : ∀ i, 0 < lam i)
    (hlam_mono : Monotone lam) {d₁ d₂ : ℕ} (h12 : d₁ ≤ d₂) (hd₂ : d₂ < n) :
    let U₀ := {y : Fin n → ℝ | p' y < lam ⟨n - 1, Nat.pred_lt hn.ne'⟩ / 2}
    compressChain n lam U₀ d₂ ⊆ compressChain n lam U₀ d₁ := by
  intro U₀
  induction d₂ with
  | zero =>
    obtain rfl : d₁ = 0 := Nat.le_zero.mp h12
    exact Subset.rfl
  | succ d ih =>
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · exact Subset.rfl
    · have hd1 : d₁ ≤ d := Nat.lt_succ_iff.mp hlt
      obtain ⟨_, hbdd, hconv⟩ :=
        compressChain_props hn hp' hlam_pos hlam_mono d (Nat.lt_of_succ_lt hd₂)
      have hsub_eq : n - d = n - (d + 1) + 1 := by omega
      rw [hsub_eq] at hconv
      have hconv_pred := convex_fiber_pred hconv
      set r := lam ⟨n - (d + 1) - 1, by omega⟩ / lam ⟨n - (d + 1), by omega⟩
      have hr0 : 0 < r := div_pos (hlam_pos _) (hlam_pos _)
      have hr1 : r ≤ 1 := (div_le_one (hlam_pos _)).mpr (hlam_mono (Fin.mk_le_mk.mpr (by omega)))
      have hstep : compressChain n lam U₀ (d + 1) ⊆ compressChain n lam U₀ d := by
        simp only [compressChain, hd₂, ↓reduceDIte]
        exact compressStep_subset hr0 hr1 hbdd hconv_pred
      exact hstep.trans (ih hd1 (Nat.lt_of_succ_lt hd₂))

private lemma compressChain_diff {n : ℕ} (hn : 0 < n) {p' : Seminorm ℝ (Fin n → ℝ)}
    {lam : Fin n → ℝ} (hlam_pos : ∀ i, 0 < lam i) (d : ℕ) (hd : d < n) :
    let U₀ := {y : Fin n → ℝ | p' y < lam ⟨n - 1, Nat.pred_lt hn.ne'⟩ / 2}
    ∀ {y₁ y₂ : Fin n → ℝ}, y₁ ∈ compressChain n lam U₀ d → y₂ ∈ compressChain n lam U₀ d →
      (∀ j : Fin n, n - d ≤ j.val → y₁ j = y₂ j) →
      p' (y₁ - y₂) < lam ⟨n - d - 1, by omega⟩ := by
  intro U₀
  induction d with
  | zero =>
    intro y₁ y₂ hy₁ hy₂ _
    simp only [compressChain, U₀, Set.mem_ofPred_eq] at hy₁ hy₂
    have htri : p' (y₁ - y₂) ≤ p' y₁ + p' y₂ := by
      simpa only [sub_eq_add_neg, map_neg_eq_map] using map_add_le_add p' y₁ (-y₂)
    calc p' (y₁ - y₂) ≤ p' y₁ + p' y₂ := htri
      _ < lam ⟨n - 1, Nat.pred_lt hn.ne'⟩ / 2 + lam ⟨n - 1, Nat.pred_lt hn.ne'⟩ / 2 :=
          add_lt_add hy₁ hy₂
      _ = lam ⟨n - 0 - 1, by omega⟩ := by
          have hidx : lam ⟨n - 1, Nat.pred_lt hn.ne'⟩ = lam ⟨n - 0 - 1, by omega⟩ :=
            congrArg lam (Fin.ext rfl)
          rw [← hidx]; ring_nf
  | succ d ih =>
    intro y₁ y₂ hy₁ hy₂ hagree
    simp only [compressChain, hd, ↓reduceDIte] at hy₁ hy₂
    set r := lam ⟨n - (d + 1) - 1, by omega⟩ / lam ⟨n - (d + 1), by omega⟩
    have hr0 : 0 < r := div_pos (hlam_pos _) (hlam_pos _)
    obtain ⟨u₁, hu₁, u₂, hu₂, huagree, hdiff⟩ := compressStep_diff hr0.ne' hy₁ hy₂ hagree
    have hlt := ih (Nat.lt_of_succ_lt hd) hu₁ hu₂ fun j hj => huagree j (by omega)
    have heq_idx : (⟨n - d - 1, by omega⟩ : Fin n) = ⟨n - (d + 1), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [heq_idx] at hlt
    rw [hdiff, map_smul_eq_mul, Real.norm_of_nonneg hr0.le]
    calc r * p' (u₁ - u₂) < r * lam ⟨n - (d + 1), by omega⟩ := mul_lt_mul_of_pos_left hlt hr0
      _ = lam ⟨n - (d + 1) - 1, by omega⟩ := div_mul_cancel₀ _ (hlam_pos _).ne'

private lemma compressChain_volume {n : ℕ} (hn : 0 < n) {p' : Seminorm ℝ (Fin n → ℝ)}
    (hp' : ∀ y, p' y = 0 → y = 0) {lam : Fin n → ℝ} (hlam_pos : ∀ i, 0 < lam i)
    (hlam_mono : Monotone lam) (d : ℕ) (hd : d < n) :
    let U₀ := {y : Fin n → ℝ | p' y < lam ⟨n - 1, Nat.pred_lt hn.ne'⟩ / 2}
    volume (compressChain n lam U₀ d) =
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n * lam ⟨n - d - 1, by omega⟩ ^ (n - d) *
        ∏ i : Fin n with n - d ≤ i.val, lam i) * volume {y : Fin n → ℝ | p' y < 1} := by
  intro U₀
  induction d with
  | zero =>
    have hU₀ : U₀ = (lam ⟨n - 1, Nat.pred_lt hn.ne'⟩ / 2) • {y : Fin n → ℝ | p' y < 1} := by
      ext y
      have hc : 0 < lam ⟨n - 1, Nat.pred_lt hn.ne'⟩ / 2 := half_pos (hlam_pos _)
      simp only [U₀, Set.mem_smul_set, Set.mem_ofPred_eq]
      constructor
      · intro hy
        refine ⟨(lam ⟨n - 1, Nat.pred_lt hn.ne'⟩ / 2)⁻¹ • y, ?_, ?_⟩
        · rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le),
            inv_mul_lt_one₀ hc]
          exact hy
        · rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
      · rintro ⟨w, hw, rfl⟩
        rw [map_smul_eq_mul, Real.norm_of_nonneg hc.le]
        exact (mul_lt_mul_of_pos_left hw hc).trans_eq (mul_one _)
    rw [compressChain, hU₀, Measure.addHaar_smul, Module.finrank_pi, Fintype.card_fin]
    have hfilter : (Finset.univ.filter fun i : Fin n => n - 0 ≤ i.val) = ∅ := by
      ext i; simp [i.isLt.not_ge]
    rw [hfilter, Finset.prod_empty, mul_one]
    have hpos : 0 < (lam ⟨n - 1, Nat.pred_lt hn.ne'⟩ / 2) ^ n := pow_pos (half_pos (hlam_pos _)) n
    have hidx : lam ⟨n - 0 - 1, by omega⟩ = lam ⟨n - 1, Nat.pred_lt hn.ne'⟩ :=
      congrArg lam (Fin.ext rfl)
    rw [hidx, abs_of_pos hpos, div_eq_mul_inv, mul_comm _ (2 : ℝ)⁻¹, mul_pow, Nat.sub_zero]
  | succ d ih =>
    have hm := (compressChain_props hn hp' hlam_pos hlam_mono d (Nat.lt_of_succ_lt hd)).1
    have hr : 0 < lam ⟨n - (d + 1) - 1, by omega⟩ / lam ⟨n - (d + 1), by omega⟩ :=
      div_pos (hlam_pos _) (hlam_pos _)
    simp only [compressChain, hd, ↓reduceDIte]
    rw [compressStep_volume (Nat.sub_le n (d + 1)) hr hm, ih (Nat.lt_of_succ_lt hd),
      ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hr.le _)]
    congr 2
    have hprod_split : (∏ i : Fin n with n - (d + 1) ≤ i.val, lam i) =
        lam ⟨n - (d + 1), by omega⟩ * ∏ i : Fin n with n - d ≤ i.val, lam i := by
      have hset : (Finset.univ.filter fun i : Fin n => n - (d + 1) ≤ i.val) =
          insert ⟨n - (d + 1), by omega⟩ (Finset.univ.filter fun i : Fin n => n - d ≤ i.val) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotmem : (⟨n - (d + 1), by omega⟩ : Fin n) ∉
          (Finset.univ.filter fun i : Fin n => n - d ≤ i.val) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      rw [hset, Finset.prod_insert hnotmem]
    have hpow_sub : n - d = (n - (d + 1)) + 1 := by omega
    have hlam_pow : lam ⟨n - d - 1, by omega⟩ = lam ⟨n - (d + 1), by omega⟩ :=
      congrArg lam (Fin.ext (by dsimp; omega))
    have heq_pow : lam ⟨n - d - 1, by omega⟩ ^ (n - d) =
        lam ⟨n - (d + 1), by omega⟩ ^ (n - (d + 1) + 1) := by
      rw [hlam_pow, hpow_sub]
    rw [hprod_split, heq_pow]
    have hne : lam ⟨n - (d + 1), by omega⟩ ≠ 0 := (hlam_pos _).ne'
    calc (lam ⟨n - (d + 1) - 1, by omega⟩ / lam ⟨n - (d + 1), by omega⟩) ^ (n - (d + 1)) *
          ((2 : ℝ)⁻¹ ^ n * lam ⟨n - (d + 1), by omega⟩ ^ (n - (d + 1) + 1) *
            ∏ i : Fin n with n - d ≤ i.val, lam i)
        = (2 : ℝ)⁻¹ ^ n * lam ⟨n - (d + 1) - 1, by omega⟩ ^ (n - (d + 1)) *
            (lam ⟨n - (d + 1), by omega⟩ ^ (n - (d + 1)) *
              (lam ⟨n - (d + 1), by omega⟩ ^ (n - (d + 1)))⁻¹ * lam ⟨n - (d + 1), by omega⟩) *
            ∏ i : Fin n with n - d ≤ i.val, lam i := by
          rw [div_pow, inv_pow, pow_succ]; ring
      _ = (2 : ℝ)⁻¹ ^ n * lam ⟨n - (d + 1) - 1, by omega⟩ ^ (n - (d + 1)) *
            (lam ⟨n - (d + 1), by omega⟩ * ∏ i : Fin n with n - d ≤ i.val, lam i) := by
          rw [mul_inv_cancel₀ (pow_ne_zero _ hne), one_mul]; ring

end Compression

section MainTheorem

private lemma seminorm_measure_le_eq_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (p : Seminorm ℝ E) :
    μ {x : E | p x ≤ 1} = μ {x : E | p x < 1} := by
  have hsub : {x : E | p x < 1} ⊆ {x : E | p x ≤ 1} := fun _ (hx : p _ < 1) => le_of_lt hx
  have hdiff : {x : E | p x ≤ 1} \ {x : E | p x < 1} ⊆ frontier {x : E | p x ≤ 1} := by
    intro x ⟨hx_le, hx_nlt⟩
    refine ⟨subset_closure hx_le, ?_⟩
    rw [mem_interior_iff_mem_nhds]
    intro hnhds
    have hcont : Continuous (fun t : ℝ => t • x) := continuous_id.smul continuous_const
    have h1 : (fun t : ℝ => t • x) 1 = x := one_smul ℝ x
    have hmem : ∀ᶠ t in 𝓝 (1 : ℝ), (t • x) ∈ {y : E | p y ≤ 1} :=
      hcont.continuousAt.tendsto (by simpa only [h1] using hnhds)
    rw [Metric.eventually_nhds_iff] at hmem
    obtain ⟨δ, hδ_pos, hδ⟩ := hmem
    have hpx1 : p x = 1 := le_antisymm hx_le (not_lt.mp hx_nlt)
    have hmem_t : p ((1 + δ / 2) • x) ≤ 1 := by
      apply hδ
      rw [Real.dist_eq]
      simp [abs_of_pos (half_pos hδ_pos), hδ_pos]
    rw [map_smul_eq_mul, Real.norm_of_nonneg (by linarith), hpx1, mul_one] at hmem_t
    linarith
  refine le_antisymm ?_ (measure_mono hsub)
  calc μ {x : E | p x ≤ 1} ≤ μ ({x : E | p x < 1} ∪ frontier {x : E | p x ≤ 1}) :=
        measure_mono fun x hx => by
          by_cases h : p x < 1
          · exact Or.inl h
          · exact Or.inr (hdiff ⟨hx, h⟩)
    _ ≤ μ {x : E | p x < 1} + μ (frontier {x : E | p x ≤ 1}) := measure_union_le _ _
    _ = μ {x : E | p x < 1} := by rw [(seminorm_le_convex p 1).addHaar_frontier μ, add_zero]

/-- A full-rank discrete lattice in a finite-dimensional real normed space admits `finrank ℝ E`
linearly independent lattice vectors attaining the seminorm successive minima. -/
public theorem Cslib.ForMathlib.Seminorm.exists_linearIndependent_eq_successiveMinimum
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (p : Seminorm ℝ E) (hp : ∀ x : E, p x = 0 → x = 0) (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ v : Fin (Module.finrank ℝ E) → E, LinearIndependent ℝ v ∧ (∀ i, v i ∈ L) ∧
      (∀ i, p (v i) = Cslib.ForMathlib.Seminorm.successiveMinimum p L (i.val + 1)) ∧
      Monotone (fun i => p (v i)) := by
  obtain ⟨v, hv, hvL, hv_eq, _, hv_mono, _⟩ :=
    exists_filtrationBasis_aux hp L (Module.finrank ℝ E) le_rfl
  exact ⟨v, hv, hvL, hv_eq, hv_mono⟩

private lemma map_linearEquiv_addHaar_eq_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {n : ℕ} (e : E ≃ₗ[ℝ] (Fin n → ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : Set (Fin n → ℝ), MeasurableSet s →
      μ.real (e ⁻¹' s) = c * volume.real s := by
  let ec := e.toContinuousLinearEquiv
  let μ' : Measure (Fin n → ℝ) := Measure.map ec μ
  have hμ'_haar : μ'.IsAddHaarMeasure := Measure.isAddHaarMeasure_map μ ec.toAddMonoidHom
    ec.continuous ec.surjective (isProperMap_iff_tendsto_cocompact.mp ec.toHomeomorph.isProperMap).2
  let K₀ : TopologicalSpace.PositiveCompacts (Fin n → ℝ) :=
    ⟨⟨Metric.closedBall (0 : Fin n → ℝ) 1, isCompact_closedBall (0 : Fin n → ℝ) 1⟩, by
      rw [interior_closedBall (0 : Fin n → ℝ) one_ne_zero]; exact ⟨0, mem_ball_self zero_lt_one⟩⟩
  have hμ' := Measure.addHaarMeasure_unique μ' K₀
  have hvol := Measure.addHaarMeasure_unique (volume : Measure (Fin n → ℝ)) K₀
  have hμ'_pos : 0 < μ' K₀ :=
    (IsOpen.measure_pos μ' isOpen_interior K₀.interior_nonempty).trans_le
      (measure_mono interior_subset)
  have hvol_pos : 0 < volume (K₀ : Set (Fin n → ℝ)) :=
    (IsOpen.measure_pos volume isOpen_interior K₀.interior_nonempty).trans_le
      (measure_mono interior_subset)
  have hμ'_ne : μ' K₀ ≠ ∞ := K₀.isCompact.measure_lt_top.ne
  have hvol_ne : volume (K₀ : Set (Fin n → ℝ)) ≠ ∞ := K₀.isCompact.measure_lt_top.ne
  refine ⟨μ'.real K₀ / volume.real (K₀ : Set (Fin n → ℝ)),
    div_pos (ENNReal.toReal_pos hμ'_pos.ne' hμ'_ne) (ENNReal.toReal_pos hvol_pos.ne' hvol_ne),
    fun s hs => ?_⟩
  have h1 : μ.real (e ⁻¹' s) = μ'.real s := by
    change μ.real (ec ⁻¹' s) = (Measure.map ec μ).real s
    rw [measureReal_def, measureReal_def, Measure.map_apply ec.continuous.measurable hs]
  have h2 : μ'.real s = μ'.real K₀ * (Measure.addHaarMeasure K₀).real s := by
    conv_lhs => rw [hμ']
    simp [measureReal_def, ENNReal.toReal_mul]
  have h3 : volume.real s =
      volume.real (K₀ : Set (Fin n → ℝ)) * (Measure.addHaarMeasure K₀).real s := by
    conv_lhs => rw [hvol]
    simp [measureReal_def, ENNReal.toReal_mul]
  rw [h1, h2, h3]
  have hv_ne : volume.real (K₀ : Set (Fin n → ℝ)) ≠ 0 :=
    (ENNReal.toReal_pos hvol_pos.ne' hvol_ne).ne'
  field_simp [hv_ne]

/-- **Minkowski's Second Theorem** for a definite seminorm `p` on a finite-dimensional real normed
space `E` and a full `ℤ`-lattice `L`:
`(∏ i : Fin (Module.finrank ℝ E), Cslib.ForMathlib.Seminorm.successiveMinimum p L (i + 1)) *`
`μ.real {x | p x ≤ 1} ≤ 2 ^ (Module.finrank ℝ E) * ZLattice.covolume L μ`. -/
public theorem Cslib.ForMathlib.Seminorm.prod_successiveMinimum_mul_volume_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (p : Seminorm ℝ E) (hp : ∀ x : E, p x = 0 → x = 0)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure] :
    (∏ i : Fin (Module.finrank ℝ E),
        Cslib.ForMathlib.Seminorm.successiveMinimum p L (i.val + 1)) *
      μ.real {x : E | p x ≤ 1} ≤
      (2 : ℝ) ^ (Module.finrank ℝ E) * ZLattice.covolume L μ := by
  by_cases hn0 : Module.finrank ℝ E = 0
  · rw [hn0, pow_zero, one_mul, Fin.prod_univ_zero, one_mul]
    have : Subsingleton E := Module.finrank_zero_iff.mp hn0
    let b₀ := Module.Free.chooseBasis ℤ L
    rw [ZLattice.covolume_eq_measure_fundamentalDomain L μ (ZLattice.isAddFundamentalDomain b₀ μ)]
    have hball : {x : E | p x ≤ 1} = Set.univ := Set.eq_univ_iff_forall.mpr fun x => by
      simp [Subsingleton.elim x 0]
    have hdom : ZSpan.fundamentalDomain (Module.Basis.ofZLatticeBasis ℝ L b₀) = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun x => by
        rw [Subsingleton.elim x 0, ZSpan.mem_fundamentalDomain]
        intro i; simp
    rw [hball, hdom]
  generalize hn_def : Module.finrank ℝ E = n at hn0 ⊢
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  obtain ⟨v, hv, hvL, hv_eq, hv_pos, hv_mono, hv_filt⟩ :=
    exists_filtrationBasis_aux hp L n hn_def.ge
  have htop : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    rw [top_le_iff]
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hv, Fintype.card_fin, hn_def]
  let b : Module.Basis (Fin n) ℝ E := Module.Basis.mk hv htop
  let e : E ≃ₗ[ℝ] (Fin n → ℝ) := b.equivFun
  let p' : Seminorm ℝ (Fin n → ℝ) := p.comp e.symm.toLinearMap
  have hp' : ∀ y, p' y = 0 → y = 0 := fun y hy => by
    have he := hp (e.symm y) hy
    simpa only [LinearEquiv.symm_apply_eq, map_zero] using he
  let lam : Fin n → ℝ := fun i => p (v i)
  have hlam_eq :
      (∏ i : Fin n, Cslib.ForMathlib.Seminorm.successiveMinimum p L (i.val + 1)) =
        ∏ i : Fin n, lam i :=
    Finset.prod_congr rfl fun i _ => (hv_eq i).symm
  rw [hlam_eq]
  let U₀ : Set (Fin n → ℝ) := {y | p' y < lam ⟨n - 1, Nat.pred_lt hn.ne'⟩ / 2}
  let Ω' := compressChain n lam U₀ (n - 1)
  have hΩ'_vol := compressChain_volume hn hp' hv_pos hv_mono (n - 1) (Nat.pred_lt hn.ne')
  have hΩ'_meas := (compressChain_props hn hp' hv_pos hv_mono (n - 1) (Nat.pred_lt hn.ne')).1
  have hB'_meas : MeasurableSet {y : Fin n → ℝ | p' y < 1} :=
    (isOpen_lt (seminorm_continuous_of_finiteDimensional p') continuous_const).measurableSet
  have hprod_fin : lam ⟨n - (n - 1) - 1, by have := Nat.sub_le n (n - 1); omega⟩ ^ (n - (n - 1)) *
      (∏ i : Fin n with n - (n - 1) ≤ i.val, lam i) = ∏ i : Fin n, lam i := by
    have hn1 : n - (n - 1) = 1 := Nat.sub_sub_self hn
    have hsplit := Finset.mul_prod_erase Finset.univ lam (Finset.mem_univ (⟨0, hn⟩ : Fin n))
    have hfilt : Finset.univ.erase (⟨0, hn⟩ : Fin n) =
        Finset.univ.filter fun i : Fin n => 1 ≤ i.val := by
      ext i; simp only [Finset.mem_erase, Finset.mem_univ, Finset.mem_filter, true_and, ne_eq,
        Fin.ext_iff]
      exact ⟨fun ⟨hne, _⟩ => Nat.pos_of_ne_zero hne, fun h => ⟨Nat.ne_of_gt h, trivial⟩⟩
    have heq_lam : lam ⟨n - (n - 1) - 1, by have := Nat.sub_le n (n - 1); omega⟩ = lam ⟨0, hn⟩ :=
      congrArg lam (Fin.ext (by dsimp; omega))
    rw [heq_lam, hn1, pow_one]
    change lam ⟨0, hn⟩ * ∏ i : Fin n with 1 ≤ i.val, lam i = ∏ i : Fin n, lam i
    rw [← hfilt, hsplit]
  have hΩ'_vol_real : volume.real Ω' =
      ((2 : ℝ)⁻¹ ^ n * ∏ i : Fin n, lam i) * volume.real {y : Fin n → ℝ | p' y < 1} := by
    rw [measureReal_def, hΩ'_vol, mul_assoc, hprod_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal]
    · rfl
    · exact mul_nonneg (pow_nonneg (by norm_num) n) (Finset.prod_nonneg fun i _ => (hv_pos i).le)
  let ec := e.toContinuousLinearEquiv
  obtain ⟨c, hc_pos, hc_eq⟩ := map_linearEquiv_addHaar_eq_smul μ e
  let Ω : Set E := e ⁻¹' Ω'
  have hΩ_meas : MeasurableSet Ω := hΩ'_meas.preimage ec.continuous.measurable
  have hΩ_vol : μ.real Ω = c * volume.real Ω' := hc_eq Ω' hΩ'_meas
  have hB_pre : e ⁻¹' {y : Fin n → ℝ | p' y < 1} = {x : E | p x < 1} := by
    ext x; simp [p']
  have hB_vol : μ.real {x : E | p x < 1} = c * volume.real {y : Fin n → ℝ | p' y < 1} := by
    rw [← hB_pre]; exact hc_eq _ hB'_meas
  have hdisj : ∀ x y : L, x ≠ y → Disjoint ((x : E) +ᵥ Ω) ((y : E) +ᵥ Ω) := by
    intro l₁ l₂ hne
    rw [Set.disjoint_left]
    rintro z ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hz2⟩
    simp only [vadd_eq_add] at hz2
    have hdiff_in : x₁ - x₂ ∈ L := by
      have heq : x₁ - x₂ = (l₂ : E) - (l₁ : E) := by
        rw [sub_eq_sub_iff_add_eq_add, add_comm x₁ (l₁ : E), add_comm (l₂ : E) x₂] at *
        exact hz2.symm
      rw [heq]; exact L.sub_mem l₂.property l₁.property
    have hy_diff : ∀ d : ℕ, d ≤ n → ∀ j : Fin n, n - d ≤ j.val → e x₁ j = e x₂ j := by
      intro d hd
      induction d with
      | zero => intro j hj; exact False.elim (hj.not_gt (by omega))
      | succ d ih =>
        intro j hj
        have hagree_d : ∀ m : Fin n, n - d ≤ m.val → e x₁ m = e x₂ m :=
          ih (Nat.le_of_succ_le hd)
        have hd_lt : d < n := hd
        have hx₁_d : e x₁ ∈ compressChain n lam U₀ d :=
          compressChain_mono hn hp' hv_pos hv_mono (Nat.le_sub_one_of_lt hd_lt)
            (Nat.pred_lt hn.ne') hx₁
        have hx₂_d : e x₂ ∈ compressChain n lam U₀ d :=
          compressChain_mono hn hp' hv_pos hv_mono (Nat.le_sub_one_of_lt hd_lt)
            (Nat.pred_lt hn.ne') hx₂
        have hlt := compressChain_diff hn hv_pos d hd_lt hx₁_d hx₂_d hagree_d
        have hpx : p (x₁ - x₂) < p (v ⟨n - d - 1, by omega⟩) := by
          have hp_eq : p' (e x₁ - e x₂) = p (x₁ - x₂) := by simp [p', ← map_sub]
          simpa only [hp_eq] using hlt
        have hmem_span := hv_filt ⟨n - d - 1, by omega⟩ (x₁ - x₂) hdiff_in hpx
        have hker : Submodule.span ℝ (Set.range fun t : Fin (n - d - 1) =>
            v ⟨t.val, t.isLt.trans (by omega)⟩) ≤ LinearMap.ker (b.coord j) := by
          rw [Submodule.span_le]
          rintro _ ⟨t, rfl⟩
          have hvt : v ⟨t.val, t.isLt.trans (by omega)⟩ = b ⟨t.val, t.isLt.trans (by omega)⟩ :=
            (Module.Basis.mk_apply hv htop _).symm
          dsimp only
          rw [SetLike.mem_coe, LinearMap.mem_ker, hvt, b.coord_apply, b.repr_self,
            Finsupp.single_apply]
          have hne_idx : (⟨t.val, t.isLt.trans (by omega)⟩ : Fin n) ≠ j := by
            intro heq; have : t.val = j.val := congrArg Fin.val heq; omega
          simp [hne_idx.symm]
        have he0 : e (x₁ - x₂) j = 0 := by simpa [e, b.equivFun_apply] using hker hmem_span
        rw [map_sub, Pi.sub_apply, sub_eq_zero] at he0
        exact he0
    have hx_eq : x₁ = x₂ :=
      e.injective (funext fun j => hy_diff n le_rfl j (by rw [Nat.sub_self]; exact Nat.zero_le _))
    have hl_eq : (l₁ : E) = (l₂ : E) := by
      rw [← hx_eq] at hz2
      exact add_right_cancel hz2.symm
    exact hne (Subtype.ext hl_eq)
  have hcov_le : μ.real Ω ≤ ZLattice.covolume L μ := by
    have : MeasurableVAdd L E := (inferInstance : MeasurableVAdd L.toAddSubgroup E)
    have : VAddInvariantMeasure L E μ := (inferInstance : VAddInvariantMeasure L.toAddSubgroup E μ)
    let b₀ := Module.Free.chooseBasis ℤ L
    let F := ZSpan.fundamentalDomain (Module.Basis.ofZLatticeBasis ℝ L b₀)
    have hdom := ZLattice.isAddFundamentalDomain b₀ μ
    rw [ZLattice.covolume_eq_measure_fundamentalDomain L μ hdom]
    have hnot_lt : ¬ μ F < μ Ω := by
      intro hlt
      obtain ⟨l₁, l₂, hne, hnot⟩ := MeasureTheory.exists_pair_mem_lattice_not_disjoint_vadd
        hdom hΩ_meas.nullMeasurableSet hlt
      exact hnot (hdisj l₁ l₂ hne)
    have hF_fin : μ F ≠ ∞ := (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne
    exact ENNReal.toReal_mono hF_fin (le_of_not_gt hnot_lt)
  have hmeas_eq : μ.real {x : E | p x ≤ 1} = μ.real {x : E | p x < 1} := by
    rw [measureReal_def, measureReal_def, seminorm_measure_le_eq_lt μ p]
  rw [hmeas_eq, hB_vol]
  calc (∏ i : Fin n, lam i) * (c * volume.real {y : Fin n → ℝ | p' y < 1})
      = (2 : ℝ) ^ n * (c * (((2 : ℝ)⁻¹ ^ n * ∏ i : Fin n, lam i) *
          volume.real {y : Fin n → ℝ | p' y < 1})) := by
        have h2 : (2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ n = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
        calc (∏ i : Fin n, lam i) * (c * volume.real {y : Fin n → ℝ | p' y < 1})
            = 1 * ((∏ i : Fin n, lam i) * (c * volume.real {y : Fin n → ℝ | p' y < 1})) :=
              (one_mul _).symm
          _ = ((2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ n) *
                ((∏ i : Fin n, lam i) * (c * volume.real {y : Fin n → ℝ | p' y < 1})) := by
              rw [h2]
          _ = (2 : ℝ) ^ n * (c * (((2 : ℝ)⁻¹ ^ n * ∏ i : Fin n, lam i) *
                volume.real {y : Fin n → ℝ | p' y < 1})) := by ring
    _ = (2 : ℝ) ^ n * μ.real Ω := by rw [← hΩ'_vol_real, ← hΩ_vol]
    _ ≤ (2 : ℝ) ^ n * ZLattice.covolume L μ :=
        mul_le_mul_of_nonneg_left hcov_le (pow_nonneg zero_le_two n)

private lemma prod_le_prod_of_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

/-- **Minkowski's Second Theorem** for the norm closed unit ball and `ZLattice.successiveMinimum`.
-/
public theorem Cslib.ForMathlib.ZLattice.prod_successiveMinimum_mul_volume_closedBall_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure] :
    (∏ i : Fin (Module.finrank ℝ E), ZLattice.successiveMinimum L (i.val + 1)) *
        μ.real (Metric.closedBall (0 : E) 1) ≤
      (2 : ℝ) ^ (Module.finrank ℝ E) * ZLattice.covolume L μ := by
  have hp : ∀ x : E, (normSeminorm ℝ E) x = 0 → x = 0 := fun x hx => norm_eq_zero.mp hx
  have hmain :=
    Cslib.ForMathlib.Seminorm.prod_successiveMinimum_mul_volume_le (normSeminorm ℝ E) hp L μ
  have hball : {x : E | (normSeminorm ℝ E) x ≤ 1} = Metric.closedBall (0 : E) 1 := by
    ext x; simp [Metric.mem_closedBall, dist_zero_right]
  rw [hball] at hmain
  obtain ⟨v, hv, hvL, hv_eq, _, hv_mono, _⟩ :=
    exists_filtrationBasis_aux hp L (Module.finrank ℝ E) le_rfl
  have hle : ∀ i : Fin (Module.finrank ℝ E),
      ZLattice.successiveMinimum L (i.val + 1) ≤
        Cslib.ForMathlib.Seminorm.successiveMinimum (normSeminorm ℝ E) L (i.val + 1) := by
    intro i
    let v' : Fin (i.val + 1) → E := fun j => v ⟨j.val, by omega⟩
    have hv' : LinearIndependent ℝ v' := hv.comp _ fun a b hab => Fin.ext (by
      have := congrArg Fin.val hab; omega)
    have hnorm : ∀ j : Fin (i.val + 1),
        ‖v' j‖ ≤
          Cslib.ForMathlib.Seminorm.successiveMinimum (normSeminorm ℝ E) L (i.val + 1) := by
      intro j
      rw [← hv_eq i]
      exact hv_mono (Fin.mk_le_mk.mpr (by omega))
    exact ZLattice.successiveMinimum_le_of_linearIndependent hv' (fun j => hvL _)
      (Real.sInf_nonneg fun _ ⟨hr, _⟩ => hr) hnorm
  have hnonneg : ∀ i : Fin (Module.finrank ℝ E), 0 ≤ ZLattice.successiveMinimum L (i.val + 1) := by
    intro i
    obtain ⟨w, _, _, hw⟩ := ZLattice.exists_linearIndependent_norm_le_successiveMinimum L i.isLt
    exact (norm_nonneg (w ⟨0, Nat.zero_lt_succ _⟩)).trans (hw ⟨0, Nat.zero_lt_succ _⟩)
  have hprod_le : (∏ i : Fin (Module.finrank ℝ E), ZLattice.successiveMinimum L (i.val + 1)) ≤
      ∏ i : Fin (Module.finrank ℝ E),
        Cslib.ForMathlib.Seminorm.successiveMinimum (normSeminorm ℝ E) L (i.val + 1) :=
    prod_le_prod_of_nonneg (fun i _ => hnonneg i) (fun i _ => hle i)
  exact (mul_le_mul_of_nonneg_right hprod_le ENNReal.toReal_nonneg).trans hmain

/-- **Minkowski's Second Theorem** for the norm open unit ball and `ZLattice.successiveMinimum`. -/
public theorem Cslib.ForMathlib.ZLattice.prod_successiveMinimum_mul_volume_ball_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure] :
    (∏ i : Fin (Module.finrank ℝ E), ZLattice.successiveMinimum L (i.val + 1)) *
        μ.real (Metric.ball (0 : E) 1) ≤
      (2 : ℝ) ^ (Module.finrank ℝ E) * ZLattice.covolume L μ := by
  refine (mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ => ?_)).trans
    (Cslib.ForMathlib.ZLattice.prod_successiveMinimum_mul_volume_closedBall_le L μ)
  · exact ENNReal.toReal_mono isBounded_closedBall.measure_lt_top.ne
      (measure_mono Metric.ball_subset_closedBall)
  · obtain ⟨w, _, _, hw⟩ := ZLattice.exists_linearIndependent_norm_le_successiveMinimum L i.isLt
    exact (norm_nonneg (w ⟨0, Nat.zero_lt_succ _⟩)).trans (hw ⟨0, Nat.zero_lt_succ _⟩)

end MainTheorem

-- Boundary sanity check: `ℤ² ⊆ ℝ²` with `sup` norm (`λ₁ = λ₂ = 1`, `vol([-1,1]²) = 4`).
private example :
    (∏ i : Fin (Module.finrank ℝ (Fin 2 → ℝ)),
        ZLattice.successiveMinimum (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2))))
          (i.val + 1)) *
      (volume : Measure (Fin 2 → ℝ)).real (Metric.closedBall (0 : Fin 2 → ℝ) 1) ≤
    (2 : ℝ) ^ (Module.finrank ℝ (Fin 2 → ℝ)) *
      ZLattice.covolume (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2)))) volume :=
  Cslib.ForMathlib.ZLattice.prod_successiveMinimum_mul_volume_closedBall_le
    (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2)))) volume
