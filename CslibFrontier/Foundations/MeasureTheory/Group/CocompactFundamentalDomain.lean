/-
Copyright (c) 2026 Axiom Math, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init -- shake: keep
public import Mathlib.MeasureTheory.Group.FundamentalDomain

import Mathlib.Analysis.Complex.Circle -- shake: keep
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic -- shake: keep
import Mathlib.Topology.Covering.Quotient

/-!
# Borel Fundamental Domains for Cocompact Quotients and `L¹` Norm-Mass Transfer

Provides compact orbit covers for continuous cocompact actions, Borel measurable relatively-compact
exact transversals and `MeasureTheory.IsFundamentalDomain` / `MeasureTheory.IsAddFundamentalDomain`
witnesses for discrete cocompact subgroups of topological groups, and quotient-to-ambient `L¹`
norm-mass transfer lemmas used in theta-unfolding and `module_lattice_series` developments.

Adapted and unified from `AxiomMath/DedekindZetaZeroFree`
(`https://github.com/AxiomMath/DedekindZetaZeroFree`, commit
`15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4`, Apache 2.0,
`DedekindZetaZeroFree.Geometry.{CompactQuotientLifts,DiscreteCocompactQuotientSlices}` and
`DedekindZetaZeroFree.MeasureTheory.{BorelCocompactTransversals,IntegratedNormMassTransfer}`),
generalized to arbitrary topological groups (without commutativity) via right-translation actions,
with `IsFundamentalDomain` / `IsAddFundamentalDomain` integration and general normed-group `L¹`
mass transfer.

## Main results

* `Cslib.ForMathlib.MeasureTheory.exists_isCompact_smul_cover`,
  `Cslib.ForMathlib.MeasureTheory.exists_isCompact_vadd_cover`:
  compact sets meeting every orbit of a continuous cocompact group action.
* `Cslib.ForMathlib.MeasureTheory.exists_measurable_isCompact_closure_transversal`,
  `Cslib.ForMathlib.MeasureTheory.exists_measurable_isCompact_closure_addTransversal`:
  Borel measurable, relatively-compact exact transversals for discrete cocompact subgroups.
* `Cslib.ForMathlib.MeasureTheory.exists_measurable_isCompact_closure_isFundamentalDomain`,
  `Cslib.ForMathlib.MeasureTheory.exists_measurable_isCompact_closure_isAddFundamentalDomain`:
  existence of a Borel measurable, relatively-compact fundamental domain for any discrete
  cocompact subgroup and any measure on the ambient group.
* `Cslib.ForMathlib.MeasureTheory.norm_mass_transfer`:
  transfers `L¹` summability and total `L¹` norm from an `ℝ≥0∞` lintegral mass equality.
* `Cslib.ForMathlib.MeasureTheory.summable_setIntegral_norm_prod_of_isFundamentalDomain`,
  `Cslib.ForMathlib.MeasureTheory.summable_setIntegral_norm_prod_of_isAddFundamentalDomain`:
  unfolds ambient `L¹` norm series over a fundamental domain.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Cslib.ForMathlib.MeasureTheory

section CompactOrbitCover

/-- A continuous cocompact group action on a weakly locally compact `R₁` space (in particular,
any locally compact Hausdorff space) admits a compact set meeting every orbit. -/
@[to_additive
/-- A continuous cocompact additive group action on a weakly locally compact `R₁` space (in
particular, any locally compact Hausdorff space) admits a compact set meeting every orbit. -/]
theorem exists_isCompact_smul_cover
    {H X : Type*} [Group H] [TopologicalSpace X] [WeaklyLocallyCompactSpace X] [R1Space X]
    [MulAction H X] [ContinuousConstSMul H X]
    [CompactSpace (Quotient (MulAction.orbitRel H X))] :
    ∃ K : Set X, IsCompact K ∧ ∀ x : X, ∃ h : H, h • x ∈ K := by
  classical
  have hq : IsOpenMap (Quotient.mk (MulAction.orbitRel H X)) :=
    MulAction.isOpenQuotientMap_quotientMk.isOpenMap
  choose V hVopen hxV hVcomp using fun x : X => exists_isOpen_mem_isCompact_closure x
  have hcover : (Set.univ : Set (Quotient (MulAction.orbitRel H X))) ⊆
      ⋃ x : X, Quotient.mk (MulAction.orbitRel H X) '' V x := by
    intro y _
    obtain ⟨x, rfl⟩ := MulAction.isOpenQuotientMap_quotientMk.surjective y
    exact Set.mem_iUnion.2 ⟨x, x, hxV x, rfl⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ (fun x => hq _ (hVopen x)) hcover
  refine ⟨⋃ x ∈ t, closure (V x), t.isCompact_biUnion fun x _ => hVcomp x, fun y => ?_⟩
  obtain ⟨x, hxt, v, hvV, hvq⟩ :=
    Set.mem_iUnion₂.1 (ht (Set.mem_univ (Quotient.mk (MulAction.orbitRel H X) y)))
  obtain ⟨h, hh⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.exact hvq))
  exact ⟨h, (show h • y = v from hh) ▸ Set.mem_biUnion hxt (subset_closure hvV)⟩

end CompactOrbitCover

section BorelFundamentalDomain

@[to_additive exists_finite_isCompact_closure_addQuotient_slices]
private theorem exists_finite_isCompact_closure_quotient_slices
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [WeaklyLocallyCompactSpace G] (Γ : Subgroup G)
    [DiscreteTopology Γ] [CompactSpace (G ⧸ Γ)] :
    ∃ (n : ℕ) (V : Fin n → Set G),
      (∀ i, IsOpen (V i) ∧ IsCompact (closure (V i)) ∧
        Set.InjOn (QuotientGroup.mk : G → G ⧸ Γ) (V i)) ∧
      (⋃ i : Fin n, (QuotientGroup.mk : G → G ⧸ Γ) '' V i) = Set.univ := by
  classical
  have hlocal := (Γ.isQuotientCoveringMap
    (isDiscrete_iff_discreteTopology.mpr inferInstance)).isLocalHomeomorph.isLocallyInjective
  have hslices : ∀ g : G, ∃ U : Set G, IsOpen U ∧ g ∈ U ∧
      IsCompact (closure U) ∧ Set.InjOn (QuotientGroup.mk : G → G ⧸ Γ) U := by
    intro g
    obtain ⟨U, hU, hgU, hinj⟩ := hlocal g
    obtain ⟨T, hT, hgT, hcT⟩ := exists_isOpen_mem_isCompact_closure g
    exact ⟨U ∩ T, hU.inter hT, ⟨hgU, hgT⟩,
      hcT.of_isClosed_subset isClosed_closure (closure_mono Set.inter_subset_right),
      hinj.mono Set.inter_subset_left⟩
  choose U hopen hmem hcompact hinj using hslices
  have hcover : Set.univ ⊆ ⋃ g : G, (QuotientGroup.mk : G → G ⧸ Γ) '' U g := by
    intro x _
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    exact Set.mem_iUnion.mpr ⟨g, Set.mem_image_of_mem _ (hmem g)⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun g : G => (QuotientGroup.mk : G → G ⧸ Γ) '' U g)
    (fun g => QuotientGroup.isOpenMap_coe _ (hopen g)) hcover
  let e := s.equivFin
  refine ⟨s.card, fun i => U (e.symm i), fun i => ⟨hopen _, hcompact _, hinj _⟩,
    Set.Subset.antisymm (Set.subset_univ _) fun x hx => ?_⟩
  obtain ⟨g, hg, hxg⟩ := Set.mem_iUnion₂.mp (hs hx)
  exact Set.mem_iUnion.mpr ⟨e ⟨g, hg⟩, by simpa using hxg⟩

/-- A discrete cocompact subgroup of a topological group admits a Borel measurable, relatively
compact exact transversal for the right-translation action of `Γ.op`. -/
@[to_additive exists_measurable_isCompact_closure_addTransversal
/-- A discrete cocompact additive subgroup of a topological additive group admits a Borel
measurable, relatively compact exact transversal for the right-translation action of `Γ.op`. -/]
theorem exists_measurable_isCompact_closure_transversal
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [WeaklyLocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (Γ : Subgroup G) [DiscreteTopology Γ] [CompactSpace (G ⧸ Γ)] :
    ∃ D : Set G, MeasurableSet D ∧ IsCompact (closure D) ∧
      ∀ y : G, ∃! γ : Γ.op, γ • y ∈ D := by
  classical
  obtain ⟨n, V, hV, hcover⟩ := exists_finite_isCompact_closure_quotient_slices Γ
  set Rem : Fin n → Set G :=
    fun i => ⋃ (j : Fin n) (_ : j < i) (γ : Γ.op), {x : G | γ • x ∈ V j}
  set D : Set G := ⋃ i : Fin n, V i \ Rem i
  have hRem_open : ∀ i : Fin n, IsOpen (Rem i) := fun i =>
    isOpen_iUnion fun j => isOpen_iUnion fun _ => isOpen_iUnion fun γ =>
      (hV j).1.preimage (continuous_const_smul γ)
  have hmk_smul : ∀ (γ : Γ.op) (x : G),
      (QuotientGroup.mk (γ • x) : G ⧸ Γ) = QuotientGroup.mk x := fun γ x =>
    QuotientGroup.mk_mul_of_mem x (Subgroup.mem_op.mp γ.property)
  refine ⟨D, MeasurableSet.iUnion fun i => (hV i).1.measurableSet.diff (hRem_open i).measurableSet,
    (isCompact_iUnion fun i => (hV i).2.1).of_isClosed_subset isClosed_closure
      (closure_minimal (iUnion_mono fun i => sdiff_subset.trans subset_closure)
        (isClosed_iUnion_of_finite fun _ => isClosed_closure)), fun y => ?_⟩
  have hex : ∃ i : Fin n, (QuotientGroup.mk y : G ⧸ Γ) ∈ QuotientGroup.mk '' V i :=
    mem_iUnion.mp (hcover ▸ mem_univ _)
  let i₀ := Fin.find (fun i : Fin n => (QuotientGroup.mk y : G ⧸ Γ) ∈ QuotientGroup.mk '' V i) hex
  have hi₀min : ∀ j < i₀, (QuotientGroup.mk y : G ⧸ Γ) ∉ QuotientGroup.mk '' V j :=
    fun j hj => Fin.find_min hex hj
  obtain ⟨v, hv, hqv⟩ := Fin.find_spec hex
  let γ₀ : Γ.op := ⟨MulOpposite.op (y⁻¹ * v), Subgroup.mem_op.mpr (QuotientGroup.eq.mp hqv.symm)⟩
  have hγ₀y : γ₀ • y = v := mul_inv_cancel_left y v
  refine ⟨γ₀, mem_iUnion.mpr ⟨i₀, hγ₀y ▸ hv, ?_⟩, fun γ' hγ' => ?_⟩
  · simp only [Rem, mem_iUnion, mem_ofPred_eq, not_exists]
    intro j hj γ hγ
    exact hi₀min j hj ⟨γ • (γ₀ • y), hγ, (hmk_smul γ _).trans (hmk_smul γ₀ y)⟩
  · obtain ⟨i', hi'V, hi'not⟩ := mem_iUnion.mp hγ'
    have hii : i' = i₀ := by
      rcases lt_trichotomy i' i₀ with hlt | rfl | hlt
      · exact (hi₀min i' hlt ⟨γ' • y, hi'V, hmk_smul γ' y⟩).elim
      · rfl
      · exfalso
        refine hi'not (mem_iUnion.mpr ⟨i₀, mem_iUnion.mpr ⟨hlt, mem_iUnion.mpr
          ⟨γ₀ * γ'⁻¹, ?_⟩⟩⟩)
        change (γ₀ * γ'⁻¹) • (γ' • y) ∈ V i₀
        rwa [mul_smul, inv_smul_smul, hγ₀y]
    have hEq : γ' • y = v :=
      (hV i₀).2.2 (hii ▸ hi'V) hv ((hmk_smul γ' y).trans hqv.symm)
    exact Subtype.ext (MulOpposite.unop_injective (mul_left_cancel (hEq.trans hγ₀y.symm)))

/-- Every discrete cocompact subgroup of a topological group admits a Borel measurable, relatively
compact fundamental domain for its right-translation action, with respect to any measure on `G`. -/
@[to_additive exists_measurable_isCompact_closure_isAddFundamentalDomain
/-- Every discrete cocompact additive subgroup of a topological additive group admits a Borel
measurable, relatively compact fundamental domain for its right-translation action, with respect to
any measure on `G`. -/]
theorem exists_measurable_isCompact_closure_isFundamentalDomain
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [WeaklyLocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (Γ : Subgroup G) [DiscreteTopology Γ] [CompactSpace (G ⧸ Γ)] (μ : Measure G) :
    ∃ D : Set G, MeasurableSet D ∧ IsCompact (closure D) ∧
      IsFundamentalDomain Γ.op D μ := by
  obtain ⟨D, hDmeas, hDcomp, huniq⟩ := exists_measurable_isCompact_closure_transversal Γ
  exact ⟨D, hDmeas, hDcomp, IsFundamentalDomain.mk' hDmeas.nullMeasurableSet huniq⟩

end BorelFundamentalDomain

section NormMassTransfer

/-- Transfers `L¹` integrability, norm summability, and total `L¹` mass from an `ℝ≥0∞` lintegral
mass equality against an ambient `L¹`-summable family. -/
theorem norm_mass_transfer
    {T₁ T₂ I O E F : Type*} [MeasurableSpace T₁] [MeasurableSpace T₂]
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    (μ₁ : Measure T₁) (μ₂ : Measure T₂) (f : I → T₁ → E) (g : O → T₂ → F)
    (hf : ∀ i, AEStronglyMeasurable (f i) μ₁)
    (hg : ∀ o, Integrable (g o) μ₂)
    (hs : Summable (fun o => ∫ t, ‖g o t‖ ∂μ₂))
    (he : (∑' i, ∫⁻ t, ‖f i t‖ₑ ∂μ₁) = ∑' o, ∫⁻ t, ‖g o t‖ₑ ∂μ₂) :
    (∀ i, Integrable (f i) μ₁) ∧
      Summable (fun i => ∫ t, ‖f i t‖ ∂μ₁) ∧
      (∑' i, ∫ t, ‖f i t‖ ∂μ₁) = ∑' o, ∫ t, ‖g o t‖ ∂μ₂ := by
  have hg_nonneg : ∀ o, 0 ≤ ∫ t, ‖g o t‖ ∂μ₂ := fun o => integral_nonneg fun _ => norm_nonneg _
  have hRHS : (∑' o, ∫⁻ t, ‖g o t‖ₑ ∂μ₂) = ENNReal.ofReal (∑' o, ∫ t, ‖g o t‖ ∂μ₂) := by
    simp_rw [← ofReal_integral_norm_eq_lintegral_eNorm (hg _)]
    exact (ENNReal.ofReal_tsum_of_nonneg hg_nonneg hs).symm
  have hLHS_ne : (∑' i, ∫⁻ t, ‖f i t‖ₑ ∂μ₁) ≠ ⊤ := by
    rw [he, hRHS]
    exact ENNReal.ofReal_ne_top
  have hfi : ∀ i, Integrable (f i) μ₁ := fun i =>
    ⟨hf i, (le_tsum (fun j => ∫⁻ t, ‖f j t‖ₑ ∂μ₁) i).trans_lt hLHS_ne.lt_top⟩
  have hf_nonneg : ∀ i, 0 ≤ ∫ t, ‖f i t‖ ∂μ₁ := fun i => integral_nonneg fun _ => norm_nonneg _
  have hA : (∑' i, ENNReal.ofReal (∫ t, ‖f i t‖ ∂μ₁)) =
      ENNReal.ofReal (∑' o, ∫ t, ‖g o t‖ ∂μ₂) := by
    simp_rw [ofReal_integral_norm_eq_lintegral_eNorm (hfi _)]
    exact he.trans hRHS
  let v : I → ℝ≥0 := fun i => (∫ t, ‖f i t‖ ∂μ₁).toNNReal
  have hv : Summable v := ENNReal.tsum_coe_ne_top_iff_summable.1 <| by
    change (∑' i, ENNReal.ofReal (∫ t, ‖f i t‖ ∂μ₁)) ≠ ∞
    rw [hA]
    exact ENNReal.ofReal_ne_top
  have ha : Summable (fun i => ∫ t, ‖f i t‖ ∂μ₁) :=
    (NNReal.summable_coe.2 hv).congr fun i => Real.coe_toNNReal _ (hf_nonneg i)
  refine ⟨hfi, ha, (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hf_nonneg)
    (tsum_nonneg hg_nonneg)).1 ?_⟩
  rw [ENNReal.ofReal_tsum_of_nonneg hf_nonneg ha, hA]

/-- Unfolds an ambient `L¹`-summable family onto a fundamental domain `D`, yielding joint `L¹`
norm summability and mass preservation over `O × Γ`. -/
@[to_additive summable_setIntegral_norm_prod_of_isAddFundamentalDomain
/-- Unfolds an ambient `L¹`-summable family onto an additive fundamental domain `D`, yielding joint
`L¹` norm summability and mass preservation over `O × Γ`. -/]
theorem summable_setIntegral_norm_prod_of_isFundamentalDomain
    {Γ X O E : Type*} [Group Γ] [MulAction Γ X] [MeasurableSpace X]
    [NormedAddCommGroup E] [Countable Γ] [MeasurableConstSMul Γ X]
    {μ : Measure X} [SMulInvariantMeasure Γ X μ] {D : Set X}
    (hD : IsFundamentalDomain Γ D μ) (g : O → X → E)
    (hg : ∀ o, Integrable (g o) μ)
    (hs : Summable (fun o => ∫ t, ‖g o t‖ ∂μ)) :
    (∀ p : O × Γ, IntegrableOn (fun t => g p.1 (p.2 • t)) D μ) ∧
      Summable (fun p : O × Γ => ∫ t in D, ‖g p.1 (p.2 • t)‖ ∂μ) ∧
      (∑' p : O × Γ, ∫ t in D, ‖g p.1 (p.2 • t)‖ ∂μ) = ∑' o, ∫ t, ‖g o t‖ ∂μ := by
  refine norm_mass_transfer (μ.restrict D) μ (fun p : O × Γ => fun t => g p.1 (p.2 • t)) g
    (fun p => ((hg p.1).1.comp_quasiMeasurePreserving
      (measurePreserving_smul p.2 μ).quasiMeasurePreserving).restrict)
    hg hs ?_
  rw [tsum_prod']
  exact tsum_congr fun o => (hD.lintegral_eq_tsum'' (fun t => ‖g o t‖ₑ)).symm

end NormMassTransfer

section Examples

-- Non-discrete cocompact additive action: `⊤ : AddSubgroup ℝ` acting on `ℝ`.
private example : ∃ K : Set ℝ, IsCompact K ∧ ∀ x : ℝ, ∃ g : (⊤ : AddSubgroup ℝ), g +ᵥ x ∈ K := by
  let : Subsingleton (Quotient (AddAction.orbitRel (⊤ : AddSubgroup ℝ) ℝ)) :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun x y =>
      Quotient.sound (AddAction.orbitRel_apply.mpr ⟨⟨x - y, trivial⟩, sub_add_cancel x y⟩)⟩
  exact exists_isCompact_vadd_cover

-- Discrete cocompact additive subgroup `ℤ ∙ 1` of `ℝ` (`AddCircle 1 = ℝ ⧸ ℤ ∙ 1`),
-- yielding a Borel relatively-compact fundamental domain and `L¹` norm-mass transfer.
private example :
    ∃ D : Set ℝ, MeasurableSet D ∧ IsCompact (closure D) ∧
      IsAddFundamentalDomain (AddSubgroup.zmultiples (1 : ℝ)).op D volume ∧
      (∑' p : Fin 1 × (AddSubgroup.zmultiples (1 : ℝ)).op,
        ∫ t in D, ‖Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ => (1 : ℝ)) (p.2 +ᵥ t)‖) = 1 := by
  obtain ⟨D, hDmeas, hDcomp, hD⟩ :=
    exists_measurable_isCompact_closure_isAddFundamentalDomain
      (AddSubgroup.zmultiples (1 : ℝ)) (volume : Measure ℝ)
  let g : Fin 1 → ℝ → ℝ := fun _ => Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ => (1 : ℝ))
  have hg : ∀ o : Fin 1, Integrable (g o) volume := fun _ =>
    (integrable_indicator_iff measurableSet_Ico).mpr
      (integrableOn_const (C := (1 : ℝ)) (by simp))
  have hmass := (summable_setIntegral_norm_prod_of_isAddFundamentalDomain hD g hg
    Summable.of_finite).2.2
  have hunit : (∑' o : Fin 1, ∫ t, ‖g o t‖) = 1 := by
    rw [tsum_fintype]
    simp [g, norm_indicator_eq_indicator_norm, integral_indicator measurableSet_Ico]
  exact ⟨D, hDmeas, hDcomp, hD, hmass.trans hunit⟩

-- Multiplicative discrete cocompact subgroup of the circle group `Circle`.
private example :
    let : MeasurableSpace Circle := borel Circle
    let : BorelSpace Circle := ⟨rfl⟩
    ∃ D : Set Circle, MeasurableSet D ∧ IsCompact (closure D) ∧
      IsFundamentalDomain (⊥ : Subgroup Circle).op D (Measure.dirac 1) := by
  let : MeasurableSpace Circle := borel Circle
  let : BorelSpace Circle := ⟨rfl⟩
  exact exists_measurable_isCompact_closure_isFundamentalDomain ⊥ (Measure.dirac 1)

end Examples

end Cslib.ForMathlib.MeasureTheory
