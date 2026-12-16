/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Lattice.NormalizedDet
public import CslibFrontier.Foundations.Analysis.Lattice.Sublattice
public import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-!
# Tensor products of Euclidean lattices, filtration bounds, and rank-1 stability

This module develops the inner-product geometry of tensor products `L₁ ⊗[ℤ] L₂` inside
`E₁ ⊗[ℝ] E₂` via Mathlib's `TensorProduct.instInnerProductSpace`, together with orthogonal
filtration determinant inequalities and the rank-1 tensor lower bound:

1. **Lattice structure and covolume:** `Cslib.ForMathlib.ZLattice.tensorLattice L₁ L₂` preserves
   discreteness,
   full-rank `ℤ`-lattice structure, rank (`rk (L₁ ⊗ L₂) = rk L₁ * rk L₂`), determinant
   (`det (L₁ ⊗ L₂) = det L₁ ^ rk L₂ * det L₂ ^ rk L₁`), normalized determinant
   (`nd (L₁ ⊗ L₂) = nd L₁ * nd L₂`), and duals `(L₁ ⊗ L₂)* = L₁* ⊗ L₂*`.
2. **Filtration determinant bounds:** for any norm-nonincreasing linear map `P` that is injective
   on `span ℝ U`, `det (U.map P) ≤ det U`
   (`Cslib.ForMathlib.ZLattice.latticeDet_map_le_of_norm_le`); hence a
   saturated sublattice `Λ₁ ≤ Λ` satisfies `det(M ∩ span Λ₁) * det(π_{(span Λ₁)ᗮ}(M)) ≤ det M`
   and transfers `minNormalizedDet` lower bounds from `Λ₁` and `quotientLattice Λ₁ Λ` to `Λ`.
3. **General rank-1 sublattice bounds (`deShalitParzanchevski2012`):** for arbitrary ranks
   `(n, m)` and arbitrary discrete lattices `L₁, L₂`, every nonzero vector `w ∈ L₁ ⊗ L₂`
   satisfies `√(evalRank w) * nd_min L₁ * nd_min L₂ ≤ ‖w‖`, giving semistability of `(1, m)`
   and `(n, 1)` tensor products
   (`Cslib.ForMathlib.ZLattice.minNormalizedDet_tensorLattice_rank_one_left`,
   `Cslib.ForMathlib.ZLattice.minNormalizedDet_tensorLattice_rank_one_right`). Two-dimensional Gauss
   reduction, duality transfer, and rank-2 factor bounds continue in
   `CslibFrontier.Foundations.Analysis.Lattice.TensorProductRankTwo`.

## Main definitions

* `Cslib.ForMathlib.ZLattice.tensorLattice`: the `ℤ`-submodule of `E₁ ⊗[ℝ] E₂` spanned by pure
  tensors `x ⊗ₜ[ℝ] y` with `x ∈ L₁` and `y ∈ L₂`.
* `Cslib.ForMathlib.ZLattice.tensorEval`: evaluation map `E₁ ⊗[ℝ] E₂ →ₗ[ℝ] (E₁ →ₗ[ℝ] E₂)` pairing
  against `innerₗ`.
* `Cslib.ForMathlib.ZLattice.evalRank`: matrix rank of `tensorEval w`.

## Main results

* `Cslib.ForMathlib.ZLattice.discreteTopology_tensorLattice`, `isZLattice_tensorLattice`,
  `finrank_tensorLattice`, `latticeDet_tensorLattice`, `normalizedDet_tensorLattice`, and
  `dualSubmodule_tensorLattice`.
* `Cslib.ForMathlib.ZLattice.latticeDet_map_le_of_norm_le`, `latticeDet_filtration_le`, and
  `le_minNormalizedDet_of_isSaturated_quotient`.
* `Cslib.ForMathlib.ZLattice.norm_ge_sqrt_mul_minNormalizedDet_of_mem_tensorLattice`,
  `minNormalizedDet_mul_le_minimum_tensorLattice`,
  `minNormalizedDet_tensorLattice_rank_one_left`, and
  `minNormalizedDet_tensorLattice_rank_one_right`.

## References

* J.-B. Bost, *Semi-stability and heights of cycles* [Bost1994] and *Algebraic leaves of
  algebraic foliations over number fields* [Bost2001].
* Y. André, *On nef and semistable hermitian lattices, and their behaviour under tensor
  product* [Andre2011].
* E. de Shalit and O. Parzanchevski, *On tensor products of semistable lattices*
  [deShalitParzanchevski2012].
* É. Gaudron and G. Rémond, *Minima, pentes et algèbre tensorielle* [GaudronRemond2013].
-/

public section

noncomputable section

open Module MeasureTheory InnerProductSpace TensorProduct
open scoped Matrix RealInnerProductSpace TensorProduct Kronecker

open ZLattice

namespace Cslib.ForMathlib.ZLattice

/-! ### 1. Tensor product lattices, bases, and determinants -/

section TensorBasics

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- The tensor product of two `ℤ`-submodules `L₁ ≤ E₁` and `L₂ ≤ E₂` inside `E₁ ⊗[ℝ] E₂`. -/
@[expose] def tensorLattice (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂) :
    Submodule ℤ (E₁ ⊗[ℝ] E₂) :=
  Submodule.span ℤ { z : E₁ ⊗[ℝ] E₂ | ∃ x ∈ L₁, ∃ y ∈ L₂, z = x ⊗ₜ[ℝ] y }

theorem tmul_mem_tensorLattice {L₁ : Submodule ℤ E₁} {L₂ : Submodule ℤ E₂}
    {x : E₁} {y : E₂} (hx : x ∈ L₁) (hy : y ∈ L₂) :
    x ⊗ₜ[ℝ] y ∈ tensorLattice L₁ L₂ :=
  Submodule.subset_span ⟨x, hx, y, hy, rfl⟩

@[simp]
theorem tensorLattice_bot_left (L₂ : Submodule ℤ E₂) :
    tensorLattice (⊥ : Submodule ℤ E₁) L₂ = ⊥ := by
  refine eq_bot_iff.mpr (Submodule.span_le.mpr ?_)
  rintro _ ⟨x, hx, y, _, rfl⟩
  rw [(Submodule.mem_bot ℤ).mp hx, zero_tmul]
  exact Submodule.zero_mem _

@[simp]
theorem tensorLattice_bot_right (L₁ : Submodule ℤ E₁) :
    tensorLattice L₁ (⊥ : Submodule ℤ E₂) = ⊥ := by
  refine eq_bot_iff.mpr (Submodule.span_le.mpr ?_)
  rintro _ ⟨x, _, y, hy, rfl⟩
  rw [(Submodule.mem_bot ℤ).mp hy, tmul_zero]
  exact Submodule.zero_mem _

theorem span_range_tmul_eq_tensorLattice {ι₁ ι₂ : Type*}
    {b₁ : ι₁ → E₁} {b₂ : ι₂ → E₂}
    {L₁ : Submodule ℤ E₁} {L₂ : Submodule ℤ E₂}
    (hb₁ : Submodule.span ℤ (Set.range b₁) = L₁)
    (hb₂ : Submodule.span ℤ (Set.range b₂) = L₂) :
    Submodule.span ℤ (Set.range fun p : ι₁ × ι₂ => b₁ p.1 ⊗ₜ[ℝ] b₂ p.2) =
      tensorLattice L₁ L₂ := by
  refine le_antisymm ?_ ?_
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨p, rfl⟩
    exact tmul_mem_tensorLattice
      (hb₁ ▸ Submodule.subset_span ⟨p.1, rfl⟩)
      (hb₂ ▸ Submodule.subset_span ⟨p.2, rfl⟩)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [← hb₁] at hx
    rw [← hb₂] at hy
    refine Submodule.span_induction (fun _ ⟨i, hi⟩ => ?_) (by simp)
      (fun u v _ _ hu hv => by rw [add_tmul]; exact Submodule.add_mem _ hu hv)
      (fun c u _ hu => by
        rw [← Int.cast_smul_eq_zsmul ℝ c, ← smul_tmul', Int.cast_smul_eq_zsmul]
        exact Submodule.smul_mem _ _ hu) hx
    subst hi
    refine Submodule.span_induction (fun _ ⟨j, hj⟩ => ?_) (by simp)
      (fun u v _ _ hu hv => by rw [tmul_add]; exact Submodule.add_mem _ hu hv)
      (fun c u _ hu => by
        rw [← Int.cast_smul_eq_zsmul ℝ c, tmul_smul, Int.cast_smul_eq_zsmul]
        exact Submodule.smul_mem _ _ hu) hy
    subst hj
    exact Submodule.subset_span ⟨(i, j), rfl⟩

/-- Any `ℝ`-linearly independent families `b₁` in `E₁` and `b₂` in `E₂` yield an `ℝ`-linearly
independent tensor family `p ↦ b₁ p.1 ⊗ₜ b₂ p.2`. -/
theorem linearIndependent_tmul_real {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    {b₁ : ι₁ → E₁} {b₂ : ι₂ → E₂} (h₁ : LinearIndependent ℝ b₁) (h₂ : LinearIndependent ℝ b₂) :
    LinearIndependent ℝ (fun p : ι₁ × ι₂ => b₁ p.1 ⊗ₜ[ℝ] b₂ p.2) := by
  let V₁ := Submodule.span ℝ (Set.range b₁)
  let V₂ := Submodule.span ℝ (Set.range b₂)
  have _ : FiniteDimensional ℝ V₁ := Module.Finite.of_basis (Basis.span h₁)
  have _ : FiniteDimensional ℝ V₂ := Module.Finite.of_basis (Basis.span h₂)
  let bV := (Basis.span h₁).tensorProduct (Basis.span h₂)
  let incl : V₁ ⊗[ℝ] V₂ →ₗ[ℝ] E₁ ⊗[ℝ] E₂ := TensorProduct.map V₁.subtype V₂.subtype
  let proj : E₁ ⊗[ℝ] E₂ →ₗ[ℝ] V₁ ⊗[ℝ] V₂ :=
    TensorProduct.map (V₁.orthogonalProjectionOnto : E₁ →ₗ[ℝ] V₁)
      (V₂.orthogonalProjectionOnto : E₂ →ₗ[ℝ] V₂)
  have hcomp : proj.comp incl = LinearMap.id := by
    apply TensorProduct.ext'
    intro x y
    change (V₁.orthogonalProjectionOnto (x : E₁)) ⊗ₜ[ℝ] (V₂.orthogonalProjectionOnto (y : E₂)) =
      x ⊗ₜ[ℝ] y
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self y]
  have hinj : Function.Injective incl :=
    Function.LeftInverse.injective (LinearMap.congr_fun hcomp)
  have hli : LinearIndependent ℝ (fun p : ι₁ × ι₂ => incl (bV p)) :=
    bV.linearIndependent.map' incl (LinearMap.ker_eq_bot.mpr hinj)
  have hEq : (fun p : ι₁ × ι₂ => incl (bV p)) = fun p : ι₁ × ι₂ => b₁ p.1 ⊗ₜ[ℝ] b₂ p.2 := by
    ext p
    change (TensorProduct.map V₁.subtype V₂.subtype)
      (((Basis.span h₁).tensorProduct (Basis.span h₂)) p) = b₁ p.1 ⊗ₜ[ℝ] b₂ p.2
    rw [Basis.tensorProduct_apply, TensorProduct.map_tmul, Submodule.coe_subtype,
      Submodule.coe_subtype, Basis.span_apply, Basis.span_apply]
  rwa [hEq] at hli

variable [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]

/-- The tensor product of two discrete `ℤ`-submodules is discrete in `E₁ ⊗[ℝ] E₂`. -/
theorem discreteTopology_tensorLattice (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂] :
    DiscreteTopology (tensorLattice L₁ L₂) := by
  obtain ⟨b₁, hb₁_li, hb₁_span⟩ := exists_basis_of_discrete L₁
  obtain ⟨b₂, hb₂_li, hb₂_span⟩ := exists_basis_of_discrete L₂
  have hli : LinearIndependent ℝ (fun p : Fin _ × Fin _ => b₁ p.1 ⊗ₜ[ℝ] b₂ p.2) :=
    linearIndependent_tmul_real hb₁_li hb₂_li
  let e := (Fintype.equivFin (Fin (finrank ℝ (Submodule.span ℝ (L₁ : Set E₁))) ×
    Fin (finrank ℝ (Submodule.span ℝ (L₂ : Set E₂))))).symm
  have hli' : LinearIndependent ℝ (fun k => b₁ (e k).1 ⊗ₜ[ℝ] b₂ (e k).2) :=
    hli.comp e e.injective
  have hrange :
      Set.range (fun k => b₁ (e k).1 ⊗ₜ[ℝ] b₂ (e k).2) =
        Set.range (fun p : Fin _ × Fin _ => b₁ p.1 ⊗ₜ[ℝ] b₂ p.2) := by
    change Set.range ((fun p : Fin _ × Fin _ => b₁ p.1 ⊗ₜ[ℝ] b₂ p.2) ∘ e) = _
    rw [Set.range_comp, e.range_eq_univ, Set.image_univ]
  have hdisc := discreteTopology_span_int hli'
  rwa [hrange, span_range_tmul_eq_tensorLattice hb₁_span hb₂_span] at hdisc

/-- Build a `ℤ`-basis of `tensorLattice L₁ L₂` from `ℝ`-independent `ℤ`-bases of `L₁` and `L₂`. -/
private noncomputable def basisOfTensorBases (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    {k₁ k₂ : ℕ} {b₁ : Fin k₁ → E₁} {b₂ : Fin k₂ → E₂}
    (hb₁_li : LinearIndependent ℝ b₁) (hb₁_span : Submodule.span ℤ (Set.range b₁) = L₁)
    (hb₂_li : LinearIndependent ℝ b₂) (hb₂_span : Submodule.span ℤ (Set.range b₂) = L₂) :
    Basis (Fin k₁ × Fin k₂) ℤ (tensorLattice L₁ L₂) :=
  let hspan := span_range_tmul_eq_tensorLattice hb₁_span hb₂_span
  let hli : LinearIndependent ℤ (fun p : Fin k₁ × Fin k₂ => b₁ p.1 ⊗ₜ[ℝ] b₂ p.2) :=
    (linearIndependent_tmul_real hb₁_li hb₂_li).restrict_scalars (fun a b h => by simpa using h)
  (Basis.span hli).map (LinearEquiv.ofEq _ _ hspan)

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
private theorem basisOfTensorBases_apply (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    {k₁ k₂ : ℕ} {b₁ : Fin k₁ → E₁} {b₂ : Fin k₂ → E₂}
    (hb₁_li : LinearIndependent ℝ b₁) (hb₁_span : Submodule.span ℤ (Set.range b₁) = L₁)
    (hb₂_li : LinearIndependent ℝ b₂) (hb₂_span : Submodule.span ℤ (Set.range b₂) = L₂)
    (p : Fin k₁ × Fin k₂) :
    (basisOfTensorBases L₁ L₂ hb₁_li hb₁_span hb₂_li hb₂_span p : E₁ ⊗[ℝ] E₂) =
      b₁ p.1 ⊗ₜ[ℝ] b₂ p.2 := by
  simp [basisOfTensorBases, Basis.span_apply]

/-- Rank multiplicativity `finrank ℤ (L₁ ⊗ L₂) = finrank ℤ L₁ * finrank ℤ L₂` for discrete
lattices. -/
theorem finrank_tensorLattice (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂] :
    finrank ℤ (tensorLattice L₁ L₂) = finrank ℤ L₁ * finrank ℤ L₂ := by
  obtain ⟨b₁, hb₁_li, hb₁_span⟩ := exists_basis_of_discrete L₁
  obtain ⟨b₂, hb₂_li, hb₂_span⟩ := exists_basis_of_discrete L₂
  let b := basisOfTensorBases L₁ L₂ hb₁_li hb₁_span hb₂_li hb₂_span
  have h1 : finrank ℤ L₁ = finrank ℝ (Submodule.span ℝ (L₁ : Set E₁)) :=
    finrank_eq_finrank_span L₁
  have h2 : finrank ℤ L₂ = finrank ℝ (Submodule.span ℝ (L₂ : Set E₂)) :=
    finrank_eq_finrank_span L₂
  rw [h1, h2, finrank_eq_card_basis b, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
/-- Full-rank tensor lattice instance when `L₁` and `L₂` are full-rank discrete lattices. -/
theorem isZLattice_tensorLattice (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [IsZLattice ℝ L₁] [DiscreteTopology L₂] [IsZLattice ℝ L₂]
    [DiscreteTopology (tensorLattice L₁ L₂)] :
    IsZLattice ℝ (tensorLattice L₁ L₂) := by
  refine ⟨?_⟩
  refine le_antisymm le_top ?_
  intro z _
  refine z.inductionOn (fun x y => ?_) (fun u v hu hv => Submodule.add_mem _ hu hv)
  have hx : x ∈ Submodule.span ℝ (L₁ : Set E₁) := by
    rw [IsZLattice.span_top]
    exact Submodule.mem_top
  have hy : y ∈ Submodule.span ℝ (L₂ : Set E₂) := by
    rw [IsZLattice.span_top]
    exact Submodule.mem_top
  refine Submodule.span_induction (fun a ha => ?_) (by simp)
    (fun u v _ _ hu hv => by rw [add_tmul]; exact Submodule.add_mem _ hu hv)
    (fun c u _ hu => by rw [← smul_tmul']; exact Submodule.smul_mem _ _ hu) hx
  refine Submodule.span_induction (fun b hb => ?_) (by simp)
    (fun u v _ _ hu hv => by rw [tmul_add]; exact Submodule.add_mem _ hu hv)
    (fun c u _ hu => by rw [tmul_smul]; exact Submodule.smul_mem _ _ hu) hy
  exact Submodule.subset_span (tmul_mem_tensorLattice ha hb)

/-- Determinant formula `det(L₁ ⊗ L₂) = det(L₁) ^ rk(L₂) * det(L₂) ^ rk(L₁)`. -/
theorem latticeDet_tensorLattice (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂] :
    latticeDet (tensorLattice L₁ L₂) =
      latticeDet L₁ ^ finrank ℤ L₂ * latticeDet L₂ ^ finrank ℤ L₁ := by
  obtain ⟨b₁, hb₁_li, hb₁_span⟩ := exists_basis_of_discrete L₁
  obtain ⟨b₂, hb₂_li, hb₂_span⟩ := exists_basis_of_discrete L₂
  have hb₁_Z : LinearIndependent ℤ b₁ :=
    hb₁_li.restrict_scalars (fun a b h => by simpa using h)
  have hb₂_Z : LinearIndependent ℤ b₂ :=
    hb₂_li.restrict_scalars (fun a b h => by simpa using h)
  let bL₁ : Basis (Fin _) ℤ L₁ := (Basis.span hb₁_Z).map (LinearEquiv.ofEq _ _ hb₁_span)
  let bL₂ : Basis (Fin _) ℤ L₂ := (Basis.span hb₂_Z).map (LinearEquiv.ofEq _ _ hb₂_span)
  let bT := basisOfTensorBases L₁ L₂ hb₁_li hb₁_span hb₂_li hb₂_span
  have h1 : finrank ℤ L₁ = finrank ℝ (Submodule.span ℝ (L₁ : Set E₁)) :=
    finrank_eq_finrank_span L₁
  have h2 : finrank ℤ L₂ = finrank ℝ (Submodule.span ℝ (L₂ : Set E₂)) :=
    finrank_eq_finrank_span L₂
  have hgram :
      (Matrix.gram ℝ fun p => (bT p : E₁ ⊗[ℝ] E₂)) =
        (Matrix.gram ℝ fun i => (bL₁ i : E₁)) ⊗ₖ (Matrix.gram ℝ fun j => (bL₂ j : E₂)) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.gram_apply, Matrix.kronecker_apply]
    rw [basisOfTensorBases_apply, basisOfTensorBases_apply]
    have hb1 (k) : (bL₁ k : E₁) = b₁ k := by simp [bL₁, Basis.span_apply]
    have hb2 (k) : (bL₂ k : E₂) = b₂ k := by simp [bL₂, Basis.span_apply]
    rw [hb1, hb1, hb2, hb2]
    exact TensorProduct.inner_tmul ℝ (b₁ i₁) (b₁ j₁) (b₂ i₂) (b₂ j₂)
  have hsqrt_pow : ∀ (a : ℝ) (ha : 0 ≤ a) (n : ℕ), √(a ^ n) = √a ^ n := fun a ha n => by
    rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg a) n), ← pow_mul, mul_comm, pow_mul,
      Real.sq_sqrt ha]
  rw [latticeDet_eq_sqrt_det_gram bT, latticeDet_eq_sqrt_det_gram bL₁,
    latticeDet_eq_sqrt_det_gram bL₂, hgram, Matrix.det_kronecker,
    Fintype.card_fin, Fintype.card_fin]
  conv_rhs => rw [h1, h2]
  have hd1 : 0 ≤ (Matrix.gram ℝ fun i => (bL₁ i : E₁)).det :=
    det_gram_nonneg fun i => (bL₁ i : E₁)
  have hd2 : 0 ≤ (Matrix.gram ℝ fun j => (bL₂ j : E₂)).det :=
    det_gram_nonneg fun j => (bL₂ j : E₂)
  rw [Real.sqrt_mul (pow_nonneg hd1 _), hsqrt_pow _ hd1, hsqrt_pow _ hd2]

/-- Normalized determinant multiplicativity `nd(L₁ ⊗ L₂) = nd(L₁) * nd(L₂)`. -/
theorem normalizedDet_tensorLattice {L₁ : Submodule ℤ E₁} {L₂ : Submodule ℤ E₂}
    [DiscreteTopology L₁] [DiscreteTopology L₂] (hL₁ : L₁ ≠ ⊥) (hL₂ : L₂ ≠ ⊥) :
    normalizedDet (tensorLattice L₁ L₂) = normalizedDet L₁ * normalizedDet L₂ := by
  have hr1 : 0 < finrank ℤ L₁ := finrank_pos_of_ne_bot hL₁
  have hr2 : 0 < finrank ℤ L₂ := finrank_pos_of_ne_bot hL₂
  have hr12 : 0 < finrank ℤ (tensorLattice L₁ L₂) := by
    rw [finrank_tensorLattice L₁ L₂]
    exact Nat.mul_pos hr1 hr2
  have hT0 : tensorLattice L₁ L₂ ≠ ⊥ := fun h => by
    rw [h, finrank_bot] at hr12
    exact hr12.false
  have hd1 : 0 < latticeDet L₁ := latticeDet_pos L₁
  have hd2 : 0 < latticeDet L₂ := latticeDet_pos L₂
  have hpow : (normalizedDet L₁ * normalizedDet L₂) ^ finrank ℤ (tensorLattice L₁ L₂) =
      latticeDet (tensorLattice L₁ L₂) := by
    rw [finrank_tensorLattice L₁ L₂, mul_pow, pow_mul, normalizedDet_pow_finrank hr1,
      pow_mul', normalizedDet_pow_finrank hr2, latticeDet_tensorLattice L₁ L₂]
  have hrpow :
      (normalizedDet (tensorLattice L₁ L₂)) ^ finrank ℤ (tensorLattice L₁ L₂) =
        (normalizedDet L₁ * normalizedDet L₂) ^ finrank ℤ (tensorLattice L₁ L₂) := by
    rw [normalizedDet_pow_finrank hr12, hpow]
  have h1 := normalizedDet_nonneg (tensorLattice L₁ L₂)
  have h2 := mul_nonneg (normalizedDet_nonneg L₁) (normalizedDet_nonneg L₂)
  exact (pow_left_inj₀ h1 h2 hr12.ne').mp hrpow

/-- The minimum normalized determinant of `L₁ ⊗ L₂` is at most `nd_min(L₁) * nd_min(L₂)`. -/
theorem minNormalizedDet_tensorLattice_le {L₁ : Submodule ℤ E₁} {L₂ : Submodule ℤ E₂}
    [DiscreteTopology L₁] [DiscreteTopology L₂] (hL₁ : L₁ ≠ ⊥) (hL₂ : L₂ ≠ ⊥) :
    minNormalizedDet (tensorLattice L₁ L₂) ≤ minNormalizedDet L₁ * minNormalizedDet L₂ := by
  have h1 : ∀ U₁ ≤ L₁, U₁ ≠ ⊥ → ∀ U₂ ≤ L₂, U₂ ≠ ⊥ →
      minNormalizedDet (tensorLattice L₁ L₂) ≤ normalizedDet U₁ * normalizedDet U₂ := by
    intro U₁ hU₁ hU₁0 U₂ hU₂ hU₂0
    have : DiscreteTopology U₁ := DiscreteTopology.of_subset inferInstance hU₁
    have : DiscreteTopology U₂ := DiscreteTopology.of_subset inferInstance hU₂
    have hsub : tensorLattice U₁ U₂ ≤ tensorLattice L₁ L₂ := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact tmul_mem_tensorLattice (hU₁ hx) (hU₂ hy)
    have hr1 : 0 < finrank ℤ U₁ := finrank_pos_of_ne_bot hU₁0
    have hr2 : 0 < finrank ℤ U₂ := finrank_pos_of_ne_bot hU₂0
    have hT0 : tensorLattice U₁ U₂ ≠ ⊥ := fun h => by
      have hpos : 0 < finrank ℤ (tensorLattice U₁ U₂) := by
        rw [finrank_tensorLattice U₁ U₂]
        exact Nat.mul_pos hr1 hr2
      rw [h, finrank_bot] at hpos
      exact hpos.false
    calc minNormalizedDet (tensorLattice L₁ L₂)
        ≤ normalizedDet (tensorLattice U₁ U₂) := minNormalizedDet_le_normalizedDet hsub hT0
      _ = normalizedDet U₁ * normalizedDet U₂ := normalizedDet_tensorLattice hU₁0 hU₂0
  have hbdd1 : BddBelow (normalizedDet '' {U₁ | U₁ ≤ L₁ ∧ U₁ ≠ ⊥}) :=
    ⟨0, fun _ ⟨U, _, h⟩ => h ▸ normalizedDet_nonneg U⟩
  have hne1 : (normalizedDet '' {U₁ | U₁ ≤ L₁ ∧ U₁ ≠ ⊥}).Nonempty :=
    ⟨normalizedDet L₁, L₁, ⟨le_rfl, hL₁⟩, rfl⟩
  have hbdd2 : BddBelow (normalizedDet '' {U₂ | U₂ ≤ L₂ ∧ U₂ ≠ ⊥}) :=
    ⟨0, fun _ ⟨U, _, h⟩ => h ▸ normalizedDet_nonneg U⟩
  have hne2 : (normalizedDet '' {U₂ | U₂ ≤ L₂ ∧ U₂ ≠ ⊥}).Nonempty :=
    ⟨normalizedDet L₂, L₂, ⟨le_rfl, hL₂⟩, rfl⟩
  have hle_right (U₁ : Submodule ℤ E₁) (hU₁ : U₁ ≤ L₁) (hU₁0 : U₁ ≠ ⊥) :
      minNormalizedDet (tensorLattice L₁ L₂) ≤ normalizedDet U₁ * minNormalizedDet L₂ := by
    have : DiscreteTopology U₁ := DiscreteTopology.of_subset inferInstance hU₁
    have hpos1 : 0 < normalizedDet U₁ := normalizedDet_pos hU₁0
    rw [← div_le_iff₀' hpos1]
    exact (le_minNormalizedDet_iff hL₂).mpr fun U₂ hU₂ hU₂0 =>
      (div_le_iff₀' hpos1).mpr (h1 U₁ hU₁ hU₁0 U₂ hU₂ hU₂0)
  have hpos2 : 0 < minNormalizedDet L₂ := minNormalizedDet_pos hL₂
  rw [← div_le_iff₀ hpos2]
  exact (le_minNormalizedDet_iff hL₁).mpr fun U₁ hU₁ hU₁0 =>
    (div_le_iff₀ hpos2).mpr (hle_right U₁ hU₁ hU₁0)

end TensorBasics

/-! ### 2. Filtration determinant bounds and norm-nonincreasing maps -/

section Filtration

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A linear map `P` that is norm-nonincreasing on `span ℝ U` and injective on `U` cannot
increase the lattice determinant of `U`. -/
theorem latticeDet_map_le_of_norm_le [FiniteDimensional ℝ E]
    (U : Submodule ℤ E) [DiscreteTopology U] (P : E →ₗ[ℝ] F)
    (hP : ∀ x ∈ Submodule.span ℝ (U : Set E), ‖P x‖ ≤ ‖x‖)
    (hinj : ∀ x ∈ U, P x = 0 → x = 0) :
    latticeDet (U.map (P.restrictScalars ℤ)) ≤ latticeDet U := by
  obtain ⟨b, hb_li, hb_span⟩ := exists_basis_of_discrete U
  have hb_Z : LinearIndependent ℤ b := hb_li.restrict_scalars (fun a c h => by simpa using h)
  let bU : Basis (Fin _) ℤ U := (Basis.span hb_Z).map (LinearEquiv.ofEq _ _ hb_span)
  let fMap : U →ₗ[ℤ] U.map (P.restrictScalars ℤ) :=
    { toFun := fun x => ⟨P x.val, ⟨x.val, x.property, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (map_add P x.val y.val)
      map_smul' := fun c x => Subtype.ext (map_zsmul P c x.val) }
  let eMap : U ≃ₗ[ℤ] U.map (P.restrictScalars ℤ) :=
    LinearEquiv.ofBijective fMap
      ⟨fun x y hxy => Subtype.ext (sub_eq_zero.mp (hinj _ (U.sub_mem x.property y.property)
        (by
          rw [map_sub, sub_eq_zero]
          simpa [fMap] using congrArg Subtype.val hxy))),
       fun ⟨_, ⟨x, hx, rfl⟩⟩ => ⟨⟨x, hx⟩, rfl⟩⟩
  let bPU : Basis (Fin _) ℤ (U.map (P.restrictScalars ℤ)) := bU.map eMap
  have hbPU (j : Fin _) : (bPU j : F) = P (bU j : E) := rfl
  rw [latticeDet_eq_prod_norm_gramSchmidt bU, latticeDet_eq_prod_norm_gramSchmidt bPU]
  have hP_span : ∀ y ∈ Submodule.span ℝ (Set.range fun j => (bU j : E)), ‖P y‖ ≤ 1 * ‖y‖ := by
    intro y hy
    rw [one_mul]
    refine hP y ?_
    exact Submodule.span_mono (Set.range_subset_iff.mpr fun j => (bU j).property) hy
  have hle := prod_norm_gramSchmidt_map_le hP_span
  simpa [hbPU, Function.comp_def, one_pow, one_mul] using hle

private theorem norm_orthogonal_projection_le (W : Submodule ℝ E) [W.HasOrthogonalProjection]
    (x : E) : ‖W.starProjection x‖ ≤ ‖x‖ :=
  W.norm_starProjection_apply_le x

/-- For a rank-`1` submodule, `normalizedDet` coincides with `latticeDet`. -/
theorem normalizedDet_eq_of_finrank_eq_one {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] {U : Submodule ℤ E'} (hU : finrank ℤ U = 1) :
    normalizedDet U = latticeDet U := by
  simpa [hU] using normalizedDet_pow_finrank (by omega : 0 < finrank ℤ U)

/-- For any discrete rank-1 lattice `K`, `minNormalizedDet K = latticeDet K`. -/
theorem minNormalizedDet_eq_latticeDet_of_finrank_eq_one {E' : Type*}
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    {K : Submodule ℤ E'} [DiscreteTopology K] (hK : finrank ℤ K = 1) :
    minNormalizedDet K = latticeDet K := by
  have hK0 : K ≠ ⊥ := fun h => by rw [h, finrank_bot] at hK; omega
  have : Module.Finite ℤ K := Module.Finite.of_basis (discreteFinBasis K)
  refine le_antisymm ((minNormalizedDet_le_normalizedDet le_rfl hK0).trans_eq
    (normalizedDet_eq_of_finrank_eq_one hK)) ?_
  refine (le_minNormalizedDet_iff hK0).mpr fun U hU hU0 => ?_
  have : DiscreteTopology U := DiscreteTopology.of_subset inferInstance hU
  have hrkU : finrank ℤ U = 1 := by
    have h1 : finrank ℤ U ≤ 1 := (Submodule.finrank_mono hU).trans_eq hK
    have h0 : 1 ≤ finrank ℤ U := finrank_pos_of_ne_bot hU0
    omega
  rw [normalizedDet_eq_of_finrank_eq_one hrkU]
  exact latticeDet_le_of_le_of_finrank_eq hU (hrkU.trans hK.symm)

private theorem span_int_eq_of_basis {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] {U : Submodule ℤ E'}
    [DiscreteTopology U] :
    Submodule.span ℤ (Set.range fun j => ((discreteFinBasis U) j : E')) = U := by
  change Submodule.span ℤ (Set.range (U.subtype ∘ discreteFinBasis U)) = U
  rw [Set.range_comp, ← Submodule.map_span, (discreteFinBasis U).span_eq, Submodule.map_top,
    Submodule.range_subtype]

/-- Any finite `ℤ`-basis of a discrete `ℤ`-submodule is `ℝ`-linearly independent. -/
theorem linearIndependent_coe_of_discrete {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] {U : Submodule ℤ E'}
    [DiscreteTopology U] {r : ℕ} (b : Basis (Fin r) ℤ U) :
    LinearIndependent ℝ fun i => (b i : E') := by
  have hU_span : Submodule.span ℝ (Set.range fun i => (b i : E')) =
      Submodule.span ℝ (U : Set E') :=
    (span_real_eq_span_basis b).symm
  have hcard : Fintype.card (Fin r) =
      finrank ℝ (Submodule.span ℝ (U : Set E')) := by
    rw [Fintype.card_fin, ← finrank_eq_finrank_span U,
      Module.finrank_eq_card_basis b, Fintype.card_fin]
  let f' : Fin r → Submodule.span ℝ (U : Set E') :=
    fun i => ⟨(b i : E'), Submodule.subset_span (b i).property⟩
  have hli' : LinearIndependent ℝ f' :=
    linearIndependent_of_top_le_span_of_card_eq_finrank
      (by
        intro x _
        have hx : (x : E') ∈ Submodule.span ℝ (Set.range fun i => (b i : E')) :=
          hU_span.symm ▸ x.property
        suffices ∀ (y : E') (hy : y ∈ Submodule.span ℝ (Set.range fun i => (b i : E'))),
            (⟨y, hU_span ▸ hy⟩ : Submodule.span ℝ (U : Set E')) ∈ Submodule.span ℝ (Set.range f')
          from this x.val hx
        intro y hy
        induction hy using Submodule.span_induction with
        | mem z hz =>
            obtain ⟨i, hi⟩ := hz
            exact Submodule.subset_span ⟨i, Subtype.ext hi⟩
        | zero => exact Submodule.zero_mem _
        | add a b ha hb h1 h2 => exact Submodule.add_mem _ h1 h2
        | smul c a ha h1 => exact Submodule.smul_mem _ c h1) hcard
  exact hli'.map' (Submodule.span ℝ (U : Set E')).subtype (Submodule.ker_subtype _)

/-- Determinant multiplicativity along any saturated sublattice `K ≤ M`:
`det M = det K * det (quotientLattice K M)`. -/
theorem latticeDet_eq_mul_of_isSaturated {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] {K M : Submodule ℤ E'}
    [DiscreteTopology M] (hsat : IsSaturated K M) :
    latticeDet M = latticeDet K * latticeDet (quotientLattice K M) := by
  have : DiscreteTopology K := DiscreteTopology.of_subset inferInstance hsat.1
  have : DiscreteTopology (quotientLattice K M) := discreteTopology_quotientLattice hsat.1
  let bM := discreteFinBasis M
  let bK := discreteFinBasis K
  let bQ := discreteFinBasis (quotientLattice K M)
  rw [latticeDet_eq_prod_norm_gramSchmidt bM, latticeDet_eq_prod_norm_gramSchmidt bK,
    latticeDet_eq_prod_norm_gramSchmidt bQ]
  exact hsat.prod_norm_gramSchmidt_eq_mul (linearIndependent_coe_of_discrete bM)
    span_int_eq_of_basis (linearIndependent_coe_of_discrete bK)
    span_int_eq_of_basis (linearIndependent_coe_of_discrete bQ)
    span_int_eq_of_basis

/-- Gram matrix of linear combinations: `gram ℝ (fun j => ∑ i, M i j • u i) = Mᵀ * gram ℝ u * M`. -/
theorem gram_linearCombination {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] {ι κ : Type*} [Fintype ι]
    (u : ι → E') (M : Matrix ι κ ℝ) :
    Matrix.gram ℝ (fun j => ∑ i, M i j • u i) = Mᵀ * Matrix.gram ℝ u * M := by
  ext j₁ j₂
  rw [Matrix.gram_apply, sum_inner]
  simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right]
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Matrix.gram_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Identification of the projected filtration quotient `M_q` with an injective orthogonal
projection image of `quotientLattice (M ∩ span ℝ Λ₁) M`. -/
private theorem filtration_quotient_eq_map [FiniteDimensional ℝ E] (Λ₁ M : Submodule ℤ E) :
    let V₁ := Submodule.span ℝ (Λ₁ : Set E)
    let M₁ := M ⊓ V₁.restrictScalars ℤ
    let Q_M := quotientLattice M₁ M
    let Mq := M.map ((V₁ᗮ.starProjection : E →ₗ[ℝ] E).restrictScalars ℤ)
    Mq = Q_M.map ((V₁ᗮ.starProjection : E →ₗ[ℝ] E).restrictScalars ℤ) ∧
      (∀ y ∈ Q_M, V₁ᗮ.starProjection y = 0 → y = 0) := by
  intro V₁ M₁ Q_M Mq
  let W₁ := Submodule.span ℝ (M₁ : Set E)
  have hW₁_le : W₁ ≤ V₁ := Submodule.span_le.mpr fun _ hx => hx.2
  have hP_proj (x : E) :
      V₁ᗮ.starProjection (W₁ᗮ.starProjection x) = V₁ᗮ.starProjection x := by
    have hsplit := Submodule.starProjection_add_starProjection_orthogonal (K := W₁) x
    have hkill : V₁ᗮ.starProjection (W₁.starProjection x) = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff V₁ᗮ).mpr (by
        rw [Submodule.orthogonal_orthogonal]
        exact hW₁_le (Submodule.starProjection_apply_mem _ _))
    have h2 := congrArg V₁ᗮ.starProjection hsplit
    rw [map_add, hkill, zero_add] at h2
    exact h2
  refine ⟨?_, fun y hy hy0 => ?_⟩
  · ext z
    simp only [Mq, Q_M, quotientLattice, Submodule.mem_map, LinearMap.coe_restrictScalars,
      ContinuousLinearMap.coe_coe]
    exact ⟨fun ⟨x, hx, hxz⟩ => ⟨W₁ᗮ.starProjection x, ⟨x, hx, rfl⟩, hxz ▸ hP_proj x⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, hxz⟩ => ⟨x, hx, hxz ▸ (hP_proj x).symm⟩⟩
  · obtain ⟨x, hxM, rfl⟩ := hy
    have hproj0 : V₁ᗮ.starProjection x = 0 := by
      change V₁ᗮ.starProjection (W₁ᗮ.starProjection x) = 0 at hy0
      rwa [hP_proj x] at hy0
    have hxV : x ∈ V₁ := by
      have := (Submodule.starProjection_apply_eq_zero_iff V₁ᗮ).mp hproj0
      rwa [Submodule.orthogonal_orthogonal] at this
    exact (Submodule.starProjection_apply_eq_zero_iff W₁ᗮ).mpr
      (W₁.le_orthogonal_orthogonal (Submodule.subset_span ⟨hxM, hxV⟩))

/-- Filtration determinant inequality: for any submodule `Λ₁ : Submodule ℤ E` and any
sublattice `M ≤ Λ` of a discrete lattice `Λ`, the intersection `M₁ := M ∩ (span ℝ Λ₁)` and
orthogonal projection `M_q := π_{(span Λ₁)ᗮ}(M)` satisfy `rk M₁ + rk M_q = rk M` and
`det M₁ * det M_q ≤ det M`. -/
theorem latticeDet_filtration_le [FiniteDimensional ℝ E]
    {Λ₁ Λ M : Submodule ℤ E} [DiscreteTopology Λ] (hM : M ≤ Λ) :
    let V₁ := Submodule.span ℝ (Λ₁ : Set E)
    let M₁ := M ⊓ V₁.restrictScalars ℤ
    let Mq := M.map ((V₁ᗮ.starProjection : E →ₗ[ℝ] E).restrictScalars ℤ)
    finrank ℤ M₁ + finrank ℤ Mq = finrank ℤ M ∧
      latticeDet M₁ * latticeDet Mq ≤ latticeDet M := by
  intro V₁ M₁ Mq
  have : DiscreteTopology M := DiscreteTopology.of_subset inferInstance hM
  have : DiscreteTopology M₁ := DiscreteTopology.of_subset inferInstance inf_le_left
  have hM₁_sat : IsSaturated M₁ M := isSaturated_inf M V₁
  let Q_M := quotientLattice M₁ M
  have : DiscreteTopology Q_M := discreteTopology_quotientLattice hM₁_sat.1
  obtain ⟨hMq_eq, hinj⟩ := filtration_quotient_eq_map Λ₁ M
  dsimp only [Mq, Q_M] at hMq_eq hinj ⊢
  have hrk : finrank ℤ M₁ + finrank ℤ Mq = finrank ℤ M := by
    have hadd := finrank_span_add_quotientLattice hM₁_sat.1
    let fQ : Q_M →ₗ[ℤ] Q_M.map ((V₁ᗮ.starProjection : E →ₗ[ℝ] E).restrictScalars ℤ) :=
      { toFun := fun x => ⟨V₁ᗮ.starProjection x.val, ⟨x.val, x.property, rfl⟩⟩
        map_add' := fun x y => Subtype.ext (map_add _ x.val y.val)
        map_smul' := fun c x => Subtype.ext (map_zsmul _ c x.val) }
    let eQ : Q_M ≃ₗ[ℤ] Q_M.map ((V₁ᗮ.starProjection : E →ₗ[ℝ] E).restrictScalars ℤ) :=
      LinearEquiv.ofBijective fQ
        ⟨fun x y hxy => Subtype.ext (sub_eq_zero.mp (hinj _ (Q_M.sub_mem x.property y.property)
          (by rw [map_sub, sub_eq_zero]; simpa [fQ] using congrArg Subtype.val hxy))),
         fun ⟨_, ⟨x, hx, rfl⟩⟩ => ⟨⟨x, hx⟩, rfl⟩⟩
    have hrk_Q : finrank ℤ Q_M = finrank ℤ Mq :=
      (LinearEquiv.finrank_eq eQ).trans
        (congrArg (fun S : Submodule ℤ E => finrank ℤ S) hMq_eq.symm)
    rw [finrank_eq_finrank_span M₁, finrank_eq_finrank_span M, ← hrk_Q,
      finrank_eq_finrank_span Q_M]
    exact hadd
  refine ⟨hrk, ?_⟩
  have hdet_split : latticeDet M = latticeDet M₁ * latticeDet Q_M :=
    latticeDet_eq_mul_of_isSaturated hM₁_sat
  have hQ_le : latticeDet Mq ≤ latticeDet Q_M := by
    dsimp only [Mq]; rw [hMq_eq]
    exact latticeDet_map_le_of_norm_le Q_M V₁ᗮ.starProjection.toLinearMap
      (fun x _ => norm_orthogonal_projection_le V₁ᗮ x) hinj
  rw [hdet_split]
  exact mul_le_mul_of_nonneg_left hQ_le (latticeDet_nonneg M₁)

/-- Lower-bound transfer along a saturated sublattice: if both `Λ₁` and `quotientLattice Λ₁ Λ`
have minimum normalized determinant at least `c ≥ 0`, then `c ≤ minNormalizedDet Λ`. -/
theorem le_minNormalizedDet_of_isSaturated_quotient [FiniteDimensional ℝ E]
    {Λ₁ Λ : Submodule ℤ E} [DiscreteTopology Λ] (hΛ : Λ ≠ ⊥)
    (hsat : IsSaturated Λ₁ Λ) {c : ℝ} (hc : 0 ≤ c)
    (hc₁ : Λ₁ ≠ ⊥ → c ≤ minNormalizedDet Λ₁)
    (hcQ : quotientLattice Λ₁ Λ ≠ ⊥ → c ≤ minNormalizedDet (quotientLattice Λ₁ Λ)) :
    c ≤ minNormalizedDet Λ := by
  refine (le_minNormalizedDet_iff hΛ).mpr fun M hM hM0 => ?_
  have : DiscreteTopology M := DiscreteTopology.of_subset inferInstance hM
  obtain ⟨hrk, hdet⟩ := latticeDet_filtration_le hM
  set V₁ := Submodule.span ℝ (Λ₁ : Set E)
  set M₁ := M ⊓ V₁.restrictScalars ℤ
  set Mq := M.map ((V₁ᗮ.starProjection : E →ₗ[ℝ] E).restrictScalars ℤ)
  have hM₁_le : M₁ ≤ Λ₁ := fun x ⟨hxM, hxV⟩ => hsat.2 x (hM hxM) hxV
  have hMq_le : Mq ≤ quotientLattice Λ₁ Λ := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hM hx, rfl⟩
  have hpow₁ : c ^ finrank ℤ M₁ ≤ latticeDet M₁ := by
    by_cases h0 : M₁ = ⊥
    · rw [h0, finrank_bot, pow_zero, latticeDet_bot_eq_one]
    · have : DiscreteTopology M₁ := DiscreteTopology.of_subset inferInstance inf_le_left
      have hnd : c ≤ normalizedDet M₁ :=
        (hc₁ (fun h => h0 (eq_bot_iff.mpr (h ▸ hM₁_le)))).trans
          (minNormalizedDet_le_normalizedDet hM₁_le h0)
      calc c ^ finrank ℤ M₁ ≤ normalizedDet M₁ ^ finrank ℤ M₁ := pow_le_pow_left₀ hc hnd _
        _ = latticeDet M₁ := normalizedDet_pow_finrank (finrank_pos_of_ne_bot h0)
  have hpowQ : c ^ finrank ℤ Mq ≤ latticeDet Mq := by
    by_cases h0 : Mq = ⊥
    · rw [h0, finrank_bot, pow_zero, latticeDet_bot_eq_one]
    · have : DiscreteTopology (quotientLattice Λ₁ Λ) := discreteTopology_quotientLattice hsat.1
      have : DiscreteTopology Mq := DiscreteTopology.of_subset inferInstance hMq_le
      have hnd : c ≤ normalizedDet Mq :=
        (hcQ (fun h => h0 (eq_bot_iff.mpr (h ▸ hMq_le)))).trans
          (minNormalizedDet_le_normalizedDet hMq_le h0)
      calc c ^ finrank ℤ Mq ≤ normalizedDet Mq ^ finrank ℤ Mq := pow_le_pow_left₀ hc hnd _
        _ = latticeDet Mq := normalizedDet_pow_finrank (finrank_pos_of_ne_bot h0)
  have hpowM : c ^ finrank ℤ M ≤ latticeDet M := by
    calc c ^ finrank ℤ M = c ^ (finrank ℤ M₁ + finrank ℤ Mq) := by rw [hrk]
      _ = c ^ finrank ℤ M₁ * c ^ finrank ℤ Mq := pow_add _ _ _
      _ ≤ latticeDet M₁ * latticeDet Mq :=
          mul_le_mul hpow₁ hpowQ (pow_nonneg hc _) (latticeDet_nonneg M₁)
      _ ≤ latticeDet M := hdet
  have hMpos : 0 < finrank ℤ M := finrank_pos_of_ne_bot hM0
  have hrpow := Real.rpow_le_rpow (pow_nonneg hc _) hpowM
    (inv_nonneg.mpr (Nat.cast_nonneg (finrank ℤ M)))
  rwa [← Real.rpow_natCast, ← Real.rpow_mul hc, mul_inv_cancel₀ (by exact_mod_cast hMpos.ne'),
    Real.rpow_one, ← normalizedDet_eq] at hrpow

end Filtration

/-! ### 3. Equality, linear isometries, and duality for tensor lattices -/

section DualAndIsometry

variable {E F E₁ E₂ : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]

/-- Base-change determinant identity: if `V ≤ U` have equal finite `ℤ`-rank and transition
matrix `A = bU.toMatrix bV`, then `(det V)^2 = (det A)^2 * (det U)^2`. -/
theorem latticeDet_sq_eq_toMatrix_det_sq {V U : Submodule ℤ E} [DiscreteTopology U]
    [DiscreteTopology V] (hVU : V ≤ U) (hrk : finrank ℤ V = finrank ℤ U) :
    let bU := discreteFinBasis U
    let bV := (discreteFinBasis V).reindex (finCongr hrk)
    let A := bU.toMatrix fun j => ⟨(bV j : E), hVU (bV j).property⟩
    (latticeDet V) ^ 2 = (A.det : ℝ) ^ 2 * (latticeDet U) ^ 2 := by
  intro bU bV A
  let bV_in_U : Fin (finrank ℤ U) → U := fun j => ⟨(bV j : E), hVU (bV j).property⟩
  have hcol (k : Fin (finrank ℤ U)) :
      (bV k : E) = ∑ p, ((A p k : ℤ) : ℝ) • (bU p : E) := by
    calc (bV k : E) = U.subtype (∑ p, A p k • bU p) :=
          congrArg U.subtype (bU.sum_toMatrix_smul_self bV_in_U k).symm
      _ = ∑ p, ((A p k : ℤ) : ℝ) • (bU p : E) := by
          simp only [map_sum, map_smul, Submodule.coe_subtype, ← Int.cast_smul_eq_zsmul ℝ]
  have hgram : Matrix.gram ℝ (fun i => (bV i : E)) =
      Matrix.transpose ((Int.castRingHom ℝ).mapMatrix A) *
        Matrix.gram ℝ (fun i => (bU i : E)) * (Int.castRingHom ℝ).mapMatrix A := by
    have hfun : (fun i => (bV i : E)) = fun k => ∑ p, ((A p k : ℤ) : ℝ) • (bU p : E) :=
      funext hcol
    simpa [hfun] using
      gram_linearCombination (fun p => (bU p : E)) ((Int.castRingHom ℝ).mapMatrix A)
  rw [latticeDet_eq_sqrt_det_gram bV, latticeDet_eq_sqrt_det_gram bU,
    Real.sq_sqrt (det_gram_nonneg _), Real.sq_sqrt (det_gram_nonneg _), hgram,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, ← RingHom.map_det (Int.castRingHom ℝ)]
  simp only [Int.coe_castRingHom]
  ring

/-- If `V ≤ U` have the same finite `ℤ`-rank and equal determinants (with `U` discrete), then
`V = U`. -/
theorem eq_of_le_of_latticeDet_eq {V U : Submodule ℤ E} [DiscreteTopology U]
    (hVU : V ≤ U) (hrk : finrank ℤ V = finrank ℤ U) (hdet : latticeDet V = latticeDet U) :
    V = U := by
  by_cases hU0 : U = ⊥
  · exact le_antisymm hVU (hU0 ▸ bot_le)
  have : DiscreteTopology V := DiscreteTopology.of_subset inferInstance hVU
  let bU := discreteFinBasis U
  let bV := (discreteFinBasis V).reindex (finCongr hrk)
  let bV_in_U : Fin (finrank ℤ U) → U := fun j => ⟨(bV j : E), hVU (bV j).property⟩
  let A := bU.toMatrix bV_in_U
  have hsq_det : (latticeDet V) ^ 2 = (A.det : ℝ) ^ 2 * (latticeDet U) ^ 2 :=
    latticeDet_sq_eq_toMatrix_det_sq hVU hrk
  have hAdet_sq : (A.det : ℝ) ^ 2 = 1 := by
    have hpos : 0 < latticeDet U := latticeDet_pos U
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by nlinarith [hdet, hsq_det])).resolve_right
      (pow_ne_zero 2 hpos.ne'))
  have hAdet : A.det = 1 ∨ A.det = -1 :=
    (sq_eq_one_iff.mp hAdet_sq).imp (fun h => by exact_mod_cast h) (fun h => by exact_mod_cast h)
  refine le_antisymm hVU fun x hx => ?_
  have hbV_mem : ∀ i, (bU i : E) ∈ V := fun i => by
    have hcomb : A.det • bU i = ∑ j, A.adjugate j i • bV_in_U j := by
      calc A.det • bU i = ∑ k, (A.det * (1 : Matrix _ _ ℤ) k i) • bU k := by
            simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_smul, zero_smul,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        _ = ∑ k, ((A * A.adjugate) k i) • bU k := by
            simp only [Matrix.mul_adjugate, Matrix.smul_apply, smul_eq_mul]
        _ = ∑ k, (∑ j, A k j * A.adjugate j i) • bU k := by simp only [Matrix.mul_apply]
        _ = ∑ j, ∑ k, A.adjugate j i • (A k j • bU k) := by
            simp_rw [Finset.sum_smul, smul_smul, mul_comm]; exact Finset.sum_comm
        _ = ∑ j, A.adjugate j i • bV_in_U j := Finset.sum_congr rfl fun j _ => by
            rw [← Finset.smul_sum, bU.sum_toMatrix_smul_self bV_in_U j]
    have hmem : (A.det • bU i : U) ∈ V.comap U.subtype := by
      change ((A.det • bU i : U) : E) ∈ V
      rw [hcomb, Submodule.coe_sum]
      exact Submodule.sum_mem _ fun j _ =>
        V.smul_mem _ (by simp only [bV_in_U]; exact (bV j).property)
    have hmul_det : A.det * A.det = 1 := by rcases hAdet with h | h <;> simp [h]
    change (bU i : E) ∈ V
    have hmem' : (A.det • (A.det • bU i) : U) ∈ V.comap U.subtype :=
      (V.comap U.subtype).smul_mem A.det hmem
    rwa [smul_smul, hmul_det, one_smul] at hmem'
  have hx_sum := congrArg U.subtype (bU.sum_repr ⟨x, hx⟩).symm
  simp only [map_sum, map_zsmul, Submodule.coe_subtype] at hx_sum
  rw [hx_sum]
  exact Submodule.sum_mem _ fun i _ => V.smul_mem _ (hbV_mem i)

omit [FiniteDimensional ℝ F] in
/-- Mapping a discrete `ℤ`-submodule by a linear isometry preserves discreteness. -/
theorem discreteTopology_map_isometry (f : E →ₗᵢ[ℝ] F) (L : Submodule ℤ E)
    [DiscreteTopology L] : DiscreteTopology (L.map (f.toLinearMap.restrictScalars ℤ)) := by
  obtain ⟨b, hb_li, hb_span⟩ := exists_basis_of_discrete L
  have hfb_li : LinearIndependent ℝ (f ∘ b) :=
    hb_li.map' f.toLinearMap (LinearMap.ker_eq_bot.mpr f.injective)
  have hspan : Submodule.span ℤ (Set.range (f ∘ b)) =
      L.map (f.toLinearMap.restrictScalars ℤ) := by
    change Submodule.span ℤ (Set.range ((f.toLinearMap.restrictScalars ℤ) ∘ b)) = _
    rw [Set.range_comp, ← Submodule.map_span, hb_span]
  rw [← hspan]
  exact discreteTopology_span_int hfb_li

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Mapping a `ℤ`-submodule by a linear isometry preserves `ℤ`-rank. -/
theorem finrank_map_isometry (f : E →ₗᵢ[ℝ] F) (L : Submodule ℤ E) :
    finrank ℤ (L.map (f.toLinearMap.restrictScalars ℤ)) = finrank ℤ L :=
  (LinearEquiv.ofBijective
    ({ toFun := fun x => ⟨f x.val, ⟨x.val, x.property, rfl⟩⟩
       map_add' := fun x y => Subtype.ext (map_add f x.val y.val)
       map_smul' := fun c x => Subtype.ext (map_zsmul f c x.val) } :
      L →ₗ[ℤ] L.map (f.toLinearMap.restrictScalars ℤ))
    ⟨fun _ _ hxy => Subtype.ext (f.injective (congrArg Subtype.val hxy)),
     fun ⟨_, x, hx, rfl⟩ => ⟨⟨x, hx⟩, rfl⟩⟩).finrank_eq.symm

omit [FiniteDimensional ℝ F] in
/-- Mapping a discrete `ℤ`-submodule by a linear isometry preserves `latticeDet`. -/
theorem latticeDet_map_isometry (f : E →ₗᵢ[ℝ] F) (L : Submodule ℤ E) [DiscreteTopology L] :
    latticeDet (L.map (f.toLinearMap.restrictScalars ℤ)) = latticeDet L := by
  have : DiscreteTopology (L.map (f.toLinearMap.restrictScalars ℤ)) :=
    discreteTopology_map_isometry f L
  let b := discreteFinBasis L
  let e : L ≃ₗ[ℤ] L.map (f.toLinearMap.restrictScalars ℤ) :=
    LinearEquiv.ofBijective
      ({ toFun := fun x => ⟨f x.val, ⟨x.val, x.property, rfl⟩⟩
         map_add' := fun x y => Subtype.ext (map_add f x.val y.val)
         map_smul' := fun c x => Subtype.ext (map_zsmul f c x.val) } :
        L →ₗ[ℤ] L.map (f.toLinearMap.restrictScalars ℤ))
      ⟨fun _ _ hxy => Subtype.ext (f.injective (congrArg Subtype.val hxy)),
       fun ⟨_, x, hx, rfl⟩ => ⟨⟨x, hx⟩, rfl⟩⟩
  let b' := b.map e
  have hgram : Matrix.gram ℝ (fun i => (b' i : F)) = Matrix.gram ℝ (fun i => (b i : E)) := by
    ext i j
    simp only [Matrix.gram_apply, b', Basis.map_apply, e]
    exact f.inner_map_map _ _
  rw [latticeDet_eq_sqrt_det_gram b', latticeDet_eq_sqrt_det_gram b, hgram]

omit [FiniteDimensional ℝ F] in
/-- Mapping a discrete `ℤ`-submodule by a linear isometry preserves `normalizedDet`. -/
theorem normalizedDet_map_isometry (f : E →ₗᵢ[ℝ] F) (L : Submodule ℤ E) [DiscreteTopology L] :
    normalizedDet (L.map (f.toLinearMap.restrictScalars ℤ)) = normalizedDet L := by
  have : DiscreteTopology (L.map (f.toLinearMap.restrictScalars ℤ)) :=
    discreteTopology_map_isometry f L
  simp only [normalizedDet_eq, latticeDet_map_isometry, finrank_map_isometry]

omit [FiniteDimensional ℝ F] in
/-- Mapping a discrete `ℤ`-submodule by a linear isometry preserves `minNormalizedDet`. -/
theorem minNormalizedDet_map_isometry (f : E →ₗᵢ[ℝ] F) (L : Submodule ℤ E)
    [DiscreteTopology L] (hL : L ≠ ⊥) :
    minNormalizedDet (L.map (f.toLinearMap.restrictScalars ℤ)) = minNormalizedDet L := by
  have : DiscreteTopology (L.map (f.toLinearMap.restrictScalars ℤ)) :=
    discreteTopology_map_isometry f L
  have hmap0 : L.map (f.toLinearMap.restrictScalars ℤ) ≠ ⊥ := fun h => by
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
    have hfv : f v ∈ (⊥ : Submodule ℤ F) := h ▸ ⟨v, hv, rfl⟩
    exact hv0 (f.injective (by simpa using hfv))
  refine le_antisymm ?_ ?_
  · refine (le_minNormalizedDet_iff hL).mpr fun U hU hU0 => ?_
    have : DiscreteTopology U := DiscreteTopology.of_subset inferInstance hU
    have hUmap : U.map (f.toLinearMap.restrictScalars ℤ) ≤
        L.map (f.toLinearMap.restrictScalars ℤ) := Submodule.map_mono hU
    have hUmap0 : U.map (f.toLinearMap.restrictScalars ℤ) ≠ ⊥ := fun h => by
      obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU0
      have hfv : f v ∈ (⊥ : Submodule ℤ F) := h ▸ ⟨v, hv, rfl⟩
      exact hv0 (f.injective (by simpa using hfv))
    calc minNormalizedDet (L.map (f.toLinearMap.restrictScalars ℤ))
        ≤ normalizedDet (U.map (f.toLinearMap.restrictScalars ℤ)) :=
          minNormalizedDet_le_normalizedDet hUmap hUmap0
      _ = normalizedDet U := normalizedDet_map_isometry f U
  · refine (le_minNormalizedDet_iff hmap0).mpr fun W hW hW0 => ?_
    let U := L ⊓ W.comap (f.toLinearMap.restrictScalars ℤ)
    have hU_le : U ≤ L := inf_le_left
    have hU_map : U.map (f.toLinearMap.restrictScalars ℤ) = W := by
      refine le_antisymm ?_ fun w hw => ?_
      · rintro _ ⟨x, ⟨_, hxW⟩, rfl⟩; exact hxW
      · obtain ⟨x, hxL, rfl⟩ := hW hw
        exact ⟨x, ⟨hxL, hw⟩, rfl⟩
    have hU0 : U ≠ ⊥ := fun h => by
      rw [h, Submodule.map_bot] at hU_map
      exact hW0 hU_map.symm
    have : DiscreteTopology U := DiscreteTopology.of_subset inferInstance hU_le
    calc minNormalizedDet L ≤ normalizedDet U := minNormalizedDet_le_normalizedDet hU_le hU0
      _ = normalizedDet (U.map (f.toLinearMap.restrictScalars ℤ)) :=
          (normalizedDet_map_isometry f U).symm
      _ = normalizedDet W := by rw [hU_map]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Mapping `L` by a linear isometry preserves `minimum`. -/
theorem minimum_map_isometry (f : E →ₗᵢ[ℝ] F) (L : Submodule ℤ E) :
    minimum (L.map (f.toLinearMap.restrictScalars ℤ)) = minimum L := by
  by_cases hL : L = ⊥
  · simp [hL, Submodule.map_bot, minimum_bot]
  have hmap0 : L.map (f.toLinearMap.restrictScalars ℤ) ≠ ⊥ := fun h => by
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
    have hfv : f v ∈ (⊥ : Submodule ℤ F) := h ▸ ⟨v, hv, rfl⟩
    exact hv0 (f.injective (by simpa using hfv))
  refine le_antisymm ?_ ?_
  · refine (le_minimum_iff hL).mpr fun v hv hv0 => ?_
    rw [← f.norm_map v]
    exact minimum_le_norm ⟨v, hv, rfl⟩ (fun h => hv0 (f.injective (by simpa using h)))
  · refine (le_minimum_iff hmap0).mpr fun w hw hw0 => ?_
    obtain ⟨v, hv, rfl⟩ := hw
    change minimum L ≤ ‖f v‖
    rw [f.norm_map]
    exact minimum_le_norm hv (fun h => hw0 (by simp [h]))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- A linear isometry preserves the orthogonal projection remainder modulo a line `ℝ ∙ x`. -/
theorem norm_sub_starProjection_map_isometry (f : E →ₗᵢ[ℝ] F) (x y : E) :
    ‖f y - (ℝ ∙ f x).starProjection (f y)‖ = ‖y - (ℝ ∙ x).starProjection y‖ := by
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (Submodule.starProjection_apply_mem (ℝ ∙ x) y)
  have hmem : f y - r • f x ∈ (ℝ ∙ f x)ᗮ := by
    rw [← f.map_smul, ← map_sub, Submodule.mem_orthogonal]
    intro z hz
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [← map_smul, f.inner_map_map]
    have h0 := (Submodule.starProjection_apply_mem (ℝ ∙ x)ᗮ y) (s • x)
      (Submodule.smul_mem _ s (Submodule.mem_span_singleton_self x))
    have hsw : y - r • x = (ℝ ∙ x)ᗮ.starProjection y := by
      conv_lhs =>
        rw [← Submodule.starProjection_add_starProjection_orthogonal (K := ℝ ∙ x) y,
          ← hr, add_sub_cancel_left]
    rwa [← hsw] at h0
  have hadd : r • f x + (f y - r • f x) = f y := add_sub_cancel _ _
  have h1 : (ℝ ∙ f x).starProjection (f y) = f (r • x) := by
    have := congrArg (ℝ ∙ f x).starProjection hadd
    rw [map_add, Submodule.starProjection_eq_self_iff.mpr
      (Submodule.smul_mem _ r (Submodule.mem_span_singleton_self _)),
      (Submodule.starProjection_apply_eq_zero_iff (ℝ ∙ f x)).mpr hmem, add_zero] at this
    rw [f.map_smul]; exact this.symm
  rw [h1, hr, ← map_sub, f.norm_map]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Image of `restrictToSpan L` under the span-subtype isometry recovers `L`. -/
theorem restrictToSpan_map (L : Submodule ℤ E) :
    (restrictToSpan L).map
      ((Submodule.span ℝ (L : Set E)).subtypeₗᵢ.toLinearMap.restrictScalars ℤ) = L := by
  ext x; exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨⟨x, Submodule.subset_span hx⟩, hx, rfl⟩⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- `restrictToSpan L` is nonzero iff `L` is nonzero. -/
theorem restrictToSpan_ne_bot_iff (L : Submodule ℤ E) : restrictToSpan L ≠ ⊥ ↔ L ≠ ⊥ := by
  constructor
  · intro h hL
    apply h
    rw [eq_bot_iff]
    intro x hx
    exact Subtype.ext ((Submodule.mem_bot ℤ).mp (hL ▸ (hx : (x : E) ∈ L)))
  · intro hL h
    exact hL (restrictToSpan_map L ▸ h ▸ Submodule.map_bot _)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- `finrank ℤ (restrictToSpan L) = finrank ℤ L`. -/
theorem finrank_restrictToSpan (L : Submodule ℤ E) :
    finrank ℤ (restrictToSpan L) = finrank ℤ L := by
  let V := Submodule.span ℝ (L : Set E)
  have h := (finrank_map_isometry V.subtypeₗᵢ (restrictToSpan L)).symm
  rwa [restrictToSpan_map L] at h

/-- `normalizedDet (restrictToSpan L) = normalizedDet L`. -/
theorem normalizedDet_restrictToSpan (L : Submodule ℤ E) [DiscreteTopology L] :
    normalizedDet (restrictToSpan L) = normalizedDet L := by
  have : DiscreteTopology (restrictToSpan L) := discreteTopology_restrictToSpan L
  let V := Submodule.span ℝ (L : Set E)
  have h := (normalizedDet_map_isometry V.subtypeₗᵢ (restrictToSpan L)).symm
  rwa [restrictToSpan_map L] at h

/-- `minNormalizedDet (restrictToSpan L) = minNormalizedDet L` for nonzero `L`. -/
theorem minNormalizedDet_restrictToSpan (L : Submodule ℤ E) [DiscreteTopology L] (hL : L ≠ ⊥) :
    minNormalizedDet (restrictToSpan L) = minNormalizedDet L := by
  have : DiscreteTopology (restrictToSpan L) := discreteTopology_restrictToSpan L
  let V := Submodule.span ℝ (L : Set E)
  have h := (minNormalizedDet_map_isometry V.subtypeₗᵢ (restrictToSpan L)
    ((restrictToSpan_ne_bot_iff L).mpr hL)).symm
  rwa [restrictToSpan_map L] at h

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- `minimum (restrictToSpan L) = minimum L`. -/
theorem minimum_restrictToSpan (L : Submodule ℤ E) :
    minimum (restrictToSpan L) = minimum L := by
  let V := Submodule.span ℝ (L : Set E)
  have h := (minimum_map_isometry V.subtypeₗᵢ (restrictToSpan L)).symm
  rwa [restrictToSpan_map L] at h

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
/-- Restriction to real spans identifies `tensorLattice (restrictToSpan L₁) (restrictToSpan L₂)`
isometrically with `tensorLattice L₁ L₂`. -/
theorem map_tensorLattice_restrictToSpan (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂) :
    (tensorLattice (restrictToSpan L₁) (restrictToSpan L₂)).map
        ((TensorProduct.mapInclIsometry (Submodule.span ℝ (L₁ : Set E₁))
          (Submodule.span ℝ (L₂ : Set E₂))).toLinearMap.restrictScalars ℤ) =
      tensorLattice L₁ L₂ := by
  let ι := TensorProduct.mapInclIsometry (Submodule.span ℝ (L₁ : Set E₁))
    (Submodule.span ℝ (L₂ : Set E₂))
  refine le_antisymm ?_ ?_
  · rintro _ ⟨w, hw, rfl⟩
    refine Submodule.span_induction (fun _ hxy => ?_) (by simp)
      (fun a b _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun c a _ ha => by
        change ι.toLinearMap (c • a) ∈ tensorLattice L₁ L₂
        rw [← Int.cast_smul_eq_zsmul ℝ, map_smul, Int.cast_smul_eq_zsmul]
        exact Submodule.smul_mem _ c ha) hw
    obtain ⟨x, hx, y, hy, rfl⟩ := hxy
    exact tmul_mem_tensorLattice hx hy
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact ⟨⟨x, Submodule.subset_span hx⟩ ⊗ₜ[ℝ] ⟨y, Submodule.subset_span hy⟩,
      tmul_mem_tensorLattice hx hy, rfl⟩

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
/-- Commuting tensor factors identifies `tensorLattice L₁ L₂` isometrically with
`tensorLattice L₂ L₁`. -/
theorem map_tensorLattice_commIsometry (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂) :
    (tensorLattice L₁ L₂).map
        ((TensorProduct.commIsometry ℝ E₁ E₂).toLinearIsometry.toLinearMap.restrictScalars ℤ) =
      tensorLattice L₂ L₁ := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨w, hw, rfl⟩
    refine Submodule.span_induction (fun _ hxy => ?_) (by simp)
      (fun a b _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun c a _ ha => by rw [map_zsmul]; exact Submodule.smul_mem _ c ha) hw
    obtain ⟨x, hx, y, hy, rfl⟩ := hxy
    change TensorProduct.comm ℝ E₁ E₂ (x ⊗ₜ[ℝ] y) ∈ tensorLattice L₂ L₁
    rw [TensorProduct.comm_tmul]
    exact tmul_mem_tensorLattice hy hx
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨y, hy, x, hx, rfl⟩
    exact ⟨x ⊗ₜ[ℝ] y, tmul_mem_tensorLattice hx hy, rfl⟩

/-- The inner-product dual of `tensorLattice L₁ L₂` is `tensorLattice L₁* L₂*` for full-rank
discrete lattices. -/
theorem dualSubmodule_tensorLattice
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [IsZLattice ℝ L₁] [DiscreteTopology L₂] [IsZLattice ℝ L₂] :
    LinearMap.BilinForm.dualSubmodule (innerₗ (E₁ ⊗[ℝ] E₂)) (tensorLattice L₁ L₂) =
      tensorLattice (LinearMap.BilinForm.dualSubmodule (innerₗ E₁) L₁)
        (LinearMap.BilinForm.dualSubmodule (innerₗ E₂) L₂) := by
  set D₁ := LinearMap.BilinForm.dualSubmodule (innerₗ E₁) L₁
  set D₂ := LinearMap.BilinForm.dualSubmodule (innerₗ E₂) L₂
  set T := tensorLattice L₁ L₂
  set TD := tensorLattice D₁ D₂
  set DT := LinearMap.BilinForm.dualSubmodule (innerₗ (E₁ ⊗[ℝ] E₂)) T
  have : DiscreteTopology D₁ := discreteTopology_dualSubmodule L₁
  have : IsZLattice ℝ D₁ := isZLattice_dualSubmodule L₁
  have : DiscreteTopology D₂ := discreteTopology_dualSubmodule L₂
  have : IsZLattice ℝ D₂ := isZLattice_dualSubmodule L₂
  have : DiscreteTopology T := discreteTopology_tensorLattice L₁ L₂
  have : IsZLattice ℝ T := isZLattice_tensorLattice L₁ L₂
  have : DiscreteTopology TD := discreteTopology_tensorLattice D₁ D₂
  have : DiscreteTopology DT := discreteTopology_dualSubmodule T
  have : IsZLattice ℝ DT := isZLattice_dualSubmodule T
  have hle : TD ≤ DT := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩ w hw
    refine Submodule.span_induction (fun _ hab => ?_) (by simp)
      (fun u v _ _ hu hv => by rw [map_add]; exact Submodule.add_mem _ hu hv)
      (fun c u _ hu => by rw [map_zsmul]; exact Submodule.smul_mem _ c hu) hw
    obtain ⟨a, ha, b, hb, rfl⟩ := hab
    change ⟪x ⊗ₜ[ℝ] y, a ⊗ₜ[ℝ] b⟫_ℝ ∈ (1 : Submodule ℤ ℝ)
    rw [TensorProduct.inner_tmul]
    obtain ⟨m₁, hm₁⟩ := Submodule.mem_one.mp (hx a ha)
    obtain ⟨m₂, hm₂⟩ := Submodule.mem_one.mp (hy b hb)
    have hm₁' : (m₁ : ℝ) = ⟪x, a⟫_ℝ := by simpa [zsmul_eq_mul] using hm₁
    have hm₂' : (m₂ : ℝ) = ⟪y, b⟫_ℝ := by simpa [zsmul_eq_mul] using hm₂
    exact Submodule.mem_one.mpr ⟨m₁ * m₂, by
      simpa [zsmul_eq_mul] using congrArg₂ (· * ·) hm₁' hm₂'⟩
  have hD₁_rk : finrank ℤ D₁ = finrank ℝ E₁ := by
    rw [finrank_eq_finrank_span D₁, IsZLattice.span_top, finrank_top]
  have hD₂_rk : finrank ℤ D₂ = finrank ℝ E₂ := by
    rw [finrank_eq_finrank_span D₂, IsZLattice.span_top, finrank_top]
  have hL₁_rk : finrank ℤ L₁ = finrank ℝ E₁ := by
    rw [finrank_eq_finrank_span L₁, IsZLattice.span_top, finrank_top]
  have hL₂_rk : finrank ℤ L₂ = finrank ℝ E₂ := by
    rw [finrank_eq_finrank_span L₂, IsZLattice.span_top, finrank_top]
  have hDT_rk : finrank ℤ DT = finrank ℝ (E₁ ⊗[ℝ] E₂) := by
    rw [finrank_eq_finrank_span DT, IsZLattice.span_top, finrank_top]
  have hT_rk : finrank ℤ T = finrank ℝ (E₁ ⊗[ℝ] E₂) := by
    rw [finrank_eq_finrank_span T, IsZLattice.span_top, finrank_top]
  have hrk : finrank ℤ TD = finrank ℤ DT := by
    rw [finrank_tensorLattice D₁ D₂, hD₁_rk, hD₂_rk, hDT_rk, ← hT_rk,
      finrank_tensorLattice L₁ L₂, hL₁_rk, hL₂_rk]
  have hdet : latticeDet TD = latticeDet DT := by
    rw [latticeDet_tensorLattice D₁ D₂, latticeDet_dualSubmodule L₁, latticeDet_dualSubmodule L₂,
      hD₁_rk, hD₂_rk, ← hL₁_rk, ← hL₂_rk, inv_pow, inv_pow, ← mul_inv,
      ← latticeDet_tensorLattice L₁ L₂, latticeDet_dualSubmodule T]
  exact (eq_of_le_of_latticeDet_eq hle hrk hdet).symm

end DualAndIsometry

/-! ### 4. `tensorEval` and the general rank-1 sublattice bound -/

section RankOneBound

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- Evaluation of a tensor `w ∈ E₁ ⊗[ℝ] E₂` as a linear map `E₁ →ₗ[ℝ] E₂`, sending
`x ⊗ₜ y` to `z ↦ ⟪x, z⟫_ℝ • y`. -/
@[expose] noncomputable def tensorEval : (E₁ ⊗[ℝ] E₂) →ₗ[ℝ] (E₁ →ₗ[ℝ] E₂) :=
  TensorProduct.lift
    { toFun := fun x =>
        { toFun := fun y =>
            { toFun := fun z => ⟪x, z⟫_ℝ • y
              map_add' := fun z₁ z₂ => by rw [inner_add_right, add_smul]
              map_smul' := fun r z => by
                rw [RingHom.id_apply, real_inner_smul_right, smul_smul] }
          map_add' := fun y₁ y₂ => by
            ext z
            change ⟪x, z⟫_ℝ • (y₁ + y₂) = ⟪x, z⟫_ℝ • y₁ + ⟪x, z⟫_ℝ • y₂
            rw [smul_add]
          map_smul' := fun r y => by
            ext z
            change ⟪x, z⟫_ℝ • (r • y) = r • (⟪x, z⟫_ℝ • y)
            rw [smul_comm] }
      map_add' := fun x₁ x₂ => by
        ext y z
        change ⟪x₁ + x₂, z⟫_ℝ • y = ⟪x₁, z⟫_ℝ • y + ⟪x₂, z⟫_ℝ • y
        rw [inner_add_left, add_smul]
      map_smul' := fun r x => by
        ext y z
        change ⟪r • x, z⟫_ℝ • y = r • (⟪x, z⟫_ℝ • y)
        rw [real_inner_smul_left, smul_smul] }

@[simp]
theorem tensorEval_tmul (x : E₁) (y : E₂) (z : E₁) :
    tensorEval (x ⊗ₜ[ℝ] y) z = ⟪x, z⟫_ℝ • y := by
  rw [tensorEval, TensorProduct.lift.tmul]
  rfl

/-- The matrix rank of a tensor `w ∈ E₁ ⊗[ℝ] E₂`, defined as the rank of `tensorEval w`. -/
@[expose] noncomputable def evalRank (w : E₁ ⊗[ℝ] E₂) : ℕ :=
  Module.finrank ℝ (LinearMap.range (tensorEval w))

/-- Pairing `tensorEval w` against any orthonormal basis `e` of `E₁` recovers the inner product
on `E₁ ⊗[ℝ] E₂`. -/
theorem sum_inner_tensorEval_eq {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E₁)
    (w₁ w₂ : E₁ ⊗[ℝ] E₂) :
    ∑ i, ⟪tensorEval w₁ (e i), tensorEval w₂ (e i)⟫_ℝ = ⟪w₁, w₂⟫_ℝ := by
  refine TensorProduct.inductionOn w₁ (fun x₁ y₁ => ?_) (fun u v hu hv => by
    simp only [map_add, LinearMap.add_apply, inner_add_left, Finset.sum_add_distrib, hu, hv])
  refine TensorProduct.inductionOn w₂ (fun x₂ y₂ => ?_) (fun u v hu hv => by
    simp only [map_add, LinearMap.add_apply, inner_add_right, Finset.sum_add_distrib, hu, hv])
  simp only [tensorEval_tmul, real_inner_smul_left, real_inner_smul_right, TensorProduct.inner_tmul]
  calc ∑ i, ⟪x₂, e i⟫_ℝ * (⟪x₁, e i⟫_ℝ * ⟪y₁, y₂⟫_ℝ)
      = (∑ i, ⟪x₁, e i⟫_ℝ * ⟪e i, x₂⟫_ℝ) * ⟪y₁, y₂⟫_ℝ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [real_inner_comm (e i) x₂]; ring
    _ = ⟪x₁, x₂⟫_ℝ * ⟪y₁, y₂⟫_ℝ := by
          rw [e.sum_inner_mul_inner x₁ x₂]

/-- Hilbert–Schmidt identity: `∑ i, ‖tensorEval w (e i)‖ ^ 2 = ‖w‖ ^ 2` for any orthonormal basis
`e` of `E₁`. -/
theorem sum_norm_sq_tensorEval_eq {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E₁)
    (w : E₁ ⊗[ℝ] E₂) :
    ∑ i, ‖tensorEval w (e i)‖ ^ 2 = ‖w‖ ^ 2 := by
  calc ∑ i, ‖tensorEval w (e i)‖ ^ 2
      = ∑ i, ⟪tensorEval w (e i), tensorEval w (e i)⟫_ℝ := by
          simp_rw [real_inner_self_eq_norm_sq]
    _ = ⟪w, w⟫_ℝ := sum_inner_tensorEval_eq e w w
    _ = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w

/-- For `w ≠ 0` in a finite-dimensional first factor, `tensorEval w ≠ 0`. -/
theorem tensorEval_ne_zero [FiniteDimensional ℝ E₁] {w : E₁ ⊗[ℝ] E₂} (hw : w ≠ 0) :
    tensorEval w ≠ 0 := by
  intro h0
  have hsum := sum_norm_sq_tensorEval_eq (stdOrthonormalBasis ℝ E₁) w
  simp only [h0, LinearMap.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_const_zero] at hsum
  exact hw (norm_eq_zero.mp (sq_eq_zero_iff.mp hsum.symm))

/-- Restriction of `sum_norm_sq_tensorEval_eq` to an orthonormal basis of
`(ker (tensorEval w))ᗮ`. -/
theorem sum_norm_sq_tensorEval_orthogonal_ker [FiniteDimensional ℝ E₁] (w : E₁ ⊗[ℝ] E₂)
    {ι : Type*} [Fintype ι] (eS : OrthonormalBasis ι ℝ (LinearMap.ker (tensorEval w))ᗮ) :
    ∑ i, ‖tensorEval w (eS i)‖ ^ 2 = ‖w‖ ^ 2 := by
  classical
  let eK := stdOrthonormalBasis ℝ (LinearMap.ker (tensorEval w))
  let f : ι ⊕ Fin (finrank ℝ (LinearMap.ker (tensorEval w))) → E₁ :=
    Sum.elim (fun i => (eS i : E₁)) (fun j => (eK j : E₁))
  have horth : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    rintro (a | a) (b | b)
    · have h := orthonormal_iff_ite.mp eS.orthonormal a b
      simpa only [f, Sum.elim_inl, Sum.inl.injEq, Submodule.coe_inner] using h
    · simp only [f, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
      exact (real_inner_comm _ _).trans ((eS a).property (eK b : E₁) (eK b).property)
    · simp only [f, Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ↓reduceIte]
      exact (eS b).property (eK a : E₁) (eK a).property
    · have h := orthonormal_iff_ite.mp eK.orthonormal a b
      simpa only [f, Sum.elim_inr, Sum.inr.injEq, Submodule.coe_inner] using h
  have hcard : Fintype.card (ι ⊕ Fin (finrank ℝ (LinearMap.ker (tensorEval w)))) =
      finrank ℝ E₁ := by
    have hS : finrank ℝ (LinearMap.ker (tensorEval w))ᗮ = Fintype.card ι :=
      finrank_eq_card_basis eS.toBasis
    have hK := (LinearMap.ker (tensorEval w))ᗮ.finrank_add_finrank_orthogonal
    rw [Submodule.orthogonal_orthogonal] at hK
    rw [Fintype.card_sum, Fintype.card_fin, ← hS]
    exact hK
  have hspan_top : ⊤ ≤ Submodule.span ℝ (Set.range f) := by
    have heq : Submodule.span ℝ (Set.range f) = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        ((finrank_span_eq_card horth.linearIndependent).trans hcard)
    exact heq.ge
  let eAll := OrthonormalBasis.mk horth hspan_top
  have hsum := sum_norm_sq_tensorEval_eq eAll w
  rw [OrthonormalBasis.coe_mk, Fintype.sum_sum_type] at hsum
  have hzero : ∑ j : Fin (finrank ℝ (LinearMap.ker (tensorEval w))),
      ‖tensorEval w (f (Sum.inr j))‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj : (eK j : E₁) ∈ LinearMap.ker (tensorEval w) := (eK j).property
    rw [LinearMap.mem_ker] at hj
    simp only [f, Sum.elim_inr, hj, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
  simp only [f, Sum.elim_inl, hzero, add_zero] at hsum
  exact hsum

/-- Evaluating a tensor `w ∈ L₁ ⊗ L₂` on any vector of `L₁*` produces an element of `L₂`. -/
theorem tensorEval_mem_of_mem_dual (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    {w : E₁ ⊗[ℝ] E₂} (hw : w ∈ tensorLattice L₁ L₂)
    {z : E₁} (hz : z ∈ LinearMap.BilinForm.dualSubmodule (innerₗ E₁) L₁) :
    tensorEval w z ∈ L₂ := by
  induction hw using Submodule.span_induction with
  | mem _ hxy =>
      obtain ⟨x, hx, y, hy, rfl⟩ := hxy
      rw [tensorEval_tmul]
      obtain ⟨m, hm⟩ := Submodule.mem_one.mp (hz x hx)
      have hxz : ⟪x, z⟫_ℝ = (m : ℝ) := by rw [real_inner_comm]; exact hm.symm
      rw [hxz, Int.cast_smul_eq_zsmul]
      exact L₂.smul_mem m hy
  | zero => rw [map_zero, LinearMap.zero_apply]; exact L₂.zero_mem
  | add u v _ _ hu hv => rw [map_add, LinearMap.add_apply]; exact L₂.add_mem hu hv
  | smul c u _ hu =>
      change tensorEval (c • u) z ∈ L₂
      rw [← Int.cast_smul_eq_zsmul ℝ, map_smul, LinearMap.smul_apply, Int.cast_smul_eq_zsmul]
      exact L₂.smul_mem c hu

private theorem geom_mean_sq_prod_le {k : ℕ} (hk : 0 < k) (a : Fin k → ℝ) :
    (∏ i, a i) ^ 2 ≤ ((∑ i, a i ^ 2) / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hgm := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin k))
    (fun _ => (k : ℝ)⁻¹) (fun i => a i ^ 2) (fun _ _ => inv_nonneg.mpr hk_pos.le)
    (by simp [Finset.sum_const, mul_inv_cancel₀ hk_pos.ne']) (fun i _ => sq_nonneg (a i))
  have hpow := pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (sq_nonneg _) _)
    hgm k
  rw [← Finset.mul_sum, inv_mul_eq_div, ← Finset.prod_pow] at hpow
  have hLHS : (∏ i, a i) ^ 2 = ∏ x, ((a x ^ 2) ^ (k : ℝ)⁻¹) ^ k := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_natCast _ k, ← Real.rpow_mul (sq_nonneg (a i)),
      inv_mul_cancel₀ hk_pos.ne', Real.rpow_one]
  exact hLHS ▸ hpow

/-- Rank-nullity for a discrete `ℤ`-lattice under a real linear map whose image is discrete:
`finrank ℤ (D ⊓ ker T) + finrank ℤ (T(D)) = finrank ℤ D`. -/
theorem finrank_inf_ker_add_finrank_map [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    (D : Submodule ℤ E₁) (T : E₁ →ₗ[ℝ] E₂) [DiscreteTopology D]
    [DiscreteTopology (D.map (T.restrictScalars ℤ))] :
    finrank ℤ (D ⊓ (LinearMap.ker T).restrictScalars ℤ : Submodule ℤ E₁) +
      finrank ℤ (D.map (T.restrictScalars ℤ)) = finrank ℤ D := by
  let K : Submodule ℤ E₁ := D ⊓ (LinearMap.ker T).restrictScalars ℤ
  let I : Submodule ℤ E₂ := D.map (T.restrictScalars ℤ)
  have : DiscreteTopology K := DiscreteTopology.of_subset inferInstance inf_le_left
  let bD := discreteFinBasis D
  have : Module.Free ℤ D := Module.Free.of_basis bD
  have : Module.Finite ℤ D := Module.Finite.of_basis bD
  let φ : D →ₗ[ℤ] I :=
    { toFun := fun z => ⟨T z.val, ⟨z.val, z.property, rfl⟩⟩
      map_add' := fun a b => Subtype.ext (map_add T a.val b.val)
      map_smul' := fun c a => Subtype.ext (map_zsmul T c a.val) }
  have hφ_surj : Function.Surjective φ := fun ⟨_, z, hz, rfl⟩ => ⟨⟨z, hz⟩, rfl⟩
  let bK := discreteFinBasis K
  let bI := discreteFinBasis I
  choose s hs using fun j : Fin (finrank ℤ I) => hφ_surj (bI j)
  let g : I →ₗ[ℤ] D := bI.constr ℤ s
  have hcomp : φ.comp g = LinearMap.id := bI.ext fun j => by simp [g, hs j]
  have hsec : ∀ y : I, φ (g y) = y := fun y => LinearMap.congr_fun hcomp y
  let e : (K × I) ≃ₗ[ℤ] D :=
    { toFun := fun p => ⟨p.1.val, p.1.property.1⟩ + g p.2
      invFun := fun d =>
        (⟨d.val - (g (φ d)).val, D.sub_mem d.property (g (φ d)).property, by
            change T (d.val - (g (φ d)).val) = 0
            have hphi : T (g (φ d)).val = (φ (g (φ d)) : E₂) := rfl
            have hd : T d.val = (φ d : E₂) := rfl
            rw [map_sub, hd, hphi, hsec (φ d), sub_self]⟩, φ d)
      map_add' := fun ⟨k₁, y₁⟩ ⟨k₂, y₂⟩ => Subtype.ext (by
        change (k₁.val + k₂.val) + (g (y₁ + y₂)).val = (k₁.val + (g y₁).val) + (k₂.val + (g y₂).val)
        rw [map_add, Submodule.coe_add]; abel)
      map_smul' := fun c ⟨k, y⟩ => Subtype.ext (by
        change (c • k.val) + (g (c • y)).val = c • (k.val + (g y).val)
        rw [map_zsmul, SetLike.val_smul, smul_add])
      left_inv := fun ⟨k, y⟩ => by
        have hk0 : φ ⟨k.val, k.property.1⟩ = 0 := Subtype.ext k.property.2
        have hφ_ky : φ (⟨k.val, k.property.1⟩ + g y) = y := by
          rw [map_add, hk0, zero_add, hsec]
        ext
        · change (k.val + (g y).val) - (g (φ (⟨k.val, k.property.1⟩ + g y))).val = k.val
          rw [hφ_ky, add_sub_cancel_right]
        · exact congrArg Subtype.val hφ_ky
      right_inv := fun d => Subtype.ext (sub_add_cancel _ _) }
  simpa only [Fintype.card_sum, Fintype.card_fin] using
    (Module.finrank_eq_card_basis ((bK.prod bI).map e)).symm

/-- Orthogonal kernel/image rank decomposition for `tensorEval w`. -/
theorem tensorEval_rank_decomposition [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [IsZLattice ℝ L₁] [DiscreteTopology L₂]
    {w : E₁ ⊗[ℝ] E₂} (hw : w ∈ tensorLattice L₁ L₂) (hw0 : w ≠ 0) :
    let D₁ := LinearMap.BilinForm.dualSubmodule (innerₗ E₁) L₁
    let T := tensorEval w
    let K := D₁ ⊓ (LinearMap.ker T).restrictScalars ℤ
    let Q := quotientLattice K D₁
    let I := D₁.map (T.restrictScalars ℤ)
    Submodule.span ℝ (K : Set E₁) = LinearMap.ker T ∧
      Submodule.span ℝ (Q : Set E₁) = (LinearMap.ker T)ᗮ ∧
      I = Q.map (T.restrictScalars ℤ) ∧
      0 < evalRank w ∧
      finrank ℤ Q = evalRank w ∧
      finrank ℤ I = evalRank w ∧
      LinearMap.range T = Submodule.span ℝ (I : Set E₂) := by
  intro D₁ T K Q I
  have : DiscreteTopology D₁ := discreteTopology_dualSubmodule L₁
  have : IsZLattice ℝ D₁ := isZLattice_dualSubmodule L₁
  have hI_le : I ≤ L₂ := fun _ ⟨z, hz, hzw⟩ => hzw ▸ tensorEval_mem_of_mem_dual L₁ L₂ hw hz
  have : DiscreteTopology I := DiscreteTopology.of_subset inferInstance hI_le
  have : DiscreteTopology K := DiscreteTopology.of_subset inferInstance inf_le_left
  have hfin_I : finrank ℤ K + finrank ℤ I = finrank ℤ D₁ := finrank_inf_ker_add_finrank_map D₁ T
  have hI_span : Submodule.span ℝ (I : Set E₂) = LinearMap.range T := by
    refine le_antisymm (Submodule.span_le.mpr fun _ ⟨z, _, hzw⟩ => hzw ▸ ⟨z, rfl⟩) ?_
    rintro _ ⟨z, rfl⟩
    have hz : z ∈ Submodule.span ℝ (D₁ : Set E₁) :=
      IsZLattice.span_top (K := ℝ) (L := D₁) ▸ Submodule.mem_top
    exact Submodule.span_induction (fun u hu => Submodule.subset_span ⟨u, hu, rfl⟩)
      (by simp : T 0 ∈ Submodule.span ℝ (I : Set E₂))
      (fun a b _ _ ha hb => by simpa [map_add] using Submodule.add_mem _ ha hb)
      (fun c a _ ha => by simpa [map_smul] using Submodule.smul_mem _ c ha) hz
  have hrkI : finrank ℤ I = evalRank w :=
    (finrank_eq_finrank_span I).trans
      (congrArg (fun S : Submodule ℝ E₂ => finrank ℝ S) hI_span)
  have hrkK_real : finrank ℝ (Submodule.span ℝ (K : Set E₁)) = finrank ℝ (LinearMap.ker T) := by
    have hK_real := finrank_eq_finrank_span K
    have hD_real : finrank ℤ D₁ = finrank ℝ E₁ := ZLattice.rank ℝ D₁
    have hT_null := LinearMap.finrank_range_add_finrank_ker T
    change evalRank w + finrank ℝ (LinearMap.ker T) = finrank ℝ E₁ at hT_null
    omega
  have hK_span : Submodule.span ℝ (K : Set E₁) = LinearMap.ker T :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr fun _ hx => hx.2) hrkK_real
  have hK_sat : IsSaturated K D₁ := isSaturated_inf D₁ (LinearMap.ker T)
  have hQ_span : Submodule.span ℝ (Q : Set E₁) = (LinearMap.ker T)ᗮ := by
    rw [span_quotientLattice hK_sat.1, IsZLattice.span_top, top_inf_eq, hK_span]
  have hrkQ : finrank ℤ Q = evalRank w := by
    have : DiscreteTopology Q := discreteTopology_quotientLattice hK_sat.1
    have hadd := finrank_span_add_quotientLattice hK_sat.1
    rw [← finrank_eq_finrank_span K, ← finrank_eq_finrank_span Q,
      ← finrank_eq_finrank_span D₁] at hadd
    omega
  have hI_eq_Q : I = Q.map (T.restrictScalars ℤ) := by
    have hproj (z : E₁) : T ((Submodule.span ℝ (K : Set E₁))ᗮ.starProjection z) = T z := by
      rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, ← hK_span]
      have hsplit := Submodule.starProjection_add_starProjection_orthogonal
        (K := Submodule.span ℝ (K : Set E₁)) z
      have hsub : (Submodule.span ℝ (K : Set E₁))ᗮ.starProjection z - z =
          -(Submodule.span ℝ (K : Set E₁)).starProjection z := by
        nth_rw 2 [← hsplit]
        abel
      exact hsub ▸ neg_mem (Submodule.starProjection_apply_mem _ _)
    ext y
    simp only [I, Q, quotientLattice, Submodule.mem_map, LinearMap.coe_restrictScalars]
    exact ⟨fun ⟨z, hz, hzy⟩ => ⟨_, ⟨z, hz, rfl⟩, hzy ▸ hproj z⟩,
      fun ⟨_, ⟨z, hz, rfl⟩, hzy⟩ => ⟨z, hz, hzy ▸ (hproj z).symm⟩⟩
  have hpos : 0 < evalRank w :=
    have : Nontrivial (LinearMap.range T) := Submodule.nontrivial_iff_ne_bot.mpr
      fun h => tensorEval_ne_zero hw0 (LinearMap.range_eq_bot.mp h)
    Module.finrank_pos
  exact ⟨hK_span, hQ_span, hI_eq_Q, hpos, hrkQ, hrkI, hI_span.symm⟩

private theorem latticeDet_quotient_dual_mul_le [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [IsZLattice ℝ L₁] [DiscreteTopology L₂]
    {w : E₁ ⊗[ℝ] E₂} (hw : w ∈ tensorLattice L₁ L₂) (hw0 : w ≠ 0) :
    let D₁ := LinearMap.BilinForm.dualSubmodule (innerₗ E₁) L₁
    let K := D₁ ⊓ (LinearMap.ker (tensorEval w)).restrictScalars ℤ
    let Q := quotientLattice K D₁
    let U₁ := L₁ ⊓ (Submodule.span ℝ (K : Set E₁))ᗮ.restrictScalars ℤ
    finrank ℤ U₁ = evalRank w ∧ latticeDet U₁ * latticeDet Q ≤ 1 := by
  intro D₁ K Q U₁
  obtain ⟨_, _, _, _, hrkQ, _, _⟩ := tensorEval_rank_decomposition L₁ L₂ hw hw0
  have : DiscreteTopology D₁ := discreteTopology_dualSubmodule L₁
  have : IsZLattice ℝ D₁ := isZLattice_dualSubmodule L₁
  have hK_sat : IsSaturated K D₁ := isSaturated_inf D₁ (LinearMap.ker (tensorEval w))
  have : DiscreteTopology K := DiscreteTopology.of_subset inferInstance inf_le_left
  have : DiscreteTopology Q := discreteTopology_quotientLattice hK_sat.1
  have hrkU₁ : finrank ℤ U₁ = evalRank w := by
    have hsum := finrank_inf_orthogonal_add (Γ := L₁) (V := K) inf_le_left
    change finrank ℤ U₁ + finrank ℤ K = finrank ℝ E₁ at hsum
    have hD : finrank ℤ D₁ = finrank ℝ E₁ := by
      rw [finrank_eq_finrank_span D₁, IsZLattice.span_top, finrank_top]
    have hadd := finrank_span_add_quotientLattice hK_sat.1
    rw [← finrank_eq_finrank_span K, ← finrank_eq_finrank_span Q,
      ← finrank_eq_finrank_span D₁] at hadd
    calc finrank ℤ U₁ = finrank ℝ E₁ - finrank ℤ K := Nat.eq_sub_of_add_eq hsum
      _ = finrank ℤ D₁ - finrank ℤ K := by rw [hD]
      _ = finrank ℤ Q := by rw [← hadd, Nat.add_sub_cancel_left]
      _ = evalRank w := hrkQ
  have hdet_DQ : latticeDet D₁ = latticeDet K * latticeDet Q :=
    latticeDet_eq_mul_of_isSaturated hK_sat
  have hdet_U₁Q : latticeDet U₁ * latticeDet Q ≤ 1 := by
    have hinf := latticeDet_inf_orthogonal_le_mul (Γ := L₁) (V := K) inf_le_left
    calc latticeDet U₁ * latticeDet Q
        ≤ (latticeDet L₁ * latticeDet K) * latticeDet Q :=
          mul_le_mul_of_nonneg_right hinf (latticeDet_nonneg Q)
      _ = latticeDet L₁ * latticeDet D₁ := by rw [mul_assoc, ← hdet_DQ]
      _ = 1 := by rw [latticeDet_dualSubmodule L₁, mul_inv_cancel₀ (latticeDet_pos L₁).ne']
  exact ⟨hrkU₁, hdet_U₁Q⟩

private theorem latticeDet_eval_image_le [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [IsZLattice ℝ L₁] [DiscreteTopology L₂]
    {w : E₁ ⊗[ℝ] E₂} (hw : w ∈ tensorLattice L₁ L₂) (hw0 : w ≠ 0) :
    let D₁ := LinearMap.BilinForm.dualSubmodule (innerₗ E₁) L₁
    let T := tensorEval w
    let K := D₁ ⊓ (LinearMap.ker T).restrictScalars ℤ
    let Q := quotientLattice K D₁
    let I := D₁.map (T.restrictScalars ℤ)
    latticeDet I ^ 2 ≤ latticeDet Q ^ 2 * (‖w‖ ^ 2 / (evalRank w : ℝ)) ^ evalRank w := by
  intro D₁ T K Q I
  obtain ⟨_, hQ_span, hI_eq_Q, hk_pos, hrkQ, _, _⟩ :=
    tensorEval_rank_decomposition L₁ L₂ hw hw0
  have : DiscreteTopology D₁ := discreteTopology_dualSubmodule L₁
  have : DiscreteTopology Q :=
    discreteTopology_quotientLattice (isSaturated_inf D₁ (LinearMap.ker T)).1
  have : DiscreteTopology I := DiscreteTopology.of_subset inferInstance
    (fun _ ⟨z, hz, hzw⟩ => hzw ▸ tensorEval_mem_of_mem_dual L₁ L₂ hw hz)
  set S := (LinearMap.ker T)ᗮ
  have hrkS : finrank ℝ S = evalRank w := by
    have hK := S.finrank_add_finrank_orthogonal
    have hT := LinearMap.finrank_range_add_finrank_ker T
    rw [Submodule.orthogonal_orthogonal] at hK
    exact Nat.add_right_cancel (hK.trans hT.symm)
  let eS : OrthonormalBasis (Fin (evalRank w)) ℝ S :=
    (stdOrthonormalBasis ℝ S).reindex (finCongr hrkS)
  let bQ := (discreteFinBasis Q).reindex (finCongr hrkQ)
  let u : Fin (evalRank w) → S :=
    fun j => ⟨bQ j, hQ_span ▸ Submodule.subset_span (bQ j).property⟩
  let M := eS.toBasis.toMatrix u
  have hcol (j : Fin (evalRank w)) : (bQ j : E₁) = ∑ i, M i j • (eS i : E₁) := by
    simpa [u, M] using congrArg S.subtype (eS.toBasis.sum_toMatrix_smul_self u j).symm
  have hgramQ : Matrix.gram ℝ (fun j => (bQ j : E₁)) = Mᵀ * M := by
    have hId : Matrix.gram ℝ (fun i => (eS i : E₁)) = 1 := Matrix.ext fun i₁ i₂ =>
      (Matrix.gram_apply ..).trans <|
        (orthonormal_iff_ite.mp eS.orthonormal i₁ i₂).trans (Matrix.one_apply ..).symm
    simpa [funext hcol, hId] using gram_linearCombination (fun i => (eS i : E₁)) M
  have hdetQ_eq : latticeDet Q = |M.det| := by
    rw [latticeDet_eq_sqrt_det_gram bQ, hgramQ, Matrix.det_mul, Matrix.det_transpose, ← sq,
      Real.sqrt_sq_eq_abs]
  have hT_inj : ∀ y ∈ Q, T y = 0 → y = 0 := fun y hy hy0 => inner_self_eq_zero.mp
    ((Submodule.mem_orthogonal _ _).mp (hQ_span ▸ Submodule.subset_span hy) y hy0)
  let eQI : Q ≃ₗ[ℤ] I := LinearEquiv.ofBijective
    ({ toFun := fun q => ⟨T q.val, hI_eq_Q.ge ⟨_, q.property, rfl⟩⟩
       map_add' := fun a b => Subtype.ext (map_add T a.val b.val)
       map_smul' := fun c a => Subtype.ext (map_zsmul T c a.val) } : Q →ₗ[ℤ] I)
    ⟨fun a b hab => Subtype.ext (sub_eq_zero.mp (hT_inj _ (Q.sub_mem a.property b.property)
      ((map_sub T a.val b.val).trans (sub_eq_zero.mpr (congrArg Subtype.val hab))))),
     fun ⟨_, hy⟩ => let ⟨q, hq, hqe⟩ := (hI_eq_Q ▸ hy : _ ∈ Q.map (T.restrictScalars ℤ))
       ⟨⟨q, hq⟩, Subtype.ext hqe⟩⟩
  let bI := bQ.map eQI
  have hgramI : Matrix.gram ℝ (fun j => (bI j : E₂)) =
      Mᵀ * Matrix.gram ℝ (fun i => T (eS i : E₁)) * M := by
    have hbI : (fun j => (bI j : E₂)) = fun j => ∑ i, M i j • T (eS i : E₁) := funext fun j =>
      (congrArg T (hcol j)).trans (by simp only [map_sum, map_smul])
    rw [hbI]
    exact gram_linearCombination (fun i => T (eS i : E₁)) M
  have hhad : (Matrix.gram ℝ (fun i => T (eS i : E₁))).det ≤
      (∏ i : Fin (evalRank w), ‖T (eS i : E₁)‖) ^ 2 := by
    rw [← Finset.prod_pow, InnerProductSpace.det_gram_eq_prod_norm_gramSchmidt_sq]
    exact Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun i _ =>
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
        (InnerProductSpace.norm_gramSchmidt_le ℝ (fun i => T (eS i : E₁)) i)
  have hgm := geom_mean_sq_prod_le hk_pos (fun i => ‖T (eS i : E₁)‖)
  rw [sum_norm_sq_tensorEval_orthogonal_ker w eS] at hgm
  rw [latticeDet_eq_sqrt_det_gram bI, Real.sq_sqrt (det_gram_nonneg _), hgramI,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetQ_eq, sq_abs, mul_right_comm, ← sq]
  exact mul_le_mul_of_nonneg_left (hhad.trans hgm) (sq_nonneg _)

/-- Evaluation-image determinant bound against `minNormalizedDet L₁` and `‖w‖ / √(evalRank w)`. -/
theorem minNormalizedDet_pow_mul_latticeDet_eval_le
    [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [IsZLattice ℝ L₁] [DiscreteTopology L₂]
    {w : E₁ ⊗[ℝ] E₂} (hw : w ∈ tensorLattice L₁ L₂) (hw0 : w ≠ 0) :
    let D₁ := LinearMap.BilinForm.dualSubmodule (innerₗ E₁) L₁
    let I := D₁.map ((tensorEval w).restrictScalars ℤ)
    minNormalizedDet L₁ ^ evalRank w * latticeDet I ≤
      (‖w‖ / √(evalRank w : ℝ)) ^ evalRank w := by
  intro D₁ I
  set K := D₁ ⊓ (LinearMap.ker (tensorEval w)).restrictScalars ℤ
  set Q := quotientLattice K D₁
  set U₁ := L₁ ⊓ (Submodule.span ℝ (K : Set E₁))ᗮ.restrictScalars ℤ
  set k := evalRank w
  obtain ⟨_, _, _, hk_pos, _, _⟩ := tensorEval_rank_decomposition L₁ L₂ hw hw0
  obtain ⟨hrkU₁, hdet_U₁Q⟩ := latticeDet_quotient_dual_mul_le L₁ L₂ hw hw0
  have hdet_I := latticeDet_eval_image_le L₁ L₂ hw hw0
  have : DiscreteTopology U₁ := DiscreteTopology.of_subset inferInstance inf_le_left
  have hU₁_ne : U₁ ≠ ⊥ := fun h => by
    have : 0 < finrank ℤ U₁ := hrkU₁.symm ▸ hk_pos; rw [h, finrank_bot] at this; exact this.false
  have hc1_nonneg : 0 ≤ minNormalizedDet L₁ := minNormalizedDet_nonneg L₁
  have hc_pow1 : minNormalizedDet L₁ ^ k ≤ latticeDet U₁ := by
    calc minNormalizedDet L₁ ^ k ≤ normalizedDet U₁ ^ k :=
          pow_le_pow_left₀ hc1_nonneg (minNormalizedDet_le_normalizedDet inf_le_left hU₁_ne) k
      _ = latticeDet U₁ := by
          dsimp only [k]; rw [← hrkU₁]; exact normalizedDet_pow_finrank (hrkU₁.symm ▸ hk_pos)
  have hsq_eq : (‖w‖ ^ 2 / (k : ℝ)) ^ k = ((‖w‖ / √k) ^ k) ^ 2 := calc
    (‖w‖ ^ 2 / (k : ℝ)) ^ k = ((‖w‖ / √k) ^ 2) ^ k := by
      conv_rhs => rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
    _ = ((‖w‖ / √k) ^ k) ^ 2 := by rw [← pow_mul, mul_comm 2 k, pow_mul]
  have hsq : (minNormalizedDet L₁ ^ k * latticeDet I) ^ 2 ≤ ((‖w‖ / √k) ^ k) ^ 2 := by
    calc (minNormalizedDet L₁ ^ k * latticeDet I) ^ 2
        ≤ (latticeDet U₁ * latticeDet I) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (pow_nonneg hc1_nonneg _) (latticeDet_nonneg I))
            (mul_le_mul_of_nonneg_right hc_pow1 (latticeDet_nonneg I)) 2
      _ = latticeDet U₁ ^ 2 * latticeDet I ^ 2 := mul_pow _ _ _
      _ ≤ latticeDet U₁ ^ 2 * (latticeDet Q ^ 2 * (‖w‖ ^ 2 / (k : ℝ)) ^ k) :=
          mul_le_mul_of_nonneg_left hdet_I (sq_nonneg _)
      _ = (latticeDet U₁ * latticeDet Q) ^ 2 * (‖w‖ ^ 2 / (k : ℝ)) ^ k := by rw [mul_pow, mul_assoc]
      _ ≤ 1 ^ 2 * (‖w‖ ^ 2 / (k : ℝ)) ^ k := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (mul_nonneg (latticeDet_nonneg U₁) (latticeDet_nonneg Q)) hdet_U₁Q 2)
          (pow_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg k)) _)
      _ = ((‖w‖ / √k) ^ k) ^ 2 := by rw [one_pow, one_mul, hsq_eq]
  exact (sq_le_sq₀ (mul_nonneg (pow_nonneg hc1_nonneg _) (latticeDet_nonneg _))
    (pow_nonneg (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) _)).mp hsq

/-- Core of the rank-1 bound for full-rank `L₁` and arbitrary discrete `L₂`:
`√(evalRank w) * minNormalizedDet L₁ * minNormalizedDet L₂ ≤ ‖w‖`. -/
theorem norm_ge_sqrt_mul_minNormalizedDet_of_mem_tensorLattice_isZLattice
    [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [IsZLattice ℝ L₁] [DiscreteTopology L₂]
    {w : E₁ ⊗[ℝ] E₂} (hw : w ∈ tensorLattice L₁ L₂) (hw0 : w ≠ 0) :
    √(evalRank w) * minNormalizedDet L₁ * minNormalizedDet L₂ ≤ ‖w‖ := by
  set D₁ := LinearMap.BilinForm.dualSubmodule (innerₗ E₁) L₁
  set I := D₁.map ((tensorEval w).restrictScalars ℤ)
  set k := evalRank w
  obtain ⟨_, _, _, hk_pos, _, hrkI, _⟩ := tensorEval_rank_decomposition L₁ L₂ hw hw0
  have hI_le : I ≤ L₂ := fun _ ⟨z, hz, hzw⟩ => hzw ▸ tensorEval_mem_of_mem_dual L₁ L₂ hw hz
  have : DiscreteTopology I := DiscreteTopology.of_subset inferInstance hI_le
  have hI_ne : I ≠ ⊥ := fun h => by
    have : 0 < finrank ℤ I := hrkI.symm ▸ hk_pos; rw [h, finrank_bot] at this; exact this.false
  have hc1_nonneg : 0 ≤ minNormalizedDet L₁ := minNormalizedDet_nonneg L₁
  have hc2_nonneg : 0 ≤ minNormalizedDet L₂ := minNormalizedDet_nonneg L₂
  have hc_pow2 : minNormalizedDet L₂ ^ k ≤ latticeDet I := by
    calc minNormalizedDet L₂ ^ k ≤ normalizedDet I ^ k :=
          pow_le_pow_left₀ hc2_nonneg (minNormalizedDet_le_normalizedDet hI_le hI_ne) k
      _ = latticeDet I := by
          dsimp only [k]; rw [← hrkI]; exact normalizedDet_pow_finrank (hrkI.symm ▸ hk_pos)
  have hcomb : (minNormalizedDet L₁ * minNormalizedDet L₂) ^ k ≤ (‖w‖ / √k) ^ k := by
    calc (minNormalizedDet L₁ * minNormalizedDet L₂) ^ k
        = minNormalizedDet L₁ ^ k * minNormalizedDet L₂ ^ k := mul_pow _ _ _
      _ ≤ minNormalizedDet L₁ ^ k * latticeDet I :=
          mul_le_mul_of_nonneg_left hc_pow2 (pow_nonneg hc1_nonneg _)
      _ ≤ (‖w‖ / √k) ^ k := minNormalizedDet_pow_mul_latticeDet_eval_le L₁ L₂ hw hw0
  have hdiv := (pow_le_pow_iff_left₀ (mul_nonneg hc1_nonneg hc2_nonneg)
    (div_nonneg (norm_nonneg w) (Real.sqrt_nonneg k)) hk_pos.ne').mp hcomb
  rw [le_div_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk_pos))] at hdiv
  calc √(k : ℝ) * minNormalizedDet L₁ * minNormalizedDet L₂
      = (minNormalizedDet L₁ * minNormalizedDet L₂) * √(k : ℝ) := by ring
    _ ≤ ‖w‖ := hdiv

/-- General rank-1 tensor lower bound ([deShalitParzanchevski2012]): for any discrete
lattices `L₁, L₂` and any nonzero `w ∈ L₁ ⊗ L₂`,
`√(evalRank w) * nd_min(L₁) * nd_min(L₂) ≤ ‖w‖`. -/
theorem norm_ge_sqrt_mul_minNormalizedDet_of_mem_tensorLattice
    [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂]
    {w : E₁ ⊗[ℝ] E₂} (hw : w ∈ tensorLattice L₁ L₂) (hw0 : w ≠ 0) :
    √(evalRank w) * minNormalizedDet L₁ * minNormalizedDet L₂ ≤ ‖w‖ := by
  set V₁ := Submodule.span ℝ (L₁ : Set E₁)
  set V₂ := Submodule.span ℝ (L₂ : Set E₂)
  let R₁ := restrictToSpan L₁
  let R₂ := restrictToSpan L₂
  have : DiscreteTopology R₁ := discreteTopology_restrictToSpan L₁
  have : IsZLattice ℝ R₁ := isZLattice_restrictToSpan L₁
  have : DiscreteTopology R₂ := discreteTopology_restrictToSpan L₂
  have : IsZLattice ℝ R₂ := isZLattice_restrictToSpan L₂
  let ι := TensorProduct.mapInclIsometry V₁ V₂
  have hw_img : w ∈ (tensorLattice R₁ R₂).map (ι.toLinearMap.restrictScalars ℤ) := by
    rwa [map_tensorLattice_restrictToSpan L₁ L₂]
  obtain ⟨w', hw', rfl⟩ := hw_img
  have hw'0 : w' ≠ 0 := fun h => hw0 (by rw [h, map_zero])
  have hL₁0 : L₁ ≠ ⊥ := fun h0 => hw0 (by rw [h0, tensorLattice_bot_left] at hw; exact hw)
  have hL₂0 : L₂ ≠ ⊥ := fun h0 => hw0 (by rw [h0, tensorLattice_bot_right] at hw; exact hw)
  have heval_eq : evalRank (ι w') = evalRank w' := by
    have hcomm : ∀ z : E₁, tensorEval (ι w') z =
        V₂.subtype (tensorEval w' (V₁.orthogonalProjectionOnto z)) := fun z => by
      refine TensorProduct.inductionOn w' (fun a b => ?_) (fun u v hu hv => by
        simp only [map_add, LinearMap.add_apply, hu, hv])
      rw [show ι (a ⊗ₜ[ℝ] b) = (a : E₁) ⊗ₜ[ℝ] (b : E₂) from rfl,
        tensorEval_tmul, tensorEval_tmul, map_smul, Submodule.coe_subtype]
      have h0 : ⟪(a : E₁), V₁ᗮ.starProjection z⟫_ℝ = 0 :=
        (Submodule.starProjection_apply_mem V₁ᗮ z) _ a.property
      have hsplit := Submodule.starProjection_add_starProjection_orthogonal (K := V₁) z
      conv_lhs => rw [← hsplit]
      rw [inner_add_right, h0, add_zero, Submodule.coe_inner,
        Submodule.coe_orthogonalProjectionOnto_apply]
    have hrg : LinearMap.range (tensorEval (ι w')) =
        (LinearMap.range (tensorEval w')).map V₂.subtype := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨z, rfl⟩; rw [hcomm z]; exact ⟨_, ⟨V₁.orthogonalProjectionOnto z, rfl⟩, rfl⟩
      · rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
        refine ⟨(z : E₁), ?_⟩
        rw [hcomm (z : E₁), Submodule.orthogonalProjectionOnto_mem_subspace_eq_self z]
    rw [evalRank, evalRank, hrg]
    exact LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective V₂.subtype V₂.injective_subtype _).symm
  change √(evalRank (ι w')) * minNormalizedDet L₁ * minNormalizedDet L₂ ≤ ‖ι w'‖
  rw [heval_eq, ← minNormalizedDet_restrictToSpan L₁ hL₁0,
    ← minNormalizedDet_restrictToSpan L₂ hL₂0, ι.norm_map w']
  exact norm_ge_sqrt_mul_minNormalizedDet_of_mem_tensorLattice_isZLattice R₁ R₂ hw' hw'0

/-- For arbitrary discrete nonzero lattices `L₁, L₂`, `nd_min L₁ * nd_min L₂ ≤ λ₁(L₁ ⊗ L₂)`. -/
theorem minNormalizedDet_mul_le_minimum_tensorLattice
    [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂] (hL₁ : L₁ ≠ ⊥) (hL₂ : L₂ ≠ ⊥) :
    minNormalizedDet L₁ * minNormalizedDet L₂ ≤ minimum (tensorLattice L₁ L₂) := by
  have : DiscreteTopology (tensorLattice L₁ L₂) := discreteTopology_tensorLattice L₁ L₂
  have hne : tensorLattice L₁ L₂ ≠ ⊥ := fun h => by
    have hpos : 0 < finrank ℤ (tensorLattice L₁ L₂) := by
      rw [finrank_tensorLattice L₁ L₂]
      exact Nat.mul_pos (finrank_pos_of_ne_bot hL₁) (finrank_pos_of_ne_bot hL₂)
    rw [h, finrank_bot] at hpos; exact hpos.false
  refine (le_minimum_iff hne).mpr fun w hw hw0 => ?_
  have hrk : 1 ≤ evalRank w := by
    by_contra! h0
    have hr0 : evalRank w = 0 := Nat.lt_one_iff.mp h0
    have hbot : LinearMap.range (tensorEval w) = ⊥ := Submodule.finrank_eq_zero.mp hr0
    have heval0 : tensorEval w = 0 := LinearMap.range_eq_bot.mp hbot
    exact tensorEval_ne_zero hw0 heval0
  have h1 : (1 : ℝ) ≤ √(evalRank w : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hrk)
  calc minNormalizedDet L₁ * minNormalizedDet L₂
      ≤ √(evalRank w : ℝ) * (minNormalizedDet L₁ * minNormalizedDet L₂) :=
        le_mul_of_one_le_left
          (mul_nonneg (minNormalizedDet_nonneg L₁) (minNormalizedDet_nonneg L₂)) h1
    _ = √(evalRank w : ℝ) * minNormalizedDet L₁ * minNormalizedDet L₂ := by ring
    _ ≤ ‖w‖ := norm_ge_sqrt_mul_minNormalizedDet_of_mem_tensorLattice L₁ L₂ hw hw0

/-- Scaled-isometry lower bound for `normalizedDet` on any nonzero sublattice of the image. -/
theorem normalizedDet_map_scaled_isometry {E' F' : Type*}
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    [NormedAddCommGroup F'] [InnerProductSpace ℝ F']
    (L : Submodule ℤ E') [DiscreteTopology L] (φ : E' →ₗ[ℝ] F')
    {r : ℝ} (hr : 0 < r) (hinner : ∀ x y : E', ⟪φ x, φ y⟫_ℝ = r ^ 2 * ⟪x, y⟫_ℝ)
    {M : Submodule ℤ F'} (hM : M ≤ L.map (φ.restrictScalars ℤ))
    (hM0 : M ≠ ⊥) :
    r * minNormalizedDet L ≤ normalizedDet M := by
  let M₂ := M.comap (φ.restrictScalars ℤ) ⊓ L
  have hM₂_le : M₂ ≤ L := inf_le_right
  have hM₂_map : M₂.map (φ.restrictScalars ℤ) = M :=
    le_antisymm (fun _ ⟨_, ⟨hyM, _⟩, hyw⟩ => hyw ▸ hyM)
      (fun w hw => let ⟨y, hy, hyw⟩ := hM hw; ⟨y, ⟨by rwa [← hyw] at hw, hy⟩, hyw⟩)
  have hM₂0 : M₂ ≠ ⊥ := fun h => hM0 (hM₂_map ▸ h ▸ Submodule.map_bot _)
  have : DiscreteTopology M₂ := DiscreteTopology.of_subset inferInstance hM₂_le
  have hφ_inj : Function.Injective φ := fun a b hab => by
    have h0 : ⟪φ (a - b), φ (a - b)⟫_ℝ = 0 := by rw [map_sub, sub_eq_zero.mpr hab, inner_zero_right]
    rw [hinner, real_inner_self_eq_norm_sq, mul_eq_zero, sq_eq_zero_iff, sq_eq_zero_iff] at h0
    exact sub_eq_zero.mp (norm_eq_zero.mp (h0.resolve_left hr.ne'))
  let eM : M₂ ≃ₗ[ℤ] M := LinearEquiv.ofBijective
    ({ toFun := fun y => ⟨φ y.val, hM₂_map ▸ ⟨y.val, y.property, rfl⟩⟩
       map_add' := fun a b => Subtype.ext (map_add φ a.val b.val)
       map_smul' := fun c a => Subtype.ext (map_zsmul φ c a.val) } : M₂ →ₗ[ℤ] M)
    ⟨fun _ _ hab => Subtype.ext (hφ_inj (congrArg Subtype.val hab)),
     fun ⟨w, hw⟩ => by rw [← hM₂_map] at hw; obtain ⟨y, hy, rfl⟩ := hw; exact ⟨⟨y, hy⟩, rfl⟩⟩
  let bM₂ := discreteFinBasis M₂
  let bM := bM₂.map eM
  have hrkM : finrank ℤ M = finrank ℤ M₂ := eM.finrank_eq.symm
  have hgramM : Matrix.gram ℝ (fun i => (bM i : F')) =
      (r ^ 2) • Matrix.gram ℝ (fun i => (bM₂ i : E')) := by
    ext i j; simp only [Matrix.gram_apply, Matrix.smul_apply, smul_eq_mul, bM, Basis.map_apply, eM]
    exact hinner _ _
  have hrk_pos : 0 < finrank ℤ M₂ := finrank_pos_of_ne_bot hM₂0
  have hdetM : latticeDet M = r ^ finrank ℤ M₂ * latticeDet M₂ := by
    rw [latticeDet_eq_sqrt_det_gram bM, latticeDet_eq_sqrt_det_gram bM₂, hgramM,
      Matrix.det_smul, Fintype.card_fin, Real.sqrt_mul (pow_nonneg (sq_nonneg _) _),
      ← pow_mul, mul_comm 2, pow_mul, Real.sqrt_sq (pow_nonneg hr.le _)]
  have hndM : normalizedDet M = r * normalizedDet M₂ := by
    have h2 : (r * normalizedDet M₂) ^ finrank ℤ M = latticeDet M := by
      rw [hrkM, mul_pow, normalizedDet_pow_finrank hrk_pos, hdetM]
    exact (pow_left_inj₀ (normalizedDet_nonneg M) (mul_nonneg hr.le (normalizedDet_nonneg M₂))
      (hrkM ▸ hrk_pos).ne').mp ((normalizedDet_pow_finrank (hrkM ▸ hrk_pos)).trans h2.symm)
  rw [hndM]
  exact mul_le_mul_of_nonneg_left (minNormalizedDet_le_normalizedDet hM₂_le hM₂0) hr.le

/-- Semistability of `(1, m)` tensor products: if `rk L₁ = 1`, then
`nd_min(L₁ ⊗ L₂) = nd_min L₁ * nd_min L₂`. -/
theorem minNormalizedDet_tensorLattice_rank_one_left
    [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂]
    (hL₁ : finrank ℤ L₁ = 1) (hL₂ : L₂ ≠ ⊥) :
    minNormalizedDet (tensorLattice L₁ L₂) = minNormalizedDet L₁ * minNormalizedDet L₂ := by
  have hL₁_ne : L₁ ≠ ⊥ := fun h => by rw [h, finrank_bot] at hL₁; omega
  have : DiscreteTopology (tensorLattice L₁ L₂) := discreteTopology_tensorLattice L₁ L₂
  refine le_antisymm (minNormalizedDet_tensorLattice_le hL₁_ne hL₂) ?_
  let b₁ : Basis (Fin 1) ℤ L₁ := (discreteFinBasis L₁).reindex (finCongr hL₁)
  let v₀ : E₁ := b₁ 0
  have hv₀ : v₀ ≠ 0 := fun h => b₁.ne_zero 0 (Subtype.ext h)
  have hL₁_eq : L₁ = Submodule.span ℤ {v₀} := by
    refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (b₁ 0).property))
    intro x hx
    have hsum := congrArg L₁.subtype (b₁.sum_repr ⟨x, hx⟩).symm
    simp only [Fin.sum_univ_one, map_zsmul, Submodule.coe_subtype] at hsum
    exact Submodule.mem_span_singleton.mpr ⟨b₁.repr ⟨x, hx⟩ 0, hsum.symm⟩
  have hnorm_v₀ : ‖v₀‖ = minNormalizedDet L₁ := by
    rw [minNormalizedDet_eq_latticeDet_of_finrank_eq_one hL₁,
      ← normalizedDet_eq_of_finrank_eq_one hL₁, hL₁_eq, normalizedDet_span_singleton hv₀]
  let φ : E₂ →ₗ[ℝ] (E₁ ⊗[ℝ] E₂) := TensorProduct.mk ℝ E₁ E₂ v₀
  have hinner (x y : E₂) : ⟪φ x, φ y⟫_ℝ = ‖v₀‖ ^ 2 * ⟪x, y⟫_ℝ := by
    simp only [φ, TensorProduct.mk_apply, TensorProduct.inner_tmul, real_inner_self_eq_norm_sq]
  have himg_T : tensorLattice L₁ L₂ = (L₂.map (φ.restrictScalars ℤ)) := by
    refine le_antisymm (Submodule.span_le.mpr ?_)
      (fun _ ⟨y, hy, hyw⟩ => hyw ▸ tmul_mem_tensorLattice (b₁ 0).property hy)
    rintro _ ⟨x, hx, y, hy, rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hL₁_eq ▸ hx)
    refine ⟨c • y, L₂.smul_mem c hy, ?_⟩
    simp only [φ, LinearMap.coe_restrictScalars, TensorProduct.mk_apply, ← hc,
      ← Int.cast_smul_eq_zsmul ℝ]
    exact (TensorProduct.smul_tmul _ v₀ y).symm
  have hT_ne : tensorLattice L₁ L₂ ≠ ⊥ := fun h => by
    have hpos : 0 < finrank ℤ (tensorLattice L₁ L₂) := by
      rw [finrank_tensorLattice L₁ L₂, hL₁, one_mul]; exact finrank_pos_of_ne_bot hL₂
    rw [h, finrank_bot] at hpos; exact hpos.false
  refine (le_minNormalizedDet_iff hT_ne).mpr fun M hM hM0 => ?_
  have : DiscreteTopology M := DiscreteTopology.of_subset inferInstance hM
  rw [← hnorm_v₀]
  exact normalizedDet_map_scaled_isometry L₂ φ (norm_pos_iff.mpr hv₀) hinner (himg_T ▸ hM) hM0

/-- Symmetric `(n, 1)` tensor product semistability: if `rk L₂ = 1`, then
`nd_min(L₁ ⊗ L₂) = nd_min L₁ * nd_min L₂`. -/
theorem minNormalizedDet_tensorLattice_rank_one_right
    [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂]
    (hL₁ : L₁ ≠ ⊥) (hL₂ : finrank ℤ L₂ = 1) :
    minNormalizedDet (tensorLattice L₁ L₂) = minNormalizedDet L₁ * minNormalizedDet L₂ := by
  let c := (TensorProduct.commIsometry ℝ E₁ E₂).toLinearIsometry
  have hT_ne : tensorLattice L₁ L₂ ≠ ⊥ := fun h => by
    have hL₂_ne : L₂ ≠ ⊥ := fun h0 => by rw [h0, finrank_bot] at hL₂; omega
    have hpos : 0 < finrank ℤ (tensorLattice L₁ L₂) := by
      rw [finrank_tensorLattice L₁ L₂]
      exact Nat.mul_pos (finrank_pos_of_ne_bot hL₁) (finrank_pos_of_ne_bot hL₂_ne)
    rw [h, finrank_bot] at hpos; exact hpos.false
  have : DiscreteTopology (tensorLattice L₁ L₂) := discreteTopology_tensorLattice L₁ L₂
  rw [← minNormalizedDet_map_isometry c (tensorLattice L₁ L₂) hT_ne,
    map_tensorLattice_commIsometry, minNormalizedDet_tensorLattice_rank_one_left L₂ L₁ hL₂ hL₁,
    mul_comm]

end RankOneBound

end Cslib.ForMathlib.ZLattice
