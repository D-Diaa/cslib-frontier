/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Lattice.TensorProduct

/-!
# Gauss reduction, duality transfer, and rank-2 tensor-product lattice bounds

This module continues `CslibFrontier.Foundations.Analysis.Lattice.TensorProduct` with
two-dimensional Gauss reduction, duality transfer, and Bost–André–Gaudron–Rémond rank-2 factor
tensor-product semistability bounds:

1. **Two-dimensional Gauss reduction and general rank-2 sublattice bounds
   (`deShalitParzanchevski2012`):** short-vector saturation, Gauss-reduced `ℤ`-bases, and the
   arbitrary-rank bound `nd_min L₁ · nd_min L₂ ≤ nd U` for rank-2 sublattices
   `U ≤ L₁ ⊗ L₂` (`Cslib.ForMathlib.ZLattice.normalizedDet_ge_of_finrank_eq_two`).
2. **Duality transfer and rank-2 factor bounds (`Bost2001`, `Andre2011`, `GaudronRemond2013`):**
   lower bounds via dual sublattices and the exact rank-2 factor semistability theorem
   `nd_min L₁ · nd_min L₂ ≤ nd_min (L₁ ⊗ L₂)` when `rk L₁ = 2` and `L₁` is unstable
   (`Cslib.ForMathlib.ZLattice.bost_tensor_rank_two_unstable`) and general slope bound
   `Cslib.ForMathlib.ZLattice.bost_tensor_rank_two_bound`.

## Main results

* `Cslib.ForMathlib.ZLattice.exists_reduced_basis_of_finrank_eq_two` and
  `gauss_two_dim_minimum_sq_le`: two-dimensional Gauss–Lagrange reduction and Hermite–Gauss bound.
* `Cslib.ForMathlib.ZLattice.normalizedDet_ge_of_finrank_eq_two`: rank-2 sublattice lower bound
  inside `tensorLattice L₁ L₂`.
* `Cslib.ForMathlib.ZLattice.normalizedDet_ge_of_duality` and `normalizedDet_ge_of_corank`:
  duality and corank transfer inequalities.
* `Cslib.ForMathlib.ZLattice.minNormalizedDet_eq_minimum_of_finrank_eq_two_lt`,
  `bost_tensor_rank_two_unstable_of_minimum_le`, `bost_tensor_rank_two_unstable`, and
  `bost_tensor_rank_two_bound`: rank-2 factor tensor-product semistability and slope bounds.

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

/-! ### 5. Two-dimensional Gauss reduction and the general rank-2 sublattice bound -/

section GaussAndRankTwo

variable {E E₁ E₂ : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]

omit [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂] in
/-- Intersecting a discrete lattice `L` with the line spanned by a shortest nonzero vector `v₁`
recovers `ℤ ∙ v₁`. -/
theorem inf_span_singleton_eq_of_minimum {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] (L : Submodule ℤ E')
    {v₁ : E'} (hv₁_mem : v₁ ∈ L) (hv₁0 : v₁ ≠ 0) (hv₁_min : ‖v₁‖ = minimum L) :
    L ⊓ (ℝ ∙ v₁).restrictScalars ℤ = Submodule.span ℤ {v₁} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
    ⟨hv₁_mem, Submodule.mem_span_singleton_self v₁⟩))
  intro x ⟨hxL, hxr⟩
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hxr
  let m : ℤ := round r
  let y : E' := r • v₁ - m • v₁
  have hyL : y ∈ L := L.sub_mem hxL (L.smul_mem m hv₁_mem)
  have hy0 : y = 0 := by
    by_contra hne
    have hpos : 0 < minimum L := hv₁_min ▸ norm_pos_iff.mpr hv₁0
    have hy_norm : ‖y‖ ≤ (1 / 2 : ℝ) * minimum L := by
      have hy_eq : y = (r - (m : ℝ)) • v₁ := by
        simp only [y, sub_smul, ← Int.cast_smul_eq_zsmul ℝ]
      rw [hy_eq, norm_smul, Real.norm_eq_abs, hv₁_min]
      exact mul_le_mul_of_nonneg_right (abs_sub_round r) (minimum_nonneg L)
    linarith [(minimum_le_norm hyL hne).trans hy_norm]
  have hrm : r = (m : ℝ) := by
    have : (r - (m : ℝ)) • v₁ = 0 := by
      simpa only [y, sub_smul, ← Int.cast_smul_eq_zsmul ℝ] using hy0
    exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hv₁0)
  exact Submodule.mem_span_singleton.mpr ⟨m, by rw [hrm, Int.cast_smul_eq_zsmul]⟩

omit [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂] in
/-- Extending a saturated rank-1 sublattice `ℤ ∙ v₁ ≤ R` by a lifted generator `w₀ - m • v₁`
from the rank-1 quotient yields a `ℤ`-basis `(v₁, w₀ - m • v₁)` of `R`. -/
private theorem basis_pair_of_quotient_singleton {E' : Type*}
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    (R : Submodule ℤ E')
    {v₁ w₀ : E'} (hv₁_mem : v₁ ∈ R) (hv₁0 : v₁ ≠ 0) (hw₀_mem : w₀ ∈ R)
    (hK_eq : R ⊓ (ℝ ∙ v₁).restrictScalars ℤ = Submodule.span ℤ {v₁})
    (hQ_rk : finrank ℤ (quotientLattice (R ⊓ (ℝ ∙ v₁).restrictScalars ℤ) R) = 1)
    [DiscreteTopology (quotientLattice (R ⊓ (ℝ ∙ v₁).restrictScalars ℤ) R)]
    (hw₀_P : (ℝ ∙ v₁)ᗮ.starProjection w₀ =
      ((discreteFinBasis (quotientLattice (R ⊓ (ℝ ∙ v₁).restrictScalars ℤ) R)).reindex
        (finCongr hQ_rk) 0 : E'))
    (m : ℤ) :
    ∃ b : Basis (Fin 2) ℤ R, (b 0 : E') = v₁ ∧ (b 1 : E') = w₀ - m • v₁ := by
  let K' := R ⊓ (ℝ ∙ v₁).restrictScalars ℤ
  let Q' := quotientLattice K' R
  let bQ' : Basis (Fin 1) ℤ Q' := (discreteFinBasis Q').reindex (finCongr hQ_rk)
  have hspanK' : Submodule.span ℝ (K' : Set E') = ℝ ∙ v₁ := by
    dsimp only [K']; rw [hK_eq]; exact Submodule.span_span_of_tower ℤ ℝ {v₁}
  let P : E' →ₗ[ℝ] E' := (ℝ ∙ v₁)ᗮ.starProjection
  let v₂ : E' := w₀ - m • v₁
  have hv₂_mem : v₂ ∈ R := R.sub_mem hw₀_mem (R.smul_mem m hv₁_mem)
  have hPv₁ : P v₁ = 0 := (Submodule.starProjection_apply_eq_zero_iff (ℝ ∙ v₁)ᗮ).mpr (by
    rw [Submodule.orthogonal_orthogonal]; exact Submodule.mem_span_singleton_self v₁)
  have hPv₂ : P v₂ = (bQ' 0 : E') := by
    simp only [v₂, map_sub, map_zsmul, hPv₁, smul_zero, sub_zero]
    exact hw₀_P
  let vec' : Fin 2 → R := ![⟨v₁, hv₁_mem⟩, ⟨v₂, hv₂_mem⟩]
  have hli' : LinearIndependent ℤ vec' := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : (c 0 • v₁ + c 1 • v₂ : E') = 0 := by
      simpa [vec', Fin.sum_univ_two] using congrArg Subtype.val hc
    have hP0 : c 1 • (bQ' 0 : E') = 0 := by
      have := congrArg P h0; simpa [map_add, map_zsmul, hPv₁, hPv₂] using this
    have hc1 : c 1 = 0 := by
      by_contra h1
      rw [← Int.cast_smul_eq_zsmul ℝ, smul_eq_zero, Int.cast_eq_zero] at hP0
      exact absurd (hP0.resolve_right (fun h => bQ'.ne_zero 0 (Subtype.ext h))) h1
    have hc0 : c 0 = 0 := by
      rw [hc1, zero_smul, add_zero, ← Int.cast_smul_eq_zsmul ℝ, smul_eq_zero,
        Int.cast_eq_zero] at h0
      exact h0.resolve_right hv₁0
    fin_cases i <;> assumption
  have hsp' : ⊤ ≤ Submodule.span ℤ (Set.range vec') := fun u _ => by
    have hPu : P u.val ∈ Q' := by
      change P u.val ∈ R.map (((Submodule.span ℝ (K' : Set E'))ᗮ.starProjection :
        E' →ₗ[ℝ] E').restrictScalars ℤ)
      rw [hspanK']; exact ⟨u.val, u.property, rfl⟩
    obtain ⟨c₂, hc₂⟩ : ∃ c₂ : ℤ, P u.val = c₂ • (bQ' 0 : E') := by
      refine ⟨bQ'.repr ⟨P u.val, hPu⟩ 0, ?_⟩
      have hsum := congrArg Q'.subtype (bQ'.sum_repr ⟨P u.val, hPu⟩).symm
      simpa only [Fin.sum_univ_one, map_zsmul, Submodule.coe_subtype] using hsum
    have hdiff_ker : u.val - c₂ • v₂ ∈ ℝ ∙ v₁ := by
      rw [← Submodule.orthogonal_orthogonal (ℝ ∙ v₁),
        ← Submodule.starProjection_apply_eq_zero_iff]
      change P (u.val - c₂ • v₂) = 0
      rw [map_sub, map_zsmul, hPv₂, hc₂, sub_self]
    have hdiff_K : u.val - c₂ • v₂ ∈ K' := ⟨R.sub_mem u.property (R.smul_mem c₂ hv₂_mem), hdiff_ker⟩
    dsimp only [K'] at hdiff_K
    rw [hK_eq, Submodule.mem_span_singleton] at hdiff_K
    obtain ⟨c₁, hc₁⟩ := hdiff_K
    have hu_eq : u = c₁ • vec' 0 + c₂ • vec' 1 := Subtype.ext (eq_add_of_sub_eq hc₁.symm)
    rw [hu_eq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ c₁ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ c₂ (Submodule.subset_span ⟨1, rfl⟩))
  exact ⟨Basis.mk hli' hsp', by simp [Basis.coe_mk, vec'], by simp [Basis.coe_mk, vec', v₂]⟩

omit [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂] in
/-- For any nonzero element `v₁ ∈ L` of a discrete lattice, `L ⊓ (ℝ ∙ v₁)` has `ℤ`-rank `1`. -/
theorem finrank_inf_singleton_eq_one {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] (L : Submodule ℤ E') [DiscreteTopology L]
    {v₁ : E'} (hv₁_mem : v₁ ∈ L) (hv₁0 : v₁ ≠ 0) :
    finrank ℤ (L ⊓ (ℝ ∙ v₁).restrictScalars ℤ : Submodule ℤ E') = 1 := by
  let K := L ⊓ (ℝ ∙ v₁).restrictScalars ℤ
  have : DiscreteTopology K := DiscreteTopology.of_subset inferInstance inf_le_left
  have hne : K ≠ ⊥ := fun h => hv₁0 ((Submodule.mem_bot ℤ).mp
    (h ▸ ⟨hv₁_mem, Submodule.mem_span_singleton_self v₁⟩))
  have hsp : Submodule.span ℝ (K : Set E') ≤ ℝ ∙ v₁ := Submodule.span_le.mpr fun _ hx => hx.2
  have hrk : finrank ℤ K ≤ 1 := by
    rw [finrank_eq_finrank_span K]
    exact (Submodule.finrank_mono hsp).trans_eq (finrank_span_singleton hv₁0)
  have h0 : 1 ≤ finrank ℤ K := finrank_pos_of_ne_bot hne
  exact le_antisymm hrk h0

omit [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂] in
/-- Gauss–Lagrange reduction for any discrete rank-2 lattice `U`: there exists a `ℤ`-basis
`(b 0, b 1)` with `‖b 0‖ = λ₁(U) ≤ ‖b 1‖` and `2 |⟪b 0, b 1⟫| ≤ ‖b 0‖²`. -/
theorem exists_reduced_basis_of_finrank_eq_two {U : Submodule ℤ E} [DiscreteTopology U]
    (hU : finrank ℤ U = 2) :
    ∃ b : Basis (Fin 2) ℤ U,
      ‖(b 0 : E)‖ = minimum U ∧
      ‖(b 0 : E)‖ ≤ ‖(b 1 : E)‖ ∧
      2 * |⟪(b 0 : E), (b 1 : E)⟫_ℝ| ≤ ‖(b 0 : E)‖ ^ 2 := by
  set V := Submodule.span ℝ (U : Set E)
  let U' := restrictToSpan U
  have : DiscreteTopology U' := discreteTopology_restrictToSpan U
  have : IsZLattice ℝ U' := isZLattice_restrictToSpan U
  have hU'_rk : finrank ℤ U' = 2 := (finrank_restrictToSpan U).trans hU
  obtain ⟨v₁, hv₁_mem, hv₁0, hv₁_min⟩ :=
    exists_norm_eq_minimum (L := U') (fun h => by rw [h, finrank_bot] at hU'_rk; omega)
  let K' := U' ⊓ (ℝ ∙ v₁).restrictScalars ℤ
  have hK'_eq : K' = Submodule.span ℤ {v₁} :=
    inf_span_singleton_eq_of_minimum U' hv₁_mem hv₁0 hv₁_min
  have hK'_sat : IsSaturated K' U' := isSaturated_inf U' (ℝ ∙ v₁)
  have : DiscreteTopology K' := DiscreteTopology.of_subset inferInstance inf_le_left
  have hrkK' : finrank ℤ K' = 1 := finrank_inf_singleton_eq_one U' hv₁_mem hv₁0
  let Q' := quotientLattice K' U'
  have : DiscreteTopology Q' := discreteTopology_quotientLattice hK'_sat.1
  have hrkQ' : finrank ℤ Q' = 1 := by
    have hadd := finrank_span_add_quotientLattice hK'_sat.1
    rw [← finrank_eq_finrank_span K', ← finrank_eq_finrank_span Q',
      ← finrank_eq_finrank_span U'] at hadd
    omega
  let bQ' : Basis (Fin 1) ℤ Q' := (discreteFinBasis Q').reindex (finCongr hrkQ')
  obtain ⟨w₀, hw₀_mem, hw₀_P⟩ : ∃ w₀ ∈ U', (ℝ ∙ v₁)ᗮ.starProjection w₀ = (bQ' 0 : V) := by
    have hmem := (bQ' 0).property
    change (bQ' 0 : V) ∈ U'.map
      (((Submodule.span ℝ (K' : Set V))ᗮ.starProjection : V →ₗ[ℝ] V).restrictScalars ℤ) at hmem
    rwa [show Submodule.span ℝ (K' : Set V) = ℝ ∙ v₁ from
      hK'_eq ▸ Submodule.span_span_of_tower ℤ ℝ {v₁}] at hmem
  let m₀ : ℤ := round (⟪v₁, w₀⟫_ℝ / ‖v₁‖ ^ 2)
  obtain ⟨b', hb'0, hb'1⟩ :=
    basis_pair_of_quotient_singleton U' hv₁_mem hv₁0 hw₀_mem hK'_eq hrkQ' hw₀_P m₀
  let eU : U' ≃ₗ[ℤ] U := (Submodule.equivMapOfInjective
    ((V.subtypeₗᵢ.toLinearMap).restrictScalars ℤ) V.subtypeₗᵢ.injective U').trans
    (LinearEquiv.ofEq _ _ (restrictToSpan_map U))
  let b := b'.map eU
  have hb0_eq : (b 0 : E) = (v₁ : E) := hb'0 ▸ rfl
  have hb1_eq : (b 1 : E) = ((w₀ - m₀ • v₁ : V) : E) := hb'1 ▸ rfl
  have hv₂0 : w₀ - m₀ • v₁ ≠ 0 := fun h => b'.ne_zero 1 (Subtype.ext (by rw [hb'1, h]; rfl))
  have hv₂_orth_bd : 2 * |⟪v₁, w₀ - m₀ • v₁⟫_ℝ| ≤ ‖v₁‖ ^ 2 := by
    have hnv : 0 < ‖v₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv₁0)
    have hinner_eq : ⟪v₁, w₀ - m₀ • v₁⟫_ℝ = ‖v₁‖ ^ 2 * (⟪v₁, w₀⟫_ℝ / ‖v₁‖ ^ 2 - (m₀ : ℝ)) := by
      simp only [inner_sub_right, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      field_simp [hnv.ne']
    rw [hinner_eq, abs_mul, abs_of_pos hnv]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_sub_round _) hnv.le)
      (by norm_num)).trans_eq (by ring)
  refine ⟨b, ?_, ?_, ?_⟩
  · rw [hb0_eq, ← minimum_restrictToSpan U, ← hv₁_min]
    exact V.subtypeₗᵢ.norm_map v₁
  · rw [hb0_eq, hb1_eq]
    change ‖V.subtypeₗᵢ v₁‖ ≤ ‖V.subtypeₗᵢ (w₀ - m₀ • v₁)‖
    rw [V.subtypeₗᵢ.norm_map, V.subtypeₗᵢ.norm_map, hv₁_min]
    exact minimum_le_norm (U'.sub_mem hw₀_mem (U'.smul_mem m₀ hv₁_mem)) hv₂0
  · rw [hb0_eq, hb1_eq]
    change 2 * |⟪V.subtypeₗᵢ v₁, V.subtypeₗᵢ (w₀ - m₀ • v₁)⟫_ℝ| ≤ ‖V.subtypeₗᵢ v₁‖ ^ 2
    rw [V.subtypeₗᵢ.inner_map_map, V.subtypeₗᵢ.norm_map]
    exact hv₂_orth_bd

omit [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂] in
/-- Hermite–Gauss bound in dimension 2: `(3 / 4) * λ₁(U)^4 ≤ (det U)^2` and
`λ₁(U)^2 ≤ √(4 / 3) * det U`. -/
theorem gauss_two_dim_minimum_sq_le {U : Submodule ℤ E} [DiscreteTopology U]
    (hU : finrank ℤ U = 2) :
    (3 / 4 : ℝ) * minimum U ^ 4 ≤ latticeDet U ^ 2 ∧
      minimum U ^ 2 ≤ √(4 / 3) * latticeDet U := by
  obtain ⟨b, hb0, hb_le, hinner⟩ := exists_reduced_basis_of_finrank_eq_two hU
  have hdet_sq : latticeDet U ^ 2 =
      ‖(b 0 : E)‖ ^ 2 * ‖(b 1 : E)‖ ^ 2 - ⟪(b 0 : E), (b 1 : E)⟫_ℝ ^ 2 := by
    rw [latticeDet_eq_sqrt_det_gram b, Real.sq_sqrt (det_gram_nonneg _),
      Matrix.det_fin_two]
    simp only [Matrix.gram_apply, real_inner_self_eq_norm_sq, real_inner_comm (b 1 : E) (b 0 : E),
      ← sq]
  have h1 : ‖(b 0 : E)‖ ^ 4 ≤ ‖(b 0 : E)‖ ^ 2 * ‖(b 1 : E)‖ ^ 2 := by
    have hsq : ‖(b 0 : E)‖ ^ 2 ≤ ‖(b 1 : E)‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hb_le
    calc ‖(b 0 : E)‖ ^ 4 = ‖(b 0 : E)‖ ^ 2 * ‖(b 0 : E)‖ ^ 2 := by ring
      _ ≤ ‖(b 0 : E)‖ ^ 2 * ‖(b 1 : E)‖ ^ 2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
  have h2 : 4 * ⟪(b 0 : E), (b 1 : E)⟫_ℝ ^ 2 ≤ ‖(b 0 : E)‖ ^ 4 := by
    have hs := (sq_le_sq₀ (mul_nonneg (by norm_num) (abs_nonneg _)) (sq_nonneg _)).mpr hinner
    rw [mul_pow, sq_abs] at hs
    nlinarith
  have hfour : (3 / 4 : ℝ) * minimum U ^ 4 ≤ latticeDet U ^ 2 := by
    rw [← hb0, hdet_sq]
    linarith
  have hsq : minimum U ^ 2 ≤ √(4 / 3) * latticeDet U := by
    have hpow : (minimum U ^ 2) ^ 2 ≤ (√(4 / 3) * latticeDet U) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      linarith
    exact (sq_le_sq₀ (sq_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (latticeDet_nonneg U))).mp hpow
  exact ⟨hfour, hsq⟩

/-- Any nonzero tensor `w ∈ L₁ ⊗ L₂` of `evalRank w = 1` splits as `v₀ ⊗ₜ u₀` with
`v₀ ∈ L₁ \ {0}` and `u₀ ∈ L₂ \ {0}`. -/
private theorem pure_tensor_of_evalRank_eq_one
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [IsZLattice ℝ L₁] [DiscreteTopology L₂]
    {w : E₁ ⊗[ℝ] E₂} (hw : w ∈ tensorLattice L₁ L₂) (hw0 : w ≠ 0) (hrk : evalRank w = 1) :
    ∃ v₀ ∈ L₁, ∃ u₀ ∈ L₂, v₀ ≠ 0 ∧ u₀ ≠ 0 ∧ w = v₀ ⊗ₜ[ℝ] u₀ := by
  set D₁ := LinearMap.BilinForm.dualSubmodule (innerₗ E₁) L₁
  set T := tensorEval w
  set I := D₁.map (T.restrictScalars ℤ)
  obtain ⟨_, _, _, _, _, hrkI, hrg_I⟩ := tensorEval_rank_decomposition L₁ L₂ hw hw0
  have hI_le : I ≤ L₂ := fun _ ⟨z, hz, hzw⟩ => hzw ▸ tensorEval_mem_of_mem_dual L₁ L₂ hw hz
  have : DiscreteTopology I := DiscreteTopology.of_subset inferInstance hI_le
  let bI : Basis (Fin 1) ℤ I := (discreteFinBasis I).reindex (finCongr (hrkI.trans hrk))
  let u₀ : E₂ := bI 0
  have hu₀0 : u₀ ≠ 0 := fun h => bI.ne_zero 0 (Subtype.ext h)
  have hI_eq : I = Submodule.span ℤ {u₀} := by
    refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (bI 0).property))
    intro x hx
    have hsum := congrArg I.subtype (bI.sum_repr ⟨x, hx⟩).symm
    simp only [Fin.sum_univ_one, map_zsmul, Submodule.coe_subtype] at hsum
    exact Submodule.mem_span_singleton.mpr ⟨bI.repr ⟨x, hx⟩ 0, hsum.symm⟩
  have hrg_T : LinearMap.range T = ℝ ∙ u₀ := by
    have hrg_I' : LinearMap.range T = Submodule.span ℝ (I : Set E₂) := hrg_I
    rw [hrg_I', hI_eq]
    exact Submodule.span_span_of_tower ℤ ℝ {u₀}
  let f : E₁ →ₗ[ℝ] ℝ :=
    { toFun := fun x => ⟪u₀, T x⟫_ℝ / ‖u₀‖ ^ 2
      map_add' := fun a b => by rw [map_add, inner_add_right, add_div]
      map_smul' := fun c a => by
        simp only [map_smul, real_inner_smul_right, RingHom.id_apply, smul_eq_mul, mul_div_assoc] }
  have hTf (x : E₁) : T x = f x • u₀ := by
    have hx : T x ∈ ℝ ∙ u₀ := hrg_T ▸ ⟨x, rfl⟩
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hx
    have hfr : f x = r := by
      change ⟪u₀, T x⟫_ℝ / ‖u₀‖ ^ 2 = r
      rw [← hr, real_inner_smul_right, real_inner_self_eq_norm_sq]
      exact mul_div_cancel_right₀ r (sq_pos_of_pos (norm_pos_iff.mpr hu₀0)).ne'
    rw [hfr, hr]
  let e₁ := stdOrthonormalBasis ℝ E₁
  let v₀ : E₁ := ∑ i, f (e₁ i) • e₁ i
  have hv₀_inner (x : E₁) : ⟪v₀, x⟫_ℝ = f x := by
    simpa [v₀, sum_inner, real_inner_smul_left, mul_comm, map_sum, map_smul] using
      congrArg f (e₁.sum_repr' x)
  have hv₀_mem : v₀ ∈ L₁ := by
    rw [← dualSubmodule_dualSubmodule L₁]
    intro z hz
    have hTz : T z ∈ I := ⟨z, hz, rfl⟩
    rw [hI_eq, Submodule.mem_span_singleton] at hTz
    obtain ⟨m, hm⟩ := hTz
    have hfm : f z = (m : ℝ) := smul_left_injective ℝ hu₀0
      (by change f z • u₀ = (m : ℝ) • u₀; rw [← hTf z, ← hm, Int.cast_smul_eq_zsmul])
    exact Submodule.mem_one.mpr ⟨m, by change (m : ℝ) = ⟪v₀, z⟫_ℝ; rw [hv₀_inner, hfm]⟩
  have hw_eq : w = v₀ ⊗ₜ[ℝ] u₀ := by
    by_contra hne
    refine tensorEval_ne_zero (sub_ne_zero.mpr hne) (LinearMap.ext fun x => ?_)
    simp [T, hv₀_inner x, ← hTf x]
  exact ⟨v₀, hv₀_mem, u₀, hI_le (bI 0).property,
    fun h => hw0 (by rw [hw_eq, h, zero_tmul]), hu₀0, hw_eq⟩

private theorem latticeDet_le_norm_of_singleton_mem {L : Submodule ℤ E} [DiscreteTopology L]
    (hL : finrank ℤ L = 1) {v : E} (hv : v ∈ L) (hv0 : v ≠ 0) : latticeDet L ≤ ‖v‖ := by
  have hsub : Submodule.span ℤ {v} ≤ L := Submodule.span_singleton_le_iff_mem v L |>.mpr hv
  have : DiscreteTopology (Submodule.span ℤ {v}) := DiscreteTopology.of_subset inferInstance hsub
  have hrk : finrank ℤ (Submodule.span ℤ {v}) = finrank ℤ L := by
    have h1 : finrank ℤ (Submodule.span ℤ {v}) ≤ 1 :=
      (finrank_span_le_card ({v} : Set E)).trans (by simp)
    have hne : Submodule.span ℤ {v} ≠ ⊥ := by simpa using hv0
    have h0 : 1 ≤ finrank ℤ (Submodule.span ℤ {v}) := finrank_pos_of_ne_bot hne
    omega
  exact (latticeDet_le_of_le_of_finrank_eq hsub hrk).trans_eq (by
    rw [← (normalizedDet_span_singleton hv0)]
    exact (normalizedDet_eq_of_finrank_eq_one (by omega)).symm)

/-- Lift any sublattice `I ≤ quotientLattice K L` along a saturated sublattice `K ≤ L` to a
sublattice `M ≤ L` containing `K` as a saturated sublattice with `quotientLattice K M = I`,
`rk M = rk K + rk I`, and `det M = det K * det I`. -/
theorem exists_lift_of_isSaturated_quotient {K L I : Submodule ℤ E}
    [DiscreteTopology L] (hsat : IsSaturated K L) (hI : I ≤ quotientLattice K L) :
    ∃ M ≤ L, IsSaturated K M ∧ quotientLattice K M = I ∧
      finrank ℤ M = finrank ℤ K + finrank ℤ I ∧
      latticeDet M = latticeDet K * latticeDet I := by
  have : DiscreteTopology K := DiscreteTopology.of_subset inferInstance hsat.1
  have : DiscreteTopology (quotientLattice K L) := discreteTopology_quotientLattice hsat.1
  have : DiscreteTopology I := DiscreteTopology.of_subset inferInstance hI
  let bI := discreteFinBasis I
  let P := ((Submodule.span ℝ (K : Set E))ᗮ.starProjection : E →ₗ[ℝ] E)
  have hl_exists (j : Fin (finrank ℤ I)) : ∃ y ∈ L, P y = (bI j : E) := hI (bI j).property
  choose l hl_mem hl_proj using hl_exists
  let M := K ⊔ Submodule.span ℤ (Set.range l)
  have hM_le : M ≤ L := sup_le hsat.1 (Submodule.span_le.mpr (Set.range_subset_iff.mpr hl_mem))
  have : DiscreteTopology M := DiscreteTopology.of_subset inferInstance hM_le
  have hk0 {k : E} (hkK : k ∈ K) : P k = 0 := (Submodule.starProjection_apply_eq_zero_iff _).mpr
    (by rw [Submodule.orthogonal_orthogonal]; exact Submodule.subset_span hkK)
  have hM_sat : IsSaturated K M := ⟨le_sup_left, fun x hxM hxspan => by
    obtain ⟨k, hkK, y, hy, rfl⟩ := Submodule.mem_sup.mp hxM
    rw [Submodule.mem_span_range_iff_exists_fun] at hy
    obtain ⟨c, rfl⟩ := hy
    have hP0 : P (k + ∑ j, c j • l j) = 0 := (Submodule.starProjection_apply_eq_zero_iff _).mpr
      (by rw [Submodule.orthogonal_orthogonal]; exact hxspan)
    have hsum0 : ∑ j, c j • (bI j : E) = 0 := by
      simpa only [map_add, map_sum, map_zsmul, hk0 hkK, zero_add, hl_proj] using hP0
    have hc0 : ∀ j, c j = 0 := Fintype.linearIndependent_iff.mp
      (bI.linearIndependent.map' I.subtype (Submodule.ker_subtype I)) c hsum0
    simpa [hc0] using hkK⟩
  have hQM : quotientLattice K M = I := by
    refine le_antisymm ?_
      (fun z hz => ⟨∑ j, bI.repr ⟨z, hz⟩ j • l j, Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩)), by
        have hz_sum := congrArg I.subtype (bI.sum_repr ⟨z, hz⟩)
        simp only [map_sum, map_zsmul, Submodule.coe_subtype] at hz_sum
        change P (∑ j, bI.repr ⟨z, hz⟩ j • l j) = z
        calc P (∑ j, bI.repr ⟨z, hz⟩ j • l j) = ∑ j, bI.repr ⟨z, hz⟩ j • (bI j : E) := by
              rw [map_sum]; exact Finset.sum_congr rfl fun j _ => by rw [map_zsmul, hl_proj]
          _ = z := hz_sum⟩)
    rintro _ ⟨x, hxM, rfl⟩
    obtain ⟨k, hkK, y, hy, rfl⟩ := Submodule.mem_sup.mp hxM
    rw [Submodule.mem_span_range_iff_exists_fun] at hy
    obtain ⟨c, rfl⟩ := hy
    change P (k + ∑ j, c j • l j) ∈ I; rw [map_add, hk0 hkK, zero_add, map_sum]
    exact Submodule.sum_mem _ fun j _ => by
      rw [map_zsmul, hl_proj j]; exact I.smul_mem _ (bI j).property
  have hrkM : finrank ℤ M = finrank ℤ K + finrank ℤ I := by
    have : DiscreteTopology (quotientLattice K M) := discreteTopology_quotientLattice hM_sat.1
    have hadd := finrank_span_add_quotientLattice hM_sat.1
    rw [hQM, ← finrank_eq_finrank_span K, ← finrank_eq_finrank_span I,
      ← finrank_eq_finrank_span M] at hadd
    exact hadd.symm
  have hdetM : latticeDet M = latticeDet K * latticeDet I := by
    rw [← hQM]; exact latticeDet_eq_mul_of_isSaturated hM_sat
  exact ⟨M, hM_le, hM_sat, hQM, hrkM, hdetM⟩

omit [FiniteDimensional ℝ E₁] in
/-- Projecting along the orthogonal complement of `u₀ ∈ L₂` maps `tensorLattice L₁ L₂` into
`tensorLattice L₁ (quotientLattice (L₂ ⊓ ℝ ∙ u₀) L₂)`. -/
private theorem lTensor_mem_tensorLattice_quotient
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂) {u₀ : E₂} (hu₀_mem : u₀ ∈ L₂)
    {w : E₁ ⊗[ℝ] E₂} (hw : w ∈ tensorLattice L₁ L₂) :
    LinearMap.lTensor E₁ ((ℝ ∙ u₀)ᗮ.starProjection : E₂ →ₗ[ℝ] E₂) w ∈
      tensorLattice L₁ (quotientLattice (L₂ ⊓ (ℝ ∙ u₀).restrictScalars ℤ) L₂) := by
  set K₂ := L₂ ⊓ (ℝ ∙ u₀).restrictScalars ℤ
  set Q₂ := quotientLattice K₂ L₂
  have hspanK₂ : Submodule.span ℝ (K₂ : Set E₂) = ℝ ∙ u₀ := le_antisymm
    (Submodule.span_le.mpr fun _ hx => hx.2) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (Submodule.subset_span ⟨hu₀_mem, Submodule.mem_span_singleton_self u₀⟩)))
  have hQ₂_eq : Q₂ = L₂.map (((ℝ ∙ u₀)ᗮ.starProjection : E₂ →ₗ[ℝ] E₂).restrictScalars ℤ) := by
    change L₂.map (((Submodule.span ℝ (K₂ : Set E₂))ᗮ.starProjection :
      E₂ →ₗ[ℝ] E₂).restrictScalars ℤ) = _; rw [hspanK₂]
  refine Submodule.span_induction
    (p := fun u _ => LinearMap.lTensor E₁ ((ℝ ∙ u₀)ᗮ.starProjection : E₂ →ₗ[ℝ] E₂) u ∈
      tensorLattice L₁ Q₂)
    (fun _ hxy => by
      obtain ⟨x, hx, y, hy, rfl⟩ := hxy
      rw [LinearMap.lTensor_tmul]
      exact tmul_mem_tensorLattice hx (hQ₂_eq ▸ ⟨y, hy, rfl⟩))
    (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun c _ _ ha => by rw [map_zsmul]; exact Submodule.smul_mem _ c ha) hw

/-- Lifting step for `evalRank w₁ = 1` in the general rank-2 sublattice bound:
if `w₁ = v₀ ⊗ₜ u₀` (`v₀ ∈ L₁ \ {0}`, `u₀ ∈ L₂ \ {0}`) and `R₂ := (id ⊗ P_{u₀ᗮ}) w₂ ≠ 0`,
then `(nd_min L₁)^2 * (nd_min L₂)^2 ≤ ‖v₀‖ * ‖u₀‖ * ‖R₂‖`. -/
private theorem rank_two_sublattice_pure_step
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [IsZLattice ℝ L₁] [DiscreteTopology L₂]
    {v₀ : E₁} (hv₀_mem : v₀ ∈ L₁) (hv₀0 : v₀ ≠ 0)
    {u₀ : E₂} (hu₀_mem : u₀ ∈ L₂) (hu₀0 : u₀ ≠ 0)
    {w₂ : E₁ ⊗[ℝ] E₂} (hw₂ : w₂ ∈ tensorLattice L₁ L₂) :
    let P₂perp : E₂ →ₗ[ℝ] E₂ := (ℝ ∙ u₀)ᗮ.starProjection
    let R₂ := LinearMap.lTensor E₁ P₂perp w₂
    R₂ ≠ 0 → minNormalizedDet L₁ ^ 2 * minNormalizedDet L₂ ^ 2 ≤ ‖v₀‖ * ‖u₀‖ * ‖R₂‖ := by
  intro P₂perp R₂ hR₂0
  set K₂ := L₂ ⊓ (ℝ ∙ u₀).restrictScalars ℤ
  set Q₂ := quotientLattice K₂ L₂
  have hK₂_sat : IsSaturated K₂ L₂ := isSaturated_inf L₂ (ℝ ∙ u₀)
  have : DiscreteTopology K₂ := DiscreteTopology.of_subset inferInstance inf_le_left
  have : DiscreteTopology Q₂ := discreteTopology_quotientLattice hK₂_sat.1
  have hR₂_mem : R₂ ∈ tensorLattice L₁ Q₂ :=
    lTensor_mem_tensorLattice_quotient L₁ L₂ hu₀_mem hw₂
  set D₁ := LinearMap.BilinForm.dualSubmodule (innerₗ E₁) L₁
  set I_R := D₁.map ((tensorEval R₂).restrictScalars ℤ)
  obtain ⟨_, _, _, hs_pos, _, hrkI, _⟩ := tensorEval_rank_decomposition L₁ Q₂ hR₂_mem hR₂0
  set s := evalRank R₂
  have hI_le : I_R ≤ Q₂ := fun _ ⟨z, hz, hzw⟩ => hzw ▸ tensorEval_mem_of_mem_dual L₁ Q₂ hR₂_mem hz
  have : DiscreteTopology I_R := DiscreteTopology.of_subset inferInstance hI_le
  have hK₂_rk : finrank ℤ K₂ = 1 := finrank_inf_singleton_eq_one L₂ hu₀_mem hu₀0
  have hdetK₂ : latticeDet K₂ ≤ ‖u₀‖ := latticeDet_le_norm_of_singleton_mem hK₂_rk
    ⟨hu₀_mem, Submodule.mem_span_singleton_self u₀⟩ hu₀0
  obtain ⟨M₂, hM₂_le, _, _, hrkM₂, hdetM₂⟩ := exists_lift_of_isSaturated_quotient hK₂_sat hI_le
  have : DiscreteTopology M₂ := DiscreteTopology.of_subset inferInstance hM₂_le
  have hM₂_rk_eq : finrank ℤ M₂ = 1 + s := by dsimp only [s]; rw [hrkM₂, hK₂_rk, hrkI]
  have hM₂_ne : M₂ ≠ ⊥ := fun h => by rw [h, finrank_bot] at hM₂_rk_eq; omega
  set c₁ := minNormalizedDet L₁; set c₂ := minNormalizedDet L₂
  have hc1 : 0 ≤ c₁ := minNormalizedDet_nonneg L₁
  have hc2 : 0 ≤ c₂ := minNormalizedDet_nonneg L₂
  have hstep_R : c₁ ^ s * latticeDet I_R ≤ ‖R₂‖ ^ s :=
    (minNormalizedDet_pow_mul_latticeDet_eval_le L₁ Q₂ hR₂_mem hR₂0).trans (pow_le_pow_left₀
      (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
      (div_le_self (norm_nonneg _) (Real.one_le_sqrt.mpr (by exact_mod_cast hs_pos))) s)
  have hM₂_pow : c₂ ^ (1 + s) ≤ ‖u₀‖ * latticeDet I_R :=
    (pow_le_pow_left₀ hc2 (minNormalizedDet_le_normalizedDet hM₂_le hM₂_ne) _).trans_eq
      (by rw [← hM₂_rk_eq, normalizedDet_pow_finrank (by omega), hdetM₂]) |>.trans
      (mul_le_mul_of_nonneg_right hdetK₂ (latticeDet_nonneg _))
  have hv_ge : c₁ ≤ ‖v₀‖ := (minNormalizedDet_le_minimum fun h => hv₀0
    ((Submodule.mem_bot ℤ).mp (h ▸ hv₀_mem))).trans (minimum_le_norm hv₀_mem hv₀0)
  have hu_ge : c₂ ≤ ‖u₀‖ := (minNormalizedDet_le_minimum fun h => hu₀0
    ((Submodule.mem_bot ℤ).mp (h ▸ hu₀_mem))).trans (minimum_le_norm hu₀_mem hu₀0)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hs_pos.ne'
  have hpow_tot : (c₁ ^ 2 * c₂ ^ 2) ^ s ≤ (‖v₀‖ * ‖u₀‖ * ‖R₂‖) ^ s := by
    have h1 := mul_le_mul (pow_le_pow_left₀ hc1 hv_ge s) (pow_le_pow_left₀ hc2 hu_ge k)
      (pow_nonneg hc2 k) (pow_nonneg (norm_nonneg _) s)
    have h2 : c₁ ^ s * c₂ ^ (1 + s) ≤ ‖u₀‖ * ‖R₂‖ ^ s :=
      (mul_le_mul_of_nonneg_left hM₂_pow (pow_nonneg hc1 _)).trans_eq (by ring) |>.trans
        (mul_le_mul_of_nonneg_left hstep_R (norm_nonneg _))
    calc (c₁ ^ 2 * c₂ ^ 2) ^ s = (c₁ ^ s * c₂ ^ k) * (c₁ ^ s * c₂ ^ (1 + s)) := by
          rw [hk, Nat.succ_eq_add_one]; ring
      _ ≤ (‖v₀‖ ^ s * ‖u₀‖ ^ k) * (‖u₀‖ * ‖R₂‖ ^ s) := mul_le_mul h1 h2
          (mul_nonneg (pow_nonneg hc1 _) (pow_nonneg hc2 _))
          (mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _))
      _ = (‖v₀‖ * ‖u₀‖ * ‖R₂‖) ^ s := by rw [hk, Nat.succ_eq_add_one]; ring
  exact (pow_le_pow_iff_left₀ (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)) hs_pos.ne').mp
    hpow_tot

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
private theorem lTensor_orthogonal_inner_zero {W : Submodule ℝ E₂} [W.HasOrthogonalProjection]
    (u v : E₁ ⊗[ℝ] E₂) :
    ⟪LinearMap.lTensor E₁ (W.starProjection : E₂ →ₗ[ℝ] E₂) u,
      LinearMap.lTensor E₁ (Wᗮ.starProjection : E₂ →ₗ[ℝ] E₂) v⟫_ℝ = 0 := by
  refine TensorProduct.inductionOn u (fun x₁ y₁ => ?_) (fun a b ha hb => by
    simp only [map_add, inner_add_left, ha, hb, add_zero])
  refine TensorProduct.inductionOn v (fun x₂ y₂ => ?_) (fun c d hc hd => by
    simp only [map_add, inner_add_right, hc, hd, add_zero])
  simp only [LinearMap.lTensor_tmul, ContinuousLinearMap.coe_coe, TensorProduct.inner_tmul]
  have h0 : ⟪W.starProjection y₁, Wᗮ.starProjection y₂⟫_ℝ = 0 :=
    (Submodule.starProjection_apply_mem Wᗮ y₂) _ (Submodule.starProjection_apply_mem W y₁)
  rw [h0, mul_zero]

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
private theorem lTensor_starProjection_add_orthogonal {W : Submodule ℝ E₂}
    [W.HasOrthogonalProjection] (v : E₁ ⊗[ℝ] E₂) :
    LinearMap.lTensor E₁ (W.starProjection : E₂ →ₗ[ℝ] E₂) v +
      LinearMap.lTensor E₁ (Wᗮ.starProjection : E₂ →ₗ[ℝ] E₂) v = v := by
  refine TensorProduct.inductionOn v (fun x y => ?_) (fun a b ha hb => by
    simp only [map_add]
    rw [add_add_add_comm, ha, hb])
  simp only [LinearMap.lTensor_tmul, ContinuousLinearMap.coe_coe, ← TensorProduct.tmul_add,
    Submodule.starProjection_add_starProjection_orthogonal (K := W) y]

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
private theorem lTensor_orthogonal_norm_le {W : Submodule ℝ E₂} [W.HasOrthogonalProjection]
    (v : E₁ ⊗[ℝ] E₂) : ‖LinearMap.lTensor E₁ (Wᗮ.starProjection : E₂ →ₗ[ℝ] E₂) v‖ ≤ ‖v‖ := by
  let P : E₂ →ₗ[ℝ] E₂ := W.starProjection
  let Pperp : E₂ →ₗ[ℝ] E₂ := Wᗮ.starProjection
  have hsq : ‖v‖ ^ 2 =
      ‖LinearMap.lTensor E₁ P v‖ ^ 2 + ‖LinearMap.lTensor E₁ Pperp v‖ ^ 2 := by
    conv_lhs => rw [← lTensor_starProjection_add_orthogonal (W := W) v]
    change ‖LinearMap.lTensor E₁ P v + LinearMap.lTensor E₁ Pperp v‖ ^ 2 =
      ‖LinearMap.lTensor E₁ P v‖ ^ 2 + ‖LinearMap.lTensor E₁ Pperp v‖ ^ 2
    rw [norm_add_sq_real]
    have h0 := lTensor_orthogonal_inner_zero (W := W) v v
    change ⟪LinearMap.lTensor E₁ P v, LinearMap.lTensor E₁ Pperp v⟫_ℝ = 0 at h0
    rw [h0]
    ring
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by linarith [sq_nonneg ‖LinearMap.lTensor E₁ P v‖])

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
private theorem exists_tmul_of_lTensor_starProjection_singleton (u₀ : E₂) (v : E₁ ⊗[ℝ] E₂) :
    ∃ z : E₁, LinearMap.lTensor E₁ ((ℝ ∙ u₀).starProjection : E₂ →ₗ[ℝ] E₂) v = z ⊗ₜ[ℝ] u₀ := by
  refine TensorProduct.inductionOn v (fun x y => ?_)
    (fun a b ⟨z₁, h₁⟩ ⟨z₂, h₂⟩ => ⟨z₁ + z₂, by rw [map_add, h₁, h₂, add_tmul]⟩)
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
    (Submodule.starProjection_apply_mem (ℝ ∙ u₀) y)
  refine ⟨r • x, ?_⟩
  simp only [LinearMap.lTensor_tmul, ContinuousLinearMap.coe_coe, ← hr, smul_tmul]

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
/-- For a pure tensor `w₁ = v₀ ⊗ₜ u₀`, orthogonal projection modulo `span ℝ {w₁}` kills the
second-factor orthogonal projection `(id ⊗ P_{u₀ᗮ}) w₂`, giving `‖(id ⊗ P_{u₀ᗮ}) w₂‖ ≤ ‖g₁‖`. -/
private theorem norm_lTensor_starProjection_gramSchmidt_le {v₀ : E₁} {u₀ : E₂}
    (w₁ w₂ : E₁ ⊗[ℝ] E₂) (hw₁_eq : w₁ = v₀ ⊗ₜ[ℝ] u₀) :
    ‖LinearMap.lTensor E₁ ((ℝ ∙ u₀)ᗮ.starProjection : E₂ →ₗ[ℝ] E₂) w₂‖ ≤
      ‖w₂ - (ℝ ∙ w₁).starProjection w₂‖ := by
  let P₂perp : E₂ →ₗ[ℝ] E₂ := (ℝ ∙ u₀)ᗮ.starProjection
  have hkill : LinearMap.lTensor E₁ P₂perp ((ℝ ∙ w₁).starProjection w₂) = 0 := by
    obtain ⟨r, hr⟩ :=
      Submodule.mem_span_singleton.mp (Submodule.starProjection_apply_mem (ℝ ∙ w₁) w₂)
    have hPu : P₂perp u₀ = 0 := (Submodule.starProjection_apply_eq_zero_iff _).mpr
      (by rw [Submodule.orthogonal_orthogonal]; exact Submodule.mem_span_singleton_self u₀)
    rw [← hr, map_smul, hw₁_eq, LinearMap.lTensor_tmul, hPu, tmul_zero, smul_zero]
  have hEq : LinearMap.lTensor E₁ P₂perp w₂ =
      LinearMap.lTensor E₁ P₂perp (w₂ - (ℝ ∙ w₁).starProjection w₂) := by
    rw [map_sub, hkill, sub_zero]
  rw [hEq]
  exact lTensor_orthogonal_norm_le _

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
/-- Dichotomy for linearly independent `{v₀ ⊗ₜ u₀, w₂}`: projecting `w₂` orthogonally to `u₀`
on the right, or projecting `comm w₂` orthogonally to `v₀`, is nonzero. -/
private theorem pure_tensor_projection_ne_zero_or_comm {v₀ : E₁} {u₀ : E₂} (hu₀0 : u₀ ≠ 0)
    {w₁ w₂ : E₁ ⊗[ℝ] E₂} (hw₁_eq : w₁ = v₀ ⊗ₜ[ℝ] u₀)
    (hli : LinearIndependent ℝ ![w₁, w₂]) :
    LinearMap.lTensor E₁ ((ℝ ∙ u₀)ᗮ.starProjection : E₂ →ₗ[ℝ] E₂) w₂ ≠ 0 ∨
      LinearMap.lTensor E₂ ((ℝ ∙ v₀)ᗮ.starProjection : E₁ →ₗ[ℝ] E₁)
        ((TensorProduct.commIsometry ℝ E₁ E₂).toLinearIsometry w₂) ≠ 0 := by
  by_contra! hboth
  rcases hboth with ⟨hR₂0, hR₁0⟩
  let P₂ : E₂ →ₗ[ℝ] E₂ := (ℝ ∙ u₀).starProjection
  let P₁perp : E₁ →ₗ[ℝ] E₁ := (ℝ ∙ v₀)ᗮ.starProjection
  have hw₂_P2 : LinearMap.lTensor E₁ P₂ w₂ = w₂ := by
    have hadd := lTensor_starProjection_add_orthogonal (W := ℝ ∙ u₀) w₂
    rwa [show LinearMap.lTensor E₁ ((ℝ ∙ u₀)ᗮ.starProjection : E₂ →ₗ[ℝ] E₂) w₂ = 0 from hR₂0,
      add_zero] at hadd
  obtain ⟨z₂, hz₂⟩ := exists_tmul_of_lTensor_starProjection_singleton u₀ w₂
  have hw₂_eq : w₂ = z₂ ⊗ₜ[ℝ] u₀ := hw₂_P2.symm.trans hz₂
  have hR₁_eq : LinearMap.lTensor E₂ P₁perp
      ((TensorProduct.commIsometry ℝ E₁ E₂).toLinearIsometry w₂) = u₀ ⊗ₜ[ℝ] (P₁perp z₂) := by
    have hc : (TensorProduct.commIsometry ℝ E₁ E₂).toLinearIsometry w₂ = u₀ ⊗ₜ[ℝ] z₂ := by
      simp only [hw₂_eq, LinearIsometryEquiv.coe_toLinearIsometry,
        TensorProduct.commIsometry_apply, TensorProduct.comm_tmul]
    rw [hc]; exact LinearMap.lTensor_tmul E₂ P₁perp u₀ z₂
  have hnorm0 : ‖u₀‖ * ‖P₁perp z₂‖ = 0 := by
    have hnm : ‖u₀ ⊗ₜ[ℝ] P₁perp z₂‖ = ‖u₀‖ * ‖P₁perp z₂‖ := norm_tmul u₀ (P₁perp z₂)
    rw [← hnm, ← hR₁_eq, hR₁0, norm_zero]
  have hP₁z : P₁perp z₂ = 0 := norm_eq_zero.mp ((mul_eq_zero.mp hnorm0).resolve_left
    (norm_ne_zero_iff.mpr hu₀0))
  have hz₂_span : z₂ ∈ ℝ ∙ v₀ := by
    rw [← Submodule.orthogonal_orthogonal (ℝ ∙ v₀), ← Submodule.starProjection_apply_eq_zero_iff]
    exact hP₁z
  obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hz₂_span
  have hdep : w₂ = α • w₁ := by rw [hw₂_eq, hw₁_eq, TensorProduct.smul_tmul']
  have hzero : α • ![w₁, w₂] 0 + (-1 : ℝ) • ![w₁, w₂] 1 = 0 := by
    change α • w₁ + (-1 : ℝ) • w₂ = 0; rw [hdep]; module
  have := Fintype.linearIndependent_iff.mp hli ![α, -1] (by simpa [Fin.sum_univ_two] using hzero) 1
  norm_num at this

/-- Determinant of a rank-2 discrete lattice with basis `b : Fin 2 → U` in terms of
`b 0` and the Gram–Schmidt orthogonal component `b 1 - proj_{b 0}(b 1)`. -/
theorem latticeDet_finrank_two_eq {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] {U : Submodule ℤ E'}
    (b : Basis (Fin 2) ℤ U) :
    latticeDet U = ‖(b 0 : E')‖ * ‖(b 1 : E') - (ℝ ∙ (b 0 : E')).starProjection (b 1 : E')‖ := by
  have hg0 : gramSchmidt ℝ (fun i => (b i : E')) 0 = (b 0 : E') := by
    rw [gramSchmidt_def ℝ _ 0, show Finset.Iio (0 : Fin 2) = ∅ from rfl, Finset.sum_empty, sub_zero]
  have hg1 : gramSchmidt ℝ (fun i => (b i : E')) 1 =
      (b 1 : E') - (ℝ ∙ (b 0 : E')).starProjection (b 1 : E') := by
    rw [gramSchmidt_def ℝ _ 1, show Finset.Iio (1 : Fin 2) = {0} from rfl,
      Finset.sum_singleton, hg0]
  have hdet := latticeDet_eq_prod_norm_gramSchmidt b
  rwa [Fin.prod_univ_two, hg0, hg1] at hdet

private theorem normalizedDet_ge_of_finrank_eq_two_isZLattice
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [IsZLattice ℝ L₁] [DiscreteTopology L₂] [IsZLattice ℝ L₂]
    {U : Submodule ℤ (E₁ ⊗[ℝ] E₂)} (hU_le : U ≤ tensorLattice L₁ L₂)
    (hU_rk : finrank ℤ U = 2) :
    minNormalizedDet L₁ * minNormalizedDet L₂ ≤ normalizedDet U := by
  have : DiscreteTopology (tensorLattice L₁ L₂) := discreteTopology_tensorLattice L₁ L₂
  have : DiscreteTopology U := DiscreteTopology.of_subset inferInstance hU_le
  obtain ⟨b, hb0, _, _⟩ := exists_reduced_basis_of_finrank_eq_two hU_rk
  let w₁ : E₁ ⊗[ℝ] E₂ := b 0
  let w₂ : E₁ ⊗[ℝ] E₂ := b 1
  have hw₁_mem : w₁ ∈ tensorLattice L₁ L₂ := hU_le (b 0).property
  have hw₂_mem : w₂ ∈ tensorLattice L₁ L₂ := hU_le (b 1).property
  have hw₁0 : w₁ ≠ 0 := fun h => b.ne_zero 0 (Subtype.ext h)
  have hc_nonneg : 0 ≤ minNormalizedDet L₁ * minNormalizedDet L₂ :=
    mul_nonneg (minNormalizedDet_nonneg L₁) (minNormalizedDet_nonneg L₂)
  have hndU_sq : latticeDet U = normalizedDet U ^ 2 :=
    (normalizedDet_pow_finrank (by omega : 0 < finrank ℤ U)).symm.trans (by rw [hU_rk])
  rw [← sq_le_sq₀ hc_nonneg (normalizedDet_nonneg U), mul_pow, ← hndU_sq]
  have hrk_pos : 1 ≤ evalRank w₁ := Nat.pos_of_ne_zero fun h0 => tensorEval_ne_zero hw₁0
    (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h0))
  rcases eq_or_lt_of_le hrk_pos with hr1 | hr2
  · obtain ⟨v₀, hv₀_mem, u₀, hu₀_mem, hv₀0, hu₀0, hw₁_eq⟩ :=
      pure_tensor_of_evalRank_eq_one L₁ L₂ hw₁_mem hw₁0 hr1.symm
    let g₁ := w₂ - (ℝ ∙ w₁).starProjection w₂
    have hdetU : latticeDet U = ‖w₁‖ * ‖g₁‖ := latticeDet_finrank_two_eq b
    have hli : LinearIndependent ℝ ![w₁, w₂] :=
      (show ![w₁, w₂] = fun i => (b i : E₁ ⊗[ℝ] E₂) from funext fun
        | 0 => rfl | 1 => rfl) ▸ linearIndependent_coe_of_discrete b
    rcases pure_tensor_projection_ne_zero_or_comm hu₀0 hw₁_eq hli with hR₂0 | hR₁0
    · have h1 := (rank_two_sublattice_pure_step L₁ L₂ hv₀_mem hv₀0 hu₀_mem hu₀0 hw₂_mem hR₂0).trans
        (mul_le_mul_of_nonneg_left (norm_lTensor_starProjection_gramSchmidt_le w₁ w₂ hw₁_eq)
          (mul_nonneg (norm_nonneg v₀) (norm_nonneg u₀)))
      rwa [← norm_tmul (𝕜 := ℝ) v₀ u₀, ← hw₁_eq, ← hdetU] at h1
    · let c := (TensorProduct.commIsometry ℝ E₁ E₂).toLinearIsometry
      have hc_mem : c w₂ ∈ tensorLattice L₂ L₁ :=
        map_tensorLattice_commIsometry L₁ L₂ ▸ ⟨w₂, hw₂_mem, rfl⟩
      have h1 := (rank_two_sublattice_pure_step L₂ L₁ hu₀_mem hu₀0 hv₀_mem hv₀0 hc_mem hR₁0).trans
        (mul_le_mul_of_nonneg_left
          (norm_lTensor_starProjection_gramSchmidt_le (c w₁) (c w₂)
            (show c w₁ = u₀ ⊗ₜ[ℝ] v₀ from hw₁_eq ▸ rfl))
          (mul_nonneg (norm_nonneg u₀) (norm_nonneg v₀)))
      rw [norm_sub_starProjection_map_isometry c w₁ w₂, mul_comm ‖u₀‖, ← norm_tmul (𝕜 := ℝ),
        ← hw₁_eq, ← hdetU] at h1
      linarith
  · have hbd :=
      norm_ge_sqrt_mul_minNormalizedDet_of_mem_tensorLattice_isZLattice L₁ L₂ hw₁_mem hw₁0
    have hsq1 : (evalRank w₁ : ℝ) * (minNormalizedDet L₁ ^ 2 * minNormalizedDet L₂ ^ 2) ≤
        minimum U ^ 2 := by
      have hs := (sq_le_sq₀ (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        (minNormalizedDet_nonneg L₁)) (minNormalizedDet_nonneg L₂)) (norm_nonneg w₁)).mpr hbd
      rw [hb0, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_assoc] at hs; exact hs
    have h2 : (2 : ℝ) ≤ evalRank w₁ := by exact_mod_cast hr2
    have hsq2 : minimum U ^ 2 ≤ 2 * latticeDet U := (gauss_two_dim_minimum_sq_le hU_rk).2.trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
        (latticeDet_nonneg U))
    nlinarith [sq_nonneg (minNormalizedDet L₁ * minNormalizedDet L₂)]

/-- General rank-2 tensor sublattice bound ([deShalitParzanchevski2012]): for any discrete
lattices `L₁, L₂` and any rank-2 sublattice `U ≤ tensorLattice L₁ L₂`,
`nd_min L₁ * nd_min L₂ ≤ nd U`. -/
theorem normalizedDet_ge_of_finrank_eq_two (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂]
    {U : Submodule ℤ (E₁ ⊗[ℝ] E₂)} (hU_le : U ≤ tensorLattice L₁ L₂)
    (hU_rk : finrank ℤ U = 2) :
    minNormalizedDet L₁ * minNormalizedDet L₂ ≤ normalizedDet U := by
  have hU_ne : U ≠ ⊥ := fun h => by rw [h, finrank_bot] at hU_rk; omega
  have hL₁_ne : L₁ ≠ ⊥ := fun h => by
    rw [h, tensorLattice_bot_left, le_bot_iff] at hU_le; exact hU_ne hU_le
  have hL₂_ne : L₂ ≠ ⊥ := fun h => by
    rw [h, tensorLattice_bot_right, le_bot_iff] at hU_le; exact hU_ne hU_le
  set V₁ := Submodule.span ℝ (L₁ : Set E₁)
  set V₂ := Submodule.span ℝ (L₂ : Set E₂)
  let R₁ := restrictToSpan L₁
  let R₂ := restrictToSpan L₂
  have : DiscreteTopology R₁ := discreteTopology_restrictToSpan L₁
  have : IsZLattice ℝ R₁ := isZLattice_restrictToSpan L₁
  have : DiscreteTopology R₂ := discreteTopology_restrictToSpan L₂
  have : IsZLattice ℝ R₂ := isZLattice_restrictToSpan L₂
  let ι := TensorProduct.mapInclIsometry V₁ V₂
  have himg_T : (tensorLattice R₁ R₂).map (ι.toLinearMap.restrictScalars ℤ) =
      tensorLattice L₁ L₂ := map_tensorLattice_restrictToSpan L₁ L₂
  let U' := U.comap (ι.toLinearMap.restrictScalars ℤ) ⊓ tensorLattice R₁ R₂
  have hU'_le : U' ≤ tensorLattice R₁ R₂ := inf_le_right
  have hU'_map : U'.map (ι.toLinearMap.restrictScalars ℤ) = U := by
    refine le_antisymm ?_ fun w hw => ?_
    · rintro _ ⟨w', ⟨hw', _⟩, rfl⟩; exact hw'
    · obtain ⟨w', hw'T, rfl⟩ := himg_T ▸ hU_le hw
      exact ⟨w', ⟨hw, hw'T⟩, rfl⟩
  have : DiscreteTopology (tensorLattice R₁ R₂) := discreteTopology_tensorLattice R₁ R₂
  have : DiscreteTopology U' := DiscreteTopology.of_subset inferInstance hU'_le
  have hU'_rk : finrank ℤ U' = 2 := by
    rw [← finrank_map_isometry ι U', hU'_map, hU_rk]
  have hmin1 : minNormalizedDet R₁ = minNormalizedDet L₁ :=
    minNormalizedDet_restrictToSpan L₁ hL₁_ne
  have hmin2 : minNormalizedDet R₂ = minNormalizedDet L₂ :=
    minNormalizedDet_restrictToSpan L₂ hL₂_ne
  have hndU : normalizedDet U' = normalizedDet U := by
    rw [← hU'_map]; exact (normalizedDet_map_isometry ι U').symm
  change minNormalizedDet L₁ * minNormalizedDet L₂ ≤ normalizedDet U
  rw [← hmin1, ← hmin2, ← hndU]
  exact normalizedDet_ge_of_finrank_eq_two_isZLattice R₁ R₂ hU'_le hU'_rk

end GaussAndRankTwo

/-! ### 6. Duality transfer and rank-2 factor tensor bounds (`Bost2001`, `GaudronRemond2013`) -/

section DualityAndRankTwoFactor

variable {E E₁ E₂ : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]

/-- Duality transfer inequality: if every sublattice `W ≤ Γ*` of rank `k = rk Γ - rk U` has
`c ≤ nd W`, then `nd(Γ)^(rk Γ) * c^k ≤ det U`. -/
theorem normalizedDet_ge_of_duality
    (Γ : Submodule ℤ E) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    {U : Submodule ℤ E} (hU : U ≤ Γ) (hrk_lt : finrank ℤ U < finrank ℤ Γ)
    {c : ℝ} (hc : 0 ≤ c)
    (hdual : ∀ W ≤ LinearMap.BilinForm.dualSubmodule (innerₗ E) Γ,
      finrank ℤ W = finrank ℤ Γ - finrank ℤ U → c ≤ normalizedDet W) :
    normalizedDet Γ ^ finrank ℤ Γ * c ^ (finrank ℤ Γ - finrank ℤ U) ≤ latticeDet U := by
  set D := LinearMap.BilinForm.dualSubmodule (innerₗ E) Γ
  set W := D ⊓ (Submodule.span ℝ (U : Set E))ᗮ.restrictScalars ℤ
  have : DiscreteTopology D := discreteTopology_dualSubmodule Γ
  have : IsZLattice ℝ D := isZLattice_dualSubmodule Γ
  have : DiscreteTopology U := DiscreteTopology.of_subset inferInstance hU
  have : DiscreteTopology W := DiscreteTopology.of_subset inferInstance inf_le_left
  have hU_dual : U ≤ LinearMap.BilinForm.dualSubmodule (innerₗ E) D := by
    rwa [dualSubmodule_dualSubmodule Γ]
  have hsum := finrank_inf_orthogonal_add (Γ := D) (V := U) hU_dual
  change finrank ℤ W + finrank ℤ U = finrank ℝ E at hsum
  have hΓ_dim : finrank ℤ Γ = finrank ℝ E := by
    rw [finrank_eq_finrank_span Γ, IsZLattice.span_top, finrank_top]
  have hrkW : finrank ℤ W = finrank ℤ Γ - finrank ℤ U := by omega
  have hrkW_pos : 0 < finrank ℤ W := by omega
  have hW0 : W ≠ ⊥ := fun h => by rw [h, finrank_bot] at hrkW_pos; omega
  have hinf := latticeDet_inf_orthogonal_le_mul (Γ := D) (V := U) hU_dual
  have hndW : c ^ (finrank ℤ Γ - finrank ℤ U) ≤ latticeDet W := by
    calc c ^ (finrank ℤ Γ - finrank ℤ U)
        ≤ normalizedDet W ^ (finrank ℤ Γ - finrank ℤ U) :=
          pow_le_pow_left₀ hc (hdual W inf_le_left hrkW) _
      _ = latticeDet W := by
          rw [← hrkW]; exact normalizedDet_pow_finrank hrkW_pos
  have hΓ_pos : 0 < finrank ℤ Γ := by omega
  have hNontriv : Nontrivial E := by
    have : 0 < finrank ℝ E := hΓ_dim ▸ hΓ_pos
    exact Module.nontrivial_of_finrank_pos this
  calc normalizedDet Γ ^ finrank ℤ Γ * c ^ (finrank ℤ Γ - finrank ℤ U)
      = latticeDet Γ * c ^ (finrank ℤ Γ - finrank ℤ U) := by
          rw [normalizedDet_pow_finrank hΓ_pos]
    _ ≤ latticeDet Γ * latticeDet W := mul_le_mul_of_nonneg_left hndW (latticeDet_nonneg Γ)
    _ ≤ latticeDet Γ * (latticeDet D * latticeDet U) :=
          mul_le_mul_of_nonneg_left hinf (latticeDet_nonneg Γ)
    _ = (latticeDet Γ * (latticeDet Γ)⁻¹) * latticeDet U := by
          rw [latticeDet_dualSubmodule Γ]; ring
    _ = latticeDet U := by rw [mul_inv_cancel₀ (latticeDet_pos Γ).ne', one_mul]

/-- Corank transfer for semistability: if every rank-`(rk Γ - rk U)` sublattice of `Γ*`
has `nd W ≥ (nd Γ)⁻¹`, then `nd Γ ≤ nd U`. -/
theorem normalizedDet_ge_of_corank
    (Γ : Submodule ℤ E) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    {U : Submodule ℤ E} (hU : U ≤ Γ) (hU0 : U ≠ ⊥) (hrk_lt : finrank ℤ U < finrank ℤ Γ)
    (hdual : ∀ W ≤ LinearMap.BilinForm.dualSubmodule (innerₗ E) Γ,
      finrank ℤ W = finrank ℤ Γ - finrank ℤ U → (normalizedDet Γ)⁻¹ ≤ normalizedDet W) :
    normalizedDet Γ ≤ normalizedDet U := by
  have : DiscreteTopology U := DiscreteTopology.of_subset inferInstance hU
  have hΓ_ne : Γ ≠ ⊥ := fun h => hU0 (le_bot_iff.mp (h ▸ hU))
  have hΓ_pos : 0 < normalizedDet Γ := normalizedDet_pos hΓ_ne
  have hU_pos : 0 < finrank ℤ U := finrank_pos_of_ne_bot hU0
  have hpow := normalizedDet_ge_of_duality Γ hU hrk_lt (inv_nonneg.mpr hΓ_pos.le) hdual
  have hadd : finrank ℤ U + (finrank ℤ Γ - finrank ℤ U) = finrank ℤ Γ :=
    Nat.add_sub_of_le hrk_lt.le
  have hpow_split : normalizedDet Γ ^ finrank ℤ Γ =
      normalizedDet Γ ^ finrank ℤ U * normalizedDet Γ ^ (finrank ℤ Γ - finrank ℤ U) := by
    conv_lhs => rw [← hadd, pow_add]
  have hEq : normalizedDet Γ ^ finrank ℤ Γ * (normalizedDet Γ)⁻¹ ^ (finrank ℤ Γ - finrank ℤ U) =
      normalizedDet Γ ^ finrank ℤ U := by
    rw [hpow_split, mul_assoc, ← mul_pow, mul_inv_cancel₀ hΓ_pos.ne', one_pow, mul_one]
  rw [hEq, ← normalizedDet_pow_finrank hU_pos] at hpow
  exact (pow_le_pow_iff_left₀ hΓ_pos.le (normalizedDet_nonneg U) hU_pos.ne').mp hpow

/-- For a discrete rank-2 lattice `L`, strict instability `nd_min L < nd L` forces `nd_min L`
to be attained at the first minimum `λ₁(L)`. -/
theorem minNormalizedDet_eq_minimum_of_finrank_eq_two_lt {L : Submodule ℤ E}
    [DiscreteTopology L] (hL : finrank ℤ L = 2) (hlt : minNormalizedDet L < normalizedDet L) :
    minNormalizedDet L = minimum L := by
  have hL0 : L ≠ ⊥ := fun h => by rw [h, finrank_bot] at hL; omega
  have hrk1_ge : ∀ U ≤ L, U ≠ ⊥ → finrank ℤ U = 1 → minimum L ≤ normalizedDet U := by
    intro U hUL hU0 hU_rk
    have : DiscreteTopology U := DiscreteTopology.of_subset inferInstance hUL
    let bU := (discreteFinBasis U).reindex (finCongr hU_rk)
    let v : E := bU 0
    have hv_mem : v ∈ L := hUL (bU 0).property
    have hv0 : v ≠ 0 := fun h => bU.ne_zero 0 (Subtype.ext h)
    have hU_eq : U = Submodule.span ℤ {v} := by
      refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (bU 0).property))
      intro x hx
      have hsum := congrArg U.subtype (bU.sum_repr ⟨x, hx⟩).symm
      simp only [Fin.sum_univ_one, map_zsmul, Submodule.coe_subtype] at hsum
      exact Submodule.mem_span_singleton.mpr ⟨bU.repr ⟨x, hx⟩ 0, hsum.symm⟩
    rw [hU_eq, normalizedDet_span_singleton hv0]
    exact minimum_le_norm hv_mem hv0
  have hrk2_ge : ∀ U ≤ L, finrank ℤ U = 2 → normalizedDet L ≤ normalizedDet U := by
    intro U hUL hU_rk
    have : DiscreteTopology U := DiscreteTopology.of_subset inferInstance hUL
    have hdet_le := latticeDet_le_of_le_of_finrank_eq hUL (hU_rk.trans hL.symm)
    have h1 : normalizedDet L ^ 2 = latticeDet L := by
      have h := normalizedDet_pow_finrank (by omega : 0 < finrank ℤ L); rwa [hL] at h
    have h2 : normalizedDet U ^ 2 = latticeDet U := by
      have h := normalizedDet_pow_finrank (by omega : 0 < finrank ℤ U); rwa [hU_rk] at h
    exact (sq_le_sq₀ (normalizedDet_nonneg L) (normalizedDet_nonneg U)).mp (by linarith)
  have hne : (normalizedDet '' {U : Submodule ℤ E | U ≤ L ∧ U ≠ ⊥}).Nonempty :=
    ⟨normalizedDet L, L, ⟨le_rfl, hL0⟩, rfl⟩
  have hmin_lt_nd : minimum L < normalizedDet L := by
    rw [minNormalizedDet_eq] at hlt
    obtain ⟨_, ⟨W, ⟨hWL, hW0⟩, rfl⟩, hW_lt⟩ := exists_lt_of_csInf_lt hne hlt
    have : DiscreteTopology W := DiscreteTopology.of_subset inferInstance hWL
    have hW_pos : 0 < finrank ℤ W := finrank_pos_of_ne_bot hW0
    have hW_le : finrank ℤ W ≤ 2 := (Submodule.finrank_mono hWL).trans_eq hL
    have hW_ne2 : finrank ℤ W ≠ 2 := fun h2 => not_le_of_gt hW_lt (hrk2_ge W hWL h2)
    have hW1 : finrank ℤ W = 1 := by omega
    exact (hrk1_ge W hWL hW0 hW1).trans_lt hW_lt
  refine le_antisymm (minNormalizedDet_le_minimum hL0) ?_
  rw [minNormalizedDet_eq]
  refine le_csInf hne ?_
  rintro _ ⟨U, ⟨hUL, hU0⟩, rfl⟩
  have : DiscreteTopology U := DiscreteTopology.of_subset inferInstance hUL
  have hU_rk_pos : 0 < finrank ℤ U := finrank_pos_of_ne_bot hU0
  have hU_rk_le : finrank ℤ U ≤ 2 := (Submodule.finrank_mono hUL).trans_eq hL
  interval_cases hU_rk : finrank ℤ U
  · exact hrk1_ge U hUL hU0 hU_rk
  · exact hmin_lt_nd.le.trans (hrk2_ge U hUL hU_rk)

end DualityAndRankTwoFactor

section RankTwoFactor

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]

private theorem tensorLattice_rTensor_proj_eq
    (K₁ : Submodule ℤ E₁) (R₂ : Submodule ℤ E₂)
    [DiscreteTopology R₂] [IsZLattice ℝ R₂]
    {v₁ : E₁} (hK₁ : K₁ = Submodule.span ℤ {v₁}) :
    let W := Submodule.span ℝ (tensorLattice K₁ R₂ : Set (E₁ ⊗[ℝ] E₂))
    let P₁perp : E₁ →ₗ[ℝ] E₁ := (ℝ ∙ v₁)ᗮ.starProjection
    ∀ w : E₁ ⊗[ℝ] E₂, Wᗮ.starProjection w = LinearMap.rTensor E₂ P₁perp w := by
  intro W P₁perp w
  let P₁ : E₁ →ₗ[ℝ] E₁ := (ℝ ∙ v₁).starProjection
  let π := LinearMap.rTensor E₂ P₁
  let πperp := LinearMap.rTensor E₂ P₁perp
  have hπ_mem : π w ∈ W := by
    refine TensorProduct.inductionOn w (fun x y => ?_)
      (fun a b ha hb => map_add π a b ▸ Submodule.add_mem _ ha hb)
    obtain ⟨r, hr⟩ :=
      Submodule.mem_span_singleton.mp (Submodule.starProjection_apply_mem (ℝ ∙ v₁) x)
    rw [LinearMap.rTensor_tmul, show P₁ x = r • v₁ from hr.symm, smul_tmul]
    have hy : y ∈ Submodule.span ℝ (R₂ : Set E₂) :=
      IsZLattice.span_top (K := ℝ) (L := R₂) ▸ Submodule.mem_top
    refine Submodule.span_induction (p := fun z _ => v₁ ⊗ₜ[ℝ] z ∈ W)
      (fun z hz => Submodule.subset_span (tmul_mem_tensorLattice
        (hK₁ ▸ Submodule.mem_span_singleton_self v₁) hz))
      (by simp)
      (fun _ _ _ _ ha hb => by simpa [tmul_add] using Submodule.add_mem _ ha hb)
      (fun c _ _ ha => by simpa [tmul_smul] using Submodule.smul_mem _ c ha)
      (Submodule.smul_mem _ r hy)
  have hπ_orth_lat : ∀ u ∈ tensorLattice K₁ R₂, ⟪u, πperp w⟫_ℝ = 0 := fun u hu => by
    refine Submodule.span_induction (p := fun u _ => ⟪u, πperp w⟫_ℝ = 0)
      (fun _ hab => by
        obtain ⟨a, ha, b, _, rfl⟩ := hab
        refine TensorProduct.inductionOn w (fun x y => ?_)
          (fun p q hp hq => by rw [map_add, inner_add_right, hp, hq, add_zero])
        rw [LinearMap.rTensor_tmul, TensorProduct.inner_tmul]
        have ha_span : a ∈ ℝ ∙ v₁ := by
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hK₁ ▸ ha)
          rw [← Int.cast_smul_eq_zsmul ℝ]
          exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v₁)
        have h0 : ⟪a, P₁perp x⟫_ℝ = 0 :=
          (Submodule.starProjection_apply_mem (ℝ ∙ v₁)ᗮ x) a ha_span
        rw [h0, zero_mul])
      (inner_zero_left _)
      (fun _ _ _ _ ha hb => by rw [inner_add_left, ha, hb, add_zero])
      (fun (c : ℤ) _ _ ha => by
        rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, ha, mul_zero]) hu
  have hπ_orth : ∀ u ∈ W, ⟪u, πperp w⟫_ℝ = 0 := fun u hu =>
    Submodule.span_induction (p := fun u _ => ⟪u, πperp w⟫_ℝ = 0)
      (fun x hx => hπ_orth_lat x hx) (inner_zero_left _)
      (fun _ _ _ _ ha hb => by rw [inner_add_left, ha, hb, add_zero])
      (fun c _ _ ha => by rw [real_inner_smul_left, ha, mul_zero]) hu
  have hsplit : π w + πperp w = w := by
    refine TensorProduct.inductionOn w (fun x y => ?_)
      (fun a b ha hb => by rw [map_add, map_add, add_add_add_comm, ha, hb])
    rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, ← TensorProduct.add_tmul]
    change ((ℝ ∙ v₁).starProjection x + (ℝ ∙ v₁)ᗮ.starProjection x) ⊗ₜ[ℝ] y = x ⊗ₜ[ℝ] y
    rw [Submodule.starProjection_add_starProjection_orthogonal (K := ℝ ∙ v₁) x]
  have hkill : Wᗮ.starProjection (π w) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff Wᗮ).mpr
      ((Submodule.orthogonal_orthogonal W).symm ▸ hπ_mem)
  have hkeep : Wᗮ.starProjection (πperp w) = πperp w :=
    Submodule.starProjection_eq_self_iff.mpr ((Submodule.mem_orthogonal W _).mpr hπ_orth)
  conv_lhs => rw [← hsplit, map_add, hkill, zero_add, hkeep]

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
/-- Image of `tensorLattice R₁ R₂` under `P ⊗ id` lies in `tensorLattice Q₁ R₂`. -/
private theorem rTensor_mem_tensorLattice_quotient {R₁ : Submodule ℤ E₁} {R₂ : Submodule ℤ E₂}
    {P : E₁ →ₗ[ℝ] E₁} {Q₁ : Submodule ℤ E₁} (hQ : R₁.map (P.restrictScalars ℤ) ≤ Q₁)
    {w : E₁ ⊗[ℝ] E₂} (hw : w ∈ tensorLattice R₁ R₂) :
    LinearMap.rTensor E₂ P w ∈ tensorLattice Q₁ R₂ := by
  refine Submodule.span_induction
    (p := fun u _ => LinearMap.rTensor E₂ P u ∈ tensorLattice Q₁ R₂)
    (fun _ h => by
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      rw [LinearMap.rTensor_tmul]
      exact tmul_mem_tensorLattice (hQ ⟨x, hx, rfl⟩) hy)
    (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun (k : ℤ) _ _ ha => by rw [map_zsmul]; exact Submodule.smul_mem _ k ha) hw

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
/-- Any element of `tensorLattice R₁ R₂` expands as `v₁ ⊗ₜ y₁ + v₂ ⊗ₜ y₂` when `R₁` is
generated by `{v₁, v₂}`. -/
theorem mem_tensorLattice_pair_span {R₁ : Submodule ℤ E₁} {R₂ : Submodule ℤ E₂}
    {v₁ v₂ : E₁} (hR₁ : ∀ x ∈ R₁, ∃ c₁ c₂ : ℤ, x = c₁ • v₁ + c₂ • v₂)
    {w : E₁ ⊗[ℝ] E₂} (hw : w ∈ tensorLattice R₁ R₂) :
    ∃ y₁ ∈ R₂, ∃ y₂ ∈ R₂, w = v₁ ⊗ₜ[ℝ] y₁ + v₂ ⊗ₜ[ℝ] y₂ := by
  refine Submodule.span_induction
    (p := fun u _ => ∃ y₁ ∈ R₂, ∃ y₂ ∈ R₂, u = v₁ ⊗ₜ[ℝ] y₁ + v₂ ⊗ₜ[ℝ] y₂)
    (fun _ hxy => by
      obtain ⟨x, hx, y, hy, rfl⟩ := hxy
      obtain ⟨c₁, c₂, rfl⟩ := hR₁ x hx
      exact ⟨c₁ • y, R₂.smul_mem c₁ hy, c₂ • y, R₂.smul_mem c₂ hy, by
        simp only [← Int.cast_smul_eq_zsmul ℝ, add_tmul, smul_tmul, tmul_smul]⟩)
    ⟨0, R₂.zero_mem, 0, R₂.zero_mem, by rw [tmul_zero, tmul_zero, add_zero]⟩
    (fun _ _ _ _ ⟨a₁, ha₁, a₂, ha₂, hA⟩ ⟨b₁, hb₁, b₂, hb₂, hB⟩ => ⟨a₁ + b₁, R₂.add_mem ha₁ hb₁,
      a₂ + b₂, R₂.add_mem ha₂ hb₂, by rw [hA, hB, tmul_add, tmul_add]; abel⟩)
    (fun (k : ℤ) _ _ ⟨a₁, ha₁, a₂, ha₂, hA⟩ => ⟨k • a₁, R₂.smul_mem k ha₁, k • a₂,
      R₂.smul_mem k ha₂, by rw [hA]; simp_rw [smul_add, ← Int.cast_smul_eq_zsmul ℝ, tmul_smul]⟩)
    hw

private theorem tensorLattice_rTensor_isSaturated
    (R₁ : Submodule ℤ E₁) (R₂ : Submodule ℤ E₂)
    [DiscreteTopology R₁] [DiscreteTopology R₂] [IsZLattice ℝ R₂]
    {v₁ : E₁} (hv₁0 : v₁ ≠ 0)
    (hK₁_eq : R₁ ⊓ (ℝ ∙ v₁).restrictScalars ℤ = Submodule.span ℤ {v₁})
    (hQ₁_rk : finrank ℤ (quotientLattice (R₁ ⊓ (ℝ ∙ v₁).restrictScalars ℤ) R₁) = 1) :
    let K₁ := R₁ ⊓ (ℝ ∙ v₁).restrictScalars ℤ
    let Q₁ := quotientLattice K₁ R₁
    IsSaturated (tensorLattice K₁ R₂) (tensorLattice R₁ R₂) ∧
      quotientLattice (tensorLattice K₁ R₂) (tensorLattice R₁ R₂) = tensorLattice Q₁ R₂ := by
  intro K₁ Q₁
  have : DiscreteTopology Q₁ := discreteTopology_quotientLattice (inf_le_left : K₁ ≤ R₁)
  let P₁perp : E₁ →ₗ[ℝ] E₁ := (ℝ ∙ v₁)ᗮ.starProjection
  let πperp := LinearMap.rTensor E₂ P₁perp
  let W := Submodule.span ℝ (tensorLattice K₁ R₂ : Set (E₁ ⊗[ℝ] E₂))
  have hproj_eq : ∀ w : E₁ ⊗[ℝ] E₂, Wᗮ.starProjection w = πperp w :=
    tensorLattice_rTensor_proj_eq K₁ R₂ hK₁_eq
  let bQ₁ : Basis (Fin 1) ℤ Q₁ := (discreteFinBasis Q₁).reindex (finCongr hQ₁_rk)
  have hspanK₁ : Submodule.span ℝ (K₁ : Set E₁) = ℝ ∙ v₁ :=
    (congrArg (fun x : Submodule ℤ E₁ => Submodule.span ℝ (x : Set E₁)) hK₁_eq).trans
      (Submodule.span_span_of_tower ℤ ℝ _)
  have hQ₁_eq : Q₁ = R₁.map (P₁perp.restrictScalars ℤ) := by
    change R₁.map (((Submodule.span ℝ (K₁ : Set E₁))ᗮ.starProjection :
      E₁ →ₗ[ℝ] E₁).restrictScalars ℤ) = _
    rw [hspanK₁]
  obtain ⟨v₂, hv₂_mem, hv₂_proj⟩ : ∃ y ∈ R₁, P₁perp y = (bQ₁ 0 : E₁) := hQ₁_eq.le (bQ₁ 0).property
  have hv₁_mem : v₁ ∈ R₁ := (hK₁_eq.symm.le (Submodule.mem_span_singleton_self v₁)).1
  obtain ⟨bR, hbR0, hbR1⟩ :=
    basis_pair_of_quotient_singleton R₁ hv₁_mem hv₁0 hv₂_mem hK₁_eq hQ₁_rk hv₂_proj 0
  have hR₁_split : ∀ x ∈ R₁, ∃ c₁ c₂ : ℤ, x = c₁ • v₁ + c₂ • v₂ := fun x hx =>
    ⟨bR.repr ⟨x, hx⟩ 0, bR.repr ⟨x, hx⟩ 1, by
      simpa only [Fin.sum_univ_two, map_add, map_zsmul, Submodule.coe_subtype, hbR0, hbR1,
        zero_smul, sub_zero] using congrArg R₁.subtype (bR.sum_repr ⟨x, hx⟩).symm⟩
  refine ⟨⟨Submodule.span_le.mpr (by
      rintro _ ⟨x, hx, y, hy, rfl⟩; exact tmul_mem_tensorLattice hx.1 hy),
    fun w hw hwW => ?_⟩, ?_⟩
  · obtain ⟨y₁, hy₁, y₂, hy₂, hw_eq⟩ := mem_tensorLattice_pair_span hR₁_split hw
    have hP0 : πperp w = 0 := hproj_eq w ▸
      (Submodule.starProjection_apply_eq_zero_iff Wᗮ).mpr
        ((Submodule.orthogonal_orthogonal W).symm ▸ hwW)
    have hPv₁ : P₁perp v₁ = 0 := (Submodule.starProjection_apply_eq_zero_iff (ℝ ∙ v₁)ᗮ).mpr
      ((Submodule.orthogonal_orthogonal (ℝ ∙ v₁)).symm ▸ Submodule.mem_span_singleton_self v₁)
    have hP_eq : πperp w = (bQ₁ 0 : E₁) ⊗ₜ[ℝ] y₂ := by
      rw [hw_eq, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, hPv₁, zero_tmul,
        zero_add, hv₂_proj]
    have hy₂0 : y₂ = 0 := norm_eq_zero.mp (((mul_eq_zero.mp (by
      rw [← TensorProduct.norm_tmul (𝕜 := ℝ), ← hP_eq, hP0, norm_zero])).resolve_left
      (norm_ne_zero_iff.mpr fun h => bQ₁.ne_zero 0 (Subtype.ext h))))
    rw [hw_eq, hy₂0, tmul_zero, add_zero]
    exact tmul_mem_tensorLattice
      (by dsimp only [K₁]; rw [hK₁_eq]; exact Submodule.mem_span_singleton_self v₁) hy₁
  · refine le_antisymm ?_ (Submodule.span_le.mpr fun _ h => by
      obtain ⟨_, ⟨x, hx, rfl⟩, y, hy, rfl⟩ := h
      refine ⟨x ⊗ₜ[ℝ] y, tmul_mem_tensorLattice hx hy, ?_⟩
      change Wᗮ.starProjection (x ⊗ₜ[ℝ] y) = _
      rw [hproj_eq, LinearMap.rTensor_tmul]
      simp only [P₁perp, hspanK₁]; rfl)
    rintro _ ⟨w, hw, rfl⟩
    change Wᗮ.starProjection w ∈ tensorLattice Q₁ R₂
    rw [hproj_eq w]
    exact rTensor_mem_tensorLattice_quotient hQ₁_eq.symm.le hw

private theorem bost_tensor_rank_two_isZLattice_step
    (R₁ : Submodule ℤ E₁) (R₂ : Submodule ℤ E₂)
    [DiscreteTopology R₁] [DiscreteTopology R₂] [IsZLattice ℝ R₂]
    (hR₁ : finrank ℤ R₁ = 2) (hR₂ : R₂ ≠ ⊥)
    {c : ℝ} (hc : 0 ≤ c)
    (hc_left : c ≤ minimum R₁ * minNormalizedDet R₂)
    (hc_right : c ≤ (normalizedDet R₁ ^ 2 / minimum R₁) * minNormalizedDet R₂) :
    c ≤ minNormalizedDet (tensorLattice R₁ R₂) := by
  have hTR_ne : tensorLattice R₁ R₂ ≠ ⊥ := fun h => by
    have hpos : 0 < finrank ℤ (tensorLattice R₁ R₂) := by
      rw [finrank_tensorLattice R₁ R₂, hR₁]
      exact Nat.mul_pos (by omega) (finrank_pos_of_ne_bot hR₂)
    rw [h, finrank_bot] at hpos; exact hpos.false
  have : DiscreteTopology (tensorLattice R₁ R₂) := discreteTopology_tensorLattice R₁ R₂
  have hR₁0 : R₁ ≠ ⊥ := fun h => by rw [h, finrank_bot] at hR₁; omega
  obtain ⟨v₁, hv₁_mem, hv₁0, hv₁_min⟩ := exists_norm_eq_minimum hR₁0
  let K₁ := R₁ ⊓ (ℝ ∙ v₁).restrictScalars ℤ
  let Q₁ := quotientLattice K₁ R₁
  have hK₁_sat : IsSaturated K₁ R₁ := isSaturated_inf R₁ (ℝ ∙ v₁)
  have : DiscreteTopology K₁ := DiscreteTopology.of_subset inferInstance inf_le_left
  have : DiscreteTopology Q₁ := discreteTopology_quotientLattice hK₁_sat.1
  have hK₁_eq : K₁ = Submodule.span ℤ {v₁} :=
    inf_span_singleton_eq_of_minimum R₁ hv₁_mem hv₁0 hv₁_min
  have hK₁_rk : finrank ℤ K₁ = 1 := finrank_inf_singleton_eq_one R₁ hv₁_mem hv₁0
  have hQ₁_rk : finrank ℤ Q₁ = 1 := by
    have hadd := finrank_span_add_quotientLattice hK₁_sat.1
    rw [← finrank_eq_finrank_span K₁, ← finrank_eq_finrank_span Q₁,
      ← finrank_eq_finrank_span R₁] at hadd
    omega
  have hdet_KQ : latticeDet K₁ * latticeDet Q₁ = latticeDet R₁ :=
    (latticeDet_eq_mul_of_isSaturated hK₁_sat).symm
  have hdetK₁ : latticeDet K₁ = ‖v₁‖ := by
    rw [hK₁_eq, ← (normalizedDet_eq_of_finrank_eq_one (hK₁_eq ▸ hK₁_rk)),
      normalizedDet_span_singleton hv₁0]
  have hmndK₁ : minNormalizedDet K₁ = ‖v₁‖ :=
    (minNormalizedDet_eq_latticeDet_of_finrank_eq_one hK₁_rk).trans hdetK₁
  have hmndQ₁ : minNormalizedDet Q₁ = normalizedDet R₁ ^ 2 / minimum R₁ := by
    rw [minNormalizedDet_eq_latticeDet_of_finrank_eq_one hQ₁_rk, ← hv₁_min]
    have hdetR : latticeDet R₁ = normalizedDet R₁ ^ 2 := by
      rw [← hR₁]; exact (normalizedDet_pow_finrank (by omega : 0 < finrank ℤ R₁)).symm
    rw [eq_div_iff (norm_pos_iff.mpr hv₁0).ne', mul_comm, ← hdetK₁, hdet_KQ, hdetR]
  obtain ⟨hΛ_sat, hQ_eq⟩ := tensorLattice_rTensor_isSaturated R₁ R₂ hv₁0 hK₁_eq hQ₁_rk
  refine le_minNormalizedDet_of_isSaturated_quotient hTR_ne hΛ_sat hc ?_ ?_
  · intro _; rw [minNormalizedDet_tensorLattice_rank_one_left K₁ R₂ hK₁_rk hR₂, hmndK₁, hv₁_min]
    exact hc_left
  · intro _; rw [hQ_eq, minNormalizedDet_tensorLattice_rank_one_left Q₁ R₂ hQ₁_rk hR₂, hmndQ₁]
    exact hc_right

/-- Saturated splitting step for rank-2 `L₁` tensor `L₂` along a shortest primitive vector `v₁`. -/
private theorem bost_tensor_rank_two_saturated_step
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂]
    (hL₁ : finrank ℤ L₁ = 2) (hL₂ : L₂ ≠ ⊥)
    {c : ℝ} (hc : 0 ≤ c)
    (hc_left : c ≤ minimum L₁ * minNormalizedDet L₂)
    (hc_right : c ≤ (normalizedDet L₁ ^ 2 / minimum L₁) * minNormalizedDet L₂) :
    c ≤ minNormalizedDet (tensorLattice L₁ L₂) := by
  let R₁ := restrictToSpan L₁
  let R₂ := restrictToSpan L₂
  have : DiscreteTopology R₁ := discreteTopology_restrictToSpan L₁
  have : IsZLattice ℝ R₁ := isZLattice_restrictToSpan L₁
  have : DiscreteTopology R₂ := discreteTopology_restrictToSpan L₂
  have : IsZLattice ℝ R₂ := isZLattice_restrictToSpan L₂
  have hR₁_rk : finrank ℤ R₁ = 2 := (finrank_restrictToSpan L₁).trans hL₁
  have hR₂0 : R₂ ≠ ⊥ := (restrictToSpan_ne_bot_iff L₂).mpr hL₂
  let ι := TensorProduct.mapInclIsometry (Submodule.span ℝ (L₁ : Set E₁))
    (Submodule.span ℝ (L₂ : Set E₂))
  have hTR_ne : tensorLattice R₁ R₂ ≠ ⊥ := fun h => by
    have hpos : 0 < finrank ℤ (tensorLattice R₁ R₂) := by
      rw [finrank_tensorLattice R₁ R₂, hR₁_rk]
      exact Nat.mul_pos (by omega) (finrank_pos_of_ne_bot hR₂0)
    rw [h, finrank_bot] at hpos; exact hpos.false
  have : DiscreteTopology (tensorLattice R₁ R₂) := discreteTopology_tensorLattice R₁ R₂
  rw [← map_tensorLattice_restrictToSpan L₁ L₂,
    minNormalizedDet_map_isometry ι (tensorLattice R₁ R₂) hTR_ne]
  rw [← minimum_restrictToSpan L₁, ← minNormalizedDet_restrictToSpan L₂ hL₂] at hc_left
  rw [← normalizedDet_restrictToSpan L₁, ← minimum_restrictToSpan L₁,
    ← minNormalizedDet_restrictToSpan L₂ hL₂] at hc_right
  exact bost_tensor_rank_two_isZLattice_step R₁ R₂ hR₁_rk hR₂0 hc hc_left hc_right

/-- Exact tensor-product semistability when a rank-2 factor is unstable (`GaudronRemond2013`):
if `rk L₁ = 2`, `L₂ ≠ ⊥`, and `nd_min L₁ < nd L₁` (or more generally `λ₁(L₁) ≤ nd L₁`), then
`nd_min(L₁ ⊗ L₂) = nd_min L₁ * nd_min L₂`. -/
theorem bost_tensor_rank_two_unstable_of_minimum_le
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂]
    (hL₁ : finrank ℤ L₁ = 2) (hL₂ : L₂ ≠ ⊥) (hle : minimum L₁ ≤ normalizedDet L₁) :
    minNormalizedDet (tensorLattice L₁ L₂) = minNormalizedDet L₁ * minNormalizedDet L₂ := by
  have hL₁0 : L₁ ≠ ⊥ := fun h => by rw [h, finrank_bot] at hL₁; omega
  have hmnd_eq_min : minNormalizedDet L₁ = minimum L₁ := by
    rcases lt_or_eq_of_le (minNormalizedDet_le_minimum hL₁0) with hlt | heq
    · exact minNormalizedDet_eq_minimum_of_finrank_eq_two_lt hL₁ (hlt.trans_le hle)
    · exact heq
  refine le_antisymm (minNormalizedDet_tensorLattice_le hL₁0 hL₂) ?_
  have hmin_pos : 0 < minimum L₁ := by
    have : 0 < minNormalizedDet L₁ := minNormalizedDet_pos hL₁0
    linarith [minNormalizedDet_le_minimum hL₁0]
  have hleft : minNormalizedDet L₁ * minNormalizedDet L₂ ≤ minimum L₁ * minNormalizedDet L₂ := by
    rw [hmnd_eq_min]
  have hright : minNormalizedDet L₁ * minNormalizedDet L₂ ≤
      (normalizedDet L₁ ^ 2 / minimum L₁) * minNormalizedDet L₂ := by
    have hdiv : minimum L₁ ≤ normalizedDet L₁ ^ 2 / minimum L₁ := by
      rw [le_div_iff₀ hmin_pos, ← sq]
      exact (sq_le_sq₀ (minimum_nonneg L₁) (normalizedDet_nonneg L₁)).mpr hle
    rw [hmnd_eq_min]
    exact mul_le_mul_of_nonneg_right hdiv (minNormalizedDet_nonneg L₂)
  exact bost_tensor_rank_two_saturated_step L₁ L₂ hL₁ hL₂
    (mul_nonneg (minNormalizedDet_nonneg L₁) (minNormalizedDet_nonneg L₂)) hleft hright

/-- Exact tensor-product semistability for strictly unstable rank-2 factors
([GaudronRemond2013]): if `rk L₁ = 2`, `L₂ ≠ ⊥`, and `nd_min L₁ < nd L₁`, then
`nd_min(L₁ ⊗ L₂) = nd_min L₁ * nd_min L₂`. -/
theorem bost_tensor_rank_two_unstable
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂]
    (hL₁ : finrank ℤ L₁ = 2) (hL₂ : L₂ ≠ ⊥) (hlt : minNormalizedDet L₁ < normalizedDet L₁) :
    minNormalizedDet (tensorLattice L₁ L₂) = minNormalizedDet L₁ * minNormalizedDet L₂ := by
  have hle : minimum L₁ ≤ normalizedDet L₁ := by
    rw [← minNormalizedDet_eq_minimum_of_finrank_eq_two_lt hL₁ hlt]
    exact hlt.le
  exact bost_tensor_rank_two_unstable_of_minimum_le L₁ L₂ hL₁ hL₂ hle

/-- General `(2, m)` tensor product slope lower bound: for any discrete rank-2 lattice `L₁` and
any nonzero discrete lattice `L₂`, `(3 / 4) ^ (1 / 4) * nd_min L₁ * nd_min L₂ ≤ nd_min(L₁ ⊗ L₂)`. -/
theorem bost_tensor_rank_two_bound
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂]
    (hL₁ : finrank ℤ L₁ = 2) (hL₂ : L₂ ≠ ⊥) :
    (3 / 4 : ℝ) ^ (1 / 4 : ℝ) * minNormalizedDet L₁ * minNormalizedDet L₂ ≤
      minNormalizedDet (tensorLattice L₁ L₂) := by
  have hL₁0 : L₁ ≠ ⊥ := fun h => by rw [h, finrank_bot] at hL₁; omega
  have hc_nonneg : 0 ≤ (3 / 4 : ℝ) ^ (1 / 4 : ℝ) * minNormalizedDet L₁ * minNormalizedDet L₂ := by
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (minNormalizedDet_nonneg L₁))
      (minNormalizedDet_nonneg L₂)
  have hrpow_le_one : (3 / 4 : ℝ) ^ (1 / 4 : ℝ) ≤ 1 :=
    Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
  have hleft : (3 / 4 : ℝ) ^ (1 / 4 : ℝ) * minNormalizedDet L₁ * minNormalizedDet L₂ ≤
      minimum L₁ * minNormalizedDet L₂ := by
    calc (3 / 4 : ℝ) ^ (1 / 4 : ℝ) * minNormalizedDet L₁ * minNormalizedDet L₂
        ≤ 1 * minNormalizedDet L₁ * minNormalizedDet L₂ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hrpow_le_one (minNormalizedDet_nonneg L₁))
            (minNormalizedDet_nonneg L₂)
      _ = minNormalizedDet L₁ * minNormalizedDet L₂ := by rw [one_mul]
      _ ≤ minimum L₁ * minNormalizedDet L₂ :=
          mul_le_mul_of_nonneg_right (minNormalizedDet_le_minimum hL₁0) (minNormalizedDet_nonneg L₂)
  have hright : (3 / 4 : ℝ) ^ (1 / 4 : ℝ) * minNormalizedDet L₁ * minNormalizedDet L₂ ≤
      (normalizedDet L₁ ^ 2 / minimum L₁) * minNormalizedDet L₂ := by
    have hgauss := (gauss_two_dim_minimum_sq_le hL₁).1
    have hdet_sq : latticeDet L₁ ^ 2 = normalizedDet L₁ ^ 4 := by
      have h1 := normalizedDet_pow_finrank (by omega : 0 < finrank ℤ L₁)
      rw [hL₁] at h1
      calc latticeDet L₁ ^ 2 = (normalizedDet L₁ ^ 2) ^ 2 := by rw [h1]
        _ = normalizedDet L₁ ^ 4 := by ring
    rw [hdet_sq] at hgauss
    have hpow4 : ((3 / 4 : ℝ) ^ (1 / 4 : ℝ) * minimum L₁) ^ 4 ≤ normalizedDet L₁ ^ 4 := by
      rw [mul_pow, ← Real.rpow_natCast ((3 / 4 : ℝ) ^ (1 / 4 : ℝ)), ← Real.rpow_mul (by norm_num)]
      norm_num
      exact hgauss
    have hle_nd : (3 / 4 : ℝ) ^ (1 / 4 : ℝ) * minimum L₁ ≤ normalizedDet L₁ :=
      (pow_le_pow_iff_left₀ (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (minimum_nonneg L₁))
        (normalizedDet_nonneg L₁) (by norm_num)).mp hpow4
    have hmin_pos : 0 < minimum L₁ :=
      (minNormalizedDet_pos hL₁0).trans_le (minNormalizedDet_le_minimum hL₁0)
    have hfactor : (3 / 4 : ℝ) ^ (1 / 4 : ℝ) * normalizedDet L₁ ≤
        normalizedDet L₁ ^ 2 / minimum L₁ := by
      rw [le_div_iff₀ hmin_pos]
      have h1 : (3 / 4 : ℝ) ^ (1 / 4 : ℝ) * minimum L₁ * normalizedDet L₁ ≤
          normalizedDet L₁ * normalizedDet L₁ :=
        mul_le_mul_of_nonneg_right hle_nd (normalizedDet_nonneg L₁)
      linarith
    calc (3 / 4 : ℝ) ^ (1 / 4 : ℝ) * minNormalizedDet L₁ * minNormalizedDet L₂
        ≤ (3 / 4 : ℝ) ^ (1 / 4 : ℝ) * normalizedDet L₁ * minNormalizedDet L₂ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (minNormalizedDet_le_normalizedDet le_rfl hL₁0)
              (Real.rpow_nonneg (by norm_num) _))
            (minNormalizedDet_nonneg L₂)
      _ ≤ (normalizedDet L₁ ^ 2 / minimum L₁) * minNormalizedDet L₂ :=
          mul_le_mul_of_nonneg_right hfactor (minNormalizedDet_nonneg L₂)
  exact bost_tensor_rank_two_saturated_step L₁ L₂ hL₁ hL₂ hc_nonneg hleft hright

end RankTwoFactor

end Cslib.ForMathlib.ZLattice
