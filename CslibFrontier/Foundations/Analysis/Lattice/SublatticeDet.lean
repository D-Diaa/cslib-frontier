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

import Mathlib.Analysis.Matrix.PosDef

/-!
# Determinant, filtration, and rank-2 reduction bounds for sublattices

This module combines `CslibFrontier.Foundations.Analysis.Lattice.NormalizedDet` and
`CslibFrontier.Foundations.Analysis.Lattice.Sublattice` to establish determinant and minimum
normalized determinant bounds for arbitrary-rank discrete `ℤ`-sublattices:

1. **Filtration and quotient bounds:** `Cslib.ForMathlib.ZLattice.finrank_add_quotientLattice`,
   determinant multiplicativity over saturated sublattices
   (`Cslib.ForMathlib.ZLattice.latticeDet_eq_mul_of_isSaturated`), norm-nonincreasing injective map
   bounds (`Cslib.ForMathlib.ZLattice.latticeDet_map_le_of_norm_le`), orthogonal filtration
   inequalities (`Cslib.ForMathlib.ZLattice.latticeDet_filtration_le`,
   `Cslib.ForMathlib.ZLattice.le_minNormalizedDet_of_isSaturated_quotient`), dual quotient bounds
   (`Cslib.ForMathlib.ZLattice.latticeDet_inf_orthogonal_mul_quotient_le_one`), and quotient
   sublattice lifting (`Cslib.ForMathlib.ZLattice.exists_lift_of_le_quotient`).
2. **Two-dimensional Gauss–Lagrange reduction:** existence of a reduced `ℤ`-basis
   (`Cslib.ForMathlib.ZLattice.exists_reduced_basis_of_finrank_eq_two`) and the quadratic
   Hermite–Gauss bound `(3 / 4) * λ₁(U)^4 ≤ (det U)^2`
   (`Cslib.ForMathlib.ZLattice.gauss_two_dim_minimum_sq_le`).

## Main results

* `Cslib.ForMathlib.ZLattice.finrank_add_quotientLattice`: `ℤ`-rank additivity along orthogonal
  quotients.
* `Cslib.ForMathlib.ZLattice.latticeDet_map_le_of_norm_le`: determinant non-increase under
  norm-nonincreasing injective maps.
* `Cslib.ForMathlib.ZLattice.latticeDet_eq_mul_of_isSaturated`, `latticeDet_filtration_le`, and
  `le_minNormalizedDet_of_isSaturated_quotient`: saturated filtration determinant and
  `minNormalizedDet` transfer inequalities.
* `Cslib.ForMathlib.ZLattice.latticeDet_inf_orthogonal_mul_quotient_le_one` and
  `exists_lift_of_le_quotient`: dual orthogonal-section quotient bound and quotient lifting.
* `Cslib.ForMathlib.ZLattice.exists_reduced_basis_of_finrank_eq_two` and
  `gauss_two_dim_minimum_sq_le`: two-dimensional Gauss–Lagrange reduction.
-/

public section

noncomputable section

open Module InnerProductSpace
open scoped Matrix RealInnerProductSpace

open ZLattice

namespace Cslib.ForMathlib.ZLattice

section FiltrationAndQuotient

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `ℤ`-rank additivity for the orthogonal quotient lattice: `rk Λ₁ + rk (Λ / Λ₁) = rk Λ`. -/
theorem finrank_add_quotientLattice {Λ₁ Λ : Submodule ℤ E} [DiscreteTopology Λ]
    (h : Λ₁ ≤ Λ) :
    finrank ℤ Λ₁ + finrank ℤ (quotientLattice Λ₁ Λ) = finrank ℤ Λ := by
  have : DiscreteTopology Λ₁ := DiscreteTopology.of_subset inferInstance h
  have : DiscreteTopology (quotientLattice Λ₁ Λ) := discreteTopology_quotientLattice h
  rw [finrank_eq_finrank_span Λ₁, finrank_eq_finrank_span (quotientLattice Λ₁ Λ),
    finrank_eq_finrank_span Λ]
  exact finrank_span_add_quotientLattice h

private theorem span_int_eq_of_basis {U : Submodule ℤ E} [DiscreteTopology U] :
    Submodule.span ℤ (Set.range fun j => ((discreteFinBasis U) j : E)) = U := by
  change Submodule.span ℤ (Set.range (U.subtype ∘ discreteFinBasis U)) = U
  rw [Set.range_comp, ← Submodule.map_span, (discreteFinBasis U).span_eq, Submodule.map_top,
    Submodule.range_subtype]

/-- Determinant multiplicativity along any saturated sublattice `K ≤ M`:
`det M = det K * det (quotientLattice K M)`. -/
theorem latticeDet_eq_mul_of_isSaturated {K M : Submodule ℤ E} [DiscreteTopology M]
    (hsat : IsSaturated K M) :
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

/-- A linear map `P` that is norm-nonincreasing on `span ℝ U` and injective on `U` cannot
increase the lattice determinant of `U`. -/
theorem latticeDet_map_le_of_norm_le (U : Submodule ℤ E) [DiscreteTopology U] (P : E →ₗ[ℝ] F)
    (hP : ∀ x ∈ Submodule.span ℝ (U : Set E), ‖P x‖ ≤ ‖x‖)
    (hinj : ∀ x ∈ U, P x = 0 → x = 0) :
    latticeDet (U.map (P.restrictScalars ℤ)) ≤ latticeDet U := by
  obtain ⟨b, hb_li, hb_span⟩ := exists_basis_of_discrete U
  let bU : Basis (Fin _) ℤ U :=
    (Basis.span (hb_li.restrict_scalars (fun _ _ h => by simpa using h))).map
      (LinearEquiv.ofEq _ _ hb_span)
  have hinj_on : Set.InjOn (P.restrictScalars ℤ) U := fun x hx y hy h =>
    eq_of_sub_eq_zero (hinj _ (U.sub_mem hx hy) (by rw [map_sub, sub_eq_zero]; exact h))
  let eMap : U ≃ₗ[ℤ] U.map (P.restrictScalars ℤ) :=
    LinearEquiv.ofBijective ((P.restrictScalars ℤ).submoduleMap U)
      ⟨LinearMap.submoduleMap_injective_of_injOn hinj_on, LinearMap.submoduleMap_surjective _ _⟩
  let bPU : Basis (Fin _) ℤ (U.map (P.restrictScalars ℤ)) := bU.map eMap
  have hbPU (j : Fin _) : (bPU j : F) = P (bU j : E) := rfl
  rw [latticeDet_eq_prod_norm_gramSchmidt bU, latticeDet_eq_prod_norm_gramSchmidt bPU]
  have hP_span : ∀ y ∈ Submodule.span ℝ (Set.range fun j => (bU j : E)), ‖P y‖ ≤ 1 * ‖y‖ :=
    fun y hy => (one_mul ‖y‖).symm ▸
      hP y (Submodule.span_mono (Set.range_subset_iff.mpr fun j => (bU j).property) hy)
  simpa [hbPU, Function.comp_def, one_pow, one_mul] using prod_norm_gramSchmidt_map_le hP_span

private theorem filtration_quotient_eq_map (V₁ : Submodule ℝ E) (M : Submodule ℤ E) :
    let M₁ := M ⊓ V₁.restrictScalars ℤ
    let Q_M := quotientLattice M₁ M
    let Mq := M.map ((V₁ᗮ.starProjection : E →ₗ[ℝ] E).restrictScalars ℤ)
    Mq = Q_M.map ((V₁ᗮ.starProjection : E →ₗ[ℝ] E).restrictScalars ℤ) ∧
      (∀ y ∈ Q_M, V₁ᗮ.starProjection y = 0 → y = 0) := by
  intro M₁ Q_M Mq
  let W₁ := Submodule.span ℝ (M₁ : Set E)
  have hW₁_le : W₁ ≤ V₁ := Submodule.span_le.mpr fun _ hx => hx.2
  have hP_proj (x : E) :
      V₁ᗮ.starProjection (W₁ᗮ.starProjection x) = V₁ᗮ.starProjection x := by
    have hsplit := Submodule.starProjection_add_starProjection_orthogonal (K := W₁) x
    have hkill : V₁ᗮ.starProjection (W₁.starProjection x) = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff V₁ᗮ).mpr
        (V₁.le_orthogonal_orthogonal (hW₁_le (Submodule.starProjection_apply_mem _ _)))
    have h2 := congrArg V₁ᗮ.starProjection hsplit
    rwa [map_add, hkill, zero_add] at h2
  refine ⟨?_, fun y ⟨x, _, hxy⟩ hy0 => ?_⟩
  · ext z
    simp only [Mq, Q_M, quotientLattice, Submodule.mem_map, LinearMap.coe_restrictScalars,
      ContinuousLinearMap.coe_coe]
    exact ⟨fun ⟨x, hx, hxz⟩ => ⟨W₁ᗮ.starProjection x, ⟨x, hx, rfl⟩, hxz ▸ hP_proj x⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, hxz⟩ => ⟨x, hx, hxz ▸ (hP_proj x).symm⟩⟩
  · have hproj0 : V₁ᗮ.starProjection x = 0 :=
      (hP_proj x).symm.trans ((congrArg V₁ᗮ.starProjection hxy).trans hy0)
    have hxV : x ∈ V₁ := by
      have := (Submodule.starProjection_apply_eq_zero_iff V₁ᗮ).mp hproj0
      rwa [Submodule.orthogonal_orthogonal] at this
    rw [← hxy]
    exact (Submodule.starProjection_apply_eq_zero_iff W₁ᗮ).mpr
      (W₁.le_orthogonal_orthogonal (Submodule.subset_span ⟨‹x ∈ M›, hxV⟩))

/-- Filtration determinant inequality: for any real subspace `V₁` and any discrete lattice `M`,
the intersection `M₁ := M ∩ V₁` and orthogonal projection `M_q := π_{V₁ᗮ}(M)` satisfy
`rk M₁ + rk M_q = rk M` and `det M₁ * det M_q ≤ det M`. -/
theorem latticeDet_filtration_le (V₁ : Submodule ℝ E) (M : Submodule ℤ E) [DiscreteTopology M] :
    let M₁ := M ⊓ V₁.restrictScalars ℤ
    let Mq := M.map ((V₁ᗮ.starProjection : E →ₗ[ℝ] E).restrictScalars ℤ)
    finrank ℤ M₁ + finrank ℤ Mq = finrank ℤ M ∧
      latticeDet M₁ * latticeDet Mq ≤ latticeDet M := by
  intro M₁ Mq
  have : DiscreteTopology M₁ := DiscreteTopology.of_subset inferInstance inf_le_left
  have hM₁_sat : IsSaturated M₁ M := isSaturated_inf M V₁
  let Q_M := quotientLattice M₁ M
  have : DiscreteTopology Q_M := discreteTopology_quotientLattice hM₁_sat.1
  obtain ⟨hMq_eq, hinj⟩ := filtration_quotient_eq_map V₁ M
  dsimp only [Mq, Q_M] at hMq_eq hinj ⊢
  have hinj_on : Set.InjOn ((V₁ᗮ.starProjection : E →ₗ[ℝ] E).restrictScalars ℤ) Q_M :=
    fun x hx y hy h => eq_of_sub_eq_zero (hinj _ (Q_M.sub_mem hx hy) (by
      rw [map_sub, sub_eq_zero]; exact h))
  let eQ := (LinearEquiv.ofBijective
    (((V₁ᗮ.starProjection : E →ₗ[ℝ] E).restrictScalars ℤ).submoduleMap Q_M)
    ⟨LinearMap.submoduleMap_injective_of_injOn hinj_on,
      LinearMap.submoduleMap_surjective _ _⟩).trans (LinearEquiv.ofEq _ _ hMq_eq.symm)
  refine ⟨eQ.finrank_eq ▸ finrank_add_quotientLattice hM₁_sat.1, ?_⟩
  rw [latticeDet_eq_mul_of_isSaturated hM₁_sat]
  refine mul_le_mul_of_nonneg_left ?_ (latticeDet_nonneg M₁)
  rw [hMq_eq]
  exact latticeDet_map_le_of_norm_le Q_M V₁ᗮ.starProjection.toLinearMap
    (fun x _ => V₁ᗮ.norm_starProjection_apply_le x) hinj

/-- Lower-bound transfer along a saturated sublattice: if both `Λ₁` and `quotientLattice Λ₁ Λ`
have minimum normalized determinant at least `c`, then `c ≤ minNormalizedDet Λ`. -/
theorem le_minNormalizedDet_of_isSaturated_quotient
    {Λ₁ Λ : Submodule ℤ E} [DiscreteTopology Λ] (hΛ : Λ ≠ ⊥)
    (hsat : IsSaturated Λ₁ Λ) {c : ℝ}
    (hc₁ : Λ₁ ≠ ⊥ → c ≤ minNormalizedDet Λ₁)
    (hcQ : quotientLattice Λ₁ Λ ≠ ⊥ → c ≤ minNormalizedDet (quotientLattice Λ₁ Λ)) :
    c ≤ minNormalizedDet Λ := by
  by_cases hc : 0 ≤ c
  · refine (le_minNormalizedDet_iff hΛ).mpr fun M hM hM0 => ?_
    have : DiscreteTopology M := DiscreteTopology.of_subset inferInstance hM
    obtain ⟨hrk, hdet⟩ := latticeDet_filtration_le (Submodule.span ℝ (Λ₁ : Set E)) M
    set M₁ := M ⊓ (Submodule.span ℝ (Λ₁ : Set E)).restrictScalars ℤ
    set Mq := M.map (((Submodule.span ℝ (Λ₁ : Set E))ᗮ.starProjection :
      E →ₗ[ℝ] E).restrictScalars ℤ)
    have hM₁_le : M₁ ≤ Λ₁ := fun x ⟨hxM, hxV⟩ => hsat.2 x (hM hxM) hxV
    have hMq_le : Mq ≤ quotientLattice Λ₁ Λ := by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hM hx, rfl⟩
    have hpow_sub : ∀ {S L : Submodule ℤ E}, [DiscreteTopology L] → S ≤ L →
        (S ≠ ⊥ → c ≤ minNormalizedDet L) → c ^ finrank ℤ S ≤ latticeDet S := by
      intro S L _ hS hcL
      by_cases h0 : S = ⊥
      · rw [h0, finrank_bot, pow_zero, latticeDet_bot_eq_one]
      · have : DiscreteTopology S := DiscreteTopology.of_subset inferInstance hS
        exact pow_finrank_le_latticeDet h0 hc
          ((hcL h0).trans (minNormalizedDet_le_normalizedDet hS h0))
    have : DiscreteTopology Λ₁ := DiscreteTopology.of_subset inferInstance hsat.1
    have : DiscreteTopology (quotientLattice Λ₁ Λ) := discreteTopology_quotientLattice hsat.1
    have hpow₁ := hpow_sub hM₁_le fun h0 => hc₁ (fun h => h0 (eq_bot_iff.mpr (h ▸ hM₁_le)))
    have hpowQ := hpow_sub hMq_le fun h0 => hcQ (fun h => h0 (eq_bot_iff.mpr (h ▸ hMq_le)))
    have hpowM : c ^ finrank ℤ M ≤ latticeDet M :=
      calc c ^ finrank ℤ M = c ^ finrank ℤ M₁ * c ^ finrank ℤ Mq := by rw [← hrk, pow_add]
        _ ≤ latticeDet M₁ * latticeDet Mq := mul_le_mul hpow₁ hpowQ (pow_nonneg hc _)
            (latticeDet_nonneg M₁)
        _ ≤ latticeDet M := hdet
    have hMpos : 0 < finrank ℤ M := finrank_pos_of_ne_bot hM0
    have hrpow := Real.rpow_le_rpow (pow_nonneg hc _) hpowM
      (inv_nonneg.mpr (Nat.cast_nonneg (finrank ℤ M)))
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hc, mul_inv_cancel₀ (by exact_mod_cast hMpos.ne'),
      Real.rpow_one, ← normalizedDet_eq] at hrpow
  · exact (le_of_not_ge hc).trans (minNormalizedDet_nonneg Λ)

/-- For a full-rank discrete lattice `L₁` and any real subspace `W ≤ E`, the orthogonal section
`L₁ ⊓ (span (L₁* ∩ W))ᗮ` and dual quotient `quotientLattice (L₁* ∩ W) L₁*` have equal rank
and determinant product at most `1`. -/
theorem latticeDet_inf_orthogonal_mul_quotient_le_one
    (L₁ : Submodule ℤ E) [DiscreteTopology L₁] [IsZLattice ℝ L₁] (W : Submodule ℝ E) :
    let D₁ := LinearMap.BilinForm.dualSubmodule (innerₗ E) L₁
    let K := D₁ ⊓ W.restrictScalars ℤ
    let Q := quotientLattice K D₁
    let U₁ := L₁ ⊓ (Submodule.span ℝ (K : Set E))ᗮ.restrictScalars ℤ
    finrank ℤ U₁ = finrank ℤ Q ∧ latticeDet U₁ * latticeDet Q ≤ 1 := by
  intro D₁ K Q U₁
  have : DiscreteTopology D₁ := discreteTopology_dualSubmodule L₁
  have : IsZLattice ℝ D₁ := isZLattice_dualSubmodule L₁
  have hK_sat : IsSaturated K D₁ := isSaturated_inf D₁ W
  have hrkU₁ : finrank ℤ U₁ = finrank ℤ Q := by
    have hsum := finrank_inf_orthogonal_add (Γ := L₁) (V := K) inf_le_left
    change finrank ℤ U₁ + finrank ℤ K = finrank ℝ E at hsum
    have hD : finrank ℤ D₁ = finrank ℝ E := ZLattice.rank ℝ D₁
    have hadd := finrank_add_quotientLattice hK_sat.1
    change finrank ℤ K + finrank ℤ Q = finrank ℤ D₁ at hadd
    omega
  have hdet_U₁Q : latticeDet U₁ * latticeDet Q ≤ 1 := by
    have hinf := latticeDet_inf_orthogonal_le_mul (Γ := L₁) (V := K) inf_le_left
    calc latticeDet U₁ * latticeDet Q
        ≤ (latticeDet L₁ * latticeDet K) * latticeDet Q :=
          mul_le_mul_of_nonneg_right hinf (latticeDet_nonneg Q)
      _ = latticeDet L₁ * latticeDet D₁ := by
          rw [mul_assoc, ← latticeDet_eq_mul_of_isSaturated hK_sat]
      _ = 1 := by rw [latticeDet_dualSubmodule L₁, mul_inv_cancel₀ (latticeDet_pos L₁).ne']
  exact ⟨hrkU₁, hdet_U₁Q⟩

/-- Lift any sublattice `I ≤ quotientLattice K L` along a sublattice `K ≤ L` to a sublattice
`M ≤ L` containing `K` as a saturated sublattice with `quotientLattice K M = I`,
`rk M = rk K + rk I`, and `det M = det K * det I`. -/
theorem exists_lift_of_le_quotient {K L I : Submodule ℤ E}
    [DiscreteTopology L] (hKL : K ≤ L) (hI : I ≤ quotientLattice K L) :
    ∃ M ≤ L, IsSaturated K M ∧ quotientLattice K M = I ∧
      finrank ℤ M = finrank ℤ K + finrank ℤ I ∧
      latticeDet M = latticeDet K * latticeDet I := by
  have : DiscreteTopology (quotientLattice K L) := discreteTopology_quotientLattice hKL
  have : DiscreteTopology I := DiscreteTopology.of_subset inferInstance hI
  let bI := discreteFinBasis I
  let P := ((Submodule.span ℝ (K : Set E))ᗮ.starProjection : E →ₗ[ℝ] E)
  have hl_exists (j : Fin (finrank ℤ I)) : ∃ y ∈ L, P y = (bI j : E) := hI (bI j).property
  choose l hl_mem hl_proj using hl_exists
  let M := K ⊔ Submodule.span ℤ (Set.range l)
  have hM_le : M ≤ L := sup_le hKL (Submodule.span_le.mpr (Set.range_subset_iff.mpr hl_mem))
  have : DiscreteTopology M := DiscreteTopology.of_subset inferInstance hM_le
  have hk0 {k : E} (hkK : k ∈ K) : P k = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff _).mpr
      (Submodule.le_orthogonal_orthogonal _ (Submodule.subset_span hkK))
  have hP_repr : ∀ x ∈ M, ∃ c : Fin (finrank ℤ I) → ℤ,
      P x = ∑ j, c j • (bI j : E) ∧ x - ∑ j, c j • l j ∈ K := by
    intro x hxM
    obtain ⟨k, hkK, y, hy, rfl⟩ := Submodule.mem_sup.mp hxM
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hy
    refine ⟨c, ?_, by simpa only [add_sub_cancel_right] using hkK⟩
    rw [map_add, hk0 hkK, zero_add, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_zsmul, hl_proj]
  have hM_sat : IsSaturated K M := ⟨le_sup_left, fun x hxM hxspan => by
    obtain ⟨c, hPx, hsubK⟩ := hP_repr x hxM
    have hP0 : P x = 0 := (Submodule.starProjection_apply_eq_zero_iff _).mpr
      (Submodule.le_orthogonal_orthogonal _ hxspan)
    have hc0 : ∀ j, c j = 0 := Fintype.linearIndependent_iff.mp
      (bI.linearIndependent.map' I.subtype (Submodule.ker_subtype I)) c (hPx.symm.trans hP0)
    simpa [hc0] using hsubK⟩
  have hQM : quotientLattice K M = I := by
    refine le_antisymm ?_ (fun z hz => ⟨∑ j, bI.repr ⟨z, hz⟩ j • l j, Submodule.sum_mem _
      fun j _ => Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩)),
      by
        calc P (∑ j, bI.repr ⟨z, hz⟩ j • l j)
            = ∑ j, bI.repr ⟨z, hz⟩ j • (bI j : E) := by
              simp [P, map_sum, map_zsmul, hl_proj]
          _ = z := by
              simpa only [map_sum, map_zsmul, Submodule.coe_subtype] using
                congrArg I.subtype (bI.sum_repr ⟨z, hz⟩)⟩)
    rintro _ ⟨x, hxM, rfl⟩
    obtain ⟨c, hPx, _⟩ := hP_repr x hxM
    change P x ∈ I
    rw [hPx]
    exact Submodule.sum_mem _ fun j _ => I.smul_mem _ (bI j).property
  have hrkM : finrank ℤ M = finrank ℤ K + finrank ℤ I := by
    have hadd := finrank_add_quotientLattice hM_sat.1
    rw [hQM] at hadd
    exact hadd.symm
  exact ⟨M, hM_le, hM_sat, hQM, hrkM, hQM ▸ latticeDet_eq_mul_of_isSaturated hM_sat⟩

end FiltrationAndQuotient

section GaussRankTwo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Intersecting a `ℤ`-submodule `L` with the line spanned by a shortest nonzero vector `v₁`
recovers `ℤ ∙ v₁`. -/
private theorem inf_span_singleton_eq_of_minimum {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] (L : Submodule ℤ E')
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

/-- Extending a saturated rank-1 sublattice `ℤ ∙ v₁ ≤ R` by a lifted generator `w₀ - m • v₁`
from the rank-1 quotient yields a `ℤ`-basis `(v₁, w₀ - m • v₁)` of `R`. -/
private theorem basis_pair_of_quotient_singleton (R : Submodule ℤ E)
    {v₁ w₀ : E} (hv₁_mem : v₁ ∈ R) (hv₁0 : v₁ ≠ 0) (hw₀_mem : w₀ ∈ R)
    (hK_eq : R ⊓ (ℝ ∙ v₁).restrictScalars ℤ = Submodule.span ℤ {v₁})
    (hQ_rk : finrank ℤ (quotientLattice (R ⊓ (ℝ ∙ v₁).restrictScalars ℤ) R) = 1)
    [DiscreteTopology (quotientLattice (R ⊓ (ℝ ∙ v₁).restrictScalars ℤ) R)]
    (hw₀_P : (ℝ ∙ v₁)ᗮ.starProjection w₀ =
      ((discreteFinBasis (quotientLattice (R ⊓ (ℝ ∙ v₁).restrictScalars ℤ) R)).reindex
        (finCongr hQ_rk) 0 : E))
    (m : ℤ) :
    ∃ b : Basis (Fin 2) ℤ R, (b 0 : E) = v₁ ∧ (b 1 : E) = w₀ - m • v₁ := by
  let K' := R ⊓ (ℝ ∙ v₁).restrictScalars ℤ
  let Q' := quotientLattice K' R
  let bQ' : Basis (Fin 1) ℤ Q' := (discreteFinBasis Q').reindex (finCongr hQ_rk)
  have hspanK' : Submodule.span ℝ (K' : Set E) = ℝ ∙ v₁ := by
    dsimp only [K']; rw [hK_eq]; exact Submodule.span_span_of_tower ℤ ℝ {v₁}
  let P : E →ₗ[ℝ] E := (ℝ ∙ v₁)ᗮ.starProjection
  let v₂ : E := w₀ - m • v₁
  have hv₂_mem : v₂ ∈ R := R.sub_mem hw₀_mem (R.smul_mem m hv₁_mem)
  have hPv₁ : P v₁ = 0 := (Submodule.starProjection_apply_eq_zero_iff (ℝ ∙ v₁)ᗮ).mpr (by
    rw [Submodule.orthogonal_orthogonal]; exact Submodule.mem_span_singleton_self v₁)
  have hPv₂ : P v₂ = (bQ' 0 : E) := by
    simp only [v₂, map_sub, map_zsmul, hPv₁, smul_zero, sub_zero]
    exact hw₀_P
  let vec' : Fin 2 → R := ![⟨v₁, hv₁_mem⟩, ⟨v₂, hv₂_mem⟩]
  have hli' : LinearIndependent ℤ vec' := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : (c 0 • v₁ + c 1 • v₂ : E) = 0 := by
      simpa [vec', Fin.sum_univ_two] using congrArg Subtype.val hc
    have hP0 : c 1 • (bQ' 0 : E) = 0 := by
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
      change P u.val ∈ R.map (((Submodule.span ℝ (K' : Set E))ᗮ.starProjection :
        E →ₗ[ℝ] E).restrictScalars ℤ)
      rw [hspanK']; exact ⟨u.val, u.property, rfl⟩
    obtain ⟨c₂, hc₂⟩ : ∃ c₂ : ℤ, P u.val = c₂ • (bQ' 0 : E) := by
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

/-- Gauss–Lagrange reduction for any discrete rank-2 lattice `U`: there exists a `ℤ`-basis
`(b 0, b 1)` with `‖b 0‖ = λ₁(U) ≤ ‖b 1‖` and `2 |⟪b 0, b 1⟫| ≤ ‖b 0‖²`. -/
theorem exists_reduced_basis_of_finrank_eq_two {U : Submodule ℤ E} [DiscreteTopology U]
    (hU : finrank ℤ U = 2) :
    ∃ b : Basis (Fin 2) ℤ U,
      ‖(b 0 : E)‖ = minimum U ∧
      ‖(b 0 : E)‖ ≤ ‖(b 1 : E)‖ ∧
      2 * |⟪(b 0 : E), (b 1 : E)⟫_ℝ| ≤ ‖(b 0 : E)‖ ^ 2 := by
  obtain ⟨v₁, hv₁_mem, hv₁0, hv₁_min⟩ :=
    exists_norm_eq_minimum (L := U) (fun h => by rw [h, finrank_bot] at hU; omega)
  let K := U ⊓ (ℝ ∙ v₁).restrictScalars ℤ
  have hK_eq : K = Submodule.span ℤ {v₁} :=
    inf_span_singleton_eq_of_minimum U hv₁_mem hv₁0 hv₁_min
  have hrkK : finrank ℤ K = 1 := finrank_inf_singleton_eq_one U hv₁_mem hv₁0
  let Q := quotientLattice K U
  have : DiscreteTopology Q := discreteTopology_quotientLattice inf_le_left
  have hrkQ : finrank ℤ Q = 1 := by
    have hadd := finrank_add_quotientLattice (Λ₁ := K) (Λ := U) inf_le_left
    change finrank ℤ K + finrank ℤ Q = finrank ℤ U at hadd
    omega
  let bQ : Basis (Fin 1) ℤ Q := (discreteFinBasis Q).reindex (finCongr hrkQ)
  obtain ⟨w₀, hw₀_mem, hw₀_P⟩ : ∃ w₀ ∈ U, (ℝ ∙ v₁)ᗮ.starProjection w₀ = (bQ 0 : E) := by
    have hmem := (bQ 0).property
    change (bQ 0 : E) ∈ U.map
      (((Submodule.span ℝ (K : Set E))ᗮ.starProjection : E →ₗ[ℝ] E).restrictScalars ℤ) at hmem
    rwa [show Submodule.span ℝ (K : Set E) = ℝ ∙ v₁ from
      hK_eq ▸ Submodule.span_span_of_tower ℤ ℝ {v₁}] at hmem
  let m₀ : ℤ := round (⟪v₁, w₀⟫_ℝ / ‖v₁‖ ^ 2)
  obtain ⟨b, hb0, hb1⟩ :=
    basis_pair_of_quotient_singleton U hv₁_mem hv₁0 hw₀_mem hK_eq hrkQ hw₀_P m₀
  have hv₂0 : w₀ - m₀ • v₁ ≠ 0 := fun h => b.ne_zero 1 (Subtype.ext (by rw [hb1, h]; rfl))
  have hv₂_orth_bd : 2 * |⟪v₁, w₀ - m₀ • v₁⟫_ℝ| ≤ ‖v₁‖ ^ 2 := by
    have hnv : 0 < ‖v₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv₁0)
    have hinner_eq : ⟪v₁, w₀ - m₀ • v₁⟫_ℝ = ‖v₁‖ ^ 2 * (⟪v₁, w₀⟫_ℝ / ‖v₁‖ ^ 2 - (m₀ : ℝ)) := by
      simp only [inner_sub_right, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      field_simp [hnv.ne']
    rw [hinner_eq, abs_mul, abs_of_pos hnv]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_sub_round _) hnv.le)
      (by norm_num)).trans_eq (by ring)
  refine ⟨b, hb0 ▸ hv₁_min, ?_, by simpa only [hb0, hb1] using hv₂_orth_bd⟩
  rw [hb0, hb1, hv₁_min]
  exact minimum_le_norm (U.sub_mem hw₀_mem (U.smul_mem m₀ hv₁_mem)) hv₂0

/-- Hermite–Gauss bound in dimension 2: `(3 / 4) * λ₁(U)^4 ≤ (det U)^2` and
`λ₁(U)^2 ≤ √(4 / 3) * det U`. -/
theorem gauss_two_dim_minimum_sq_le {U : Submodule ℤ E} [DiscreteTopology U]
    (hU : finrank ℤ U = 2) :
    (3 / 4 : ℝ) * minimum U ^ 4 ≤ latticeDet U ^ 2 ∧
      minimum U ^ 2 ≤ √(4 / 3) * latticeDet U := by
  obtain ⟨b, hb0, hb_le, hinner⟩ := exists_reduced_basis_of_finrank_eq_two hU
  have hdet_sq : latticeDet U ^ 2 =
      ‖(b 0 : E)‖ ^ 2 * ‖(b 1 : E)‖ ^ 2 - ⟪(b 0 : E), (b 1 : E)⟫_ℝ ^ 2 := by
    rw [latticeDet_eq_sqrt_det_gram b,
      Real.sq_sqrt (Matrix.PosSemidef.det_nonneg (Matrix.posSemidef_gram ℝ _)), Matrix.det_fin_two]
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
  have hfour : (3 / 4 : ℝ) * minimum U ^ 4 ≤ latticeDet U ^ 2 := by rw [← hb0, hdet_sq]; linarith
  refine ⟨hfour, (sq_le_sq₀ (sq_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
    (latticeDet_nonneg U))).mp ?_⟩
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  linarith

end GaussRankTwo

end Cslib.ForMathlib.ZLattice
