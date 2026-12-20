/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Lattice.CoveringRadius
public import CslibFrontier.Foundations.Analysis.Lattice.Minimum
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice

import CslibFrontier.Foundations.Analysis.Lattice.Dual
import CslibFrontier.Foundations.Probability.Gaussian.Discrete
import CslibFrontier.Foundations.Probability.Gaussian.OffCenterTail
import CslibFrontier.Foundations.Probability.Gaussian.Poisson
import CslibFrontier.Foundations.Probability.Gaussian.Transference
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Int.GCD

/-!
# Banaszczyk covering-radius and cosine-distance transference theorems

This module formalizes Banaszczyk's covering-radius transference theorem ([Banaszczyk1993],
Theorem 2.2, p. 632) and inhomogeneous dual cosine-distance theorem ([Banaszczyk1993],
Theorem 2.3, pp. 632–633), together with the complementary elementary lower bound
`1 / 2 ≤ λ₁(L) · μ(L*)` and the sharp dimension-`1` and dimension-`2` bounds for `(2.2)`:

* `Cslib.ForMathlib.ZLattice.half_le_minimum_mul_coveringRadius_dual`:
  `1 / 2 ≤ λ₁(L) · μ(L*)` for every full-rank discrete lattice in positive dimension.
* `Cslib.ForMathlib.ZLattice.minimum_mul_coveringRadius_dual_eq_half_of_finrank_eq_one`:
  `λ₁(L) · μ(L*) = 1 / 2` in dimension `1` ([Banaszczyk1993], Theorem 2.2 proof, p. 632).
* `Cslib.ForMathlib.ZLattice.minimum_mul_coveringRadius_dual_le_inv_sqrt_two_of_finrank_eq_two`:
  `λ₁(L) · μ(L*) ≤ 1 / √2` in dimension `2` ([Banaszczyk1993], Theorem 2.2 proof, p. 632).
* `Cslib.ForMathlib.ZLattice.minimum_mul_coveringRadius_dual_le`:
  `λ₁(L) · μ(L*) ≤ n / 2` for every full-rank discrete lattice in dimension `n ≥ 0`
  ([Banaszczyk1993], Theorem 2.2, p. 632).
* `Cslib.ForMathlib.ZLattice.exists_dual_cos_inner_le_and_norm_mul_infDist_le`:
  for `n ≥ 1` and `u ∉ L`, `∃ v ∈ L*, cos (2π ⟪u, v⟫) ≤ 1 / 10 ∧ ‖v‖ · d(u, L) ≤ n`
  ([Banaszczyk1993], Theorem 2.3, pp. 632–633).

For `n ≥ 3` in Theorem (2.2), Banaszczyk's printed equation (15) writes `λ₁(L*) > 2^{-1/2} √n`
where the proof immediately reads it as `μ(L*) > 2^{-1/2} √n` (giving
`(L* + u) ∩ 2^{-1/2} √n B_n = ∅`). In Theorem (2.3) for `n ≥ 2`, we choose `c = 99 / 100` in
`ZLattice.tsum_gaussianWeight_norm_sub_gt_lt` at width `s = d(u, L) / √n` so the strict tail region
`{z ∈ L | c · s · √n < ‖z - u‖}` covers all of `L` without needing a strict-vs-closed ball
boundary perturbation, while keeping the resulting cosine threshold strictly below `1 / 10`.

## Main results

* `Cslib.ForMathlib.ZLattice.half_le_minimum_mul_coveringRadius_dual`: elementary lower bound
  `1 / 2 ≤ λ₁(L) · μ(L*)`.
* `Cslib.ForMathlib.ZLattice.minimum_mul_coveringRadius_dual_eq_half_of_finrank_eq_one` and
  `Cslib.ForMathlib.ZLattice.minimum_mul_coveringRadius_dual_le_inv_sqrt_two_of_finrank_eq_two`:
  sharp `1 / 2` and `1 / √2` bounds in dimensions `1` and `2`.
* `Cslib.ForMathlib.ZLattice.minimum_mul_coveringRadius_dual_le`: Banaszczyk's covering-radius
  transference theorem ([Banaszczyk1993], Theorem 2.2, p. 632).
* `Cslib.ForMathlib.ZLattice.exists_dual_cos_inner_le_and_norm_mul_infDist_le`: Banaszczyk's
  dual inhomogeneous cosine-distance theorem ([Banaszczyk1993], Theorem 2.3, pp. 632–633).

## References

* [W. Banaszczyk, *New Bounds in Some Transference Theorems in the Geometry of
  Numbers*][Banaszczyk1993], *Mathematische Annalen* 296(4), 625–635, 1993 (Theorem 2.2,
  p. 632; Theorem 2.3, pp. 632–633; Lemma 1.5, p. 630; Corollary 1.2, p. 627).
-/

public section

noncomputable section

open Module MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

open ZLattice

namespace Cslib.ForMathlib.ZLattice

section LowerAndLowDim

/-- Complementary elementary transference lower bound: for every full-rank discrete lattice `L`
in a nontrivial finite-dimensional real inner product space `E` (`n = finrank ℝ E ≥ 1`),
`1 / 2 ≤ λ₁(L) * μ(L*)`. Attained with equality in dimension `1`. -/
theorem half_le_minimum_mul_coveringRadius_dual
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    (1 / 2 : ℝ) ≤
      minimum L * coveringRadius (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) := by
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
  have : DiscreteTopology D := discreteTopology_dualSubmodule L
  have : IsZLattice ℝ D := isZLattice_dualSubmodule L
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨v, hvL, hv0, hvnorm⟩ := exists_norm_eq_minimum (ne_bot L)
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let u : E := (2 * ‖v‖ ^ 2)⁻¹ • v
  have hinf : (1 / 2 : ℝ) / ‖v‖ ≤ Metric.infDist u (D : Set E) := by
    refine (Metric.le_infDist ⟨0, D.zero_mem⟩).mpr fun w hwD ↦ ?_
    obtain ⟨m, hm⟩ := Submodule.mem_one.mp (hwD v hvL)
    have hmv : ⟪w, v⟫ = (m : ℝ) := by
      simpa only [innerₗ_apply_apply, algebraMap_int_eq, eq_intCast] using hm.symm
    have huv : ⟪u, v⟫ = 1 / 2 := by
      simp only [u, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp [hvpos.ne']
    have hhalf : (1 / 2 : ℝ) ≤ |1 / 2 - (m : ℝ)| := by
      rcases le_or_gt m 0 with hm0 | hm0
      · have hmR : (m : ℝ) ≤ 0 := Int.cast_nonpos.mpr hm0
        rw [abs_of_nonneg (by linarith)]
        linarith
      · have hmR : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : (1 : ℤ) ≤ m)
        rw [abs_of_nonpos (by linarith)]
        linarith
    have hcs := abs_real_inner_le_norm (u - w) v
    rw [inner_sub_left, huv, hmv, ← dist_eq_norm] at hcs
    exact (div_le_iff₀ hvpos).mpr (hhalf.trans hcs)
  calc
    (1 / 2 : ℝ) = ‖v‖ * ((1 / 2 : ℝ) / ‖v‖) := by field_simp [hvpos.ne']
    _ ≤ ‖v‖ * Metric.infDist u (D : Set E) := mul_le_mul_of_nonneg_left hinf hvpos.le
    _ ≤ minimum L * coveringRadius D := by
      rw [hvnorm]
      exact mul_le_mul_of_nonneg_left (infDist_le_coveringRadius D u) (minimum_nonneg L)

/-- In dimension `1`, `λ₁(L) * μ(L*) = 1 / 2` ([Banaszczyk1993], Theorem 2.2 proof,
printed p. 632). -/
theorem minimum_mul_coveringRadius_dual_eq_half_of_finrank_eq_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (hn : finrank ℝ E = 1) :
    minimum L * coveringRadius (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) = 1 / 2 := by
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
  have : DiscreteTopology D := discreteTopology_dualSubmodule L
  have : IsZLattice ℝ D := isZLattice_dualSubmodule L
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have h1 := one_le_minimum_mul_successiveMinimum_dual L
  have h2 := minimum_mul_successiveMinimum_dual_le L
  rw [hn] at h1 h2
  rw [Nat.cast_one] at h2
  rw [successiveMinimum_one D (ne_bot D)] at h1 h2
  rw [coveringRadius_eq_half_mul_minimum_of_finrank_eq_one D hn]
  linarith

private theorem exists_reduced_basis_pair_of_finrank_eq_two
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (hn : finrank ℝ E = 2) :
    ∃ v v₂' v₂_perp : E, ∃ t : ℝ,
      v ∈ L ∧ v ≠ 0 ∧ ‖v‖ = minimum L ∧
      v₂' ∈ L ∧ v₂_perp ≠ 0 ∧ ⟪v₂_perp, v⟫ = 0 ∧ |t| ≤ 1 / 2 ∧
      v₂' = t • v + v₂_perp ∧ (1 - t ^ 2) * ‖v‖ ^ 2 ≤ ‖v₂_perp‖ ^ 2 ∧
      (∀ w : E, (∃ m₁ : ℤ, (m₁ : ℝ) = ⟪w, v⟫) → (∃ m₂ : ℤ, (m₂ : ℝ) = ⟪w, v₂'⟫) →
        w ∈ LinearMap.BilinForm.dualSubmodule (innerₗ E) L) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  obtain ⟨v, hvL, hv0, hvnorm⟩ := exists_norm_eq_minimum (ne_bot L)
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let b₀ : Basis (Fin 2) ℤ L :=
    (Free.chooseBasis ℤ L).reindex
      (Fintype.equivOfCardEq (by rw [← finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L, hn,
        Fintype.card_fin]))
  let c₀ : ℤ := b₀.repr ⟨v, hvL⟩ 0
  let c₁ : ℤ := b₀.repr ⟨v, hvL⟩ 1
  have hv_eq : v = c₀ • (b₀ 0 : E) + c₁ • (b₀ 1 : E) := by
    have hs := congrArg (fun z : L ↦ (z : E)) (b₀.sum_repr ⟨v, hvL⟩).symm
    simpa only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul] using hs
  have hgcd : Int.gcd c₀ c₁ = 1 := by
    by_contra hne
    set d : ℕ := Int.gcd c₀ c₁
    have h0 : d ≠ 0 := fun hd ↦ by
      obtain ⟨h0, h1⟩ := Int.gcd_eq_zero_iff.mp hd
      simp only [h0, h1, zero_smul, add_zero] at hv_eq
      exact hv0 hv_eq
    let v' : E := (c₀ / (d : ℤ)) • (b₀ 0 : E) + (c₁ / (d : ℤ)) • (b₀ 1 : E)
    have hdv' : (d : ℤ) • v' = v := by
      dsimp only [v']
      rw [smul_add, smul_smul, smul_smul, Int.mul_ediv_cancel' (Int.gcd_dvd_left c₀ c₁),
        Int.mul_ediv_cancel' (Int.gcd_dvd_right c₀ c₁), ← hv_eq]
    have hv'0 : v' ≠ 0 := fun h0 ↦ hv0 (by rw [← hdv', h0, smul_zero])
    have hle := minimum_le_norm (L.add_mem (L.smul_mem _ (b₀ 0).property)
      (L.smul_mem _ (b₀ 1).property)) hv'0
    have hnorm_v : ‖v‖ = (d : ℝ) * ‖v'‖ := by
      rw [← hdv', ← Int.cast_smul_eq_zsmul ℝ, norm_smul, Real.norm_eq_abs, Int.cast_natCast,
        abs_of_nonneg (Nat.cast_nonneg d)]
    have hd1 : d ≤ 1 := by exact_mod_cast (by nlinarith [norm_pos_iff.mpr hv'0] : (d : ℝ) ≤ 1)
    omega
  let a₀ : ℤ := Int.gcdA c₀ c₁
  let a₁ : ℤ := Int.gcdB c₀ c₁
  have hbez : a₀ * c₀ + a₁ * c₁ = 1 := by
    have h := (Int.gcd_eq_gcd_ab c₀ c₁).symm
    rw [hgcd, Nat.cast_one] at h
    linarith
  let v₂ : E := (-a₁) • (b₀ 0 : E) + a₀ • (b₀ 1 : E)
  have hb0_eq : (b₀ 0 : E) = a₀ • v - c₁ • v₂ := by
    rw [show (b₀ 0 : E) = (a₀ * c₀ + a₁ * c₁) • (b₀ 0 : E) from by rw [hbez, one_smul], hv_eq]
    dsimp only [v₂]
    module
  have hb1_eq : (b₀ 1 : E) = a₁ • v + c₀ • v₂ := by
    rw [show (b₀ 1 : E) = (a₀ * c₀ + a₁ * c₁) • (b₀ 1 : E) from by rw [hbez, one_smul], hv_eq]
    dsimp only [v₂]
    module
  let k : ℤ := ⌊⟪v₂, v⟫ / ‖v‖ ^ 2 + 1 / 2⌋
  let v₂' : E := v₂ - k • v
  have hv₂'L : v₂' ∈ L := L.sub_mem
    (L.add_mem (L.smul_mem _ (b₀ 0).property) (L.smul_mem _ (b₀ 1).property)) (L.smul_mem _ hvL)
  let t : ℝ := ⟪v₂', v⟫ / ‖v‖ ^ 2
  have ht_abs : |t| ≤ 1 / 2 := by
    have ht_eq : t = ⟪v₂, v⟫ / ‖v‖ ^ 2 - k := by
      simp only [t, v₂', inner_sub_left, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
      field_simp [hvpos.ne']
    rw [ht_eq]
    dsimp only [k]
    exact abs_le.mpr ⟨by linarith [Int.floor_le (⟪v₂, v⟫ / ‖v‖ ^ 2 + 1 / 2)],
      by linarith [Int.lt_floor_add_one (⟪v₂, v⟫ / ‖v‖ ^ 2 + 1 / 2)]⟩
  let v₂_perp : E := v₂' - t • v
  have horth : ⟪v₂_perp, v⟫ = 0 := by
    simp only [v₂_perp, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, t]
    field_simp [hvpos.ne']
    ring
  have hperp0 : v₂_perp ≠ 0 := fun h0 ↦ by
    have hv₂span : v₂ ∈ ℝ ∙ v := Submodule.mem_span_singleton.mpr ⟨t + k, by
      rw [add_smul, ← sub_eq_zero.mp h0, Int.cast_smul_eq_zsmul ℝ, sub_add_cancel]⟩
    have hLsub : Submodule.span ℝ (L : Set E) ≤ ℝ ∙ v := Submodule.span_le.mpr fun x hx ↦ by
      have hx' := congrArg (fun z : L ↦ (z : E)) (b₀.sum_repr ⟨x, hx⟩).symm
      simp only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul, hb0_eq, hb1_eq,
        ← Int.cast_smul_eq_zsmul ℝ] at hx'
      rw [hx']
      have hvL' : v ∈ ℝ ∙ v := Submodule.subset_span rfl
      exact (ℝ ∙ v).add_mem ((ℝ ∙ v).smul_mem _ ((ℝ ∙ v).sub_mem ((ℝ ∙ v).smul_mem _ hvL')
        ((ℝ ∙ v).smul_mem _ hv₂span))) ((ℝ ∙ v).smul_mem _ ((ℝ ∙ v).add_mem
        ((ℝ ∙ v).smul_mem _ hvL') ((ℝ ∙ v).smul_mem _ hv₂span)))
    rw [IsZLattice.span_top (K := ℝ) (L := L)] at hLsub
    have hle := Submodule.finrank_mono hLsub
    have h1 : finrank ℝ (ℝ ∙ v) = 1 := finrank_span_singleton hv0
    rw [finrank_top, hn] at hle
    omega
  have hv₂'0 : v₂' ≠ 0 := fun h0 ↦ hperp0 (by
    simp only [v₂_perp, t, h0, inner_zero_left, zero_div, zero_smul, sub_zero])
  have hge : (1 - t ^ 2) * ‖v‖ ^ 2 ≤ ‖v₂_perp‖ ^ 2 := by
    have hsq : ‖v₂'‖ ^ 2 = t ^ 2 * ‖v‖ ^ 2 + ‖v₂_perp‖ ^ 2 := by
      rw [show v₂' = t • v + v₂_perp from by simp only [v₂_perp, add_sub_cancel],
        norm_add_sq_real, real_inner_smul_left, real_inner_comm v₂_perp v, horth,
        mul_zero, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    nlinarith [pow_le_pow_left₀ (norm_nonneg v) (hvnorm ▸ minimum_le_norm hv₂'L hv₂'0) 2]
  refine ⟨v, v₂', v₂_perp, t, hvL, hv0, hvnorm, hv₂'L, hperp0, horth, ht_abs,
    by simp only [v₂_perp, add_sub_cancel], hge, fun w ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ x hx ↦ ?_⟩
  have hmv₂ : ⟪w, v₂⟫ = (m₂ + k * m₁ : ℤ) := by
    rw [show v₂ = v₂' + k • v from by simp only [v₂', sub_add_cancel], inner_add_right,
      ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, ← hm₁, ← hm₂]
    push_cast
    ring
  have hx' := congrArg (fun z : L ↦ (z : E)) (b₀.sum_repr ⟨x, hx⟩).symm
  simp only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul, hb0_eq, hb1_eq,
    ← Int.cast_smul_eq_zsmul ℝ] at hx'
  refine Submodule.mem_one.mpr ⟨b₀.repr ⟨x, hx⟩ 0 * (a₀ * m₁ - c₁ * (m₂ + k * m₁)) +
    b₀.repr ⟨x, hx⟩ 1 * (a₁ * m₁ + c₀ * (m₂ + k * m₁)), ?_⟩
  change algebraMap ℤ ℝ _ = ⟪w, x⟫
  rw [algebraMap_int_eq, eq_intCast]
  conv_rhs => rw [hx']
  simp only [inner_add_right, inner_sub_right, real_inner_smul_right, ← hm₁, hmv₂]
  push_cast
  ring

/-- In dimension `2`, `λ₁(L) * μ(L*) ≤ 2 ^ (-1 / 2) = 1 / √2 < 1` ([Banaszczyk1993],
Theorem 2.2 proof, printed p. 632). -/
theorem minimum_mul_coveringRadius_dual_le_inv_sqrt_two_of_finrank_eq_two
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (hn : finrank ℝ E = 2) :
    minimum L * coveringRadius (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) ≤
      1 / Real.sqrt 2 := by
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
  obtain ⟨v, v₂', v₂_perp, t, -, hv0, hvnorm, -, hperp0, horth, ht_abs, hdecomp, hge, hmemD⟩ :=
    exists_reduced_basis_pair_of_finrank_eq_two L hn
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hperp_pos : 0 < ‖v₂_perp‖ := norm_pos_iff.mpr hperp0
  let w₂ : E := (‖v₂_perp‖ ^ 2)⁻¹ • v₂_perp
  let w_perp : E := (‖v‖ ^ 2)⁻¹ • v
  let w₁ : E := (-t) • w₂ + w_perp
  have hw₂_v : ⟪w₂, v⟫ = 0 := by simp only [w₂, real_inner_smul_left, horth, mul_zero]
  have hw₂_v₂' : ⟪w₂, v₂'⟫ = 1 := by
    rw [hdecomp, inner_add_right, real_inner_smul_right, hw₂_v, mul_zero, zero_add]
    simp only [w₂, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [hperp_pos.ne']
  have hw₁_v : ⟪w₁, v⟫ = 1 := by
    simp only [w₁, inner_add_left, real_inner_smul_left, hw₂_v, mul_zero, zero_add,
      w_perp, real_inner_self_eq_norm_sq]
    field_simp [hvpos.ne']
  have hw₁_v₂' : ⟪w₁, v₂'⟫ = 0 := by
    rw [hdecomp, inner_add_right, real_inner_smul_right, hw₁_v, mul_one]
    simp only [w₁, w_perp, w₂, inner_add_left, real_inner_smul_left, real_inner_comm v₂_perp v,
      horth, mul_zero, add_zero, real_inner_self_eq_norm_sq]
    field_simp [hperp_pos.ne']
    ring
  have hw₂D : w₂ ∈ D := hmemD w₂ ⟨0, by simp only [Int.cast_zero, hw₂_v]⟩
    ⟨1, by simp only [Int.cast_one, hw₂_v₂']⟩
  have hw₁D : w₁ ∈ D := hmemD w₁ ⟨1, by simp only [Int.cast_one, hw₁_v]⟩
    ⟨0, by simp only [Int.cast_zero, hw₁_v₂']⟩
  have hw₂0 : w₂ ≠ 0 := smul_ne_zero (inv_ne_zero (sq_pos_of_pos hperp_pos).ne') hperp0
  have hw_perp0 : w_perp ≠ 0 := smul_ne_zero (inv_ne_zero (sq_pos_of_pos hvpos).ne') hv0
  have horth_w : ⟪w_perp, w₂⟫ = 0 := by
    simp only [w_perp, w₂, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm v₂_perp v, horth, mul_zero]
  have hnorm_w : ‖w₂‖ ≤ ‖w₁‖ := by
    have hmul : (1 - t ^ 2) * ‖w₂‖ ^ 2 ≤ ‖w_perp‖ ^ 2 := by
      simp only [w₂, w_perp, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (sq_pos_of_pos hperp_pos)),
        abs_of_pos (inv_pos.mpr (sq_pos_of_pos hvpos)), mul_pow]
      rw [show ((‖v₂_perp‖ ^ 2)⁻¹) ^ 2 * ‖v₂_perp‖ ^ 2 = (‖v₂_perp‖ ^ 2)⁻¹ by
          field_simp [hperp_pos.ne'],
        show ((‖v‖ ^ 2)⁻¹) ^ 2 * ‖v‖ ^ 2 = (‖v‖ ^ 2)⁻¹ by field_simp [hvpos.ne'],
        inv_eq_one_div, inv_eq_one_div, mul_one_div,
        div_le_div_iff₀ (sq_pos_of_pos hperp_pos) (sq_pos_of_pos hvpos)]
      linarith
    have hw₁_sq : ‖w₁‖ ^ 2 = t ^ 2 * ‖w₂‖ ^ 2 + ‖w_perp‖ ^ 2 := by
      rw [show w₁ = (-t) • w₂ + w_perp from rfl, norm_add_sq_real, real_inner_smul_left,
        real_inner_comm w_perp w₂, horth_w, mul_zero, mul_zero, add_zero, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs, neg_sq]
    exact le_of_sq_le_sq (by nlinarith) (norm_nonneg w₁)
  have hcov := coveringRadius_le_div_sqrt_two_of_finrank_eq_two D hn hw₁D hw₂D hw₂0 hw_perp0
    horth_w (by simpa only [abs_neg] using ht_abs) rfl hnorm_w
  have hwp_norm : ‖w_perp‖ = (minimum L)⁻¹ := by
    rw [← hvnorm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hvpos)),
      sq, mul_inv, mul_assoc, inv_mul_cancel₀ hvpos.ne', mul_one]
  rw [hwp_norm, inv_eq_one_div, div_div] at hcov
  calc
    minimum L * coveringRadius D
      ≤ minimum L * (1 / (minimum L * Real.sqrt 2)) :=
        mul_le_mul_of_nonneg_left hcov (minimum_nonneg L)
    _ = 1 / Real.sqrt 2 := by
        rw [← hvnorm]
        field_simp [hvpos.ne', (Real.sqrt_pos.mpr zero_lt_two).ne']

end LowerAndLowDim

section Theorem22

private theorem one_div_sqrt_two_pi_lt_inv_sqrt_two :
    1 / Real.sqrt (2 * Real.pi) < 1 / Real.sqrt 2 := by
  refine div_lt_div_of_pos_left zero_lt_one (Real.sqrt_pos.mpr zero_lt_two) ?_
  exact Real.sqrt_lt_sqrt zero_lt_two.le (by linarith [Real.pi_gt_three])

private theorem banaszczyk_cov_const_cube_lt_quarter :
    ((1 / Real.sqrt 2) * Real.sqrt (2 * Real.pi * Real.exp 1) *
      Real.exp (-Real.pi * (1 / Real.sqrt 2) ^ 2)) ^ 3 < 1 / 4 := by
  rw [show (1 / Real.sqrt 2) ^ 2 = 1 / 2 by rw [one_div_pow, Real.sq_sqrt zero_le_two]]
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have he_gt : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hnum : (16 * (3.15 : ℝ) ^ 3) ^ 4 < (2.718 : ℝ) ^ 25 := by norm_num
  real_log [hpi_gt, hpi_lt, he_gt, hnum]

private theorem neg_tsum_gaussianWeight_le_tsum_cos
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Submodule ℤ E) (s : ℝ) (u : E) (T : Set L)
    (hsumL : Summable (fun v : L ↦ gaussianWeight s (v : E)))
    (hsumf : Summable (fun v : L ↦
      gaussianWeight s (v : E) * Real.cos (2 * Real.pi * ⟪u, (v : E)⟫))) :
    -(∑' v : T, gaussianWeight s (v : E)) ≤
      ∑' v : T, gaussianWeight s (v : E) * Real.cos (2 * Real.pi * ⟪u, (v : E)⟫) := by
  rw [← tsum_neg]
  exact Summable.tsum_le_tsum (fun v ↦ by
    nlinarith [Real.neg_one_le_cos (2 * Real.pi * ⟪u, (v.val : E)⟫),
      gaussianWeight_pos s (v.val : E)]) (hsumL.subtype _).neg (hsumf.subtype _)

private theorem gaussianMass_dual_gt_of_minimum_gt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {s : ℝ} (hs : 0 < s) (u : E)
    (hmin : 1 / Real.sqrt 2 * s * Real.sqrt (finrank ℝ E) < minimum L) :
    (1 - 2 * ((1 / Real.sqrt 2) * Real.sqrt (2 * Real.pi * Real.exp 1) *
        Real.exp (-Real.pi * (1 / Real.sqrt 2) ^ 2)) ^ finrank ℝ E) *
      gaussianMass (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (1 / s) 0 <
      gaussianMass (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (1 / s) u := by
  classical
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
  have : DiscreteTopology D := discreteTopology_dualSubmodule L
  have : IsZLattice ℝ D := isZLattice_dualSubmodule L
  have hs' : 0 < 1 / s := one_div_pos.mpr hs
  have hD_dual : LinearMap.BilinForm.dualSubmodule (innerₗ E) D = L := dualSubmodule_dualSubmodule L
  have hsumL : Summable (fun v : L ↦ gaussianWeight s (v : E)) := by
    simpa only [sub_zero] using summable_gaussianWeight L s hs 0
  let f : L → ℝ := fun v ↦ gaussianWeight s (v : E) * Real.cos (2 * Real.pi * ⟪u, (v : E)⟫)
  have hsumf : Summable f := Summable.of_norm_bounded hsumL fun v ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianWeight_pos _ _).le]
    exact mul_le_of_le_one_right (gaussianWeight_pos _ _).le (Real.abs_cos_le_one _)
  have hsplit_f : 1 + ∑' v : ↥{v : L | v ≠ 0}, f v = ∑' v : L, f v := by
    have h := hsumf.sum_add_tsum_compl (s := {0})
    have hset : (↑({0} : Finset L) : Set L)ᶜ = {v : L | v ≠ 0} := by
      ext v
      simp only [Finset.coe_singleton, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    rw [hset] at h
    simpa only [Finset.sum_singleton, f, Submodule.coe_zero, gaussianWeight, norm_zero,
      zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div, Real.exp_zero, inner_zero_right,
      Real.cos_zero, mul_one] using h
  have htail_ge := neg_tsum_gaussianWeight_le_tsum_cos L s u {v : L | v ≠ 0} hsumL hsumf
  have htail_sub : {v : L | v ≠ 0} ⊆
      {v : L | 1 / Real.sqrt 2 * s * Real.sqrt (finrank ℝ E) < ‖(v : E) - 0‖} := by
    intro v hv
    rw [Set.mem_ofPred_eq, sub_zero]
    exact hmin.trans_le (minimum_le_norm v.property fun h0 ↦ hv (Subtype.ext h0))
  have htail_le : (∑' v : ↥{v : L | v ≠ 0}, gaussianWeight s (v : E)) ≤
      ∑' v : ↥{v : L | 1 / Real.sqrt 2 * s * Real.sqrt (finrank ℝ E) < ‖(v : E) - 0‖},
        gaussianWeight s ((v : E) - 0) :=
    (hsumL.subtype _).tsum_le_tsum_of_inj (Set.inclusion htail_sub)
      (Set.inclusion_injective htail_sub) (fun _ _ ↦ (gaussianWeight_pos _ _).le)
      (fun _ ↦ by simp only [sub_zero, le_rfl]) ((summable_gaussianWeight L s hs 0).subtype _)
  have hban := tsum_gaussianWeight_norm_sub_gt_lt L s hs 0 (1 / Real.sqrt 2)
    one_div_sqrt_two_pi_lt_inv_sqrt_two
  have hnz_eq : ∑' v : ↥{v : L | v ≠ 0}, gaussianWeight s (v : E) = gaussianMass L s 0 - 1 :=
    (gaussianMass_zero_sub_one_eq_tsum L s hs).symm
  have hcos_gt :
      (1 - 2 * ((1 / Real.sqrt 2) * Real.sqrt (2 * Real.pi * Real.exp 1) *
        Real.exp (-Real.pi * (1 / Real.sqrt 2) ^ 2)) ^ finrank ℝ E) * gaussianMass L s 0 <
        ∑' v : L, f v := by
    linarith
  have hpois_u := gaussianMass_eq_tsum_dual_cos D (1 / s) hs' u
  have hpois_0 := gaussianMass_zero_poisson_eq D (1 / s) hs'
  let eDL : LinearMap.BilinForm.dualSubmodule (innerₗ E) D ≃ L :=
    (LinearEquiv.ofEq _ _ hD_dual).toEquiv
  have htsum_eq : (∑' w : LinearMap.BilinForm.dualSubmodule (innerₗ E) D,
      gaussianWeight (1 / (1 / s)) (w : E) * Real.cos (2 * Real.pi * ⟪u, (w : E)⟫)) =
      ∑' v : L, f v := by
    simp only [one_div_one_div]
    exact eDL.tsum_eq f
  have hfac : 0 < (1 / s) ^ finrank ℝ E / covolume D volume :=
    div_pos (pow_pos hs' _) (covolume_pos D volume)
  rw [hpois_u, hpois_0, htsum_eq, hD_dual, one_div_one_div]
  nlinarith

/-- **Banaszczyk's covering-radius transference theorem** ([Banaszczyk1993], Theorem 2.2,
printed p. 632): for every full-rank discrete lattice `L` in a finite-dimensional real inner
product space `E` of dimension `n = finrank ℝ E` (including `n = 0`),
`λ₁(L) * μ(L*) ≤ n / 2`. -/
theorem minimum_mul_coveringRadius_dual_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    minimum L * coveringRadius (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) ≤
      (finrank ℝ E : ℝ) / 2 := by
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
  have : DiscreteTopology D := discreteTopology_dualSubmodule L
  have : IsZLattice ℝ D := isZLattice_dualSubmodule L
  rcases Nat.lt_trichotomy (finrank ℝ E) 2 with hn2 | hn2 | hn3
  · rcases Nat.lt_trichotomy (finrank ℝ E) 1 with hn0 | hn1 | hn1'
    · have hsub : Subsingleton E := finrank_zero_iff.mp (Nat.lt_one_iff.mp hn0)
      rw [Subsingleton.elim L ⊥, minimum_bot, coveringRadius_eq_zero_of_subsingleton,
        Nat.lt_one_iff.mp hn0, Nat.cast_zero, zero_div, mul_zero]
    · rw [minimum_mul_coveringRadius_dual_eq_half_of_finrank_eq_one L hn1, hn1, Nat.cast_one]
    · omega
  · have h2 := minimum_mul_coveringRadius_dual_le_inv_sqrt_two_of_finrank_eq_two L hn2
    have hsqrt : 1 / Real.sqrt 2 ≤ (finrank ℝ E : ℝ) / 2 := by
      rw [hn2, Nat.cast_ofNat, div_self two_ne_zero]
      exact div_le_one_of_le₀ (Real.one_le_sqrt.mpr (by norm_num)) (Real.sqrt_nonneg 2)
    exact h2.trans hsqrt
  · have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
    have : ProperSpace E := FiniteDimensional.proper ℝ E
    have hmin_pos : 0 < minimum L := minimum_pos (ne_bot L)
    have hcov_pos : 0 < coveringRadius D := coveringRadius_pos D
    by_contra! hgt
    let c : ℝ := 1 / Real.sqrt 2
    have hc : 1 / Real.sqrt (2 * Real.pi) < c := one_div_sqrt_two_pi_lt_inv_sqrt_two
    have hn_pos : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.mpr (by omega)
    have hsqrt_pos : 0 < Real.sqrt (finrank ℝ E) := Real.sqrt_pos.mpr hn_pos
    have hc_pos : 0 < c := by positivity
    have hgap : c * Real.sqrt (finrank ℝ E) / coveringRadius D <
        minimum L / (c * Real.sqrt (finrank ℝ E)) := by
      rw [div_lt_div_iff₀ hcov_pos (by positivity)]
      have hsq : (c * Real.sqrt (finrank ℝ E)) * (c * Real.sqrt (finrank ℝ E)) =
          (finrank ℝ E : ℝ) / 2 := by
        rw [show (c * Real.sqrt (finrank ℝ E)) * (c * Real.sqrt (finrank ℝ E)) =
          c ^ 2 * (Real.sqrt (finrank ℝ E) * Real.sqrt (finrank ℝ E)) by ring,
          Real.mul_self_sqrt hn_pos.le]
        simp only [c, one_div, inv_pow, Real.sq_sqrt zero_le_two]
        ring
      nlinarith
    obtain ⟨s, hs_gt, hs_lt⟩ := exists_between hgap
    have hs : 0 < s := (div_pos (by positivity) hcov_pos).trans hs_gt
    have hs' : 0 < 1 / s := one_div_pos.mpr hs
    have hR₁ : c * s * Real.sqrt (finrank ℝ E) < minimum L := by
      linarith [(lt_div_iff₀ (by positivity : 0 < c * Real.sqrt (finrank ℝ E))).mp hs_lt]
    have hR₂ : c * (1 / s) * Real.sqrt (finrank ℝ E) < coveringRadius D := by
      rw [mul_one_div, mul_comm _ (Real.sqrt _), ← mul_div_assoc, div_lt_iff₀ hs]
      linarith [(div_lt_iff₀ hcov_pos).mp hs_gt]
    obtain ⟨u, hu⟩ := (lt_coveringRadius_iff D).mp hR₂
    have huniv : {w : D | c * (1 / s) * Real.sqrt (finrank ℝ E) < ‖(w : E) - u‖} =
        Set.univ := Set.eq_univ_iff_forall.mpr fun w ↦ by
      rw [Set.mem_ofPred_eq, ← dist_eq_norm, dist_comm]
      exact hu.trans_le (Metric.infDist_le_dist_of_mem w.property)
    have hupp := tsum_gaussianWeight_norm_sub_gt_lt D (1 / s) hs' u c hc
    rw [huniv, tsum_univ (fun w : D ↦ gaussianWeight (1 / s) ((w : E) - u))] at hupp
    have hlow := gaussianMass_dual_gt_of_minimum_gt L hs u hR₁
    let C : ℝ := c * Real.sqrt (2 * Real.pi * Real.exp 1) * Real.exp (-Real.pi * c ^ 2)
    have hC_lt : C < 1 := banaszczykConstant_lt_one hc
    have hC_pow : C ^ finrank ℝ E ≤ C ^ 3 := pow_le_pow_of_le_one (by positivity) hC_lt.le hn3
    have hC3 : C ^ 3 < 1 / 4 := banaszczyk_cov_const_cube_lt_quarter
    have hm_pos := gaussianMass_pos D (1 / s) hs' 0
    have hcmp := lt_of_mul_lt_mul_right (hlow.trans hupp) hm_pos.le
    change 1 - 2 * C ^ finrank ℝ E < C ^ finrank ℝ E at hcmp
    linarith

end Theorem22

section Theorem23

private theorem one_div_sqrt_two_pi_lt_ninety_nine_hundredths :
    1 / Real.sqrt (2 * Real.pi) < (99 / 100 : ℝ) := by
  rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by positivity))]
  have hsq : (1 : ℝ) ^ 2 < ((99 / 100 : ℝ) * Real.sqrt (2 * Real.pi)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith [Real.pi_gt_three]
  nlinarith [Real.sqrt_nonneg (2 * Real.pi)]

private theorem banaszczyk_23_const_sq_lt :
    21 * ((99 / 100 : ℝ) * Real.sqrt (2 * Real.pi * Real.exp 1) *
      Real.exp (-Real.pi * (99 / 100 : ℝ) ^ 2)) ^ 2 < 1 := by
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have he_gt : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hnum : 21 * (99 / 100 : ℝ) ^ 2 * 2 * 3.15 < (2.7 : ℝ) ^ 5 := by norm_num
  real_log [hpi_gt, hpi_lt, he_gt, hnum]

private theorem exists_dual_cos_inner_le_of_finrank_eq_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hn : finrank ℝ E = 1) {u : E} (hu : u ∉ L) :
    ∃ v ∈ LinearMap.BilinForm.dualSubmodule (innerₗ E) L,
      Real.cos (2 * Real.pi * ⟪u, v⟫) ≤ 1 / 10 ∧
        ‖v‖ * Metric.infDist u (L : Set E) ≤ (finrank ℝ E : ℝ) := by
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  obtain ⟨v₀, hv₀L, hv₀0, hv₀norm⟩ := exists_norm_eq_minimum (ne_bot L)
  have hv₀pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀0
  have hspan : Submodule.span ℝ {v₀} = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hv₀0, hn])
  have hmemL : ∀ x ∈ L, ∃ m : ℤ, x = m • v₀ := fun x hx ↦ by
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top : x ∈ _)
    by_cases hfr : r - ⌊r⌋ = 0
    · exact ⟨⌊r⌋, by rw [← Int.cast_smul_eq_zsmul ℝ, ← sub_eq_zero.mp hfr]⟩
    · exfalso
      have hmem : (r - ⌊r⌋) • v₀ ∈ L := by
        simpa only [sub_smul, Int.cast_smul_eq_zsmul] using L.sub_mem hx (L.smul_mem ⌊r⌋ hv₀L)
      have hle := minimum_le_norm hmem (smul_ne_zero hfr hv₀0)
      rw [← hv₀norm, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr (Int.floor_le r))] at hle
      nlinarith [Int.lt_floor_add_one r]
  let w₀ : E := (‖v₀‖ ^ 2)⁻¹ • v₀
  have hw₀D : w₀ ∈ D := fun x hx ↦ by
    obtain ⟨m, rfl⟩ := hmemL x hx
    refine Submodule.mem_one.mpr ⟨m, ?_⟩
    simp only [w₀, innerₗ_apply_apply, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, algebraMap_int_eq, eq_intCast]
    field_simp [hv₀pos.ne']
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top : u ∈ _)
  let k : ℤ := ⌊r + 1 / 2⌋
  let δ : ℝ := r - k
  have hδ_le : |δ| ≤ 1 / 2 := by
    dsimp only [δ, k]
    exact abs_le.mpr ⟨by linarith [Int.floor_le (r + 1 / 2)],
      by linarith [Int.lt_floor_add_one (r + 1 / 2)]⟩
  have hδ0 : δ ≠ 0 := fun h0 ↦
    hu (by
      rw [show r = (k : ℝ) from sub_eq_zero.mp h0, Int.cast_smul_eq_zsmul]
      exact L.smul_mem k hv₀L)
  have hδ_pos : 0 < |δ| := abs_pos.mpr hδ0
  have hinf_le : Metric.infDist (r • v₀) (L : Set E) ≤ |δ| * ‖v₀‖ := by
    refine (Metric.infDist_le_dist_of_mem (L.smul_mem k hv₀L)).trans_eq ?_
    rw [dist_eq_norm, ← Int.cast_smul_eq_zsmul ℝ, ← sub_smul, norm_smul, Real.norm_eq_abs]
  let m : ℕ := ⌊1 / (2 * |δ|)⌋₊
  have hm_ge1 : 1 ≤ m :=
    Nat.le_floor (by rw [Nat.cast_one]; exact (one_le_div (by positivity)).mpr (by linarith))
  have hmδ_le : (m : ℝ) * |δ| ≤ 1 / 2 := by
    have hfl : (m : ℝ) ≤ 1 / (2 * |δ|) := Nat.floor_le (by positivity)
    calc
      (m : ℝ) * |δ| ≤ 1 / (2 * |δ|) * |δ| := mul_le_mul_of_nonneg_right hfl hδ_pos.le
      _ = 1 / 2 := by field_simp [hδ_pos.ne']
  have hmδ_ge : 1 / 4 < (m : ℝ) * |δ| := by
    have h1 : 1 < ((m : ℝ) + 1) * (2 * |δ|) :=
      (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one (1 / (2 * |δ|)))
    rcases eq_or_lt_of_le hm_ge1 with hm1 | hm2
    · have hmR : (m : ℝ) = 1 := by exact_mod_cast hm1.symm
      nlinarith
    · have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      nlinarith
  refine ⟨(m : ℤ) • w₀, D.smul_mem (m : ℤ) hw₀D, ?_, ?_⟩
  · have hinner : ⟪r • v₀, (m : ℤ) • w₀⟫ = (m : ℝ) * k + (m : ℝ) * δ := by
      simp only [w₀, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hkv : r = k + δ := by simp only [δ, add_sub_cancel]
      rw [hkv]
      field_simp [hv₀pos.ne']
    have hcos_eq : Real.cos (2 * Real.pi * ⟪r • v₀, (m : ℤ) • w₀⟫) =
        Real.cos (2 * Real.pi * ((m : ℝ) * |δ|)) := by
      rw [hinner, mul_add, add_comm, show 2 * Real.pi * ((m : ℝ) * (k : ℝ)) =
        ((m : ℤ) * k : ℤ) * (2 * Real.pi) by push_cast; ring, Real.cos_add_int_mul_two_pi]
      rcases abs_choice δ with hpos | hneg
      · rw [hpos]
      · rw [hneg, mul_neg, mul_neg, Real.cos_neg]
    rw [hcos_eq]
    have hnonpos : Real.cos (2 * Real.pi * ((m : ℝ) * |δ|)) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le
        (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    exact hnonpos.trans (by norm_num)
  · have hnorm_v : ‖(m : ℤ) • w₀‖ = (m : ℝ) / ‖v₀‖ := by
      rw [← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Nat.cast_nonneg m)]
      simp only [w₀, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hv₀pos))]
      field_simp [hv₀pos.ne']
    rw [hnorm_v, hn, Nat.cast_one]
    calc
      (m : ℝ) / ‖v₀‖ * Metric.infDist (r • v₀) (L : Set E)
        ≤ (m : ℝ) / ‖v₀‖ * (|δ| * ‖v₀‖) :=
          mul_le_mul_of_nonneg_left hinf_le (by positivity)
      _ = (m : ℝ) * |δ| := by field_simp [hv₀pos.ne']
      _ ≤ 1 / 2 := hmδ_le
      _ ≤ 1 := by norm_num

/-- **Banaszczyk's inhomogeneous dual cosine-distance transference theorem** ([Banaszczyk1993],
Theorem 2.3, printed pp. 632–633): for every full-rank discrete lattice `L` in a nontrivial
finite-dimensional real inner product space `E` of dimension `n = finrank ℝ E ≥ 1` and every
`u ∉ L`, there exists `v ∈ L*` such that `cos (2π ⟪u, v⟫) ≤ 1 / 10` and
`‖v‖ * Metric.infDist u (L : Set E) ≤ n`. -/
theorem exists_dual_cos_inner_le_and_norm_mul_infDist_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {u : E} (hu : u ∉ L) :
    ∃ v ∈ LinearMap.BilinForm.dualSubmodule (innerₗ E) L,
      Real.cos (2 * Real.pi * ⟪u, v⟫) ≤ 1 / 10 ∧
        ‖v‖ * Metric.infDist u (L : Set E) ≤ (finrank ℝ E : ℝ) := by
  have hnpos : 0 < finrank ℝ E := Module.finrank_pos
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hnpos) with hn1 | hn2
  · exact exists_dual_cos_inner_le_of_finrank_eq_one L hn1.symm hu
  · classical
    let _ : MeasurableSpace E := borel E
    have _ : BorelSpace E := ⟨rfl⟩
    let D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
    have : DiscreteTopology D := discreteTopology_dualSubmodule L
    have : IsZLattice ℝ D := isZLattice_dualSubmodule L
    have hclosed : IsClosed (L : Set E) := L.toAddSubgroup.isClosed_of_discreteTopology
    let d : ℝ := Metric.infDist u (L : Set E)
    have hd_pos : 0 < d := (hclosed.notMem_iff_infDist_pos ⟨0, L.zero_mem⟩).mp hu
    have hsqrt_pos : 0 < Real.sqrt (finrank ℝ E) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr hnpos)
    let s : ℝ := d / Real.sqrt (finrank ℝ E)
    have hs : 0 < s := div_pos hd_pos hsqrt_pos
    have hs' : 0 < 1 / s := one_div_pos.mpr hs
    let c : ℝ := 99 / 100
    have hc : 1 / Real.sqrt (2 * Real.pi) < c := one_div_sqrt_two_pi_lt_ninety_nine_hundredths
    let C : ℝ := c * Real.sqrt (2 * Real.pi * Real.exp 1) * Real.exp (-Real.pi * c ^ 2)
    have hC_lt : C < 1 := banaszczykConstant_lt_one hc
    have hC_pow : C ^ finrank ℝ E ≤ C ^ 2 := pow_le_pow_of_le_one (by positivity) hC_lt.le hn2
    have hC2 : 21 * C ^ 2 < 1 := banaszczyk_23_const_sq_lt
    have huniv : {z : L | c * s * Real.sqrt (finrank ℝ E) < ‖(z : E) - u‖} =
        Set.univ := Set.eq_univ_iff_forall.mpr fun z ↦ by
      rw [Set.mem_ofPred_eq, ← dist_eq_norm, dist_comm]
      have hcsd : c * s * Real.sqrt (finrank ℝ E) = c * d := by
        simp only [s]
        field_simp [hsqrt_pos.ne']
      rw [hcsd]
      exact (mul_lt_of_lt_one_left hd_pos (by norm_num [c])).trans_le
        (Metric.infDist_le_dist_of_mem z.property)
    have htail_L := tsum_gaussianWeight_norm_sub_gt_lt L s hs u c hc
    rw [huniv, tsum_univ (fun z : L ↦ gaussianWeight s ((z : E) - u))] at htail_L
    have hpois_u := gaussianMass_eq_tsum_dual_cos L s hs u
    have hpois_0 := gaussianMass_zero_poisson_eq L s hs
    have hfac : 0 < s ^ finrank ℝ E / covolume L volume :=
      div_pos (pow_pos hs _) (covolume_pos L volume)
    have hcos_upp :
        (∑' w : D, gaussianWeight (1 / s) (w : E) * Real.cos (2 * Real.pi * ⟪u, (w : E)⟫)) <
          C ^ finrank ℝ E * gaussianMass D (1 / s) 0 := by
      change gaussianMass L s u < C ^ finrank ℝ E * gaussianMass L s 0 at htail_L
      rw [hpois_u, hpois_0, mul_left_comm] at htail_L
      exact lt_of_mul_lt_mul_left htail_L hfac.le
    by_contra! hbad
    let T : Set D := {w : D | c * (1 / s) * Real.sqrt (finrank ℝ E) < ‖(w : E) - 0‖}
    have hsumD : Summable (fun w : D ↦ gaussianWeight (1 / s) (w : E)) := by
      simpa only [sub_zero] using summable_gaussianWeight D (1 / s) hs' 0
    let f : D → ℝ := fun w ↦
      gaussianWeight (1 / s) (w : E) * Real.cos (2 * Real.pi * ⟪u, (w : E)⟫)
    have hsumf : Summable f := Summable.of_norm_bounded hsumD fun w ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianWeight_pos _ _).le]
      exact mul_le_of_le_one_right (gaussianWeight_pos _ _).le (Real.abs_cos_le_one _)
    have hT_lt := tsum_gaussianWeight_norm_sub_gt_lt D (1 / s) hs' 0 c hc
    change (∑' w : T, gaussianWeight (1 / s) ((w : E) - 0)) <
        C ^ finrank ℝ E * gaussianMass D (1 / s) 0 at hT_lt
    have hsplit_D : (∑' w : T, gaussianWeight (1 / s) (w : E)) +
        (∑' w : ↥(Tᶜ), gaussianWeight (1 / s) (w : E)) = gaussianMass D (1 / s) 0 := by
      simpa only [gaussianMass, sub_zero] using hsumD.tsum_subtype_add_tsum_subtype_compl T
    have hsplit_f : (∑' w : T, f w) + (∑' w : ↥(Tᶜ), f w) = ∑' w : D, f w :=
      hsumf.tsum_subtype_add_tsum_subtype_compl T
    have hT_ge := neg_tsum_gaussianWeight_le_tsum_cos D (1 / s) u T hsumD hsumf
    have hTc_ge : (1 / 10 : ℝ) * (∑' w : ↥(Tᶜ), gaussianWeight (1 / s) (w : E)) ≤
        ∑' w : ↥(Tᶜ), f w := by
      rw [← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun w ↦ ?_) ((hsumD.subtype _).mul_left _) (hsumf.subtype _)
      have hw_le : ‖(w.val : E)‖ ≤ c * (1 / s) * Real.sqrt (finrank ℝ E) := by
        simpa only [T, Set.mem_compl_iff, Set.mem_ofPred_eq, sub_zero, not_lt] using w.property
      have hmul_le : ‖(w.val : E)‖ * d ≤ (finrank ℝ E : ℝ) := by
        calc
          ‖(w.val : E)‖ * d ≤ (c * (1 / s) * Real.sqrt (finrank ℝ E)) * d :=
            mul_le_mul_of_nonneg_right hw_le hd_pos.le
          _ = c * (finrank ℝ E : ℝ) := by
              simp only [s]
              field_simp [hd_pos.ne', hsqrt_pos.ne']
              rw [Real.sq_sqrt (Nat.cast_nonneg _)]
          _ ≤ (finrank ℝ E : ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg _) (by norm_num [c])
      have hcos_gt : 1 / 10 < Real.cos (2 * Real.pi * ⟪u, (w.val : E)⟫) := by_contra fun hle ↦
        (hbad (w.val : E) w.val.property (not_lt.mp hle)).not_ge hmul_le
      nlinarith [gaussianWeight_pos (1 / s) (w.val : E)]
    have hlow : (1 / 10 - 11 / 10 * C ^ finrank ℝ E) * gaussianMass D (1 / s) 0 <
        ∑' w : D, f w := by
      simp only [sub_zero] at hT_lt
      linarith
    have hm_pos := gaussianMass_pos D (1 / s) hs' 0
    have hcmp := lt_of_mul_lt_mul_right (hlow.trans hcos_upp) hm_pos.le
    linarith

end Theorem23

end Cslib.ForMathlib.ZLattice
