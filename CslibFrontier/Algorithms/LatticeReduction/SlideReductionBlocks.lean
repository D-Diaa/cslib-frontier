/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LatticeReduction.Potential
public import CslibFrontier.Foundations.Analysis.Lattice.NormalizedDet

import CslibFrontier.Foundations.Analysis.Lattice.SublatticeDet
import CslibFrontier.Tactic.LinarithCast

/-!
# Local blocks, reversed dual bases, and twin-reduction bounds for slide reduction

This module develops the local building blocks used by Gama–Nguyen and Aggarwal–Li–Nguyen slide
reduction following [AggarwalLiNguyenStephensDavidowitz2019]: Hermite's constant `γ_k`, projected
basis blocks `B_{[a..a+l)}`, reversed dual bases `B^{-s}`, local `δ`-SVP/HSVP/DSVP/DHSVP and
twin-reduction predicates, Fact 2.1, and Lemma 2.2 (the gluing lemma). See `SlideReduction` for
the global `IsSlideReduced`, `IsSmallSlideReduced`, `IsGenSlideReduced` predicates, structural
approximation bounds, potential-function termination, and Mordell's inequality.

Note on dual reduction: in `[AggarwalLiNguyenStephensDavidowitz2019]` (§2.3, p. 8), the full
`δ`-DSVP-reduced predicate additionally bundles `1/3`-LLL-reducedness of the dual block solely to
bound intermediate bit-sizes; the geometric approximation bounds, gluing lemma, and round
potential decrease use only the dual-SVP condition `IsDualSVPReduced`, which we keep separate here
(see `IsReduced` / `IsSizeReduced` in `Reduced.lean` for LLL/size reduction).

## Main definitions

* `Cslib.Algorithms.LatticeReduction.hermiteConstant`: Hermite's constant `γ_k`.
* `Cslib.Algorithms.LatticeReduction.projBlock`: projected basis block `B_{[a..a+l)}`.
* `Cslib.Algorithms.LatticeReduction.revDualFamily`: reversed dual basis `B^{-s}`.
* `Cslib.Algorithms.LatticeReduction.IsSVPReduced`,
  `Cslib.Algorithms.LatticeReduction.IsHSVPReduced`,
  `Cslib.Algorithms.LatticeReduction.IsDualSVPReduced`,
  `Cslib.Algorithms.LatticeReduction.IsDualHSVPReduced`,
  `Cslib.Algorithms.LatticeReduction.IsTwinReduced`: local block reduction conditions (§2.3).

## Main results

* `Cslib.Algorithms.LatticeReduction.minimum_le_sqrt_hermiteConstant_mul_latticeDet`: rank-`k`
  Hermite transfer `λ₁(Λ) ≤ √(γ_k) · det(Λ)^{1/k}`.
* `Cslib.Algorithms.LatticeReduction.IsTwinReduced.norm_zero_le`,
  `Cslib.Algorithms.LatticeReduction.IsTwinReduced.latticeDet_rpow_bounds`: Fact 2.1 (§2.3,
  eqs. (3)–(4)).
* `Cslib.Algorithms.LatticeReduction.gluing_svp`,
  `Cslib.Algorithms.LatticeReduction.gluing_hsvp`: Lemma 2.2 (the gluing lemma, §2.3).

## References

* [D. Aggarwal, J. Li, P. Q. Nguyen, and N. Stephens-Davidowitz, *Slide Reduction,
  Revisited—Filling the Gaps in SVP Approximation*][AggarwalLiNguyenStephensDavidowitz2019]
-/

public section

namespace Cslib.Algorithms.LatticeReduction

open InnerProductSpace MeasureTheory Module ZLattice
open scoped RealInnerProductSpace

/-! ### 1. Hermite's constant -/

section HermiteConstant

/-- The set of normalized squared-minimum ratios `λ₁(L)² / covolume(L)^{2/k}` over full-rank
discrete lattices `L` in `EuclideanSpace ℝ (Fin k)`. -/
private def hermiteRatioSet (k : ℕ) : Set ℝ :=
  { r : ℝ | ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin k)))
    (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
    r = ZLattice.minimum L ^ 2 / ZLattice.covolume L volume ^ ((2 : ℝ) / k) }

/-- Hermite's constant `γ_k = sup (λ₁(L)² / det(L)^{2/k})` over full-rank discrete lattices `L`
in `EuclideanSpace ℝ (Fin k)` (`[AggarwalLiNguyenStephensDavidowitz2019]`, §1, p. 1). Returns `0`
when `k = 0`. -/
noncomputable def hermiteConstant (k : ℕ) : ℝ :=
  if 0 < k then sSup (hermiteRatioSet k) else 0

@[simp]
theorem hermiteConstant_zero : hermiteConstant 0 = 0 := by
  simp [hermiteConstant]

private theorem le_of_mem_hermiteRatioSet {k : ℕ} (hk : 0 < k) {r : ℝ}
    (hr : r ∈ hermiteRatioSet k) : r ≤ k := by
  obtain ⟨L, _, _, rfl⟩ := hr
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hcov : 0 < ZLattice.covolume L volume := ZLattice.covolume_pos L volume
  have hmin := ZLattice.minimum_le_sqrt_mul_covolume_rpow L
  have hsq : ZLattice.minimum L ^ 2 ≤
      (k : ℝ) * ZLattice.covolume L volume ^ ((2 : ℝ) / k) := by
    have hpow := pow_le_pow_left₀ (ZLattice.minimum_nonneg L) hmin 2
    rw [Fintype.card_fin, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k), ← Real.rpow_natCast (_ ^ _),
      ← Real.rpow_mul hcov.le, Nat.cast_ofNat, inv_mul_eq_div] at hpow
    exact hpow
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hcov _)).2 hsq

private theorem hermiteRatioSet_bddAbove {k : ℕ} (hk : 0 < k) :
    BddAbove (hermiteRatioSet k) :=
  ⟨k, fun _ hr => le_of_mem_hermiteRatioSet hk hr⟩

/-- Every nonzero integer linear combination of an orthonormal family has norm at least `1`. -/
theorem orthonormal_norm_ge_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {l : ℕ} {u : Fin l → E} (hu : Orthonormal ℝ u) {v : E}
    (hv : v ∈ Submodule.span ℤ (Set.range u)) (hv0 : v ≠ 0) : (1 : ℝ) ≤ ‖v‖ := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hv
  have hex : ∃ i₀ : Fin l, c i₀ ≠ 0 := by
    by_contra hno
    exact hv0 (Finset.sum_eq_zero fun i _ => by
      have : c i = 0 := by by_contra hi; exact hno ⟨i, hi⟩
      simp [this])
  obtain ⟨i₀, hi₀⟩ := hex
  have hsum : ∑ i, ⟪(c i : ℝ) • u i, ∑ j, (c j : ℝ) • u j⟫_ℝ = ∑ i, (c i : ℝ) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        hu.1 i, one_pow, mul_one, sq]
    · intro j _ hji
      rw [real_inner_smul_left, real_inner_smul_right, hu.2 hji.symm, mul_zero, mul_zero]
  have hsq : (1 : ℝ) ≤ ‖∑ i, c i • u i‖ ^ 2 := by
    simp_rw [← Int.cast_smul_eq_zsmul ℝ]
    rw [← real_inner_self_eq_norm_sq, sum_inner, hsum]
    have h1 : (1 : ℤ) ≤ c i₀ ^ 2 := by nlinarith [Int.one_le_abs hi₀, sq_abs (c i₀)]
    exact (show (1 : ℝ) ≤ (c i₀ : ℝ) ^ 2 by exact_mod_cast h1).trans
      (Finset.single_le_sum (fun i _ => sq_nonneg (c i : ℝ)) (Finset.mem_univ i₀))
  have habs : (1 : ℝ) ≤ |‖∑ i, c i • u i‖| := (one_le_sq_iff_one_le_abs _).1 hsq
  rwa [abs_of_nonneg (norm_nonneg _)] at habs

private theorem minimum_euclidean_basisFun {k : ℕ} (hk : 0 < k) :
    ZLattice.minimum (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin k) ℝ))) = 1 := by
  let e := EuclideanSpace.basisFun (Fin k) ℝ
  let L : Submodule ℤ (EuclideanSpace ℝ (Fin k)) := Submodule.span ℤ (Set.range e)
  have hli : LinearIndependent ℝ e := e.orthonormal.linearIndependent
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have : DiscreteTopology L := ZLattice.discreteTopology_span_int hli
  have : IsZLattice ℝ L := ⟨by rw [Submodule.span_span_of_tower ℤ ℝ]; exact e.toBasis.span_eq⟩
  have hL : L ≠ ⊥ := ZLattice.ne_bot L
  refine le_antisymm ?_ ((ZLattice.le_minimum_iff hL).2 fun _ hv hv0 =>
    orthonormal_norm_ge_one e.orthonormal hv hv0)
  exact (ZLattice.minimum_le_norm (L := L) (Submodule.subset_span ⟨⟨0, hk⟩, rfl⟩)
    (e.orthonormal.ne_zero ⟨0, hk⟩)).trans_eq (e.orthonormal.1 ⟨0, hk⟩)

private theorem one_mem_hermiteRatioSet {k : ℕ} (hk : 0 < k) :
    (1 : ℝ) ∈ hermiteRatioSet k := by
  let e := EuclideanSpace.basisFun (Fin k) ℝ
  let L : Submodule ℤ (EuclideanSpace ℝ (Fin k)) := Submodule.span ℤ (Set.range e)
  have hli : LinearIndependent ℝ e := e.orthonormal.linearIndependent
  have hdisc : DiscreteTopology L := ZLattice.discreteTopology_span_int hli
  have hlat : IsZLattice ℝ L := ⟨by rw [Submodule.span_span_of_tower ℤ ℝ]; exact e.toBasis.span_eq⟩
  have hcov : ZLattice.covolume L volume = 1 := by
    let bZ : Basis (Fin k) ℤ L := Basis.span (hli.restrict_scalars' ℤ)
    have hbZ : (fun i : Fin k => (bZ i : EuclideanSpace ℝ (Fin k))) = e :=
      funext fun i => congrArg Subtype.val (Basis.span_apply (hli.restrict_scalars' ℤ) i)
    rw [← ZLattice.latticeDet_eq_covolume L, ZLattice.latticeDet_eq_prod_norm_gramSchmidt bZ,
      hbZ, gramSchmidt_of_orthogonal ℝ (fun i j hij => e.orthonormal.2 hij)]
    exact Finset.prod_eq_one fun i _ => e.orthonormal.1 i
  refine ⟨L, hdisc, hlat, ?_⟩
  rw [minimum_euclidean_basisFun hk, hcov, one_pow, Real.one_rpow, div_one]

/-- For `k ≥ 1`, Hermite's constant satisfies `1 ≤ γ_k`. -/
theorem one_le_hermiteConstant {k : ℕ} (hk : 0 < k) : 1 ≤ hermiteConstant k := by
  simp only [hermiteConstant, hk, ↓reduceIte]
  exact le_csSup (hermiteRatioSet_bddAbove hk) (one_mem_hermiteRatioSet hk)

/-- For `k ≥ 1`, Hermite's constant is positive. -/
theorem hermiteConstant_pos {k : ℕ} (hk : 0 < k) : 0 < hermiteConstant k :=
  lt_of_lt_of_le zero_lt_one (one_le_hermiteConstant hk)

/-- Minkowski's upper bound: `γ_k ≤ k` for `k ≥ 1`. -/
theorem hermiteConstant_le {k : ℕ} (hk : 0 < k) : hermiteConstant k ≤ k := by
  simp only [hermiteConstant, hk, ↓reduceIte]
  exact csSup_le ⟨1, one_mem_hermiteRatioSet hk⟩ fun _ hr => le_of_mem_hermiteRatioSet hk hr

/-- Upper-bounding `γ_k` from a uniform Hermite-factor bound on all full-rank discrete lattices
in `EuclideanSpace ℝ (Fin k)`. -/
theorem hermiteConstant_le_of_forall {k : ℕ} (hk : 0 < k) {c : ℝ}
    (hc : ∀ (L : Submodule ℤ (EuclideanSpace ℝ (Fin k))) [DiscreteTopology L] [IsZLattice ℝ L],
      ZLattice.minimum L ^ 2 / ZLattice.covolume L volume ^ ((2 : ℝ) / k) ≤ c) :
    hermiteConstant k ≤ c := by
  simp only [hermiteConstant, hk, ↓reduceIte]
  exact csSup_le ⟨1, one_mem_hermiteRatioSet hk⟩ fun _ ⟨L, _, _, hr⟩ => hr ▸ hc L

/-- In dimension `1`, Hermite's constant equals `1`. -/
@[simp]
theorem hermiteConstant_one : hermiteConstant 1 = 1 := by
  refine le_antisymm ?_ (one_le_hermiteConstant zero_lt_one)
  simp only [hermiteConstant, zero_lt_one, ↓reduceIte]
  refine csSup_le ⟨1, one_mem_hermiteRatioSet zero_lt_one⟩ ?_
  rintro r ⟨L, _, _, rfl⟩
  have hcov : ZLattice.covolume L volume = ZLattice.latticeDet L :=
    (ZLattice.latticeDet_eq_covolume L).symm
  have hrk : finrank ℤ L = 1 := (ZLattice.rank ℝ L).trans finrank_euclideanSpace_fin
  obtain ⟨v, hv0, hv_eq⟩ := Cslib.ForMathlib.ZLattice.exists_eq_span_singleton_of_finrank_eq_one hrk
  have hL : L ≠ ⊥ := ZLattice.ne_bot L
  have hmin : ZLattice.minimum L = ‖v‖ := by
    refine le_antisymm (ZLattice.minimum_le_norm (hv_eq ▸ Submodule.mem_span_singleton_self v) hv0)
      ((ZLattice.le_minimum_iff hL).2 fun w hw hw0 => ?_)
    obtain ⟨m, rfl⟩ := Submodule.mem_span_singleton.1 (hv_eq ▸ hw)
    have hm : m ≠ 0 := fun hm0 => hw0 (by simp [hm0])
    have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
    rw [← Int.cast_smul_eq_zsmul ℝ, norm_smul, Real.norm_eq_abs]
    exact le_mul_of_one_le_left (norm_nonneg v) hm1
  have hdet : ZLattice.latticeDet L = ‖v‖ := by
    let u : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ => v
    have hli : LinearIndependent ℝ u := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      rw [Fin.sum_univ_one] at hg
      rw [Unique.eq_default i]
      exact (smul_eq_zero.1 hg).resolve_right hv0
    have hsp : Submodule.span ℤ (Set.range u) = L := by
      rw [show Set.range u = {v} from Set.range_const, ← hv_eq]
    let bZ : Basis (Fin 1) ℤ L := (Basis.span (hli.restrict_scalars' ℤ)).map
      (LinearEquiv.ofEq _ _ hsp)
    rw [ZLattice.latticeDet_eq_prod_norm_gramSchmidt bZ, Fin.prod_univ_one]
    have hb0 : (bZ 0 : EuclideanSpace ℝ (Fin 1)) = v := by
      simp [bZ, Basis.span_apply, u]
    have hgs0 : gramSchmidt ℝ (fun i => (bZ i : EuclideanSpace ℝ (Fin 1))) 0 =
        (bZ 0 : EuclideanSpace ℝ (Fin 1)) := by
      rw [← bot_eq_zero, gramSchmidt_bot]
    rw [hgs0, hb0]
  have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv0
  rw [hcov, hmin, hdet, Nat.cast_one, div_one, Real.rpow_two, div_self (sq_pos_of_ne_zero hnv).ne']

private theorem minimum_map_isometry {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {Λ : Submodule ℤ E}
    (e : Submodule.span ℝ (Λ : Set E) ≃ₗᵢ[ℝ] F) (hΛ : Λ ≠ ⊥) {Λ' : Submodule ℤ F}
    (hmem_iff : ∀ x : Submodule.span ℝ (Λ : Set E), e x ∈ Λ' ↔ (x : E) ∈ Λ) (hΛ'ne : Λ' ≠ ⊥) :
    ZLattice.minimum Λ' = ZLattice.minimum Λ := by
  refine le_antisymm ((ZLattice.le_minimum_iff hΛ).2 fun x hx hx0 => ?_)
    ((ZLattice.le_minimum_iff hΛ'ne).2 fun y hy hy0 => ?_)
  · have hmem : e ⟨x, Submodule.subset_span hx⟩ ∈ Λ' := (hmem_iff _).2 hx
    have hne : e ⟨x, Submodule.subset_span hx⟩ ≠ 0 :=
      fun h => hx0 (congrArg Subtype.val (e.map_eq_zero_iff.1 h))
    exact (ZLattice.minimum_le_norm hmem hne).trans_eq (e.norm_map _)
  · obtain ⟨x, rfl⟩ : ∃ x, e x = y := ⟨e.symm y, e.apply_symm_apply y⟩
    have hx : (x : E) ∈ Λ := (hmem_iff x).1 hy
    have hx0 : (x : E) ≠ 0 := fun h => hy0 (by have : x = 0 := Subtype.ext h; simp [this])
    exact (ZLattice.minimum_le_norm (L := Λ) (v := (x : E)) hx hx0).trans_eq (e.norm_map x).symm

private theorem hermiteConstant_isometric_transfer {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} (hk : 0 < k) {b : Fin k → E} (hli : LinearIndependent ℝ b) :
    ZLattice.minimum (Submodule.span ℤ (Set.range b)) ^ 2 /
        ZLattice.latticeDet (Submodule.span ℤ (Set.range b)) ^ ((2 : ℝ) / k) ∈
      hermiteRatioSet k := by
  let Λ := Submodule.span ℤ (Set.range b)
  let V := Submodule.span ℝ (Λ : Set E)
  have hV_eq : V = Submodule.span ℝ (Set.range b) := Submodule.span_span_of_tower ℤ ℝ (Set.range b)
  have : FiniteDimensional ℝ V := hV_eq ▸ FiniteDimensional.span_of_finite ℝ (Set.finite_range b)
  have hdim : finrank ℝ V = k := by rw [hV_eq, finrank_span_eq_card hli, Fintype.card_fin]
  let e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k) :=
    ((stdOrthonormalBasis ℝ V).reindex (finCongr hdim)).repr
  let ΛR := ZLattice.restrictToSpan Λ
  have : DiscreteTopology Λ := ZLattice.discreteTopology_span_int hli
  have : DiscreteTopology ΛR := ZLattice.discreteTopology_restrictToSpan Λ
  have : IsZLattice ℝ ΛR := ZLattice.isZLattice_restrictToSpan Λ
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let Λ' : Submodule ℤ (EuclideanSpace ℝ (Fin k)) :=
    ΛR.map ((e.toLinearEquiv : V →ₗ[ℝ] EuclideanSpace ℝ (Fin k)).restrictScalars ℤ)
  have hΛ'disc : DiscreteTopology Λ' := by
    have heq : Λ' = ZLattice.comap ℝ ΛR e.symm.toLinearEquiv.toLinearMap := by
      ext y
      simp only [Λ', ZLattice.comap, Submodule.mem_map, Submodule.mem_comap,
        LinearMap.coe_restrictScalars, LinearEquiv.coe_toLinearMap,
        LinearIsometryEquiv.coe_toLinearEquiv]
      exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ by simpa using hx,
        fun hy => ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩
    rw [heq]
    exact ZLattice.comap_discreteTopology ℝ ΛR e.symm.continuous e.symm.injective
  have hΛ'lat : IsZLattice ℝ Λ' := ⟨by
    have hsp := congrArg (Submodule.map (e.toLinearEquiv : V →ₗ[ℝ] EuclideanSpace ℝ (Fin k)))
      (IsZLattice.span_top (K := ℝ) (L := ΛR))
    rw [Submodule.map_span, Submodule.map_top, e.toLinearEquiv.range] at hsp
    have hset : (Λ' : Set (EuclideanSpace ℝ (Fin k))) = e '' (ΛR : Set V) := by
      ext y; simp [Λ', Set.mem_image]
    rw [hset]
    exact hsp⟩
  have hΛne : Λ ≠ ⊥ := fun h0 => hli.ne_zero ⟨0, hk⟩ <|
    (Submodule.mem_bot ℤ).1 (h0 ▸ Submodule.subset_span ⟨⟨0, hk⟩, rfl⟩)
  have hmin : ZLattice.minimum Λ' = ZLattice.minimum Λ :=
    minimum_map_isometry e hΛne (fun x => ⟨fun ⟨y, hy, hyx⟩ => e.injective hyx ▸ hy,
      fun hx => ⟨x, hx, rfl⟩⟩) (ZLattice.ne_bot Λ')
  have hdet : ZLattice.covolume Λ' volume = ZLattice.latticeDet Λ := by
    rw [← ZLattice.latticeDet_eq_covolume Λ']
    change ZLattice.latticeDet (ΛR.map (e.toLinearIsometry.toLinearMap.restrictScalars ℤ)) =
      ZLattice.latticeDet Λ
    rw [Cslib.ForMathlib.ZLattice.latticeDet_map_isometry e.toLinearIsometry ΛR,
      Cslib.ForMathlib.ZLattice.latticeDet_restrictToSpan Λ]
  exact ⟨Λ', hΛ'disc, hΛ'lat, by rw [hmin, hdet]⟩

/-- By definition of Hermite's constant, every rank-`k` discrete lattice `Λ = span ℤ (range b)`
(`k ≥ 1`) in a real inner product space satisfies `λ₁(Λ) ≤ √(γ_k) · det(Λ)^{1/k}`. -/
theorem minimum_le_sqrt_hermiteConstant_mul_latticeDet {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} (hk : 0 < k) {b : Fin k → E} (hli : LinearIndependent ℝ b) :
    ZLattice.minimum (Submodule.span ℤ (Set.range b)) ≤
      Real.sqrt (hermiteConstant k) *
        ZLattice.latticeDet (Submodule.span ℤ (Set.range b)) ^ ((k : ℝ)⁻¹) := by
  let Λ := Submodule.span ℤ (Set.range b)
  have hsup : ZLattice.minimum Λ ^ 2 / ZLattice.latticeDet Λ ^ ((2 : ℝ) / k) ≤
      hermiteConstant k := by
    simp only [hermiteConstant, hk, ↓reduceIte]
    exact le_csSup (hermiteRatioSet_bddAbove hk) (hermiteConstant_isometric_transfer hk hli)
  have hdet_pos : 0 < ZLattice.latticeDet Λ := by
    let bZ : Basis (Fin k) ℤ Λ := Basis.span (hli.restrict_scalars' ℤ)
    rw [ZLattice.latticeDet_eq_prod_norm_gramSchmidt bZ]
    refine Finset.prod_pos fun i _ => norm_pos_iff.2 ?_
    have hbZ : (fun t : Fin k => (bZ t : E)) = b :=
      funext fun t => congrArg Subtype.val (Basis.span_apply (hli.restrict_scalars' ℤ) t)
    rw [hbZ]
    exact gramSchmidt_ne_zero i hli
  have hsq : ZLattice.minimum Λ ^ 2 ≤
      (Real.sqrt (hermiteConstant k) * ZLattice.latticeDet Λ ^ ((k : ℝ)⁻¹)) ^ 2 := by
    have hr := (div_le_iff₀ (Real.rpow_pos_of_pos hdet_pos _)).1 hsup
    rw [mul_pow, Real.sq_sqrt (hermiteConstant_pos hk).le, ← Real.rpow_natCast (_ ^ _),
      ← Real.rpow_mul hdet_pos.le, Nat.cast_ofNat, inv_mul_eq_div]
    exact hr
  exact (pow_le_pow_iff_left₀ (ZLattice.minimum_nonneg Λ)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hdet_pos.le _)) two_ne_zero).1 hsq

end HermiteConstant

/-! ### 2. Projected blocks and reversed dual bases -/

section ProjectedBlocks

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- The real linear span of the prefix vectors `b 0, …, b (a - 1)`. -/
def projSubspace (b : Fin n → E) (a : ℕ) : Submodule ℝ E :=
  Submodule.span ℝ (b '' {i : Fin n | (i : ℕ) < a})

private theorem finiteDimensional_projSubspace (b : Fin n → E) (a : ℕ) :
    FiniteDimensional ℝ (projSubspace b a) :=
  FiniteDimensional.span_of_finite ℝ ((Set.finite_range b).subset (Set.image_subset_range _ _))

/-- Orthogonal projection along `projSubspace b a`. -/
noncomputable def projVec (b : Fin n → E) (a : ℕ) (x : E) : E :=
  have : FiniteDimensional ℝ (projSubspace b a) := finiteDimensional_projSubspace b a
  x - (projSubspace b a).starProjection x

/-- The projected block `B_{[a..a+l)}`: the images of `b a, …, b (a + l - 1)` under the
orthogonal projection onto `(span ℝ {b₀, …, bₐ₋₁})ᗮ`
(`[AggarwalLiNguyenStephensDavidowitz2019]`, §2.2, p. 7). -/
noncomputable def projBlock (b : Fin n → E) (a l : ℕ) (h : a + l ≤ n) : Fin l → E :=
  fun j => projVec b a (b ⟨a + j, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt a) h⟩)

@[simp]
theorem projSubspace_zero (b : Fin n → E) : projSubspace b 0 = ⊥ := by
  simp [projSubspace]

@[simp]
theorem projVec_zero (b : Fin n → E) (x : E) : projVec b 0 x = x := by
  have : FiniteDimensional ℝ (projSubspace b 0) := finiteDimensional_projSubspace b 0
  have hmem := (projSubspace b 0).starProjection_apply_mem x
  have h0 : (projSubspace b 0).starProjection x = 0 :=
    (Submodule.mem_bot ℝ).1 ((projSubspace_zero b).le hmem)
  dsimp only [projVec]
  rw [h0, sub_zero]

theorem projBlock_zero (b : Fin n → E) {l : ℕ} (h : 0 + l ≤ n) :
    projBlock b 0 l h = b ∘ Fin.castLE (by omega : l ≤ n) := by
  ext j
  simp only [projBlock, projVec_zero, Function.comp_apply, Fin.castLE]
  congr 1
  ext
  simp

@[simp]
theorem projBlock_zero_self (b : Fin n → E) : projBlock b 0 n (by omega) = b := by
  ext j
  simp only [projBlock, projVec_zero]
  congr 1
  ext
  simp

/-- `projVec b a x` lies in the orthogonal complement of `projSubspace b a`. -/
theorem projVec_mem_orthogonal (b : Fin n → E) (a : ℕ) (x : E) :
    projVec b a x ∈ (projSubspace b a)ᗮ := by
  have : FiniteDimensional ℝ (projSubspace b a) := finiteDimensional_projSubspace b a
  exact (projSubspace b a).sub_starProjection_mem_orthogonal x

/-- Orthogonal projection along `projSubspace b a` never increases norm. -/
theorem norm_projVec_le (b : Fin n → E) (a : ℕ) (x : E) : ‖projVec b a x‖ ≤ ‖x‖ := by
  have : FiniteDimensional ℝ (projSubspace b a) := finiteDimensional_projSubspace b a
  let V := projSubspace b a
  have horth : ⟪V.starProjection x, projVec b a x⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (V.starProjection_apply_mem x)
      (V.sub_starProjection_mem_orthogonal x)
  have hsq : ‖x‖ ^ 2 = ‖V.starProjection x‖ ^ 2 + ‖projVec b a x‖ ^ 2 := by
    have hadd : V.starProjection x + projVec b a x = x := add_sub_cancel _ _
    have hn := norm_add_sq_real (V.starProjection x) (projVec b a x)
    rw [hadd, horth, mul_zero, add_zero] at hn
    exact hn
  have hle : ‖projVec b a x‖ ^ 2 ≤ ‖x‖ ^ 2 := by linarith [sq_nonneg ‖V.starProjection x‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hle

/-- `projVec b a x = 0` iff `x ∈ projSubspace b a`. -/
theorem projVec_eq_zero_iff (b : Fin n → E) (a : ℕ) (x : E) :
    projVec b a x = 0 ↔ x ∈ projSubspace b a := by
  have : FiniteDimensional ℝ (projSubspace b a) := finiteDimensional_projSubspace b a
  rw [projVec, sub_eq_zero, eq_comm]
  exact (projSubspace b a).starProjection_eq_self_iff

/-- Componentwise formula for `projBlock`: `(B_{[a..a+l)})_j = projVec b a (b (a + j))`. -/
theorem projBlock_eq_projVec (b : Fin n → E) (a l : ℕ) (h : a + l ≤ n) (j : Fin l) :
    projBlock b a l h j =
      projVec b a (b ⟨a + j, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt a) h⟩) := by
  rw [projBlock]

/-- `projVec b a` vanishes on prefix basis vectors `b i` with `i < a`. -/
theorem projVec_eq_zero_of_lt (b : Fin n → E) {a : ℕ} {i : Fin n} (hi : (i : ℕ) < a) :
    projVec b a (b i) = 0 :=
  (projVec_eq_zero_iff b a _).2 (Submodule.subset_span ⟨i, hi, rfl⟩)

/-- `projVec b a` preserves addition. -/
theorem projVec_add (b : Fin n → E) (a : ℕ) (x y : E) :
    projVec b a (x + y) = projVec b a x + projVec b a y := by
  have : FiniteDimensional ℝ (projSubspace b a) := finiteDimensional_projSubspace b a
  dsimp only [projVec]
  rw [map_add]
  abel

/-- `projVec b a` preserves real scalar multiplication. -/
theorem projVec_smul (b : Fin n → E) (a : ℕ) (r : ℝ) (x : E) :
    projVec b a (r • x) = r • projVec b a x := by
  have : FiniteDimensional ℝ (projSubspace b a) := finiteDimensional_projSubspace b a
  dsimp only [projVec]
  rw [map_smul, smul_sub]

/-- `projVec b a` preserves integer scalar multiplication. -/
theorem projVec_zsmul (b : Fin n → E) (a : ℕ) (r : ℤ) (x : E) :
    projVec b a (r • x) = r • projVec b a x := by
  rw [← Int.cast_smul_eq_zsmul ℝ, projVec_smul, Int.cast_smul_eq_zsmul]

/-- `projVec b a` preserves finite sums. -/
theorem projVec_sum {ι : Type*} (b : Fin n → E) (a : ℕ) (s : Finset ι) (f : ι → E) :
    projVec b a (∑ i ∈ s, f i) = ∑ i ∈ s, projVec b a (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [projVec]
  | insert i s his ih => rw [Finset.sum_insert his, projVec_add, ih, Finset.sum_insert his]

private theorem sub_starProjection_congr {U V : Submodule ℝ E}
    [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] (h : U = V) (x : E) :
    x - U.starProjection x = x - V.starProjection x := by
  subst h
  rfl

private theorem projSubspace_eq_span_prefix (b : Fin n → E) {a : ℕ} (ha : a ≤ n) :
    projSubspace b a = Submodule.span ℝ (Set.range fun j : Fin a => b ⟨j, by omega⟩) := by
  refine congrArg (Submodule.span ℝ) (Set.ext fun x => ?_)
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨(i : ℕ), hi⟩, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨⟨(j : ℕ), by omega⟩, j.isLt, rfl⟩

/-- `projVec c a` agrees with `projVec b a` whenever their `a`-prefix `ℤ`-spans coincide. -/
theorem projVec_congr_span {b c : Fin n → E} {a : ℕ} (ha : a ≤ n)
    (hsp : Submodule.span ℤ (Set.range fun j : Fin a => c ⟨j, by omega⟩) =
      Submodule.span ℤ (Set.range fun j : Fin a => b ⟨j, by omega⟩)) (x : E) :
    projVec c a x = projVec b a x := by
  have hsub : projSubspace c a = projSubspace b a := by
    rw [projSubspace_eq_span_prefix c ha, projSubspace_eq_span_prefix b ha,
      ← Submodule.span_span_of_tower ℤ ℝ (Set.range fun j : Fin a => c ⟨j, by omega⟩), hsp,
      Submodule.span_span_of_tower ℤ ℝ]
  have : FiniteDimensional ℝ (projSubspace c a) := finiteDimensional_projSubspace c a
  have : FiniteDimensional ℝ (projSubspace b a) := finiteDimensional_projSubspace b a
  exact sub_starProjection_congr hsub x

/-- Congruence of projected block vectors when start and length coincide with a span-preserving
change of basis on the prefix; specialized version when `e` is orthonormal:
`projBlock e a l ha = fun t => e ⟨a + t, _⟩`. -/
theorem projBlock_orthonormal {n a l : ℕ} {e : Fin n → E} (he : Orthonormal ℝ e)
    (ha : a + l ≤ n) :
    projBlock e a l ha = fun t : Fin l => e ⟨a + t, by omega⟩ := by
  ext t
  rw [projBlock_eq_projVec]
  have : FiniteDimensional ℝ (projSubspace e a) := finiteDimensional_projSubspace e a
  have hmem : e ⟨a + t, by omega⟩ ∈ (projSubspace e a)ᗮ := by
    have hsub : projSubspace e a ≤ (ℝ ∙ e ⟨a + t, by omega⟩)ᗮ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨j, hj, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal]
      intro z hz
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hz
      rw [real_inner_smul_left,
        he.2 (Fin.ne_of_lt (Fin.lt_def.2 (Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _)))).symm,
        mul_zero]
    rw [Submodule.mem_orthogonal]
    intro y hy
    rw [real_inner_comm]
    exact hsub hy _ (Submodule.mem_span_singleton_self _)
  have horth : ⟪(projSubspace e a).starProjection (e ⟨a + t, by omega⟩),
      e ⟨a + t, by omega⟩⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal ((projSubspace e a).starProjection_apply_mem _) hmem
  have horth2 : ⟪(projSubspace e a).starProjection (e ⟨a + t, by omega⟩),
      projVec e a (e ⟨a + t, by omega⟩)⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal ((projSubspace e a).starProjection_apply_mem _)
      (projVec_mem_orthogonal e a _)
  have hself : ⟪(projSubspace e a).starProjection (e ⟨a + t, by omega⟩),
      (projSubspace e a).starProjection (e ⟨a + t, by omega⟩)⟫_ℝ = 0 := by
    calc ⟪(projSubspace e a).starProjection (e ⟨a + t, by omega⟩),
            (projSubspace e a).starProjection (e ⟨a + t, by omega⟩)⟫_ℝ
        = ⟪(projSubspace e a).starProjection (e ⟨a + t, by omega⟩),
            e ⟨a + t, by omega⟩ - projVec e a (e ⟨a + t, by omega⟩)⟫_ℝ := by
            congr 1
            exact (sub_sub_cancel _ _).symm
      _ = 0 := by rw [inner_sub_right, horth, horth2, sub_zero]
  dsimp only [projVec]
  rw [inner_self_eq_zero.1 hself, sub_zero]

/-- Two bases with equal `a`-prefix `ℤ`-span and identical entries on `[a .. a + l)` have the
same projected block `B_{[a..a+l)}`. -/
theorem projBlock_congr_of_span {b c : Fin n → E} {a l : ℕ} (h : a + l ≤ n)
    (hsp : Submodule.span ℤ (Set.range fun j : Fin a => c ⟨j, by omega⟩) =
      Submodule.span ℤ (Set.range fun j : Fin a => b ⟨j, by omega⟩))
    (hblk : ∀ j : Fin l, c ⟨a + j, by omega⟩ = b ⟨a + j, by omega⟩) :
    projBlock c a l h = projBlock b a l h := by
  ext j
  rw [projBlock_eq_projVec, projBlock_eq_projVec, hblk j, projVec_congr_span (by omega) hsp]

private theorem starProjection_orthogonal_sup {U V W : Submodule ℝ E}
    [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (hUV : U = V ⊔ W) (hW : W ≤ Vᗮ) (x : E) :
    x - U.starProjection x =
      (x - V.starProjection x) - W.starProjection (x - V.starProjection x) := by
  let y := (x - V.starProjection x) - W.starProjection (x - V.starProjection x)
  have hyV : y ∈ Vᗮ :=
    Vᗮ.sub_mem (V.sub_starProjection_mem_orthogonal x) (hW (W.starProjection_apply_mem _))
  have hyU : y ∈ Uᗮ := by
    rw [hUV, Submodule.mem_orthogonal']
    intro u hu
    obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.1 hu
    rw [inner_add_right,
      Submodule.inner_left_of_mem_orthogonal hv hyV,
      Submodule.inner_left_of_mem_orthogonal hw (W.sub_starProjection_mem_orthogonal _),
      add_zero]
  have hdiff : x - y ∈ U := by
    have hx : x - y = V.starProjection x + W.starProjection (x - V.starProjection x) := by
      dsimp [y]
      abel
    rw [hx, hUV]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (V.starProjection_apply_mem x))
      (Submodule.mem_sup_right (W.starProjection_apply_mem _))
  have hperp : (x - U.starProjection x) - y ∈ Uᗮ :=
    Uᗮ.sub_mem (U.sub_starProjection_mem_orthogonal x) hyU
  have hU : (x - U.starProjection x) - y ∈ U := by
    have h2 : (x - U.starProjection x) - y = (x - y) - U.starProjection x := by abel
    rw [h2]
    exact U.sub_mem hdiff (U.starProjection_apply_mem x)
  exact sub_eq_zero.1 (Submodule.disjoint_def.1 (Submodule.orthogonal_disjoint U) _ hU hperp)

private theorem span_prefix_eq_sup_projBlock (b : Fin n → E) {a l a' : ℕ}
    (h : a + l ≤ n) (ha' : a' ≤ l) :
    projSubspace b (a + a') = projSubspace b a ⊔ projSubspace (projBlock b a l h) a' := by
  have : FiniteDimensional ℝ (projSubspace b a) := finiteDimensional_projSubspace b a
  let V := projSubspace b a
  refine le_antisymm (Submodule.span_le.2 ?_)
    (sup_le (Submodule.span_mono ?_) (Submodule.span_le.2 ?_))
  · rintro _ ⟨i, hi, rfl⟩
    change (i : ℕ) < a + a' at hi
    by_cases hia : (i : ℕ) < a
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨i, hia, rfl⟩)
    · let t : Fin l := ⟨i - a, by omega⟩
      have hti : (⟨a + t, Nat.lt_of_lt_of_le (Nat.add_lt_add_left t.isLt a) h⟩ : Fin n) = i :=
        Fin.ext (by dsimp [t]; omega)
      have ht : (t : ℕ) < a' := by dsimp [t]; omega
      rw [← sub_add_cancel (b i) (V.starProjection (b i))]
      exact Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.subset_span ⟨t, ht, by
          simp [projBlock, projVec, V, hti]⟩))
        (Submodule.mem_sup_left (V.starProjection_apply_mem (b i)))
  · rintro _ ⟨i, hi, rfl⟩
    exact ⟨i, Nat.lt_of_lt_of_le hi (Nat.le_add_right a a'), rfl⟩
  · rintro _ ⟨t, ht, rfl⟩
    change (t : ℕ) < a' at ht
    let idx : Fin n := ⟨a + t, Nat.lt_of_lt_of_le (Nat.add_lt_add_left t.isLt a) h⟩
    have hVle : V ≤ projSubspace b (a + a') := Submodule.span_mono
      fun _ ⟨i, hi, hix⟩ => ⟨i, Nat.lt_of_lt_of_le hi (Nat.le_add_right a a'), hix⟩
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨idx, by simp [idx]; omega, rfl⟩)
      (hVle (V.starProjection_apply_mem (b idx)))

private theorem projSubspace_projBlock_le_orthogonal (b : Fin n → E) {a l a' : ℕ}
    (h : a + l ≤ n) : projSubspace (projBlock b a l h) a' ≤ (projSubspace b a)ᗮ :=
  Submodule.span_le.2 fun _ ⟨_, _, hx⟩ => hx ▸ projVec_mem_orthogonal b a _

/-- Restricting a projected block further equals projecting the original family directly from the
sum of offsets. -/
theorem projBlock_projBlock (b : Fin n → E) {a l a' l' : ℕ} (h : a + l ≤ n)
    (h' : a' + l' ≤ l) :
    projBlock (projBlock b a l h) a' l' h' = projBlock b (a + a') l' (by omega) := by
  have : FiniteDimensional ℝ (projSubspace b (a + a')) := finiteDimensional_projSubspace b (a + a')
  have : FiniteDimensional ℝ (projSubspace b a) := finiteDimensional_projSubspace b a
  have : FiniteDimensional ℝ (projSubspace (projBlock b a l h) a') :=
    finiteDimensional_projSubspace (projBlock b a l h) a'
  ext j
  simp only [projBlock, projVec]
  rw [← starProjection_orthogonal_sup
    (span_prefix_eq_sup_projBlock b h (Nat.le_trans (Nat.le_add_right _ _) h'))
    (projSubspace_projBlock_le_orthogonal b h)]
  have hidx : (⟨a + (a' + ↑j), Nat.lt_of_lt_of_le (Nat.add_lt_add_left
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt a') h') a) h⟩ : Fin n) =
      ⟨a + a' + ↑j, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt (a + a')) (by omega)⟩ :=
    Fin.ext (Nat.add_assoc a a' j).symm
  rw [hidx]

private theorem span_Iio_eq_projSubspace (b : Fin n → E) (i : Fin n) :
    Submodule.span ℝ (b '' Set.Iio i) = projSubspace b i := by
  rw [projSubspace, show Set.Iio i = {j : Fin n | (j : ℕ) < i} from by ext j; exact Fin.lt_def]

/-- The Gram–Schmidt vectors of a projected block `B_{[a..a+l)}` agree with the Gram–Schmidt
vectors of `B` shifted by `a`. -/
theorem gramSchmidt_projBlock (b : Fin n → E) {a l : ℕ} (h : a + l ≤ n) (j : Fin l) :
    gramSchmidt ℝ (projBlock b a l h) j =
      gramSchmidt ℝ b ⟨a + j, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt a) h⟩ := by
  have : FiniteDimensional ℝ (projSubspace b a) := finiteDimensional_projSubspace b a
  let idx : Fin n := ⟨a + j, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt a) h⟩
  let v := gramSchmidt ℝ b idx
  let V := projSubspace b a
  have hspan_idx : Submodule.span ℝ (b '' Set.Iio idx) =
      V ⊔ Submodule.span ℝ (projBlock b a l h '' Set.Iio j) := by
    rw [span_Iio_eq_projSubspace, span_Iio_eq_projSubspace]
    exact span_prefix_eq_sup_projBlock b h j.isLt.le
  have hW_orth : Submodule.span ℝ (projBlock b a l h '' Set.Iio j) ≤ Vᗮ := by
    rw [span_Iio_eq_projSubspace]
    exact projSubspace_projBlock_le_orthogonal b h
  have hv_orth_idx := Cslib.ForMathlib.InnerProductSpace.gramSchmidt_mem_orthogonal_span_Iio ℝ b idx
  have hv_orth_W : v ∈ (Submodule.span ℝ (projBlock b a l h '' Set.Iio j))ᗮ :=
    Submodule.orthogonal_le (hspan_idx ▸ le_sup_right) hv_orth_idx
  have hv_orth_V : v ∈ Vᗮ := Submodule.orthogonal_le (hspan_idx ▸ le_sup_left) hv_orth_idx
  have hdiff_orth : v - projBlock b a l h j ∈ Vᗮ :=
    Vᗮ.sub_mem hv_orth_V (projVec_mem_orthogonal b a _)
  have hdiff_sup : v - projBlock b a l h j ∈
      V ⊔ Submodule.span ℝ (projBlock b a l h '' Set.Iio j) := by
    have h1 : v - projBlock b a l h j = (v - b idx) + V.starProjection (b idx) := by
      simp only [projBlock, projVec, idx, V]
      abel
    rw [h1, ← hspan_idx]
    exact Submodule.add_mem _ (gramSchmidt_sub_mem_span_Iio ℝ b idx)
      (hspan_idx ▸ Submodule.mem_sup_left (V.starProjection_apply_mem (b idx)))
  obtain ⟨u₁, hu₁, u₂, hu₂, hu_eq⟩ := Submodule.mem_sup.1 hdiff_sup
  have hu₁_orth : u₁ ∈ Vᗮ := by
    have h2 : u₁ = (v - projBlock b a l h j) - u₂ := eq_sub_of_add_eq hu_eq
    rw [h2]
    exact Vᗮ.sub_mem hdiff_orth (hW_orth hu₂)
  have hu₁_zero : u₁ = 0 :=
    Submodule.disjoint_def.1 (Submodule.orthogonal_disjoint V) _ hu₁ hu₁_orth
  have hsub : v - projBlock b a l h j ∈ Submodule.span ℝ (projBlock b a l h '' Set.Iio j) := by
    have h2 := hu_eq
    rw [hu₁_zero, zero_add] at h2
    exact h2 ▸ hu₂
  exact (eq_gramSchmidt_of_sub_mem_of_mem_orthogonal hsub hv_orth_W).symm

/-- `gramSchmidt` at index `⟨0, hl⟩` is always the first vector `f ⟨0, hl⟩`. -/
@[simp]
theorem gramSchmidt_mk_zero {l : ℕ} (f : Fin l → E) (hl : 0 < l) :
    gramSchmidt ℝ f ⟨0, hl⟩ = f ⟨0, hl⟩ := by
  have hmem := gramSchmidt_sub_mem_span_Iio ℝ f ⟨0, hl⟩
  have hIio : Set.Iio (⟨0, hl⟩ : Fin l) = ∅ := by
    ext i
    simp [Fin.lt_def]
  rw [hIio, Set.image_empty, Submodule.span_empty, Submodule.mem_bot, sub_eq_zero] at hmem
  exact hmem

/-- Linear independence of `b` passes to every projected block `projBlock b a l h`. -/
theorem linearIndependent_projBlock {b : Fin n → E} (hli : LinearIndependent ℝ b) {a l : ℕ}
    (h : a + l ≤ n) : LinearIndependent ℝ (projBlock b a l h) := by
  rw [← Matrix.det_gram_ne_zero_iff_linearIndependent (𝕜 := ℝ),
    det_gram_eq_prod_norm_gramSchmidt_sq]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  refine Finset.prod_ne_zero_iff.2 fun j _ => ?_
  rw [gramSchmidt_projBlock]
  exact pow_ne_zero 2 (norm_ne_zero_iff.2 (gramSchmidt_ne_zero _ hli))

/-- The lattice determinant of a projected block `B_{[a..a+l)}` equals the product of its
Gram–Schmidt norms `∏ j < l, ‖b*_{a+j}‖`. -/
theorem latticeDet_span_projBlock {b : Fin n → E} (hli : LinearIndependent ℝ b) {a l : ℕ}
    (h : a + l ≤ n) :
    ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b a l h))) =
      ∏ j : Fin l, ‖gramSchmidt ℝ b
        ⟨a + j, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt a) h⟩‖ := by
  have hli_p := linearIndependent_projBlock hli h
  let bZ : Basis (Fin l) ℤ (Submodule.span ℤ (Set.range (projBlock b a l h))) :=
    Basis.span (hli_p.restrict_scalars' ℤ)
  rw [ZLattice.latticeDet_eq_prod_norm_gramSchmidt bZ]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hbZ : (fun t : Fin l => (bZ t : E)) = projBlock b a l h :=
    funext fun t => congrArg Subtype.val (Basis.span_apply (hli_p.restrict_scalars' ℤ) t)
  rw [hbZ, gramSchmidt_projBlock]

/-- Multiplicativity of projected block determinants across adjacent blocks. -/
theorem latticeDet_span_projBlock_add {b : Fin n → E} (hli : LinearIndependent ℝ b)
    {a l₁ l₂ : ℕ} (h : a + (l₁ + l₂) ≤ n) :
    ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b a (l₁ + l₂) h))) =
      ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b a l₁ (by omega)))) *
        ZLattice.latticeDet
          (Submodule.span ℤ (Set.range (projBlock b (a + l₁) l₂ (by omega)))) := by
  rw [latticeDet_span_projBlock hli, latticeDet_span_projBlock hli, latticeDet_span_projBlock hli,
    Fin.prod_univ_add]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  exact congrArg (fun idx => ‖gramSchmidt ℝ b idx‖) (Fin.ext (by simp [Fin.natAdd, add_assoc]))

/-- The squared determinant of a prefix block `B_{[0..l)}` equals `gramPrefixDet b l`. -/
theorem latticeDet_span_projBlock_zero_sq {b : Fin n → E} (hli : LinearIndependent ℝ b)
    {l : ℕ} (h : 0 + l ≤ n) :
    ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b 0 l h))) ^ 2 =
      gramPrefixDet b l := by
  have hl : l ≤ n := by omega
  rw [projBlock_zero b h, gramPrefixDet_eq_det b hl]
  have hli_c : LinearIndependent ℝ (b ∘ Fin.castLE hl) :=
    hli.comp _ (Fin.castLE_injective hl)
  let bZ : Basis (Fin l) ℤ (Submodule.span ℤ (Set.range (b ∘ Fin.castLE hl))) :=
    Basis.span (hli_c.restrict_scalars' ℤ)
  have hbZ : (fun t : Fin l => (bZ t : E)) = b ∘ Fin.castLE hl :=
    funext fun t => congrArg Subtype.val (Basis.span_apply (hli_c.restrict_scalars' ℤ) t)
  have hdet_nn : 0 ≤ (Matrix.gram ℝ (b ∘ Fin.castLE hl)).det := by
    rw [det_gram_eq_prod_norm_gramSchmidt_sq]
    exact Finset.prod_nonneg fun _ _ => sq_nonneg _
  rw [ZLattice.latticeDet_eq_sqrt_det_gram bZ, hbZ, Real.sq_sqrt hdet_nn]

end ProjectedBlocks

section ReversedDual

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The dual basis `B^×` inside `span ℝ (range u)` of an `ℝ`-linearly independent family
`u : Fin l → E` (`[AggarwalLiNguyenStephensDavidowitz2019]`, §2.1, p. 7). -/
noncomputable def dualFamily {l : ℕ} {u : Fin l → E} (hli : LinearIndependent ℝ u) : Fin l → E :=
  let V := Submodule.span ℝ (Set.range u)
  let bV : Basis (Fin l) ℝ V := Basis.span hli
  fun i => (LinearMap.BilinForm.dualBasis (innerₗ V) innerₗ_nondegenerate bV i : E)

/-- The reversed dual basis `B^{-s}` (`[AggarwalLiNguyenStephensDavidowitz2019]`, §2.1, p. 7):
the dual basis `dualFamily hli` in reverse order `i ↦ B^× (Fin.rev i)`. -/
noncomputable def revDualFamily {l : ℕ} {u : Fin l → E} (hli : LinearIndependent ℝ u) : Fin l → E :=
  fun i => dualFamily hli (Fin.rev i)

private theorem dualFamily_mem_span {l : ℕ} {u : Fin l → E} (hli : LinearIndependent ℝ u)
    (i : Fin l) : dualFamily hli i ∈ Submodule.span ℝ (Set.range u) :=
  (LinearMap.BilinForm.dualBasis (innerₗ _) innerₗ_nondegenerate (Basis.span hli) i).property

private theorem inner_dualFamily {l : ℕ} {u : Fin l → E} (hli : LinearIndependent ℝ u)
    (i j : Fin l) : ⟪dualFamily hli i, u j⟫_ℝ = if i = j then 1 else 0 := by
  let V := Submodule.span ℝ (Set.range u)
  let bV : Basis (Fin l) ℝ V := Basis.span hli
  have hbV : (bV j : E) = u j := congrArg Subtype.val (Basis.span_apply hli j)
  have hp := LinearMap.BilinForm.apply_dualBasis_left innerₗ_nondegenerate bV i j
  rw [innerₗ_apply_apply, Submodule.coe_inner, hbV] at hp
  simpa only [dualFamily, eq_comm] using hp

/-- Linear independence of the dual basis `B^×`. -/
theorem linearIndependent_dualFamily {l : ℕ} {u : Fin l → E} (hli : LinearIndependent ℝ u) :
    LinearIndependent ℝ (dualFamily hli) :=
  ((LinearMap.BilinForm.dualBasis (innerₗ _) innerₗ_nondegenerate
    (Basis.span hli)).linearIndependent).map' _ (Submodule.ker_subtype _)

/-- Linear independence of the reversed dual basis `B^{-s}`. -/
theorem linearIndependent_revDualFamily {l : ℕ} {u : Fin l → E} (hli : LinearIndependent ℝ u) :
    LinearIndependent ℝ (revDualFamily hli) :=
  (linearIndependent_dualFamily hli).comp Fin.rev Fin.rev_injective

/-- The dual basis spans the same real subspace as `u`. -/
theorem span_real_dualFamily {l : ℕ} {u : Fin l → E} (hli : LinearIndependent ℝ u) :
    Submodule.span ℝ (Set.range (dualFamily hli)) = Submodule.span ℝ (Set.range u) := by
  let V := Submodule.span ℝ (Set.range u)
  have hle : Submodule.span ℝ (Set.range (dualFamily hli)) ≤ V :=
    Submodule.span_le.2 fun _ ⟨i, hi⟩ => hi ▸ dualFamily_mem_span hli i
  have hfin : finrank ℝ (Submodule.span ℝ (Set.range (dualFamily hli))) = finrank ℝ V := by
    rw [finrank_span_eq_card (linearIndependent_dualFamily hli), Fintype.card_fin,
      finrank_span_eq_card hli, Fintype.card_fin]
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range u)
  exact Submodule.eq_of_le_of_finrank_le hle hfin.ge

/-- The reversed dual basis spans the same real subspace as `u`. -/
theorem span_real_revDualFamily {l : ℕ} {u : Fin l → E} (hli : LinearIndependent ℝ u) :
    Submodule.span ℝ (Set.range (revDualFamily hli)) = Submodule.span ℝ (Set.range u) := by
  have hrange : Set.range (revDualFamily hli) = Set.range (dualFamily hli) := by
    change Set.range ((dualFamily hli) ∘ Fin.rev) = Set.range (dualFamily hli)
    rw [Set.range_comp, Fin.rev_surjective.range_eq, Set.image_univ]
  rw [hrange]
  exact span_real_dualFamily hli

/-- `dualFamily` of `revDualFamily` reverses `u` back: `(B^{-s})^×_i = B_{l-1-i}`. -/
theorem dualFamily_revDualFamily {l : ℕ} {u : Fin l → E} (hli : LinearIndependent ℝ u)
    (i : Fin l) :
    dualFamily (linearIndependent_revDualFamily hli) i = u (Fin.rev i) := by
  let V := Submodule.span ℝ (Set.range (revDualFamily hli))
  let bV : Basis (Fin l) ℝ V := Basis.span (linearIndependent_revDualFamily hli)
  have hV : V = Submodule.span ℝ (Set.range u) := span_real_revDualFamily hli
  let w : Fin l → V := fun k => ⟨u (Fin.rev k), hV ▸ Submodule.subset_span ⟨Fin.rev k, rfl⟩⟩
  have hw : LinearMap.BilinForm.dualBasis (innerₗ V) innerₗ_nondegenerate bV = w := by
    rw [LinearMap.BilinForm.dualBasis_eq_iff]
    intro a b
    have hb : (bV b : E) = revDualFamily hli b :=
      congrArg Subtype.val (Basis.span_apply (linearIndependent_revDualFamily hli) b)
    rw [innerₗ_apply_apply, Submodule.coe_inner, hb, revDualFamily, real_inner_comm,
      inner_dualFamily hli]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : ¬ b = a := fun h => hab h.symm
      simp [hne]
  exact congrArg Subtype.val (congrFun hw i)

/-- Reversed dual is an involution: `(B^{-s})^{-s} = B`. -/
@[simp]
theorem revDualFamily_revDualFamily {l : ℕ} {u : Fin l → E} (hli : LinearIndependent ℝ u) :
    revDualFamily (linearIndependent_revDualFamily hli) = u := by
  ext i
  simp [revDualFamily, dualFamily_revDualFamily hli]

private theorem inner_dualFamily_gramSchmidt_of_le {l : ℕ} {u : Fin l → E}
    (hli : LinearIndependent ℝ u) {i j : Fin l} (hij : j ≤ i) :
    ⟪dualFamily hli i, gramSchmidt ℝ u j⟫_ℝ = if i = j then 1 else 0 := by
  rcases eq_or_lt_of_le hij with hij_eq | hlt
  · subst hij_eq
    have hsub := gramSchmidt_sub_mem_span_Iio ℝ u j
    have horth : ⟪dualFamily hli j, gramSchmidt ℝ u j - u j⟫_ℝ = 0 := by
      refine Submodule.span_induction (fun _ ⟨t, ht, htx⟩ => ?_) (inner_zero_right _)
        (fun _ _ _ _ h1 h2 => by rw [inner_add_right, h1, h2, add_zero])
        (fun _ _ _ h1 => by rw [inner_smul_right, h1, mul_zero]) hsub
      rw [← htx, inner_dualFamily hli]
      simp only [ne_of_gt (Set.mem_Iio.1 ht), ↓reduceIte]
    rw [inner_sub_right, sub_eq_zero] at horth
    rw [horth, inner_dualFamily hli]
  · have hmem : gramSchmidt ℝ u j ∈ Submodule.span ℝ (u '' Set.Iic j) :=
      span_gramSchmidt_Iic ℝ u j ▸ Submodule.subset_span ⟨j, Set.mem_Iic.2 le_rfl, rfl⟩
    have horth : ⟪dualFamily hli i, gramSchmidt ℝ u j⟫_ℝ = 0 := by
      refine Submodule.span_induction (fun _ ⟨t, ht, htx⟩ => ?_) (inner_zero_right _)
        (fun _ _ _ _ h1 h2 => by rw [inner_add_right, h1, h2, add_zero])
        (fun _ _ _ h1 => by rw [inner_smul_right, h1, mul_zero]) hmem
      rw [← htx, inner_dualFamily hli]
      simp only [ne_of_gt (lt_of_le_of_lt ht hlt), ↓reduceIte]
    simpa only [hlt.ne', ↓reduceIte] using horth

/-- The Gram–Schmidt vectors of `B^{-s}` are `(B^{-s})*_i = (‖b*_{l-1-i}‖²)⁻¹ • b*_{l-1-i}`. -/
theorem gramSchmidt_revDualFamily {l : ℕ} {u : Fin l → E} (hli : LinearIndependent ℝ u)
    (i : Fin l) :
    gramSchmidt ℝ (revDualFamily hli) i =
      (‖gramSchmidt ℝ u (Fin.rev i)‖ ^ 2)⁻¹ • gramSchmidt ℝ u (Fin.rev i) := by
  let v : E := (‖gramSchmidt ℝ u (Fin.rev i)‖ ^ 2)⁻¹ • gramSchmidt ℝ u (Fin.rev i)
  have hgs0 : gramSchmidt ℝ u (Fin.rev i) ≠ 0 := gramSchmidt_ne_zero _ hli
  have hnsq : ‖gramSchmidt ℝ u (Fin.rev i)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hgs0)
  have hv_orth : v ∈ (Submodule.span ℝ (revDualFamily hli '' Set.Iio i))ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro x hx
    refine Submodule.span_induction (fun _ ⟨j, hj, hjx⟩ => ?_) (inner_zero_right _)
      (fun _ _ _ _ h1 h2 => by rw [inner_add_right, h1, h2, add_zero])
      (fun _ _ _ h1 => by rw [inner_smul_right, h1, mul_zero]) hx
    have hrev : Fin.rev i < Fin.rev j := Fin.rev_lt_rev.2 hj
    rw [← hjx, revDualFamily, real_inner_smul_left, real_inner_comm,
      inner_dualFamily_gramSchmidt_of_le hli hrev.le]
    simp only [hrev.ne', ↓reduceIte, mul_zero]
  have hv_memV : v - revDualFamily hli i ∈ Submodule.span ℝ (Set.range (revDualFamily hli)) := by
    refine Submodule.sub_mem _ ?_ (Submodule.subset_span ⟨i, rfl⟩)
    rw [span_real_revDualFamily hli]
    exact Submodule.smul_mem _ _
      (span_gramSchmidt ℝ u ▸ Submodule.subset_span ⟨Fin.rev i, rfl⟩)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hv_memV
  have hc_eq (t : Fin l) : c t = 0 ∨ t < i := by
    by_cases hti : i ≤ t
    · left
      have hct : c t = ⟪v - revDualFamily hli i, u (Fin.rev t)⟫_ℝ := by
        rw [← hc, sum_inner, Finset.sum_eq_single_of_mem t (Finset.mem_univ t)]
        · simp [real_inner_smul_left, revDualFamily, inner_dualFamily hli]
        · intro s _ hst
          have hne : Fin.rev s ≠ Fin.rev t := Fin.rev_injective.ne hst
          simp [real_inner_smul_left, revDualFamily, inner_dualFamily hli, hne]
      rw [hct, inner_sub_left, real_inner_smul_left,
        real_inner_comm (u (Fin.rev t)) (gramSchmidt ℝ u (Fin.rev i)),
        revDualFamily, inner_dualFamily hli]
      rcases eq_or_lt_of_le hti with rfl | hlt
      · simp only [↓reduceIte]
        rw [real_inner_comm, inner_gramSchmidt_self_right,
          RCLike.ofReal_real_eq_id, id_eq, inv_mul_cancel₀ hnsq, sub_self]
      · have hrev : Fin.rev t < Fin.rev i := Fin.rev_lt_rev.2 hlt
        rw [ite_eq_right (fun h => (hrev.ne' h).elim), real_inner_comm,
          gramSchmidt_inv_triangular ℝ u hrev, mul_zero, sub_self]
    · exact Or.inr (lt_of_not_ge hti)
  have hsub : v - revDualFamily hli i ∈ Submodule.span ℝ (revDualFamily hli '' Set.Iio i) := by
    rw [← hc]
    refine Submodule.sum_mem _ fun t _ => ?_
    rcases hc_eq t with h0 | hlt
    · simp [h0]
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, hlt, rfl⟩)
  exact (eq_gramSchmidt_of_sub_mem_of_mem_orthogonal hsub hv_orth).symm

/-- `‖(B^{-s})*_i‖ = ‖b*_{l-1-i}‖⁻¹`. -/
theorem norm_gramSchmidt_revDualFamily {l : ℕ} {u : Fin l → E} (hli : LinearIndependent ℝ u)
    (i : Fin l) :
    ‖gramSchmidt ℝ (revDualFamily hli) i‖ = ‖gramSchmidt ℝ u (Fin.rev i)‖⁻¹ := by
  have hgs0 : gramSchmidt ℝ u (Fin.rev i) ≠ 0 := gramSchmidt_ne_zero _ hli
  have hn : 0 < ‖gramSchmidt ℝ u (Fin.rev i)‖ := norm_pos_iff.2 hgs0
  rw [gramSchmidt_revDualFamily hli i, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    inv_mul_eq_div, sq, div_mul_eq_div_div, div_self hn.ne', one_div]

/-- The first vector of `B^{-s}` has norm `‖(B^{-s})₀‖ = ‖b*_{l-1}‖⁻¹`. -/
theorem norm_revDualFamily_zero {l : ℕ} (hl : 0 < l) {u : Fin l → E} (hli : LinearIndependent ℝ u) :
    ‖revDualFamily hli ⟨0, hl⟩‖ = ‖gramSchmidt ℝ u ⟨l - 1, Nat.sub_lt hl zero_lt_one⟩‖⁻¹ := by
  rw [← gramSchmidt_mk_zero (revDualFamily hli) hl, norm_gramSchmidt_revDualFamily hli,
    show Fin.rev ⟨0, hl⟩ = ⟨l - 1, Nat.sub_lt hl zero_lt_one⟩ from Fin.ext (by simp [Fin.rev])]

/-- Determinant inversion for the reversed dual basis: `det(B^{-s}) = det(B)⁻¹`. -/
theorem latticeDet_span_revDualFamily {l : ℕ} {u : Fin l → E} (hli : LinearIndependent ℝ u) :
    ZLattice.latticeDet (Submodule.span ℤ (Set.range (revDualFamily hli))) =
      (ZLattice.latticeDet (Submodule.span ℤ (Set.range u)))⁻¹ := by
  let bU : Basis (Fin l) ℤ (Submodule.span ℤ (Set.range u)) :=
    Basis.span (hli.restrict_scalars' ℤ)
  let bD : Basis (Fin l) ℤ (Submodule.span ℤ (Set.range (revDualFamily hli))) :=
    Basis.span ((linearIndependent_revDualFamily hli).restrict_scalars' ℤ)
  have hbU : (fun i : Fin l => (bU i : E)) = u :=
    funext fun i => congrArg Subtype.val (Basis.span_apply (hli.restrict_scalars' ℤ) i)
  have hbD : (fun i : Fin l => (bD i : E)) = revDualFamily hli :=
    funext fun i => congrArg Subtype.val
      (Basis.span_apply ((linearIndependent_revDualFamily hli).restrict_scalars' ℤ) i)
  rw [ZLattice.latticeDet_eq_prod_norm_gramSchmidt bD,
    ZLattice.latticeDet_eq_prod_norm_gramSchmidt bU, hbD, hbU]
  calc ∏ i : Fin l, ‖gramSchmidt ℝ (revDualFamily hli) i‖
      = ∏ i : Fin l, ‖gramSchmidt ℝ u (Fin.rev i)‖⁻¹ :=
        Finset.prod_congr rfl fun i _ => norm_gramSchmidt_revDualFamily hli i
    _ = (∏ i : Fin l, ‖gramSchmidt ℝ u (Fin.rev i)‖)⁻¹ :=
        Finset.prod_inv_distrib (s := Finset.univ)
          (f := fun i : Fin l => ‖gramSchmidt ℝ u (Fin.rev i)‖)
    _ = (∏ i : Fin l, ‖gramSchmidt ℝ u i‖)⁻¹ := by
        congr 1
        exact Fintype.prod_equiv Fin.revPerm _ _ fun _ => rfl

private theorem restrictToSpan_span_eq {l : ℕ} {u : Fin l → E}
    (hli : LinearIndependent ℝ u) :
    (ZLattice.restrictToSpan (Submodule.span ℤ (Set.range u))).map
        ((LinearEquiv.ofEq _ _ (Submodule.span_span_of_tower ℤ ℝ _)).toLinearMap.restrictScalars
          ℤ) =
      Submodule.span ℤ (Set.range (Basis.span hli)) := by
  have hbV : ∀ j : Fin l, (Basis.span hli j : E) = u j := fun j =>
    congrArg Subtype.val (Basis.span_apply hli j)
  ext ⟨x, hx⟩
  simp only [Submodule.mem_map, ZLattice.restrictToSpan, Submodule.mem_comap,
    LinearMap.coe_restrictScalars, Submodule.coe_subtype, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_ofEq_apply, Subtype.ext_iff, Submodule.mem_span_range_iff_exists_fun ℤ]
  constructor
  · rintro ⟨⟨y, hy⟩, ⟨c, hc⟩, rfl⟩
    exact ⟨c, by simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, hbV] using hc⟩
  · rintro ⟨c, hc⟩
    have hx' : x ∈ Submodule.span ℝ (Submodule.span ℤ (Set.range u) : Set E) := by
      rw [Submodule.span_span_of_tower ℤ ℝ]
      exact hx
    refine ⟨⟨x, hx'⟩, ⟨c, ?_⟩, rfl⟩
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, hbV] using hc

/-- The integer span of `revDualFamily hli` equals the dual lattice of `span ℤ (range u)` inside
`V = span ℝ (range u)`. -/
theorem restrictToSpan_revDualFamily_eq_dualSubmodule {l : ℕ} {u : Fin l → E}
    (hli : LinearIndependent ℝ u) :
    (ZLattice.restrictToSpan (Submodule.span ℤ (Set.range (revDualFamily hli)))).map
        ((LinearEquiv.ofEq _ _ (by
          rw [Submodule.span_span_of_tower ℤ ℝ,
            span_real_revDualFamily hli])).toLinearMap.restrictScalars ℤ) =
      LinearMap.BilinForm.dualSubmodule (innerₗ (Submodule.span ℝ (Set.range u)))
        ((ZLattice.restrictToSpan (Submodule.span ℤ (Set.range u))).map
          ((LinearEquiv.ofEq _ _
            (Submodule.span_span_of_tower ℤ ℝ _)).toLinearMap.restrictScalars ℤ)) := by
  rw [restrictToSpan_span_eq hli, LinearMap.BilinForm.dualSubmodule_span_of_basis
    (innerₗ (Submodule.span ℝ (Set.range u))) innerₗ_nondegenerate (Basis.span hli)]
  ext ⟨x, hx⟩
  simp only [Submodule.mem_map, ZLattice.restrictToSpan, Submodule.mem_comap,
    LinearMap.coe_restrictScalars, Submodule.coe_subtype, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_ofEq_apply, Subtype.ext_iff, Submodule.mem_span_range_iff_exists_fun ℤ]
  constructor
  · rintro ⟨⟨y, hy⟩, ⟨c, hc⟩, rfl⟩
    refine ⟨fun i => c (Fin.rev i), ?_⟩
    have hc' : (∑ i, c i • revDualFamily hli i : E) = y := hc
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower]
    calc ∑ i, c (Fin.rev i) • (LinearMap.BilinForm.dualBasis
            (innerₗ (Submodule.span ℝ (Set.range u))) innerₗ_nondegenerate (Basis.span hli) i : E)
        = ∑ i, c i • revDualFamily hli i := by
          refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
          dsimp only [revDualFamily, dualFamily]
          simp only [Fin.revPerm_apply, Fin.rev_rev]
      _ = y := hc'
  · rintro ⟨c, hc⟩
    refine ⟨⟨x, ?_⟩, ⟨fun i => c (Fin.rev i), ?_⟩, rfl⟩
    · rw [Submodule.span_span_of_tower ℤ ℝ, span_real_revDualFamily hli]
      exact hx
    · simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at hc
      calc ∑ i, c (Fin.rev i) • revDualFamily hli i
          = ∑ i, c i • (LinearMap.BilinForm.dualBasis (innerₗ (Submodule.span ℝ (Set.range u)))
              innerₗ_nondegenerate (Basis.span hli) i : E) := by
            refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
            dsimp only [revDualFamily, dualFamily]
            simp only [Fin.revPerm_apply]
        _ = x := hc

/-- Characterization of membership in `span ℤ (range (revDualFamily hli))` via integral inner
products against `span ℤ (range u)`. -/
theorem mem_span_revDualFamily_iff {l : ℕ} {u : Fin l → E} (hli : LinearIndependent ℝ u)
    {x : E} :
    x ∈ Submodule.span ℤ (Set.range (revDualFamily hli)) ↔
      x ∈ Submodule.span ℝ (Set.range u) ∧
        ∀ m ∈ Submodule.span ℤ (Set.range u), ∃ z : ℤ, ⟪x, m⟫_ℝ = z := by
  have hleV : Submodule.span ℤ (Set.range (revDualFamily hli)) ≤
      (Submodule.span ℝ (Set.range u)).restrictScalars ℤ :=
    Submodule.span_le.2 fun _ ⟨i, hi⟩ =>
      hi ▸ (span_real_revDualFamily hli ▸ Submodule.subset_span ⟨i, rfl⟩)
  constructor
  · intro hx
    refine ⟨hleV hx, fun m hm => ?_⟩
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hx
    obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hm
    refine ⟨∑ i : Fin l, a i * b (Fin.rev i), ?_⟩
    simp_rw [← Int.cast_smul_eq_zsmul ℝ, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, revDualFamily, inner_dualFamily hli]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Int.cast_sum, Int.cast_mul]
  · rintro ⟨hxV, hint⟩
    choose z hz using fun i => hint (u i) (Submodule.subset_span ⟨i, rfl⟩)
    let w : E := ∑ i : Fin l, z (Fin.rev i) • revDualFamily hli i
    have hw_mem : w ∈ Submodule.span ℤ (Set.range (revDualFamily hli)) :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hdiff_V : x - w ∈ Submodule.span ℝ (Set.range u) :=
      Submodule.sub_mem _ hxV (hleV hw_mem)
    have hdiff_orth : ∀ i : Fin l, ⟪x - w, u i⟫_ℝ = 0 := fun i => by
      rw [inner_sub_left, hz i]
      simp only [w, ← Int.cast_smul_eq_zsmul ℝ, sum_inner, real_inner_smul_left, revDualFamily,
        inner_dualFamily hli, mul_ite, mul_one, mul_zero, Fin.rev_eq_iff, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Fin.rev_rev, sub_self]
    have h0_all : ∀ y ∈ Submodule.span ℝ (Set.range u), ⟪x - w, y⟫_ℝ = 0 := fun y hy =>
      Submodule.span_induction (fun _ ⟨i, hi⟩ => hi ▸ hdiff_orth i) (inner_zero_right _)
        (fun _ _ _ _ h1 h2 => by rw [inner_add_right, h1, h2, add_zero])
        (fun _ _ _ h1 => by rw [inner_smul_right, h1, mul_zero]) hy
    exact (sub_eq_zero.1 (inner_self_eq_zero.1 (h0_all _ hdiff_V))) ▸ hw_mem

/-- Equal `ℤ`-spans induce equal `ℤ`-spans on the corresponding reversed dual bases. -/
theorem span_revDualFamily_eq_of_span_eq {l : ℕ} {u v : Fin l → E}
    (hu : LinearIndependent ℝ u) (hv : LinearIndependent ℝ v)
    (hsp : Submodule.span ℤ (Set.range u) = Submodule.span ℤ (Set.range v)) :
    Submodule.span ℤ (Set.range (revDualFamily hu)) =
      Submodule.span ℤ (Set.range (revDualFamily hv)) := by
  have hV : Submodule.span ℝ (Set.range u) = Submodule.span ℝ (Set.range v) := by
    rw [← Submodule.span_span_of_tower ℤ ℝ (Set.range u), hsp,
      Submodule.span_span_of_tower ℤ ℝ (Set.range v)]
  ext x
  rw [mem_span_revDualFamily_iff hu, mem_span_revDualFamily_iff hv, hV, hsp]

end ReversedDual

/-! ### 3. Local block reduction conditions, Fact 2.1, and Lemma 2.2 -/

section LocalConditions

/-- Raising a non-negative `k`-th root `x ^ (k⁻¹)` to the `k`-th natural power recovers `x`. -/
theorem rpow_inv_pow_cancel {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hk : 0 < k) :
    (x ^ ((k : ℝ)⁻¹)) ^ k = x := by
  rw [← Real.rpow_natCast (x ^ ((k : ℝ)⁻¹)) k, ← Real.rpow_mul hx,
    inv_mul_cancel₀ (by exact_mod_cast hk.ne'), Real.rpow_one]

private theorem pow_sub_one_mul_self (x : ℝ) {d : ℕ} (hd : 0 < d) :
    x ^ (d - 1) * x = x ^ d := by
  rw [← pow_succ, Nat.sub_add_cancel hd]

section

variable {E : Type*} [NormedAddCommGroup E]

/-- `b : Fin l → E` is `δ`-SVP-reduced (`[AggarwalLiNguyenStephensDavidowitz2019]`, §2.3, p. 8):
`0 < l` and `‖b 0‖ ≤ δ · λ₁(span ℤ (range b))`. -/
@[expose] def IsSVPReduced (δ : ℝ) {l : ℕ} (b : Fin l → E) : Prop :=
  ∃ h : 0 < l, ‖b ⟨0, h⟩‖ ≤ δ * ZLattice.minimum (Submodule.span ℤ (Set.range b))

theorem IsSVPReduced.mono {δ δ' : ℝ} {l : ℕ} {b : Fin l → E}
    (hb : IsSVPReduced δ b) (hδ : δ ≤ δ') : IsSVPReduced δ' b :=
  let ⟨h, hle⟩ := hb
  ⟨h, hle.trans (mul_le_mul_of_nonneg_right hδ (ZLattice.minimum_nonneg _))⟩

end

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `b : Fin l → E` is `δ`-HSVP-reduced (`[AggarwalLiNguyenStephensDavidowitz2019]`, §2.3, p. 8):
`0 < l` and `‖b 0‖ ≤ δ · det(span ℤ (range b))^{1/l}`. -/
@[expose] def IsHSVPReduced (δ : ℝ) {l : ℕ} (b : Fin l → E) : Prop :=
  ∃ h : 0 < l, ‖b ⟨0, h⟩‖ ≤ δ * ZLattice.latticeDet (Submodule.span ℤ (Set.range b)) ^ ((l : ℝ)⁻¹)

theorem IsHSVPReduced.mono {δ δ' : ℝ} {l : ℕ} {b : Fin l → E}
    (hb : IsHSVPReduced δ b) (hδ : δ ≤ δ') : IsHSVPReduced δ' b :=
  let ⟨h, hle⟩ := hb
  ⟨h, hle.trans (mul_le_mul_of_nonneg_right hδ (Real.rpow_nonneg (ZLattice.latticeDet_nonneg _) _))⟩

theorem IsHSVPReduced.pos {δ : ℝ} {l : ℕ} {b : Fin l → E}
    (hb : IsHSVPReduced δ b) (hli : LinearIndependent ℝ b) : 0 < δ := by
  obtain ⟨hl, hle⟩ := hb
  have hpos : 0 < ‖b ⟨0, hl⟩‖ := norm_pos_iff.2 (hli.ne_zero ⟨0, hl⟩)
  have hdet : 0 ≤ ZLattice.latticeDet (Submodule.span ℤ (Set.range b)) ^ ((l : ℝ)⁻¹) :=
    Real.rpow_nonneg (ZLattice.latticeDet_nonneg _) _
  by_contra hle0
  have : δ * ZLattice.latticeDet (Submodule.span ℤ (Set.range b)) ^ ((l : ℝ)⁻¹) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hle0) hdet
  linarith

/-- `b : Fin l → E` is `δ`-dual-SVP-reduced (`[AggarwalLiNguyenStephensDavidowitz2019]`, §2.3,
p. 8): `b` is `ℝ`-linearly independent and its reversed dual `revDualFamily` is `δ`-SVP-reduced.
(The source's `δ`-DSVP-reduced predicate additionally requires `1/3`-LLL-reducedness for bit-size
growth; the geometric approximation and round-potential proofs require only this dual-SVP bound.) -/
@[expose] def IsDualSVPReduced (δ : ℝ) {l : ℕ} (b : Fin l → E) : Prop :=
  ∃ hli : LinearIndependent ℝ b, IsSVPReduced δ (revDualFamily hli)

/-- `b : Fin l → E` is `δ`-DHSVP-reduced (`[AggarwalLiNguyenStephensDavidowitz2019]`, §2.3, p. 8):
`b` is `ℝ`-linearly independent and its reversed dual `revDualFamily` is `δ`-HSVP-reduced. -/
@[expose] def IsDualHSVPReduced (δ : ℝ) {l : ℕ} (b : Fin l → E) : Prop :=
  ∃ hli : LinearIndependent ℝ b, IsHSVPReduced δ (revDualFamily hli)

theorem IsDualSVPReduced.mono {δ δ' : ℝ} {l : ℕ} {b : Fin l → E}
    (hb : IsDualSVPReduced δ b) (hδ : δ ≤ δ') : IsDualSVPReduced δ' b :=
  let ⟨hli, hsvp⟩ := hb
  ⟨hli, hsvp.mono hδ⟩

theorem IsDualHSVPReduced.mono {δ δ' : ℝ} {l : ℕ} {b : Fin l → E}
    (hb : IsDualHSVPReduced δ b) (hδ : δ ≤ δ') : IsDualHSVPReduced δ' b :=
  let ⟨hli, hhsvp⟩ := hb
  ⟨hli, hhsvp.mono hδ⟩

theorem IsSVPReduced.one_le {δ : ℝ} {l : ℕ} {b : Fin l → E}
    (hb : IsSVPReduced δ b) (hli : LinearIndependent ℝ b) : 1 ≤ δ := by
  obtain ⟨hl, hle⟩ := hb
  let Λ := Submodule.span ℤ (Set.range b)
  have hΛ : Λ ≠ ⊥ := fun h0 => hli.ne_zero ⟨0, hl⟩ <|
    (Submodule.mem_bot ℤ).1 (h0 ▸ Submodule.subset_span ⟨⟨0, hl⟩, rfl⟩)
  let V := Submodule.span ℝ (Λ : Set E)
  have hV : V = Submodule.span ℝ (Set.range b) := Submodule.span_span_of_tower ℤ ℝ (Set.range b)
  have : FiniteDimensional ℝ V := hV ▸ FiniteDimensional.span_of_finite ℝ (Set.finite_range b)
  let ΛR := ZLattice.restrictToSpan Λ
  have : DiscreteTopology Λ := ZLattice.discreteTopology_span_int hli
  have : DiscreteTopology ΛR := ZLattice.discreteTopology_restrictToSpan Λ
  have hmin_le : ZLattice.minimum Λ ≤ ‖b ⟨0, hl⟩‖ :=
    ZLattice.minimum_le_norm (Submodule.subset_span ⟨⟨0, hl⟩, rfl⟩) (hli.ne_zero ⟨0, hl⟩)
  have hpos : 0 < ZLattice.minimum Λ := by
    have hΛR : ΛR ≠ ⊥ := by
      intro h0
      apply hΛ
      ext x
      constructor
      · intro hxΛ
        have hxV : (⟨x, Submodule.subset_span hxΛ⟩ : V) ∈ ΛR := hxΛ
        rw [h0, Submodule.mem_bot] at hxV
        exact Submodule.mem_bot ℤ |>.2 (congrArg Subtype.val hxV)
      · intro hx0
        rw [Submodule.mem_bot] at hx0
        exact hx0 ▸ Λ.zero_mem
    have hmin_pos : 0 < ZLattice.minimum ΛR := ZLattice.minimum_pos hΛR
    have hle_eq : ZLattice.minimum ΛR ≤ ZLattice.minimum Λ :=
      (ZLattice.le_minimum_iff hΛ).2 fun x hx hx0 =>
        ZLattice.minimum_le_norm (L := ΛR) (v := ⟨x, Submodule.subset_span hx⟩) hx
          (fun h => hx0 (congrArg Subtype.val h))
    exact hmin_pos.trans_le hle_eq
  by_contra hlt
  nlinarith

/-- Every `δ`-SVP-reduced linearly independent family (`δ ≥ 0`) is `(δ · √(γ_l))`-HSVP-reduced. -/
theorem IsSVPReduced.isHSVPReduced {δ : ℝ} (hδ : 0 ≤ δ) {l : ℕ} {b : Fin l → E}
    (hb : IsSVPReduced δ b) (hli : LinearIndependent ℝ b) :
    IsHSVPReduced (δ * Real.sqrt (hermiteConstant l)) b := by
  obtain ⟨hl, hle⟩ := hb
  refine ⟨hl, hle.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (minimum_le_sqrt_hermiteConstant_mul_latticeDet hl hli) hδ

/-- Every `δ`-dual-SVP-reduced family (`δ ≥ 0`) is `(δ · √(γ_l))`-DHSVP-reduced. -/
theorem IsDualSVPReduced.isDualHSVPReduced {δ : ℝ} (hδ : 0 ≤ δ) {l : ℕ} {b : Fin l → E}
    (hb : IsDualSVPReduced δ b) :
    IsDualHSVPReduced (δ * Real.sqrt (hermiteConstant l)) b :=
  let ⟨hli, hsvp⟩ := hb
  ⟨hli, hsvp.isHSVPReduced hδ (linearIndependent_revDualFamily hli)⟩

/-- Explicit characterization of `IsDualHSVPReduced` via `det(B)^{1/l} ≤ δ · ‖b*_{l-1}‖`. -/
theorem IsDualHSVPReduced.latticeDet_rpow_le {δ : ℝ} {l : ℕ} {b : Fin l → E}
    (hb : IsDualHSVPReduced δ b) :
    ∃ (hl : 0 < l) (_ : LinearIndependent ℝ b),
      ZLattice.latticeDet (Submodule.span ℤ (Set.range b)) ^ ((l : ℝ)⁻¹) ≤
        δ * ‖gramSchmidt ℝ b ⟨l - 1, Nat.sub_lt hl zero_lt_one⟩‖ := by
  obtain ⟨hli, ⟨hl, hle⟩⟩ := hb
  refine ⟨hl, hli, ?_⟩
  rw [norm_revDualFamily_zero hl hli, latticeDet_span_revDualFamily hli] at hle
  have hdet_pos : 0 < ZLattice.latticeDet (Submodule.span ℤ (Set.range b)) := by
    let bZ : Basis (Fin l) ℤ (Submodule.span ℤ (Set.range b)) :=
      Basis.span (hli.restrict_scalars' ℤ)
    rw [ZLattice.latticeDet_eq_prod_norm_gramSchmidt bZ]
    refine Finset.prod_pos fun i _ => norm_pos_iff.2 ?_
    have hbZ : (fun t : Fin l => (bZ t : E)) = b :=
      funext fun t => congrArg Subtype.val (Basis.span_apply (hli.restrict_scalars' ℤ) t)
    rw [hbZ]
    exact gramSchmidt_ne_zero i hli
  have hrpow_pos : 0 < ZLattice.latticeDet (Submodule.span ℤ (Set.range b)) ^ ((l : ℝ)⁻¹) :=
    Real.rpow_pos_of_pos hdet_pos _
  have hgs_pos : 0 < ‖gramSchmidt ℝ b ⟨l - 1, Nat.sub_lt hl zero_lt_one⟩‖ :=
    norm_pos_iff.2 (gramSchmidt_ne_zero _ hli)
  rw [Real.inv_rpow hdet_pos.le, ← one_div, ← one_div] at hle
  calc ZLattice.latticeDet (Submodule.span ℤ (Set.range b)) ^ ((l : ℝ)⁻¹)
      = (1 / ‖gramSchmidt ℝ b ⟨l - 1, Nat.sub_lt hl zero_lt_one⟩‖) *
          (‖gramSchmidt ℝ b ⟨l - 1, Nat.sub_lt hl zero_lt_one⟩‖ *
            ZLattice.latticeDet (Submodule.span ℤ (Set.range b)) ^ ((l : ℝ)⁻¹)) := by
        field_simp [hgs_pos.ne']
    _ ≤ (δ * (1 / ZLattice.latticeDet (Submodule.span ℤ (Set.range b)) ^ ((l : ℝ)⁻¹))) *
          (‖gramSchmidt ℝ b ⟨l - 1, Nat.sub_lt hl zero_lt_one⟩‖ *
            ZLattice.latticeDet (Submodule.span ℤ (Set.range b)) ^ ((l : ℝ)⁻¹)) := by
        gcongr
    _ = δ * ‖gramSchmidt ℝ b ⟨l - 1, Nat.sub_lt hl zero_lt_one⟩‖ := by
        field_simp [hrpow_pos.ne']

/-- A family `b : Fin (d + 1) → E` is `δ`-twin-reduced (`[AggarwalLiNguyenStephensDavidowitz2019]`,
§2.3, p. 8) if `b` is `ℝ`-linearly independent, `B_{[0..d)}` is `δ`-HSVP-reduced, and
`B_{[1..d+1)}` is `δ`-DHSVP-reduced. -/
structure IsTwinReduced (δ : ℝ) {d : ℕ} (b : Fin (d + 1) → E) : Prop where
  /-- The vectors are linearly independent over `ℝ`. -/
  linearIndependent : LinearIndependent ℝ b
  /-- The primal prefix block `B_{[0..d)}` is `δ`-HSVP-reduced. -/
  primal : IsHSVPReduced δ (projBlock b 0 d (by omega))
  /-- The dual suffix block `B_{[1..d+1)}` is `δ`-DHSVP-reduced. -/
  dual : IsDualHSVPReduced δ (projBlock b 1 d (by omega))

theorem IsTwinReduced.pos {δ : ℝ} {d : ℕ} {b : Fin (d + 1) → E}
    (hb : IsTwinReduced δ b) (_hd : 0 < d) : 0 < δ :=
  hb.primal.pos (linearIndependent_projBlock hb.linearIndependent (a := 0) (l := d) (by omega))

/-- Congruence of projected block lattice determinants under equal start and length indices. -/
theorem latticeDet_span_projBlock_congr {n a₁ a₂ l₁ l₂ : ℕ} (b : Fin n → E)
    (ha : a₁ = a₂) (hl : l₁ = l₂) (h₁ : a₁ + l₁ ≤ n) (h₂ : a₂ + l₂ ≤ n) :
    ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b a₁ l₁ h₁))) =
      ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b a₂ l₂ h₂))) := by
  subst ha hl
  rfl

private theorem latticeDet_span_projBlock_zero_eq_norm_mul {d : ℕ} {b : Fin (d + 1) → E}
    (hli : LinearIndependent ℝ b) (hd : 0 < d) :
    ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b 0 d (by omega)))) =
      ‖b 0‖ * ZLattice.latticeDet
        (Submodule.span ℤ (Set.range (projBlock b 1 (d - 1) (by omega)))) := by
  have heq := latticeDet_span_projBlock_add hli (a := 0) (l₁ := 1) (l₂ := d - 1) (by omega)
  have h01 : ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b 0 1 (by omega)))) =
      ‖b 0‖ := by
    rw [latticeDet_span_projBlock hli, Fin.prod_univ_one]
    simp only [Fin.val_zero, add_zero]
    rw [show (⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) (by omega)⟩ : Fin (d + 1)) =
      ⟨0, Nat.succ_pos d⟩ from rfl, gramSchmidt_mk_zero b (Nat.succ_pos d)]
    rfl
  have hL : ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b 0 d (by omega)))) =
      ZLattice.latticeDet
        (Submodule.span ℤ (Set.range (projBlock b 0 (1 + (d - 1)) (by omega)))) :=
    latticeDet_span_projBlock_congr b (a₁ := 0) (a₂ := 0) (l₁ := d) (l₂ := 1 + (d - 1))
      rfl (by omega) (by omega) (by omega)
  have hR : ZLattice.latticeDet
        (Submodule.span ℤ (Set.range (projBlock b (0 + 1) (d - 1) (by omega)))) =
      ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b 1 (d - 1) (by omega)))) :=
    latticeDet_span_projBlock_congr b (a₁ := 0 + 1) (a₂ := 1) (l₁ := d - 1) (l₂ := d - 1)
      (by omega) rfl (by omega) (by omega)
  rw [hL, heq, h01, hR]

private theorem latticeDet_span_projBlock_one_eq_mul_norm {d : ℕ} {b : Fin (d + 1) → E}
    (hli : LinearIndependent ℝ b) (hd : 0 < d) :
    ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b 1 d (by omega)))) =
      ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b 1 (d - 1) (by omega)))) *
        ‖gramSchmidt ℝ b ⟨d, Nat.lt_succ_self d⟩‖ := by
  have hadd := latticeDet_span_projBlock_add hli (a := 1) (l₁ := d - 1) (l₂ := 1) (by omega)
  have hlast : ZLattice.latticeDet
      (Submodule.span ℤ (Set.range (projBlock b (1 + (d - 1)) 1 (by omega)))) =
      ‖gramSchmidt ℝ b ⟨d, Nat.lt_succ_self d⟩‖ := by
    rw [latticeDet_span_projBlock hli, Fin.prod_univ_one]
    congr 2
    ext
    simp only [Fin.val_zero, add_zero]
    omega
  have hL := latticeDet_span_projBlock_congr b (a₁ := 1) (a₂ := 1) (l₁ := d) (l₂ := (d - 1) + 1)
    rfl (by omega) (by omega) (by omega)
  rw [hL, hadd, hlast]

/-- Intermediate determinant bounds for a `δ`-twin-reduced family `b : Fin (d + 1) → E`. -/
theorem twinReduced_pow_bounds {δ : ℝ} {d : ℕ} {b : Fin (d + 1) → E}
    (hb : IsTwinReduced δ b) (hd : 2 ≤ d) :
    ‖b 0‖ ^ (d - 1) ≤ δ ^ d * ZLattice.latticeDet
        (Submodule.span ℤ (Set.range (projBlock b 1 (d - 1) (by omega)))) ∧
      ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b 1 (d - 1) (by omega)))) ≤
        δ ^ d * ‖gramSchmidt ℝ b ⟨d, Nat.lt_succ_self d⟩‖ ^ (d - 1) := by
  have hd0 : 0 < d := by omega
  obtain ⟨_, hprimal⟩ := hb.primal
  obtain ⟨_, _, hdual⟩ := hb.dual.latticeDet_rpow_le
  have hgs_eq : projBlock b 0 d (by omega) ⟨0, hd0⟩ = b 0 := by
    simp [projBlock, projVec_zero]
  rw [hgs_eq] at hprimal
  have hb0_pos : 0 < ‖b 0‖ := norm_pos_iff.2 (hb.linearIndependent.ne_zero 0)
  have hpow1 : ‖b 0‖ ^ d ≤ δ ^ d *
      ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b 0 d (by omega)))) := by
    have hp := pow_le_pow_left₀ (norm_nonneg _) hprimal d
    rwa [mul_pow, rpow_inv_pow_cancel (ZLattice.latticeDet_nonneg _) hd0] at hp
  rw [latticeDet_span_projBlock_zero_eq_norm_mul hb.linearIndependent hd0] at hpow1
  have hpow1' : ‖b 0‖ ^ (d - 1) * ‖b 0‖ ≤ (δ ^ d * ZLattice.latticeDet
      (Submodule.span ℤ (Set.range (projBlock b 1 (d - 1) (by omega))))) * ‖b 0‖ := by
    calc ‖b 0‖ ^ (d - 1) * ‖b 0‖ = ‖b 0‖ ^ d := pow_sub_one_mul_self ‖b 0‖ hd0
      _ ≤ δ ^ d * (‖b 0‖ * ZLattice.latticeDet
            (Submodule.span ℤ (Set.range (projBlock b 1 (d - 1) (by omega))))) := hpow1
      _ = (δ ^ d * ZLattice.latticeDet
            (Submodule.span ℤ (Set.range (projBlock b 1 (d - 1) (by omega))))) * ‖b 0‖ := by ring
  have hstep1 := le_of_mul_le_mul_right hpow1' hb0_pos
  have hgsd_eq : gramSchmidt ℝ (projBlock b 1 d (by omega)) ⟨d - 1, Nat.sub_lt hd0 zero_lt_one⟩ =
      gramSchmidt ℝ b ⟨d, Nat.lt_succ_self d⟩ := by
    rw [gramSchmidt_projBlock]
    congr 1
    ext
    simp only
    omega
  rw [hgsd_eq] at hdual
  have hgsd_pos : 0 < ‖gramSchmidt ℝ b ⟨d, Nat.lt_succ_self d⟩‖ :=
    norm_pos_iff.2 (gramSchmidt_ne_zero _ hb.linearIndependent)
  have hpow2 : ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b 1 d (by omega)))) ≤
      δ ^ d * ‖gramSchmidt ℝ b ⟨d, Nat.lt_succ_self d⟩‖ ^ d := by
    have hp := pow_le_pow_left₀ (Real.rpow_nonneg (ZLattice.latticeDet_nonneg _) _) hdual d
    rwa [rpow_inv_pow_cancel (ZLattice.latticeDet_nonneg _) hd0, mul_pow] at hp
  rw [latticeDet_span_projBlock_one_eq_mul_norm hb.linearIndependent hd0,
    ← pow_sub_one_mul_self ‖gramSchmidt ℝ b ⟨d, Nat.lt_succ_self d⟩‖ hd0, ← mul_assoc] at hpow2
  exact ⟨hstep1, le_of_mul_le_mul_right hpow2 hgsd_pos⟩

/-- **Fact 2.1, Eq. (3)** of `[AggarwalLiNguyenStephensDavidowitz2019]` (§2.3, p. 8): if
`b : Fin (d + 1) → E` (`d ≥ 2`) is `δ`-twin-reduced, then
`‖b 0‖ ≤ δ ^ (2 * d / (d - 1)) * ‖b*_d‖`. -/
theorem IsTwinReduced.norm_zero_le {δ : ℝ} {d : ℕ} {b : Fin (d + 1) → E}
    (hb : IsTwinReduced δ b) (hd : 2 ≤ d) :
    ‖b 0‖ ≤ δ ^ (2 * (d : ℝ) / ((d : ℝ) - 1)) *
      ‖gramSchmidt ℝ b ⟨d, Nat.lt_succ_self d⟩‖ := by
  have hd0 : 0 < d := by omega
  have hδ : 0 < δ := hb.pos hd0
  obtain ⟨h1, h2⟩ := twinReduced_pow_bounds hb hd
  have hcomb : ‖b 0‖ ^ (d - 1) ≤
      δ ^ (2 * d) * ‖gramSchmidt ℝ b ⟨d, Nat.lt_succ_self d⟩‖ ^ (d - 1) := by
    calc ‖b 0‖ ^ (d - 1)
        ≤ δ ^ d * ZLattice.latticeDet
            (Submodule.span ℤ (Set.range (projBlock b 1 (d - 1) (by omega)))) := h1
      _ ≤ δ ^ d * (δ ^ d * ‖gramSchmidt ℝ b ⟨d, Nat.lt_succ_self d⟩‖ ^ (d - 1)) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg hδ.le _)
      _ = δ ^ (2 * d) * ‖gramSchmidt ℝ b ⟨d, Nat.lt_succ_self d⟩‖ ^ (d - 1) := by
          rw [two_mul, pow_add]; ring
  have hd1 : (d : ℝ) - 1 ≠ 0 := by cast_linarith
  have hrhs : (δ ^ (2 * (d : ℝ) / ((d : ℝ) - 1)) *
      ‖gramSchmidt ℝ b ⟨d, Nat.lt_succ_self d⟩‖) ^ (d - 1) =
      δ ^ (2 * d) * ‖gramSchmidt ℝ b ⟨d, Nat.lt_succ_self d⟩‖ ^ (d - 1) := by
    rw [mul_pow, ← Real.rpow_natCast (δ ^ _), ← Real.rpow_mul hδ.le,
      show ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 by rw [Nat.cast_sub (by omega), Nat.cast_one],
      div_mul_cancel₀ _ hd1, ← Nat.cast_two, ← Nat.cast_mul, Real.rpow_natCast]
  rw [← hrhs] at hcomb
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (Real.rpow_nonneg hδ.le _) (norm_nonneg _)) (by omega)).1 hcomb

private theorem latticeDet_twinReduced_eq {d : ℕ} {b : Fin (d + 1) → E}
    (hli : LinearIndependent ℝ b) (hd0 : 0 < d) :
    ZLattice.latticeDet (Submodule.span ℤ (Set.range b)) =
      ‖b 0‖ * ZLattice.latticeDet
          (Submodule.span ℤ (Set.range (projBlock b 1 (d - 1) (by omega)))) *
        ‖gramSchmidt ℝ b ⟨d, Nat.lt_succ_self d⟩‖ := by
  have hadd := latticeDet_span_projBlock_add hli (a := 0) (l₁ := d) (l₂ := 1) (by omega)
  have hlast : ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b d 1 (by omega)))) =
      ‖gramSchmidt ℝ b ⟨d, Nat.lt_succ_self d⟩‖ := by
    rw [latticeDet_span_projBlock hli, Fin.prod_univ_one]
    simp
  have hmid :
      ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b (0 + d) 1 (by omega)))) =
      ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b d 1 (by omega)))) :=
    latticeDet_span_projBlock_congr b (zero_add d) rfl (by omega) (by omega)
  calc ZLattice.latticeDet (Submodule.span ℤ (Set.range b))
      = ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b 0 (d + 1) (by omega)))) := by
        rw [projBlock_zero_self]
    _ = ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b 0 d (by omega)))) *
          ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b (0 + d) 1 (by omega)))) :=
        hadd
    _ = _ := by
        rw [hmid, hlast, latticeDet_span_projBlock_zero_eq_norm_mul hli hd0]

private theorem twinReduced_det_pow_bounds {δ : ℝ} {d : ℕ} {b : Fin (d + 1) → E}
    (hb : IsTwinReduced δ b) (hd : 2 ≤ d) :
    ‖b 0‖ ^ ((d + 1) * (d - 1)) ≤
        δ ^ (d * (d + 1)) * ZLattice.latticeDet (Submodule.span ℤ (Set.range b)) ^ (d - 1) ∧
      ZLattice.latticeDet (Submodule.span ℤ (Set.range b)) ^ (d - 1) ≤
        δ ^ (d * (d + 1)) * ‖gramSchmidt ℝ b ⟨d, Nat.lt_succ_self d⟩‖ ^ ((d + 1) * (d - 1)) := by
  have hd0 : 0 < d := by omega
  have hδ : 0 < δ := hb.pos hd0
  obtain ⟨h1, h2⟩ := twinReduced_pow_bounds hb hd
  have hdet_eq := latticeDet_twinReduced_eq hb.linearIndependent hd0
  have hcomb : ‖b 0‖ ^ (d - 1) ≤
      δ ^ (2 * d) * ‖gramSchmidt ℝ b ⟨d, Nat.lt_succ_self d⟩‖ ^ (d - 1) :=
    h1.trans ((mul_le_mul_of_nonneg_left h2 (pow_nonneg hδ.le _)).trans_eq
      (by rw [← mul_assoc, ← pow_add, ← two_mul]))
  set M := ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b 1 (d - 1) (by omega))))
  have hM0 : 0 ≤ M := ZLattice.latticeDet_nonneg _
  have h1d : 1 ≤ d := by omega
  have hexp1 : (d + 1) * (d - 1) = (d - 1) + (d - 1) * (d - 1) + (d - 1) := by zify [h1d]; ring
  have hexp2 : 2 * d + d * (d - 1) = d * (d + 1) := by zify [h1d]; ring
  refine ⟨?_, ?_⟩
  · calc ‖b 0‖ ^ ((d + 1) * (d - 1))
        = ‖b 0‖ ^ (d - 1) * (‖b 0‖ ^ (d - 1)) ^ (d - 1) * ‖b 0‖ ^ (d - 1) := by
          rw [hexp1, pow_add, pow_add, pow_mul]
      _ ≤ (δ ^ (2 * d) * ‖gramSchmidt ℝ b ⟨d, Nat.lt_succ_self d⟩‖ ^ (d - 1)) *
            (δ ^ d * M) ^ (d - 1) * ‖b 0‖ ^ (d - 1) := by gcongr
      _ = δ ^ (2 * d + d * (d - 1)) *
            (‖b 0‖ * M * ‖gramSchmidt ℝ b ⟨d, Nat.lt_succ_self d⟩‖) ^ (d - 1) := by
          rw [mul_pow, ← pow_mul, mul_pow, mul_pow, pow_add]; ring
      _ = δ ^ (d * (d + 1)) * ZLattice.latticeDet (Submodule.span ℤ (Set.range b)) ^ (d - 1) := by
          rw [hexp2, hdet_eq]
  · calc ZLattice.latticeDet (Submodule.span ℤ (Set.range b)) ^ (d - 1)
        = ‖b 0‖ ^ (d - 1) * M ^ (d - 1) * ‖gramSchmidt ℝ b ⟨d, Nat.lt_succ_self d⟩‖ ^ (d - 1) := by
          rw [hdet_eq, mul_pow, mul_pow]
      _ ≤ (δ ^ (2 * d) * ‖gramSchmidt ℝ b ⟨d, Nat.lt_succ_self d⟩‖ ^ (d - 1)) *
            (δ ^ d * ‖gramSchmidt ℝ b ⟨d, Nat.lt_succ_self d⟩‖ ^ (d - 1)) ^ (d - 1) *
            ‖gramSchmidt ℝ b ⟨d, Nat.lt_succ_self d⟩‖ ^ (d - 1) := by gcongr
      _ = δ ^ (2 * d + d * (d - 1)) *
            ‖gramSchmidt ℝ b ⟨d, Nat.lt_succ_self d⟩‖ ^
              ((d - 1) + (d - 1) * (d - 1) + (d - 1)) := by
          conv_rhs => rw [pow_add, pow_add, pow_add]
          rw [mul_pow, ← pow_mul, ← pow_mul]
          ring
      _ = δ ^ (d * (d + 1)) *
            ‖gramSchmidt ℝ b ⟨d, Nat.lt_succ_self d⟩‖ ^ ((d + 1) * (d - 1)) := by
          rw [hexp1, hexp2]

/-- **Fact 2.1, Eq. (4)** of `[AggarwalLiNguyenStephensDavidowitz2019]` (§2.3, p. 8): if
`b : Fin (d + 1) → E` (`d ≥ 2`) is `δ`-twin-reduced, then
`δ ^ (-d / (d - 1)) * ‖b 0‖ ≤ det(B)^{1/(d+1)} ≤ δ ^ (d / (d - 1)) * ‖b*_d‖`. -/
theorem IsTwinReduced.latticeDet_rpow_bounds {δ : ℝ} {d : ℕ} {b : Fin (d + 1) → E}
    (hb : IsTwinReduced δ b) (hd : 2 ≤ d) :
    δ ^ (-(d : ℝ) / ((d : ℝ) - 1)) * ‖b 0‖ ≤
        ZLattice.latticeDet (Submodule.span ℤ (Set.range b)) ^ (((d + 1 : ℕ) : ℝ)⁻¹) ∧
      ZLattice.latticeDet (Submodule.span ℤ (Set.range b)) ^ (((d + 1 : ℕ) : ℝ)⁻¹) ≤
        δ ^ ((d : ℝ) / ((d : ℝ) - 1)) * ‖gramSchmidt ℝ b ⟨d, Nat.lt_succ_self d⟩‖ := by
  have hd0 : 0 < d := by omega
  have hδ : 0 < δ := hb.pos hd0
  obtain ⟨hlow_pow, hupp_pow⟩ := twinReduced_det_pow_bounds hb hd
  have hdet_nn : 0 ≤ ZLattice.latticeDet (Submodule.span ℤ (Set.range b)) :=
    ZLattice.latticeDet_nonneg _
  have hm_pos : 0 < (d + 1) * (d - 1) := Nat.mul_pos (Nat.succ_pos d) (by omega)
  have hdet_simp :
      (ZLattice.latticeDet (Submodule.span ℤ (Set.range b)) ^ (((d + 1 : ℕ) : ℝ)⁻¹)) ^
          ((d + 1) * (d - 1)) =
        ZLattice.latticeDet (Submodule.span ℤ (Set.range b)) ^ (d - 1) := by
    rw [pow_mul, rpow_inv_pow_cancel hdet_nn (Nat.succ_pos d)]
  have hd1 : (d : ℝ) - 1 ≠ 0 := by cast_linarith
  have hd1' : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hrpos : (δ ^ ((d : ℝ) / ((d : ℝ) - 1))) ^ ((d + 1) * (d - 1)) = δ ^ (d * (d + 1)) := by
    rw [← Real.rpow_natCast (δ ^ _), ← Real.rpow_mul hδ.le, Nat.cast_mul, hd1']
    have heq : (d : ℝ) / ((d : ℝ) - 1) * (((d + 1 : ℕ) : ℝ) * ((d : ℝ) - 1)) =
        ((d * (d + 1) : ℕ) : ℝ) := by
      rw [← mul_assoc, mul_comm (_ / _), mul_assoc, div_mul_cancel₀ _ hd1,
        Nat.cast_mul, Nat.cast_add_one]
      ring
    rw [heq, Real.rpow_natCast]
  have hrneg : (δ ^ (-(d : ℝ) / ((d : ℝ) - 1))) ^ ((d + 1) * (d - 1)) = (δ ^ (d * (d + 1)))⁻¹ := by
    rw [neg_div, Real.rpow_neg hδ.le, inv_pow, hrpos]
  constructor
  · have hstep : (δ ^ (-(d : ℝ) / ((d : ℝ) - 1)) * ‖b 0‖) ^ ((d + 1) * (d - 1)) ≤
        (ZLattice.latticeDet (Submodule.span ℤ (Set.range b)) ^ (((d + 1 : ℕ) : ℝ)⁻¹)) ^
          ((d + 1) * (d - 1)) := by
      rw [hdet_simp, mul_pow, hrneg, inv_mul_le_iff₀ (pow_pos hδ _)]
      exact hlow_pow
    exact (pow_le_pow_iff_left₀ (mul_nonneg (Real.rpow_nonneg hδ.le _) (norm_nonneg _))
      (Real.rpow_nonneg hdet_nn _) hm_pos.ne').1 hstep
  · have hstep : (ZLattice.latticeDet (Submodule.span ℤ (Set.range b)) ^ (((d + 1 : ℕ) : ℝ)⁻¹)) ^
          ((d + 1) * (d - 1)) ≤
        (δ ^ ((d : ℝ) / ((d : ℝ) - 1)) *
          ‖gramSchmidt ℝ b ⟨d, Nat.lt_succ_self d⟩‖) ^ ((d + 1) * (d - 1)) := by
      rw [hdet_simp, mul_pow, hrpos]
      exact hupp_pow
    exact (pow_le_pow_iff_left₀ (Real.rpow_nonneg hdet_nn _)
      (mul_nonneg (Real.rpow_nonneg hδ.le _) (norm_nonneg _)) hm_pos.ne').1 hstep

/-- Every nonempty linearly independent span lattice attains its minimum at a nonzero vector. -/
theorem exists_shortest_vector_span {n : ℕ} {b : Fin n → E}
    (hli : LinearIndependent ℝ b) (hn0 : 0 < n) :
    ∃ u ∈ Submodule.span ℤ (Set.range b),
      u ≠ 0 ∧ ‖u‖ = ZLattice.minimum (Submodule.span ℤ (Set.range b)) := by
  let Λ := Submodule.span ℤ (Set.range b)
  let V := Submodule.span ℝ (Λ : Set E)
  have hV : V = Submodule.span ℝ (Set.range b) := Submodule.span_span_of_tower ℤ ℝ (Set.range b)
  have : FiniteDimensional ℝ V := hV ▸ FiniteDimensional.span_of_finite ℝ (Set.finite_range b)
  let ΛR := ZLattice.restrictToSpan Λ
  have : DiscreteTopology Λ := ZLattice.discreteTopology_span_int hli
  have : DiscreteTopology ΛR := ZLattice.discreteTopology_restrictToSpan Λ
  have : IsZLattice ℝ ΛR := ZLattice.isZLattice_restrictToSpan Λ
  have : Nontrivial V := ⟨⟨⟨b ⟨0, hn0⟩,
      Submodule.subset_span (Submodule.subset_span ⟨⟨0, hn0⟩, rfl⟩)⟩,
    0, by simp [hli.ne_zero]⟩⟩
  have hΛne : ΛR ≠ ⊥ := ZLattice.ne_bot ΛR
  obtain ⟨uR, huR_mem, huR0, huR_norm⟩ := ZLattice.exists_norm_eq_minimum hΛne
  have hΛne' : Λ ≠ ⊥ := fun h0 => hli.ne_zero ⟨0, hn0⟩ <|
    (Submodule.mem_bot ℤ).1 (h0 ▸ Submodule.subset_span ⟨⟨0, hn0⟩, rfl⟩)
  have hmin_eq : ZLattice.minimum ΛR = ZLattice.minimum Λ := by
    refine le_antisymm ((ZLattice.le_minimum_iff hΛne').2 fun x hx hx0 => ?_)
      ((ZLattice.le_minimum_iff hΛne).2 fun x hx hx0 => ?_)
    · have hne : (⟨x, Submodule.subset_span hx⟩ : V) ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
      exact ZLattice.minimum_le_norm (L := ΛR) hx hne
    · exact ZLattice.minimum_le_norm (L := Λ) hx (fun h => hx0 (Subtype.ext h))
  exact ⟨uR, huR_mem, fun h => huR0 (Subtype.ext h), by simpa [hmin_eq] using huR_norm⟩

/-- Any vector in `span ℤ (range b)` outside `span ℤ B_{[0..d)}` projects nonzero onto
`(projSubspace b d)ᗮ`. -/
theorem projVec_ne_zero_of_not_mem_prefix {n d : ℕ} {b : Fin n → E}
    (hli : LinearIndependent ℝ b) (hdn : d < n) {u : E}
    (hu_mem : u ∈ Submodule.span ℤ (Set.range b))
    (hu_not_mem : u ∉ Submodule.span ℤ (Set.range (projBlock b 0 d (by omega)))) :
    projVec b d u ≠ 0 := by
  intro h0
  have hu_in_V : u ∈ projSubspace b d := (projVec_eq_zero_iff b d u).1 h0
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hu_mem
  have hV_eq : projSubspace b d = Submodule.span ℝ (Set.range (b ∘ Fin.castLE hdn.le)) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨i, hi, rfl⟩
      exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    · rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span ⟨⟨j, Nat.lt_of_lt_of_le j.isLt hdn.le⟩, j.isLt, rfl⟩
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hV_eq ▸ hu_in_V)
  let r' : Fin n → ℝ := fun i => if hi : (i : ℕ) < d then r ⟨i, hi⟩ else 0
  have hr' : ∑ i : Fin n, r' i • b i = u := by
    rw [← hr]
    calc ∑ i : Fin n, r' i • b i
        = ∑ i ∈ Finset.univ.image (Fin.castLE hdn.le), r' i • b i := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
          have hnot : ¬ (i : ℕ) < d := fun hid =>
            hi (Finset.mem_image.2 ⟨⟨i, hid⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          simp [r', hnot]
      _ = ∑ j : Fin d, r' (Fin.castLE hdn.le j) • b (Fin.castLE hdn.le j) :=
          Finset.sum_image fun _ _ _ _ h => Fin.castLE_injective hdn.le h
      _ = ∑ j : Fin d, r j • (b ∘ Fin.castLE hdn.le) j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [r', j.isLt]
  have hdiff : ∑ i : Fin n, ((c i : ℝ) - r' i) • b i = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, Int.cast_smul_eq_zsmul ℝ, hc, hr', sub_self]
  have hcoeff := Fintype.linearIndependent_iff.1 hli _ hdiff
  apply hu_not_mem
  rw [projBlock_zero b (by omega), ← hc]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hid : (i : ℕ) < d
  · exact Submodule.smul_mem _ (c i) (Submodule.subset_span ⟨⟨i, hid⟩, rfl⟩)
  · have hc0 : c i = 0 := by
      have hi := sub_eq_zero.1 (hcoeff i)
      simp only [r', hid, ↓reduceDIte] at hi
      exact Int.cast_eq_zero.1 hi
    rw [hc0, zero_smul]
    exact Submodule.zero_mem _

/-- Orthogonal projection along `B_{[0..d)}` maps `span ℤ B` into `span ℤ B_{[d..n)}`. -/
theorem projVec_mem_span_tail {n d : ℕ} {b : Fin n → E} (hdn : d ≤ n) {u : E}
    (hu_mem : u ∈ Submodule.span ℤ (Set.range b)) :
    projVec b d u ∈ Submodule.span ℤ (Set.range (projBlock b d (n - d) (by omega))) := by
  have : FiniteDimensional ℝ (projSubspace b d) := finiteDimensional_projSubspace b d
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hu_mem
  have hlin : projVec b d (∑ i : Fin n, c i • b i) = ∑ i : Fin n, c i • projVec b d (b i) := by
    dsimp only [projVec]
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [← Int.cast_smul_eq_zsmul ℝ, map_smul, smul_sub]
  rw [hlin]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hid : (i : ℕ) < d
  · have hzero : projVec b d (b i) = 0 :=
      (projVec_eq_zero_iff b d (b i)).2 (Submodule.subset_span ⟨i, hid, rfl⟩)
    rw [hzero, smul_zero]
    exact Submodule.zero_mem _
  · let t : Fin (n - d) := ⟨i - d, by omega⟩
    have hti : (⟨d + t, by omega⟩ : Fin n) = i := Fin.ext (by dsimp [t]; omega)
    exact Submodule.smul_mem _ (c i)
      (Submodule.subset_span ⟨t, by simp [projBlock, hti]⟩)

/-- **Lemma 2.2(1) (The gluing lemma, SVP)** of `[AggarwalLiNguyenStephensDavidowitz2019]`
(§2.3, p. 9): if `b : Fin n → E` is `ℝ`-linearly independent, `0 < d < n`, `B_{[d..n)}` is
`β`-SVP-reduced, `‖b 0‖ ≤ α · ‖b*_d‖`, and `λ₁(B) < λ₁(B_{[0..d)})`, then `b` is
`(α · β)`-SVP-reduced. -/
theorem gluing_svp {n d : ℕ} {b : Fin n → E} (hli : LinearIndependent ℝ b)
    (hd0 : 0 < d) (hdn : d < n) {α β : ℝ}
    (hbeta : IsSVPReduced β (projBlock b d (n - d) (by omega)))
    (hgap : ‖b ⟨0, lt_trans hd0 hdn⟩‖ ≤ α * ‖gramSchmidt ℝ b ⟨d, hdn⟩‖)
    (hlt : ZLattice.minimum (Submodule.span ℤ (Set.range b)) <
      ZLattice.minimum (Submodule.span ℤ (Set.range (projBlock b 0 d (by omega))))) :
    IsSVPReduced (α * β) b := by
  have hn0 : 0 < n := lt_trans hd0 hdn
  have hβ_pos : 0 < β :=
    lt_of_lt_of_le zero_lt_one (hbeta.one_le (linearIndependent_projBlock hli _))
  obtain ⟨u, hu_mem, hu0, hu_min⟩ := exists_shortest_vector_span hli hn0
  have hu_not_mem : u ∉ Submodule.span ℤ (Set.range (projBlock b 0 d (by omega))) := fun hm =>
    hlt.not_ge (hu_min ▸ ZLattice.minimum_le_norm hm hu0)
  have hπu0 : projVec b d u ≠ 0 := projVec_ne_zero_of_not_mem_prefix hli hdn hu_mem hu_not_mem
  have hπu_mem := projVec_mem_span_tail hdn.le hu_mem
  obtain ⟨hnd, hβ_le⟩ := hbeta
  have hgs_eq : projBlock b d (n - d) (by omega) ⟨0, hnd⟩ = gramSchmidt ℝ b ⟨d, hdn⟩ := by
    rw [← gramSchmidt_mk_zero (projBlock b d (n - d) (by omega)) hnd, gramSchmidt_projBlock]
    simp
  rw [hgs_eq] at hβ_le
  have hmin_le :
      ZLattice.minimum (Submodule.span ℤ (Set.range (projBlock b d (n - d) (by omega)))) ≤
      ‖projVec b d u‖ := ZLattice.minimum_le_norm hπu_mem hπu0
  have hgs_le : ‖gramSchmidt ℝ b ⟨d, hdn⟩‖ ≤ β * ‖u‖ :=
    hβ_le.trans (mul_le_mul_of_nonneg_left (hmin_le.trans (norm_projVec_le b d u)) hβ_pos.le)
  have hα0 : 0 ≤ α := by
    have hpos : 0 < ‖gramSchmidt ℝ b ⟨d, hdn⟩‖ := norm_pos_iff.2 (gramSchmidt_ne_zero _ hli)
    have hb0_pos : 0 < ‖b ⟨0, hn0⟩‖ := norm_pos_iff.2 (hli.ne_zero _)
    by_contra! hlt0
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hlt0.le hpos.le]
  refine ⟨hn0, ?_⟩
  calc ‖b ⟨0, hn0⟩‖ ≤ α * ‖gramSchmidt ℝ b ⟨d, hdn⟩‖ := hgap
    _ ≤ α * (β * ‖u‖) := mul_le_mul_of_nonneg_left hgs_le hα0
    _ = (α * β) * ZLattice.minimum (Submodule.span ℤ (Set.range b)) := by rw [hu_min, mul_assoc]

/-- Splitting a full lattice determinant into a prefix block and its complementary suffix block. -/
theorem latticeDet_span_eq_projBlock_add_tail {n d : ℕ} {b : Fin n → E}
    (hli : LinearIndependent ℝ b) (hdn : d ≤ n) :
    ZLattice.latticeDet (Submodule.span ℤ (Set.range b)) =
      ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b 0 d (by omega)))) *
        ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b d (n - d) (by omega)))) := by
  have hb_eq : ZLattice.latticeDet (Submodule.span ℤ (Set.range b)) =
      ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b 0 n (by omega)))) := by
    rw [projBlock_zero_self]
  have hsplit : ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b 0 n (by omega)))) =
      ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b 0 (d + (n - d)) (by omega)))) :=
    latticeDet_span_projBlock_congr b rfl (Nat.add_sub_of_le hdn).symm (by omega) (by omega)
  have hadd := latticeDet_span_projBlock_add hli (a := 0) (l₁ := d) (l₂ := n - d) (by omega)
  have hR : ZLattice.latticeDet
        (Submodule.span ℤ (Set.range (projBlock b (0 + d) (n - d) (by omega)))) =
      ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b d (n - d) (by omega)))) :=
    latticeDet_span_projBlock_congr b (zero_add d) rfl (by omega) (by omega)
  rw [hb_eq, hsplit, hadd, hR]

/-- Power form of `IsHSVPReduced`: `‖x‖^l ≤ δ^l · det(B)` when `b 0 = x`. -/
theorem isHSVPReduced_pow_le {δ : ℝ} {l : ℕ} (hl : 0 < l) {b : Fin l → E}
    (hb : IsHSVPReduced δ b) (x : E) (hx : b ⟨0, hl⟩ = x) :
    ‖x‖ ^ l ≤ δ ^ l * ZLattice.latticeDet (Submodule.span ℤ (Set.range b)) := by
  obtain ⟨_, hle⟩ := hb
  rw [hx] at hle
  have hp := pow_le_pow_left₀ (norm_nonneg _) hle l
  rwa [mul_pow, rpow_inv_pow_cancel (ZLattice.latticeDet_nonneg _) hl] at hp

private theorem gluing_hsvp_pow {n d : ℕ} {b : Fin n → E} (hli : LinearIndependent ℝ b)
    (hd0 : 0 < d) (hdn : d < n) {η : ℝ} (hη : 0 ≤ η)
    (hp1 : IsHSVPReduced (η ^ ((d : ℝ) - 1)) (projBlock b 0 d (by omega)))
    (hp2 : IsHSVPReduced (η ^ (((n - d : ℕ) : ℝ) - 1)) (projBlock b d (n - d) (by omega)))
    (hgap : ‖b ⟨0, lt_trans hd0 hdn⟩‖ ≤ η ^ (2 * d) * ‖gramSchmidt ℝ b ⟨d, hdn⟩‖) :
    ‖b ⟨0, lt_trans hd0 hdn⟩‖ ^ n ≤
      (η ^ ((n : ℝ) - 1)) ^ n * ZLattice.latticeDet (Submodule.span ℤ (Set.range b)) := by
  have hn0 : 0 < n := lt_trans hd0 hdn
  have hnd : 0 < n - d := Nat.sub_pos_of_lt hdn
  have h1_pow := isHSVPReduced_pow_le hd0 hp1 (b ⟨0, hn0⟩) (by simp [projBlock, projVec_zero])
  have hgs_eq : projBlock b d (n - d) (by omega) ⟨0, hnd⟩ = gramSchmidt ℝ b ⟨d, hdn⟩ := by
    rw [← gramSchmidt_mk_zero (projBlock b d (n - d) (by omega)) hnd, gramSchmidt_projBlock]
    simp
  have h2_pow := isHSVPReduced_pow_le hnd hp2 _ hgs_eq
  have hη_pos : 0 < η := by
    by_contra! hle0
    have hη0 : η = 0 := le_antisymm hle0 hη
    have h0 : ‖b ⟨0, hn0⟩‖ = 0 := by
      have : η ^ (2 * d) = 0 := by rw [hη0]; exact zero_pow (by omega)
      rw [this, zero_mul] at hgap
      exact le_antisymm hgap (norm_nonneg _)
    exact hli.ne_zero ⟨0, hn0⟩ (norm_eq_zero.1 h0)
  have hdet_mul := latticeDet_span_eq_projBlock_add_tail hli hdn.le
  have hpow_split : ‖b ⟨0, hn0⟩‖ ^ (n - d) * ‖b ⟨0, hn0⟩‖ ^ d = ‖b ⟨0, hn0⟩‖ ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hdn.le]
  have hcoeff_eq : (η ^ (2 * d)) ^ (n - d) * (η ^ (((n - d : ℕ) : ℝ) - 1)) ^ (n - d) *
      (η ^ ((d : ℝ) - 1)) ^ d = (η ^ ((n : ℝ) - 1)) ^ n := by
    rw [← pow_mul, ← Real.rpow_natCast η (2 * d * (n - d)),
      ← Real.rpow_natCast (η ^ (((n - d : ℕ) : ℝ) - 1)) (n - d),
      ← Real.rpow_natCast (η ^ ((d : ℝ) - 1)) d,
      ← Real.rpow_natCast (η ^ ((n : ℝ) - 1)) n,
      ← Real.rpow_mul hη_pos.le, ← Real.rpow_mul hη_pos.le, ← Real.rpow_mul hη_pos.le,
      ← Real.rpow_add hη_pos, ← Real.rpow_add hη_pos]
    congr 1
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hdn.le]
    ring
  calc ‖b ⟨0, hn0⟩‖ ^ n
      = ‖b ⟨0, hn0⟩‖ ^ (n - d) * ‖b ⟨0, hn0⟩‖ ^ d := hpow_split.symm
    _ ≤ (η ^ (2 * d) * ‖gramSchmidt ℝ b ⟨d, hdn⟩‖) ^ (n - d) *
          ((η ^ ((d : ℝ) - 1)) ^ d *
            ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b 0 d (by omega))))) := by
        gcongr
    _ ≤ (η ^ (2 * d)) ^ (n - d) *
          ((η ^ (((n - d : ℕ) : ℝ) - 1)) ^ (n - d) *
            ZLattice.latticeDet
              (Submodule.span ℤ (Set.range (projBlock b d (n - d) (by omega))))) *
          ((η ^ ((d : ℝ) - 1)) ^ d *
            ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b 0 d (by omega))))) := by
        rw [mul_pow]
        gcongr
        exact mul_nonneg (pow_nonneg (Real.rpow_nonneg hη _) _) (ZLattice.latticeDet_nonneg _)
    _ = ((η ^ (2 * d)) ^ (n - d) * (η ^ (((n - d : ℕ) : ℝ) - 1)) ^ (n - d) *
          (η ^ ((d : ℝ) - 1)) ^ d) *
          (ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b 0 d (by omega)))) *
            ZLattice.latticeDet
              (Submodule.span ℤ (Set.range (projBlock b d (n - d) (by omega))))) := by ring
    _ = (η ^ ((n : ℝ) - 1)) ^ n * ZLattice.latticeDet (Submodule.span ℤ (Set.range b)) := by
        rw [hcoeff_eq, hdet_mul]

/-- **Lemma 2.2(2) (The gluing lemma, HSVP)** of `[AggarwalLiNguyenStephensDavidowitz2019]`
(§2.3, p. 9): if `b : Fin n → E` is `ℝ`-linearly independent, `0 < d < n`, `0 ≤ η`,
`B_{[0..d)}` is `η^(d-1)`-HSVP-reduced, `B_{[d..n)}` is `η^(n-d-1)`-HSVP-reduced, and
`‖b 0‖ ≤ η^(2d) · ‖b*_d‖`, then `b` is `η^(n-1)`-HSVP-reduced. -/
theorem gluing_hsvp {n d : ℕ} {b : Fin n → E} (hli : LinearIndependent ℝ b)
    (hd0 : 0 < d) (hdn : d < n) {η : ℝ} (hη : 0 ≤ η)
    (hp1 : IsHSVPReduced (η ^ ((d : ℝ) - 1)) (projBlock b 0 d (by omega)))
    (hp2 : IsHSVPReduced (η ^ (((n - d : ℕ) : ℝ) - 1)) (projBlock b d (n - d) (by omega)))
    (hgap : ‖b ⟨0, lt_trans hd0 hdn⟩‖ ≤ η ^ (2 * d) * ‖gramSchmidt ℝ b ⟨d, hdn⟩‖) :
    IsHSVPReduced (η ^ ((n : ℝ) - 1)) b := by
  have hn0 : 0 < n := lt_trans hd0 hdn
  have hpow_n := gluing_hsvp_pow hli hd0 hdn hη hp1 hp2 hgap
  have hdet_nn : 0 ≤ ZLattice.latticeDet (Submodule.span ℤ (Set.range b)) :=
    ZLattice.latticeDet_nonneg _
  have hrpow : (‖b ⟨0, hn0⟩‖ ^ n) ^ ((n : ℝ)⁻¹) ≤
      ((η ^ ((n : ℝ) - 1)) ^ n * ZLattice.latticeDet (Submodule.span ℤ (Set.range b))) ^
        ((n : ℝ)⁻¹) :=
    Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) _) hpow_n (inv_nonneg.2 (Nat.cast_nonneg n))
  rw [← Real.rpow_natCast ‖_‖, ← Real.rpow_mul (norm_nonneg _),
    mul_inv_cancel₀ (by exact_mod_cast hn0.ne'), Real.rpow_one,
    Real.mul_rpow (pow_nonneg (Real.rpow_nonneg hη _) _) hdet_nn,
    ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (Real.rpow_nonneg hη _),
    mul_inv_cancel₀ (by exact_mod_cast hn0.ne'), Real.rpow_one] at hrpow
  exact ⟨hn0, hrpow⟩

end LocalConditions

end Cslib.Algorithms.LatticeReduction
