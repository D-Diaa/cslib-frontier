/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Lattice.TensorProduct
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import CslibFrontier.Foundations.Analysis.InnerProductSpace.GramSchmidtOrtho -- shake: keep
import CslibFrontier.Foundations.Analysis.Lattice.BostLowRank
import CslibFrontier.Foundations.Analysis.Lattice.SublatticeDet
import CslibFrontier.Foundations.Analysis.Lattice.TensorProductRankTwo
import Mathlib.Analysis.Matrix.PosDef

/-!
# Low-rank sublattices of tensor products (de Shalit–Parzanchevski Theorem 0.1)

This module proves de Shalit and Parzanchevski's low-rank sublattice bound
([deShalitParzanchevski2012], `arXiv:1211.3454v1`, Theorem 0.1 eq. (0.3), p. 1) and its
corank-`≤ 3` duality corollary (§1.5 eq. (1.32), pp. 6–7) for discrete Euclidean lattices
`L₁, L₂` of arbitrary finite ranks, together with the general non-semistable `minNormalizedDet`
extensions:

1. **Hadamard Gram identity (Lemma 1.3):** for any two symmetric `3 × 3` matrices `G, H` over a
   commutative ring, `Cslib.ForMathlib.ZLattice.two_mul_det_hadamard_fin_three` establishes the
   18-term relation ([deShalitParzanchevski2012] §1.4 eq. (1.21), pp. 4–5).
2. **Rank-`≤ 3` sublattice theorem:**
   `Cslib.ForMathlib.ZLattice.normalizedDet_tensorLattice_sublattice_le_of_finrank_le_three` proves
   `nd_min L₁ * nd_min L₂ ≤ nd S` for every nonzero sublattice `S ≤ tensorLattice L₁ L₂` of
   `ℤ`-rank at most `3`, combining rank `1` (`TensorProduct.lean`), rank `2`
   (`TensorProductRankTwo.lean`), and rank `3` (basis reduction, Proposition 1.1 via `evalRank`,
   and the three decomposable Gram cases of §1.4).
   `Cslib.ForMathlib.ZLattice.normalizedDet_tensorLattice_le_of_finrank_le_three` specializes to
   semistable factors (`nd_min Lᵢ = nd Lᵢ`), matching [deShalitParzanchevski2012] Theorem 0.1
   eq. (0.3) (`μ(S) ≤ μ(L₁ ⊗ L₂)` in multiplicative coordinates `nd L = exp (-μ(L))`).
3. **Corank-`≤ 3` duality theorem:**
   `Cslib.ForMathlib.ZLattice.normalizedDet_tensorLattice_le_of_corank_le_three` and its general
   arbitrary-lattice extension
   `Cslib.ForMathlib.ZLattice.normalizedDet_tensorLattice_sublattice_le_of_corank_le_three` prove
   the symmetric lower bound for every nonzero sublattice `S ≤ tensorLattice L₁ L₂` of corank
   `rk(L₁ ⊗ L₂) - rk S ≤ 3` (including all saturated torsion-free-quotient sublattices of
   corank `≤ 3`, [deShalitParzanchevski2012] §1.5 eq. (1.32), pp. 6–7).

## Main results

* `Cslib.ForMathlib.ZLattice.two_mul_det_hadamard_fin_three`: Lemma 1.3 (18-term `3 × 3`
  symmetric Hadamard Gram determinant relation).
* `Cslib.ForMathlib.ZLattice.normalizedDet_tensorLattice_sublattice_le_of_finrank_le_three` and
  `Cslib.ForMathlib.ZLattice.normalizedDet_tensorLattice_le_of_finrank_le_three`: rank-`≤ 3`
  tensor sublattice lower bounds ([deShalitParzanchevski2012] Theorem 0.1).
* `Cslib.ForMathlib.ZLattice.normalizedDet_tensorLattice_sublattice_le_of_corank_le_three` and
  `Cslib.ForMathlib.ZLattice.normalizedDet_tensorLattice_le_of_corank_le_three`: corank-`≤ 3`
  duality lower bounds ([deShalitParzanchevski2012] §1.5 eq. (1.32)).

## References

* E. de Shalit and O. Parzanchevski, *On tensor products of semistable lattices*
  [deShalitParzanchevski2012], author preprint `arXiv:1211.3454v1`: §0 Theorem 0.1 eq. (0.3)
  (p. 1), §1.2 Proposition 1.1 eq. (1.8) (p. 3), §1.3 (pp. 3–4), §1.4 Lemma 1.3 eqs. (1.16)–(1.29)
  (pp. 4–6), and §1.5 eqs. (1.30)–(1.32) (pp. 6–7).
-/

public section

noncomputable section

open Module InnerProductSpace TensorProduct
open scoped BigOperators Matrix Pointwise RealInnerProductSpace

open ZLattice

namespace Cslib.ForMathlib.ZLattice

/-! ### 1. Symmetric `3 × 3` Hadamard Gram identities (Lemma 1.3) -/

section HadamardFinThree

private theorem sum_erase_fin_three {R : Type*} [AddCommGroup R] (f : Fin 3 → Fin 3 → R) :
    ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, f i j =
      f 0 1 + f 0 2 + f 1 0 + f 1 2 + f 2 0 + f 2 1 := by
  have h : ∀ i : Fin 3, ∑ j ∈ Finset.univ.erase i, f i j = (∑ j : Fin 3, f i j) - f i i :=
    fun i => Finset.sum_erase_eq_sub (Finset.mem_univ i)
  simp only [h, Fin.sum_univ_three]
  abel

private lemma succAbove_fin3_vals :
    ((0 : Fin 3).succAbove 0 = 1 ∧ (0 : Fin 3).succAbove 1 = 2) ∧
      ((1 : Fin 3).succAbove 0 = 0 ∧ (1 : Fin 3).succAbove 1 = 2) ∧
      ((2 : Fin 3).succAbove 0 = 0 ∧ (2 : Fin 3).succAbove 1 = 1) := by
  decide

private theorem minor2_fin3_vals {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) :
    (A.submatrix (0 : Fin 3).succAbove (0 : Fin 3).succAbove).det =
        A 1 1 * A 2 2 - A 1 2 * A 2 1 ∧
      (A.submatrix (1 : Fin 3).succAbove (1 : Fin 3).succAbove).det =
        A 0 0 * A 2 2 - A 0 2 * A 2 0 ∧
      (A.submatrix (2 : Fin 3).succAbove (2 : Fin 3).succAbove).det =
        A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
  simp only [Matrix.det_fin_two, Matrix.submatrix_apply, succAbove_fin3_vals, and_self]

/-- Explicit 18-term relation for the Hadamard product `G ⊙ H` of two symmetric `3 × 3` matrices
over a commutative ring ([deShalitParzanchevski2012] §1.4 Lemma 1.3, eq. (1.21),
`arXiv:1211.3454v1`, pp. 4–5, cleared of the factor `1 / 2`). -/
theorem two_mul_det_hadamard_fin_three {R : Type*} [CommRing R]
    {G H : Matrix (Fin 3) (Fin 3) R} (hG : G.IsSymm) (hH : H.IsSymm) :
    2 * (G ⊙ H).det =
      2 * (∏ i, G i i) * H.det + 2 * G.det * (∏ i, H i i)
        - ∑ i : Fin 3, G i i * (G.submatrix i.succAbove i.succAbove).det *
            (H i i * (H.submatrix i.succAbove i.succAbove).det)
        + ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
            G i i * (G.submatrix i.succAbove i.succAbove).det *
              (H j j * (H.submatrix j.succAbove j.succAbove).det)
        - (∑ i : Fin 3, G i i * (G.submatrix i.succAbove i.succAbove).det) * H.det
        - G.det * (∑ i : Fin 3, H i i * (H.submatrix i.succAbove i.succAbove).det)
        + G.det * H.det := by
  have hG10 : G 1 0 = G 0 1 := hG.apply 0 1
  have hG20 : G 2 0 = G 0 2 := hG.apply 0 2
  have hG21 : G 2 1 = G 1 2 := hG.apply 1 2
  have hH10 : H 1 0 = H 0 1 := hH.apply 0 1
  have hH20 : H 2 0 = H 0 2 := hH.apply 0 2
  have hH21 : H 2 1 = H 1 2 := hH.apply 1 2
  rw [sum_erase_fin_three]
  simp only [Fin.sum_univ_three, Fin.prod_univ_three, Matrix.det_fin_three,
    Matrix.hadamard_apply, minor2_fin3_vals, hG10, hG20, hG21, hH10, hH20, hH21]
  ring

private theorem coplanar_gram_minor_identity {R : Type*} [CommRing R]
    {G : Matrix (Fin 3) (Fin 3) R} (hG : G.IsSymm) :
    let m : Fin 3 → R := fun i => (G.submatrix i.succAbove i.succAbove).det
    let L : Fin 3 → R := fun i => G i i * m i
    4 * L 0 * L 1 - (L 0 + L 1 - L 2) ^ 2 =
      4 * m 0 * m 1 * m 2 +
        G.det * (4 * G 0 0 * G 1 1 * G 2 2 + G.det - 2 * (L 0 + L 1 + L 2)) := by
  have hG10 : G 1 0 = G 0 1 := hG.apply 0 1
  have hG20 : G 2 0 = G 0 2 := hG.apply 0 2
  have hG21 : G 2 1 = G 1 2 := hG.apply 1 2
  simp only [Matrix.det_fin_three, minor2_fin3_vals, hG10, hG20, hG21]
  ring

private theorem det_hadamard_of_det_zero_eq {R : Type*} [CommRing R]
    {G H : Matrix (Fin 3) (Fin 3) R} (hG : G.IsSymm) (hH : H.IsSymm)
    (hG0 : G.det = 0) (hH0 : H.det = 0) :
    let L : Fin 3 → R := fun i => G i i * (G.submatrix i.succAbove i.succAbove).det
    let M : Fin 3 → R := fun i => H i i * (H.submatrix i.succAbove i.succAbove).det
    2 * (G ⊙ H).det =
      (-L 0 + L 1 + L 2) * M 0 + (L 0 - L 1 + L 2) * M 1 + (L 0 + L 1 - L 2) * M 2 := by
  have h := two_mul_det_hadamard_fin_three hG hH
  rw [hG0, hH0, sum_erase_fin_three] at h
  simp only [Fin.sum_univ_three] at h
  linear_combination h

private theorem det_hadamard_coplanar_ge_two {G H : Matrix (Fin 3) (Fin 3) ℝ}
    (hG : G.IsSymm) (hH : H.IsSymm) (hG0 : G.det = 0) (hH0 : H.det = 0)
    (hGdiag : ∀ i : Fin 3, 1 ≤ G i i) (hHdiag : ∀ i : Fin 3, 1 ≤ H i i)
    (hmG : ∀ i : Fin 3, 1 ≤ (G.submatrix i.succAbove i.succAbove).det)
    (hmH : ∀ i : Fin 3, 1 ≤ (H.submatrix i.succAbove i.succAbove).det) :
    2 ≤ (G ⊙ H).det := by
  let mG : Fin 3 → ℝ := fun i => (G.submatrix i.succAbove i.succAbove).det
  let mH : Fin 3 → ℝ := fun i => (H.submatrix i.succAbove i.succAbove).det
  let L : Fin 3 → ℝ := fun i => G i i * mG i
  let M : Fin 3 → ℝ := fun i => H i i * mH i
  have hGH := det_hadamard_of_det_zero_eq hG hH hG0 hH0
  have hcG := coplanar_gram_minor_identity hG
  have hcH := coplanar_gram_minor_identity hH
  rw [hG0] at hcG
  rw [hH0] at hcH
  have hkey : 4 * L 1 * M 1 * (G ⊙ H).det =
      (M 1 * (L 0 + L 1 - L 2) - L 1 * (M 0 + M 1 - M 2)) ^ 2 +
        4 * M 1 ^ 2 * (mG 0 * mG 1 * mG 2) + 4 * L 1 ^ 2 * (mH 0 * mH 1 * mH 2) := by
    linear_combination (2 * L 1 * M 1) * hGH + (M 1 ^ 2) * hcG + (L 1 ^ 2) * hcH
  have hmG1 : 0 ≤ mG 1 := by linarith [hmG 1]
  have hmH1 : 0 ≤ mH 1 := by linarith [hmH 1]
  have hmG02 : 1 ≤ mG 0 * mG 2 := one_le_mul_of_one_le_of_one_le (hmG 0) (hmG 2)
  have hmH02 : 1 ≤ mH 0 * mH 2 := one_le_mul_of_one_le_of_one_le (hmH 0) (hmH 2)
  have hterm1 : 4 * (H 1 1 ^ 2 * mH 1 ^ 2 * mG 1) ≤ 4 * M 1 ^ 2 * (mG 0 * mG 1 * mG 2) := by
    have hmul := mul_le_mul_of_nonneg_left hmG02 (by positivity : 0 ≤ H 1 1 ^ 2 * mH 1 ^ 2 * mG 1)
    dsimp only [M]
    nlinarith
  have hterm2 : 4 * (G 1 1 ^ 2 * mG 1 ^ 2 * mH 1) ≤ 4 * L 1 ^ 2 * (mH 0 * mH 1 * mH 2) := by
    have hmul := mul_le_mul_of_nonneg_left hmH02 (by positivity : 0 ≤ G 1 1 ^ 2 * mG 1 ^ 2 * mH 1)
    dsimp only [L]
    nlinarith
  have hprod_ge : 8 * L 1 * M 1 ≤
      4 * (H 1 1 ^ 2 * mH 1 ^ 2 * mG 1) + 4 * (G 1 1 ^ 2 * mG 1 ^ 2 * mH 1) := by
    have h1 : 0 ≤ mG 1 * mH 1 * ((H 1 1 ^ 2 * (mH 1 - 1) + G 1 1 ^ 2 * (mG 1 - 1)) +
        (H 1 1 - G 1 1) ^ 2) := by
      have hsubG : 0 ≤ mG 1 - 1 := sub_nonneg.mpr (hmG 1)
      have hsubH : 0 ≤ mH 1 - 1 := sub_nonneg.mpr (hmH 1)
      positivity
    dsimp only [L, M]
    linarith
  have hpos : 0 < 4 * L 1 * M 1 := by
    have hL1 : 1 ≤ L 1 := one_le_mul_of_one_le_of_one_le (hGdiag 1) (hmG 1)
    have hM1 : 1 ≤ M 1 := one_le_mul_of_one_le_of_one_le (hHdiag 1) (hmH 1)
    positivity
  have htot : 4 * L 1 * M 1 * 2 ≤ 4 * L 1 * M 1 * (G ⊙ H).det := by
    nlinarith [sq_nonneg (M 1 * (L 0 + L 1 - L 2) - L 1 * (M 0 + M 1 - M 2))]
  exact le_of_mul_le_mul_left htot hpos

end HadamardFinThree

/-! ### 2. Rank-3 basis reduction -/

section RankThreeReduction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem linearIndependent_pair_of_not_smul {u₀ u₁ : E}
    (hu₀ : u₀ ≠ 0) (hno : ∀ r : ℝ, u₁ ≠ r • u₀) : LinearIndependent ℝ ![u₀, u₁] := by
  refine LinearIndependent.pair_iff.mpr fun a b hab => ?_
  by_cases hb : b = 0
  · simp only [hb, zero_smul, add_zero, smul_eq_zero] at hab
    exact ⟨hab.resolve_right hu₀, hb⟩
  · exfalso
    apply hno (-a / b)
    have h1 : b • u₁ = (-a) • u₀ := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hab
    calc u₁ = b⁻¹ • (b • u₁) := (inv_smul_smul₀ hb _).symm
      _ = b⁻¹ • ((-a) • u₀) := by rw [h1]
      _ = (-a / b) • u₀ := by rw [smul_smul]; ring_nf

private theorem exists_second_minimum_not_mem_line {S : Submodule ℤ E} [DiscreteTopology S]
    (hS : finrank ℤ S = 3) {α : E} (hαS : α ∈ S) (hα0 : α ≠ 0) (hαmin : ‖α‖ = minimum S) :
    ∃ β ∈ S, β ∉ (ℝ ∙ α) ∧ ‖α‖ ≤ ‖β‖ ∧ LinearIndependent ℝ ![α, β] ∧
      2 * |⟪α, β⟫_ℝ| ≤ ‖α‖ ^ 2 ∧ ∀ v ∈ S, v ∉ (ℝ ∙ α) → ‖β‖ ≤ ‖v‖ := by
  have hne : ∃ w₀ ∈ S, w₀ ∉ (ℝ ∙ α) := by
    by_contra! hall
    have hrk : finrank ℝ (Submodule.span ℝ (S : Set E)) ≤ finrank ℝ (ℝ ∙ α) :=
      Submodule.finrank_mono (Submodule.span_le.mpr hall)
    have h1 : finrank ℝ (ℝ ∙ α) ≤ 1 := (finrank_span_singleton hα0).le
    rw [← finrank_eq_finrank_span S, hS] at hrk
    omega
  obtain ⟨w₀, hw₀S, hw₀_not⟩ := hne
  let T : Set E := {v : E | v ∈ S ∧ v ∉ (ℝ ∙ α) ∧ ‖v‖ ≤ ‖w₀‖}
  have hT_fin : T.Finite :=
    (Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      (Metric.isBounded_closedBall (x := (0 : E)) (r := ‖w₀‖))
      S.toAddSubgroup.isClosed_of_discreteTopology).subset fun _ hv =>
      ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hv.2.2, hv.1⟩
  obtain ⟨β, ⟨hβS, hβ_not, _⟩, hβ_min⟩ := Set.exists_min_image T norm hT_fin
    ⟨w₀, hw₀S, hw₀_not, le_rfl⟩
  have hβ_le : ∀ v ∈ S, v ∉ (ℝ ∙ α) → ‖β‖ ≤ ‖v‖ := fun v hvS hv_not =>
    if hv_le : ‖v‖ ≤ ‖w₀‖ then hβ_min v ⟨hvS, hv_not, hv_le⟩
    else (hβ_min w₀ ⟨hw₀S, hw₀_not, le_rfl⟩).trans (le_of_not_ge hv_le)
  have hβ0 : β ≠ 0 := fun h => hβ_not (h ▸ Submodule.zero_mem _)
  have hli : LinearIndependent ℝ ![α, β] := linearIndependent_pair_of_not_smul hα0 fun r hr =>
    hβ_not (Submodule.mem_span_singleton.mpr ⟨r, hr.symm⟩)
  have hinner_bd : 2 * |⟪α, β⟫_ℝ| ≤ ‖α‖ ^ 2 := by
    have hstep (m : ℤ) : ‖β‖ ^ 2 ≤ ‖β - m • α‖ ^ 2 := by
      have hm_not : β - m • α ∉ (ℝ ∙ α) := fun h => hβ_not <| by
        have ha : m • α ∈ (ℝ ∙ α) := by
          rw [← Int.cast_smul_eq_zsmul ℝ]
          exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self α)
        simpa using (ℝ ∙ α).add_mem h ha
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
        (hβ_le _ (S.sub_mem hβS (S.smul_mem m hαS)) hm_not)
    have hpos1 := hstep 1
    have hneg1 := hstep (-1)
    simp only [one_zsmul, neg_one_zsmul, sub_neg_eq_add, norm_sub_sq_real, norm_add_sq_real]
      at hpos1 hneg1
    have habs : |⟪α, β⟫_ℝ| ≤ ‖α‖ ^ 2 / 2 := by
      rw [real_inner_comm]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  exact ⟨β, hβS, hβ_not, hαmin ▸ minimum_le_norm hβS hβ0, hli, hinner_bd, hβ_le⟩

private theorem sq_sub_round_le (r : ℝ) : (r - round r) ^ 2 ≤ (1 / 4 : ℝ) := by
  have h := (sq_le_sq₀ (abs_nonneg (r - round r)) (by norm_num)).mpr (abs_sub_round r)
  rw [sq_abs] at h
  linarith

omit [FiniteDimensional ℝ E] in
private theorem inf_span_pair_eq_of_reduced {S : Submodule ℤ E}
    {α β : E} (hαS : α ∈ S) (hβS : β ∈ S) (hα0 : α ≠ 0) (hβ0 : β ≠ 0)
    (hαmin : ‖α‖ = minimum S) (hαβ : ‖α‖ ≤ ‖β‖) (hli : LinearIndependent ℝ ![α, β])
    (hinner : 2 * |⟪α, β⟫_ℝ| ≤ ‖α‖ ^ 2) (hβmin : ∀ v ∈ S, v ∉ (ℝ ∙ α) → ‖β‖ ≤ ‖v‖) :
    S ⊓ (ℝ ∙ α ⊔ ℝ ∙ β).restrictScalars ℤ = Submodule.span ℤ {α, β} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr (Set.insert_subset
    ⟨hαS, Submodule.mem_sup_left (Submodule.mem_span_singleton_self α)⟩
    (Set.singleton_subset_iff.mpr
      ⟨hβS, Submodule.mem_sup_right (Submodule.mem_span_singleton_self β)⟩)))
  intro x ⟨hxS, hxR⟩
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hxR
  obtain ⟨r₁, rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨r₂, rfl⟩ := Submodule.mem_span_singleton.mp hv
  let m₁ : ℤ := round r₁
  let m₂ : ℤ := round r₂
  let s₁ : ℝ := r₁ - m₁
  let s₂ : ℝ := r₂ - m₂
  let y : E := (r₁ • α + r₂ • β) - (m₁ • α + m₂ • β)
  have hyS : y ∈ S := S.sub_mem hxS (S.add_mem (S.smul_mem m₁ hαS) (S.smul_mem m₂ hβS))
  have hy_eq : y = s₁ • α + s₂ • β := by
    simp only [y, s₁, s₂, ← Int.cast_smul_eq_zsmul ℝ]
    module
  by_cases hs₂ : s₂ = 0
  · have hy_mem : y ∈ S ⊓ (ℝ ∙ α).restrictScalars ℤ := ⟨hyS, by
      rw [hy_eq, hs₂, zero_smul, add_zero]
      exact Submodule.smul_mem _ s₁ (Submodule.mem_span_singleton_self α)⟩
    rw [inf_span_singleton_eq_of_minimum S hαS hα0 hαmin, Submodule.mem_span_singleton] at hy_mem
    obtain ⟨k, hk⟩ := hy_mem
    have hx_eq : r₁ • α + r₂ • β = (m₁ + k) • α + m₂ • β := by
      simp only [y] at hk
      rw [sub_eq_iff_eq_add.mp hk.symm, add_zsmul]
      abel
    rw [hx_eq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert α _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem α rfl)))
  · exfalso
    have hy_not : y ∉ (ℝ ∙ α) := fun h => by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
      have hzero : (s₁ - c) • α + s₂ • β = 0 := by
        rw [sub_smul, hc, hy_eq]
        abel
      exact hs₂ (LinearIndependent.pair_iff.mp hli (s₁ - c) s₂ hzero).2
    have hy_ge : ‖β‖ ^ 2 ≤ ‖y‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hβmin y hyS hy_not)
    have hs₁_sq : s₁ ^ 2 ≤ (1 / 4 : ℝ) := sq_sub_round_le r₁
    have hs₂_sq : s₂ ^ 2 ≤ (1 / 4 : ℝ) := sq_sub_round_le r₂
    have hαβ_sq : ‖α‖ ^ 2 ≤ ‖β‖ ^ 2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hαβ
    have hcross : 2 * s₁ * s₂ * ⟪α, β⟫_ℝ ≤ ‖α‖ ^ 2 / 4 := by
      have h1 : |2 * s₁ * s₂ * ⟪α, β⟫_ℝ| = |s₁| * |s₂| * (2 * |⟪α, β⟫_ℝ|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        ring
      have h2 := mul_le_mul (mul_le_mul (abs_sub_round r₁) (abs_sub_round r₂) (abs_nonneg _)
        (by norm_num)) hinner (by positivity) (by norm_num)
      linarith [(le_abs_self (2 * s₁ * s₂ * ⟪α, β⟫_ℝ)).trans (h1 ▸ h2)]
    have hny : ‖y‖ ^ 2 = s₁ ^ 2 * ‖α‖ ^ 2 + 2 * s₁ * s₂ * ⟪α, β⟫_ℝ + s₂ ^ 2 * ‖β‖ ^ 2 := by
      rw [hy_eq, norm_add_sq_real]
      simp only [norm_smul, Real.norm_eq_abs, real_inner_smul_left, real_inner_smul_right,
        mul_pow, sq_abs]
      ring
    have hβ_pos : 0 < ‖β‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hβ0)
    nlinarith [sq_nonneg ‖α‖, sq_nonneg ‖β‖]

omit [FiniteDimensional ℝ E] in
private theorem round_inner_div_norm_sq_le {v u : E} (hv0 : v ≠ 0) :
    let m : ℤ := round (⟪u, v⟫_ℝ / ‖v‖ ^ 2)
    2 * |⟪u - m • v, v⟫_ℝ| ≤ ‖v‖ ^ 2 := by
  intro m
  have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0)
  have heq : ⟪u - m • v, v⟫_ℝ = ‖v‖ ^ 2 * (⟪u, v⟫_ℝ / ‖v‖ ^ 2 - (m : ℝ)) := by
    simp only [inner_sub_left, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    field_simp [hv2.ne']
  rw [heq, abs_mul, abs_of_pos hv2]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_sub_round _) hv2.le)
    (by norm_num)).trans_eq (by ring)

private noncomputable def basisShiftLastVec {S : Submodule ℤ E}
    (b₀ : Basis (Fin 3) ℤ S) (m₁ m₂ : ℤ) : Fin 3 → S :=
  ![b₀ 0, b₀ 1, b₀ 2 - m₂ • b₀ 1 - m₁ • b₀ 0]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem basisShiftLast_linearIndependent {S : Submodule ℤ E}
    (b₀ : Basis (Fin 3) ℤ S) (m₁ m₂ : ℤ) :
    LinearIndependent ℤ (basisShiftLastVec b₀ m₁ m₂) := by
  let u := basisShiftLastVec b₀ m₁ m₂
  have h0u : u 0 = b₀ 0 := rfl
  have h1u : u 1 = b₀ 1 := rfl
  have h2u : u 2 = b₀ 2 - m₂ • b₀ 1 - m₁ • b₀ 0 := rfl
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  refine Fintype.linearIndependent_iff.mpr fun c hc => ?_
  have hr (k : Fin 3) : b₀.repr (∑ i, c i • u i) k = 0 := by rw [hc, map_zero]; rfl
  have h2 : c 2 = 0 := by
    have h := hr 2
    rw [Fin.sum_univ_three, h0u, h1u, h2u] at h
    simpa only [map_add, map_sub, map_zsmul, FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Basis.repr_self, smul_eq_mul, mul_zero,
      mul_one, sub_zero, add_zero, zero_add, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne h02.symm, Finsupp.single_eq_of_ne h12.symm] using h
  have h1 : c 1 = 0 := by
    have h := hr 1
    rw [Fin.sum_univ_three, h0u, h1u, h2u, h2, zero_smul, add_zero] at h
    simpa only [map_add, map_zsmul, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, Basis.repr_self, smul_eq_mul, mul_zero, mul_one, zero_add,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne h01.symm] using h
  have h0 : c 0 = 0 := by
    have h := hr 0
    rw [Fin.sum_univ_three, h0u, h1u, h2u, h2, h1, zero_smul, zero_smul, add_zero, add_zero] at h
    simpa only [map_zsmul, FunLike.coe_smul, Pi.smul_apply, Basis.repr_self, smul_eq_mul,
      mul_one, Finsupp.single_eq_same] using h
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem basisShiftLast_span {S : Submodule ℤ E}
    (b₀ : Basis (Fin 3) ℤ S) (m₁ m₂ : ℤ) :
    ⊤ ≤ Submodule.span ℤ (Set.range (basisShiftLastVec b₀ m₁ m₂)) := fun x _ => by
  let u := basisShiftLastVec b₀ m₁ m₂
  have h0u : u 0 = b₀ 0 := rfl
  have h1u : u 1 = b₀ 1 := rfl
  have h2u : u 2 = b₀ 2 - m₂ • b₀ 1 - m₁ • b₀ 0 := rfl
  let c₀ := b₀.repr x 0 + m₁ * b₀.repr x 2
  let c₁ := b₀.repr x 1 + m₂ * b₀.repr x 2
  let c₂ := b₀.repr x 2
  have hx : x = c₀ • u 0 + c₁ • u 1 + c₂ • u 2 := by
    have hsum := (b₀.sum_repr x).symm
    rw [Fin.sum_univ_three] at hsum
    calc x = b₀.repr x 0 • b₀ 0 + b₀.repr x 1 • b₀ 1 + b₀.repr x 2 • b₀ 2 := hsum
      _ = c₀ • u 0 + c₁ • u 1 + c₂ • u 2 := by
          rw [h0u, h1u, h2u]
          dsimp only [c₀, c₁, c₂]
          simp only [add_smul, smul_sub, ← mul_smul]
          rw [mul_comm (b₀.repr x 2) m₁, mul_comm (b₀.repr x 2) m₂]
          abel
  rw [hx]
  exact Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))

private noncomputable def basisShiftLast {S : Submodule ℤ E}
    (b₀ : Basis (Fin 3) ℤ S) (m₁ m₂ : ℤ) : Basis (Fin 3) ℤ S :=
  Basis.mk (basisShiftLast_linearIndependent b₀ m₁ m₂) (basisShiftLast_span b₀ m₁ m₂)

omit [FiniteDimensional ℝ E] in
private theorem gramSchmidt_last_sq_ge_half {b : Fin 3 → E}
    (hb01 : ‖b 0‖ ≤ ‖b 1‖) (hb12 : ‖b 1‖ ≤ ‖b 2‖)
    (hb0_ne : b 0 ≠ 0) (hgs1_ne : gramSchmidt ℝ ![b 0, b 1] 1 ≠ 0)
    (hbd0 : 2 * |⟪b 0, b 2⟫_ℝ| ≤ ‖b 0‖ ^ 2)
    (hbd1 : 2 * |⟪gramSchmidt ℝ ![b 0, b 1] 1, b 2⟫_ℝ| ≤ ‖gramSchmidt ℝ ![b 0, b 1] 1‖ ^ 2) :
    ‖b 2‖ ^ 2 / 2 ≤ ‖gramSchmidt ℝ b 2‖ ^ 2 := by
  let f : Fin 2 → E := ![b 0, b 1]
  let gs1 := gramSchmidt ℝ f 1
  have hgs0 : gramSchmidt ℝ f 0 = b 0 := by
    rw [gramSchmidt_def ℝ f 0, show Finset.Iio (0 : Fin 2) = ∅ from rfl, Finset.sum_empty, sub_zero]
    rfl
  have hgs_ge : ‖b 2 - gramSchmidtProj f (b 2)‖ ^ 2 ≤ ‖gramSchmidt ℝ b 2‖ ^ 2 := by
    have himg : b '' Set.Iio (2 : Fin 3) = Set.range f := by
      ext x; simp only [Set.mem_image, Set.mem_Iio, Fin.lt_def, Fin.val_two, Set.mem_range,
        Fin.exists_fin_two, f, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨fun ⟨j, hj, hx⟩ => by
        obtain h0 | h1 : j = 0 ∨ j = 1 := by omega
        · exact Or.inl (h0 ▸ hx)
        · exact Or.inr (h1 ▸ hx),
        by rintro (rfl | rfl); exacts [⟨0, by decide, rfl⟩, ⟨1, by decide, rfl⟩]⟩
    have hu_mem : b 2 - gramSchmidt ℝ b 2 ∈ Submodule.span ℝ (Set.range f) := by
      rw [← himg, ← neg_mem_iff, neg_sub]
      exact gramSchmidt_sub_mem_span_Iio ℝ b 2
    have hadd := norm_sq_sub_eq_gramSchmidtProj_add hu_mem (b 2)
    have hsub_eq : (b 2 - gramSchmidt ℝ b 2) - b 2 = -gramSchmidt ℝ b 2 := by abel
    rw [hsub_eq, norm_neg] at hadd
    linarith [sq_nonneg ‖(b 2 - gramSchmidt ℝ b 2) - gramSchmidtProj f (b 2)‖]
  have ht1 : ⟪b 0, b 2⟫_ℝ ^ 2 / ‖b 0‖ ^ 2 ≤ ‖b 0‖ ^ 2 / 4 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hb0_ne)) (by norm_num)]
    have h := (sq_le_sq₀ (by positivity) (sq_nonneg _)).mpr hbd0
    rw [mul_pow, sq_abs] at h; linarith
  have ht2 : ⟪gs1, b 2⟫_ℝ ^ 2 / ‖gs1‖ ^ 2 ≤ ‖gs1‖ ^ 2 / 4 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hgs1_ne)) (by norm_num)]
    have h := (sq_le_sq₀ (by positivity) (sq_nonneg _)).mpr hbd1
    rw [mul_pow, sq_abs] at h; linarith
  have hgs1_le : ‖gs1‖ ^ 2 ≤ ‖b 1‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_gramSchmidt_le ℝ f 1)
  have hα_sq : ‖b 0‖ ^ 2 ≤ ‖b 2‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hb01.trans hb12)
  have hβ_sq : ‖b 1‖ ^ 2 ≤ ‖b 2‖ ^ 2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hb12
  have hproj_le : ‖gramSchmidtProj f (b 2)‖ ^ 2 ≤ ‖b 2‖ ^ 2 / 2 := by
    rw [norm_sq_gramSchmidtProj, Fin.sum_univ_two, hgs0]; linarith
  have hpyth := norm_sq_eq_norm_sq_sub_add_norm_sq_gramSchmidtProj f (b 2)
  linarith

private theorem exists_basis_extend_pair {S : Submodule ℤ E} [DiscreteTopology S]
    (hS : finrank ℤ S = 3) {α β : E} (hαS : α ∈ S) (hβS : β ∈ S) (hα0 : α ≠ 0)
    (hβ_not : β ∉ (ℝ ∙ α)) (hαmin : ‖α‖ = minimum S) (hαβ : ‖α‖ ≤ ‖β‖)
    (hli_αβ : LinearIndependent ℝ ![α, β]) (hinner_αβ : 2 * |⟪α, β⟫_ℝ| ≤ ‖α‖ ^ 2)
    (hβmin : ∀ v ∈ S, v ∉ (ℝ ∙ α) → ‖β‖ ≤ ‖v‖) :
    ∃ b₀ : Basis (Fin 3) ℤ S, (b₀ 0 : E) = α ∧ (b₀ 1 : E) = β := by
  have hβ0 : β ≠ 0 := fun h => hβ_not (h ▸ Submodule.zero_mem _)
  have hsp_αβ : Submodule.span ℤ (Set.range ![α, β]) =
      S ⊓ (ℝ ∙ α ⊔ ℝ ∙ β).restrictScalars ℤ := by
    rw [inf_span_pair_eq_of_reduced hαS hβS hα0 hβ0 hαmin hαβ hli_αβ hinner_αβ hβmin]
    congr 1; ext x; simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff,
      Set.mem_singleton_iff, Matrix.cons_val_zero, Matrix.cons_val_one]; tauto
  obtain ⟨k₂, c, hk₂, hli_ext, hsp_ext, _, _⟩ :=
    exists_basis_extend_of_isSaturated (isSaturated_inf S _) ![α, β] hli_αβ hsp_αβ
  rw [hS] at hk₂
  obtain rfl : k₂ = 1 := by omega
  let b₀ : Basis (Fin 3) ℤ S :=
    (Basis.span (hli_ext.restrict_scalars' ℤ)).map (LinearEquiv.ofEq _ _ hsp_ext)
  have hb₀_val (i : Fin 3) : (b₀ i : E) = Fin.append ![α, β] c i := by
    change ((Basis.span (hli_ext.restrict_scalars' ℤ) i : _) : E) = _; rw [Basis.span_apply]
  refine ⟨b₀, ?_, ?_⟩
  · rw [hb₀_val, show (0 : Fin 3) = Fin.castAdd 1 0 from rfl, Fin.append_left]; rfl
  · rw [hb₀_val, show (1 : Fin 3) = Fin.castAdd 1 1 from rfl, Fin.append_left]; rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem basisShiftLast_val {S : Submodule ℤ E}
    (b₀ : Basis (Fin 3) ℤ S) (m₁ m₂ : ℤ) :
    let b := basisShiftLast b₀ m₁ m₂
    b 0 = b₀ 0 ∧ b 1 = b₀ 1 ∧ b 2 = b₀ 2 - m₂ • b₀ 1 - m₁ • b₀ 0 := by
  dsimp only [basisShiftLast]
  rw [Basis.coe_mk]
  exact ⟨rfl, rfl, rfl⟩

omit [FiniteDimensional ℝ E] in
private theorem reducedBasis_not_mem_span_first {S : Submodule ℤ E} [DiscreteTopology S]
    {b₀ b : Basis (Fin 3) ℤ S} {α β : E} (hb₀0 : (b₀ 0 : E) = α) (hb₀1 : (b₀ 1 : E) = β)
    {m₁ m₂ : ℤ} (hb2 : (b 2 : E) = ((b₀ 2 : E) - m₂ • β) - m₁ • α) :
    (b 2 : E) ∉ (ℝ ∙ α) := by
  intro h
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp h
  have h1 : ((b₀ 2 : E) - (m₂ : ℝ) • β - (m₁ : ℝ) • α) - t • α = 0 := sub_eq_zero.mpr <| by
    simpa only [hb2, ← Int.cast_smul_eq_zsmul ℝ] using ht.symm
  have hcomb : ∑ i : Fin 3, ![((m₁ : ℝ) + t), (m₂ : ℝ), (-1 : ℝ)] i • (b₀ i : E) = 0 := by
    rw [Fin.sum_univ_three]
    change ((m₁ : ℝ) + t) • (b₀ 0 : E) + (m₂ : ℝ) • (b₀ 1 : E) + (-1 : ℝ) • (b₀ 2 : E) = 0
    rw [hb₀0, hb₀1, show ((m₁ : ℝ) + t) • α + (m₂ : ℝ) • β + (-1 : ℝ) • (b₀ 2 : E) =
      -(((b₀ 2 : E) - (m₂ : ℝ) • β - (m₁ : ℝ) • α) - t • α) from by module, h1, neg_zero]
  have h0' := Fintype.linearIndependent_iff.mp (linearIndependent_coe_of_discrete b₀) _ hcomb 2
  norm_num at h0'

private theorem exists_reduced_basis_of_finrank_eq_three {S : Submodule ℤ E} [DiscreteTopology S]
    (hS : finrank ℤ S = 3) :
    ∃ b : Basis (Fin 3) ℤ S,
      ‖(b 0 : E)‖ ≤ ‖(b 1 : E)‖ ∧ ‖(b 1 : E)‖ ≤ ‖(b 2 : E)‖ ∧
      ‖(b 2 : E)‖ ^ 2 / 2 ≤ ‖gramSchmidt ℝ (fun i => (b i : E)) 2‖ ^ 2 := by
  have hS0 : S ≠ ⊥ := fun h => by
    rw [h, finrank_bot] at hS
    omega
  obtain ⟨α, hαS, hα0, hαmin⟩ := exists_norm_eq_minimum hS0
  obtain ⟨β, hβS, hβ_not, hαβ, hli_αβ, hinner_αβ, hβmin⟩ :=
    exists_second_minimum_not_mem_line hS hαS hα0 hαmin
  obtain ⟨b₀, hb₀0, hb₀1⟩ :=
    exists_basis_extend_pair hS hαS hβS hα0 hβ_not hαmin hαβ hli_αβ hinner_αβ hβmin
  let f : Fin 2 → E := ![α, β]
  let gs1 : E := gramSchmidt ℝ f 1
  have hgs1_orth : ⟪α, gs1⟫_ℝ = 0 :=
    (real_inner_comm gs1 α).symm ▸ gramSchmidt_inv_triangular ℝ f (by decide : (0 : Fin 2) < 1)
  have hgs1_ne : gs1 ≠ 0 := fun h0 => by
    have hsub := gramSchmidt_sub_mem_span_Iio ℝ f 1
    rw [show gramSchmidt ℝ f 1 = gs1 from rfl, h0, zero_sub] at hsub
    have himg : f '' Set.Iio (1 : Fin 2) = {α} := by
      ext x
      refine ⟨fun ⟨j, hj, hx⟩ => ?_, fun hx => ⟨0, by decide, hx.symm⟩⟩
      have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.mp (Fin.lt_def.mp hj))
      exact hx.symm.trans (congrArg f hj0)
    rw [show f 1 = β from rfl, himg] at hsub
    exact hβ_not (neg_mem_iff.mp hsub)
  let m₂ : ℤ := round (⟪(b₀ 2 : E), gs1⟫_ℝ / ‖gs1‖ ^ 2)
  let γ₁ : E := (b₀ 2 : E) - m₂ • β
  let m₁ : ℤ := round (⟪γ₁, α⟫_ℝ / ‖α‖ ^ 2)
  let b : Basis (Fin 3) ℤ S := basisShiftLast b₀ m₁ m₂
  obtain ⟨hb0', hb1', hb2'⟩ := basisShiftLast_val b₀ m₁ m₂
  have hb0 : (b 0 : E) = α := (congrArg Subtype.val hb0').trans hb₀0
  have hb1 : (b 1 : E) = β := (congrArg Subtype.val hb1').trans hb₀1
  have hb2 : (b 2 : E) = γ₁ - m₁ • α := by
    rw [show b 2 = b₀ 2 - m₂ • b₀ 1 - m₁ • b₀ 0 from hb2', Submodule.coe_sub,
      Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_smul, hb₀0, hb₀1]
  have hγ_not_α : (b 2 : E) ∉ (ℝ ∙ α) :=
    reducedBasis_not_mem_span_first hb₀0 hb₀1 hb2
  have hbd_α : 2 * |⟪α, (b 2 : E)⟫_ℝ| ≤ ‖α‖ ^ 2 := by
    rw [real_inner_comm, hb2]
    exact round_inner_div_norm_sq_le (u := γ₁) hα0
  have hbd_gs1 : 2 * |⟪gs1, (b 2 : E)⟫_ℝ| ≤ ‖gs1‖ ^ 2 := by
    have hβ_gs1 : ⟪β, gs1⟫_ℝ = ‖gs1‖ ^ 2 := by
      rw [real_inner_comm]
      exact inner_gramSchmidt_self_right ℝ f 1
    have hinner_eq : ⟪gs1, (b 2 : E)⟫_ℝ = ⟪(b₀ 2 : E) - m₂ • gs1, gs1⟫_ℝ := by
      rw [real_inner_comm]
      simp only [hb2, γ₁, inner_sub_left, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left,
        hgs1_orth, mul_zero, sub_zero, hβ_gs1, real_inner_self_eq_norm_sq]
    rw [hinner_eq]
    exact round_inner_div_norm_sq_le (u := (b₀ 2 : E)) hgs1_ne
  have hb01 : ‖(b 0 : E)‖ ≤ ‖(b 1 : E)‖ := by
    rw [hb0, hb1]
    exact hαβ
  have hb12 : ‖(b 1 : E)‖ ≤ ‖(b 2 : E)‖ := by
    rw [hb1]
    exact hβmin _ (b 2).property hγ_not_α
  refine ⟨b, hb01, hb12, ?_⟩
  simpa only [hb0, hb1] using gramSchmidt_last_sq_ge_half (b := fun i => (b i : E))
    hb01 hb12 (hb0.symm ▸ hα0) (by simpa only [hb0, hb1] using hgs1_ne)
    (by simpa only [hb0] using hbd_α) (by simpa only [hb0, hb1] using hbd_gs1)

end RankThreeReduction

/-! ### 3. Rank-3 decomposable and general rank-`≤ 3` bounds -/

section RankThreeTensor

section Helpers
variable {E E₁ E₂ : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

omit [FiniteDimensional ℝ E] in
private theorem gram_isSymm {k : ℕ} (v : Fin k → E) : (Matrix.gram ℝ v).IsSymm :=
  Matrix.IsSymm.ext fun i j => by simp only [Matrix.gram_apply, real_inner_comm]

private theorem gram_hadamard_tmul {k : ℕ} (v : Fin k → E₁) (w : Fin k → E₂) :
    Matrix.gram ℝ (fun i => v i ⊗ₜ[ℝ] w i) = Matrix.gram ℝ v ⊙ Matrix.gram ℝ w := by
  ext i j
  simp only [Matrix.gram_apply, Matrix.hadamard_apply, TensorProduct.inner_tmul]

private theorem gram_det_span_ge_one {L : Submodule ℤ E} [DiscreteTopology L]
    (hmin : minNormalizedDet L = 1) {k : ℕ} (hk : 0 < k) {v : Fin k → E}
    (hvL : ∀ i, v i ∈ L) (hv_li : LinearIndependent ℝ v) :
    1 ≤ (Matrix.gram ℝ v).det := by
  let U := Submodule.span ℤ (Set.range v)
  have hUL : U ≤ L := Submodule.span_le.mpr (Set.range_subset_iff.mpr hvL)
  have : DiscreteTopology U := DiscreteTopology.of_subset inferInstance hUL
  let bU : Basis (Fin k) ℤ U := Basis.span (hv_li.restrict_scalars' ℤ)
  have hbU (i : Fin k) : (bU i : E) = v i := congrArg Subtype.val (Basis.span_apply _ i)
  have hUrk : finrank ℤ U = k := by rw [finrank_eq_card_basis bU, Fintype.card_fin]
  have hU0 : U ≠ ⊥ := fun h => by rw [h, finrank_bot] at hUrk; omega
  have hnd : 1 ≤ normalizedDet U := hmin ▸ minNormalizedDet_le_normalizedDet hUL hU0
  have hdet : 1 ≤ latticeDet U := by
    have hpow := pow_finrank_le_latticeDet hU0 zero_le_one hnd
    rwa [one_pow] at hpow
  have hsq : 1 ≤ latticeDet U ^ 2 := by nlinarith
  have hgram : (Matrix.gram ℝ v).det = latticeDet U ^ 2 := by
    rw [latticeDet_eq_sqrt_det_gram bU,
      Real.sq_sqrt (Matrix.PosSemidef.det_nonneg (Matrix.posSemidef_gram ℝ _))]
    congr 1; ext i j; simp only [Matrix.gram_apply, hbU]
  linarith

private theorem det_gram_succAbove_ge_one {L : Submodule ℤ E} [DiscreteTopology L]
    (hmin : minNormalizedDet L = 1) {u : Fin 3 → E} (huL : ∀ j, u j ∈ L)
    {i : Fin 3} (hli : LinearIndependent ℝ (u ∘ i.succAbove)) :
    1 ≤ ((Matrix.gram ℝ u).submatrix i.succAbove i.succAbove).det := by
  have heq : (Matrix.gram ℝ u).submatrix i.succAbove i.succAbove =
      Matrix.gram ℝ (u ∘ i.succAbove) := by ext a b; simp [Matrix.gram_apply]
  rw [heq]
  exact gram_det_span_ge_one hmin (by decide : 0 < 2) (fun j => huL _) hli

omit [FiniteDimensional ℝ E] in
private theorem norm_ge_one_of_minNormalizedDet_eq_one {L : Submodule ℤ E}
    (hmin : minNormalizedDet L = 1) {v : E} (hv : v ∈ L) (hv0 : v ≠ 0) : 1 ≤ ‖v‖ := by
  have hL0 : L ≠ ⊥ := fun h => hv0 ((Submodule.mem_bot ℤ).mp (h ▸ hv))
  exact hmin ▸ (minNormalizedDet_le_minimum hL0).trans (minimum_le_norm hv hv0)

omit [FiniteDimensional ℝ E] in
private theorem gram_det_zero_of_not_li {n : ℕ} {v : Fin n → E}
    (hdep : ¬ LinearIndependent ℝ v) : (Matrix.gram ℝ v).det = 0 := by
  by_contra hne
  exact hdep (Matrix.det_gram_ne_zero_iff_linearIndependent.mp hne)

omit [FiniteDimensional ℝ E] in
private theorem gram_diag_ge_one {L : Submodule ℤ E} (hmin : minNormalizedDet L = 1)
    {n : ℕ} {v : Fin n → E} (i : Fin n) (hv : v i ∈ L) (hv0 : v i ≠ 0) :
    1 ≤ Matrix.gram ℝ v i i := by
  have h := norm_ge_one_of_minNormalizedDet_eq_one hmin hv hv0
  simp only [Matrix.gram_apply, real_inner_self_eq_norm_sq]
  nlinarith

end Helpers

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]

omit [FiniteDimensional ℝ E₂] in
private theorem latticeDet_tmul_ge_of_linearIndependent
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁]
    (hmin₁ : minNormalizedDet L₁ = 1) (hmin₂ : minNormalizedDet L₂ = 1)
    {S : Submodule ℤ (E₁ ⊗[ℝ] E₂)} (b : Basis (Fin 3) ℤ S)
    {v : Fin 3 → E₁} {w : Fin 3 → E₂}
    (hvL : ∀ i, v i ∈ L₁) (hwL : ∀ i, w i ∈ L₂) (hw0 : ∀ i, w i ≠ 0)
    (hv_li : LinearIndependent ℝ v) (hb : ∀ i, (b i : E₁ ⊗[ℝ] E₂) = v i ⊗ₜ[ℝ] w i) :
    1 ≤ latticeDet S := by
  rw [latticeDet_eq_prod_norm_gramSchmidt b]
  have hgs_le (k : Fin 3) :
      ‖gramSchmidt ℝ v k‖ * ‖w k‖ ≤ ‖gramSchmidt ℝ (fun i => (b i : E₁ ⊗[ℝ] E₂)) k‖ := by
    let g := gramSchmidt ℝ v k
    let π : E₁ →L[ℝ] E₁ := (ℝ ∙ g).starProjection
    let P : (E₁ ⊗[ℝ] E₂) →L[ℝ] (E₁ ⊗[ℝ] E₂) := π.rTensor E₂
    have hπ_zero : ∀ y : E₁, ⟪g, y⟫_ℝ = 0 → π y = 0 := fun y hy =>
      Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := ℝ ∙ g) (zero_mem _) fun z hz => by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
        rw [sub_zero, real_inner_smul_right, real_inner_comm, hy, mul_zero]
    have hP_ker : ∀ u ∈ Submodule.span ℝ ((fun i => (b i : E₁ ⊗[ℝ] E₂)) '' Set.Iio k), P u = 0 :=
      fun u hu => Submodule.span_induction (fun _ ⟨j, hj, hx⟩ => by
        rw [← hx]; dsimp only; rw [hb j]
        change π.rTensor E₂ (v j ⊗ₜ[ℝ] w j) = 0
        rw [ContinuousLinearMap.rTensor_tmul,
          hπ_zero (v j) (gramSchmidt_inv_triangular ℝ v hj), TensorProduct.zero_tmul])
        (map_zero P) (fun _ _ _ _ ha hb' => by rw [map_add, ha, hb', add_zero])
        (fun r _ _ ha => by rw [map_smul, ha, smul_zero]) hu
    have hπ_span : ∀ x ∈ Submodule.span ℝ (v '' Set.Iio k), π x = 0 :=
      fun x hx => Submodule.span_induction
        (fun _ ⟨j, hj, hx'⟩ => hx' ▸ hπ_zero (v j) (gramSchmidt_inv_triangular ℝ v hj))
        (map_zero π) (fun _ _ _ _ ha hb' => by rw [map_add, ha, hb', add_zero])
        (fun r _ _ ha => by rw [map_smul, ha, smul_zero]) hx
    have hπ_vk : π (v k) = g := by
      have hsub := neg_mem (gramSchmidt_sub_mem_span_Iio ℝ v k)
      rw [neg_sub] at hsub
      have hπ_sub := hπ_span _ hsub
      have hπg : π g = g := (Submodule.starProjection_eq_self_iff (K := ℝ ∙ g)).mpr
        (Submodule.mem_span_singleton_self g)
      rwa [map_sub, hπg, sub_eq_zero] at hπ_sub
    have hP_gs : P (gramSchmidt ℝ (fun i => (b i : E₁ ⊗[ℝ] E₂)) k) = g ⊗ₜ[ℝ] w k := by
      have h0 := hP_ker _ (gramSchmidt_sub_mem_span_Iio ℝ (fun i => (b i : E₁ ⊗[ℝ] E₂)) k)
      rw [map_sub, sub_eq_zero] at h0
      rw [h0, hb k]; change π.rTensor E₂ (v k ⊗ₜ[ℝ] w k) = g ⊗ₜ[ℝ] w k
      rw [ContinuousLinearMap.rTensor_tmul, hπ_vk]
    calc ‖g‖ * ‖w k‖ = ‖g ⊗ₜ[ℝ] w k‖ := (TensorProduct.norm_tmul g (w k)).symm
      _ = ‖P (gramSchmidt ℝ (fun i => (b i : E₁ ⊗[ℝ] E₂)) k)‖ := by rw [hP_gs]
      _ ≤ ‖gramSchmidt ℝ (fun i => (b i : E₁ ⊗[ℝ] E₂)) k‖ := (P.le_opNorm _).trans
          (mul_le_of_le_one_left (norm_nonneg _)
            ((π.norm_rTensor_le (G := E₂)).trans (Submodule.starProjection_norm_le _)))
  have hprod_le : (∏ k : Fin 3, ‖gramSchmidt ℝ v k‖) * (∏ k : Fin 3, ‖w k‖) ≤
      ∏ k : Fin 3, ‖gramSchmidt ℝ (fun i => (b i : E₁ ⊗[ℝ] E₂)) k‖ := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun k _ => hgs_le k
  have hgs_prod_sq : (∏ k : Fin 3, ‖gramSchmidt ℝ v k‖) ^ 2 = (Matrix.gram ℝ v).det := by
    rw [det_gram_eq_prod_norm_gramSchmidt_sq (𝕜 := ℝ) v]
    simp only [RCLike.ofReal_real_eq_id, id_eq, Finset.prod_pow]
  have hgs_ge : 1 ≤ ∏ k : Fin 3, ‖gramSchmidt ℝ v k‖ := by
    have hdet := gram_det_span_ge_one hmin₁ (by decide : 0 < 3) hvL hv_li
    nlinarith [Finset.prod_nonneg (s := (Finset.univ : Finset (Fin 3)))
      (fun k _ => norm_nonneg (gramSchmidt ℝ v k))]
  have hw_ge : 1 ≤ ∏ k : Fin 3, ‖w k‖ :=
    Finset.prod_induction _ (fun x : ℝ => 1 ≤ x)
      (fun _ _ ha hb' => one_le_mul_of_one_le_of_one_le ha hb') le_rfl
      fun k _ => norm_ge_one_of_minNormalizedDet_eq_one hmin₂ (hwL k) (hw0 k)
  exact (one_le_mul_of_one_le_of_one_le hgs_ge hw_ge).trans hprod_le

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
private theorem proportional_pair_forces_rank_two {v : Fin 3 → E₁} {w : Fin 3 → E₂}
    (hv0 : ∀ i, v i ≠ 0) (hw0 : ∀ i, w i ≠ 0)
    (hli : LinearIndependent ℝ (fun i => v i ⊗ₜ[ℝ] w i))
    (hdep_w : ¬ LinearIndependent ℝ w) {r : ℝ} (hr0 : r ≠ 0) (hv1 : v 1 = r • v 0) :
    LinearIndependent ℝ (w ∘ (2 : Fin 3).succAbove) ∧
      LinearIndependent ℝ (v ∘ (0 : Fin 3).succAbove) := by
  have hw_pair : w ∘ (2 : Fin 3).succAbove = ![w 0, w 1] := by ext i; fin_cases i <;> rfl
  have hv_pair : v ∘ (0 : Fin 3).succAbove = ![v 1, v 2] := by ext i; fin_cases i <;> rfl
  have hli_w01 : LinearIndependent ℝ (w ∘ (2 : Fin 3).succAbove) := by
    rw [hw_pair]
    refine linearIndependent_pair_of_not_smul (hw0 0) fun c hc => ?_
    have htmul : (r * c) • (v 0 ⊗ₜ[ℝ] w 0) + (-1 : ℝ) • (v 1 ⊗ₜ[ℝ] w 1) = 0 := by
      rw [hv1, hc]
      simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_smul]
      module
    have h0 := Fintype.linearIndependent_iff.mp hli ![r * c, -1, 0]
      (by simpa [Fin.sum_univ_three] using htmul) 1
    norm_num at h0
  refine ⟨hli_w01, ?_⟩
  rw [hv_pair]
  refine linearIndependent_pair_of_not_smul (hv0 1) fun t ht => ?_
  have hv2 : v 2 = (t * r) • v 0 := by rw [ht, hv1, smul_smul]
  have htr0 : t * r ≠ 0 := fun hz => hv0 2 (by rw [hv2, hz, zero_smul])
  let s : Fin 3 → ℝ := ![1, r, t * r]
  have hs0 (i : Fin 3) : s i ≠ 0 := by fin_cases i <;> simp [s, hr0, htr0]
  have hvs (i : Fin 3) : v i = s i • v 0 := by
    fin_cases i <;> simp [s, hv1, hv2]
  have hnot : ∃ c : Fin 3 → ℝ, c ≠ 0 ∧ ∑ i, c i • w i = 0 := by
    by_contra! hall
    exact hdep_w (Fintype.linearIndependent_iff.mpr fun c hc =>
      by_contra fun hc0 => hall c (fun h => hc0 fun i => h ▸ rfl) hc)
  obtain ⟨c, hc0, hcw⟩ := hnot
  let d : Fin 3 → ℝ := fun i => c i * (s i)⁻¹
  have hd_sum : ∑ i : Fin 3, d i • (v i ⊗ₜ[ℝ] w i) = 0 := by
    have hterm (i : Fin 3) : d i • (v i ⊗ₜ[ℝ] w i) = v 0 ⊗ₜ[ℝ] (c i • w i) := by
      rw [hvs i, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul,
        show d i * s i = c i from by dsimp [d]; field_simp [hs0 i]]
    simp_rw [hterm, ← TensorProduct.tmul_sum, hcw, TensorProduct.tmul_zero]
  have hd0 : ∀ i, d i = 0 := Fintype.linearIndependent_iff.mp hli d hd_sum
  apply hc0; ext i
  exact (mul_eq_zero.mp (hd0 i)).resolve_right (inv_ne_zero (hs0 i))

private theorem det_hadamard_proportional_pair_ge_one
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂]
    (hmin₁ : minNormalizedDet L₁ = 1) (hmin₂ : minNormalizedDet L₂ = 1)
    {v : Fin 3 → E₁} {w : Fin 3 → E₂}
    (hvL : ∀ i, v i ∈ L₁) (hwL : ∀ i, w i ∈ L₂) (hv0 : ∀ i, v i ≠ 0) (hw0 : ∀ i, w i ≠ 0)
    (hli : LinearIndependent ℝ (fun i => v i ⊗ₜ[ℝ] w i))
    (hdep_v : ¬ LinearIndependent ℝ v) (hdep_w : ¬ LinearIndependent ℝ w)
    (hdep01 : ¬ LinearIndependent ℝ (v ∘ (2 : Fin 3).succAbove)) :
    1 ≤ (Matrix.gram ℝ v ⊙ Matrix.gram ℝ w).det := by
  have hrel01 : ∃ r : ℝ, r ≠ 0 ∧ v 1 = r • v 0 := by
    by_contra! hno
    apply hdep01
    have hpair : v ∘ (2 : Fin 3).succAbove = ![v 0, v 1] := by
      ext i
      fin_cases i <;> rfl
    rw [hpair]
    exact linearIndependent_pair_of_not_smul (hv0 0) fun r hr => hno r (fun hr0 =>
      hv0 1 (by rw [hr, hr0, zero_smul])) hr
  obtain ⟨r, hr0, hv1⟩ := hrel01
  obtain ⟨hli_w01, hli_v12⟩ := proportional_pair_forces_rank_two hv0 hw0 hli hdep_w hr0 hv1
  let G := Matrix.gram ℝ v
  let H := Matrix.gram ℝ w
  have hG0 : G.det = 0 := gram_det_zero_of_not_li hdep_v
  have hH0 : H.det = 0 := gram_det_zero_of_not_li hdep_w
  have hGH := det_hadamard_of_det_zero_eq (gram_isSymm v) (gram_isSymm w) hG0 hH0
  have hG11 : G 1 1 = r ^ 2 * G 0 0 := by
    simp only [G, Matrix.gram_apply, hv1, real_inner_smul_left, real_inner_smul_right]
    ring
  have hG01 : G 0 1 = r * G 0 0 := by simp only [G, Matrix.gram_apply, hv1, real_inner_smul_right]
  have hG12 : G 1 2 = r * G 0 2 := by simp only [G, Matrix.gram_apply, hv1, real_inner_smul_left]
  have hmG2 : (G.submatrix (2 : Fin 3).succAbove (2 : Fin 3).succAbove).det = 0 := by
    rw [(minor2_fin3_vals G).2.2, show G 1 0 = G 0 1 from (gram_isSymm v).apply 0 1,
      hG11, hG01]
    ring
  have hL01 : G 0 0 * (G.submatrix (0 : Fin 3).succAbove (0 : Fin 3).succAbove).det =
      G 1 1 * (G.submatrix (1 : Fin 3).succAbove (1 : Fin 3).succAbove).det := by
    rw [(minor2_fin3_vals G).1, (minor2_fin3_vals G).2.1, hG11, hG12,
      show G 2 1 = G 1 2 from (gram_isSymm v).apply 1 2, hG12,
      show G 2 0 = G 0 2 from (gram_isSymm v).apply 0 2]
    ring
  have hprod_eq : (G ⊙ H).det =
      (G 0 0 * (G.submatrix (0 : Fin 3).succAbove (0 : Fin 3).succAbove).det) *
        (H 2 2 * (H.submatrix (2 : Fin 3).succAbove (2 : Fin 3).succAbove).det) := by
    dsimp only at hGH
    rw [hmG2, mul_zero, ← hL01] at hGH
    linarith
  rw [hprod_eq]
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (gram_diag_ge_one hmin₁ 0 (hvL 0) (hv0 0))
      (det_gram_succAbove_ge_one hmin₁ hvL hli_v12))
    (one_le_mul_of_one_le_of_one_le (gram_diag_ge_one hmin₂ 2 (hwL 2) (hw0 2))
      (det_gram_succAbove_ge_one hmin₂ hwL hli_w01))

private theorem det_hadamard_ge_one_of_pair_dep
    {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [FiniteDimensional ℝ F₂]
    (M₁ : Submodule ℤ F₁) (M₂ : Submodule ℤ F₂) [DiscreteTopology M₁] [DiscreteTopology M₂]
    (hm1 : minNormalizedDet M₁ = 1) (hm2 : minNormalizedDet M₂ = 1)
    {u₁ : Fin 3 → F₁} {u₂ : Fin 3 → F₂}
    (hu1 : ∀ j, u₁ j ∈ M₁) (hu2 : ∀ j, u₂ j ∈ M₂)
    (hu10 : ∀ j, u₁ j ≠ 0) (hu20 : ∀ j, u₂ j ≠ 0)
    (hliu : LinearIndependent ℝ (fun j => u₁ j ⊗ₜ[ℝ] u₂ j))
    (hdu1 : ¬ LinearIndependent ℝ u₁) (hdu2 : ¬ LinearIndependent ℝ u₂)
    (hpair : ∃ i : Fin 3, ¬ LinearIndependent ℝ (u₁ ∘ i.succAbove)) :
    1 ≤ (Matrix.gram ℝ u₁ ⊙ Matrix.gram ℝ u₂).det := by
  obtain ⟨i, hi⟩ := hpair
  let π := Equiv.swap i (2 : Fin 3)
  have hperm_det : (Matrix.gram ℝ u₁ ⊙ Matrix.gram ℝ u₂).det =
      (Matrix.gram ℝ (u₁ ∘ π) ⊙ Matrix.gram ℝ (u₂ ∘ π)).det := by
    have heq : Matrix.gram ℝ (u₁ ∘ π) ⊙ Matrix.gram ℝ (u₂ ∘ π) =
        (Matrix.gram ℝ u₁ ⊙ Matrix.gram ℝ u₂).submatrix π π :=
      Matrix.ext fun _ _ => rfl
    rw [heq, Matrix.det_submatrix_equiv_self π]
  have hdep01' : ¬ LinearIndependent ℝ ((u₁ ∘ π) ∘ (2 : Fin 3).succAbove) := by
    intro hli2
    apply hi
    let e2 : Fin 2 ≃ Fin 2 := if i = 0 then Equiv.swap 0 1 else Equiv.refl (Fin 2)
    have hcomp : u₁ ∘ i.succAbove = ((u₁ ∘ π) ∘ (2 : Fin 3).succAbove) ∘ e2 :=
      funext fun k => congrArg u₁ (by fin_cases i <;> fin_cases k <;> decide)
    rw [hcomp]
    exact hli2.comp e2 e2.injective
  rw [hperm_det]
  exact det_hadamard_proportional_pair_ge_one M₁ M₂ hm1 hm2 (fun j => hu1 _) (fun j => hu2 _)
    (fun j => hu10 _) (fun j => hu20 _) (hliu.comp π π.injective)
    (fun h => hdu1 ((linearIndependent_equiv π).mp h))
    (fun h => hdu2 ((linearIndependent_equiv π).mp h)) hdep01'

private theorem latticeDet_tmul_ge_one_of_dep
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂]
    (hmin₁ : minNormalizedDet L₁ = 1) (hmin₂ : minNormalizedDet L₂ = 1)
    {S : Submodule ℤ (E₁ ⊗[ℝ] E₂)} [DiscreteTopology S] (b : Basis (Fin 3) ℤ S)
    {v : Fin 3 → E₁} {w : Fin 3 → E₂}
    (hvL : ∀ i, v i ∈ L₁) (hwL : ∀ i, w i ∈ L₂) (hv0 : ∀ i, v i ≠ 0) (hw0 : ∀ i, w i ≠ 0)
    (hdep_v : ¬ LinearIndependent ℝ v) (hdep_w : ¬ LinearIndependent ℝ w)
    (hb : ∀ i, (b i : E₁ ⊗[ℝ] E₂) = v i ⊗ₜ[ℝ] w i) :
    1 ≤ latticeDet S := by
  have hli_b : LinearIndependent ℝ (fun i => v i ⊗ₜ[ℝ] w i) := by
    have h := linearIndependent_coe_of_discrete b
    simpa only [hb] using h
  have hdet_eq : latticeDet S ^ 2 = (Matrix.gram ℝ v ⊙ Matrix.gram ℝ w).det := by
    rw [latticeDet_eq_sqrt_det_gram b,
      Real.sq_sqrt (Matrix.PosSemidef.det_nonneg (Matrix.posSemidef_gram ℝ _)),
      ← gram_hadamard_tmul]
    congr 1
    exact Matrix.ext fun i j => by simp only [Matrix.gram_apply, hb]
  have hsq_ge : 1 ≤ (Matrix.gram ℝ v ⊙ Matrix.gram ℝ w).det := by
    by_cases hpairs :
        (∀ i : Fin 3, LinearIndependent ℝ (v ∘ i.succAbove)) ∧
          (∀ i : Fin 3, LinearIndependent ℝ (w ∘ i.succAbove))
    · have hG0 : (Matrix.gram ℝ v).det = 0 := gram_det_zero_of_not_li hdep_v
      have hH0 : (Matrix.gram ℝ w).det = 0 := gram_det_zero_of_not_li hdep_w
      have hGdiag (i : Fin 3) : 1 ≤ Matrix.gram ℝ v i i := gram_diag_ge_one hmin₁ i (hvL i) (hv0 i)
      have hHdiag (i : Fin 3) : 1 ≤ Matrix.gram ℝ w i i := gram_diag_ge_one hmin₂ i (hwL i) (hw0 i)
      have hmG (i : Fin 3) := det_gram_succAbove_ge_one hmin₁ hvL (hpairs.1 i)
      have hmH (i : Fin 3) := det_gram_succAbove_ge_one hmin₂ hwL (hpairs.2 i)
      exact (by norm_num : (1 : ℝ) ≤ 2).trans
        (det_hadamard_coplanar_ge_two (gram_isSymm v) (gram_isSymm w) hG0 hH0
          hGdiag hHdiag hmG hmH)
    · rw [not_and_or] at hpairs
      rcases hpairs with hv_not | hw_not
      · push Not at hv_not
        exact det_hadamard_ge_one_of_pair_dep L₁ L₂ hmin₁ hmin₂ hvL hwL hv0 hw0 hli_b
          hdep_v hdep_w hv_not
      · push Not at hw_not
        rw [Matrix.hadamard_comm]
        let c := (TensorProduct.commIsometry ℝ E₁ E₂).toLinearIsometry
        have hli_c : LinearIndependent ℝ (fun j => w j ⊗ₜ[ℝ] v j) := by
          have hcomp : (fun j => w j ⊗ₜ[ℝ] v j) = c.toLinearMap ∘ (fun j => v j ⊗ₜ[ℝ] w j) :=
            funext fun j => rfl
          rw [hcomp]
          exact hli_b.map' c.toLinearMap (LinearMap.ker_eq_bot.mpr c.injective)
        exact det_hadamard_ge_one_of_pair_dep L₂ L₁ hmin₂ hmin₁ hwL hvL hw0 hv0 hli_c
          hdep_w hdep_v hw_not
  nlinarith [latticeDet_nonneg S]

private theorem latticeDet_ge_one_of_evalRank_ge_two
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂]
    (hmin₁ : minNormalizedDet L₁ = 1) (hmin₂ : minNormalizedDet L₂ = 1)
    {S : Submodule ℤ (E₁ ⊗[ℝ] E₂)} [DiscreteTopology S] (hS : S ≤ tensorLattice L₁ L₂)
    (b : Basis (Fin 3) ℤ S) (hb01 : ‖(b 0 : E₁ ⊗[ℝ] E₂)‖ ≤ ‖(b 1 : E₁ ⊗[ℝ] E₂)‖)
    (hb12 : ‖(b 1 : E₁ ⊗[ℝ] E₂)‖ ≤ ‖(b 2 : E₁ ⊗[ℝ] E₂)‖)
    (hgs2 : ‖(b 2 : E₁ ⊗[ℝ] E₂)‖ ^ 2 / 2 ≤
      ‖gramSchmidt ℝ (fun i => (b i : E₁ ⊗[ℝ] E₂)) 2‖ ^ 2)
    {i : Fin 3} (hi : 2 ≤ evalRank (b i : E₁ ⊗[ℝ] E₂)) :
    1 ≤ latticeDet S := by
  have hbi_mem : (b i : E₁ ⊗[ℝ] E₂) ∈ tensorLattice L₁ L₂ := hS (b i).property
  have hbi_ne : (b i : E₁ ⊗[ℝ] E₂) ≠ 0 := fun h => b.ne_zero i (Subtype.ext h)
  have hbd := norm_ge_sqrt_mul_minNormalizedDet_of_mem_tensorLattice L₁ L₂ hbi_mem hbi_ne
  rw [hmin₁, hmin₂, mul_one, mul_one] at hbd
  have hi_le : ‖(b i : E₁ ⊗[ℝ] E₂)‖ ≤ ‖(b 2 : E₁ ⊗[ℝ] E₂)‖ := by
    fin_cases i
    · exact hb01.trans hb12
    · exact hb12
    · exact le_rfl
  have h2_le : (2 : ℝ) ≤ ‖(b 2 : E₁ ⊗[ℝ] E₂)‖ ^ 2 := by
    have hsq1 : (2 : ℝ) ≤ (evalRank (b i : E₁ ⊗[ℝ] E₂) : ℝ) := by exact_mod_cast hi
    have hsq2 : √(evalRank (b i : E₁ ⊗[ℝ] E₂) : ℝ) ^ 2 ≤ ‖(b 2 : E₁ ⊗[ℝ] E₂)‖ ^ 2 :=
      (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mpr (hbd.trans hi_le)
    rw [Real.sq_sqrt (Nat.cast_nonneg _)] at hsq2
    exact hsq1.trans hsq2
  let b₂_raw : Fin 2 → E₁ ⊗[ℝ] E₂ := (fun j : Fin 3 => (b j : E₁ ⊗[ℝ] E₂)) ∘ Fin.castAdd 1
  let S₂ := Submodule.span ℤ (Set.range b₂_raw)
  have hS₂_le : S₂ ≤ tensorLattice L₁ L₂ :=
    Submodule.span_le.mpr fun _ ⟨j, hj⟩ => hj ▸ hS (b (Fin.castAdd 1 j)).property
  have : DiscreteTopology (tensorLattice L₁ L₂) := discreteTopology_tensorLattice L₁ L₂
  have : DiscreteTopology S₂ := DiscreteTopology.of_subset inferInstance hS₂_le
  have hli₂ : LinearIndependent ℝ b₂_raw :=
    (linearIndependent_coe_of_discrete b).comp _ (Fin.castAdd_injective 2 1)
  let b₂ : Basis (Fin 2) ℤ S₂ := Basis.span (hli₂.restrict_scalars' ℤ)
  have hS₂_rk : finrank ℤ S₂ = 2 := (finrank_eq_card_basis b₂).trans (Fintype.card_fin 2)
  have hS₂0 : S₂ ≠ ⊥ := fun h => by
    rw [h, finrank_bot] at hS₂_rk
    omega
  have hnd₂ := normalizedDet_ge_of_finrank_eq_two L₁ L₂ hS₂_le hS₂_rk
  rw [hmin₁, hmin₂, mul_one] at hnd₂
  have hdet₂ : 1 ≤ latticeDet S₂ := by
    have hpow := pow_finrank_le_latticeDet hS₂0 zero_le_one hnd₂
    rwa [one_pow] at hpow
  have hgs01 : latticeDet S₂ =
      ‖gramSchmidt ℝ (fun j => (b j : E₁ ⊗[ℝ] E₂)) 0‖ *
        ‖gramSchmidt ℝ (fun j => (b j : E₁ ⊗[ℝ] E₂)) 1‖ := by
    rw [latticeDet_eq_prod_norm_gramSchmidt b₂, Fin.prod_univ_two]
    have hlow : IsLowerSet (Set.range (Fin.castAdd 1 : Fin 2 → Fin 3)) := by
      rintro _ m hm ⟨l, rfl⟩
      exact ⟨⟨m, lt_of_le_of_lt (show (m : ℕ) ≤ l from hm) (by omega)⟩, rfl⟩
    have hcomp : (fun j : Fin 2 => (b₂ j : E₁ ⊗[ℝ] E₂)) = b₂_raw := by
      ext j
      change ((Basis.span (hli₂.restrict_scalars' ℤ) j : _) : E₁ ⊗[ℝ] E₂) = _
      exact congrArg Subtype.val (Basis.span_apply (hli₂.restrict_scalars' ℤ) j)
    rw [hcomp, gramSchmidt_comp (e := Fin.castAdd 1) _ (fun _ _ h => h) hlow 0,
      gramSchmidt_comp (e := Fin.castAdd 1) _ (fun _ _ h => h) hlow 1]
    rfl
  have hdet_sq : latticeDet S ^ 2 =
      latticeDet S₂ ^ 2 * ‖gramSchmidt ℝ (fun j => (b j : E₁ ⊗[ℝ] E₂)) 2‖ ^ 2 := by
    rw [latticeDet_eq_prod_norm_gramSchmidt b, Fin.prod_univ_three, hgs01]
    ring
  have htot : 1 ≤ latticeDet S ^ 2 := by
    rw [hdet_sq]
    exact one_le_mul_of_one_le_of_one_le (by nlinarith [latticeDet_nonneg S₂]) (by linarith)
  nlinarith [latticeDet_nonneg S]

private theorem latticeDet_ge_one_of_finrank_eq_three_unit
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [IsZLattice ℝ L₁] [DiscreteTopology L₂]
    (hmin₁ : minNormalizedDet L₁ = 1) (hmin₂ : minNormalizedDet L₂ = 1)
    {S : Submodule ℤ (E₁ ⊗[ℝ] E₂)} (hS : S ≤ tensorLattice L₁ L₂) (hS3 : finrank ℤ S = 3) :
    1 ≤ latticeDet S := by
  have : DiscreteTopology (tensorLattice L₁ L₂) := discreteTopology_tensorLattice L₁ L₂
  have : DiscreteTopology S := DiscreteTopology.of_subset inferInstance hS
  obtain ⟨b, hb01, hb12, hgs2⟩ := exists_reduced_basis_of_finrank_eq_three hS3
  by_cases hnondec : ∃ i : Fin 3, 2 ≤ evalRank (b i : E₁ ⊗[ℝ] E₂)
  · obtain ⟨i, hi⟩ := hnondec
    exact latticeDet_ge_one_of_evalRank_ge_two L₁ L₂ hmin₁ hmin₂ hS b hb01 hb12 hgs2 hi
  · push Not at hnondec
    have hrk1 (i : Fin 3) : evalRank (b i : E₁ ⊗[ℝ] E₂) = 1 := by
      have hpos : 0 < evalRank (b i : E₁ ⊗[ℝ] E₂) := by
        by_contra h0
        have heq0 : evalRank (b i : E₁ ⊗[ℝ] E₂) = 0 := by omega
        exact tensorEval_ne_zero (fun h => b.ne_zero i (Subtype.ext h))
          (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp heq0))
      have hlt2 : evalRank (b i : E₁ ⊗[ℝ] E₂) < 2 := hnondec i
      omega
    have hdecomp (i : Fin 3) := pure_tensor_of_evalRank_eq_one L₁ L₂ (hS (b i).property) (hrk1 i)
    choose v hvL w hwL hv0 hw0 hb_eq using hdecomp
    by_cases hv_li : LinearIndependent ℝ v
    · exact latticeDet_tmul_ge_of_linearIndependent L₁ L₂ hmin₁ hmin₂ b hvL hwL hw0 hv_li hb_eq
    · by_cases hw_li : LinearIndependent ℝ w
      · let c := (TensorProduct.commIsometry ℝ E₁ E₂).toLinearIsometry
        let S' := S.map (c.toLinearMap.restrictScalars ℤ)
        have hS' : S' ≤ tensorLattice L₂ L₁ := by
          rw [← map_tensorLattice_commIsometry L₁ L₂]; exact Submodule.map_mono hS
        have : DiscreteTopology (tensorLattice L₂ L₁) := discreteTopology_tensorLattice L₂ L₁
        have : DiscreteTopology S' := DiscreteTopology.of_subset inferInstance hS'
        let b' : Basis (Fin 3) ℤ S' := b.map
          (Submodule.equivMapOfInjective (c.toLinearMap.restrictScalars ℤ) c.injective S)
        have hb' (i : Fin 3) : (b' i : E₂ ⊗[ℝ] E₁) = w i ⊗ₜ[ℝ] v i := by
          change c (b i : E₁ ⊗[ℝ] E₂) = w i ⊗ₜ[ℝ] v i
          rw [hb_eq i]
          rfl
        rw [← latticeDet_map_isometry c S]
        exact latticeDet_tmul_ge_of_linearIndependent L₂ L₁ hmin₂ hmin₁ b' hwL hvL hv0 hw_li hb'
      · exact latticeDet_tmul_ge_one_of_dep L₁ L₂ hmin₁ hmin₂ b hvL hwL hv0 hw0
          hv_li hw_li hb_eq

private theorem exists_pullback_restrictToSpan_both
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂]
    {S : Submodule ℤ (E₁ ⊗[ℝ] E₂)} (hS : S ≤ tensorLattice L₁ L₂) :
    let R₁ := restrictToSpan L₁
    let R₂ := restrictToSpan L₂
    ∃ S' ≤ tensorLattice R₁ R₂,
      DiscreteTopology S' ∧
      finrank ℤ S' = finrank ℤ S ∧ normalizedDet S' = normalizedDet S ∧ (S' = ⊥ ↔ S = ⊥) := by
  let R₁ := restrictToSpan L₁
  let R₂ := restrictToSpan L₂
  let ι := TensorProduct.mapInclIsometry (Submodule.span ℝ (L₁ : Set E₁))
    (Submodule.span ℝ (L₂ : Set E₂))
  let S' := S.comap (ι.toLinearMap.restrictScalars ℤ) ⊓ tensorLattice R₁ R₂
  have hS'_map : S'.map (ι.toLinearMap.restrictScalars ℤ) = S := by
    refine le_antisymm (fun _ ⟨_, ⟨hw', _⟩, h⟩ => h ▸ hw') fun w hw => ?_
    obtain ⟨w', hw'T, rfl⟩ := map_tensorLattice_restrictToSpan L₁ L₂ ▸ hS hw
    exact ⟨w', ⟨hw, hw'T⟩, rfl⟩
  have : DiscreteTopology R₁ := discreteTopology_restrictToSpan L₁
  have : DiscreteTopology R₂ := discreteTopology_restrictToSpan L₂
  have : DiscreteTopology (tensorLattice R₁ R₂) := discreteTopology_tensorLattice R₁ R₂
  have : DiscreteTopology S' := DiscreteTopology.of_subset inferInstance inf_le_right
  refine ⟨S', inf_le_right, inferInstance,
    by rw [← finrank_map_isometry ι S', hS'_map],
    by rw [← normalizedDet_map_isometry ι S', hS'_map], ?_⟩
  refine ⟨fun h => by rw [← hS'_map, h, Submodule.map_bot], fun h => by
    by_contra hne
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact hx0 (ι.injective (by
      have hm : ι x ∈ S := hS'_map ▸ ⟨x, hx, rfl⟩
      have hz : ι x = 0 := (Submodule.mem_bot ℤ).mp (h ▸ hm)
      exact hz.trans ι.map_zero.symm))⟩

private theorem normalizedDet_ge_of_finrank_eq_three
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂]
    {S : Submodule ℤ (E₁ ⊗[ℝ] E₂)} (hS : S ≤ tensorLattice L₁ L₂) (hS3 : finrank ℤ S = 3) :
    minNormalizedDet L₁ * minNormalizedDet L₂ ≤ normalizedDet S := by
  have hS0 : S ≠ ⊥ := fun h => by rw [h, finrank_bot] at hS3; omega
  have hT0 : tensorLattice L₁ L₂ ≠ ⊥ := fun h => hS0 (le_bot_iff.mp (h ▸ hS))
  have hL₁0 : L₁ ≠ ⊥ := fun h => hT0 (by rw [h, tensorLattice_bot_left])
  have hL₂0 : L₂ ≠ ⊥ := fun h => hT0 (by rw [h, tensorLattice_bot_right])
  let R₁ := restrictToSpan L₁
  let R₂ := restrictToSpan L₂
  have : DiscreteTopology R₁ := discreteTopology_restrictToSpan L₁
  have : IsZLattice ℝ R₁ := isZLattice_restrictToSpan L₁
  have : DiscreteTopology R₂ := discreteTopology_restrictToSpan L₂
  have : IsZLattice ℝ R₂ := isZLattice_restrictToSpan L₂
  obtain ⟨S', hS'_le, _, hS'_rk, hS'_nd, hS'_bot⟩ := exists_pullback_restrictToSpan_both L₁ L₂ hS
  rw [← minNormalizedDet_restrictToSpan L₁, ← minNormalizedDet_restrictToSpan L₂, ← hS'_nd]
  have hR₁0 : R₁ ≠ ⊥ := fun h => hL₁0
    (by rw [← restrictToSpan_map L₁, show restrictToSpan L₁ = ⊥ from h, Submodule.map_bot])
  have hR₂0 : R₂ ≠ ⊥ := fun h => hL₂0
    (by rw [← restrictToSpan_map L₂, show restrictToSpan L₂ = ⊥ from h, Submodule.map_bot])
  set c₁ := minNormalizedDet R₁
  set c₂ := minNormalizedDet R₂
  have hc₁_pos : 0 < c₁ := minNormalizedDet_pos hR₁0
  have hc₂_pos : 0 < c₂ := minNormalizedDet_pos hR₂0
  have hc₁₂_pos : 0 < c₁ * c₂ := mul_pos hc₁_pos hc₂_pos
  let M₁ := c₁⁻¹ • R₁
  let M₂ := c₂⁻¹ • R₂
  let U := (c₁ * c₂)⁻¹ • S'
  have : DiscreteTopology M₁ := discreteTopology_smul R₁ c₁⁻¹
  have : IsZLattice ℝ M₁ := isZLattice_smul R₁ (inv_ne_zero hc₁_pos.ne')
  have : DiscreteTopology M₂ := discreteTopology_smul R₂ c₂⁻¹
  have : IsZLattice ℝ M₂ := isZLattice_smul R₂ (inv_ne_zero hc₂_pos.ne')
  have hminM₁ : minNormalizedDet M₁ = 1 := by
    rw [minNormalizedDet_smul R₁ (inv_ne_zero hc₁_pos.ne'), abs_of_pos (inv_pos.mpr hc₁_pos),
      inv_mul_cancel₀ hc₁_pos.ne']
  have hminM₂ : minNormalizedDet M₂ = 1 := by
    rw [minNormalizedDet_smul R₂ (inv_ne_zero hc₂_pos.ne'), abs_of_pos (inv_pos.mpr hc₂_pos),
      inv_mul_cancel₀ hc₂_pos.ne']
  have htensorM : tensorLattice M₁ M₂ = (c₁ * c₂)⁻¹ • tensorLattice R₁ R₂ := by
    rw [show M₁ = c₁⁻¹ • R₁ from rfl, show M₂ = c₂⁻¹ • R₂ from rfl,
      tensorLattice_smul_left, tensorLattice_smul_right, smul_smul, mul_inv]
  have hU_le : U ≤ tensorLattice M₁ M₂ := by
    rw [htensorM]
    rintro x hx
    obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨y, hS'_le hy, rfl⟩
  have hU_rk : finrank ℤ U = 3 := by
    rw [finrank_smul S' (inv_ne_zero hc₁₂_pos.ne'), hS'_rk, hS3]
  have : DiscreteTopology U := discreteTopology_smul S' _
  have hdetU : 1 ≤ latticeDet U :=
    latticeDet_ge_one_of_finrank_eq_three_unit M₁ M₂ hminM₁ hminM₂ hU_le hU_rk
  have hndU : 1 ≤ normalizedDet U := by
    have hU0 : U ≠ ⊥ := fun h => by rw [h, finrank_bot] at hU_rk; omega
    have hpow := normalizedDet_pow_finrank (by omega : 0 < finrank ℤ U)
    rw [hU_rk] at hpow
    exact (pow_le_pow_iff_left₀ zero_le_one (normalizedDet_nonneg U)
      (by decide : (3 : ℕ) ≠ 0)).mp (by linarith)
  rw [normalizedDet_smul S' (mt hS'_bot.mp hS0) (inv_ne_zero hc₁₂_pos.ne'),
    abs_of_pos (inv_pos.mpr hc₁₂_pos), inv_mul_eq_div, le_div_iff₀ hc₁₂_pos, one_mul] at hndU
  exact hndU

/-- General rank-`≤ 3` tensor-product sublattice lower bound (arbitrary-rank extension of
[deShalitParzanchevski2012] Theorem 0.1, `arXiv:1211.3454v1`, p. 1): for any discrete lattices
`L₁, L₂` of arbitrary finite ranks and any nonzero sublattice `S ≤ tensorLattice L₁ L₂` of
`ℤ`-rank at most `3`, `minNormalizedDet L₁ * minNormalizedDet L₂ ≤ normalizedDet S`. -/
theorem normalizedDet_tensorLattice_sublattice_le_of_finrank_le_three
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂]
    {S : Submodule ℤ (E₁ ⊗[ℝ] E₂)} (hS : S ≤ tensorLattice L₁ L₂)
    (hS0 : S ≠ ⊥) (hS_rk : finrank ℤ S ≤ 3) :
    minNormalizedDet L₁ * minNormalizedDet L₂ ≤ normalizedDet S := by
  have : DiscreteTopology (tensorLattice L₁ L₂) := discreteTopology_tensorLattice L₁ L₂
  have : DiscreteTopology S := DiscreteTopology.of_subset inferInstance hS
  have hS_pos : 0 < finrank ℤ S := finrank_pos_of_ne_bot hS0
  rcases (by omega : finrank ℤ S = 1 ∨ finrank ℤ S = 2 ∨ finrank ℤ S = 3) with h1 | h2 | h3
  · have hT0 : tensorLattice L₁ L₂ ≠ ⊥ := fun h => hS0 (le_bot_iff.mp (h ▸ hS))
    have hL₁0 : L₁ ≠ ⊥ := fun h => hT0 (by rw [h, tensorLattice_bot_left])
    have hL₂0 : L₂ ≠ ⊥ := fun h => hT0 (by rw [h, tensorLattice_bot_right])
    obtain ⟨v, hv, hv0, hmv⟩ := exists_norm_eq_minimum hS0
    exact (minNormalizedDet_mul_le_minimum_tensorLattice L₁ L₂ hL₁0 hL₂0).trans
      ((hmv ▸ minimum_le_norm (hS hv) hv0).trans_eq
        (normalizedDet_eq_minimum_of_finrank_eq_one h1).1.symm)
  · exact normalizedDet_ge_of_finrank_eq_two L₁ L₂ hS h2
  · exact normalizedDet_ge_of_finrank_eq_three L₁ L₂ hS h3

/-- **de Shalit–Parzanchevski Theorem 0.1** ([deShalitParzanchevski2012], `arXiv:1211.3454v1`,
§0 Theorem 0.1 eq. (0.3), p. 1, written in multiplicative slope coordinates
`nd L = exp (-μ(L))`): if `L₁, L₂` are semistable discrete lattices of arbitrary finite ranks
(`minNormalizedDet Lᵢ = normalizedDet Lᵢ`) and `S ≤ tensorLattice L₁ L₂` is a nonzero sublattice
of `ℤ`-rank at most `3`, then `normalizedDet (tensorLattice L₁ L₂) ≤ normalizedDet S` (equivalently
`μ(S) ≤ μ(L₁ ⊗ L₂)`). -/
theorem normalizedDet_tensorLattice_le_of_finrank_le_three
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂]
    (hss₁ : minNormalizedDet L₁ = normalizedDet L₁)
    (hss₂ : minNormalizedDet L₂ = normalizedDet L₂)
    {S : Submodule ℤ (E₁ ⊗[ℝ] E₂)} (hS : S ≤ tensorLattice L₁ L₂)
    (hS0 : S ≠ ⊥) (hS_rk : finrank ℤ S ≤ 3) :
    normalizedDet (tensorLattice L₁ L₂) ≤ normalizedDet S := by
  have hT0 : tensorLattice L₁ L₂ ≠ ⊥ := fun h => hS0 (le_bot_iff.mp (h ▸ hS))
  have hL₁0 : L₁ ≠ ⊥ := fun h => hT0 (by rw [h, tensorLattice_bot_left])
  have hL₂0 : L₂ ≠ ⊥ := fun h => hT0 (by rw [h, tensorLattice_bot_right])
  rw [normalizedDet_tensorLattice hL₁0 hL₂0, ← hss₁, ← hss₂]
  exact normalizedDet_tensorLattice_sublattice_le_of_finrank_le_three L₁ L₂ hS hS0 hS_rk

end RankThreeTensor

/-! ### 4. Corank-`≤ 3` duality bounds ([deShalitParzanchevski2012] §1.5 eq. (1.32)) -/

section CorankDuality

variable {E E₁ E₂ : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]

private theorem corank_semistable_isZLattice
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [IsZLattice ℝ L₁] [DiscreteTopology L₂] [IsZLattice ℝ L₂]
    (hss₁ : minNormalizedDet L₁ = normalizedDet L₁)
    (hss₂ : minNormalizedDet L₂ = normalizedDet L₂)
    {S : Submodule ℤ (E₁ ⊗[ℝ] E₂)} (hS : S ≤ tensorLattice L₁ L₂)
    (hS0 : S ≠ ⊥) (hS_cork : finrank ℤ (tensorLattice L₁ L₂) - finrank ℤ S ≤ 3) :
    minNormalizedDet L₁ * minNormalizedDet L₂ ≤ normalizedDet S := by
  have : DiscreteTopology (tensorLattice L₁ L₂) := discreteTopology_tensorLattice L₁ L₂
  have : IsZLattice ℝ (tensorLattice L₁ L₂) := isZLattice_tensorLattice L₁ L₂
  have : DiscreteTopology S := DiscreteTopology.of_subset inferInstance hS
  have hT0 : tensorLattice L₁ L₂ ≠ ⊥ := fun h => hS0 (le_bot_iff.mp (h ▸ hS))
  have hL₁0 : L₁ ≠ ⊥ := fun h => hT0 (by rw [h, tensorLattice_bot_left])
  have hL₂0 : L₂ ≠ ⊥ := fun h => hT0 (by rw [h, tensorLattice_bot_right])
  have hS_le : finrank ℤ S ≤ finrank ℤ (tensorLattice L₁ L₂) := by
    rw [finrank_eq_finrank_span S, finrank_eq_finrank_span (tensorLattice L₁ L₂)]
    exact Submodule.finrank_mono (Submodule.span_mono hS)
  rw [hss₁, hss₂, ← normalizedDet_tensorLattice hL₁0 hL₂0]
  rcases hS_le.eq_or_lt with hfull | hlt
  · have hS_pos : 0 < finrank ℤ S := finrank_pos_of_ne_bot hS0
    have hpow : normalizedDet (tensorLattice L₁ L₂) ^ finrank ℤ S ≤ latticeDet S := by
      rw [hfull, normalizedDet_pow_finrank (finrank_pos_of_ne_bot hT0)]
      exact latticeDet_le_of_le_of_finrank_eq hS hfull
    rw [← normalizedDet_pow_finrank hS_pos] at hpow
    exact (pow_le_pow_iff_left₀ (normalizedDet_nonneg _) (normalizedDet_nonneg _)
      hS_pos.ne').mp hpow
  · refine le_normalizedDet_of_corank (tensorLattice L₁ L₂) hS hS0 hlt fun W hW hWrk => ?_
    rw [dualSubmodule_tensorLattice L₁ L₂] at hW
    have hD₁_pos : 0 < finrank ℝ E₁ := by
      rw [← ZLattice.rank ℝ L₁]; exact finrank_pos_of_ne_bot hL₁0
    have hD₂_pos : 0 < finrank ℝ E₂ := by
      rw [← ZLattice.rank ℝ L₂]; exact finrank_pos_of_ne_bot hL₂0
    have : Nontrivial E₁ := Module.nontrivial_of_finrank_pos hD₁_pos
    have : Nontrivial E₂ := Module.nontrivial_of_finrank_pos hD₂_pos
    let D₁ := LinearMap.BilinForm.dualSubmodule (innerₗ E₁) L₁
    let D₂ := LinearMap.BilinForm.dualSubmodule (innerₗ E₂) L₂
    have : DiscreteTopology D₁ := discreteTopology_dualSubmodule L₁
    have : DiscreteTopology D₂ := discreteTopology_dualSubmodule L₂
    have : IsZLattice ℝ D₁ := isZLattice_dualSubmodule L₁
    have : IsZLattice ℝ D₂ := isZLattice_dualSubmodule L₂
    have : DiscreteTopology (tensorLattice D₁ D₂) := discreteTopology_tensorLattice D₁ D₂
    have : DiscreteTopology W := DiscreteTopology.of_subset inferInstance hW
    have hW0 : W ≠ ⊥ := fun h => by rw [h, finrank_bot] at hWrk; omega
    have hlow := normalizedDet_tensorLattice_sublattice_le_of_finrank_le_three
      D₁ D₂ hW hW0 (by omega : finrank ℤ W ≤ 3)
    rwa [minNormalizedDet_dualSubmodule_eq_inv L₁ hss₁,
      minNormalizedDet_dualSubmodule_eq_inv L₂ hss₂, ← mul_inv,
      ← normalizedDet_tensorLattice hL₁0 hL₂0] at hlow

private theorem exists_destabilizing_split {L : Submodule ℤ E} [DiscreteTopology L]
    (hL : L ≠ ⊥) (hlt : minNormalizedDet L < normalizedDet L) :
    ∃ K ≤ L, K ≠ ⊥ ∧ IsSaturated K L ∧ quotientLattice K L ≠ ⊥ ∧
      finrank ℤ K < finrank ℤ L ∧ finrank ℤ (quotientLattice K L) < finrank ℤ L ∧
      minNormalizedDet L ≤ minNormalizedDet K ∧
      minNormalizedDet L ≤ minNormalizedDet (quotientLattice K L) := by
  obtain ⟨K, hKL, hK0, hKsat, hKeq⟩ := exists_isSaturated_normalizedDet_eq_minNormalizedDet L hL
  have hKL_ne : K ≠ L := fun h => hlt.ne (h ▸ hKeq).symm
  have : DiscreteTopology K := DiscreteTopology.of_subset inferInstance hKL
  have : DiscreteTopology (quotientLattice K L) := discreteTopology_quotientLattice hKL
  have hK_lt : finrank ℤ K < finrank ℤ L := by
    by_contra! hge
    apply hKL_ne
    refine hKsat.eq_of_finrank_span_le ?_
    rwa [← finrank_eq_finrank_span K, ← finrank_eq_finrank_span L]
  have hrk_add : finrank ℤ K + finrank ℤ (quotientLattice K L) = finrank ℤ L :=
    finrank_add_quotientLattice hKL
  have hK_pos : 0 < finrank ℤ K := finrank_pos_of_ne_bot hK0
  have hQ0 : quotientLattice K L ≠ ⊥ := fun h => by
    rw [h, finrank_bot, add_zero] at hrk_add
    exact hK_lt.ne hrk_add
  have hQ_lt : finrank ℤ (quotientLattice K L) < finrank ℤ L := by omega
  have hminQ : minNormalizedDet L ≤ minNormalizedDet (quotientLattice K L) := by
    rw [le_minNormalizedDet_iff hQ0]
    intro I hIQ hI0
    have : DiscreteTopology I := DiscreteTopology.of_subset inferInstance hIQ
    obtain ⟨M, hML, _, _, hrkM, hdetM⟩ := exists_lift_of_le_quotient hKL hIQ
    have : DiscreteTopology M := DiscreteTopology.of_subset inferInstance hML
    have hI_pos : 0 < finrank ℤ I := finrank_pos_of_ne_bot hI0
    have hM0 : M ≠ ⊥ := fun h => by rw [h, finrank_bot] at hrkM; omega
    have hmin_pos : 0 < minNormalizedDet L := minNormalizedDet_pos hL
    have hM_le := pow_le_pow_left₀ hmin_pos.le
      (minNormalizedDet_le_normalizedDet hML hM0) (finrank ℤ M)
    rw [normalizedDet_pow_finrank (by omega), hdetM, hrkM, pow_add,
      ← normalizedDet_pow_finrank hK_pos, hKeq] at hM_le
    have hI_pow : minNormalizedDet L ^ finrank ℤ I ≤ latticeDet I :=
      le_of_mul_le_mul_left hM_le (pow_pos hmin_pos _)
    rw [← normalizedDet_pow_finrank hI_pos] at hI_pow
    exact (pow_le_pow_iff_left₀ hmin_pos.le (normalizedDet_nonneg I) hI_pos.ne').mp hI_pow
  exact ⟨K, hKL, hK0, hKsat, hQ0, hK_lt, hQ_lt, minNormalizedDet_anti hKL hK0, hminQ⟩

private theorem pullback_restrictToSpan_left
    {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [FiniteDimensional ℝ F₂]
    (L₁ : Submodule ℤ F₁) (L₂ : Submodule ℤ F₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂]
    {S : Submodule ℤ (F₁ ⊗[ℝ] F₂)} (hS : S ≤ tensorLattice L₁ L₂) :
    let R₁ := restrictToSpan L₁
    ∃ S' ≤ tensorLattice R₁ L₂,
      DiscreteTopology S' ∧ finrank ℤ S' = finrank ℤ S ∧ normalizedDet S' = normalizedDet S := by
  let R₁ := restrictToSpan L₁
  let ι := (Submodule.span ℝ (L₁ : Set F₁)).subtypeₗᵢ.rTensor F₂
  let S' := S.comap (ι.toLinearMap.restrictScalars ℤ) ⊓ tensorLattice R₁ L₂
  have hι_T : (tensorLattice R₁ L₂).map (ι.toLinearMap.restrictScalars ℤ) =
      tensorLattice L₁ L₂ := by
    have hmap : (ι.toLinearMap.restrictScalars ℤ) = (TensorProduct.map
        (Submodule.span ℝ (L₁ : Set F₁)).subtype LinearMap.id).restrictScalars ℤ := rfl
    have hL₂_id : L₂.map ((LinearMap.id : F₂ →ₗ[ℝ] F₂).restrictScalars ℤ) = L₂ := by ext x; simp
    rw [hmap, map_tensorLattice_eq, restrictToSpan_map, hL₂_id]
  have hS'_map : S'.map (ι.toLinearMap.restrictScalars ℤ) = S := by
    refine le_antisymm (fun _ ⟨_, ⟨hw', _⟩, h⟩ => h ▸ hw') fun w hw => ?_
    obtain ⟨w', hw'T, rfl⟩ := hι_T ▸ hS hw
    exact ⟨w', ⟨hw, hw'T⟩, rfl⟩
  have : DiscreteTopology R₁ := discreteTopology_restrictToSpan L₁
  have : DiscreteTopology (tensorLattice R₁ L₂) := discreteTopology_tensorLattice R₁ L₂
  have : DiscreteTopology S' := DiscreteTopology.of_subset inferInstance inf_le_right
  exact ⟨S', inf_le_right, inferInstance,
    by rw [← finrank_map_isometry ι S', hS'_map],
    by rw [← normalizedDet_map_isometry ι S', hS'_map]⟩

private theorem finrank_le_of_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {A B : Submodule ℤ V} [DiscreteTopology A] [DiscreteTopology B]
    (h : A ≤ B) : finrank ℤ A ≤ finrank ℤ B := by
  rw [finrank_eq_finrank_span A, finrank_eq_finrank_span B]
  exact Submodule.finrank_mono (Submodule.span_mono h)

private theorem corank_filtration_branch_pow
    {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [FiniteDimensional ℝ F₂]
    (L₁ : Submodule ℤ F₁) (L₂ : Submodule ℤ F₂)
    (hIH : ∀ {K : Submodule ℤ F₂} [DiscreteTopology K] {M}
      (_ : M ≤ tensorLattice (restrictToSpan L₁) K), M ≠ ⊥ →
      finrank ℤ K < finrank ℤ L₂ →
      finrank ℤ (tensorLattice (restrictToSpan L₁) K) - finrank ℤ M ≤ 3 →
      minNormalizedDet (restrictToSpan L₁) * minNormalizedDet K ≤ normalizedDet M)
    {K : Submodule ℤ F₂} [DiscreteTopology K] {M}
    (hMK : M ≤ tensorLattice (restrictToSpan L₁) K) [DiscreteTopology M]
    (hKlt : finrank ℤ K < finrank ℤ L₂) (hminK : minNormalizedDet L₂ ≤ minNormalizedDet K)
    (hMcork : finrank ℤ (tensorLattice (restrictToSpan L₁) K) - finrank ℤ M ≤ 3) :
    (minNormalizedDet L₁ * minNormalizedDet L₂) ^ finrank ℤ M ≤ latticeDet M := by
  by_cases hM0 : M = ⊥
  · rw [hM0, finrank_bot, pow_zero, latticeDet_bot]
  · refine pow_finrank_le_latticeDet hM0
      (mul_nonneg (minNormalizedDet_nonneg _) (minNormalizedDet_nonneg _)) ?_
    exact (mul_le_mul (minNormalizedDet_restrictToSpan L₁).ge hminK
      (minNormalizedDet_nonneg _) (minNormalizedDet_nonneg _)).trans
      (hIH hMK hM0 hKlt hMcork)

private theorem corank_filtration_step_right
    {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [FiniteDimensional ℝ F₂]
    (L₁ : Submodule ℤ F₁) (L₂ : Submodule ℤ F₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂]
    (hL₂0 : L₂ ≠ ⊥) (hlt : minNormalizedDet L₂ < normalizedDet L₂)
    {S : Submodule ℤ (F₁ ⊗[ℝ] F₂)} (hS : S ≤ tensorLattice L₁ L₂)
    (hS0 : S ≠ ⊥) (hS_cork : finrank ℤ (tensorLattice L₁ L₂) - finrank ℤ S ≤ 3)
    (hIH : ∀ {K : Submodule ℤ F₂} [DiscreteTopology K] {M}
      (_ : M ≤ tensorLattice (restrictToSpan L₁) K), M ≠ ⊥ →
      finrank ℤ K < finrank ℤ L₂ →
      finrank ℤ (tensorLattice (restrictToSpan L₁) K) - finrank ℤ M ≤ 3 →
      minNormalizedDet (restrictToSpan L₁) * minNormalizedDet K ≤ normalizedDet M) :
    minNormalizedDet L₁ * minNormalizedDet L₂ ≤ normalizedDet S := by
  obtain ⟨K₂, hK₂_le, _, hK₂_sat, _, hK₂_lt, hQ₂_lt, hminK₂, hminQ₂⟩ :=
    exists_destabilizing_split hL₂0 hlt
  let R₁ := restrictToSpan L₁
  have : DiscreteTopology R₁ := discreteTopology_restrictToSpan L₁
  have : IsZLattice ℝ R₁ := isZLattice_restrictToSpan L₁
  obtain ⟨S', hS'_le, _, hS'_rk, hS'_nd⟩ := pullback_restrictToSpan_left L₁ L₂ hS
  have : DiscreteTopology K₂ := DiscreteTopology.of_subset inferInstance hK₂_le
  have : DiscreteTopology (quotientLattice K₂ L₂) := discreteTopology_quotientLattice hK₂_le
  have : DiscreteTopology (tensorLattice L₁ L₂) := discreteTopology_tensorLattice L₁ L₂
  have : DiscreteTopology S := DiscreteTopology.of_subset inferInstance hS
  have : DiscreteTopology (tensorLattice R₁ L₂) := discreteTopology_tensorLattice R₁ L₂
  have : DiscreteTopology (tensorLattice R₁ K₂) := discreteTopology_tensorLattice R₁ K₂
  have : DiscreteTopology (tensorLattice R₁ (quotientLattice K₂ L₂)) :=
    discreteTopology_tensorLattice R₁ _
  obtain ⟨hsat, hquot⟩ := tensorLattice_lTensor_isSaturated R₁ hK₂_sat
  let Λ₁ := tensorLattice R₁ K₂
  let Λ₂ := tensorLattice R₁ (quotientLattice K₂ L₂)
  let V₁ := Submodule.span ℝ (Λ₁ : Set (↥(Submodule.span ℝ (L₁ : Set F₁)) ⊗[ℝ] F₂))
  obtain ⟨hrk_add, hdet_mul⟩ := latticeDet_filtration_le V₁ S'
  set S₁ := S' ⊓ V₁.restrictScalars ℤ
  let Sq := S'.map (V₁ᗮ.starProjection.toLinearMap.restrictScalars ℤ)
  have hrk_add' : finrank ℤ S₁ + finrank ℤ Sq = finrank ℤ S' := hrk_add
  have : DiscreteTopology S₁ := DiscreteTopology.of_subset inferInstance inf_le_left
  have hS₁_le : S₁ ≤ Λ₁ := fun x ⟨hxS', hxV⟩ => hsat.2 x (hS'_le hxS') hxV
  have hSq_le : Sq ≤ Λ₂ := (Submodule.map_mono hS'_le).trans hquot.le
  have : DiscreteTopology Sq := DiscreteTopology.of_subset inferInstance hSq_le
  have hrk_all : finrank ℤ (tensorLattice L₁ L₂) = finrank ℤ Λ₁ + finrank ℤ Λ₂ := by
    rw [finrank_tensorLattice, finrank_tensorLattice, finrank_tensorLattice,
      finrank_restrictToSpan, ← finrank_add_quotientLattice hK₂_le, mul_add]
  have hS₁_ub : finrank ℤ S₁ ≤ finrank ℤ Λ₁ := finrank_le_of_le hS₁_le
  have hSq_ub : finrank ℤ Sq ≤ finrank ℤ Λ₂ := finrank_le_of_le hSq_le
  set c := minNormalizedDet L₁ * minNormalizedDet L₂
  have hc_nn : 0 ≤ c := mul_nonneg (minNormalizedDet_nonneg _) (minNormalizedDet_nonneg _)
  have hcork₁ : finrank ℤ Λ₁ - finrank ℤ S₁ ≤ 3 := by omega
  have hcorkq : finrank ℤ Λ₂ - finrank ℤ Sq ≤ 3 := by omega
  have hpowS' : c ^ finrank ℤ S' ≤ latticeDet S' := by
    rw [← hrk_add', pow_add]
    exact (mul_le_mul (corank_filtration_branch_pow L₁ L₂ hIH hS₁_le hK₂_lt hminK₂ hcork₁)
      (corank_filtration_branch_pow L₁ L₂ hIH hSq_le hQ₂_lt hminQ₂ hcorkq)
      (pow_nonneg hc_nn _) (latticeDet_nonneg _)).trans hdet_mul
  have hS'_pos : 0 < finrank ℤ S' := hS'_rk ▸ finrank_pos_of_ne_bot hS0
  rw [← normalizedDet_pow_finrank hS'_pos] at hpowS'
  exact hS'_nd ▸ (pow_le_pow_iff_left₀ hc_nn (normalizedDet_nonneg S') hS'_pos.ne').mp hpowS'

private abbrev CorankBound.{u, v} (n : ℕ) : Prop :=
  ∀ {F₁ : Type u} {F₂ : Type v} [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁]
    [FiniteDimensional ℝ F₁] [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂]
    [FiniteDimensional ℝ F₂] (L₁ : Submodule ℤ F₁) (L₂ : Submodule ℤ F₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂],
    finrank ℤ L₁ + finrank ℤ L₂ ≤ n →
    ∀ {S : Submodule ℤ (F₁ ⊗[ℝ] F₂)}, S ≤ tensorLattice L₁ L₂ → S ≠ ⊥ →
      finrank ℤ (tensorLattice L₁ L₂) - finrank ℤ S ≤ 3 →
      minNormalizedDet L₁ * minNormalizedDet L₂ ≤ normalizedDet S

private theorem corank_zero_step.{u, v} : CorankBound.{u, v} 0 := by
  intro F₁ F₂ _ _ _ _ _ _ L₁ L₂ _ _ hn S hS hS0 _
  have hL₁ : L₁ = ⊥ := by_contra fun h => by have := finrank_pos_of_ne_bot h; omega
  exfalso; exact hS0 (le_bot_iff.mp (by rw [hL₁, tensorLattice_bot_left] at hS; exact hS))

private theorem corank_succ_step.{u, v} (n : ℕ)
    (ih1 : CorankBound.{u, v} n) (ih2 : CorankBound.{v, u} n) : CorankBound.{u, v} (n + 1) := by
  intro F₁ F₂ _ _ _ _ _ _ L₁ L₂ _ _ hn S hS hS0 hS_cork
  have : DiscreteTopology S := by
    have := discreteTopology_tensorLattice L₁ L₂
    exact DiscreteTopology.of_subset inferInstance hS
  have hT0 : tensorLattice L₁ L₂ ≠ ⊥ := fun h => hS0 (le_bot_iff.mp (h ▸ hS))
  have hL₁0 : L₁ ≠ ⊥ := fun h => hT0 (by rw [h, tensorLattice_bot_left])
  have hL₂0 : L₂ ≠ ⊥ := fun h => hT0 (by rw [h, tensorLattice_bot_right])
  by_cases hss₂ : minNormalizedDet L₂ < normalizedDet L₂
  · have : DiscreteTopology (restrictToSpan L₁) := discreteTopology_restrictToSpan L₁
    exact corank_filtration_step_right L₁ L₂ hL₂0 hss₂ hS hS0 hS_cork
      fun {K} _ _ hMK hM0 hKlt hMcork => ih1 (restrictToSpan L₁) K (by
        rw [finrank_restrictToSpan]
        omega) hMK hM0 hMcork
  · by_cases hss₁ : minNormalizedDet L₁ < normalizedDet L₁
    · let c := (TensorProduct.commIsometry ℝ F₁ F₂).toLinearIsometry
      have : DiscreteTopology (tensorLattice L₂ L₁) := discreteTopology_tensorLattice L₂ L₁
      let S_map := S.map (c.toLinearMap.restrictScalars ℤ)
      have hS' : S_map ≤ tensorLattice L₂ L₁ := by
        rw [← map_tensorLattice_commIsometry L₁ L₂]
        exact Submodule.map_mono hS
      have hS'0 : S_map ≠ ⊥ := fun h => by
        obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS0
        exact hx0 (c.injective (by simpa using (Submodule.mem_bot ℤ).mp (h ▸ ⟨x, hx, rfl⟩)))
      have : DiscreteTopology S_map := DiscreteTopology.of_subset inferInstance hS'
      have hS'_cork : finrank ℤ (tensorLattice L₂ L₁) - finrank ℤ S_map ≤ 3 := by
        rw [finrank_tensorLattice, mul_comm, finrank_map_isometry c S]
        rw [finrank_tensorLattice] at hS_cork
        exact hS_cork
      have : DiscreteTopology (restrictToSpan L₂) := discreteTopology_restrictToSpan L₂
      rw [mul_comm, ← normalizedDet_map_isometry c S]
      exact corank_filtration_step_right L₂ L₁ hL₁0 hss₁ hS' hS'0 hS'_cork
        fun {K} _ _ hMK hM0 hKlt hMcork => ih2 (restrictToSpan L₂) K (by
          rw [finrank_restrictToSpan]
          omega) hMK hM0 hMcork
    · have hss₁_eq : minNormalizedDet L₁ = normalizedDet L₁ :=
        le_antisymm (minNormalizedDet_le_normalizedDet le_rfl hL₁0) (le_of_not_gt hss₁)
      have hss₂_eq : minNormalizedDet L₂ = normalizedDet L₂ :=
        le_antisymm (minNormalizedDet_le_normalizedDet le_rfl hL₂0) (le_of_not_gt hss₂)
      let R₁ := restrictToSpan L₁
      let R₂ := restrictToSpan L₂
      have : DiscreteTopology R₁ := discreteTopology_restrictToSpan L₁
      have : IsZLattice ℝ R₁ := isZLattice_restrictToSpan L₁
      have : DiscreteTopology R₂ := discreteTopology_restrictToSpan L₂
      have : IsZLattice ℝ R₂ := isZLattice_restrictToSpan L₂
      obtain ⟨S', hS'_le, _, hS'_rk, hS'_nd, hS'_bot⟩ :=
        exists_pullback_restrictToSpan_both L₁ L₂ hS
      have hT_rk : finrank ℤ (tensorLattice R₁ R₂) = finrank ℤ (tensorLattice L₁ L₂) := by
        rw [finrank_tensorLattice, finrank_tensorLattice, finrank_restrictToSpan,
          finrank_restrictToSpan]
      rw [← minNormalizedDet_restrictToSpan L₁, ← minNormalizedDet_restrictToSpan L₂, ← hS'_nd]
      exact corank_semistable_isZLattice R₁ R₂
        (by rw [minNormalizedDet_restrictToSpan, normalizedDet_restrictToSpan, hss₁_eq])
        (by rw [minNormalizedDet_restrictToSpan, normalizedDet_restrictToSpan, hss₂_eq])
        hS'_le (mt hS'_bot.mp hS0) (by omega)

private theorem corank_le_three_strong_ind.{u, v} : ∀ n : ℕ, CorankBound.{u, v} n := by
  have h : ∀ n : ℕ, CorankBound.{u, v} n ∧ CorankBound.{v, u} n := by
    intro n
    induction n with
    | zero => exact ⟨corank_zero_step, corank_zero_step⟩
    | succ n ih => exact ⟨corank_succ_step n ih.1 ih.2, corank_succ_step n ih.2 ih.1⟩
  exact fun n => (h n).1

/-- General corank-`≤ 3` tensor-product sublattice lower bound (arbitrary-rank extension of
[deShalitParzanchevski2012] §1.5 eq. (1.32), `arXiv:1211.3454v1`, pp. 6–7): for any discrete
lattices `L₁, L₂` of arbitrary finite ranks and any nonzero sublattice `S ≤ tensorLattice L₁ L₂`
of corank `finrank ℤ (tensorLattice L₁ L₂) - finrank ℤ S ≤ 3` (including every saturated
torsion-free-quotient sublattice of corank `≤ 3`),
`minNormalizedDet L₁ * minNormalizedDet L₂ ≤ normalizedDet S`. -/
theorem normalizedDet_tensorLattice_sublattice_le_of_corank_le_three
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂]
    {S : Submodule ℤ (E₁ ⊗[ℝ] E₂)} (hS : S ≤ tensorLattice L₁ L₂)
    (hS0 : S ≠ ⊥) (hS_cork : finrank ℤ (tensorLattice L₁ L₂) - finrank ℤ S ≤ 3) :
    minNormalizedDet L₁ * minNormalizedDet L₂ ≤ normalizedDet S :=
  corank_le_three_strong_ind (finrank ℤ L₁ + finrank ℤ L₂) L₁ L₂ le_rfl hS hS0 hS_cork

/-- Corank-`≤ 3` duality corollary for semistable tensor products
([deShalitParzanchevski2012] §1.5 eq. (1.32), `arXiv:1211.3454v1`, pp. 6–7, in multiplicative
slope coordinates `nd L = exp (-μ(L))`): if `L₁, L₂` are semistable discrete lattices of
arbitrary finite ranks (`minNormalizedDet Lᵢ = normalizedDet Lᵢ`) and `S ≤ tensorLattice L₁ L₂`
is a nonzero sublattice of corank `finrank ℤ (tensorLattice L₁ L₂) - finrank ℤ S ≤ 3` (in
particular any saturated sublattice whose quotient is torsion-free of rank `≤ 3`), then
`normalizedDet (tensorLattice L₁ L₂) ≤ normalizedDet S` (equivalently `μ(S) ≤ μ(L₁ ⊗ L₂)`). -/
theorem normalizedDet_tensorLattice_le_of_corank_le_three
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂]
    (hss₁ : minNormalizedDet L₁ = normalizedDet L₁)
    (hss₂ : minNormalizedDet L₂ = normalizedDet L₂)
    {S : Submodule ℤ (E₁ ⊗[ℝ] E₂)} (hS : S ≤ tensorLattice L₁ L₂)
    (hS0 : S ≠ ⊥) (hS_cork : finrank ℤ (tensorLattice L₁ L₂) - finrank ℤ S ≤ 3) :
    normalizedDet (tensorLattice L₁ L₂) ≤ normalizedDet S := by
  have hT0 : tensorLattice L₁ L₂ ≠ ⊥ := fun h => hS0 (le_bot_iff.mp (h ▸ hS))
  have hL₁0 : L₁ ≠ ⊥ := fun h => hT0 (by rw [h, tensorLattice_bot_left])
  have hL₂0 : L₂ ≠ ⊥ := fun h => hT0 (by rw [h, tensorLattice_bot_right])
  rw [normalizedDet_tensorLattice hL₁0 hL₂0, ← hss₁, ← hss₂]
  exact normalizedDet_tensorLattice_sublattice_le_of_corank_le_three L₁ L₂ hS hS0 hS_cork

end CorankDuality

section Examples

private example :
    2 * ((1 : Matrix (Fin 3) (Fin 3) ℤ) ⊙ 1).det =
      2 * (∏ i : Fin 3, (1 : Matrix (Fin 3) (Fin 3) ℤ) i i) * 1 +
        2 * 1 * (∏ i : Fin 3, (1 : Matrix (Fin 3) (Fin 3) ℤ) i i) -
        ∑ i : Fin 3, ((1 : Matrix (Fin 3) (Fin 3) ℤ) i i *
          ((1 : Matrix (Fin 3) (Fin 3) ℤ).submatrix i.succAbove i.succAbove).det) *
          ((1 : Matrix (Fin 3) (Fin 3) ℤ) i i *
            ((1 : Matrix (Fin 3) (Fin 3) ℤ).submatrix i.succAbove i.succAbove).det) +
        ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
          ((1 : Matrix (Fin 3) (Fin 3) ℤ) i i *
            ((1 : Matrix (Fin 3) (Fin 3) ℤ).submatrix i.succAbove i.succAbove).det) *
            ((1 : Matrix (Fin 3) (Fin 3) ℤ) j j *
              ((1 : Matrix (Fin 3) (Fin 3) ℤ).submatrix j.succAbove j.succAbove).det) -
        (∑ i : Fin 3, (1 : Matrix (Fin 3) (Fin 3) ℤ) i i *
          ((1 : Matrix (Fin 3) (Fin 3) ℤ).submatrix i.succAbove i.succAbove).det) * 1 -
        1 * (∑ i : Fin 3, (1 : Matrix (Fin 3) (Fin 3) ℤ) i i *
          ((1 : Matrix (Fin 3) (Fin 3) ℤ).submatrix i.succAbove i.succAbove).det) + 1 * 1 := by
  simpa only [Matrix.det_one] using two_mul_det_hadamard_fin_three
    (G := (1 : Matrix (Fin 3) (Fin 3) ℤ)) (H := 1) Matrix.isSymm_one Matrix.isSymm_one

private example :
    let e := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    let L := Submodule.span ℤ (Set.range e)
    let S := Submodule.span ℤ
      (Set.range ![e 0 ⊗ₜ[ℝ] e 0, e 0 ⊗ₜ[ℝ] e 1, e 1 ⊗ₜ[ℝ] e 0])
    minNormalizedDet L * minNormalizedDet L ≤ normalizedDet S ∧
      finrank ℤ S = 3 ∧ finrank ℤ (tensorLattice L L) - finrank ℤ S = 1 := by
  intro e L S
  have : DiscreteTopology L := discreteTopology_span_int e.linearIndependent
  let u : Fin 3 → EuclideanSpace ℝ (Fin 2) ⊗[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ![e 0 ⊗ₜ[ℝ] e 0, e 0 ⊗ₜ[ℝ] e 1, e 1 ⊗ₜ[ℝ] e 0]
  have hu_li : LinearIndependent ℝ u := by
    have hli_all := (e.tensorProduct e).linearIndependent
    have hmap : u = (e.tensorProduct e) ∘ ![(0, 0), (0, 1), (1, 0)] := by
      ext i; fin_cases i <;> simp [u, Basis.tensorProduct_apply]
    rw [hmap]
    exact hli_all.comp _ fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all
  have hS_le : S ≤ tensorLattice L L := Submodule.span_le.mpr fun _ ⟨i, hi⟩ => by
    subst hi; fin_cases i <;> exact tmul_mem_tensorLattice
      (Submodule.subset_span ⟨_, rfl⟩) (Submodule.subset_span ⟨_, rfl⟩)
  have : DiscreteTopology (tensorLattice L L) := discreteTopology_tensorLattice L L
  have : DiscreteTopology S := DiscreteTopology.of_subset inferInstance hS_le
  let bL : Basis (Fin 2) ℤ L := Basis.span (e.linearIndependent.restrict_scalars' ℤ)
  have hL_rk : finrank ℤ L = 2 := by rw [finrank_eq_card_basis bL, Fintype.card_fin]
  let bS : Basis (Fin 3) ℤ S := Basis.span (hu_li.restrict_scalars' ℤ)
  have hS_rk : finrank ℤ S = 3 := by rw [finrank_eq_card_basis bS, Fintype.card_fin]
  have hS0 : S ≠ ⊥ := fun h => by rw [h, finrank_bot] at hS_rk; omega
  have h_rk := normalizedDet_tensorLattice_sublattice_le_of_finrank_le_three L L hS_le hS0
    (by omega)
  have _ := normalizedDet_tensorLattice_sublattice_le_of_corank_le_three L L hS_le hS0
    (by rw [finrank_tensorLattice, hL_rk]; omega)
  exact ⟨h_rk, hS_rk, by rw [finrank_tensorLattice, hL_rk, hS_rk]⟩

private example :
    let e := (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
    let L₁ := (2 : ℝ) • Submodule.span ℤ (Set.range e)
    let L₂ := (3 : ℝ) • Submodule.span ℤ (Set.range e)
    let S := tensorLattice L₁ L₂
    normalizedDet (tensorLattice L₁ L₂) ≤ normalizedDet S := by
  intro e L₁ L₂ S
  let L₀ := Submodule.span ℤ (Set.range e)
  have : DiscreteTopology L₀ := discreteTopology_span_int e.linearIndependent
  have : DiscreteTopology L₁ := discreteTopology_smul L₀ 2
  have : DiscreteTopology L₂ := discreteTopology_smul L₀ 3
  let b₀ : Basis (Fin 1) ℤ L₀ := Basis.span (e.linearIndependent.restrict_scalars' ℤ)
  have hrk₀ : finrank ℤ L₀ = 1 := by rw [finrank_eq_card_basis b₀, Fintype.card_fin]
  have hrk₁ : finrank ℤ L₁ = 1 := by rw [finrank_smul L₀ (by norm_num), hrk₀]
  have hrk₂ : finrank ℤ L₂ = 1 := by rw [finrank_smul L₀ (by norm_num), hrk₀]
  have hss₁ : minNormalizedDet L₁ = normalizedDet L₁ :=
    (normalizedDet_eq_minimum_of_finrank_eq_one hrk₁).2
  have hss₂ : minNormalizedDet L₂ = normalizedDet L₂ :=
    (normalizedDet_eq_minimum_of_finrank_eq_one hrk₂).2
  have : DiscreteTopology (tensorLattice L₁ L₂) := discreteTopology_tensorLattice L₁ L₂
  have hS_rk : finrank ℤ (tensorLattice L₁ L₂) = 1 := by rw [finrank_tensorLattice, hrk₁, hrk₂]
  have hS0 : S ≠ ⊥ := fun h => by
    change tensorLattice L₁ L₂ = ⊥ at h
    rw [h, finrank_bot] at hS_rk
    omega
  have h1 := normalizedDet_tensorLattice_le_of_finrank_le_three L₁ L₂ hss₁ hss₂ le_rfl hS0
    (by omega)
  have _ := normalizedDet_tensorLattice_le_of_corank_le_three L₁ L₂ hss₁ hss₂ le_rfl hS0
    (by omega)
  exact h1

end Examples

end Cslib.ForMathlib.ZLattice
