/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Lattice.Minimum
import CslibFrontier.Foundations.Analysis.Lattice.Dual
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Covering radius of a lattice

For a `ℤ`-submodule `L` of a real normed space `E`, the *covering radius* `μ(L)`
(`Cslib.ForMathlib.ZLattice.coveringRadius`) is the supremum of the distances
`Metric.infDist u (L : Set E)` over `u : E` ([Banaszczyk1993], Introduction, pp. 625–626).

When `E` is finite-dimensional and `L` is a full-rank discrete lattice
(`[DiscreteTopology L] [IsZLattice ℝ L]`), the periodic continuous function `u ↦ d(u, L)` has
compact nonempty range (`IsZLattice.isCompact_range_of_periodic`), so `μ(L)` is finite, bounds
`Metric.infDist u (L : Set E)` for every `u`, and is attained by some `u : E`
(`coveringRadius_le_iff`, `exists_infDist_eq_coveringRadius`). Moreover `μ(L)` is positive in
positive dimension (`coveringRadius_pos`), scales homogeneously (`coveringRadius_smul`), and
satisfies `λ₁(L) / 2 ≤ μ(L) ≤ (n / 2) λ_n(L)` (`half_mul_minimum_le_coveringRadius`,
`coveringRadius_le_half_finrank_mul_successiveMinimum`), with exact equality `μ(L) = λ₁(L) / 2` in
dimension `1` (`coveringRadius_eq_half_mul_minimum_of_finrank_eq_one`) and the sharp reduced-pair
bound `μ(L) ≤ ‖w_perp‖ / √2` in dimension `2` (`coveringRadius_le_div_sqrt_two_of_finrank_eq_two`).

## Main definitions

* `Cslib.ForMathlib.ZLattice.coveringRadius`: the covering radius `μ(L)` of a `ℤ`-submodule.

## Main results

* `Cslib.ForMathlib.ZLattice.coveringRadius_nonneg`: nonnegativity of `μ(L)`.
* `Cslib.ForMathlib.ZLattice.infDist_le_coveringRadius` and
  `Cslib.ForMathlib.ZLattice.coveringRadius_le_iff`: upper bound characterization for full-rank
  discrete lattices.
* `Cslib.ForMathlib.ZLattice.exists_infDist_eq_coveringRadius`: attainment of `μ(L)`.
* `Cslib.ForMathlib.ZLattice.lt_coveringRadius_iff`: existence of a point at distance strictly
  above `r < μ(L)`.
* `Cslib.ForMathlib.ZLattice.coveringRadius_pos`: strict positivity in positive dimension.
* `Cslib.ForMathlib.ZLattice.coveringRadius_smul`: scaling `μ(c • L) = |c| * μ(L)` for `c ≠ 0`.
* `Cslib.ForMathlib.ZLattice.half_mul_minimum_le_coveringRadius` and
  `Cslib.ForMathlib.ZLattice.coveringRadius_le_half_finrank_mul_successiveMinimum`: comparison with
  the first and last successive minima.
* `Cslib.ForMathlib.ZLattice.coveringRadius_eq_half_mul_minimum_of_finrank_eq_one`: exact formula
  `μ(L) = λ₁(L) / 2` in dimension `1`.
* `Cslib.ForMathlib.ZLattice.coveringRadius_le_div_sqrt_two_of_finrank_eq_two`: dimension-`2`
  Lagrange-reduced pair bound `μ(L) ≤ ‖w_perp‖ / √2`.

## References

* [W. Banaszczyk, *New Bounds in Some Transference Theorems in the Geometry of
  Numbers*][Banaszczyk1993], *Mathematische Annalen* 296(4), 625–635, 1993 (pp. 625–626).
-/

public section

noncomputable section

open Module Metric
open scoped Pointwise RealInnerProductSpace

open ZLattice

namespace Cslib.ForMathlib.ZLattice

section Basic

variable {E : Type*} [NormedAddCommGroup E]

/-- The covering radius `μ(L)` of a `ℤ`-submodule `L` of a real normed space `E`:
the supremum of `Metric.infDist u (L : Set E)` over `u : E`. When `L` does not span `E` over `ℝ`
in a nontrivial finite-dimensional space, the distances are unbounded above and `sSup` takes the
default real value `0`; the results below assume `[DiscreteTopology L] [IsZLattice ℝ L]` where
boundedness is needed. -/
def coveringRadius (L : Submodule ℤ E) : ℝ :=
  sSup {d : ℝ | ∃ u : E, d = Metric.infDist u (L : Set E)}

private theorem coveringRadius_eq_sSup_range (L : Submodule ℤ E) :
    coveringRadius L = sSup (Set.range fun u : E ↦ Metric.infDist u (L : Set E)) := by
  have h : {d : ℝ | ∃ u : E, d = Metric.infDist u (L : Set E)} =
      Set.range fun u : E ↦ Metric.infDist u (L : Set E) := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_range, eq_comm]
  rw [coveringRadius, h]

/-- The covering radius is always nonnegative. -/
theorem coveringRadius_nonneg (L : Submodule ℤ E) : 0 ≤ coveringRadius L :=
  Real.sSup_nonneg fun _ ⟨_, hu⟩ ↦ hu ▸ Metric.infDist_nonneg

/-- In dimension zero (`Subsingleton E`), the covering radius is `0`. -/
theorem coveringRadius_eq_zero_of_subsingleton [Subsingleton E] (L : Submodule ℤ E) :
    coveringRadius L = 0 := by
  rw [coveringRadius_eq_sSup_range]
  have hr : (Set.range fun u : E ↦ Metric.infDist u (L : Set E)) = {0} := by
    refine Set.eq_singleton_iff_nonempty_unique_mem.mpr ⟨⟨_, 0, rfl⟩, ?_⟩
    rintro _ ⟨u, rfl⟩
    rw [Subsingleton.elim u 0]
    exact Metric.infDist_zero_of_mem L.zero_mem
  rw [hr, csSup_singleton]

/-- Any uniform upper bound on `Metric.infDist u (L : Set E)` bounds `coveringRadius L`. -/
theorem coveringRadius_le_of_forall_infDist_le (L : Submodule ℤ E) {r : ℝ}
    (h : ∀ u : E, Metric.infDist u (L : Set E) ≤ r) : coveringRadius L ≤ r := by
  rw [coveringRadius_eq_sSup_range]
  exact csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr h)

end Basic

section FullRank

private theorem infDist_add_mem {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E)
    (z : E) {w : E} (hw : w ∈ L) :
    Metric.infDist (z + w) (L : Set E) = Metric.infDist z (L : Set E) := by
  have hne : (L : Set E).Nonempty := ⟨0, L.zero_mem⟩
  refine le_antisymm ((Metric.le_infDist hne).mpr fun v hv ↦ ?_)
    ((Metric.le_infDist hne).mpr fun v hv ↦ ?_)
  · refine (Metric.infDist_le_dist_of_mem (L.add_mem hv hw)).trans_eq ?_
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub]
  · refine (Metric.infDist_le_dist_of_mem (L.sub_mem hv hw)).trans_eq ?_
    rw [dist_eq_norm, dist_eq_norm, sub_sub_eq_add_sub, add_sub_right_comm]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem isCompact_range_infDist (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    IsCompact (Set.range fun u : E ↦ Metric.infDist u (L : Set E)) :=
  IsZLattice.isCompact_range_of_periodic L _ (Metric.continuous_infDist_pt _)
    fun z _ hw ↦ infDist_add_mem L z hw

/-- Every vector's distance to a full-rank discrete lattice is at most its covering radius. -/
theorem infDist_le_coveringRadius (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (u : E) : Metric.infDist u (L : Set E) ≤ coveringRadius L := by
  rw [coveringRadius_eq_sSup_range]
  exact le_csSup (isCompact_range_infDist L).bddAbove (Set.mem_range_self u)

/-- A full-rank discrete lattice has covering radius at most `r` iff every vector lies within
distance `r` of the lattice. -/
theorem coveringRadius_le_iff (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {r : ℝ} :
    coveringRadius L ≤ r ↔ ∀ u : E, Metric.infDist u (L : Set E) ≤ r :=
  ⟨fun h u ↦ (infDist_le_coveringRadius L u).trans h, coveringRadius_le_of_forall_infDist_le L⟩

/-- The covering radius of a full-rank discrete lattice is attained at some point of `E`. -/
theorem exists_infDist_eq_coveringRadius (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ u : E, Metric.infDist u (L : Set E) = coveringRadius L := by
  rw [coveringRadius_eq_sSup_range]
  exact (isCompact_range_infDist L).sSup_mem (Set.range_nonempty _)

/-- A real `r` is strictly below `coveringRadius L` iff some vector lies at distance strictly
greater than `r` from `L`. -/
theorem lt_coveringRadius_iff (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {r : ℝ} :
    r < coveringRadius L ↔ ∃ u : E, r < Metric.infDist u (L : Set E) := by
  simp only [← not_le, coveringRadius_le_iff, not_forall]

/-- The covering radius of a full-rank discrete lattice in positive dimension is strictly
positive. -/
theorem coveringRadius_pos [Nontrivial E] (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] : 0 < coveringRadius L := by
  have hnpos : 0 < finrank ℝ E := Module.finrank_pos
  have : Nonempty (Free.ChooseBasisIndex ℤ L) := by
    rw [← Fintype.card_pos_iff, ← finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L]
    exact hnpos
  let b := Free.chooseBasis ℤ L
  let i₀ : Free.ChooseBasisIndex ℤ L := Classical.arbitrary _
  let u : E := (1 / 2 : ℝ) • (b i₀ : E)
  have hu : u ∉ L := by
    intro huL
    have hcoeff : (b.ofZLatticeBasis ℝ L).repr u i₀ = (b.repr ⟨u, huL⟩ i₀ : ℝ) := by
      simpa only using b.ofZLatticeBasis_repr_apply ℝ L ⟨u, huL⟩ i₀
    have hhalf : (b.ofZLatticeBasis ℝ L).repr u i₀ = 1 / 2 := by
      rw [show u = (1 / 2 : ℝ) • b.ofZLatticeBasis ℝ L i₀ from by
        simp only [u, b.ofZLatticeBasis_apply ℝ L i₀]]
      rw [map_smul, FunLike.coe_smul, Pi.smul_apply, Basis.repr_self, Finsupp.single_eq_same,
        smul_eq_mul, mul_one]
    rw [hhalf] at hcoeff
    have hfr := congrArg Int.fract hcoeff
    rw [Int.fract_intCast, Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩] at hfr
    norm_num at hfr
  have hclosed : IsClosed (L : Set E) := L.toAddSubgroup.isClosed_of_discreteTopology
  have hpos : 0 < Metric.infDist u (L : Set E) :=
    (hclosed.notMem_iff_infDist_pos ⟨0, L.zero_mem⟩).mp hu
  exact hpos.trans_le (infDist_le_coveringRadius L u)

/-- A larger `ℤ`-submodule has smaller or equal covering radius. -/
theorem coveringRadius_anti {L₁ L₂ : Submodule ℤ E} [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    (h : L₁ ≤ L₂) : coveringRadius L₂ ≤ coveringRadius L₁ :=
  coveringRadius_le_of_forall_infDist_le L₂ fun u ↦
    (Metric.infDist_le_infDist_of_subset h ⟨0, L₁.zero_mem⟩).trans (infDist_le_coveringRadius L₁ u)

end FullRank

section Scaling

/-- Scaling a `ℤ`-submodule by a nonzero real scalar `c` scales its covering radius by `|c|`. -/
theorem coveringRadius_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℤ E) {c : ℝ} (hc : c ≠ 0) :
    coveringRadius (c • L) = |c| * coveringRadius L := by
  have habs : 0 < |c| := abs_pos.mpr hc
  have hinf (u : E) : Metric.infDist (c • u) ((c • L : Submodule ℤ E) : Set E) =
      |c| * Metric.infDist u (L : Set E) := by
    have hneL : (L : Set E).Nonempty := ⟨0, L.zero_mem⟩
    have hne_cL : ((c • L : Submodule ℤ E) : Set E).Nonempty := ⟨0, (c • L).zero_mem⟩
    refine le_antisymm ?_ ?_
    · refine le_of_mul_le_mul_left ?_ (inv_pos.mpr habs)
      rw [← mul_assoc, inv_mul_cancel₀ habs.ne', one_mul]
      refine (Metric.le_infDist hneL).mpr fun v hv ↦ ?_
      have hcv : c • v ∈ (c • L : Submodule ℤ E) :=
        (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨v, hv, rfl⟩
      have hle := Metric.infDist_le_dist_of_mem hcv (x := c • u)
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, ← dist_eq_norm] at hle
      calc
        |c|⁻¹ * Metric.infDist (c • u) ((c • L : Submodule ℤ E) : Set E)
          ≤ |c|⁻¹ * (|c| * dist u v) := mul_le_mul_of_nonneg_left hle (inv_pos.mpr habs).le
        _ = dist u v := by rw [← mul_assoc, inv_mul_cancel₀ habs.ne', one_mul]
    · exact (Metric.le_infDist hne_cL).mpr fun w hw ↦ by
        obtain ⟨v, hv, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hw
        rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
        exact mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem hv) habs.le
  have hset : (Set.range fun w : E ↦ Metric.infDist w ((c • L : Submodule ℤ E) : Set E)) =
      |c| • (Set.range fun u : E ↦ Metric.infDist u (L : Set E)) := by
    ext r
    simp only [Set.mem_range, Set.mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨Metric.infDist (c⁻¹ • w) (L : Set E), ⟨c⁻¹ • w, rfl⟩, ?_⟩
      have hw := (hinf (c⁻¹ • w)).symm
      rwa [smul_inv_smul₀ hc] at hw
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨c • u, hinf u⟩
  rw [coveringRadius_eq_sSup_range, coveringRadius_eq_sSup_range, hset,
    Real.sSup_smul_of_nonneg habs.le, smul_eq_mul]

end Scaling

section MinimaComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Half the first minimum lower-bounds the covering radius of any full-rank discrete lattice:
`λ₁(L) / 2 ≤ μ(L)`. -/
theorem half_mul_minimum_le_coveringRadius (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] : minimum L / 2 ≤ coveringRadius L := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have hL : L = ⊥ := Subsingleton.elim L ⊥
    rw [hL, minimum_bot, coveringRadius_eq_zero_of_subsingleton, zero_div]
  · have : ProperSpace E := FiniteDimensional.proper ℝ E
    obtain ⟨v, hvL, hv0, hvnorm⟩ := exists_norm_eq_minimum (ZLattice.ne_bot L)
    let u : E := (1 / 2 : ℝ) • v
    have hinf : minimum L / 2 ≤ Metric.infDist u (L : Set E) := by
      refine (Metric.le_infDist ⟨0, L.zero_mem⟩).mpr fun w hw ↦ ?_
      by_cases hvw : v - (2 : ℤ) • w = 0
      · have hw0 : w ≠ 0 := fun h0 ↦ hv0 (by simpa [h0] using sub_eq_zero.mp hvw)
        have h2w : v = (2 : ℝ) • w := by
          simpa only [← Int.cast_smul_eq_zsmul ℝ, Int.cast_ofNat] using sub_eq_zero.mp hvw
        have hle := minimum_le_norm hw hw0
        have hnorm_v : ‖v‖ = 2 * ‖w‖ := by
          rw [h2w, norm_smul, Real.norm_eq_abs, abs_of_pos zero_lt_two]
        linarith [minimum_pos (ZLattice.ne_bot L)]
      · have hle := minimum_le_norm (L.sub_mem hvL (L.smul_mem 2 hw)) hvw
        have h2 : v - (2 : ℤ) • w = (2 : ℝ) • (u - w) := by
          simp only [u, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_ofNat, smul_sub, smul_smul]
          norm_num
        rw [h2, norm_smul, Real.norm_eq_abs, abs_of_pos zero_lt_two, ← dist_eq_norm] at hle
        linarith
    exact hinf.trans (infDist_le_coveringRadius L u)

/-- Covering radius upper bound via the last successive minimum ([Banaszczyk1993], p. 626):
`μ(L) ≤ (n / 2) * λ_n(L)`. -/
theorem coveringRadius_le_half_finrank_mul_successiveMinimum (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    coveringRadius L ≤ (finrank ℝ E : ℝ) / 2 * successiveMinimum L (finrank ℝ E) := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · rw [coveringRadius_eq_zero_of_subsingleton, finrank_zero_of_subsingleton, Nat.cast_zero,
      zero_div, zero_mul]
  · have : Nonempty (Fin (finrank ℝ E)) := ⟨⟨0, Module.finrank_pos⟩⟩
    obtain ⟨v, hv_li, hvL, hv_norm⟩ :=
      exists_linearIndependent_norm_le_successiveMinimum L (le_refl (finrank ℝ E))
    let b := basisOfLinearIndependentOfCardEqFinrank hv_li (Fintype.card_fin _)
    refine coveringRadius_le_of_forall_infDist_le L fun u ↦ ?_
    let k : Fin (finrank ℝ E) → ℤ := fun i ↦ ⌊b.repr u i + 1 / 2⌋
    let w : E := ∑ i, k i • v i
    have hwL : w ∈ L := L.sum_mem fun i _ ↦ L.smul_mem (k i) (hvL i)
    refine (Metric.infDist_le_dist_of_mem hwL).trans ?_
    have hdiff : u - w = ∑ i, (b.repr u i - (k i : ℝ)) • v i := by
      conv_lhs => rw [← b.sum_repr u]
      simp only [w, b, coe_basisOfLinearIndependentOfCardEqFinrank, ← Int.cast_smul_eq_zsmul ℝ,
        ← Finset.sum_sub_distrib, ← sub_smul]
    rw [dist_eq_norm, hdiff]
    calc
      ‖∑ i, (b.repr u i - (k i : ℝ)) • v i‖
        ≤ ∑ i, ‖(b.repr u i - (k i : ℝ)) • v i‖ := norm_sum_le _ _
      _ = ∑ i, |b.repr u i - (k i : ℝ)| * ‖v i‖ := by simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ _i : Fin (finrank ℝ E), (1 / 2 : ℝ) * successiveMinimum L (finrank ℝ E) := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul ?_ (hv_norm i) (norm_nonneg _) (by norm_num)
          dsimp only [k]
          exact abs_le.mpr ⟨by linarith [Int.floor_le (b.repr u i + 1 / 2)],
            by linarith [Int.lt_floor_add_one (b.repr u i + 1 / 2)]⟩
      _ = (finrank ℝ E : ℝ) / 2 * successiveMinimum L (finrank ℝ E) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

/-- In dimension `1`, the covering radius equals half the first minimum: `μ(L) = λ₁(L) / 2`. -/
theorem coveringRadius_eq_half_mul_minimum_of_finrank_eq_one (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (hn : finrank ℝ E = 1) :
    coveringRadius L = minimum L / 2 := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  refine le_antisymm ?_ (half_mul_minimum_le_coveringRadius L)
  obtain ⟨v, hvL, hv0, hvnorm⟩ := exists_norm_eq_minimum (ZLattice.ne_bot L)
  have hspan : Submodule.span ℝ {v} = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hv0, hn])
  refine coveringRadius_le_of_forall_infDist_le L fun u ↦ ?_
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top : u ∈ _)
  let k : ℤ := ⌊r + 1 / 2⌋
  refine (Metric.infDist_le_dist_of_mem (L.smul_mem k hvL)).trans ?_
  rw [dist_eq_norm, ← Int.cast_smul_eq_zsmul ℝ, ← sub_smul, norm_smul, Real.norm_eq_abs, hvnorm]
  have habs : |r - k| ≤ 1 / 2 := abs_le.mpr
    ⟨by dsimp only [k]; linarith [Int.floor_le (r + 1 / 2)],
      by dsimp only [k]; linarith [Int.lt_floor_add_one (r + 1 / 2)]⟩
  linarith [mul_le_mul_of_nonneg_right habs (minimum_nonneg L)]

end MinimaComparison

section DimensionTwo

private theorem twoD_voronoi_case1 {t a b : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : t - 1 / 2 ≤ b) (hb1 : b ≤ 1 / 2) :
    ∃ j₁ j₂ : ℤ, (1 - t ^ 2) * (a - j₁) ^ 2 + (b - j₂ - j₁ * t) ^ 2 ≤ (1 - t ^ 2) / 2 := by
  by_contra! hgt
  have h1 : (1 - t ^ 2) / 2 < (1 - t ^ 2) * a ^ 2 + b ^ 2 := by
    simpa only [Int.cast_zero, sub_zero, zero_mul] using hgt 0 0
  have h2 : (1 - t ^ 2) / 2 < (1 - t ^ 2) * (a - 1) ^ 2 + (b - t) ^ 2 := by
    simpa only [Int.cast_zero, Int.cast_one, sub_zero, one_mul] using hgt 1 0
  have hwt : (1 - a) * ((1 - t ^ 2) * a ^ 2 + b ^ 2) +
      a * ((1 - t ^ 2) * (a - 1) ^ 2 + (b - t) ^ 2) ≤ (1 - t ^ 2) / 2 := by
    have hlo : (1 - a) * t - 1 / 2 ≤ b - a * t := by nlinarith
    have hhi : b - a * t ≤ 1 / 2 - a * t := by nlinarith
    rcases le_total 0 (b - a * t) with hx | hx
    · have hright : (b - a * t) ^ 2 ≤ (1 / 2 - a * t) ^ 2 := by nlinarith
      have hid : (1 + t) * ((1 - t ^ 2) / 2 - a * (1 - a) - (1 / 2 - a * t) ^ 2) =
          (1 - t) * ((1 + t) * a - 1 / 2) ^ 2 + t * (1 - t - t ^ 2) / 2 := by ring
      have hnn : 0 ≤ (1 - t) * ((1 + t) * a - 1 / 2) ^ 2 + t * (1 - t - t ^ 2) / 2 := by
        nlinarith [sq_nonneg ((1 + t) * a - 1 / 2)]
      have hpos : 0 < 1 + t := by linarith
      nlinarith [show (1 - a) * ((1 - t ^ 2) * a ^ 2 + b ^ 2) +
          a * ((1 - t ^ 2) * (a - 1) ^ 2 + (b - t) ^ 2) = a * (1 - a) + (b - a * t) ^ 2 by ring]
    · have hleft : (b - a * t) ^ 2 ≤ ((1 - a) * t - 1 / 2) ^ 2 := by nlinarith
      have hid : (1 + t) * ((1 - t ^ 2) / 2 - a * (1 - a) - ((1 - a) * t - 1 / 2) ^ 2) =
          (1 - t) * ((1 + t) * (1 - a) - 1 / 2) ^ 2 + t * (1 - t - t ^ 2) / 2 := by ring
      have hnn : 0 ≤ (1 - t) * ((1 + t) * (1 - a) - 1 / 2) ^ 2 + t * (1 - t - t ^ 2) / 2 := by
        nlinarith [sq_nonneg ((1 + t) * (1 - a) - 1 / 2)]
      have hpos : 0 < 1 + t := by linarith
      nlinarith [show (1 - a) * ((1 - t ^ 2) * a ^ 2 + b ^ 2) +
          a * ((1 - t ^ 2) * (a - 1) ^ 2 + (b - t) ^ 2) = a * (1 - a) + (b - a * t) ^ 2 by ring]
  rcases eq_or_lt_of_le ha0 with rfl | ha_pos
  · simp only [sub_zero, one_mul, zero_mul, add_zero] at hwt
    linarith
  · have h1m : (1 - a) * ((1 - t ^ 2) / 2) ≤ (1 - a) * ((1 - t ^ 2) * a ^ 2 + b ^ 2) :=
      mul_le_mul_of_nonneg_left h1.le (by linarith)
    have h2m : a * ((1 - t ^ 2) / 2) < a * ((1 - t ^ 2) * (a - 1) ^ 2 + (b - t) ^ 2) :=
      mul_lt_mul_of_pos_left h2 ha_pos
    linarith

private theorem twoD_voronoi_case2 {t a b : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : -1 / 2 ≤ b) (hb1 : b ≤ t - 1 / 2) :
    ∃ j₁ j₂ : ℤ, (1 - t ^ 2) * (a - j₁) ^ 2 + (b - j₂ - j₁ * t) ^ 2 ≤ (1 - t ^ 2) / 2 := by
  by_contra! hgt
  have h1 : (1 - t ^ 2) / 2 < (1 - t ^ 2) * a ^ 2 + b ^ 2 := by
    simpa only [Int.cast_zero, sub_zero, zero_mul] using hgt 0 0
  have h2 : (1 - t ^ 2) / 2 < (1 - t ^ 2) * (a - 1) ^ 2 + (b + 1 - t) ^ 2 := by
    simpa only [Int.cast_one, Int.cast_neg, sub_neg_eq_add, one_mul] using hgt 1 (-1)
  set s : ℝ := 1 - t
  have hs0 : 1 / 2 ≤ s := by
    dsimp only [s]
    linarith
  have hs1 : s ≤ 1 := by
    dsimp only [s]
    linarith
  have hwt : (1 - a) * ((1 - t ^ 2) * a ^ 2 + b ^ 2) +
      a * ((1 - t ^ 2) * (a - 1) ^ 2 + (b + 1 - t) ^ 2) ≤ (1 - t ^ 2) / 2 := by
    have hlo : -1 / 2 + a * s ≤ b + a * s := by
      dsimp only [s]
      nlinarith
    have hhi : b + a * s ≤ 1 / 2 - (1 - a) * s := by
      dsimp only [s]
      nlinarith
    have hid_sum : (1 - a) * ((1 - t ^ 2) * a ^ 2 + b ^ 2) +
        a * ((1 - t ^ 2) * (a - 1) ^ 2 + (b + 1 - t) ^ 2) =
        a * (1 - a) * (2 * s) + (b + a * s) ^ 2 := by
      dsimp only [s]
      ring
    have h2ms : 0 < 2 - s := by linarith
    have hs_poly : 0 ≤ 3 * s - s ^ 2 - 1 := by nlinarith
    have hs_eq : (1 - t ^ 2) / 2 = s - s ^ 2 / 2 := by
      dsimp only [s]
      ring
    have hbound : a * (1 - a) * (2 * s) + (b + a * s) ^ 2 ≤ s - s ^ 2 / 2 := by
      rcases le_total 0 (b + a * s) with hx | hx
      · have hright : (b + a * s) ^ 2 ≤ (1 / 2 - (1 - a) * s) ^ 2 := by
          simpa only [sq] using mul_le_mul hhi hhi hx (by linarith)
        have hid : (2 - s) * (s - s ^ 2 / 2 - a * (1 - a) * (2 * s) -
            (1 / 2 - (1 - a) * s) ^ 2) =
            s * ((2 - s) * (1 - a) - 1 / 2) ^ 2 + (1 - s) * (3 * s - s ^ 2 - 1) / 2 := by ring
        have hpos : 0 ≤ s * ((2 - s) * (1 - a) - 1 / 2) ^ 2 +
            (1 - s) * (3 * s - s ^ 2 - 1) / 2 :=
          add_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
            (div_nonneg (mul_nonneg (by linarith) hs_poly) zero_le_two)
        have hdiff : 0 ≤ s - s ^ 2 / 2 - a * (1 - a) * (2 * s) - (1 / 2 - (1 - a) * s) ^ 2 :=
          nonneg_of_mul_nonneg_right (hid ▸ hpos) h2ms
        linarith
      · have hneg1 : 0 ≤ -(b + a * s) := neg_nonneg.mpr hx
        have hneg2 : -(b + a * s) ≤ -(-1 / 2 + a * s) := neg_le_neg hlo
        have hleft : (b + a * s) ^ 2 ≤ (-1 / 2 + a * s) ^ 2 := by
          simpa only [sq, neg_mul_neg] using mul_le_mul hneg2 hneg2 hneg1 (hneg1.trans hneg2)
        have hid : (2 - s) * (s - s ^ 2 / 2 - a * (1 - a) * (2 * s) - (-1 / 2 + a * s) ^ 2) =
            s * ((2 - s) * a - 1 / 2) ^ 2 + (1 - s) * (3 * s - s ^ 2 - 1) / 2 := by ring
        have hpos : 0 ≤ s * ((2 - s) * a - 1 / 2) ^ 2 + (1 - s) * (3 * s - s ^ 2 - 1) / 2 :=
          add_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
            (div_nonneg (mul_nonneg (by linarith) hs_poly) zero_le_two)
        have hdiff : 0 ≤ s - s ^ 2 / 2 - a * (1 - a) * (2 * s) - (-1 / 2 + a * s) ^ 2 :=
          nonneg_of_mul_nonneg_right (hid ▸ hpos) h2ms
        linarith
    linarith
  rcases eq_or_lt_of_le ha0 with rfl | ha_pos
  · simp only [sub_zero, one_mul, zero_mul, add_zero] at hwt
    linarith
  · have h1m : (1 - a) * ((1 - t ^ 2) / 2) ≤
        (1 - a) * ((1 - t ^ 2) * a ^ 2 + b ^ 2) := mul_le_mul_of_nonneg_left h1.le (by linarith)
    have h2m : a * ((1 - t ^ 2) / 2) <
        a * ((1 - t ^ 2) * (a - 1) ^ 2 + (b + 1 - t) ^ 2) := mul_lt_mul_of_pos_left h2 ha_pos
    linarith

private theorem coveringRadius_le_div_sqrt_two_of_nonneg
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) (hn : finrank ℝ E = 2)
    {w₁ w₂ w_perp : E} (hw₁ : w₁ ∈ L) (hw₂ : w₂ ∈ L) (hw₂0 : w₂ ≠ 0) (hw_perp0 : w_perp ≠ 0)
    (horth : ⟪w_perp, w₂⟫ = 0) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2)
    (hdecomp : w₁ = t • w₂ + w_perp) (hnorm : ‖w₂‖ ≤ ‖w₁‖) :
    coveringRadius L ≤ ‖w_perp‖ / Real.sqrt 2 := by
  have hw₂_pos : 0 < ‖w₂‖ := norm_pos_iff.mpr hw₂0
  have hw_perp_pos : 0 < ‖w_perp‖ := norm_pos_iff.mpr hw_perp0
  have h1t : 0 < 1 - t ^ 2 := by nlinarith
  have hperp_ge : (1 - t ^ 2) * ‖w₂‖ ^ 2 ≤ ‖w_perp‖ ^ 2 := by
    have hsq1 : ‖w₁‖ ^ 2 = t ^ 2 * ‖w₂‖ ^ 2 + ‖w_perp‖ ^ 2 := by
      rw [hdecomp, norm_add_sq_real, real_inner_smul_left, real_inner_comm w_perp w₂, horth,
        mul_zero, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    nlinarith [pow_le_pow_left₀ hw₂_pos.le hnorm 2]
  let e₁ : E := ‖w_perp‖⁻¹ • w_perp
  let e₂ : E := ‖w₂‖⁻¹ • w₂
  have he₁ : ‖e₁‖ = 1 := norm_smul_inv_norm hw_perp0
  have he₂ : ‖e₂‖ = 1 := norm_smul_inv_norm hw₂0
  have he₁₂ : ⟪e₁, e₂⟫ = 0 := by
    simp only [e₁, e₂, inner_smul_left, inner_smul_right, horth, mul_zero]
  refine coveringRadius_le_of_forall_infDist_le L fun u ↦ ?_
  have hu_eq : u = ⟪u, e₁⟫ • e₁ + ⟪u, e₂⟫ • e₂ := by
    let r : E := u - (⟪u, e₁⟫ • e₁ + ⟪u, e₂⟫ • e₂)
    have hr₁ : ⟪r, e₁⟫ = 0 := by
      simp only [r, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_comm e₁ e₂,
        he₁₂, real_inner_self_eq_norm_sq, he₁]
      ring
    have hr₂ : ⟪r, e₂⟫ = 0 := by
      simp only [r, inner_sub_left, inner_add_left, real_inner_smul_left, he₁₂,
        real_inner_self_eq_norm_sq, he₂]
      ring
    let V : Submodule ℝ E := Submodule.span ℝ {e₁, e₂}
    have hV : V = ⊤ := Submodule.eq_top_of_finrank_eq <| le_antisymm (Submodule.finrank_le V) <| by
      have he₁0 : e₁ ≠ 0 := fun h ↦ by simp only [h, norm_zero, zero_ne_one] at he₁
      have he₂_not : e₂ ∉ ℝ ∙ e₁ := fun h ↦ by
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
        have h1 := congrArg (⟪·, e₂⟫) hc
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he₁₂, he₂, mul_zero, one_pow] at h1
        norm_num at h1
      have hlt : ℝ ∙ e₁ < V := lt_of_le_of_ne
        (Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert e₁ {e₂})))
        fun h ↦ he₂_not (h ▸ Submodule.subset_span (Set.mem_insert_of_mem e₁ (Set.mem_singleton _)))
      have h1 : finrank ℝ (ℝ ∙ e₁) = 1 := finrank_span_singleton he₁0
      have hmono := Submodule.finrank_lt_finrank_of_lt hlt
      omega
    have hrV : r ∈ Vᗮ := (Submodule.mem_orthogonal V r).mpr fun y hy ↦ by
      rcases Submodule.mem_span_pair.mp hy with ⟨c₁, c₂, rfl⟩
      rw [real_inner_comm r (c₁ • e₁ + c₂ • e₂), inner_add_right, real_inner_smul_right r e₁ c₁,
        real_inner_smul_right r e₂ c₂, hr₁, hr₂, mul_zero, mul_zero, add_zero]
    rw [hV, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hrV
    exact sub_eq_zero.mp hrV
  let x₁ : ℝ := ⟪u, e₁⟫ / ‖w_perp‖
  let x₂ : ℝ := ⟪u, e₂⟫ / ‖w₂‖
  let k₁ : ℤ := ⌊x₁⌋
  let a : ℝ := x₁ - k₁
  let k₂ : ℤ := ⌊x₂ - k₁ * t + 1 / 2⌋
  let b : ℝ := (x₂ - k₁ * t) - k₂
  have ha0 : 0 ≤ a := sub_nonneg.mpr (Int.floor_le x₁)
  have ha1 : a ≤ 1 := by dsimp only [a]; linarith [Int.lt_floor_add_one x₁]
  have hb0 : -1 / 2 ≤ b := by dsimp only [b]; linarith [Int.floor_le (x₂ - k₁ * t + 1 / 2)]
  have hb1 : b ≤ 1 / 2 := by dsimp only [b]; linarith [Int.lt_floor_add_one (x₂ - k₁ * t + 1 / 2)]
  have hcand : ∃ j₁ j₂ : ℤ,
      (1 - t ^ 2) * (a - j₁) ^ 2 + (b - j₂ - j₁ * t) ^ 2 ≤ (1 - t ^ 2) / 2 := by
    by_cases hbc : t - 1 / 2 ≤ b
    · exact twoD_voronoi_case1 ht0 ht1 ha0 ha1 hbc hb1
    · exact twoD_voronoi_case2 ht0 ht1 ha0 ha1 hb0 (le_of_not_ge hbc)
  obtain ⟨j₁, j₂, hj⟩ := hcand
  let w : E := (k₁ + j₁) • w₁ + (k₂ + j₂) • w₂
  have hwL : w ∈ L := L.add_mem (L.smul_mem _ hw₁) (L.smul_mem _ hw₂)
  refine (Metric.infDist_le_dist_of_mem hwL).trans ?_
  have hdiff : u - w = (a - j₁) • w_perp + (b - j₂ - j₁ * t) • w₂ := by
    rw [hu_eq]
    dsimp only [w, a, b]
    rw [hdecomp]
    simp only [x₁, x₂, e₁, e₂, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_add, smul_add, smul_smul,
      div_eq_mul_inv]
    module
  have hnorm_sq : ‖u - w‖ ^ 2 =
      (a - j₁) ^ 2 * ‖w_perp‖ ^ 2 + (b - j₂ - j₁ * t) ^ 2 * ‖w₂‖ ^ 2 := by
    rw [hdiff, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, horth,
      mul_zero, mul_zero, mul_zero, add_zero, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  have hscaled : (1 - t ^ 2) * ‖u - w‖ ^ 2 ≤ (1 - t ^ 2) * (‖w_perp‖ / Real.sqrt 2) ^ 2 := by
    have h1 : (1 - t ^ 2) * ‖u - w‖ ^ 2 ≤
        ((1 - t ^ 2) * (a - j₁) ^ 2 + (b - j₂ - j₁ * t) ^ 2) * ‖w_perp‖ ^ 2 := by
      rw [hnorm_sq]
      nlinarith [sq_nonneg (b - j₂ - j₁ * t)]
    have h2 : ((1 - t ^ 2) * (a - j₁) ^ 2 + (b - j₂ - j₁ * t) ^ 2) * ‖w_perp‖ ^ 2 ≤
        ((1 - t ^ 2) / 2) * ‖w_perp‖ ^ 2 := mul_le_mul_of_nonneg_right hj (sq_nonneg _)
    rw [div_pow, Real.sq_sqrt zero_le_two]
    linarith [h1.trans h2]
  have hsq_le : ‖u - w‖ ^ 2 ≤ (‖w_perp‖ / Real.sqrt 2) ^ 2 := le_of_mul_le_mul_left hscaled h1t
  rw [dist_eq_norm]
  exact le_of_sq_le_sq hsq_le (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))

/-- In dimension `2`, any reduced lattice pair `w₁, w₂ ∈ L` with `w₁ = t • w₂ + w_perp`,
`w_perp ⊥ w₂`, `|t| ≤ 1 / 2`, and `‖w₂‖ ≤ ‖w₁‖` bounds the covering radius by `‖w_perp‖ / √2`. -/
theorem coveringRadius_le_div_sqrt_two_of_finrank_eq_two
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) (hn : finrank ℝ E = 2)
    {w₁ w₂ w_perp : E} (hw₁ : w₁ ∈ L) (hw₂ : w₂ ∈ L) (hw₂0 : w₂ ≠ 0) (hw_perp0 : w_perp ≠ 0)
    (horth : ⟪w_perp, w₂⟫ = 0) {t : ℝ} (ht : |t| ≤ 1 / 2)
    (hdecomp : w₁ = t • w₂ + w_perp) (hnorm : ‖w₂‖ ≤ ‖w₁‖) :
    coveringRadius L ≤ ‖w_perp‖ / Real.sqrt 2 := by
  rcases abs_le.mp ht with ⟨htlo, hthi⟩
  rcases le_total 0 t with ht0 | ht0
  · exact coveringRadius_le_div_sqrt_two_of_nonneg L hn hw₁ hw₂ hw₂0 hw_perp0 horth ht0 hthi
      hdecomp hnorm
  · exact coveringRadius_le_div_sqrt_two_of_nonneg L hn hw₁ (L.neg_mem hw₂) (neg_ne_zero.mpr hw₂0)
      hw_perp0 (by simpa only [inner_neg_right, neg_eq_zero] using horth) (t := -t)
      (by linarith) (by linarith) (by simpa only [neg_smul, smul_neg, neg_neg] using hdecomp)
      (by simpa only [norm_neg] using hnorm)

end DimensionTwo

end Cslib.ForMathlib.ZLattice
