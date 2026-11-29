/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Topology.Algebra.Affine
import Mathlib.Topology.Separation.Hausdorff

/-!
# A small neighborhood of a finite straight-segment arrangement

A sufficiently small ball about any point avoids every segment of a finite arrangement
that does not contain that point. The proof uses compactness of actual real segments and
finite union. When each pair has at most one interior intersection, all crossings admit
pairwise disjoint closed neighborhoods that also avoid a prescribed finite set of points.
-/

public section

namespace Cslib.Polygonal

/-- A finite family of genuine planar segments has a neighborhood of `z` meeting only
segments that already contain `z`. Degenerate segments are allowed in this general lemma. -/
theorem exists_ball_only_incident_segments {ι : Type*} [Finite ι] (a b : ι → ℂ) (z : ℂ) :
    ∃ ε > 0, ∀ i w, w ∈ Metric.ball z ε → w ∈ segment ℝ (a i) (b i) →
      z ∈ segment ℝ (a i) (b i) := by
  classical
  let K : Set ℂ := ⋃ i, if z ∈ segment ℝ (a i) (b i) then ∅ else segment ℝ (a i) (b i)
  have hc : IsClosed K := by
    apply isClosed_iUnion_of_finite
    intro i
    split_ifs
    · exact isClosed_empty
    · rw [segment_eq_image_lineMap]
      exact (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed
  have hz : z ∈ Kᶜ := by simp [K]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hc.isOpen_compl z hz
  refine ⟨ε, hε, fun i w hw hseg => ?_⟩
  by_contra hzi
  apply hball hw
  exact Set.mem_iUnion.mpr ⟨i, by simpa only [hzi, ↓reduceIte] using hseg⟩

/-- Near a strict interior point of a nondegenerate segment, a point with zero
normalized side coordinate belongs to the segment. -/
theorem exists_ball_subset_segment_of_im_eq_zero {a b : ℂ} (hab : a ≠ b)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    ∃ δ > 0, ∀ z ∈ Metric.ball (AffineMap.lineMap a b t) δ,
      ((z - a) / (b - a)).im = 0 → z ∈ segment ℝ a b := by
  let f (z : ℂ) := (z - a) / (b - a)
  let g (z : ℂ) := (f z).re
  have hn := sub_ne_zero.mpr hab.symm
  have hg : Continuous g := by
    dsimp only [g, f]
    fun_prop
  have hgt : g (AffineMap.lineMap a b t) = t := by
    dsimp only [g, f]
    rw [AffineMap.lineMap_apply_module', add_sub_cancel_right, Complex.real_smul,
      mul_div_cancel_right₀ _ hn, Complex.ofReal_re]
  let U := g ⁻¹' Set.Ioo 0 1
  have hU : IsOpen U := isOpen_Ioo.preimage hg
  have hc : AffineMap.lineMap a b t ∈ U := by
    change g (AffineMap.lineMap a b t) ∈ Set.Ioo 0 1
    rwa [hgt]
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU _ hc
  refine ⟨δ, hδ, fun z hz hside => ?_⟩
  have hgz : g z ∈ Set.Ioo 0 1 := hball hz
  have hreal : (g z : ℂ) = f z :=
    Complex.ext rfl (by simpa only [Complex.ofReal_im] using hside.symm)
  rw [segment_eq_image_lineMap]
  refine ⟨g z, ⟨hgz.1.le, hgz.2.le⟩, ?_⟩
  rw [AffineMap.lineMap_apply_module', Complex.real_smul, hreal]
  exact (congrArg (· + a) (div_mul_cancel₀ (z - a) hn)).trans (sub_add_cancel z a)

/-- At a unique intersection of two nondegenerate segments in both interiors,
the two direction vectors are not real multiples. -/
theorem div_direction_im_ne_zero_of_unique_intersection {a b c d : ℂ} {s t : ℝ}
    (hab : a ≠ b) (hcd : c ≠ d) (hs : s ∈ Set.Ioo 0 1) (ht : t ∈ Set.Ioo 0 1)
    (he : AffineMap.lineMap a b s = AffineMap.lineMap c d t)
    (huniq : (segment ℝ a b ∩ segment ℝ c d).Subsingleton) :
    ((d - c) / (b - a)).im ≠ 0 := by
  intro him
  let k := ((d - c) / (b - a)).re
  have hk : (k : ℂ) = (d - c) / (b - a) := Complex.ext rfl
    (by rw [Complex.ofReal_im, him])
  have hdir : d - c = k • (b - a) := by
    rw [Complex.real_smul, hk, div_mul_cancel₀ _ (sub_ne_zero.mpr hab.symm)]
  let f (r : ℝ) := s + (r - t) * k
  have hf : Continuous f := (continuous_const.add
    ((continuous_id.sub continuous_const).mul continuous_const))
  have hft : f t = s := by simp [f]
  let U := f ⁻¹' Set.Ioo 0 1 ∩ Set.Ioo (0 : ℝ) 1
  have hU : IsOpen U := (isOpen_Ioo.preimage hf).inter isOpen_Ioo
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU t ⟨by rwa [Set.mem_preimage, hft], ht⟩
  let r := t + ε / 2
  have hr : r ∈ U := hball (by
    rw [Metric.mem_ball, Real.dist_eq, show r - t = ε / 2 by dsimp [r]; ring,
      abs_of_pos (half_pos hε)]
    exact half_lt_self hε)
  have heval : AffineMap.lineMap a b (f r) = AffineMap.lineMap c d r := by
    calc
      _ = AffineMap.lineMap a b s + ((r - t) * k) • (b - a) := by
        simp only [f, AffineMap.lineMap_apply_module', add_smul]
        abel
      _ = _ := by
        rw [he, ← smul_smul, ← hdir]
        simp only [AffineMap.lineMap_apply_module', sub_smul]
        abel
  have h₁ : AffineMap.lineMap c d t ∈ segment ℝ a b ∩ segment ℝ c d :=
    ⟨he ▸ lineMap_mem_segment ℝ _ _ ⟨hs.1.le, hs.2.le⟩,
      lineMap_mem_segment ℝ _ _ ⟨ht.1.le, ht.2.le⟩⟩
  have h₂ : AffineMap.lineMap c d r ∈ segment ℝ a b ∩ segment ℝ c d := by
    obtain ⟨hl, hr⟩ : f r ∈ Set.Ioo 0 1 ∧ r ∈ Set.Ioo 0 1 := hr
    exact ⟨heval ▸ lineMap_mem_segment ℝ _ _ ⟨hl.1.le, hl.2.le⟩,
      lineMap_mem_segment ℝ _ _ ⟨hr.1.le, hr.2.le⟩⟩
  have hrt := AffineMap.lineMap_injective ℝ hcd (huniq h₂ h₁)
  dsimp only [r] at hrt
  linarith

/-- The normalized side of a point on a crossing line is its signed parameter
distance from the intersection times the imaginary part of the direction ratio. -/
theorem lineMap_side_eq_mul_of_intersection {a b c d : ℂ} {s t : ℝ}
    (hab : a ≠ b) (he : AffineMap.lineMap a b s = AffineMap.lineMap c d t) (r : ℝ) :
    ((AffineMap.lineMap c d r - a) / (b - a)).im = (r - t) * ((d - c) / (b - a)).im := by
  have hsub : AffineMap.lineMap c d r - a = s • (b - a) + (r - t) • (d - c) := by
    calc
      _ = AffineMap.lineMap c d t - a + (r - t) • (d - c) := by
        simp only [AffineMap.lineMap_apply_module', sub_smul]
        abel
      _ = _ := by rw [← he, AffineMap.lineMap_apply_module', add_sub_cancel_right]
  rw [hsub, add_div, Complex.add_im, Complex.real_smul, Complex.real_smul,
    mul_div_cancel_right₀ _ (sub_ne_zero.mpr hab.symm), mul_div_assoc,
    ← Complex.real_smul, Complex.smul_im, Complex.ofReal_im, zero_add, smul_eq_mul]

/-- Common interior points of two distinct indexed segments of an arrangement. -/
@[expose] def openSegmentCrossings {ι : Type*} (a b : ι → ℂ) : Set ℂ :=
  {z | ∃ i j, i ≠ j ∧ z ∈ openSegment ℝ (a i) (b i) ∧ z ∈ openSegment ℝ (a j) (b j)}

/-- If each distinct pair of segments has at most one interior intersection, the
crossing points are finite. They have pairwise disjoint closed neighborhoods with
positive radii, avoiding the prescribed points and all segments missing their center. -/
theorem exists_openSegment_crossing_neighborhoods {ι : Type*} [Finite ι] (a b : ι → ℂ)
    {S : Set ℂ} (hS : S.Finite) (havoid : Disjoint (openSegmentCrossings a b) S)
    (hpair : ∀ i j, i ≠ j →
      (openSegment ℝ (a i) (b i) ∩ openSegment ℝ (a j) (b j)).Subsingleton) :
    let C := openSegmentCrossings a b
    C.Finite ∧ ∃ ρ : ℂ → ℝ,
      (∀ z ∈ C, 0 < ρ z) ∧ C.PairwiseDisjoint (fun z => Metric.closedBall z (ρ z)) ∧
      ∀ z ∈ C, Disjoint (Metric.closedBall z (ρ z)) S ∧
        ∀ i, z ∉ segment ℝ (a i) (b i) →
          Disjoint (Metric.closedBall z (ρ z)) (segment ℝ (a i) (b i)) := by
  classical
  let C := openSegmentCrossings a b
  let P := {p : ι × ι // p.1 ≠ p.2}
  let T (p : P) := openSegment ℝ (a p.val.1) (b p.val.1) ∩
    openSegment ℝ (a p.val.2) (b p.val.2)
  have hC : C = ⋃ p : P, T p := Set.ext fun z =>
    ⟨fun ⟨i, j, hij, hi, hj⟩ => Set.mem_iUnion.mpr ⟨⟨(i, j), hij⟩, hi, hj⟩, fun hz =>
      let ⟨p, hi, hj⟩ := Set.mem_iUnion.mp hz
      ⟨p.val.1, p.val.2, p.property, hi, hj⟩⟩
  have hfinite : C.Finite := hC ▸ Set.finite_iUnion fun p =>
    (hpair p.val.1 p.val.2 p.property).finite
  obtain ⟨U, hU, hdisj⟩ := hfinite.t2_separation
  have hlocal (z : ℂ) (hz : z ∈ C) : ∃ ε > 0,
      Metric.closedBall z ε ⊆ U z ∧ Disjoint (Metric.closedBall z ε) S ∧
      ∀ i, z ∉ segment ℝ (a i) (b i) →
        Disjoint (Metric.closedBall z ε) (segment ℝ (a i) (b i)) := by
    have : Finite S := hS.to_subtype
    let A : ι ⊕ S → ℂ := Sum.elim a Subtype.val
    let B : ι ⊕ S → ℂ := Sum.elim b Subtype.val
    obtain ⟨η, hη, hseg⟩ := exists_ball_only_incident_segments A B z
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp (hU z).2 z (hU z).1
    let ε := min η δ / 2
    have hm : 0 < min η δ := lt_min hη hδ
    have hsmall : ε < min η δ := half_lt_self hm
    have hball : Metric.closedBall z ε ⊆ Metric.ball z η :=
      Metric.closedBall_subset_ball (hsmall.trans_le (min_le_left η δ))
    refine ⟨ε, half_pos hm,
      (Metric.closedBall_subset_ball (hsmall.trans_le (min_le_right η δ))).trans hsub,
      Set.disjoint_left.mpr ?_, ?_⟩
    · intro w hw hws
      have hzz : z ∈ segment ℝ w w := hseg (Sum.inr ⟨w, hws⟩) w (hball hw)
        (left_mem_segment ℝ w w)
      rw [segment_same, Set.mem_singleton_iff] at hzz
      exact Set.disjoint_left.mp havoid hz (hzz.symm ▸ hws)
    · intro i hi
      exact Set.disjoint_left.mpr fun w hw hs => hi (hseg (Sum.inl i) w (hball hw) hs)
  choose radius hpos hsub havoidPts havoidSegments using hlocal
  let ρ (z : ℂ) := if hz : z ∈ C then radius z hz else 1
  have hρ {z : ℂ} (hz : z ∈ C) : ρ z = radius z hz := dite_eq_left hz
  refine ⟨hfinite, ρ, fun z hz => (hρ hz).symm ▸ hpos z hz, ?_, ?_⟩
  · exact hdisj.mono_on (fun {z} hz => (hρ hz).symm ▸ hsub z hz)
  · intro z hz
    rw [hρ hz]
    exact ⟨havoidPts z hz, havoidSegments z hz⟩

end Cslib.Polygonal
