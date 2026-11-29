/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Path
import CslibFrontier.Foundations.Geometry.Polygonal.CircleGaps
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import CslibFrontier.Foundations.Analysis.Kakutani
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Order.ProjIcc

/-!
# Crossing paths in rectangles, strips and disks

Paths joining opposite pairs of sides of a rectangle intersect. The proof applies
Brouwer's fixed-point theorem to the two path parameters, projected to the unit
square. Extending a path along the bounding lines then rules out reversed endpoint
order for disjoint paths across a strip. In a disk, alternating endpoints force a
crossing by mapping the disk injectively into a square.
For paths from the center to the boundary, their endpoints determine which
boundary points can join in the disk complement.
-/

public section

namespace Cslib

open Set

private theorem eq_zero_of_projIcc_add_eq {u v : ℝ}
    (hleft : u = 0 → 0 ≤ v) (hright : u = 1 → v ≤ 0)
    (hfix : (projIcc 0 1 zero_le_one (u + v) : ℝ) = u) : v = 0 := by
  by_cases hzero : u + v ≤ 0
  · rw [projIcc_eq_zero.mpr hzero] at hfix
    change (0 : ℝ) = u at hfix
    have hv := hleft hfix.symm
    linarith
  by_cases hone : 1 ≤ u + v
  · rw [projIcc_eq_one.mpr hone] at hfix
    change (1 : ℝ) = u at hfix
    have hv := hright hfix.symm
    linarith
  rw [projIcc_of_mem zero_le_one ⟨le_of_not_ge hzero, le_of_not_ge hone⟩] at hfix
  change u + v = u at hfix
  linarith

/-- Two paths in a rectangle joining opposite pairs of sides have a common point.
The first path runs from the left side to the right and the second from bottom to top. -/
theorem exists_eq_of_paths_crossing_rectangle {a b c d : ℝ × ℝ}
    (p : Path a b) (q : Path c d)
    (hp : range p ⊆ Icc a.1 b.1 ×ˢ Icc c.2 d.2)
    (hq : range q ⊆ Icc a.1 b.1 ×ˢ Icc c.2 d.2) :
    ∃ s t : unitInterval, p s = q t := by
  let S := (unitInterval : Set ℝ) ×ˢ (unitInterval : Set ℝ)
  let F (st : ℝ × ℝ) :=
    ((projIcc 0 1 zero_le_one (st.1 + ((q.extend st.2).1 - (p.extend st.1).1)) : ℝ),
      (projIcc 0 1 zero_le_one (st.2 + ((p.extend st.1).2 - (q.extend st.2).2)) : ℝ))
  have hproj : Continuous (fun t : ℝ => (projIcc 0 1 zero_le_one t : ℝ)) :=
    continuous_subtypeVal.comp continuous_projIcc
  have hp' := p.continuous_extend.comp (continuous_fst (X := ℝ) (Y := ℝ))
  have hq' := q.continuous_extend.comp (continuous_snd (X := ℝ) (Y := ℝ))
  have hF : Continuous F :=
    (hproj.comp (continuous_fst.add ((continuous_fst.comp hq').sub
      (continuous_fst.comp hp')))).prodMk
      (hproj.comp (continuous_snd.add ((continuous_snd.comp hp').sub
        (continuous_snd.comp hq'))))
  have hS : Convex ℝ S := (convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)
  have hmaps : MapsTo F S S := by
    intro st _
    exact ⟨(projIcc (0 : ℝ) 1 zero_le_one _).property, (projIcc (0 : ℝ) 1 zero_le_one _).property⟩
  obtain ⟨⟨s, t⟩, hst, hfix⟩ := Brouwer.exists_isFixedPt_of_isCompact_convex
    (show S.Nonempty from ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩⟩)
    (isCompact_Icc.prod isCompact_Icc) hS hmaps hF.continuousOn
  have hps := hp (mem_range_self (⟨s, hst.1⟩ : unitInterval))
  have hqt := hq (mem_range_self (⟨t, hst.2⟩ : unitInterval))
  have h₁ : (q.extend t).1 - (p.extend s).1 = 0 := by
    apply eq_zero_of_projIcc_add_eq (u := s)
    · intro hs
      rw [hs, p.extend_zero, q.extend_apply hst.2]
      exact sub_nonneg.mpr hqt.1.1
    · intro hs
      rw [hs, p.extend_one, q.extend_apply hst.2]
      exact sub_nonpos.mpr hqt.1.2
    · exact congrArg Prod.fst hfix
  have h₂ : (p.extend s).2 - (q.extend t).2 = 0 := by
    apply eq_zero_of_projIcc_add_eq (u := t)
    · intro ht
      rw [ht, q.extend_zero, p.extend_apply hst.1]
      exact sub_nonneg.mpr hps.2.1
    · intro ht
      rw [ht, q.extend_one, p.extend_apply hst.1]
      exact sub_nonpos.mpr hps.2.2
    · exact congrArg Prod.snd hfix
  refine ⟨⟨s, hst.1⟩, ⟨t, hst.2⟩, ?_⟩
  rw [← p.extend_apply hst.1, ← q.extend_apply hst.2]
  exact Prod.ext (sub_eq_zero.mp h₁).symm (sub_eq_zero.mp h₂)

/-- If two paths cross the same horizontal strip and their endpoints occur in
opposite horizontal orders on its two boundary lines, the paths intersect.
The first path meets the boundary lines only at its endpoints. -/
theorem exists_eq_of_paths_crossing_strip {a b c d : ℝ × ℝ}
    (p : Path a b) (q : Path c d) (hc : c.2 = a.2) (hd : d.2 = b.2)
    (hp : ∀ t : unitInterval, (p t).2 ∈ Icc a.2 b.2)
    (hq : ∀ t : unitInterval, (q t).2 ∈ Icc a.2 b.2)
    (hbottom : ∀ t : unitInterval, (p t).2 = a.2 → p t = a)
    (htop : ∀ t : unitInterval, (p t).2 = b.2 → p t = b)
    (hstart : a.1 < c.1) (hfinish : d.1 < b.1) :
    ∃ s t : unitInterval, p s = q t := by
  let X := range (fun t : unitInterval => (p t).1) ∪ range (fun t : unitInterval => (q t).1)
  have hX : IsCompact X :=
    (isCompact_range (continuous_fst.comp p.continuous)).union
      (isCompact_range (continuous_fst.comp q.continuous))
  obtain ⟨l, hl⟩ := hX.bddBelow
  obtain ⟨r, hr⟩ := hX.bddAbove
  have hpx (t : unitInterval) : (p t).1 ∈ Icc l r :=
    ⟨hl (Or.inl (mem_range_self t)), hr (Or.inl (mem_range_self t))⟩
  have hqx (t : unitInterval) : (q t).1 ∈ Icc l r :=
    ⟨hl (Or.inr (mem_range_self t)), hr (Or.inr (mem_range_self t))⟩
  have hlr : l ≤ r := (hpx 0).1.trans (hpx 0).2
  have hab : a.2 ≤ b.2 := by simpa only [p.source] using (hp 0).2
  let L : ℝ × ℝ := (l, b.2)
  let R : ℝ × ℝ := (r, a.2)
  let B := Icc l r ×ˢ Icc a.2 b.2
  have hB : Convex ℝ B := (convex_Icc l r).prod (convex_Icc a.2 b.2)
  have hL : L ∈ B := ⟨left_mem_Icc.mpr hlr, right_mem_Icc.mpr hab⟩
  have hR : R ∈ B := ⟨right_mem_Icc.mpr hlr, left_mem_Icc.mpr hab⟩
  have hpm : range p ⊆ B := by
    rintro _ ⟨t, rfl⟩
    exact ⟨hpx t, hp t⟩
  have hqm : range q ⊆ B := by
    rintro _ ⟨t, rfl⟩
    exact ⟨hqx t, hq t⟩
  have hcd : c ∈ B ∧ d ∈ B :=
    ⟨hqm ⟨0, q.source⟩, hqm ⟨1, q.target⟩⟩
  let Q := ((Path.segment L d).trans q.symm).trans (Path.segment c R)
  have hrange : range Q = (segment ℝ L d ∪ range q) ∪ segment ℝ c R := by
    rw [show Q = ((Path.segment L d).trans q.symm).trans (Path.segment c R) from rfl,
      Path.trans_range, Path.trans_range, Path.range_segment, Path.range_segment, Path.symm_range]
  have hQm : range Q ⊆ B := by
    rw [hrange]
    exact union_subset (union_subset (hB.segment_subset hL hcd.2) hqm)
      (hB.segment_subset hcd.1 hR)
  obtain ⟨u, t, he⟩ := exists_eq_of_paths_crossing_rectangle Q p hQm hpm
  have hz : p t ∈ range Q := ⟨u, he⟩
  rw [hrange] at hz
  rcases hz with (hz | hz) | hz
  · have hld : l ≤ d.1 := hcd.2.1.1
    have hsub : segment ℝ L d ⊆ Iic d.1 ×ˢ {b.2} :=
      ((convex_Iic d.1).prod (convex_singleton b.2)).segment_subset
        ⟨hld, rfl⟩ ⟨le_rfl, hd⟩
    have hm := hsub hz
    have hpt := htop t (mem_singleton_iff.mp hm.2)
    exact (hfinish.not_ge (hpt ▸ hm.1)).elim
  · obtain ⟨v, hv⟩ := hz
    exact ⟨t, v, hv.symm⟩
  · have hcr : c.1 ≤ r := hcd.1.1.2
    have hsub : segment ℝ c R ⊆ Ici c.1 ×ˢ {a.2} :=
      ((convex_Ici c.1).prod (convex_singleton a.2)).segment_subset
        ⟨le_rfl, hc⟩ ⟨hcr, rfl⟩
    have hm := hsub hz
    have hpt := hbottom t (mem_singleton_iff.mp hm.2)
    exact (hstart.not_ge (hpt ▸ hm.1)).elim

end Cslib

namespace Cslib.Polygonal

open Set

open scoped RealInnerProductSpace in
/-- Two paths in a closed disk intersect when their four distinct endpoints
alternate on its boundary circle. -/
theorem exists_eq_of_paths_in_closedBall_of_alternates {z a b c d : ℂ} {r : ℝ}
    (ha : a ∈ Metric.sphere z r) (hb : b ∈ Metric.sphere z r)
    (hc : c ∈ Metric.sphere z r) (hd : d ∈ Metric.sphere z r)
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (hcb : c ≠ b) (had : a ≠ d) (hdb : d ≠ b)
    (halt : Xor (sbtw ((a - z).arg : Real.Angle) ((c - z).arg : Real.Angle)
        ((b - z).arg : Real.Angle))
      (sbtw ((a - z).arg : Real.Angle) ((d - z).arg : Real.Angle) ((b - z).arg : Real.Angle)))
    (p : Path a b) (q : Path c d)
    (hp : Set.range p ⊆ Metric.closedBall z r) (hq : Set.range q ⊆ Metric.closedBall z r) :
    ∃ i j : unitInterval, p i = q j := by
  obtain ⟨o, hoab, hocd⟩ :=
    (circle_chord_inter_iff_alternates ha hb hc hd hab hcd hac hcb had hdb).mpr halt
  have hr₀ : 0 ≤ r := Metric.mem_sphere.mp ha ▸ dist_nonneg
  have hr : 0 < r := hr₀.lt_of_ne fun he =>
    hab ((dist_eq_zero.mp ((Metric.mem_sphere.mp ha).trans he.symm)).trans
      (dist_eq_zero.mp ((Metric.mem_sphere.mp hb).trans he.symm)).symm)
  have ho : o ∈ Metric.ball z r := by
    rw [← interior_closedBall z hr.ne']
    exact (strictConvex_closedBall ℝ z r).openSegment_subset
      (Metric.sphere_subset_closedBall ha) (Metric.sphere_subset_closedBall hb) hab hoab
  obtain ⟨s, hs, hso⟩ := openSegment_eq_image_lineMap ℝ a b ▸ hoab
  obtain ⟨t, ht, hto⟩ := openSegment_eq_image_lineMap ℝ c d ▸ hocd
  let D := Metric.closedBall z r
  -- Normalize the two coordinates by the same affine function at the chord intersection.
  let L (w : ℂ) : ℂ →ᵃ[ℝ] ℝ := AffineMap.const ℝ ℂ (r ^ 2) -
    (innerₗ ℂ (w - z)).toAffineMap.comp (AffineMap.id ℝ ℂ - AffineMap.const ℝ ℂ z)
  have hL (u w : ℂ) : L w u = r ^ 2 - ⟪w - z, u - z⟫ := rfl
  have hnorm {w : ℂ} (hw : w ∈ D) : ‖w - z‖ ≤ r := by
    simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hw
  have hnonneg {u w : ℂ} (hu : u ∈ D) (hw : w ∈ D) : 0 ≤ L w u := by
    rw [hL, sub_nonneg, pow_two]
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul (hnorm hw) (hnorm hu) (norm_nonneg _) hr.le)
  have hpos {w : ℂ} (hw : w ∈ D) : 0 < L w o := by
    rw [hL, sub_pos, pow_two]
    have ho' : ‖o - z‖ < r := by simpa only [dist_eq_norm] using Metric.mem_ball.mp ho
    exact (real_inner_le_norm _ _).trans_lt <|
      (mul_le_mul_of_nonneg_right (hnorm hw) (norm_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_left ho' hr)
  have hzero {w : ℂ} (hw : w ∈ Metric.sphere z r) : L w w = 0 := by
    have hw' : ‖w - z‖ = r := by simpa only [dist_eq_norm] using Metric.mem_sphere.mp hw
    rw [hL, real_inner_self_eq_norm_sq, hw', sub_self]
  have hblend {u v : ℂ} {k : ℝ} (hk : AffineMap.lineMap u v k = o) (w : ℂ) :
      L w o = (1 - k) * L w u + k * L w v := by
    rw [← hk, (L w).apply_lineMap, AffineMap.lineMap_apply_ring]
  let f (u : ℂ) (k : ℝ) (w : ℂ) := (1 - k) * L w u / L w o
  have hcoord {u v : ℂ} {k : ℝ} (hu : u ∈ Metric.sphere z r)
      (hv : v ∈ Metric.sphere z r) (hk : k ∈ Set.Ioo 0 1)
      (hko : AffineMap.lineMap u v k = o) :
      Set.MapsTo (f u k) D unitInterval ∧ f u k u = 0 ∧ f u k v = 1 := by
    have hus := Metric.sphere_subset_closedBall hu
    have hvs := Metric.sphere_subset_closedBall hv
    refine ⟨fun w hw => ⟨div_nonneg (mul_nonneg (sub_nonneg.mpr hk.2.le)
      (hnonneg hus hw)) (hpos hw).le, (div_le_one (hpos hw)).mpr ?_⟩, ?_, ?_⟩
    · rw [hblend hko w]
      exact le_add_of_nonneg_right (mul_nonneg hk.1.le (hnonneg hvs hw))
    · simp [f, hzero hu]
    · have he : L v o = (1 - k) * L v u := by rw [hblend hko v, hzero hv, mul_zero, add_zero]
      exact (div_eq_one_iff_eq (hpos hvs).ne').mpr he.symm
  obtain ⟨hf₁, ha₀, hb₁⟩ := hcoord ha hb hs hso
  obtain ⟨hf₂, hc₀, hd₁⟩ := hcoord hc hd ht hto
  let F (w : ℂ) := (f a s w, f c t w)
  have hcontinuousL (u : ℂ) : Continuous (fun w => L w u) :=
    continuous_const.sub ((continuous_id.sub continuous_const).inner (𝕜 := ℝ) continuous_const)
  have hf (u : ℂ) (k : ℝ) : ContinuousOn (f u k) D :=
    (continuous_const.mul (hcontinuousL u)).continuousOn.div (hcontinuousL o).continuousOn
      (fun _ hw => (hpos hw).ne')
  have hF : ContinuousOn F D := (hf a s).prodMk (hf c t)
  have hinj : Set.InjOn F D := by
    -- The two coordinates determine the affine functions up to a common scalar.
    intro u hu v hv he
    let factor := L u o / L v o
    have hscaleO : L u o = factor * L v o := (div_mul_cancel₀ _ (hpos hv).ne').symm
    have scale {w : ℂ} {k : ℝ} (hk : k < 1) (heq : f w k u = f w k v) :
        L u w = factor * L v w := by
      dsimp only [f] at heq
      rw [mul_div_assoc, mul_div_assoc] at heq
      have heq' := (div_eq_div_iff (hpos hu).ne' (hpos hv).ne').mp
        (mul_left_cancel₀ (sub_ne_zero.mpr hk.ne') heq)
      rw [hscaleO, ← mul_assoc] at heq'
      exact (mul_right_cancel₀ (hpos hv).ne' heq').trans (mul_comm _ _)
    have hscaleA := scale hs.2 (congrArg Prod.fst he)
    have hscaleC := scale ht.2 (congrArg Prod.snd he)
    have hscaleB : L u b = factor * L v b := by
      have heq := hscaleO
      rw [hblend hso u, hblend hso v, hscaleA, mul_add] at heq
      have heq' : s * (L u b - factor * L v b) = 0 := by linear_combination heq
      exact sub_eq_zero.mp ((mul_eq_zero.mp heq').resolve_left hs.1.ne')
    have hcos : EuclideanGeometry.Cospherical (Metric.sphere z r) :=
      ⟨z, r, fun _ => Metric.mem_sphere.mp⟩
    have hind := hcos.affineIndependent_of_mem_of_ne ha hb hc hab hac hcb.symm
    have hspan := hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
      (by simp [Complex.finrank_real_complex])
    have hmaps : L u = factor • L v := AffineMap.ext_on hspan (by
      rintro _ ⟨i, rfl⟩
      fin_cases i <;> first | exact hscaleA | exact hscaleB | exact hscaleC)
    have hre : (L u) z = factor * (L v) z := DFunLike.congr_fun hmaps z
    simp only [hL, sub_self, inner_zero_right, sub_zero] at hre
    have hfactor : factor = 1 := mul_right_cancel₀ (pow_ne_zero 2 hr.ne')
      (by simpa only [one_mul] using hre.symm)
    rw [hfactor, one_smul] at hmaps
    have hdot : ∀ w, ⟪u - z, w - z⟫ = ⟪v - z, w - z⟫ := fun w =>
      sub_right_inj.mp (by simpa only [hL] using DFunLike.congr_fun hmaps w)
    have hself := sub_eq_zero.mpr (hdot (u - v + z))
    rw [add_sub_cancel_right, ← inner_sub_left, show (u - z) - (v - z) = u - v by abel] at hself
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)
  let P := p.map' (hF.mono hp)
  let Q := q.map' (hF.mono hq)
  have hbox : Set.Icc (F a).1 (F b).1 ×ˢ Set.Icc (F c).2 (F d).2 =
      (unitInterval : Set ℝ) ×ˢ unitInterval := by
    change Set.Icc (f a s a) (f a s b) ×ˢ Set.Icc (f c t c) (f c t d) = _
    rw [ha₀, hb₁, hc₀, hd₁]
  have hmaps : MapsTo F D (Icc (F a).1 (F b).1 ×ˢ Icc (F c).2 (F d).2) := by
    rw [hbox]
    exact fun _ hw => ⟨hf₁ hw, hf₂ hw⟩
  obtain ⟨i, j, hij⟩ := exists_eq_of_paths_crossing_rectangle P Q
    (by rintro _ ⟨i, rfl⟩; exact hmaps (hp (Set.mem_range_self i)))
    (by rintro _ ⟨j, rfl⟩; exact hmaps (hq (Set.mem_range_self j)))
  exact ⟨i, j, hinj (hp (Set.mem_range_self i)) (hq (Set.mem_range_self j)) hij⟩

private theorem injOn_extend_of_injective {a b : ℂ} {p : Path a b} (hp : Function.Injective p) :
    InjOn p.extend unitInterval := by
  intro s hs t ht he
  rw [p.extend_apply hs, p.extend_apply ht] at he
  exact congrArg Subtype.val (hp he)

private theorem ordered_trans_eq_or_endpoints {a b c : ℂ} (p : Path a b) (q : Path b c)
    (hp : InjOn p.extend unitInterval) (hq : InjOn q.extend unitInterval)
    (hmeet : ∀ s ∈ unitInterval, ∀ t ∈ unitInterval, p.extend s = q.extend t →
      (s = 1 ∧ t = 0) ∨ (s = 0 ∧ t = 1))
    {s t : ℝ} (hs : s ∈ unitInterval) (ht : t ∈ unitInterval) (hst : s ≤ t)
    (he : (p.trans q).extend s = (p.trans q).extend t) :
    s = t ∨ (s = 0 ∧ t = 1) := by
  by_cases ht' : t ≤ 1 / 2
  · have hs' := hst.trans ht'
    rw [p.extend_trans_of_le_half q hs', p.extend_trans_of_le_half q ht'] at he
    have heq := hp (by constructor <;> linarith [hs.1]) (by constructor <;> linarith [ht.1]) he
    exact .inl (by linarith)
  by_cases hs' : s ≤ 1 / 2
  · have ht'' := le_of_not_ge ht'
    rw [p.extend_trans_of_le_half q hs', p.extend_trans_of_half_le q ht''] at he
    rcases hmeet _ (by constructor <;> linarith [hs.1]) _
        (by constructor <;> linarith [ht.2]) he with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact .inl (by linarith)
    · exact .inr ⟨by linarith, by linarith⟩
  have hs'' := le_of_not_ge hs'
  have ht'' := hs''.trans hst
  rw [p.extend_trans_of_half_le q hs'', p.extend_trans_of_half_le q ht''] at he
  have heq := hq (by constructor <;> linarith [hs.2]) (by constructor <;> linarith [ht.2]) he
  exact .inl (by linarith)

/-- Two incident arms meeting only at their common center form a simple loop
when closed by the oriented arc from the second endpoint back to the first.
The circle arc's interior parameters lie in the corresponding open sector. -/
theorem exists_sector_boundary_loop {z a b : ℂ} {r : ℝ} (hr : 0 < r) (hab : a ≠ b)
    (ha : a ∈ Metric.sphere z r) (hb : b ∈ Metric.sphere z r)
    (p : Path a z) (q : Path z b) (hp : Function.Injective p) (hq : Function.Injective q)
    (hpinside : ∀ t : unitInterval, t ≠ 0 → p t ∈ Metric.ball z r)
    (hqinside : ∀ t : unitInterval, t ≠ 1 → q t ∈ Metric.ball z r)
    (hmeet : ∀ s t : unitInterval, p s = q t → p s = z) :
    ∃ arc : Path b a, Function.Injective arc ∧ (∀ t, arc t ∈ Metric.sphere z r) ∧
      (∀ t : unitInterval, t ≠ 0 → t ≠ 1 →
        sbtw ((b - z).arg : Real.Angle) ((arc t - z).arg : Real.Angle)
          ((a - z).arg : Real.Angle)) ∧
      InjOn ((p.trans q).trans arc).extend (Ico 0 1) := by
  obtain ⟨arc, harc, hsphere, hsector⟩ := Polygonal.exists_injective_sphere_arc hr hb ha hab.symm
  let c := p.trans q
  have hjoin (u : ℝ) (hu : u ∈ unitInterval) (v : ℝ) (hv : v ∈ unitInterval)
      (hev : p.extend u = q.extend v) : (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 1) := by
    rw [p.extend_apply hu, q.extend_apply hv] at hev
    have hz := hmeet ⟨u, hu⟩ ⟨v, hv⟩ hev
    exact .inl ⟨congrArg Subtype.val (hp (hz.trans p.target.symm)),
      congrArg Subtype.val (hq (hev.symm.trans (hz.trans q.source.symm)))⟩
  have hcross (s t : ℝ) (hs : s ∈ unitInterval) (ht : t ∈ unitInterval) (hst : s ≤ t)
      (he : c.extend s = c.extend t) : s = t := by
    rcases ordered_trans_eq_or_endpoints p q (injOn_extend_of_injective hp)
        (injOn_extend_of_injective hq) hjoin hs ht hst he with h | ⟨rfl, rfl⟩
    · exact h
    · exact (hab (by simpa only [Path.extend_zero, Path.extend_one] using he)).elim
  have hc : InjOn c.extend unitInterval := fun s hs t ht he =>
    (le_total s t).elim (fun h => hcross s t hs ht h he)
      (fun h => (hcross t s ht hs h he.symm).symm)
  have hcInside (s : ℝ) (hs : s ∈ Ioo 0 1) : c.extend s ∈ Metric.ball z r := by
    by_cases hs' : s ≤ 1 / 2
    · change (p.trans q).extend s ∈ _
      rw [p.extend_trans_of_le_half q hs']
      have hmem : 2 * s ∈ unitInterval := ⟨by linarith [hs.1], by linarith⟩
      rw [p.extend_apply hmem]
      exact hpinside _ (fun he => hs.1.ne' (by
        have he' : 2 * s = 0 := congrArg Subtype.val he
        linarith))
    · change (p.trans q).extend s ∈ _
      rw [p.extend_trans_of_half_le q (le_of_not_ge hs')]
      have hmem : 2 * s - 1 ∈ unitInterval := ⟨by linarith, by linarith [hs.2]⟩
      rw [q.extend_apply hmem]
      exact hqinside _ (fun he => hs.2.ne (by
        have he' : 2 * s - 1 = 1 := congrArg Subtype.val he
        linarith))
  have haI := injOn_extend_of_injective harc
  have hdisj (s : ℝ) (hs : s ∈ unitInterval) (t : ℝ) (ht : t ∈ unitInterval)
      (he : c.extend s = arc.extend t) : (s = 1 ∧ t = 0) ∨ (s = 0 ∧ t = 1) := by
    rcases hs.1.eq_or_lt with hzero | hpos
    · subst s
      exact .inr ⟨rfl, haI ht ⟨zero_le_one, le_rfl⟩
        (he.symm.trans (c.extend_zero.trans arc.extend_one.symm))⟩
    rcases hs.2.eq_or_lt with hone | hlt
    · subst s
      exact .inl ⟨rfl, haI ht ⟨le_rfl, zero_le_one⟩
        (he.symm.trans (c.extend_one.trans arc.extend_zero.symm))⟩
    have ht' : arc.extend t ∈ Metric.sphere z r := by rw [arc.extend_apply ht]; exact hsphere _
    exact (Set.disjoint_left.mp Metric.sphere_disjoint_ball (he.symm ▸ ht')
      (hcInside s ⟨hpos, hlt⟩)).elim
  refine ⟨arc, harc, hsphere, hsector, ?_⟩
  have ordered {s t : ℝ} (hs : s ∈ Ico 0 1) (ht : t ∈ Ico 0 1) (hle : s ≤ t)
      (he : (c.trans arc).extend s = (c.trans arc).extend t) : s = t :=
    (ordered_trans_eq_or_endpoints c arc hc haI hdisj
      ⟨hs.1, hs.2.le⟩ ⟨ht.1, ht.2.le⟩ hle he).resolve_right (fun h => ht.2.ne h.2)
  intro s hs t ht he
  exact (le_total s t).elim (fun h => ordered hs ht h he)
    (fun h => (ordered ht hs h he.symm).symm)

/-- Paths from the disk center that stay in the open disk until their last point
divide the boundary into gaps. Two free boundary points can join in the closed
disk avoiding the paths exactly when one of their two open circular arcs contains
no path endpoint. -/
theorem joinedIn_closedBall_sdiff_star_iff {ι : Type*} {z : ℂ} {r : ℝ} (hr : 0 < r)
    {x : ι → ℂ} (p : ∀ i, Path z (x i))
    (hx : ∀ i, x i ∈ Metric.sphere z r)
    (hp : ∀ i (t : unitInterval), t ≠ 1 → p i t ∈ Metric.ball z r)
    {a b : ℂ} (ha : a ∈ Metric.sphere z r \ range x)
    (hb : b ∈ Metric.sphere z r \ range x) :
    JoinedIn (Metric.closedBall z r \ insert z (⋃ i, range (p i))) a b ↔
      (∀ i, ¬ sbtw ((a - z).arg : Real.Angle) ((x i - z).arg : Real.Angle)
        ((b - z).arg : Real.Angle)) ∨
      (∀ i, ¬ sbtw ((b - z).arg : Real.Angle) ((x i - z).arg : Real.Angle)
        ((a - z).arg : Real.Angle)) := by
  let S := insert z (⋃ i, range (p i))
  have hboundary {w : ℂ} (hw : w ∈ Metric.sphere z r) (hS : w ∈ S) : w ∈ range x := by
    rcases hS with rfl | hS
    · exact (hr.ne (by simpa only [dist_self] using Metric.mem_sphere.mp hw)).elim
    obtain ⟨i, t, rfl⟩ := mem_iUnion.mp hS
    by_cases ht : t = 1
    · exact ⟨i, ht ▸ (p i).target.symm⟩
    · exact (Set.disjoint_left.mp Metric.sphere_disjoint_ball hw (hp i t ht)).elim
  have hball (i : ι) : range (p i) ⊆ Metric.closedBall z r := by
    rintro _ ⟨t, rfl⟩
    by_cases ht : t = 1
    · rw [ht, (p i).target]
      exact Metric.sphere_subset_closedBall (hx i)
    · exact Metric.ball_subset_closedBall (hp i t ht)
  have hjoin {u v : ℂ} (hu : u ∈ Metric.sphere z r \ range x)
      (hv : v ∈ Metric.sphere z r \ range x)
      (hgap : ∀ i, ¬ sbtw ((u - z).arg : Real.Angle) ((x i - z).arg : Real.Angle)
        ((v - z).arg : Real.Angle)) :
      JoinedIn (Metric.closedBall z r \ S) u v := by
    have h := joinedIn_sphere_sdiff_of_no_between hr
      ⟨hu.1, fun hS => hu.2 (hboundary hu.1 hS)⟩
      ⟨hv.1, fun hS => hv.2 (hboundary hv.1 hS)⟩ (by
        rintro w ⟨hw, hS⟩
        obtain ⟨i, rfl⟩ := hboundary hw hS
        exact hgap i)
    exact h.mono fun _ hw => ⟨Metric.sphere_subset_closedBall hw.1, hw.2⟩
  constructor
  · intro h
    by_contra! hnone
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hnone
    have hab : a ≠ b := by
      intro he
      subst b
      exact sbtw_irrefl_left_right hi
    have hne : x i ≠ x j := fun he => hj.not_sbtw (he ▸ hi)
    let q := (p i).symm.trans (p j)
    have hq : range q = range (p i) ∪ range (p j) := by
      change range ((p i).symm.trans (p j)) = _
      rw [Path.trans_range, Path.symm_range]
    have hqS : range q ⊆ S := by
      rw [hq]
      exact union_subset (fun _ hw => mem_insert_of_mem z (mem_iUnion.mpr ⟨i, hw⟩))
        (fun _ hw => mem_insert_of_mem z (mem_iUnion.mpr ⟨j, hw⟩))
    obtain ⟨s, t, he⟩ := exists_eq_of_paths_in_closedBall_of_alternates ha.1 hb.1 (hx i) (hx j)
      hab hne (fun he => ha.2 ⟨i, he.symm⟩) (fun he => hb.2 ⟨i, he⟩)
      (fun he => ha.2 ⟨j, he.symm⟩) (fun he => hb.2 ⟨j, he⟩)
      (Or.inl ⟨hi, hj.not_sbtw⟩) h.somePath q
      (by rintro _ ⟨s, rfl⟩; exact (h.somePath_mem s).1)
      (by rw [hq]; exact union_subset (hball i) (hball j))
    exact (h.somePath_mem s).2 (he.symm ▸ hqS (mem_range_self t))
  · rintro (hgap | hgap)
    · exact hjoin ha hb hgap
    · exact (hjoin hb ha hgap).symm

end Cslib.Polygonal
