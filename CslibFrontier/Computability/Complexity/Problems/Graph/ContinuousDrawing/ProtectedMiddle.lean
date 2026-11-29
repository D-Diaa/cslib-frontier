/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing
public import CslibFrontier.Foundations.Geometry.Polygonal.RoutePath
public import Mathlib.Topology.Homotopy.Path
public import Mathlib.Topology.MetricSpace.Thickening
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Certificate
import CslibFrontier.Foundations.Geometry.ArcComplement
import CslibFrontier.Foundations.Geometry.Polygonal.AttachmentParameters
import CslibFrontier.Foundations.Geometry.Polygonal.SimpleReplacement
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Simple middle routes with protected radial segments

The continuous path between inner contacts has the trimmed arc and the two outer radial
portions as its support, and it is injective. For polygonal replacements, retain the inner
quarter of each radial segment for the final attachment. Append the
outer three quarters to the sampled middle route, then replace its support by a simple
subroute. The two inner contacts are distinct even for loops. The simple middle routes
miss all declared vertices and meet the protected segments only at the prescribed joins.
-/

public section

namespace Cslib.Complexity.Graph.ContinuousDrawing

open Cslib.Polygonal Set RotationSystem

variable {G : Graph} {D : ContinuousDrawing G}

/-- The contact one quarter of the way from the vertex to its disk boundary. -/
@[expose] noncomputable def DiskCuts.innerContact (cuts : D.DiskCuts) (d : G.Dart) : ℂ :=
  AffineMap.lineMap (D.vertex d.vertex) (cuts.contact d) (1 / 4 : ℝ)

/-- The protected portion of the radial segment between its vertex and inner contact. -/
@[expose] noncomputable def DiskCuts.innerSegment (cuts : D.DiskCuts) (d : G.Dart) : Set ℂ :=
  segment ℝ (D.vertex d.vertex) (cuts.innerContact d)

/-- The inner contact retains exactly one quarter of the outward vector. -/
theorem DiskCuts.innerContact_sub_vertex (cuts : D.DiskCuts) (d : G.Dart) :
    cuts.innerContact d - D.vertex d.vertex =
      (1 / 4 : ℝ) • (cuts.contact d - D.vertex d.vertex) := by
  rw [innerContact, AffineMap.lineMap_apply_module', add_sub_cancel_right]

/-- The inner contact lies strictly away from its declared vertex. -/
theorem DiskCuts.innerContact_ne_vertex (cuts : D.DiskCuts) (d : G.Dart)
    (hd : d.vertex ∈ G.vertices) : cuts.innerContact d ≠ D.vertex d.vertex := by
  intro he
  have hn := (cuts.contact_ne_vertex d hd).symm
  have ht : (1 / 4 : ℝ) = 0 :=
    AffineMap.lineMap_injective ℝ hn (he.trans (AffineMap.lineMap_apply_zero _ _).symm)
  norm_num at ht

private theorem inner_mem_radial (cuts : D.DiskCuts) (d : G.Dart) :
    cuts.innerContact d ∈ cuts.radialSegment d :=
  lineMap_mem_segment ℝ _ _ ⟨by norm_num, by norm_num⟩

/-- A protected inner segment lies in its full radial segment. -/
theorem DiskCuts.innerSegment_subset_radialSegment (cuts : D.DiskCuts) (d : G.Dart) :
    cuts.innerSegment d ⊆ cuts.radialSegment d :=
  (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) (inner_mem_radial cuts d)

/-- The protected tail is part of the cut drawing. -/
theorem DiskCuts.innerSegment_subset_support (cuts : D.DiskCuts) (d : G.Dart) :
    cuts.innerSegment d ⊆ cuts.support := fun _ hz =>
  Or.inr (mem_iUnion.mpr ⟨d, cuts.innerSegment_subset_radialSegment d hz⟩)

private theorem outer_subset_radial (cuts : D.DiskCuts) (d : G.Dart) :
    segment ℝ (cuts.innerContact d) (cuts.contact d) ⊆ cuts.radialSegment d :=
  (convex_segment _ _).segment_subset (inner_mem_radial cuts d) (right_mem_segment ℝ _ _)

private theorem inner_subset_halfDisk (cuts : D.DiskCuts) (d : G.Dart)
    (hd : d.vertex ∈ G.vertices) :
    cuts.innerSegment d ⊆ Metric.closedBall (D.vertex d.vertex) (cuts.radius d.vertex / 2) := by
  have hp := cuts.radius_pos _ hd
  apply (convex_closedBall _ _).segment_subset (Metric.mem_closedBall_self (by positivity))
  rw [Metric.mem_closedBall, dist_eq_norm, cuts.innerContact_sub_vertex, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), ← dist_eq_norm]
  have hr := Metric.mem_sphere.mp (cuts.contact_mem_sphere d)
  linarith

private theorem outer_mem_iff (cuts : D.DiskCuts) (d : G.Dart) {z : ℂ} :
    z ∈ segment ℝ (cuts.innerContact d) (cuts.contact d) ↔
      ∃ t ∈ Icc (1 / 4 : ℝ) 1,
        AffineMap.lineMap (D.vertex d.vertex) (cuts.contact d) t = z := by
  rw [← mem_image, ← segment_eq_Icc (by norm_num : (1 / 4 : ℝ) ≤ 1), image_segment,
    AffineMap.lineMap_apply_one]
  rfl

private theorem inner_mem_iff (cuts : D.DiskCuts) (d : G.Dart) {z : ℂ} :
    z ∈ cuts.innerSegment d ↔ ∃ t ∈ Icc (0 : ℝ) (1 / 4),
      AffineMap.lineMap (D.vertex d.vertex) (cuts.contact d) t = z := by
  rw [← mem_image, ← segment_eq_Icc (by norm_num : (0 : ℝ) ≤ 1 / 4), image_segment,
    AffineMap.lineMap_apply_zero]
  rfl

/-- The radial segment splits at the inner contact into the protected tail and
the straight outer part. -/
theorem DiskCuts.radialSegment_eq_union_inner_outer (cuts : D.DiskCuts) (d : G.Dart) :
    cuts.radialSegment d =
      cuts.innerSegment d ∪ segment ℝ (cuts.innerContact d) (cuts.contact d) := by
  apply Subset.antisymm
  · intro z hz
    change z ∈ segment ℝ (D.vertex d.vertex) (cuts.contact d) at hz
    rw [segment_eq_image_lineMap] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    rcases le_total t (1 / 4) with h | h
    · exact .inl ((inner_mem_iff cuts d).mpr ⟨t, ⟨ht.1, h⟩, rfl⟩)
    · exact .inr ((outer_mem_iff cuts d).mpr ⟨t, ⟨h, ht.2⟩, rfl⟩)
  · rintro z (hz | hz)
    · exact cuts.innerSegment_subset_radialSegment d hz
    · exact outer_subset_radial cuts d hz

/-- A radial segment agrees with its protected inner part inside the open
quarter-radius disk of its vertex. -/
theorem DiskCuts.mem_innerSegment_of_mem_radialSegment (cuts : D.DiskCuts) (d : G.Dart)
    (hd : d.vertex ∈ G.vertices) {z : ℂ} (hr : z ∈ cuts.radialSegment d)
    (hz : z ∈ Metric.ball (D.vertex d.vertex) (cuts.radius d.vertex / 4)) :
    z ∈ cuts.innerSegment d := by
  change z ∈ segment ℝ (D.vertex d.vertex) (cuts.contact d) at hr
  rw [segment_eq_image_lineMap] at hr
  obtain ⟨t, ht, rfl⟩ := hr
  have hdist := Metric.mem_ball.mp hz
  rw [cuts.dist_on_radial d ht.1] at hdist
  have hp := cuts.radius_pos _ hd
  have hlt : t < 1 / 4 := (mul_lt_mul_iff_of_pos_right hp).mp (by linarith)
  exact (inner_mem_iff cuts d).mpr ⟨t, ⟨ht.1, hlt.le⟩, rfl⟩

private theorem outer_ne_vertex (cuts : D.DiskCuts) (d : G.Dart) (hd : d.vertex ∈ G.vertices)
    {z : ℂ} (hz : z ∈ segment ℝ (cuts.innerContact d) (cuts.contact d)) :
    z ≠ D.vertex d.vertex := by
  obtain ⟨t, ht, he⟩ := (outer_mem_iff cuts d).mp hz
  intro h
  have ht0 : t = 0 := AffineMap.lineMap_injective ℝ (cuts.contact_ne_vertex d hd).symm
    (he.trans (h.trans (AffineMap.lineMap_apply_zero _ _).symm))
  linarith [ht.1]

private theorem inner_outer_contact (cuts : D.DiskCuts) (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) {d f : G.Dart} {z : ℂ}
    (hz : z ∈ cuts.innerSegment d)
    (hw : z ∈ segment ℝ (cuts.innerContact f) (cuts.contact f)) :
    d = f ∧ z = cuts.innerContact d := by
  have he : d = f := by
    by_contra hne
    obtain ⟨hv, hu⟩ := cuts.eq_vertex_of_mem_radialSegments h hG hne
      (cuts.innerSegment_subset_radialSegment d hz) (outer_subset_radial cuts f hw)
    exact outer_ne_vertex cuts f (vertex_mem hG f) hw (hu.trans (congrArg D.vertex hv))
  subst f
  obtain ⟨t, ht, htZ⟩ := (inner_mem_iff cuts d).mp hz
  obtain ⟨s, hs, hsZ⟩ := (outer_mem_iff cuts d).mp hw
  have heq := AffineMap.lineMap_injective ℝ (cuts.contact_ne_vertex d (vertex_mem hG d)).symm
    (htZ.trans hsZ.symm)
  have ht' : t = 1 / 4 := by linarith [ht.2, hs.1]
  exact ⟨rfl, by simpa only [ht', DiskCuts.innerContact] using htZ.symm⟩

private theorem outer_avoids_quarter_disk (cuts : D.DiskCuts)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (d : G.Dart)
    (v : ℕ) (hv : v ∈ G.vertices) {z : ℂ}
    (hr : z ∈ segment ℝ (cuts.innerContact d) (cuts.contact d))
    (hz : z ∈ Metric.ball (D.vertex v) (cuts.radius v / 4)) : False := by
  by_cases he : d.vertex = v
  · rw [← he] at hz
    obtain ⟨t, ht, rfl⟩ := (outer_mem_iff cuts d).mp hr
    have hdist := Metric.mem_ball.mp hz
    rw [cuts.dist_on_radial d (by linarith [ht.1])] at hdist
    linarith [mul_le_mul_of_nonneg_right ht.1 (cuts.radius_pos _ (vertex_mem hG d)).le]
  have hzFull : z ∈ Metric.closedBall (D.vertex v) (cuts.radius v) :=
    Metric.closedBall_subset_closedBall (by linarith [cuts.radius_pos v hv])
      (Metric.ball_subset_closedBall hz)
  exact Set.disjoint_left.mp (cuts.disks_disjoint _ (vertex_mem hG d) v hv he)
    (cuts.radialSegment_subset_disk d (vertex_mem hG d) (outer_subset_radial cuts d hr)) hzFull

/-- The inner contacts of distinct darts are distinct, including the two ends of a loop. -/
theorem DiskCuts.innerContact_injective (cuts : D.DiskCuts) (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) : Function.Injective cuts.innerContact := by
  intro d f he
  by_contra hn
  have hh := cuts.eq_vertex_of_mem_radialSegments h hG hn
    (inner_mem_radial cuts d) (he.symm ▸ inner_mem_radial cuts f)
  exact cuts.innerContact_ne_vertex d (vertex_mem hG d) hh.2

private theorem outerSegments_disjoint (cuts : D.DiskCuts) (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) {d f : G.Dart} (hne : d ≠ f) :
    Disjoint (segment ℝ (cuts.innerContact d) (cuts.contact d))
      (segment ℝ (cuts.innerContact f) (cuts.contact f)) := by
  refine Set.disjoint_left.mpr fun _ hd hf => ?_
  obtain ⟨_, hv⟩ := cuts.eq_vertex_of_mem_radialSegments h hG hne
    (outer_subset_radial cuts _ hd) (outer_subset_radial cuts _ hf)
  exact outer_ne_vertex cuts d (vertex_mem hG d) hd hv

private theorem trans_injective_of_contact {X : Type*} [TopologicalSpace X] {x y z : X}
    {p : Path x y} {q : Path y z} (hp : Function.Injective p) (hq : Function.Injective q)
    (hcontact : ∀ w ∈ range p, w ∈ range q → w = y) :
    Function.Injective (p.trans q) := by
  have ordered (s t : unitInterval) (hst : (s : ℝ) ≤ t) (he : (p.trans q) s = (p.trans q) t) :
      s = t := by
    rw [Path.trans_apply, Path.trans_apply] at he
    split_ifs at he with hs ht ht
    · have ht' := congrArg Subtype.val (hp he)
      apply Subtype.ext
      change 2 * (s : ℝ) = 2 * (t : ℝ) at ht'
      linarith
    · have hw := hcontact _ ⟨_, he⟩ ⟨_, rfl⟩
      have ht' := congrArg Subtype.val (hq (hw.trans q.source.symm))
      change 2 * (t : ℝ) - 1 = 0 at ht'
      linarith [not_le.mp ht]
    · exact (hs (hst.trans ht)).elim
    · have ht' := congrArg Subtype.val (hq he)
      apply Subtype.ext
      change 2 * (s : ℝ) - 1 = 2 * (t : ℝ) - 1 at ht'
      linarith
  intro s t he
  exact (le_total (s : ℝ) t).elim (fun hst => ordered s t hst he)
    (fun hts => (ordered t s hts he.symm).symm)

/-- The continuous middle path between the protected inner contacts, with the outer
parts of both radial segments attached. -/
@[expose] noncomputable def DiskCuts.middlePath (cuts : D.DiskCuts) (e : Fin G.edges.length) :
    Path (cuts.innerContact (e, false)) (cuts.innerContact (e, true)) :=
  ((Path.segment (cuts.innerContact (e, false)) (cuts.contact (e, false))).trans
    (cuts.trimmedPath e)).trans
    (Path.segment (cuts.contact (e, true)) (cuts.innerContact (e, true)))

/-- Each inner contact belongs to its edge's middle path. -/
theorem DiskCuts.innerContact_mem_range_middlePath (cuts : D.DiskCuts)
    (e : Fin G.edges.length) (side : Bool) :
    cuts.innerContact (e, side) ∈ range (cuts.middlePath e) := by
  cases side
  · exact ⟨0, (cuts.middlePath e).source⟩
  · exact ⟨1, (cuts.middlePath e).target⟩

/-- The middle path has the trimmed arc and precisely the two outer radial portions as its
support. -/
theorem DiskCuts.range_middlePath (cuts : D.DiskCuts) (e : Fin G.edges.length) :
    range (cuts.middlePath e) =
      (segment ℝ (cuts.innerContact (e, false)) (cuts.contact (e, false)) ∪ cuts.trimmed e) ∪
        segment ℝ (cuts.innerContact (e, true)) (cuts.contact (e, true)) := by
  rw [middlePath, Path.trans_range, Path.trans_range, Path.range_segment, Path.range_segment,
    cuts.range_trimmedPath, segment_symm ℝ (cuts.contact (e, true))]

/-- Adding the outer radial portions still gives a simple middle path, including for loops. -/
theorem DiskCuts.middlePath_injective (cuts : D.DiskCuts) (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (e : Fin G.edges.length) :
    Function.Injective (cuts.middlePath e) := by
  have hinner_ne (d : G.Dart) : cuts.innerContact d ≠ cuts.contact d := by
    intro he
    have hne := (cuts.contact_ne_vertex d (vertex_mem hG d)).symm
    have ht : (1 / 4 : ℝ) = 1 := AffineMap.lineMap_injective ℝ hne
      (he.trans (AffineMap.lineMap_apply_one _ _).symm)
    norm_num at ht
  unfold DiskCuts.middlePath
  apply trans_injective_of_contact
  · apply trans_injective_of_contact
      (Path.segment_injective_of_ne (hinner_ne (e, false))) (cuts.trimmedPath_injective h e)
    intro w hw htrim
    rw [Path.range_segment] at hw
    rw [cuts.range_trimmedPath] at htrim
    exact (cuts.eq_contact_of_mem_trimmed_radialSegment h hG htrim
      (outer_subset_radial cuts _ hw)).2
  · exact Path.segment_injective_of_ne (hinner_ne (e, true)).symm
  · intro w hw hr
    rw [Path.trans_range, Path.range_segment, cuts.range_trimmedPath] at hw
    rw [Path.range_segment, segment_symm ℝ (cuts.contact (e, true))] at hr
    rcases hw with hw | hw
    · have hne : ((e, false) : G.Dart) ≠ (e, true) := by simp
      exact (Set.disjoint_left.mp (outerSegments_disjoint cuts h hG hne) hw hr).elim
    · exact (cuts.eq_contact_of_mem_trimmed_radialSegment h hG hw (outer_subset_radial cuts _ hr)).2

private theorem trimmed_disjoint_innerSegment (cuts : D.DiskCuts) (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (e : Fin G.edges.length) (d : G.Dart) :
    Disjoint (cuts.trimmed e) (cuts.innerSegment d) := by
  refine Set.disjoint_left.mpr fun z hz hinner => ?_
  have he := (cuts.eq_contact_of_mem_trimmed_radialSegment h hG hz
    (cuts.innerSegment_subset_radialSegment d hinner)).2
  have hd := vertex_mem hG d
  have hb := Metric.mem_closedBall.mp (inner_subset_halfDisk cuts d hd hinner)
  rw [he, Metric.mem_sphere.mp (cuts.contact_mem_sphere d)] at hb
  linarith [cuts.radius_pos d.vertex hd]

/-- An inner radial segment meets the continuous middle path only at its prescribed join. -/
theorem DiskCuts.eq_innerContact_of_mem_middlePath_innerSegment
    (cuts : D.DiskCuts) (h : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {e : Fin G.edges.length} {d : G.Dart} {z : ℂ}
    (hz : z ∈ range (cuts.middlePath e)) (hd : z ∈ cuts.innerSegment d) :
    d.1 = e ∧ z = cuts.innerContact d := by
  have outer {b : Bool} (hb : z ∈ segment ℝ (cuts.innerContact (e, b)) (cuts.contact (e, b))) :
      d.1 = e ∧ z = cuts.innerContact d := by
    obtain ⟨he, hz⟩ := inner_outer_contact cuts h hG hd hb
    exact ⟨congrArg Prod.fst he, hz⟩
  rw [cuts.range_middlePath] at hz
  rcases hz with (hstart | htrim) | hfinish
  · exact outer hstart
  · exact (Set.disjoint_left.mp (trimmed_disjoint_innerSegment cuts h hG e d) htrim hd).elim
  · exact outer hfinish

/-- Near a protected join, the middle path agrees with its straight outer radial segment. -/
theorem DiskCuts.exists_ball_middlePath_eq_outerSegment (cuts : D.DiskCuts) (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (d : G.Dart) :
    ∃ r > 0, ∀ z ∈ Metric.ball (cuts.innerContact d) r,
      z ∈ range (cuts.middlePath d.1) ↔
        z ∈ segment ℝ (cuts.innerContact d) (cuts.contact d) := by
  let other := segment ℝ (cuts.innerContact d.reverse) (cuts.contact d.reverse)
  have hother : IsCompact other := by
    change IsCompact (segment ℝ (cuts.innerContact d.reverse) (cuts.contact d.reverse))
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  have hclosed := ((cuts.isCompact_trimmed d.1).union hother).isClosed
  have hmid : cuts.innerContact d ∉ cuts.trimmed d.1 := fun hz =>
    Set.disjoint_left.mp (trimmed_disjoint_innerSegment cuts h hG d.1 d) hz
      (right_mem_segment ℝ _ _)
  have hne : d ≠ d.reverse := d.reverse_ne.symm
  have hopp : cuts.innerContact d ∉ other := fun hz =>
    Set.disjoint_left.mp (outerSegments_disjoint cuts h hG hne)
      (left_mem_segment ℝ _ _) hz
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl (cuts.innerContact d) (by
    rintro (hz | hz)
    · exact hmid hz
    · exact hopp hz)
  refine ⟨r, hr, fun z hz => ?_⟩
  have ht : z ∉ cuts.trimmed d.1 := fun hn => hsub hz (Or.inl hn)
  have ho : z ∉ other := fun hn => hsub hz (Or.inr hn)
  rw [cuts.range_middlePath]
  rcases d with ⟨e, side⟩
  cases side
  · change z ∈ (_ ∪ cuts.trimmed e) ∪ _ ↔ _
    exact ⟨by rintro ((h | h) | h); exacts [h, (ht h).elim, (ho h).elim],
      fun hz' => Or.inl (Or.inl hz')⟩
  · change z ∈ (_ ∪ cuts.trimmed e) ∪ _ ↔ _
    exact ⟨by rintro ((h | h) | h); exacts [(ho h).elim, (ht h).elim, h], Or.inr⟩

/-- The middle path traverses part of the cut drawing. -/
theorem DiskCuts.range_middlePath_subset_support (cuts : D.DiskCuts) (e : Fin G.edges.length) :
    range (cuts.middlePath e) ⊆ cuts.support := by
  rw [cuts.range_middlePath]
  rintro z ((h₁ | h₂) | h₃)
  · exact Or.inr (mem_iUnion.mpr ⟨(e, false), outer_subset_radial cuts (e, false) h₁⟩)
  · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨e, h₂⟩))
  · exact Or.inr (mem_iUnion.mpr ⟨(e, true), outer_subset_radial cuts (e, true) h₃⟩)

/-- Every point of the cut drawing is either a declared vertex, on the middle
path of an edge, or strictly inside a protected radial tail. -/
theorem DiskCuts.mem_support_cases (cuts : D.DiskCuts)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) {z : ℂ} (hz : z ∈ cuts.support) :
    z ∈ D.vertex '' {v | v ∈ G.vertices} ∨
      (∃ e, z ∈ range (cuts.middlePath e)) ∨
      ∃ d : G.Dart, z ∈ openSegment ℝ (D.vertex d.vertex) (cuts.innerContact d) := by
  rcases hz with (hv | ht) | hr
  · exact Or.inl hv
  · obtain ⟨e, he⟩ := mem_iUnion.mp ht
    exact Or.inr (Or.inl ⟨e, cuts.range_middlePath e ▸ Or.inl (Or.inr he)⟩)
  · obtain ⟨d, hd⟩ := mem_iUnion.mp hr
    rw [cuts.radialSegment_eq_union_inner_outer] at hd
    obtain ⟨e, side⟩ := d
    have hinner := cuts.innerContact_mem_range_middlePath e side
    rcases hd with hin | hout
    · by_cases hv : z = D.vertex (Dart.vertex (e, side))
      · exact Or.inl ⟨_, vertex_mem hG (e, side), hv.symm⟩
      by_cases ht : z = cuts.innerContact (e, side)
      · exact Or.inr (Or.inl ⟨e, ht.symm ▸ hinner⟩)
      exact Or.inr (Or.inr ⟨(e, side),
        mem_openSegment_of_ne_left_right (Ne.symm hv) (Ne.symm ht) hin⟩)
    · refine Or.inr (Or.inl ⟨e, ?_⟩)
      rw [cuts.range_middlePath e]
      cases side
      · exact Or.inl (Or.inl hout)
      · exact Or.inr hout

/-- A neighborhood that avoids declared vertices and all other routes meets
the cut drawing only on the protected edge's middle path and two inner tails. -/
theorem DiskCuts.inter_support_subset_middlePath_union_innerSegments (cuts : D.DiskCuts)
    (e : Fin G.edges.length) {U : Set ℂ}
    (hvertex : ∀ v ∈ G.vertices, D.vertex v ∉ U)
    (htrim : ∀ f, f ≠ e → Disjoint U (cuts.trimmed f))
    (hradial : ∀ d : G.Dart, d.1 ≠ e → Disjoint U (cuts.radialSegment d)) :
    U ∩ cuts.support ⊆ range (cuts.middlePath e) ∪
      (cuts.innerSegment (e, false) ∪ cuts.innerSegment (e, true)) := by
  rintro z ⟨hz, (hv | ht) | hd⟩
  · obtain ⟨v, hv, rfl⟩ := hv
    exact (hvertex v hv hz).elim
  · obtain ⟨f, hf⟩ := mem_iUnion.mp ht
    by_cases hfe : f = e
    · subst f
      exact Or.inl (cuts.range_middlePath e ▸ Or.inl (Or.inr hf))
    · exact (Set.disjoint_left.mp (htrim f hfe) hz hf).elim
  · obtain ⟨⟨f, side⟩, hf⟩ := mem_iUnion.mp hd
    by_cases hfe : f = e
    · subst f
      rw [cuts.radialSegment_eq_union_inner_outer] at hf
      rcases hf with hf | hf
      · cases side
        · exact Or.inr (Or.inl hf)
        · exact Or.inr (Or.inr hf)
      · apply Or.inl
        rw [cuts.range_middlePath]
        cases side
        · exact Or.inl (Or.inl hf)
        · exact Or.inr hf
    · exact (Set.disjoint_left.mp (hradial (f, side) hfe) hz hf).elim

/-- A uniform open thickening of the middle path misses every other edge and all
declared vertices, and its complement of the middle path is path connected.
The endpoint vertices can be joined outside the thickening. Their own radial
segments may still enter the thickening. -/
theorem DiskCuts.exists_thickening_middlePath (cuts : D.DiskCuts) (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (e : Fin G.edges.length) :
    ∃ ε > 0, let U := Metric.thickening ε (range (cuts.middlePath e))
      (∀ v ∈ G.vertices, D.vertex v ∉ U) ∧
      (∀ f, f ≠ e → Disjoint U (cuts.trimmed f)) ∧
      (∀ d : G.Dart, d.1 ≠ e → Disjoint U (cuts.radialSegment d)) ∧
      IsPathConnected (U \ range (cuts.middlePath e)) ∧
      JoinedIn Uᶜ (D.vertex (G.edgeEndpoint e false)) (D.vertex (G.edgeEndpoint e true)) := by
  let V := D.vertex '' {v | v ∈ G.vertices}
  let M := ⋃ f : {f : Fin G.edges.length // f ≠ e}, cuts.trimmed f
  let R := ⋃ d : {d : G.Dart // d.1 ≠ e}, cuts.radialSegment d
  have hclosed : IsClosed ((V ∪ M) ∪ R) :=
    (((G.vertices.finite_toSet.image D.vertex).isCompact.union
      (isCompact_iUnion fun f : {f : Fin G.edges.length // f ≠ e} =>
        cuts.isCompact_trimmed f)).union
      (isCompact_iUnion fun d : {d : G.Dart // d.1 ≠ e} => cuts.isCompact_radialSegment d)).isClosed
  have havoid : Disjoint (range (cuts.middlePath e)) ((V ∪ M) ∪ R) := by
    apply Set.disjoint_left.mpr
    intro z hz hbad
    have radial {d : G.Dart} (hd : d.1 = e)
        (hseg : z ∈ segment ℝ (cuts.innerContact d) (cuts.contact d)) : False := by
      have hrad := outer_subset_radial cuts d hseg
      rcases hbad with (hv | hm) | hr
      · obtain ⟨v, hv, rfl⟩ := hv
        exact outer_avoids_quarter_disk cuts hG d v hv hseg
          (Metric.mem_ball_self (by linarith [cuts.radius_pos v hv]))
      · obtain ⟨f, hf⟩ := mem_iUnion.mp hm
        have he := (cuts.eq_contact_of_mem_trimmed_radialSegment h hG hf hrad).1
        exact f.property (he.symm.trans hd)
      · obtain ⟨f, hf⟩ := mem_iUnion.mp hr
        have hne : (f : G.Dart) ≠ d := fun he => f.property (congrArg Prod.fst he |>.trans hd)
        have he := (cuts.eq_vertex_of_mem_radialSegments h hG hne hf hrad)
        exact outer_ne_vertex cuts d (vertex_mem hG d) hseg (he.2.trans (congrArg D.vertex he.1))
    rw [cuts.range_middlePath] at hz
    rcases hz with (ha | ht) | hb
    · exact radial (d := (e, false)) rfl ha
    · rcases hbad with (hv | hm) | hr
      · obtain ⟨v, hv, rfl⟩ := hv
        obtain ⟨t, ht, he⟩ := ht
        exact h.vertex_contacts e t
          ⟨(cuts.start_mem e).1.trans_le ht.1, ht.2.trans_lt (cuts.finish_mem e).2⟩ v hv he
      · obtain ⟨f, hf⟩ := mem_iUnion.mp hm
        exact Set.disjoint_left.mp (cuts.trimmed_disjoint h f.property) hf ht
      · obtain ⟨d, hd⟩ := mem_iUnion.mp hr
        exact d.property (cuts.eq_contact_of_mem_trimmed_radialSegment h hG ht hd).1
    · exact radial (d := (e, true)) rfl hb
  let p := cuts.middlePath e
  let A := range p
  have hA := isCompact_range p.continuous
  have hp := cuts.middlePath_injective h hG e
  have endpoint_outside (side : Bool) : D.vertex (G.edgeEndpoint e side) ∈ Aᶜ := by
    intro hv
    exact Set.disjoint_left.mp havoid hv (Or.inl (Or.inl ⟨_, vertex_mem hG (e, side), rfl⟩))
  obtain ⟨q, hq⟩ := (isPathConnected_compl_range_of_injective_path p hp).joinedIn
    _ (endpoint_outside false) _ (endpoint_outside true)
  have hq_disjoint : Disjoint A (range q) :=
    Set.disjoint_left.mpr (by rintro _ hz ⟨t, rfl⟩; exact hq t hz)
  obtain ⟨ε, hε, hsep⟩ := (havoid.union_right hq_disjoint).exists_thickenings
    hA (hclosed.union (isCompact_range q.continuous).isClosed)
  have hsep := hsep.mono_right (Metric.self_subset_thickening hε _)
  have hrest := hsep.mono_right subset_union_left
  let U := Metric.thickening ε A
  have hAU : A ⊆ U := Metric.self_subset_thickening hε A
  let : PathConnectedSpace unitInterval := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, le_rfl, zero_le_one⟩)
  have hAc : IsPathConnected A := isPathConnected_range p.continuous
  have hUc : IsPathConnected U := by
    obtain ⟨x, hx⟩ := hAc.nonempty
    refine ⟨x, hAU hx, fun y hy => ?_⟩
    obtain ⟨z, hz, hzy⟩ := Metric.mem_thickening_iff.mp hy
    have hball : Metric.ball z ε ⊆ U := fun w hw =>
      Metric.mem_thickening_iff.mpr ⟨z, hz, hw⟩
    exact ((hAc.joinedIn x hx z hz).mono hAU).trans
      (((Metric.isPathConnected_ball hε).joinedIn z (Metric.mem_ball_self hε) y hzy).mono hball)
  refine ⟨ε, hε, fun v hv hz => Set.disjoint_left.mp hrest hz (Or.inl (Or.inl ⟨v, hv, rfl⟩)),
    fun f hf => hrest.mono_right (fun _ hz => Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨f, hf⟩, hz⟩))),
    fun d hd => hrest.mono_right (fun _ hz => Or.inr (mem_iUnion.mpr ⟨⟨d, hd⟩, hz⟩)), ?_, ?_⟩
  · exact isPathConnected_sdiff_range_of_injective_path Metric.isOpen_thickening hUc p hp hAU
  · exact ⟨q, fun t ht => Set.disjoint_left.mp hsep ht (Or.inr (mem_range_self t))⟩

private noncomputable def extendMiddle (cuts : D.DiskCuts) (p : Fin G.edges.length → Route)
    (e : Fin G.edges.length) : Route :=
  ((p e).prepend (cuts.innerContact (e, false))).append (cuts.innerContact (e, true))

private theorem extendMiddle_end (cuts : D.DiskCuts) (p : Fin G.edges.length → Route)
    (e : Fin G.edges.length) (b : Bool) :
    (extendMiddle cuts p e).endpoint b = cuts.innerContact (e, b) := by
  cases b
  · rw [extendMiddle, Route.endpoint_append]
    exact Route.endpoint_prepend _ _ false
  · simp only [extendMiddle, Route.endpoint_append, ↓reduceIte]

private theorem extendMiddle_mem (cuts : D.DiskCuts) (p : Fin G.edges.length → Route)
    (ends : ∀ e, (p e).start = cuts.contact (e, false) ∧ (p e).finish = cuts.contact (e, true))
    (e : Fin G.edges.length) {z : ℂ} (hz : z ∈ (extendMiddle cuts p e).support) :
    z ∈ (p e).support ∨ ∃ b : Bool,
      z ∈ segment ℝ (cuts.innerContact (e, b)) (cuts.contact (e, b)) := by
  obtain ⟨i, t, ht, he⟩ := ((extendMiddle cuts p e).mem_support_iff z).mp hz
  rcases Route.attach_eval_cases (cuts.innerContact (e, false)) (p e)
    (cuts.innerContact (e, true)) i t with ⟨j, hj, _⟩ | ⟨hs, _⟩ | ⟨hf, _⟩
  · exact Or.inl (((p e).mem_support_iff _).mpr ⟨j, t, ht, hj.symm.trans he⟩)
  · refine Or.inr ⟨false, ?_⟩
    rw [← (ends e).1, ← (hs.symm.trans he)]
    exact lineMap_mem_segment ℝ _ _ ht
  · refine Or.inr ⟨true, ?_⟩
    rw [segment_symm ℝ, ← (ends e).2, ← (hf.symm.trans he)]
    exact lineMap_mem_segment ℝ _ _ ht

/-- Each edge admits a simple middle route between its inner contacts. The supports
are disjoint, avoid the open quarter-radius vertex disks, and meet the protected radial segments
only at the corresponding endpoints. The replacement paths are homotopic rel endpoints
to the continuous middle paths inside any prescribed open neighborhoods. -/
theorem DiskCuts.exists_simple_middle_routes (cuts : D.DiskCuts) (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {U : Fin G.edges.length → Set ℂ} (hU : ∀ e, IsOpen (U e))
    (hsub : ∀ e, range (cuts.middlePath e) ⊆ U e) :
    ∃ q : Fin G.edges.length → Route,
      ∃ ends : ∀ e, (q e).IsSimple ∧
        (q e).start = cuts.innerContact (e, false) ∧ (q e).finish = cuts.innerContact (e, true),
      (∀ e, ∃ H : (cuts.middlePath e).Homotopy
        ((q e).toPath.cast (ends e).2.1.symm (ends e).2.2.symm), ∀ st, H st ∈ U e) ∧
      Pairwise (fun e f => Disjoint (q e).support (q f).support) ∧
      (∀ e v, v ∈ G.vertices →
        Disjoint (q e).support (Metric.ball (D.vertex v) (cuts.radius v / 4))) ∧
      ∀ e (d : G.Dart) z, z ∈ cuts.innerSegment d → z ∈ (q e).support →
        d.1 = e ∧ z = cuts.innerContact d := by
  choose W hW hmiddle hhomotopy using fun e =>
    exists_open_forall_path_homotopy_of_injective (cuts.middlePath e)
      (cuts.middlePath_injective h hG e) (hU e) (hsub e)
  have hparts (e : Fin G.edges.length) :
      (segment ℝ (cuts.innerContact (e, false)) (cuts.contact (e, false)) ∪ cuts.trimmed e) ∪
        segment ℝ (cuts.innerContact (e, true)) (cuts.contact (e, true)) ⊆ W e := by
    rw [← cuts.range_middlePath]
    exact hmiddle e
  obtain ⟨p, ends, sep, avoid, radial, hnear⟩ :=
    cuts.exists_polygonal_middle_routes h hG hW
      (fun e => subset_union_right.trans (subset_union_left.trans (hparts e)))
  have replacements (e : Fin G.edges.length) : ∃ q : Route, q.IsSimple ∧
      q.start = cuts.innerContact (e, false) ∧ q.finish = cuts.innerContact (e, true) ∧
      q.support ⊆ (extendMiddle cuts p e).support := by
    have hs := extendMiddle_end cuts p e false
    have hf := extendMiddle_end cuts p e true
    have hne : (extendMiddle cuts p e).start ≠ (extendMiddle cuts p e).finish := by
      change (extendMiddle cuts p e).endpoint false ≠ (extendMiddle cuts p e).endpoint true
      rw [hs, hf]
      exact (cuts.innerContact_injective h hG).ne (by simp)
    obtain ⟨q, hq, he, hg, hw⟩ :=
      (extendMiddle cuts p e).exists_simple_replacement_subset_support hne
    exact ⟨q, hq, he.trans hs, hg.trans hf, hw⟩
  choose q hs using replacements
  have support (e : Fin G.edges.length) {z : ℂ} (hz : z ∈ (q e).support) :
      z ∈ (p e).support ∨ ∃ b : Bool,
        z ∈ segment ℝ (cuts.innerContact (e, b)) (cuts.contact (e, b)) :=
    extendMiddle_mem cuts p ends e ((hs e).2.2.2 hz)
  let endpoint (e : Fin G.edges.length) := And.intro (hs e).1
    (And.intro (hs e).2.1 (hs e).2.2.1)
  refine ⟨q, endpoint, ?_, ?_, ?_, ?_⟩
  · intro e
    apply hhomotopy e
    rw [show range ((q e).toPath.cast (endpoint e).2.1.symm (endpoint e).2.2.symm) =
        (q e).support by
      change range (q e).toPath = (q e).support
      rw [← (q e).image_toPath_extend]
      exact ((q e).toPath.image_extend_of_subset Subset.rfl).symm]
    intro z hz
    rcases support e hz with hm | ⟨b, hb⟩
    · exact hnear e hm
    · cases b
      · exact hparts e (Or.inl (Or.inl hb))
      · exact hparts e (Or.inr hb)
  · intro e f hef
    apply Set.disjoint_left.mpr
    intro z hz hw
    rcases support e hz with hme | ⟨b, hb⟩
    · rcases support f hw with hmf | ⟨c, hc⟩
      · exact Set.disjoint_left.mp (sep hef) hme hmf
      · exact Set.disjoint_left.mp (radial e (f, c) hef.symm) hme
          (outer_subset_radial cuts (f, c) hc)
    rcases support f hw with hmf | ⟨c, hc⟩
    · exact Set.disjoint_left.mp (radial f (e, b) hef) hmf
        (outer_subset_radial cuts (e, b) hb)
    have hne : ((e, b) : G.Dart) ≠ (f, c) := fun he => hef (congrArg Prod.fst he)
    exact Set.disjoint_left.mp (outerSegments_disjoint cuts h hG hne) hb hc
  · intro e v hv
    apply Set.disjoint_left.mpr
    intro z hz hb
    rcases support e hz with hme | ⟨side, hside⟩
    · exact Set.disjoint_left.mp (avoid e v hv) hme
        (Metric.closedBall_subset_closedBall (by linarith [cuts.radius_pos v hv])
          (Metric.ball_subset_closedBall hb))
    · exact outer_avoids_quarter_disk cuts hG (e, side) v hv hside hb
  · intro e d z hz hw
    rcases support e hw with hme | ⟨b, hb⟩
    · exact (Set.disjoint_left.mp (avoid e d.vertex (vertex_mem hG d)) hme
        (inner_subset_halfDisk cuts d (vertex_mem hG d) hz)).elim
    · obtain ⟨he, hz'⟩ := inner_outer_contact cuts h hG hz hb
      exact ⟨congrArg Prod.fst he, hz'⟩

end Cslib.Complexity.Graph.ContinuousDrawing
