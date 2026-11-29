/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.ProtectedMiddle
public import CslibFrontier.Foundations.Geometry.Orthogonal.GridCover
public import CslibFrontier.Foundations.Geometry.Polygonal.RoutePath
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.ClosedRouteSides
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Certificate
import CslibFrontier.Foundations.Geometry.Orthogonal.GridCycle
import CslibFrontier.Foundations.Geometry.Polygonal.Neighborhood
import CslibFrontier.Foundations.Geometry.Polygonal.RouteInterior
import CslibFrontier.Foundations.Geometry.Polygonal.RouteIntersectionParity

/-!
# Grid cells at protected edge joins

For sufficiently small mesh, a cell meeting both a middle path and an inner
radial tail must contain their join. If the join lies in an open grid cell,
that cell is the only marked cell meeting the tail. The boundary of the full
cover can meet the cut drawing only on the two protected tails.
-/

public section

namespace Cslib.Complexity.Graph.ContinuousDrawing

open Cslib.Orthogonal Set RotationSystem

variable {G : Graph} {D : ContinuousDrawing G}

/-- If a fine grid puts a protected join inside an open cell, that cell is the only
one intersecting both the middle path and the corresponding inner radial segment. -/
private theorem DiskCuts.exists_mesh_bound_for_innerSegment (cuts : D.DiskCuts) (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (d : G.Dart) :
    ∃ δ > 0, ∀ (g : SquareGrid), g.mesh < δ → ∀ (c : Point),
      cuts.innerContact d ∈ g.openCell c → ∀ j : Point,
      (g.cell j ∩ range (cuts.middlePath d.1)).Nonempty →
      (g.cell j ∩ cuts.innerSegment d).Nonempty → j = c := by
  have hbetween : Wbtw ℝ (D.vertex d.vertex) (cuts.innerContact d) (cuts.contact d) :=
    mem_segment_iff_wbtw.mp (lineMap_mem_segment ℝ _ _ ⟨by norm_num, by norm_num⟩)
  obtain ⟨r, hr, hnear⟩ := cuts.exists_ball_middlePath_eq_outerSegment h hG d
  obtain ⟨δ, hδ, hcell⟩ := SquareGrid.exists_mesh_bound_for_tail
    (isCompact_range (cuts.middlePath d.1).continuous) hbetween
    (fun _ hz hw => (cuts.eq_innerContact_of_mem_middlePath_innerSegment h hG hw hz).2)
    hr (fun z hz => (hnear z hz.2).mp hz.1)
  exact ⟨δ, hδ, fun g hg c hc j hj ht =>
    (SquareGrid.cell_eq_of_mem_openCell_of_mem_cell hc (hcell g hg j hj ht)).symm⟩

/-- For a fine grid around a protected middle path, the boundary avoids the
middle path and can meet the rest of the cut drawing only on the two inner
tails. The original endpoint vertices remain joined outside the boundary. -/
private theorem DiskCuts.exists_mesh_bound_for_middlePath_boundary (cuts : D.DiskCuts)
    (h : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (e : Fin G.edges.length) :
    ∃ δ > 0, ∀ (g : SquareGrid), g.mesh < δ → ∃ cells : Finset Point,
      (∀ c, c ∈ cells ↔ (g.cell c ∩ range (cuts.middlePath e)).Nonempty) ∧
      (∀ c ∈ cells, ∀ v ∈ G.vertices, D.vertex v ∉ g.cell c) ∧
      Disjoint (g.boundarySupport cells) (range (cuts.middlePath e)) ∧
      g.boundarySupport cells ∩ cuts.support ⊆
        cuts.innerSegment (e, false) ∪ cuts.innerSegment (e, true) ∧
      JoinedIn (g.boundarySupport cells)ᶜ
        (D.vertex (G.edgeEndpoint e false)) (D.vertex (G.edgeEndpoint e true)) := by
  let A := range (cuts.middlePath e)
  obtain ⟨ε, hε, hvertex, htrim, hradial, _, hjoin⟩ :=
    cuts.exists_thickening_middlePath h hG e
  refine ⟨ε / 3, by linarith, fun g hg => ?_⟩
  obtain ⟨cells, hmark, _, hside⟩ := g.exists_cover
    (isCompact_range (cuts.middlePath e).continuous)
  have hB : g.boundarySupport cells ⊆ Metric.thickening (3 * g.mesh) A \ A := by
    intro z hz
    obtain ⟨f, hf⟩ := mem_iUnion.mp hz
    obtain ⟨hf, hz⟩ := mem_iUnion.mp hf
    exact hside f hf hz
  have hU := hB.trans ((sdiff_subset : _ ⊆ Metric.thickening (3 * g.mesh) A).trans
    (Metric.thickening_mono (by linarith : 3 * g.mesh ≤ ε) A))
  have hcell c (hc : c ∈ cells) :=
    (g.cell_subset_thickening_of_meets ((hmark c).mp hc)).trans
      (Metric.thickening_mono (by linarith : 3 * g.mesh ≤ ε) A)
  refine ⟨cells, hmark, fun c hc v hv hvc => hvertex v hv (hcell c hc hvc),
    Set.disjoint_left.mpr (fun _ hz => (hB hz).2), ?_,
    hjoin.mono (compl_subset_compl.mpr hU)⟩
  rintro z ⟨hz, (hv | ht) | hd⟩
  · obtain ⟨v, hv, rfl⟩ := hv
    exact (hvertex v hv (hU hz)).elim
  · obtain ⟨f, hf⟩ := mem_iUnion.mp ht
    by_cases hfe : f = e
    · subst f
      have hm : z ∈ range (cuts.middlePath e) := by
        rw [cuts.range_middlePath]
        exact Or.inl (Or.inr hf)
      exact ((hB hz).2 hm).elim
    · exact (Set.disjoint_left.mp (htrim f hfe) (hU hz) hf).elim
  · obtain ⟨⟨f, side⟩, hf⟩ := mem_iUnion.mp hd
    by_cases hfe : f = e
    · subst f
      rw [cuts.radialSegment_eq_union_inner_outer] at hf
      rcases hf with hf | hf
      · cases side
        · exact Or.inl hf
        · exact Or.inr hf
      · apply ((hB hz).2 ?_).elim
        change z ∈ range (cuts.middlePath e)
        rw [cuts.range_middlePath]
        cases side
        · exact Or.inl (Or.inl hf)
        · exact Or.inr hf
    · exact (Set.disjoint_left.mp (hradial (f, side) hfe) (hU hz) hf).elim

/-- The exposed boundary of a grid cover of a protected middle path is disjoint
from the middle path. It meets the cut drawing only on the two inner tails, once
on each tail and away from grid vertices. Both original endpoint vertices are
joined in its complement. -/
private theorem DiskCuts.exists_middlePath_grid_boundary (cuts : D.DiskCuts) (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (e : Fin G.edges.length) :
    ∃ (g : SquareGrid) (cells : Finset Point),
      Disjoint (g.boundarySupport cells) (range (cuts.middlePath e)) ∧
      g.boundarySupport cells ∩ cuts.support ⊆
        cuts.innerSegment (e, false) ∪ cuts.innerSegment (e, true) ∧
      JoinedIn (g.boundarySupport cells)ᶜ
        (D.vertex (G.edgeEndpoint e false)) (D.vertex (G.edgeEndpoint e true)) ∧
      ∀ side : Bool, (∀ j, g.point j ∉ cuts.innerSegment (e, side)) ∧
        ∃! z, z ∈ cuts.innerSegment (e, side) ∩ g.boundarySupport cells := by
  obtain ⟨δ, hδ, hgrid⟩ := cuts.exists_mesh_bound_for_middlePath_boundary h hG e
  choose bound hbound htail using fun side : Bool =>
    cuts.exists_mesh_bound_for_innerSegment h hG (e, side)
  let r := min δ (min (bound false) (bound true))
  have hr : 0 < r := lt_min hδ (lt_min (hbound false) (hbound true))
  have hr' : r / 2 < r := by linarith
  obtain ⟨g, hg, hins, hverts⟩ := SquareGrid.exists_translation_avoiding_contacts
    (r / 2) (by linarith) (fun side : Bool => cuts.innerContact (e, side))
    (fun side : Bool => D.vertex (G.edgeEndpoint e side))
    (fun side : Bool => cuts.innerContact (e, side))
  obtain ⟨cells, hmark, havoid, hdisj, hs, hjoin⟩ := hgrid g (hg ▸ hr'.trans_le (min_le_left _ _))
  refine ⟨g, cells, hdisj, hs, hjoin, fun side => ⟨hverts side, ?_⟩⟩
  obtain ⟨c, hc⟩ := hins side
  have hsmall : g.mesh < bound side := by
    rw [hg]
    apply hr'.trans_le
    cases side
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hm : cuts.innerContact (e, side) ∈ range (cuts.middlePath e) := by
    cases side
    · exact ⟨0, (cuts.middlePath e).source⟩
    · exact ⟨1, (cuts.middlePath e).target⟩
  have hcMark := (hmark c).mpr
    ⟨_, interior_subset ((g.interior_cell c).symm ▸ hc), hm⟩
  exact g.existsUnique_mem_boundarySupport_of_tail
    (havoid c hcMark _ (vertex_mem hG (e, side))) hc hcMark
    (fun j hj hmeet => htail side g hsmall c hc j ((hmark j).mp hj) hmeet)

/-- A protected middle path has a simple closed polygonal route meeting the cut
drawing exactly once on each tail, in the interior of a segment of the closed
route. Both original endpoint vertices are joined outside the route. -/
theorem DiskCuts.exists_middlePath_boundary_cycle (cuts : D.DiskCuts) (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (e : Fin G.edges.length) :
    ∃ p : Cslib.Polygonal.Route, p.IsSimple ∧ p.finish = p.start ∧
      Disjoint p.support (range (cuts.middlePath e)) ∧
      p.support ∩ cuts.support ⊆ cuts.innerSegment (e, false) ∪ cuts.innerSegment (e, true) ∧
      JoinedIn p.supportᶜ (D.vertex (G.edgeEndpoint e false)) (D.vertex (G.edgeEndpoint e true)) ∧
      ∀ side : Bool, (∀ k : Fin (p.segments + 1), p.point k ∉ cuts.innerSegment (e, side)) ∧
        ∃! z, z ∈ cuts.innerSegment (e, side) ∩ p.support := by
  obtain ⟨g, cells, hmiddle, hcut, hout, ht⟩ := cuts.exists_middlePath_grid_boundary h hG e
  obtain ⟨z, hz, huniq⟩ := (ht false).2
  obtain ⟨f, hf⟩ := mem_iUnion.mp hz.2
  obtain ⟨hf, hzside⟩ := mem_iUnion.mp hf
  obtain ⟨v, w, hw, he⟩ := exists_cycle_mem_edges_gridBoundary hf
  let p := g.walkRoute w
  have hlen : 0 < w.length := by have := hw.three_le_length; omega
  have hsub : p.support ⊆ g.boundarySupport cells := by
    change (g.walkRoute w).support ⊆ _
    rw [g.support_walkRoute hlen]
    intro y hy
    obtain ⟨s, hs⟩ := mem_iUnion.mp hy
    obtain ⟨hs, hy⟩ := mem_iUnion.mp hs
    have hmarked := edgeSet_gridBoundary cells ▸ w.edges_subset_edgeSet hs
    exact mem_iUnion.mpr ⟨s, mem_iUnion.mpr ⟨hmarked, hy⟩⟩
  have hzs : z ∈ p.support := by
    change z ∈ (g.walkRoute w).support
    rw [g.support_walkRoute hlen]
    exact mem_iUnion.mpr ⟨f, mem_iUnion.mpr ⟨he, hzside⟩⟩
  have hdisj := hmiddle.mono_left hsub
  have houter := hout.mono (compl_subset_compl.mpr hsub)
  have hinner : JoinedIn p.supportᶜ
      (cuts.innerContact (e, false)) (cuts.innerContact (e, true)) :=
    ⟨cuts.middlePath e, fun t hs => Set.disjoint_left.mp hdisj hs (mem_range_self t)⟩
  have hnodes (side : Bool) (k : Fin (p.segments + 1)) :
      p.point k ∉ cuts.innerSegment (e, side) :=
    (ht side).1 (w.getVert k.val)
  have htailNe (side : Bool) :
      D.vertex (G.edgeEndpoint e side) ≠ cuts.innerContact (e, side) :=
    (cuts.innerContact_ne_vertex (e, side) (vertex_mem hG (e, side))).symm
  have hsimple := g.isSimple_walkRoute_of_isCycle hw
  have hclosed := (g.start_eq_finish_walkRoute w).symm
  have hfirst : ∃! y, y ∈ cuts.innerSegment (e, false) ∩ p.support :=
    ⟨z, ⟨hz.1, hzs⟩, fun y hy => huniq y ⟨hy.1, hsub hy.2⟩⟩
  have hodd := hsimple.intersectionParity_line_eq_true houter.source_mem hinner.source_mem
    (hnodes false) hfirst
  have hparity := hsimple.intersectionParity_lines_eq_of_joinedIn hclosed
    (htailNe false) (htailNe true) houter hinner (hnodes false) (hnodes true)
  have hsecond : (cuts.innerSegment (e, true) ∩ p.support).Nonempty := by
    by_contra! hempty
    have hno := Set.disjoint_iff_inter_eq_empty.mpr hempty
    have hz := Cslib.Polygonal.Route.intersectionParity_eq_zero_of_disjoint
      (p := p) (r := Cslib.Polygonal.Route.line _ _)
      (by rw [Cslib.Polygonal.Route.support_line]; exact hno.symm)
    rw [hodd] at hparity
    exact Bool.noConfusion (hparity.trans hz)
  obtain ⟨y, hy⟩ := hsecond
  obtain ⟨x, _, hx⟩ := (ht true).2
  refine ⟨p, hsimple, hclosed, hdisj, (inter_subset_inter_left _ hsub).trans hcut,
    houter, fun side => ?_⟩
  refine ⟨hnodes side, ?_⟩
  cases side
  · exact hfirst
  · exact ⟨y, hy, fun a ha => (hx a ⟨ha.1, hsub ha.2⟩).trans (hx y ⟨hy.1, hsub hy.2⟩).symm⟩

/-- A simple closed boundary around a protected middle path, with the two
tail crossings recorded as strict parameters on both routes. -/
structure DiskCuts.MiddleBoundary (cuts : D.DiskCuts) (e : Fin G.edges.length) where
  /-- The oriented boundary route. -/
  route : Polygonal.Route
  /-- Its only repeated point at distinct times is its starting point at closure. -/
  simple : route.IsSimple
  /-- The route closes. -/
  closed : route.finish = route.start
  /-- The boundary segment containing the crossing at each indexed end. -/
  index : Bool → Fin route.segments
  /-- The strict local boundary parameter at each crossing. -/
  boundaryTime : Bool → ℝ
  /-- The strict local tail parameter, measured outwards from the vertex. -/
  tailTime : Bool → ℝ
  /-- Crossings are away from the listed boundary vertices. -/
  boundaryTime_mem : ∀ side, boundaryTime side ∈ Ioo 0 1
  /-- Crossings are away from the original vertices and inner contacts. -/
  tailTime_mem : ∀ side, tailTime side ∈ Ioo 0 1
  /-- The boundary and tail parameters name the same point. -/
  contact_eq : ∀ side, route.eval (index side) (boundaryTime side) =
    AffineMap.lineMap (D.vertex (G.edgeEndpoint e side)) (cuts.innerContact (e, side))
      (tailTime side)
  /-- The two indexed ends have distinct geometric crossings, including for loops. -/
  contact_ne : route.eval (index false) (boundaryTime false) ≠
    route.eval (index true) (boundaryTime true)
  /-- The crossings account for the entire intersection with the cut drawing. -/
  support_inter : route.support ∩ cuts.support =
    {route.eval (index false) (boundaryTime false), route.eval (index true) (boundaryTime true)}
  /-- Both outward tails traverse the boundary from the same oriented side. -/
  coherent :
    let direction (side : Bool) := ((cuts.innerContact (e, side) -
      D.vertex (G.edgeEndpoint e side)) /
      (route.point (index side).succ - route.point (index side).castSucc)).im
    0 < direction false * direction true

/-- A protected middle path admits an oriented boundary with two coherent
transverse crossings on the outward tails. -/
theorem DiskCuts.exists_middleBoundary (cuts : D.DiskCuts) (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (e : Fin G.edges.length) :
    Nonempty (cuts.MiddleBoundary e) := by
  classical
  obtain ⟨p, hp, hc, hm, hsub, hj, htail⟩ := cuts.exists_middlePath_boundary_cycle h hG e
  let v (side : Bool) := D.vertex (G.edgeEndpoint e side)
  let a (side : Bool) := cuts.innerContact (e, side)
  have hout (side : Bool) : v side ∉ p.support := by
    cases side
    · exact hj.source_mem
    · exact hj.target_mem
  have hin (side : Bool) : a side ∉ p.support := by
    apply fun hs => Set.disjoint_left.mp hm hs ?_
    cases side
    · exact ⟨0, (cuts.middlePath e).source⟩
    · exact ⟨1, (cuts.middlePath e).target⟩
  choose z hz huniq using fun side => (htail side).2
  have hr (side : Bool) :
      ∃ (i : Fin p.segments) (s t : ℝ), s ∈ Ioo 0 1 ∧ t ∈ Ioo 0 1 ∧
        p.eval i s = z side ∧ AffineMap.lineMap (v side) (a side) t = z side := by
    obtain ⟨i, s, hs, he⟩ := (p.mem_support_iff _).mp (hz side).2
    have hs' : s ∈ Ioo 0 1 := by
      by_contra hs'
      obtain ⟨k, hk, _⟩ := Polygonal.Route.exists_point_at_end_parameter i hs hs'
      exact (htail side).1 k ((he.symm.trans hk) ▸ (hz side).1)
    have hzt : z side ∈ openSegment ℝ (v side) (a side) :=
      mem_openSegment_of_ne_left_right (fun he => hout side (he ▸ (hz side).2))
        (fun he => hin side (he ▸ (hz side).2)) (hz side).1
    rw [openSegment_eq_image_lineMap] at hzt
    obtain ⟨t, ht, hzt⟩ := hzt
    exact ⟨i, s, t, hs', ht, he, hzt⟩
  choose i s t hs ht hpz htz using hr
  have h1 (side : Bool) : z side ∈ cuts.support :=
    Or.inr (mem_iUnion.mpr
      ⟨(e, side), cuts.innerSegment_subset_radialSegment (e, side) (hz side).1⟩)
  refine ⟨{
    route := p
    simple := hp
    closed := hc
    index := i
    boundaryTime := s
    tailTime := t
    boundaryTime_mem := hs
    tailTime_mem := ht
    contact_eq := fun side => (hpz side).trans (htz side).symm
    contact_ne := ?_
    support_inter := ?_
    coherent := ?_ }⟩
  · rw [hpz false, hpz true]
    intro he
    have hzBoth : z false ∈ cuts.innerSegment (e, true) := he.symm ▸ (hz true).1
    have hv := (cuts.eq_vertex_of_mem_radialSegments h hG (by simp)
      (cuts.innerSegment_subset_radialSegment (e, false) (hz false).1)
      (cuts.innerSegment_subset_radialSegment (e, true) hzBoth)).2
    change z false = v false at hv
    exact hout false (hv ▸ (hz false).2)
  · rw [hpz false, hpz true]
    apply Set.Subset.antisymm
    · intro y hy
      rcases hsub hy with hf | ht'
      · exact mem_insert_iff.mpr (.inl (huniq false y ⟨hf, hy.1⟩))
      · exact mem_insert_iff.mpr (.inr (mem_singleton_iff.mpr (huniq true y ⟨ht', hy.1⟩)))
    · intro y hy
      rcases mem_insert_iff.mp hy with rfl | hy
      · exact ⟨(hz false).2, h1 false⟩
      · obtain rfl := mem_singleton_iff.mp hy
        exact ⟨(hz true).2, h1 true⟩
  · exact hp.mul_direction_im_pos_of_joinedIn hc v a
      (fun side => (cuts.innerContact_ne_vertex (e, side) (vertex_mem hG (e, side))).symm)
      i s t hs ht (fun side => (hpz side).trans (htz side).symm)
      (fun side _ hx _ hy => (huniq side _ hx).trans (huniq side _ hy).symm) hj

/-- The normalized time along the whole boundary at the indicated tail crossing. -/
noncomputable def DiskCuts.MiddleBoundary.time {cuts : D.DiskCuts} {e : Fin G.edges.length}
    (B : cuts.MiddleBoundary e) (side : Bool) : ℝ :=
  B.route.position (B.index side) (B.boundaryTime side) / B.route.segments

/-- A strict local crossing parameter gives an interior time on the boundary. -/
theorem DiskCuts.MiddleBoundary.time_mem {cuts : D.DiskCuts} {e : Fin G.edges.length}
    (B : cuts.MiddleBoundary e) (side : Bool) : B.time side ∈ Ioo 0 1 := by
  have hpos : 0 < (B.route.segments : ℝ) := by positivity
  have ht := B.boundaryTime_mem side
  have hi0 : 0 ≤ ((B.index side).val : ℝ) := Nat.cast_nonneg _
  have hi1 : ((B.index side).val : ℝ) + 1 ≤ B.route.segments := by
    exact_mod_cast (B.index side).isLt
  change (0 < (((B.index side).val : ℝ) + B.boundaryTime side) / B.route.segments) ∧
    (((B.index side).val : ℝ) + B.boundaryTime side) / B.route.segments < 1
  exact ⟨div_pos (by linarith [ht.1]) hpos, (div_lt_one hpos).mpr (by linarith [ht.2])⟩

/-- At a normalized crossing time, traversal evaluates to the recorded crossing. -/
theorem DiskCuts.MiddleBoundary.eval_time {cuts : D.DiskCuts} {e : Fin G.edges.length}
    (B : cuts.MiddleBoundary e) (side : Bool) :
    B.route.toPath.extend (B.time side) = B.route.eval (B.index side) (B.boundaryTime side) :=
  B.route.toPath_extend_eq_eval _ ⟨(B.boundaryTime_mem side).1.le, (B.boundaryTime_mem side).2.le⟩

/-- Distinct tail crossings occur at distinct normalized times. -/
theorem DiskCuts.MiddleBoundary.time_ne {cuts : D.DiskCuts} {e : Fin G.edges.length}
    (B : cuts.MiddleBoundary e) : B.time false ≠ B.time true := fun he =>
  B.contact_ne ((B.eval_time false).symm.trans
    ((congrArg B.route.toPath.extend he).trans (B.eval_time true)))

/-- The two cyclic arcs between the tail crossings cover the part of the
boundary in the cut complement. Each arc is path connected. -/
theorem DiskCuts.MiddleBoundary.arcs {cuts : D.DiskCuts} {e : Fin G.edges.length}
    (B : cuts.MiddleBoundary e) :
    let f := B.route.toPath.extend
    let u := min (B.time false) (B.time true)
    let v := max (B.time false) (B.time true)
    let A := f '' Ioo u v
    let C := f '' (Ico 0 u ∪ Ioc v 1)
    IsPathConnected A ∧ IsPathConnected C ∧ Disjoint A C ∧
      A ∪ C = B.route.support \ cuts.support := by
  have hc : {B.route.toPath.extend (min (B.time false) (B.time true)),
      B.route.toPath.extend (max (B.time false) (B.time true))} =
        B.route.support ∩ cuts.support := by
    rw [B.support_inter, ← B.eval_time false, ← B.eval_time true]
    rcases le_total (B.time false) (B.time true) with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, Set.pair_comm]
  have hlt : min (B.time false) (B.time true) < max (B.time false) (B.time true) := by
    rcases lt_or_gt_of_ne B.time_ne with h | h
    · simpa only [min_eq_left h.le, max_eq_right h.le]
    · simpa only [min_eq_right h.le, max_eq_left h.le]
  obtain ⟨hA, hC, hd, he⟩ := B.simple.support_sdiff_pair_eq_arcs B.closed
    (lt_min (B.time_mem false).1 (B.time_mem true).1) hlt
    (max_lt (B.time_mem false).2 (B.time_mem true).2)
  exact ⟨hA, hC, hd, he.trans (by rw [hc, inter_comm, Set.sdiff_inter_self_eq_sdiff])⟩

/-- At the two tail crossings, the two complementary arcs approach opposite sides
of the outward radial lines. The arc between the crossing times approaches the
earlier tail on one side and the later tail on the other. The arc through the
start of the route approaches the complementary pair. -/
theorem DiskCuts.MiddleBoundary.arcs_approach_tail_sides {cuts : D.DiskCuts}
    {e : Fin G.edges.length} (B : cuts.MiddleBoundary e) :
    let f := B.route.toPath.extend
    let u := min (B.time false) (B.time true)
    let v := max (B.time false) (B.time true)
    let A := f '' Ioo u v
    let C := f '' (Ico 0 u ∪ Ioc v 1)
    ∃ (early : Bool) (sign : ℝ), (sign = 1 ∨ sign = -1) ∧ ∀ (side : Bool) (r : ℝ), 0 < r →
      let z := B.route.eval (B.index side) (B.boundaryTime side)
      let vertex := D.vertex (G.edgeEndpoint e side)
      let raySide w := ((w - vertex) / (cuts.innerContact (e, side) - vertex)).im
      let σ := if side = early then sign else -sign
      (∃ w ∈ A ∩ Metric.ball z r, 0 < raySide w * σ) ∧
        (∃ w ∈ C ∩ Metric.ball z r, 0 < raySide w * (-σ)) := by
  intro f u v A C
  let early := if B.time false < B.time true then false else true
  have htime : B.time early = u ∧ B.time (!early) = v := by
    by_cases h : B.time false < B.time true
    · simp [early, h, u, v, min_eq_left h.le, max_eq_right h.le]
    · have hs : B.time true < B.time false := lt_of_le_of_ne (le_of_not_gt h) B.time_ne.symm
      simp [early, h, u, v, min_eq_right hs.le, max_eq_left hs.le]
  have huv : u < v := by
    rcases lt_or_gt_of_ne B.time_ne with h | h
    · simpa only [u, v, min_eq_left h.le, max_eq_right h.le]
    · simpa only [u, v, min_eq_right h.le, max_eq_left h.le]
  let p := B.route
  let vertex (side : Bool) := D.vertex (G.edgeEndpoint e side)
  let tip (side : Bool) := cuts.innerContact (e, side)
  let tangent (side : Bool) := p.point (B.index side).succ - p.point (B.index side).castSucc
  let ratio (side : Bool) := (tip side - vertex side) / tangent side
  let k (side : Bool) := (tangent side / (tip side - vertex side)).im
  have hcoh : 0 < (ratio false).im * (ratio true).im := B.coherent
  have hnonzero (side : Bool) : (ratio side).im ≠ 0 := by
    intro h
    cases side
    · exact hcoh.ne' (by rw [h, zero_mul])
    · exact hcoh.ne' (by rw [h, mul_zero])
  have htip (side : Bool) : vertex side ≠ tip side := by
    intro he
    exact hnonzero side (by simp [ratio, he])
  have hnorm (side : Bool) : 0 < Complex.normSq (ratio side) :=
    Complex.normSq_pos.mpr (fun he => hnonzero side (by rw [he, Complex.zero_im]))
  have hform (side : Bool) : k side = -(ratio side).im / Complex.normSq (ratio side) := by
    dsimp only [k, ratio]
    rw [← Complex.inv_im, inv_div]
  have hprod : 0 < k false * k true := by
    rw [hform false, hform true, div_mul_div_comm, neg_mul_neg]
    exact div_pos hcoh (mul_pos (hnorm false) (hnorm true))
  let sign : ℝ := if 0 < k early then 1 else -1
  have hsign : sign = 1 ∨ sign = -1 := by
    unfold sign
    split <;> simp
  have hk (side : Bool) : 0 < k side * sign := by
    rcases mul_pos_iff.mp hprod with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
    · have hpositive (side : Bool) : 0 < k side := by cases side <;> assumption
      simpa only [sign, hpositive early, ↓reduceIte, mul_one] using hpositive side
    · have hnegative (side : Bool) : k side < 0 := by cases side <;> assumption
      simpa only [sign, not_lt.mpr (hnegative early).le, ↓reduceIte, mul_neg_one, neg_pos]
        using hnegative side
  refine ⟨early, sign, hsign, fun side r hr => ?_⟩
  let i := B.index side
  let s := B.boundaryTime side
  let τ (t : ℝ) := p.position i t / p.segments
  let ev := p.eval i
  let z := ev s
  have hτ : Continuous τ := by
    dsimp only [τ, Polygonal.Route.position]
    fun_prop
  have hev : Continuous ev := AffineMap.lineMap_continuous
  have mono : StrictMono τ := by
    intro x y hxy
    dsimp only [τ, Polygonal.Route.position]
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  have hδ : 0 < (v - u) / 2 := half_pos (sub_pos.mpr huv)
  let U := ev ⁻¹' Metric.ball z r ∩ (Ioo 0 1 ∩ τ ⁻¹' Metric.ball (B.time side) ((v - u) / 2))
  have hU : IsOpen U := (Metric.isOpen_ball.preimage hev).inter
    (isOpen_Ioo.inter (Metric.isOpen_ball.preimage hτ))
  have hsU : s ∈ U := ⟨Metric.mem_ball_self hr, B.boundaryTime_mem side, Metric.mem_ball_self hδ⟩
  obtain ⟨δ, hδ₀, hnear⟩ := Metric.isOpen_iff.mp hU s hsU
  let l := s - δ / 2
  let m := s + δ / 2
  have hl : l ∈ U := hnear (by
    rw [Metric.mem_ball, Real.dist_eq, show l - s = -(δ / 2) by dsimp [l]; ring, abs_neg,
      abs_of_pos (half_pos hδ₀)]
    exact half_lt_self hδ₀)
  have hm : m ∈ U := hnear (by
    rw [Metric.mem_ball, Real.dist_eq, show m - s = δ / 2 by dsimp [m]; ring,
      abs_of_pos (half_pos hδ₀)]
    exact half_lt_self hδ₀)
  have hbounds {t : ℝ} (ht : t ∈ U) : τ t ∈ Icc 0 1 := by
    have hpos := p.position_mem i ⟨ht.2.1.1.le, ht.2.1.2.le⟩
    exact ⟨div_nonneg hpos.1 (by positivity), (div_le_one (by positivity)).mpr hpos.2⟩
  have hwindow {t : ℝ} (ht : t ∈ U) : |τ t - B.time side| < (v - u) / 2 := by
    have h : τ t ∈ Metric.ball (B.time side) ((v - u) / 2) := ht.2.2
    rwa [Metric.mem_ball, Real.dist_eq] at h
  have eval_at {t : ℝ} (ht : t ∈ U) : f (τ t) = ev t :=
    p.toPath_extend_eq_eval i ⟨ht.2.1.1.le, ht.2.1.2.le⟩
  have hleft : τ l < B.time side := mono (sub_lt_self _ (half_pos hδ₀))
  have hright : B.time side < τ m := mono (lt_add_of_pos_right _ (half_pos hδ₀))
  let sideCoord w := ((w - vertex side) / (tip side - vertex side)).im
  have hside (t : ℝ) : sideCoord (ev t) = (t - s) * k side :=
    Polygonal.lineMap_side_eq_mul_of_intersection (htip side) (B.contact_eq side).symm t
  have hlSide : 0 < sideCoord (ev l) * (-sign) := by
    rw [hside, show l - s = -(δ / 2) by dsimp [l]; ring]
    convert mul_pos (half_pos hδ₀) (hk side) using 1
    ring
  have hmSide : 0 < sideCoord (ev m) * sign := by
    rw [hside, show m - s = δ / 2 by dsimp [m]; ring, mul_assoc]
    exact mul_pos (half_pos hδ₀) (hk side)
  by_cases h : side = early
  · have hAt : B.time side = u := (congrArg B.time h).trans htime.1
    have hmA : ev m ∈ A := by
      refine ⟨τ m, ⟨hAt ▸ hright, ?_⟩, eval_at hm⟩
      have hm' := (abs_lt.mp (hwindow hm)).2
      rw [hAt] at hm'
      linarith
    have hlC : ev l ∈ C :=
      ⟨τ l, .inl ⟨(hbounds hl).1, hAt ▸ hleft⟩, eval_at hl⟩
    simp only [ite_eq_left h]
    exact ⟨⟨ev m, ⟨hmA, hm.1⟩, hmSide⟩, ⟨ev l, ⟨hlC, hl.1⟩, hlSide⟩⟩
  · have heq := Bool.eq_not_of_ne h
    have hAt : B.time side = v := (congrArg B.time heq).trans htime.2
    have hlA : ev l ∈ A := by
      refine ⟨τ l, ⟨?_, hAt ▸ hleft⟩, eval_at hl⟩
      have hl' := (abs_lt.mp (hwindow hl)).1
      rw [hAt] at hl'
      linarith
    have hmC : ev m ∈ C :=
      ⟨τ m, .inr ⟨hAt ▸ hright, (hbounds hm).2⟩, eval_at hm⟩
    simp only [ite_eq_right h, neg_neg]
    exact ⟨⟨ev l, ⟨hlA, hl.1⟩, hlSide⟩, ⟨ev m, ⟨hmC, hm.1⟩, hmSide⟩⟩

end Cslib.Complexity.Graph.ContinuousDrawing
