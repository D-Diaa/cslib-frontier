/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.ProtectedMiddle
public import CslibFrontier.Foundations.Geometry.Orthogonal.GridCover
public import CslibFrontier.Foundations.Geometry.Polygonal.Route
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Certificate
import CslibFrontier.Foundations.Geometry.Orthogonal.GridCycle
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

end Cslib.Complexity.Graph.ContinuousDrawing
