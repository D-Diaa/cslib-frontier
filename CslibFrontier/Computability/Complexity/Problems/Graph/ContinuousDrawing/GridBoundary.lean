/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.ProtectedMiddle
public import CslibFrontier.Foundations.Geometry.Orthogonal.GridCover

/-!
# Grid cells at protected edge joins

For sufficiently small mesh, a cell meeting both a middle path and an inner
radial tail must contain their join. If the join lies in an open grid cell,
that cell is the only marked cell meeting the tail. The boundary of the full
cover can meet the cut drawing only on the two protected tails.
-/

public section

namespace Cslib.Complexity.Graph.ContinuousDrawing

open Cslib.Orthogonal Set

variable {G : Graph} {D : ContinuousDrawing G}

/-- If a fine grid puts a protected join inside an open cell, that cell is the only
one intersecting both the middle path and the corresponding inner radial segment. -/
theorem DiskCuts.exists_mesh_bound_for_innerSegment (cuts : D.DiskCuts) (h : D.IsEmbedding)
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
theorem DiskCuts.exists_mesh_bound_for_middlePath_boundary (cuts : D.DiskCuts) (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (e : Fin G.edges.length) :
    ∃ δ > 0, ∀ (g : SquareGrid), g.mesh < δ → ∃ cells : Finset Point,
      (∀ c, c ∈ cells ↔ (g.cell c ∩ range (cuts.middlePath e)).Nonempty) ∧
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
  refine ⟨cells, hmark, Set.disjoint_left.mpr (fun _ hz => (hB hz).2), ?_,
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

end Cslib.Complexity.Graph.ContinuousDrawing
