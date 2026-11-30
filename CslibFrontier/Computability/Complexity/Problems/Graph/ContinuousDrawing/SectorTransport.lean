/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.SectorSamples
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.Polygonal
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.Rotation
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Certificate

/-!
# Transport of corner samples to polygonal embeddings

A single polygonal replacement preserves joins among samples in the clockwise
vertex sectors. In the replacement, each sample lies in the component incident
to both boundary sides of its sector.
-/

public section

namespace Cslib.Complexity.Graph.ContinuousDrawing.DiskCuts

open Metric RotationSystem Set

variable {G : Graph} {D : ContinuousDrawing G}

/-- A polygonal replacement realizing the disk-contact rotation preserves joins
between the chosen corner samples and places each sample beside both boundary
sides of its corner. -/
theorem exists_polygonal_embedding_with_sector_samples (cuts : D.DiskCuts)
    (hD : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {r : RotationSystem G} (horder : cuts.ClockwiseOrder r) :
    ∃ (P : PolygonalDrawing G) (sample : G.Dart → ℂ),
      P.IsEmbedding ∧ P.vertex = D.vertex ∧ P.Realizes r ∧
      (∀ d, sample d ∈ ball (D.vertex d.vertex) (cuts.radius d.vertex / 4) \ cuts.support) ∧
      (∀ d, sample d ∉ P.support) ∧
      (∀ d e, JoinedIn cuts.supportᶜ (sample d) (sample e) ↔
        JoinedIn P.supportᶜ (sample d) (sample e)) ∧
      ∀ d,
        let face := connectedComponentIn P.supportᶜ (sample d)
        P.IsSegmentSideComponent (P.segmentEnd (r.rotate d)).1
          (if (r.rotate d).2 then -1 else 1) face ∧
        P.IsSegmentSideComponent (P.segmentEnd d).1 (if d.2 then 1 else -1) face := by
  have hrad (d : G.Dart) := cuts.radius_pos _ (vertex_mem hG d)
  choose sample hs hsSector _ using fun d =>
    cuts.exists_vertex_sector_sample hD hG horder d
      (R := cuts.radius d.vertex / 4) (by linarith [hrad d]) (by linarith [hrad d])
  have hdisj : Disjoint cuts.support (range sample) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ hmem ⟨d, rfl⟩
    exact (hs d).2 hmem
  obtain ⟨P, hP, hvertex, hgerm, hprotect, hj, hlocal⟩ :=
    cuts.exists_polygonal_embedding_preserving_joins_on_closed hD hG
      (finite_range sample).isClosed hdisj
  have hdir := cuts.direction_eq_of_germ_eq hgerm
  refine ⟨P, sample, hP, hvertex, (cuts.clockwiseOrder_iff_realizes_of_germ_eq hP hgerm).mp horder,
    hs, fun d hmem => Set.disjoint_left.mp hprotect hmem (mem_range_self d),
    fun d e => (hj _ (mem_range_self d) _ (mem_range_self e)).symm, fun d => ?_⟩
  have hv := vertex_mem hG d
  have hcenter : D.vertex d.vertex ∈ cuts.support := Or.inl (Or.inl ⟨_, hv, rfl⟩)
  have hdist : dist (sample d) (D.vertex d.vertex) ∈ Ioo 0 (cuts.radius d.vertex / 4) :=
    ⟨dist_pos.mpr (fun he => (hs d).2 (he.symm ▸ hcenter)), (hs d).1⟩
  exact cuts.polygonal_side_components_of_inVertexSector hD hG horder d hP hvertex
    (hdir d) (hdir (r.rotate d)) (by linarith [hrad d]) (hlocal _ hv) hdist (hsSector d)

end Cslib.Complexity.Graph.ContinuousDrawing.DiskCuts
