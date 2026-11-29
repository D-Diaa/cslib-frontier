/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.Rotation
public import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.TopologicalSectors
public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Certificate
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.FaceColors
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Face samples beside protected radial segments

Polygonal replacements sharing a disk cut have a common support close to the vertices.
At each vertex, one sample sits in a sector between successive radial segments.
It records both boundary sides of the sector in every replacement. A path joining
two samples in the cut complement transfers to a polygonal replacement, where
distinct face orbits in one graph component are separated.
-/

public section

namespace Cslib.Complexity.Graph.ContinuousDrawing

open Set Cslib.Polygonal
open RotationSystem

variable {G : Graph} {D : ContinuousDrawing G}

/-- Choose a sample in each cut vertex disk that records both sides of the corner.
In every replacement with the same directions and local support, the sample is to
the right of the indexed dart and to the left of its rotation successor. -/
theorem DiskCuts.exists_vertex_sector_samples (cuts : D.DiskCuts)
    (hD : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {r : RotationSystem G} (hR : cuts.ClockwiseOrder r) :
    ∃ sample : G.Dart → ℂ,
      (∀ d, sample d ∈ Metric.ball (D.vertex d.vertex) (cuts.radius d.vertex / 4) \ cuts.support) ∧
      ∀ {Q : PolygonalDrawing G}, Q.IsEmbedding → Q.vertex = D.vertex →
        (∀ e, Q.direction e = cuts.direction e) →
        (∀ v ∈ G.vertices, ∀ z ∈ Metric.ball (D.vertex v) (cuts.radius v / 4),
          z ∈ Q.support ↔ z ∈ cuts.support) →
        ∀ d, let face := connectedComponentIn Q.supportᶜ (sample d)
          Q.IsSegmentSideComponent (Q.segmentEnd (r.rotate d)).1
            (if (r.rotate d).2 then -1 else 1) face ∧
          Q.IsSegmentSideComponent (Q.segmentEnd d).1 (if d.2 then 1 else -1) face := by
  obtain ⟨P, hP, hv, hg, _, hlocal⟩ :=
    cuts.exists_polygonal_embedding hD hG isClosed_empty disjoint_bot_right
  have hr := (cuts.clockwiseOrder_iff_realizes_of_germ_eq hP hg).mp hR
  have exists_sample (d : G.Dart) :
      ∃ w ∈ Metric.ball (D.vertex d.vertex) (cuts.radius d.vertex / 4) \ cuts.support,
        ∀ {Q : PolygonalDrawing G}, Q.IsEmbedding → Q.vertex = D.vertex →
          (∀ e, Q.direction e = cuts.direction e) →
          (∀ z ∈ Metric.ball (D.vertex d.vertex) (cuts.radius d.vertex / 4),
            z ∈ Q.support ↔ z ∈ cuts.support) →
          let face := connectedComponentIn Q.supportᶜ w
          Q.IsSegmentSideComponent (Q.segmentEnd (r.rotate d)).1
            (if (r.rotate d).2 then -1 else 1) face ∧
          Q.IsSegmentSideComponent (Q.segmentEnd d).1 (if d.2 then 1 else -1) face := by
    let a := r.rotate d
    have ha₀ : a.vertex = d.vertex := r.vertex_rotate d
    obtain ⟨S, hS, α, β, hab, ha, hb, hsector⟩ :=
      hP.exists_open_vertex_sector hr a (vertex_mem hG a)
    have hb' : P.direction d = β := by simpa only [a, Equiv.symm_apply_apply] using hb
    let R := min S (cuts.radius d.vertex / 4)
    have hRpos : 0 < R := lt_min hS (by linarith [cuts.radius_pos _ (vertex_mem hG d)])
    let z := D.vertex d.vertex
    have hwBall {ρ : ℝ} (hρ : ρ ∈ Ioo 0 R) (θ : ℝ) :
        circlePoint z ρ θ ∈ Metric.ball z (cuts.radius d.vertex / 4) := by
      have hdist : dist (circlePoint z ρ θ) z = ρ := circlePoint_mem_sphere z hρ.1.le θ
      exact hdist.trans_lt (hρ.2.trans_le (min_le_right _ _))
    have hcut {ρ θ : ℝ} (hρ : ρ ∈ Ioo 0 R) (hθ : θ ∈ Ioo α β) :
        circlePoint z ρ θ ∉ cuts.support := by
      intro hm
      apply hsector ρ ⟨hρ.1, hρ.2.trans_le (min_le_left _ _)⟩ θ hθ
      rw [hv, ha₀]
      exact (hlocal _ (vertex_mem hG d) _ (hwBall hρ θ)).mpr hm
    obtain ⟨ρ, hρ⟩ := exists_between hRpos
    obtain ⟨θ, hθ⟩ := exists_between hab
    refine ⟨circlePoint z ρ θ, ⟨hwBall hρ θ, hcut hρ hθ⟩, ?_⟩
    intro Q hQ hqv hqd hqLocal
    have hdir (e : G.Dart) : Q.direction e = P.direction e :=
      (hqd e).trans (cuts.direction_eq_of_germ_eq hg e).symm
    have havoid (s : ℝ) (hs : s ∈ Ioo 0 R) (t : ℝ) (ht : t ∈ Ioo α β) :
        circlePoint (Q.vertex a.vertex) s t ∉ Q.support := by
      rw [hqv, ha₀]
      exact fun hm => hcut hs ht ((hqLocal _ (hwBall hs t)).mp hm)
    have hf := hQ.vertex_sector_side_components a d ha₀.symm hRpos hab
      ((hdir _).trans ha) ((hdir _).trans hb') havoid hρ hθ
    simpa only [hqv, ha₀] using hf
  choose sample hs hside using exists_sample
  exact ⟨sample, hs, fun hQ hv hg hlocal d =>
    hside d hQ hv hg (hlocal _ (vertex_mem hG d))⟩

/-- For the rotation read from the disk contacts, choose a fixed sample in the cut
complement beside each protected dart segment. If two darts of the same graph component
have samples in the same complement component, they belong to the same face orbit. -/
theorem DiskCuts.exists_complement_samples_distinguishing_face_orbits (cuts : D.DiskCuts)
    (hD : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {r : RotationSystem G} (hR : cuts.ClockwiseOrder r) :
    ∃ sample : G.Dart → ℂ,
      (∀ d, sample d ∈ Metric.ball (D.vertex d.vertex) (cuts.radius d.vertex / 4) \ cuts.support) ∧
      ∀ d e, RotationCertificate.SameComponent G d.vertex e.vertex →
        connectedComponentIn cuts.supportᶜ (sample d) =
          connectedComponentIn cuts.supportᶜ (sample e) → r.faceNext.SameCycle d e := by
  obtain ⟨sample, hs, hstable⟩ := cuts.exists_vertex_sector_samples hD hG hR
  refine ⟨sample, hs, fun d e hde heq => ?_⟩
  have hopen : IsOpen (connectedComponentIn cuts.supportᶜ (sample d)) :=
    cuts.isCompact_support.isClosed.isOpen_compl.connectedComponentIn
  have hpc := hopen.isConnected_iff_isPathConnected.mp
    (isConnected_connectedComponentIn_iff.mpr (hs d).2)
  obtain ⟨p, hp⟩ := hpc.joinedIn _ (mem_connectedComponentIn (hs d).2)
    _ (heq.symm ▸ mem_connectedComponentIn (hs e).2)
  have hj : JoinedIn cuts.supportᶜ (sample d) (sample e) :=
    ⟨p, fun t => connectedComponentIn_subset _ _ (hp t)⟩
  obtain ⟨Q, hQ, hqv, hqg, hjQ, hqLocal⟩ := cuts.exists_polygonal_embedding_preserving_joins hD hG
    (fun _ : Unit => sample d) (fun _ => sample e) (fun _ => hj)
  have hqR := (cuts.clockwiseOrder_iff_realizes_of_germ_eq hQ hqg).mp hR
  obtain ⟨comp, hcomp, horbit⟩ := hQ.exists_dart_components_sameFace_iff hqR hG
  have hlabel (a : G.Dart) : connectedComponentIn Q.supportᶜ (sample a) = comp a := by
    have hsign : (if a.2 then (1 : ℝ) else -1) ≠ 0 := by cases h : a.2 <;> norm_num [h]
    have hsides := hstable hQ hqv (cuts.direction_eq_of_germ_eq hqg) hqLocal a
    exact hQ.segment_side_component_unique _ hsign hsides.2 (hcomp a _)
  obtain ⟨p, hp⟩ := hjQ ()
  let _ : PreconnectedSpace unitInterval := Subtype.preconnectedSpace isPreconnected_Icc
  have hpre := isPreconnected_range p.continuous
  have hfrom : sample d ∈ Set.range p := ⟨0, p.source⟩
  have hto : sample e ∈ Set.range p := ⟨1, p.target⟩
  have hc := connectedComponentIn_eq (hpre.subset_connectedComponentIn hfrom
    (by rintro _ ⟨t, rfl⟩; exact hp t) hto)
  exact (horbit d e hde).mp ((hlabel d).symm.trans (hc.trans (hlabel e)))

end Cslib.Complexity.Graph.ContinuousDrawing

namespace Cslib.Complexity.Graph.PolygonalDrawing

open Set

variable {G : Graph}

/-- For cuts made along the ends of a polygonal embedding, samples of darts in
one graph component lie in the same cut-complement component exactly when their
face orbits agree. These cuts preserve the full drawing support. -/
theorem IsEmbedding.exists_diskCuts_with_face_samples {P : PolygonalDrawing G}
    (hP : P.IsEmbedding) {r : RotationSystem G} (hR : P.Realizes r)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) :
    ∃ (cuts : P.toContinuousDrawing.DiskCuts) (sample : G.Dart → ℂ),
      cuts.support = P.support ∧ cuts.ClockwiseOrder r ∧
      (∀ d, sample d ∈ Metric.ball (P.vertex d.vertex) (cuts.radius d.vertex / 4) \ cuts.support) ∧
      ∀ d e, RotationCertificate.SameComponent G d.vertex e.vertex →
        (connectedComponentIn cuts.supportᶜ (sample d) =
          connectedComponentIn cuts.supportᶜ (sample e) ↔ r.faceNext.SameCycle d e) := by
  obtain ⟨cuts, hcontact, hsupport⟩ := hP.exists_diskCuts_along_germs hG
  have hdir := cuts.direction_eq_of_contact_eq hcontact
  have hclock : cuts.ClockwiseOrder r := by
    simpa only [ContinuousDrawing.DiskCuts.ClockwiseOrder, hdir] using hR.clockwise
  obtain ⟨sample, hs, hsides⟩ := cuts.exists_vertex_sector_samples hP.toContinuousDrawing hG hclock
  rw [P.toContinuousDrawing_vertex] at hs
  obtain ⟨comp, hcomp, horbit⟩ := hP.exists_dart_components_sameFace_iff hR hG
  have hlabel (d : G.Dart) : connectedComponentIn P.supportᶜ (sample d) = comp d := by
    have hsides' := hsides hP P.toContinuousDrawing_vertex.symm hdir
      (fun _ _ _ _ => by simp only [hsupport]) d
    have hsign : (if d.2 then (1 : ℝ) else -1) ≠ 0 := by cases h : d.2 <;> norm_num [h]
    exact hP.segment_side_component_unique _ hsign hsides'.2 (hcomp d _)
  refine ⟨cuts, sample, hsupport, hclock, hs, fun d e hde => ?_⟩
  rw [hsupport, hlabel, hlabel]
  exact horbit d e hde

end Cslib.Complexity.Graph.PolygonalDrawing
