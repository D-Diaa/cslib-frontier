/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing
public import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Certificate
import CslibFrontier.Foundations.Geometry.Polygonal.AttachmentParameters

/-!
# Attaching radial segments to sampled edges

The disk contacts determine the exact germs of the attached polygonal drawing. A vertex
can occur only at its named route endpoint, and different indexed edges meet only at
their common named endpoints. Simplicity of each individual route is a further condition.
-/

public section

namespace Cslib.Complexity.Graph.ContinuousDrawing

open Cslib.Polygonal Set

variable {G : Graph}

private noncomputable def attach {D : ContinuousDrawing G}
    (p : Fin G.edges.length → Route) : PolygonalDrawing G where
  vertex := D.vertex
  route e := ((p e).prepend (D.vertex (G.edgeEndpoint e false))).append
    (D.vertex (G.edgeEndpoint e true))
  endpoint_eq e b := by
    cases b
    · rw [Route.endpoint_append]
      exact Route.endpoint_prepend (D.vertex (G.edgeEndpoint e false)) (p e) false
    · simp only [Route.endpoint_append, ↓reduceIte, Dart.vertex]

private theorem attach_germ {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    (p : Fin G.edges.length → Route)
    (ends : ∀ e, (p e).start = cuts.contact (e, false) ∧ (p e).finish = cuts.contact (e, true))
    (d : G.Dart) :
    (attach (D := D) p).germ d = cuts.contact d - D.vertex d.vertex := by
  obtain ⟨e, b⟩ := d
  cases b
  · simp [PolygonalDrawing.germ, attach, Dart.vertex, ends]
  · have hf : ((p e).prepend (D.vertex (G.edgeEndpoint e false))).finish =
        cuts.contact (e, true) :=
      (Route.endpoint_prepend _ _ true).trans (ends e).2
    simp [PolygonalDrawing.germ, attach, Dart.vertex, hf]

private theorem eval_attach_cases {D : ContinuousDrawing G} (p : Fin G.edges.length → Route)
    (e : Fin G.edges.length) (i : Fin ((attach (D := D) p).route e).segments) (t : ℝ) :
    (∃ j : Fin (p e).segments, ((attach (D := D) p).route e).eval i t = (p e).eval j t) ∨
    (((attach (D := D) p).route e).eval i t =
        AffineMap.lineMap (D.vertex (G.edgeEndpoint e false)) (p e).start t ∧
      ((attach (D := D) p).route e).position i t = t) ∨
    (((attach (D := D) p).route e).eval i t =
        AffineMap.lineMap (p e).finish (D.vertex (G.edgeEndpoint e true)) t ∧
      ((attach (D := D) p).route e).position i t = ((p e).segments : ℝ) + 1 + t) := by
  rcases Route.attach_eval_cases _ (p e) _ i t with ⟨j, hj, _⟩ | h
  · exact Or.inl ⟨j, hj⟩
  · exact Or.inr h

private theorem eval_in_middle_or_radial {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    (p : Fin G.edges.length → Route)
    (ends : ∀ e, (p e).start = cuts.contact (e, false) ∧ (p e).finish = cuts.contact (e, true))
    (e : Fin G.edges.length) (i : Fin ((attach (D := D) p).route e).segments)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    let z := ((attach (D := D) p).route e).eval i t
    z ∈ (p e).support ∨ ∃ b : Bool, z ∈ cuts.radialSegment (e, b) := by
  rcases eval_attach_cases p e i t with ⟨j, hj⟩ | ⟨he, _⟩ | ⟨he, _⟩
  · exact Or.inl (((p e).mem_support_iff _).mpr ⟨j, t, ht, hj.symm⟩)
  · refine Or.inr ⟨false, ?_⟩
    rw [show ((attach (D := D) p).route e).eval i t = _ from he, (ends e).1]
    exact lineMap_mem_segment ℝ _ _ ht
  · refine Or.inr ⟨true, ?_⟩
    rw [show ((attach (D := D) p).route e).eval i t = _ from he, (ends e).2]
    change _ ∈ segment ℝ (D.vertex (G.edgeEndpoint e true)) (cuts.contact (e, true))
    rw [segment_symm ℝ]
    exact lineMap_mem_segment ℝ _ _ ht

open RotationSystem in
private theorem radial_vertex_eq {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (d : G.Dart)
    {v : ℕ} (hv : v ∈ G.vertices) (hmem : D.vertex v ∈ cuts.radialSegment d) :
    d.vertex = v := by
  by_contra hne
  have hball := cuts.radialSegment_subset_disk d (vertex_mem hG d) hmem
  exact Set.disjoint_left.mp (cuts.disks_disjoint _ (vertex_mem hG d) v hv hne) hball
    (Metric.mem_closedBall_self (cuts.radius_pos v hv).le)

open RotationSystem in
private theorem attach_vertex_contacts {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (p : Fin G.edges.length → Route)
    (ends : ∀ e, (p e).start = cuts.contact (e, false) ∧ (p e).finish = cuts.contact (e, true))
    (avoid : ∀ e v, v ∈ G.vertices →
      Disjoint (p e).support (Metric.closedBall (D.vertex v) (cuts.radius v / 2)))
    (e : Fin G.edges.length) (i : Fin ((attach (D := D) p).route e).segments)
    {t : ℝ} (ht : t ∈ Icc 0 1) {v : ℕ} (hv : v ∈ G.vertices)
    (he : ((attach (D := D) p).route e).eval i t = D.vertex v) :
    ∃ b, ((attach (D := D) p).route e).AtEnd i t b ∧ Dart.vertex (e, b) = v := by
  have param : ∀ b : Bool, D.vertex v ∈ cuts.radialSegment (e, b) →
      Dart.vertex (e, b) = v :=
    fun b => radial_vertex_eq cuts hG (e, b) hv
  rcases eval_attach_cases p e i t with ⟨j, hj⟩ | ⟨hz, hp⟩ | ⟨hz, hp⟩
  · exact (Set.disjoint_left.mp (avoid e v hv)
      (((p e).mem_support_iff _).mpr ⟨j, t, ht, hj.symm.trans he⟩)
        (Metric.mem_closedBall_self (by linarith [cuts.radius_pos v hv]))).elim
  · rw [(ends e).1] at hz
    have hv' := param false ((hz.symm.trans he) ▸ lineMap_mem_segment ℝ _ _ ht)
    have hne := (cuts.contact_ne_vertex (e, false) (vertex_mem hG (e, false))).symm
    have ht0 : t = 0 := (AffineMap.lineMap_injective ℝ hne) (by
      rw [AffineMap.lineMap_apply_zero]
      exact (hz.symm.trans he).trans (congrArg D.vertex hv').symm)
    exact ⟨false, by rw [Route.AtEnd, hp, ht0]; rfl, hv'⟩
  · rw [(ends e).2] at hz
    have hline : D.vertex v ∈ segment ℝ (cuts.contact (e, true))
        (D.vertex (G.edgeEndpoint e true)) :=
      (hz.symm.trans he) ▸ lineMap_mem_segment ℝ _ _ ht
    have hv' := param true (by
      change D.vertex v ∈ segment ℝ (D.vertex (G.edgeEndpoint e true)) (cuts.contact (e, true))
      rwa [segment_symm ℝ])
    have hne := cuts.contact_ne_vertex (e, true) (vertex_mem hG (e, true))
    have ht1 : t = 1 := (AffineMap.lineMap_injective ℝ hne) (by
      rw [AffineMap.lineMap_apply_one]
      exact (hz.symm.trans he).trans (congrArg D.vertex hv').symm)
    refine ⟨true, ?_, hv'⟩
    rw [Route.AtEnd, hp, ht1]
    change ((p e).segments : ℝ) + 1 + 1 =
      ((((p e).prepend (D.vertex (G.edgeEndpoint e false))).append
        (D.vertex (G.edgeEndpoint e true))).segments : ℝ)
    simp [Nat.cast_add]

open RotationSystem in
/-- Attaching the radial segments gives a polygonal drawing with exact contact directions.
Every visit to a declared vertex occurs at a named end of its route. Distinct edge routes
meet only at their common named ends. -/
theorem DiskCuts.exists_polygonal_with_endpoint_contacts {D : ContinuousDrawing G}
    (cuts : D.DiskCuts)
    (h : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) :
    ∃ P : PolygonalDrawing G, P.vertex = D.vertex ∧
      (∀ d, P.germ d = cuts.contact d - D.vertex d.vertex) ∧
      (∀ e (i : Fin (P.route e).segments) (t : ℝ), t ∈ Icc 0 1 →
        ∀ v ∈ G.vertices, (P.route e).eval i t = P.vertex v →
          ∃ b, (P.route e).AtEnd i t b ∧ Dart.vertex (e, b) = v) ∧
      (∀ e f, e ≠ f → ∀ (i : Fin (P.route e).segments) (j : Fin (P.route f).segments)
        (s t : ℝ), s ∈ Icc 0 1 → t ∈ Icc 0 1 → (P.route e).eval i s = (P.route f).eval j t →
          ∃ b c, (P.route e).AtEnd i s b ∧ (P.route f).AtEnd j t c ∧
            Dart.vertex (e, b) = Dart.vertex (f, c)) := by
  obtain ⟨p, ends, sep, avoid, radial⟩ := cuts.exists_polygonal_middle_routes h hG
  let P := attach (D := D) p
  have vertexContacts (e : Fin G.edges.length) (i : Fin (P.route e).segments)
      {t : ℝ} (ht : t ∈ Icc 0 1) {v : ℕ} (hv : v ∈ G.vertices)
      (he : (P.route e).eval i t = P.vertex v) :
      ∃ b, (P.route e).AtEnd i t b ∧ Dart.vertex (e, b) = v :=
    attach_vertex_contacts cuts hG p ends avoid e i ht hv he
  refine ⟨P, rfl, attach_germ cuts p ends, fun e i _ ht _ hv he =>
    vertexContacts e i ht hv he, ?_⟩
  intro e f hne i j s t hs ht heq
  rcases eval_in_middle_or_radial cuts p ends e i hs with hm | ⟨b, hb⟩
  · rcases eval_in_middle_or_radial cuts p ends f j ht with hn | ⟨c, hc⟩
    · exact (Set.disjoint_left.mp (sep hne) hm (heq.symm ▸ hn)).elim
    · exact (Set.disjoint_left.mp (radial e (f, c) hne.symm) hm (heq.symm ▸ hc)).elim
  rcases eval_in_middle_or_radial cuts p ends f j ht with hn | ⟨c, hc⟩
  · exact (Set.disjoint_left.mp (radial f (e, b) hne) hn (heq ▸ hb)).elim
  have hbc : ((e, b) : G.Dart) ≠ (f, c) := fun he => hne (congrArg Prod.fst he)
  obtain ⟨_, hv⟩ := cuts.eq_vertex_of_mem_radialSegments h hG hbc hb (heq.symm ▸ hc)
  have hdecl := vertex_mem hG ((e, b) : G.Dart)
  obtain ⟨u, hu, huv⟩ := vertexContacts e i hs hdecl hv
  obtain ⟨v, hw, hvw⟩ := vertexContacts f j ht hdecl (heq.symm.trans hv)
  exact ⟨u, v, hu, hw, huv.trans hvw.symm⟩

end Cslib.Complexity.Graph.ContinuousDrawing
