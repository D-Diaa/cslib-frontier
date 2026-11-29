/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

-- upstream: candidate

import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.Polygonal

/-! # Continuous disk cuts for a nonempty drawing -/

open Cslib.Complexity Cslib.Polygonal Set

private abbrev twoEdges : Graph := ⟨[0, 1, 2, 3], [(0, 1), (1, 2)]⟩

private theorem edgeEndpoint_twoEdges (e : Fin twoEdges.edges.length) (side : Bool) :
    twoEdges.edgeEndpoint e side = e.val + if side then 1 else 0 := by
  fin_cases e <;> cases side <;> decide

private noncomputable def drawing : twoEdges.ContinuousDrawing where
  vertex := fun v => (v : ℂ)
  route e :=
    { toFun := fun t : unitInterval => (((e.val : ℝ) + t : ℝ) : ℂ)
      continuous_toFun := Complex.continuous_ofReal.comp
        (continuous_const.add continuous_subtypeVal)
      source' := by
        change (((e.val : ℝ) + 0 : ℝ) : ℂ) = (twoEdges.edgeEndpoint e false : ℂ)
        rw [edgeEndpoint_twoEdges]
        norm_num
      target' := by
        change (((e.val : ℝ) + 1 : ℝ) : ℂ) = (twoEdges.edgeEndpoint e true : ℂ)
        rw [edgeEndpoint_twoEdges]
        norm_num }

private theorem extend_drawing (e : Fin twoEdges.edges.length) {t : ℝ}
    (ht : t ∈ Icc 0 1) : (drawing.route e).extend t = (((e.val : ℝ) + t : ℝ) : ℂ) :=
  (Path.extend_apply _ ht).trans rfl

private theorem drawing_embedding : drawing.IsEmbedding where
  vertices_injective := by
    intro u _ v _ h
    change (u : ℂ) = (v : ℂ) at h
    exact_mod_cast h
  simple := by
    intro e a ha b hb h
    rw [extend_drawing e ⟨ha.1.le, ha.2.le⟩, extend_drawing e ⟨hb.1.le, hb.2.le⟩] at h
    exact add_left_cancel (Complex.ofReal_injective h)
  vertex_contacts := by
    intro e t ht v hv h
    rw [extend_drawing e ⟨ht.1.le, ht.2.le⟩] at h
    change (((e.val : ℝ) + t : ℝ) : ℂ) = (v : ℂ) at h
    have hre := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.natCast_re] at hre
    have hv' : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by
      simpa [twoEdges] using hv
    rcases hv' with rfl | rfl | rfl | rfl <;> fin_cases e <;>
      norm_num at hre <;> linarith [ht.1, ht.2]
  edge_contacts := by
    intro e f hne a b ha hb heq
    rw [extend_drawing e ⟨ha.1.le, ha.2.le⟩, extend_drawing f ⟨hb.1.le, hb.2.le⟩] at heq
    have hre := Complex.ofReal_injective heq
    fin_cases e <;> fin_cases f <;> try exact hne rfl
    all_goals
      norm_num at hre
      linarith [ha.1, ha.2, hb.1, hb.2]

-- The adjacent edges keep distinct contacts at their shared vertex and miss the isolated disk.
example :
    let e : Fin twoEdges.edges.length := ⟨0, by decide⟩
    let f : Fin twoEdges.edges.length := ⟨1, by decide⟩
    ∃ (cuts : drawing.DiskCuts) (p q : Route), cuts.contact (e, true) ≠ cuts.contact (f, false) ∧
      p.finish = cuts.contact (e, true) ∧ q.start = cuts.contact (f, false) ∧
      Disjoint p.support q.support ∧ Disjoint p.support (cuts.radialSegment (f, false)) ∧
      Disjoint p.support (Metric.closedBall (drawing.vertex 3) (cuts.radius 3 / 2)) ∧
      (∀ z ∈ cuts.radialSegment (e, true), z ∈ cuts.radialSegment (f, false) →
        z = drawing.vertex 1) := by
  have hdecl : ∀ v ∈ twoEdges.incidenceVertices, v ∈ twoEdges.vertices := by decide
  obtain ⟨cuts⟩ := drawing_embedding.exists_diskCuts hdecl
  obtain ⟨p, hends, hsep, hdisks, hsegments⟩ :=
    cuts.exists_polygonal_middle_routes drawing_embedding hdecl
  let e : Fin twoEdges.edges.length := ⟨0, by decide⟩
  let f : Fin twoEdges.edges.length := ⟨1, by decide⟩
  refine ⟨cuts, p e, p f, (cuts.contact_injective drawing_embedding).ne (by decide),
    (hends e).2, (hends f).1, hsep (by decide), hsegments e (f, false) (by decide),
    hdisks e 3 (by decide), ?_⟩
  intro z hz hz'
  exact (cuts.eq_vertex_of_mem_radialSegments drawing_embedding hdecl
    (by decide) hz hz').2

-- The attached edges meet at the common named vertex, using their correct endpoints.
example :
    let e : Fin twoEdges.edges.length := ⟨0, by decide⟩
    let f : Fin twoEdges.edges.length := ⟨1, by decide⟩
    ∃ P : twoEdges.PolygonalDrawing, (P.route e).finish = (P.route f).start ∧
      ∀ (i : Fin (P.route e).segments) (j : Fin (P.route f).segments) (s t : ℝ),
        s ∈ Icc 0 1 → t ∈ Icc 0 1 → (P.route e).eval i s = (P.route f).eval j t →
          (P.route e).AtEnd i s true ∧ (P.route f).AtEnd j t false := by
  have hdecl : ∀ v ∈ twoEdges.incidenceVertices, v ∈ twoEdges.vertices := by decide
  obtain ⟨cuts⟩ := drawing_embedding.exists_diskCuts hdecl
  obtain ⟨P, _, _, _, hcontacts⟩ :=
    cuts.exists_polygonal_with_endpoint_contacts drawing_embedding hdecl
  let e : Fin twoEdges.edges.length := ⟨0, by decide⟩
  let f : Fin twoEdges.edges.length := ⟨1, by decide⟩
  have hshared : Graph.Dart.vertex (G := twoEdges) (e, true) =
      Graph.Dart.vertex (G := twoEdges) (f, false) := by decide
  have he : (P.route e).finish = P.vertex (Graph.Dart.vertex (G := twoEdges) (e, true)) :=
    P.endpoint_eq e true
  have hf : (P.route f).start = P.vertex (Graph.Dart.vertex (G := twoEdges) (f, false)) :=
    P.endpoint_eq f false
  refine ⟨P, he.trans ((congrArg P.vertex hshared).trans hf.symm), ?_⟩
  intro i j s t hs ht heq
  obtain ⟨b, c, hb, hc, hbc⟩ := hcontacts e f (by decide) i j s t hs ht heq
  have onlyShared : ∀ b c : Bool, Graph.Dart.vertex (G := twoEdges) (e, b) =
      Graph.Dart.vertex (G := twoEdges) (f, c) → b = true ∧ c = false := by decide
  obtain ⟨rfl, rfl⟩ := onlyShared b c hbc
  exact ⟨hb, hc⟩
