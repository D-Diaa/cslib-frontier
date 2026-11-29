/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.ProtectedMiddle
public import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.TopologicalSupport
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.ComplementTransport
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Certificate
import CslibFrontier.Foundations.Geometry.Polygonal.AttachmentParameters
import CslibFrontier.Foundations.Geometry.Polygonal.Germs
import CslibFrontier.Foundations.Geometry.Polygonal.RoutePath

/-!
# Continuous and polygonal drawings

Attaching the protected radial segments to the simple middle routes produces a
polygonal embedding. Its outgoing directions agree with the disk contacts.
Conversely, traversing the segments of a polygonal drawing at fixed time increments gives
continuous edge paths with exactly the original segment evaluations.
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
    (ends : ∀ e, (p e).start = cuts.innerContact (e, false) ∧
      (p e).finish = cuts.innerContact (e, true))
    (d : G.Dart) :
    (attach (D := D) p).germ d = cuts.innerContact d - D.vertex d.vertex := by
  obtain ⟨e, b⟩ := d
  cases b
  · simp [PolygonalDrawing.germ, attach, Dart.vertex, ends]
  · have hf : ((p e).prepend (D.vertex (G.edgeEndpoint e false))).finish =
        cuts.innerContact (e, true) :=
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
    (ends : ∀ e, (p e).start = cuts.innerContact (e, false) ∧
      (p e).finish = cuts.innerContact (e, true))
    (e : Fin G.edges.length) (i : Fin ((attach (D := D) p).route e).segments)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    let z := ((attach (D := D) p).route e).eval i t
    z ∈ (p e).support ∨ ∃ b : Bool, z ∈ cuts.innerSegment (e, b) := by
  rcases eval_attach_cases p e i t with ⟨j, hj⟩ | ⟨he, _⟩ | ⟨he, _⟩
  · exact Or.inl (((p e).mem_support_iff _).mpr ⟨j, t, ht, hj.symm⟩)
  · refine Or.inr ⟨false, ?_⟩
    rw [show ((attach (D := D) p).route e).eval i t = _ from he, (ends e).1]
    exact lineMap_mem_segment ℝ _ _ ht
  · refine Or.inr ⟨true, ?_⟩
    rw [show ((attach (D := D) p).route e).eval i t = _ from he, (ends e).2]
    change _ ∈ segment ℝ (D.vertex (G.edgeEndpoint e true)) (cuts.innerContact (e, true))
    rw [segment_symm ℝ]
    exact lineMap_mem_segment ℝ _ _ ht

open RotationSystem in
private theorem radial_vertex_eq {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (d : G.Dart)
    {v : ℕ} (hv : v ∈ G.vertices) (hmem : D.vertex v ∈ cuts.innerSegment d) :
    d.vertex = v := by
  by_contra hne
  have hball := cuts.radialSegment_subset_disk d (vertex_mem hG d)
    (cuts.innerSegment_subset_radialSegment d hmem)
  exact Set.disjoint_left.mp (cuts.disks_disjoint _ (vertex_mem hG d) v hv hne) hball
    (Metric.mem_closedBall_self (cuts.radius_pos v hv).le)

open RotationSystem in
private theorem attach_vertex_contacts {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (p : Fin G.edges.length → Route)
    (ends : ∀ e, (p e).start = cuts.innerContact (e, false) ∧
      (p e).finish = cuts.innerContact (e, true))
    (avoid : ∀ e v, v ∈ G.vertices → D.vertex v ∉ (p e).support)
    (e : Fin G.edges.length) (i : Fin ((attach (D := D) p).route e).segments)
    {t : ℝ} (ht : t ∈ Icc 0 1) {v : ℕ} (hv : v ∈ G.vertices)
    (he : ((attach (D := D) p).route e).eval i t = D.vertex v) :
    ∃ b, ((attach (D := D) p).route e).AtEnd i t b ∧ Dart.vertex (e, b) = v := by
  have param : ∀ b : Bool, D.vertex v ∈ cuts.innerSegment (e, b) →
      Dart.vertex (e, b) = v :=
    fun b => radial_vertex_eq cuts hG (e, b) hv
  rcases eval_attach_cases p e i t with ⟨j, hj⟩ | ⟨hz, hp⟩ | ⟨hz, hp⟩
  · exact (avoid e v hv (((p e).mem_support_iff _).mpr ⟨j, t, ht, hj.symm.trans he⟩)).elim
  · rw [(ends e).1] at hz
    have hv' := param false ((hz.symm.trans he) ▸ lineMap_mem_segment ℝ _ _ ht)
    have hne := (cuts.innerContact_ne_vertex (e, false) (vertex_mem hG (e, false))).symm
    have ht0 : t = 0 := (AffineMap.lineMap_injective ℝ hne) (by
      rw [AffineMap.lineMap_apply_zero]
      exact (hz.symm.trans he).trans (congrArg D.vertex hv').symm)
    exact ⟨false, by rw [Route.AtEnd, hp, ht0]; rfl, hv'⟩
  · rw [(ends e).2] at hz
    have hline : D.vertex v ∈ segment ℝ (cuts.innerContact (e, true))
        (D.vertex (G.edgeEndpoint e true)) :=
      (hz.symm.trans he) ▸ lineMap_mem_segment ℝ _ _ ht
    have hv' := param true (by
      change D.vertex v ∈ segment ℝ (D.vertex (G.edgeEndpoint e true)) (cuts.innerContact (e, true))
      rwa [segment_symm ℝ])
    have hne := cuts.innerContact_ne_vertex (e, true) (vertex_mem hG (e, true))
    have ht1 : t = 1 := (AffineMap.lineMap_injective ℝ hne) (by
      rw [AffineMap.lineMap_apply_one]
      exact (hz.symm.trans he).trans (congrArg D.vertex hv').symm)
    refine ⟨true, ?_, hv'⟩
    rw [Route.AtEnd, hp, ht1]
    change ((p e).segments : ℝ) + 1 + 1 =
      ((((p e).prepend (D.vertex (G.edgeEndpoint e false))).append
        (D.vertex (G.edgeEndpoint e true))).segments : ℝ)
    simp [Nat.cast_add]

private theorem middle_atEnd {p : Route} (hp : p.IsSimple) (hne : p.start ≠ p.finish)
    (i : Fin p.segments) {t : ℝ} (ht : t ∈ Icc 0 1) (b : Bool)
    (he : p.eval i t = p.endpoint b) : p.AtEnd i t b := by
  have hb : p.eval (p.endSegment b) (Route.endTime b 0) = p.endpoint b := by
    simpa only [zero_smul, add_zero] using p.eval_near_end b 0
  rw [Route.AtEnd, hp.position_eq_of_eval_eq hne i _ ht
    (Route.endTime_mem b ⟨le_rfl, zero_le_one⟩) (he.trans hb.symm), p.position_near_end]
  cases b <;> simp

open RotationSystem in
private theorem attach_simple {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    (h : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (p : Fin G.edges.length → Route)
    (ends : ∀ e, (p e).start = cuts.innerContact (e, false) ∧
      (p e).finish = cuts.innerContact (e, true))
    (simple : ∀ e, (p e).IsSimple)
    (contact : ∀ e (d : G.Dart) z, z ∈ cuts.innerSegment d → z ∈ (p e).support →
      d.1 = e ∧ z = cuts.innerContact d) (e : Fin G.edges.length) :
    ((attach (D := D) p).route e).IsSimple := by
  let a := D.vertex (G.edgeEndpoint e false)
  let b := D.vertex (G.edgeEndpoint e true)
  let q := (p e).prepend a
  have hs : a ≠ (p e).start := by
    rw [(ends e).1]
    exact (cuts.innerContact_ne_vertex (e, false) (vertex_mem hG (e, false))).symm
  have hf : (p e).finish ≠ b := by
    rw [(ends e).2]
    exact cuts.innerContact_ne_vertex (e, true) (vertex_mem hG (e, true))
  have hopen : (p e).start ≠ (p e).finish := by
    rw [(ends e).1, (ends e).2]
    exact (cuts.innerContact_injective h hG).ne (by simp)
  have atStart {u : ℝ} (hu : u ∈ Icc 0 1) :
      AffineMap.lineMap a (p e).start u ∈ cuts.innerSegment (e, false) := by
    change _ ∈ segment ℝ a (cuts.innerContact (e, false))
    rw [← (ends e).1]
    exact lineMap_mem_segment ℝ _ _ hu
  have atFinish {u : ℝ} (hu : u ∈ Icc 0 1) :
      AffineMap.lineMap (p e).finish b u ∈ cuts.innerSegment (e, true) := by
    change _ ∈ segment ℝ b (cuts.innerContact (e, true))
    rw [← (ends e).2, segment_symm ℝ]
    exact lineMap_mem_segment ℝ _ _ hu
  have hq : q.IsSimple := by
    apply (simple e).prepend hs
    intro j s t hₛ hₜ he
    have hj := (contact e (e, false) _ (atStart hₛ)
      (he.symm ▸ (p e).at_mem_support j hₜ)).2.trans (ends e).1.symm
    exact Or.inl ⟨AffineMap.lineMap_injective ℝ hs
      (hj.trans (AffineMap.lineMap_apply_one _ _).symm),
      middle_atEnd (simple e) hopen j hₜ false (he.symm.trans hj)⟩
  change (q.append b).IsSimple
  have hqf : q.finish = (p e).finish := Route.endpoint_prepend a (p e) true
  apply hq.append (fun he => hf (hqf.symm.trans he))
  intro i s t hₛ hₜ he
  rw [hqf] at he
  rcases Route.prepend_eval_cases a (p e) i s with ⟨j, hj, hp⟩ | ⟨hj, hp⟩
  · have hj' := hj.symm.trans he
    have hpoint := (contact e (e, true) _ (atFinish hₜ)
      (hj' ▸ (p e).at_mem_support j hₛ)).2.trans (ends e).2.symm
    refine Or.inl ⟨?_, AffineMap.lineMap_injective ℝ hf
      (hpoint.trans (AffineMap.lineMap_apply_zero _ _).symm)⟩
    have hEnd := middle_atEnd (simple e) hopen j hₛ true (hj'.trans hpoint)
    rw [Route.AtEnd, hp]
    change (p e).position j s = ((p e).segments : ℝ) at hEnd
    change 1 + (p e).position j s = (((p e).prepend a).segments : ℝ)
    have hcast : (((p e).prepend a).segments : ℝ) = ((p e).segments : ℝ) + 1 := by
      exact_mod_cast Route.segments_prepend a (p e)
    linarith
  · have heq := hj.symm.trans he
    obtain ⟨hab, hz⟩ := cuts.eq_vertex_of_mem_radialSegments h hG
      (show ((e, false) : G.Dart) ≠ (e, true) by simp)
      (cuts.innerSegment_subset_radialSegment _ (atStart hₛ))
      (cuts.innerSegment_subset_radialSegment _ (heq.symm ▸ atFinish hₜ))
    have hs0 : s = 0 := AffineMap.lineMap_injective ℝ hs
      (hz.trans (AffineMap.lineMap_apply_zero _ _).symm)
    have ht1 : t = 1 := AffineMap.lineMap_injective ℝ hf
      (heq.symm.trans (hz.trans ((congrArg D.vertex hab).trans
        (AffineMap.lineMap_apply_one _ _).symm)))
    exact Or.inr ⟨by rw [Route.AtEnd, hp, hs0]; rfl, ht1⟩

private theorem attach_inner_subset_support {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    (p : Fin G.edges.length → Route)
    (ends : ∀ e, (p e).start = cuts.innerContact (e, false) ∧
      (p e).finish = cuts.innerContact (e, true)) (d : G.Dart) :
    cuts.innerSegment d ⊆ (attach (D := D) p).support := by
  intro z hz
  rcases d with ⟨e, b⟩
  refine mem_union_right _ (mem_iUnion.mpr ⟨e, ?_⟩)
  change z ∈ (((p e).prepend (D.vertex (G.edgeEndpoint e false))).append
    (D.vertex (G.edgeEndpoint e true))).support
  rw [Route.support_append]
  cases b
  · change z ∈ segment ℝ (D.vertex (G.edgeEndpoint e false)) (cuts.innerContact (e, false)) at hz
    rw [← (ends e).1, segment_eq_image_lineMap] at hz
    obtain ⟨t, ht, he⟩ := hz
    exact Or.inl (((p e).prepend _).mem_support_iff _ |>.mpr
      ⟨0, t, ht, (Route.eval_prepend_zero _ _ _).trans he⟩)
  · apply Or.inr
    have hf : ((p e).prepend (D.vertex (G.edgeEndpoint e false))).finish =
        cuts.innerContact (e, true) :=
      (Route.endpoint_prepend _ _ true).trans (ends e).2
    rw [hf, segment_symm]
    exact hz

open RotationSystem in
private theorem DiskCuts.exists_attached_embedding {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    (h : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {K : Set ℂ} (hK : IsClosed K) (havoid : Disjoint cuts.support K) :
    ∃ (p : Fin G.edges.length → Route)
      (ends : ∀ e, (p e).start = cuts.innerContact (e, false) ∧
        (p e).finish = cuts.innerContact (e, true)),
      let P := attach (D := D) p
      P.IsEmbedding ∧
      (∀ d, P.germ d = (1 / 4 : ℝ) • (cuts.contact d - D.vertex d.vertex)) ∧
      Disjoint P.support K ∧
      (∀ v ∈ G.vertices, ∀ z ∈ Metric.ball (D.vertex v) (cuts.radius v / 4),
        z ∈ P.support ↔ z ∈ cuts.support) ∧
      ∀ e, ∃ H : (cuts.middlePath e).Homotopy
        ((p e).toPath.cast (ends e).1.symm (ends e).2.symm), ∀ st, H st ∉ K := by
  obtain ⟨p, ends, hhom, sep, avoid, radial⟩ :=
    cuts.exists_simple_middle_routes h hG (U := fun _ => Kᶜ)
      (fun _ => hK.isOpen_compl)
      (fun e z hz hk => Set.disjoint_left.mp havoid (cuts.range_middlePath_subset_support e hz) hk)
  have hclosed (e : Fin G.edges.length) : Disjoint (p e).support K := by
    obtain ⟨H, hH⟩ := hhom e
    rw [← compl_compl K, disjoint_compl_right_iff_subset, ← (p e).image_toPath_extend,
      (p e).toPath.image_extend_of_subset Subset.rfl]
    rintro _ ⟨t, rfl⟩
    have hz : H.toHomotopy (1, t) ∈ Kᶜ := hH (1, t)
    rw [H.toHomotopy.apply_one] at hz
    exact hz
  let P := attach (D := D) p
  have ep e := And.intro (ends e).2.1 (ends e).2.2
  have vertexContacts (e : Fin G.edges.length) (i : Fin (P.route e).segments)
      {t : ℝ} (ht : t ∈ Icc 0 1) {v : ℕ} (hv : v ∈ G.vertices)
      (he : (P.route e).eval i t = P.vertex v) :
      ∃ b, (P.route e).AtEnd i t b ∧ Dart.vertex (e, b) = v :=
    attach_vertex_contacts cuts hG p ep
      (fun e v hv hm => Set.disjoint_left.mp (avoid e v hv) hm
        (Metric.mem_ball_self (by linarith [cuts.radius_pos v hv]))) e i ht hv he
  refine ⟨p, ep, ⟨h.vertices_injective, attach_simple cuts h hG p ep (fun e => (ends e).1) radial,
    fun e i _ ht _ hv he => vertexContacts e i ht hv he, ?_⟩, ?_, ?_, ?_, hhom⟩
  · intro e f hne i j s t hs ht heq
    rcases eval_in_middle_or_radial cuts p ep e i hs with hm | ⟨b, hb⟩
    · rcases eval_in_middle_or_radial cuts p ep f j ht with hn | ⟨c, hc⟩
      · exact (Set.disjoint_left.mp (sep hne) hm (heq.symm ▸ hn)).elim
      · exact (hne.symm (radial e (f, c) _ (heq.symm ▸ hc) hm).1).elim
    rcases eval_in_middle_or_radial cuts p ep f j ht with hn | ⟨c, hc⟩
    · exact (hne (radial f (e, b) _ (heq ▸ hb) hn).1).elim
    have hbc : ((e, b) : G.Dart) ≠ (f, c) := fun he => hne (congrArg Prod.fst he)
    obtain ⟨_, hv⟩ := cuts.eq_vertex_of_mem_radialSegments h hG hbc
      (cuts.innerSegment_subset_radialSegment _ hb)
      (cuts.innerSegment_subset_radialSegment _ (heq.symm ▸ hc))
    have hdecl := vertex_mem hG ((e, b) : G.Dart)
    obtain ⟨u, hu, huv⟩ := vertexContacts e i hs hdecl hv
    obtain ⟨v, hw, hvw⟩ := vertexContacts f j ht hdecl (heq.symm.trans hv)
    exact ⟨u, v, hu, hw, huv.trans hvw.symm⟩
  · intro d
    exact (attach_germ cuts p ep d).trans (cuts.innerContact_sub_vertex d)
  · apply Set.disjoint_left.mpr
    intro z hz hzk
    rcases hz with hv | hr
    · exact Set.disjoint_left.mp havoid (Or.inl (Or.inl hv)) hzk
    obtain ⟨e, he⟩ := mem_iUnion.mp hr
    obtain ⟨i, t, ht, rfl⟩ := ((P.route e).mem_support_iff _).mp he
    rcases eval_in_middle_or_radial cuts p ep e i ht with hm | ⟨b, hb⟩
    · exact Set.disjoint_left.mp (hclosed e) hm hzk
    · exact Set.disjoint_left.mp havoid
        (Or.inr (mem_iUnion.mpr ⟨(e, b), cuts.innerSegment_subset_radialSegment _ hb⟩)) hzk
  · intro v hv z hz
    have hp := cuts.radius_pos v hv
    have hb : z ∈ Metric.closedBall (D.vertex v) (cuts.radius v / 2) :=
      Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hz)
    constructor
    · rintro (hvertex | hr)
      · exact Or.inl (Or.inl hvertex)
      obtain ⟨e, he⟩ := mem_iUnion.mp hr
      obtain ⟨i, t, ht, rfl⟩ := ((P.route e).mem_support_iff _).mp he
      rcases eval_in_middle_or_radial cuts p ep e i ht with hm | ⟨b, hr⟩
      · exact (Set.disjoint_left.mp (avoid e v hv) hm hz).elim
      · exact Or.inr (mem_iUnion.mpr ⟨(e, b), cuts.innerSegment_subset_radialSegment _ hr⟩)
    · intro hmem
      have hb' := Metric.closedBall_subset_closedBall (show cuts.radius v / 2 ≤ cuts.radius v
        by linarith [cuts.radius_pos v hv]) hb
      rcases (cuts.mem_support_iff_in_disk hG hv hb').mp hmem with rfl | ⟨d, hd, hr⟩
      · exact Or.inl ⟨v, hv, rfl⟩
      · apply attach_inner_subset_support cuts p ep d
        exact cuts.mem_innerSegment_of_mem_radialSegment d (vertex_mem hG d) hr (by
          simpa only [hd] using hz)

/-- A continuous drawing with disjoint disk cuts has a polygonal embedding at the same
vertex positions. Each outgoing germ is a positive multiple of its disk contact vector.
The supports agree inside the open quarter-radius vertex disks. A specified closed
set disjoint from the support after the cuts remains disjoint. -/
theorem DiskCuts.exists_polygonal_embedding {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    (h : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {K : Set ℂ} (hK : IsClosed K) (havoid : Disjoint cuts.support K) :
    ∃ P : PolygonalDrawing G, P.IsEmbedding ∧ P.vertex = D.vertex ∧
      (∀ d, P.germ d = (1 / 4 : ℝ) • (cuts.contact d - D.vertex d.vertex)) ∧
      Disjoint P.support K ∧
      ∀ v ∈ G.vertices, ∀ z ∈ Metric.ball (D.vertex v) (cuts.radius v / 4),
        z ∈ P.support ↔ z ∈ cuts.support := by
  obtain ⟨p, _, hP, hg, hd, hlocal, _⟩ := cuts.exists_attached_embedding h hG hK havoid
  exact ⟨attach (D := D) p, hP, rfl, hg, hd, hlocal⟩

end Cslib.Complexity.Graph.ContinuousDrawing

namespace Cslib.Complexity.Graph.PolygonalDrawing

open Cslib.Polygonal Set

variable {G : Graph} (P : PolygonalDrawing G)

/-- Traverse the listed segments of each edge on equal subintervals of its path time. -/
noncomputable def toContinuousDrawing : ContinuousDrawing G where
  vertex := P.vertex
  route e := (P.route e).toPath.cast (P.endpoint_eq e false).symm (P.endpoint_eq e true).symm

/-- Traversing the segments leaves the placement of vertex names fixed. -/
@[simp] theorem toContinuousDrawing_vertex : P.toContinuousDrawing.vertex = P.vertex := by rfl

/-- Path evaluation at a normalized segment position recovers the original segment. -/
theorem toContinuousDrawing_route_extend (e : Fin G.edges.length) (i : Fin (P.route e).segments)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    (P.toContinuousDrawing.route e).extend ((P.route e).position i t / (P.route e).segments) =
      (P.route e).eval i t :=
  (P.route e).toPath_extend_eq_eval i ht

/-- Traversing the segments as paths preserves the full support of the drawing. -/
@[simp] theorem toContinuousDrawing_support : P.toContinuousDrawing.support = P.support := by
  have he (e : Fin G.edges.length) :
      (P.toContinuousDrawing.route e).extend '' Icc (0 : ℝ) 1 = (P.route e).support := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨i, u, hu, _, heval⟩ := (P.route e).exists_eval_toPath ⟨t, ht⟩
      exact ((P.route e).mem_support_iff _).mpr
        ⟨i, u, hu, ((Path.extend_apply _ ht).trans heval).symm⟩
    · intro hz
      obtain ⟨i, t, ht, rfl⟩ := ((P.route e).mem_support_iff _).mp hz
      have hn : 0 < ((P.route e).segments : ℝ) := by positivity
      have hpos := (P.route e).position_mem i ht
      exact ⟨_, ⟨div_nonneg hpos.1 hn.le, (div_le_one hn).mpr hpos.2⟩,
        P.toContinuousDrawing_route_extend e i ht⟩
  simp only [ContinuousDrawing.support, PolygonalDrawing.support, toContinuousDrawing_vertex, he]

private theorem exists_open_segment_evaluation (e : Fin G.edges.length) {x : ℝ}
    (hx : x ∈ Ioo 0 1) :
    ∃ (i : Fin (P.route e).segments) (t : ℝ), t ∈ Icc 0 1 ∧
      ((P.route e).segments : ℝ) * x = (P.route e).position i t ∧
      (∀ b, ¬(P.route e).AtEnd i t b) ∧
      (P.toContinuousDrawing.route e).extend x = (P.route e).eval i t := by
  obtain ⟨i, t, ht, hpos, he⟩ := (P.route e).exists_eval_toPath ⟨x, hx.1.le, hx.2.le⟩
  have hn : 0 < ((P.route e).segments : ℝ) := by positivity
  refine ⟨i, t, ht, hpos, ?_, (Path.extend_apply _ ⟨hx.1.le, hx.2.le⟩).trans he⟩
  intro b hb
  have hlo : 0 < ((P.route e).segments : ℝ) * x := mul_pos hn hx.1
  have hhi : ((P.route e).segments : ℝ) * x < (P.route e).segments :=
    mul_lt_of_lt_one_right hn hx.2
  cases b
  · exact hlo.ne' (hpos.trans hb)
  · exact hhi.ne (hpos.trans hb)

/-- Traversing an embedded polygonal drawing gives a continuous embedding, including loops. -/
theorem IsEmbedding.toContinuousDrawing {P : PolygonalDrawing G} (h : P.IsEmbedding) :
    P.toContinuousDrawing.IsEmbedding where
  vertices_injective := h.vertices_injective
  simple := by
    intro e x hx y hy he
    obtain ⟨i, s, hs, hxs, hxi, hxe⟩ := P.exists_open_segment_evaluation e hx
    obtain ⟨j, t, ht, hyt, hyj, hye⟩ := P.exists_open_segment_evaluation e hy
    rcases h.simple e i j s t hs ht (hxe.symm.trans (he.trans hye)) with hpos | ⟨ha, _⟩ | ⟨_, hb⟩
    · have hn : 0 < ((P.route e).segments : ℝ) := by positivity
      exact mul_left_cancel₀ hn.ne' (hxs.trans (hpos.trans hyt.symm))
    · exact (hxi false ha).elim
    · exact (hyj false hb).elim
  vertex_contacts := by
    intro e x hx v hv he
    obtain ⟨i, t, ht, _, hi, heval⟩ := P.exists_open_segment_evaluation e hx
    obtain ⟨b, hb, _⟩ := h.vertex_contacts e i t ht v hv (heval.symm.trans he)
    exact hi b hb
  edge_contacts := by
    intro e f hne x y hx hy he
    obtain ⟨i, s, hs, _, hi, hxe⟩ := P.exists_open_segment_evaluation e hx
    obtain ⟨j, t, ht, _, _, hye⟩ := P.exists_open_segment_evaluation f hy
    obtain ⟨b, _, hb, _, _⟩ := h.edge_contacts e f hne i j s t hs ht
      (hxe.symm.trans (he.trans hye))
    exact hi b hb

/-- A polygonal embedding can be cut so that the contact at each dart lies on the
original outgoing segment, at a strictly positive fraction of its germ.
The cuts replace precisely straight portions and preserve the entire support. -/
theorem IsEmbedding.exists_diskCuts_along_germs {P : PolygonalDrawing G} (h : P.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) :
    ∃ cuts : P.toContinuousDrawing.DiskCuts,
      (∀ d : G.Dart, ∃ u ∈ Ioo (0 : ℝ) 1, cuts.contact d = P.vertex d.vertex + u • P.germ d) ∧
      cuts.support = P.support := by
  let n (e : Fin G.edges.length) : ℝ := (P.route e).segments
  have hn (e : Fin G.edges.length) : 1 ≤ n e := by
    dsimp only [n, Route.segments]
    exact_mod_cast Nat.le_add_left 1 (P.route e).bends
  have hp e : 0 < n e := zero_lt_one.trans_le (hn e)
  let window e := (3 * n e)⁻¹
  have hwindow (e : Fin G.edges.length) : window e ∈ Ioc 0 (1 / 3) := by
    change 0 < (3 * n e)⁻¹ ∧ (3 * n e)⁻¹ ≤ 1 / 3
    refine ⟨inv_pos.mpr (mul_pos (by norm_num) (hp e)), ?_⟩
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [hn e])
  obtain ⟨cuts, hsmall, _⟩ := h.toContinuousDrawing.exists_diskCuts_within hG window hwindow
    (fun _ => ∅) (fun _ => isClosed_empty) (fun _ _ => notMem_empty _)
  have hscale (e : Fin G.edges.length) : n e * window e < 1 := by
    dsimp only [window]
    rw [← div_eq_mul_inv, div_lt_one (mul_pos (by norm_num) (hp e))]
    linarith [hp e]
  have heval (d : G.Dart) {a : ℝ} (ha : a ∈ Icc 0 (window d.1)) :
      (P.toContinuousDrawing.route d.1).extend (Route.endTime d.2 a) =
        P.vertex d.vertex + (n d.1 * a) • P.germ d := by
    rcases d with ⟨e, b⟩
    let q := P.route e
    have hu : n e * a ∈ Icc 0 1 :=
      ⟨mul_nonneg (hp e).le ha.1,
        ((mul_le_mul_iff_of_pos_left (hp e)).mpr ha.2).trans (hscale e).le⟩
    have htime : q.position (q.endSegment b) (Route.endTime b (n e * a)) / n e =
        Route.endTime b a := by
      rw [q.position_near_end, div_eq_iff (hp e).ne']
      cases b <;> simp only [↓reduceIte, Bool.false_eq_true, Route.endTime] <;> ring
    have he := P.toContinuousDrawing_route_extend e (q.endSegment b) (Route.endTime_mem b hu)
    change (P.toContinuousDrawing.route e).extend
      (q.position (q.endSegment b) (Route.endTime b (n e * a)) / n e) = _ at he
    rw [htime, q.eval_near_end, P.endpoint_eq e b] at he
    exact he
  let endCut (d : G.Dart) := if d.2 then 1 - cuts.finish d.1 else cuts.start d.1
  have hcut (d : G.Dart) : endCut d ∈ Ioo 0 (window d.1) := by
    rcases d with ⟨e, b⟩
    cases b
    · exact ⟨(cuts.start_mem e).1, (hsmall e).1⟩
    · exact ⟨sub_pos.mpr (cuts.finish_mem e).2, by
        change 1 - cuts.finish e < window e
        linarith [(hsmall e).2]⟩
  have hcontact (d : G.Dart) :
      cuts.contact d = P.vertex d.vertex + (n d.1 * endCut d) • P.germ d := by
    have he := heval d ⟨(hcut d).1.le, (hcut d).2.le⟩
    have htime : Route.endTime d.2 (endCut d) =
        if d.2 then cuts.finish d.1 else cuts.start d.1 := by
      rcases d with ⟨e, b⟩
      cases b <;> simp [Route.endTime, endCut]
    rw [htime] at he
    exact he
  refine ⟨cuts, fun d => ⟨n d.1 * endCut d,
    ⟨mul_pos (hp _) (hcut d).1,
      (mul_lt_mul_of_pos_left (hcut d).2 (hp _)).trans (hscale _)⟩, hcontact d⟩, ?_⟩
  have hradial (d : G.Dart) :
      (fun t : ℝ => (P.toContinuousDrawing.route d.1).extend
        (Route.endTime d.2 (t * endCut d))) '' Icc 0 1 = cuts.radialSegment d := by
    rw [ContinuousDrawing.DiskCuts.radialSegment, segment_eq_image_lineMap]
    apply Set.image_congr
    intro t ht
    have hle : t * endCut d ≤ endCut d := mul_le_of_le_one_left (hcut d).1.le ht.2
    rw [heval d ⟨mul_nonneg ht.1 (hcut d).1.le, hle.trans (hcut d).2.le⟩,
      PolygonalDrawing.toContinuousDrawing_vertex, AffineMap.lineMap_apply_module', hcontact,
      add_sub_cancel_left, smul_smul, add_comm]
    congr 2
    ring
  rw [← P.toContinuousDrawing_support]
  apply Subset.antisymm
  · intro z hz
    rcases hz with (hv | he) | hd
    · exact Or.inl hv
    · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.mp he
      exact Or.inr (mem_iUnion.mpr ⟨e, t,
        ⟨(cuts.start_mem e).1.le.trans ht.1, ht.2.trans (cuts.finish_mem e).2.le⟩, rfl⟩)
    · obtain ⟨d, hd⟩ := mem_iUnion.mp hd
      rw [← hradial d] at hd
      obtain ⟨t, ht, rfl⟩ := hd
      have hu : t * endCut d ∈ Icc 0 1 :=
        ⟨mul_nonneg ht.1 (hcut d).1.le, (mul_le_of_le_one_left (hcut d).1.le ht.2).trans
          (((hcut d).2.le.trans (hwindow d.1).2).trans (by norm_num))⟩
      exact Or.inr (mem_iUnion.mpr ⟨d.1, _, Route.endTime_mem d.2 hu, rfl⟩)
  · intro z hz
    rcases hz with hv | he
    · exact Or.inl (Or.inl hv)
    obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.mp he
    by_cases hlo : cuts.start e ≤ t
    · by_cases hhi : t ≤ cuts.finish e
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨e, t, ⟨hlo, hhi⟩, rfl⟩))
      · let d : G.Dart := (e, true)
        have ha : (1 - t) / endCut d ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (sub_nonneg.mpr ht.2) (hcut d).1.le,
            (div_le_one (hcut d).1).mpr (by change 1 - t ≤ 1 - cuts.finish e; linarith)⟩
        apply Or.inr (mem_iUnion.mpr ⟨d, ?_⟩)
        rw [← hradial d]
        refine ⟨_, ha, ?_⟩
        change (P.toContinuousDrawing.route e).extend (1 - ((1 - t) / endCut d * endCut d)) = _
        rw [div_mul_cancel₀ _ (hcut d).1.ne', sub_sub_cancel]
    · let d : G.Dart := (e, false)
      have ha : t / endCut d ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg ht.1 (hcut d).1.le,
          (div_le_one (hcut d).1).mpr (le_of_lt (lt_of_not_ge hlo))⟩
      apply Or.inr (mem_iUnion.mpr ⟨d, ?_⟩)
      rw [← hradial d]
      refine ⟨_, ha, ?_⟩
      change (P.toContinuousDrawing.route e).extend (t / endCut d * endCut d) = _
      rw [div_mul_cancel₀ _ (hcut d).1.ne']

end Cslib.Complexity.Graph.PolygonalDrawing

namespace Cslib.Complexity.Graph.ContinuousDrawing

open Cslib.Polygonal Set

variable {G : Graph}

/-- One polygonal replacement preserves all joins and separations among the points of a
closed set disjoint from the cut support. The replacement retains the vertex positions,
outgoing directions and support near the vertices. -/
theorem DiskCuts.exists_polygonal_embedding_preserving_joins_on_closed
    {D : ContinuousDrawing G} (cuts : D.DiskCuts) (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {K : Set ℂ} (hK : IsClosed K) (havoid : Disjoint cuts.support K) :
    ∃ P : PolygonalDrawing G, P.IsEmbedding ∧ P.vertex = D.vertex ∧
      (∀ d, P.germ d = (1 / 4 : ℝ) • (cuts.contact d - D.vertex d.vertex)) ∧
      Disjoint P.support K ∧
      (∀ x ∈ K, ∀ y ∈ K, JoinedIn P.supportᶜ x y ↔ JoinedIn cuts.supportᶜ x y) ∧
      ∀ v ∈ G.vertices, ∀ z ∈ Metric.ball (D.vertex v) (cuts.radius v / 4),
        z ∈ P.support ↔ z ∈ cuts.support := by
  obtain ⟨p, ends, hP, hg, hd, hlocal, hhom⟩ := cuts.exists_attached_embedding h hG hK havoid
  let P := attach (D := D) p
  have hpaths (e : Fin G.edges.length) : ∃ H : (cuts.routeWithRadialEnds e).Homotopy
      (P.toContinuousDrawing.route e), ∀ st, H st ∉ K := by
    obtain ⟨M, hM⟩ := hhom e
    have hroute : range (cuts.routeWithRadialEnds e) ⊆ Kᶜ := by
      intro z hz hk
      apply Set.disjoint_left.mp havoid _ hk
      rw [← cuts.toContinuousDrawing_support]
      exact Or.inr (mem_iUnion.mpr ⟨e,
        ((cuts.routeWithRadialEnds e).image_extend_of_subset Subset.rfl).symm ▸ hz⟩)
    obtain ⟨J, hJ⟩ := cuts.exists_routeHomotopy_of_middle e M hroute hM
    let x := D.vertex (G.edgeEndpoint e false)
    let y := D.vertex (G.edgeEndpoint e true)
    obtain ⟨hs, hf, T, hT⟩ := (p e).exists_homotopy_toPath_attach x y
    let L := Path.segment x (cuts.innerContact (e, false))
    let R := Path.segment (cuts.innerContact (e, true)) y
    have hL : (Path.segment x (p e).start).cast rfl (ends e).1.symm = L := by
      ext t
      change AffineMap.lineMap x (p e).start (t : ℝ) = _
      rw [(ends e).1]
      rfl
    have hR : (Path.segment (p e).finish y).cast (ends e).2.symm rfl = R := by
      ext t
      change AffineMap.lineMap (p e).finish y (t : ℝ) = _
      rw [(ends e).2]
      rfl
    have hattach : (L.trans ((p e).toPath.cast (ends e).1.symm (ends e).2.symm)).trans R =
        ((Path.segment x (p e).start).trans (p e).toPath).trans (Path.segment (p e).finish y) := by
      rw [← hL, ← hR, ← Path.cast_trans, ← Path.cast_trans, Path.cast_rfl_rfl]
    let A := (J.cast rfl hattach).trans T
    refine ⟨A, fun st => ?_⟩
    change A st ∈ Kᶜ
    rw [Path.Homotopy.trans_apply]
    split
    · exact hJ _
    · exact fun hk => Set.disjoint_left.mp hd
        (Or.inr (mem_iUnion.mpr ⟨e, hT (mem_range_self _)⟩)) hk
  choose H hH using hpaths
  have hc := (cuts.toContinuousDrawing_isEmbedding h hG).preserves_joins_of_routeHomotopy
    hG hP.toContinuousDrawing H (fun v hv => Set.disjoint_left.mp havoid
      (Or.inl (Or.inl ⟨v, hv, rfl⟩))) hH
  change Disjoint P.toContinuousDrawing.support K ∧ ∀ x ∈ K, ∀ y ∈ K,
    JoinedIn P.toContinuousDrawing.supportᶜ x y ↔
      JoinedIn cuts.toContinuousDrawing.supportᶜ x y at hc
  rw [P.toContinuousDrawing_support, cuts.toContinuousDrawing_support] at hc
  exact ⟨P, hP, rfl, hg, hd, hc.2, hlocal⟩

/-- One polygonal replacement preserves any finite family of connections in the
complement of the support after the cuts and agrees with that support near vertices. -/
theorem DiskCuts.exists_polygonal_embedding_preserving_joins {D : ContinuousDrawing G}
    (cuts : D.DiskCuts) (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {ι : Type*} [Finite ι] (x y : ι → ℂ)
    (hjoin : ∀ i, JoinedIn cuts.supportᶜ (x i) (y i)) :
    ∃ P : PolygonalDrawing G, P.IsEmbedding ∧ P.vertex = D.vertex ∧
      (∀ d, P.germ d = (1 / 4 : ℝ) • (cuts.contact d - D.vertex d.vertex)) ∧
      (∀ i, JoinedIn P.supportᶜ (x i) (y i)) ∧
      ∀ v ∈ G.vertices, ∀ z ∈ Metric.ball (D.vertex v) (cuts.radius v / 4),
        z ∈ P.support ↔ z ∈ cuts.support := by
  let K := range x ∪ range y
  have hK : IsClosed K := ((finite_range x).union (finite_range y)).isClosed
  have hav : Disjoint cuts.support K := by
    apply Set.disjoint_left.mpr
    rintro _ hz (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact (hjoin i).source_mem hz
    · exact (hjoin i).target_mem hz
  obtain ⟨P, hP, hv, hg, _, hj, hlocal⟩ :=
    cuts.exists_polygonal_embedding_preserving_joins_on_closed h hG hK hav
  exact ⟨P, hP, hv, hg, (fun i =>
    (hj _ (Or.inl (mem_range_self i)) _ (Or.inr (mem_range_self i))).mpr (hjoin i)), hlocal⟩

/-- An embedded continuous drawing can be replaced polygonally at the same vertex
positions while avoiding a specified closed set disjoint from its original support. -/
theorem IsEmbedding.exists_polygonal_embedding_avoiding {D : ContinuousDrawing G}
    (hD : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {K : Set ℂ} (hK : IsClosed K) (havoid : Disjoint D.support K) :
    ∃ P : PolygonalDrawing G, P.IsEmbedding ∧ P.vertex = D.vertex ∧ Disjoint P.support K := by
  obtain ⟨cuts, _, hdisks⟩ := hD.exists_diskCuts_within hG (fun _ => 1 / 3)
    (fun _ => ⟨by norm_num, le_rfl⟩) (fun _ => K) (fun _ => hK)
    (fun v hv => Set.disjoint_left.mp havoid (Or.inl ⟨v, hv, rfl⟩))
  obtain ⟨P, hP, hv, _, hd, _⟩ :=
    cuts.exists_polygonal_embedding hD hG hK (cuts.support_disjoint hG havoid hdisks)
  exact ⟨P, hP, hv, hd⟩

/-- A graph with declared edge endpoints admits a continuous embedding exactly when it
admits a polygonal embedding. Both conversions preserve the vertex positions. -/
theorem exists_embedding_iff_exists_polygonalEmbedding
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) :
    (∃ D : ContinuousDrawing G, D.IsEmbedding) ↔ ∃ P : PolygonalDrawing G, P.IsEmbedding := by
  constructor
  · rintro ⟨D, hD⟩
    obtain ⟨P, hP, _, _⟩ :=
      hD.exists_polygonal_embedding_avoiding hG isClosed_empty disjoint_bot_right
    exact ⟨P, hP⟩
  · rintro ⟨P, hP⟩
    exact ⟨P.toContinuousDrawing, hP.toContinuousDrawing⟩

end Cslib.Complexity.Graph.ContinuousDrawing
