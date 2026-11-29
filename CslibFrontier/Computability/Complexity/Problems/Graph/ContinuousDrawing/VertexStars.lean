/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing
public import Mathlib.Topology.Homotopy.Contractible
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Certificate
import CslibFrontier.Foundations.Geometry.ArcComplement
import CslibFrontier.Foundations.Geometry.ComplementLogarithm
import Mathlib.Analysis.Convex.PathConnected

/-!
# Contractible neighborhoods in continuous graph drawings

At each vertex, a small closed disk meets only the initial arcs of the
incident darts. Those arcs form a compact contractible subset of the drawing.
For a disk cut the corresponding subset consists of radial segments.
-/

public section

namespace Cslib.Complexity.Graph.ContinuousDrawing

open Metric RotationSystem Set

variable {G : Graph} {D : ContinuousDrawing G}

private noncomputable def endTime (side : Bool) (t : ℝ) : ℝ :=
  if side then 1 - t / 3 else t / 3

private theorem endTime_mem {t : ℝ} (ht : t ∈ Icc 0 1) (side : Bool) :
    endTime side t ∈ Icc 0 1 := by
  cases side <;> simp only [endTime, Bool.false_eq_true, ↓reduceIte] <;>
    constructor <;> linarith [ht.1, ht.2]

private theorem endTime_mem_interior (t : unitInterval) (ht : t ≠ 0) (side : Bool) :
    endTime side t ∈ Ioo 0 1 := by
  have hpos : 0 < (t : ℝ) := t.property.1.lt_of_ne (fun hz => ht (Subtype.ext hz.symm))
  cases side <;> simp only [endTime, Bool.false_eq_true, ↓reduceIte] <;>
    constructor <;> linarith [t.property.2]

private noncomputable def endArc {v : ℕ} (d : {d : G.Dart // d.vertex = v}) :
    Path (D.vertex v) ((D.route d.val.1).extend (endTime d.val.2 1)) :=
  Path.ofLine (f := fun t => (D.route d.val.1).extend (endTime d.val.2 t))
    ((D.route d.val.1).continuous_extend.comp
      (by unfold endTime; split <;> fun_prop)).continuousOn
    (by
      have he := congrArg D.vertex d.property
      obtain ⟨⟨e, side⟩, hd⟩ := d
      cases side
      · change (D.route e).extend (0 / 3) = D.vertex v
        rw [zero_div, Path.extend_zero]
        exact he
      · change (D.route e).extend (1 - 0 / 3) = D.vertex v
        rw [zero_div, sub_zero, Path.extend_one]
        exact he)
    rfl

private theorem endArc_injective (h : D.IsEmbedding) {v : ℕ} (hv : v ∈ G.vertices)
    (d : {d : G.Dart // d.vertex = v}) : Function.Injective (endArc (D := D) d) := by
  intro t u he
  by_cases ht : t = 0
  · subst t
    by_cases hu : u = 0
    · exact hu.symm
    · exact (h.vertex_contacts d.val.1 _ (endTime_mem_interior u hu _) v hv
        (he.symm.trans (endArc (D := D) d).source)).elim
  by_cases hu : u = 0
  · subst u
    exact (h.vertex_contacts d.val.1 _ (endTime_mem_interior t ht _) v hv
      (he.trans (endArc (D := D) d).source)).elim
  have htime := h.simple d.val.1 (endTime_mem_interior t ht d.val.2)
    (endTime_mem_interior u hu d.val.2) he
  apply Subtype.ext
  unfold endTime at htime
  split at htime <;> linarith

private theorem endArc_meet (h : D.IsEmbedding) {v : ℕ}
    (d e : {d : G.Dart // d.vertex = v}) (hne : d ≠ e) (t u : unitInterval)
    (he : endArc (D := D) d t = endArc (D := D) e u) :
    endArc (D := D) d t = D.vertex v := by
  by_cases ht : t = 0
  · subst t
    exact (endArc d).source
  by_cases hu : u = 0
  · subst u
    exact he.trans (endArc e).source
  have hsame : d.val.1 = e.val.1 := by
    by_contra hne'
    exact h.edge_contacts _ _ hne' _ _ (endTime_mem_interior t ht _)
      (endTime_mem_interior u hu _) he
  have hside : d.val.2 ≠ e.val.2 :=
    fun h => hne (Subtype.ext (Prod.ext hsame h))
  have hp : (D.route d.val.1).extend (endTime d.val.2 t) =
      (D.route d.val.1).extend (endTime e.val.2 u) := by
    change (D.route d.val.1).extend (endTime d.val.2 t) =
      (D.route e.val.1).extend (endTime e.val.2 u) at he
    rwa [← hsame] at he
  have htime := h.simple _ (endTime_mem_interior t ht _) (endTime_mem_interior u hu _) hp
  have hclock {s r : Bool} {a b : ℝ} (ha : a ≤ 1) (hb : b ≤ 1)
      (heq : endTime s a = endTime r b) : s = r := by
    cases s <;> cases r
    · rfl
    · change a / 3 = 1 - b / 3 at heq
      linarith
    · change 1 - a / 3 = b / 3 at heq
      linarith
    · rfl
  exact (hside (hclock t.property.2 u.property.2 htime)).elim

/-- Disjoint vertex disks in the original drawing have their local support
covered by compact contractible stars within the drawing. -/
theorem IsEmbedding.exists_vertex_stars (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) :
    ∃ radius : ℕ → ℝ, (∀ v ∈ G.vertices, 0 < radius v) ∧
      (∀ v ∈ G.vertices, ∀ w ∈ G.vertices, v ≠ w →
        Disjoint (closedBall (D.vertex v) (radius v)) (closedBall (D.vertex w) (radius w))) ∧
      ∀ v ∈ G.vertices, ∃ A : Set ℂ, IsCompact A ∧ ContractibleSpace ↥A ∧
        A ⊆ D.support ∧ D.support ∩ closedBall (D.vertex v) (radius v) ⊆ A := by
  obtain ⟨radius, hpos, hdisj, hlocal⟩ := h.exists_vertex_disks_avoiding_other_arcs hG
  refine ⟨radius, hpos, hdisj, fun v hv => ?_⟩
  let A := insert (D.vertex v) (⋃ d : {d : G.Dart // d.vertex = v}, range (endArc (D := D) d))
  refine ⟨A, (isCompact_iUnion fun d => isCompact_range (endArc (D := D) d).continuous).insert _,
    contractibleSpace_insert_iUnion_range_of_paths endArc (endArc_injective h hv) (endArc_meet h),
    ?_, ?_⟩
  · rintro z (rfl | hz)
    · exact Or.inl ⟨v, hv, rfl⟩
    · obtain ⟨d, t, rfl⟩ := mem_iUnion.mp hz
      exact Or.inr (mem_iUnion.mpr ⟨d.val.1, ⟨endTime d.val.2 t, endTime_mem t.property _, rfl⟩⟩)
  · rintro z ⟨hz, hball⟩
    rcases hz with ⟨w, hw, rfl⟩ | he
    · have hwv : w = v := by
        by_contra hn
        exact Set.disjoint_left.mp (hdisj w hw v hv hn) (mem_closedBall_self (hpos w hw).le) hball
      subst w
      exact mem_insert _ _
    · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.mp he
      apply mem_insert_of_mem
      rcases hlocal v hv e t ht hball with ⟨he, htime⟩ | ⟨he, htime⟩
      · let d : {d : G.Dart // d.vertex = v} := ⟨(e, false), he⟩
        let u : unitInterval := ⟨3 * t, by constructor <;> linarith [ht.1]⟩
        refine mem_iUnion.mpr ⟨d, u, ?_⟩
        change (D.route e).extend (3 * t / 3) = _
        congr 1
        ring
      · let d : {d : G.Dart // d.vertex = v} := ⟨(e, true), he⟩
        let u : unitInterval := ⟨3 * (1 - t), by constructor <;> linarith [ht.2]⟩
        refine mem_iUnion.mpr ⟨d, u, ?_⟩
        change (D.route e).extend (1 - 3 * (1 - t) / 3) = _
        congr 1
        ring

/-- Inside the half-radius disk the cut support is covered by the compact
contractible star of all the incident radial segments. -/
theorem DiskCuts.exists_vertex_star (cuts : D.DiskCuts) (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) {v : ℕ} (hv : v ∈ G.vertices) :
    ∃ A : Set ℂ, IsCompact A ∧ ContractibleSpace ↥A ∧ A ⊆ cuts.support ∧
      cuts.support ∩ closedBall (D.vertex v) (cuts.radius v / 2) ⊆ A := by
  let p (d : {d : G.Dart // d.vertex = v}) := Path.segment (D.vertex v) (cuts.contact d.val)
  have hrange (d : {d : G.Dart // d.vertex = v}) : range (p d) = cuts.radialSegment d.val := by
    rw [show range (p d) = _ from Path.range_segment _ _, DiskCuts.radialSegment, d.property]
  let A := insert (D.vertex v) (⋃ d, range (p d))
  have hinj (d : {d : G.Dart // d.vertex = v}) : Function.Injective (p d) := by
    apply Path.segment_injective_of_ne
    have hv' : d.val.vertex ∈ G.vertices := d.property.symm ▸ hv
    exact fun he => cuts.contact_ne_vertex d.val hv'
      (he.symm.trans (congrArg D.vertex d.property).symm)
  have hmeet (d e : {d : G.Dart // d.vertex = v}) (hne : d ≠ e) (t u : unitInterval)
      (he : p d t = p e u) : p d t = D.vertex v := by
    have hne' : d.val ≠ e.val := fun h => hne (Subtype.ext h)
    have hleft : p d t ∈ cuts.radialSegment d.val := hrange d ▸ mem_range_self t
    have hright : p d t ∈ cuts.radialSegment e.val := he.symm ▸ (hrange e ▸ mem_range_self u)
    exact (cuts.eq_vertex_of_mem_radialSegments h hG hne' hleft hright).2.trans
      (congrArg D.vertex d.property)
  refine ⟨A, (isCompact_iUnion fun d => isCompact_range (p d).continuous).insert _,
    contractibleSpace_insert_iUnion_range_of_paths p hinj hmeet, ?_, ?_⟩
  · rintro z (rfl | hz)
    · exact Or.inl (Or.inl ⟨v, hv, rfl⟩)
    · obtain ⟨d, hd⟩ := mem_iUnion.mp hz
      exact Or.inr (mem_iUnion.mpr ⟨d.val, hrange d ▸ hd⟩)
  · rintro z ⟨hz, hball⟩
    rcases (cuts.mem_support_iff_in_halfDisk hG hv hball).mp hz with rfl | ⟨d, hd, ht⟩
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ (mem_iUnion.mpr ⟨⟨d, hd⟩, (hrange ⟨d, hd⟩).symm ▸ ht⟩)

/-- For one family of disjoint vertex disks, every original complementary
component has a point outside all their interiors. -/
theorem IsEmbedding.exists_vertex_disks_with_exterior_complement_points (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) :
    ∃ radius : ℕ → ℝ, (∀ v ∈ G.vertices, 0 < radius v) ∧
      (∀ v ∈ G.vertices, ∀ w ∈ G.vertices, v ≠ w →
        Disjoint (closedBall (D.vertex v) (radius v)) (closedBall (D.vertex w) (radius w))) ∧
      ∀ x ∉ D.support, ∃ y, JoinedIn D.supportᶜ x y ∧
        ∀ v ∈ G.vertices, y ∉ ball (D.vertex v) (radius v) := by
  obtain ⟨radius, hpos, hdisj, hstars⟩ := h.exists_vertex_stars hG
  refine ⟨radius, hpos, hdisj, fun x hx => ?_⟩
  let V := {v // v ∈ G.vertices}
  obtain ⟨y, hj, hy⟩ := exists_joinedIn_outside_disjoint_disks_of_local_covers
    D.isCompact_support.isClosed (fun v : V => D.vertex v) (fun v => radius v)
    (fun v w hne => hdisj v v.property w w.property (fun he => hne (Subtype.ext he)))
    (fun v => by
      obtain ⟨B, hB, hcontract, hs, hcover⟩ := hstars v v.property
      exact ⟨B, hB, isPathConnected_compl_of_compact_contractible hB, hs, hcover⟩) hx
  exact ⟨y, hj, fun v hv => hy ⟨v, hv⟩⟩

/-- Every complementary component of a cut drawing has a point outside all
the open half-radius vertex disks. -/
theorem DiskCuts.exists_exterior_complement_point (cuts : D.DiskCuts) (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) {x : ℂ} (hx : x ∉ cuts.support) :
    ∃ y, JoinedIn cuts.supportᶜ x y ∧
      ∀ v ∈ G.vertices, y ∉ ball (D.vertex v) (cuts.radius v / 2) := by
  let V := {v // v ∈ G.vertices}
  have hd (v : V) : closedBall (D.vertex v) (cuts.radius v / 2) ⊆
      closedBall (D.vertex v) (cuts.radius v) :=
    closedBall_subset_closedBall (by linarith [cuts.radius_pos v v.property])
  obtain ⟨y, hj, hy⟩ := exists_joinedIn_outside_disjoint_disks_of_local_covers
    cuts.isCompact_support.isClosed (fun v : V => D.vertex v) (fun v => cuts.radius v / 2)
    (fun v w hne => (cuts.disks_disjoint v v.property w w.property
      (fun he => hne (Subtype.ext he))).mono (hd v) (hd w))
    (fun v => by
      obtain ⟨B, hB, hcontract, hs, hcover⟩ := cuts.exists_vertex_star h hG v.property
      exact ⟨B, hB, isPathConnected_compl_of_compact_contractible hB, hs, hcover⟩) hx
  exact ⟨y, hj, fun v hv => hy ⟨v, hv⟩⟩

end Cslib.Complexity.Graph.ContinuousDrawing
