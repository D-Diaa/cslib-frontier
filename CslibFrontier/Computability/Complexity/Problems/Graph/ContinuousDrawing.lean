/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.Dart
public import CslibFrontier.Foundations.Geometry.Polygonal.Route
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Path
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Certificate
import CslibFrontier.Foundations.Geometry.Polygonal.CircleGaps
import CslibFrontier.Foundations.Geometry.Polygonal.SampledRoute
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Subpath

/-!
# Simultaneous vertex-disk cuts for continuous graph embeddings

A continuous edge path can leave a vertex disk more than once. Cut the first end at its last
contact in the first third of the path and the second end at its first contact in the last
third. The disks are chosen to miss every edge portion outside the relevant endpoint thirds.
Thus all trimmed interiors avoid all closed vertex disks at once, including for loops.
Uniform polygonal samples of the trimmed arcs retain their contacts, avoid the smaller
vertex disks and the other edges' radial segments, and stay mutually disjoint.
-/

public section

namespace Cslib.Complexity.Graph

open Cslib.Polygonal Filter Set

/-- A vertex placement and a continuous path for each indexed edge with its given endpoints. -/
structure ContinuousDrawing (G : Graph) where
  /-- Coordinate of each declared vertex. -/
  vertex : ℕ → ℂ
  /-- The path for the listed edge, oriented from its first endpoint to its second endpoint. -/
  route (e : Fin G.edges.length) :
    Path (vertex (G.edgeEndpoint e false)) (vertex (G.edgeEndpoint e true))

namespace ContinuousDrawing

variable {G : Graph} (D : ContinuousDrawing G)

/-- All declared vertex points and all points traversed by the original edge paths. -/
@[expose] noncomputable def support : Set ℂ :=
  D.vertex '' {v | v ∈ G.vertices} ∪
    ⋃ e, (D.route e).extend '' Icc (0 : ℝ) 1

/-- The support of a continuous drawing is compact. -/
theorem isCompact_support : IsCompact D.support :=
  ((G.vertices.finite_toSet.image D.vertex).isCompact).union
    (isCompact_iUnion fun e => isCompact_Icc.image (D.route e).continuous_extend)

/-- Embedded continuous paths meet only at common endpoints. A loop can identify its two
endpoints, and its open parameter interval is still injectively embedded. -/
structure IsEmbedding : Prop where
  /-- Distinct declared vertices occupy different points. -/
  vertices_injective : InjOn D.vertex {v | v ∈ G.vertices}
  /-- Each open edge is simple. -/
  simple : ∀ e, InjOn (D.route e).extend (Ioo 0 1)
  /-- Open edges avoid every declared vertex. -/
  vertex_contacts : ∀ e t, t ∈ Ioo 0 1 → ∀ v ∈ G.vertices,
    (D.route e).extend t ≠ D.vertex v
  /-- Distinct open edges are disjoint. -/
  edge_contacts : ∀ e f, e ≠ f → ∀ a b, a ∈ Ioo 0 1 → b ∈ Ioo 0 1 →
    (D.route e).extend a ≠ (D.route f).extend b

/-- Simultaneous cuts through the endpoint circles. The open trimmed path avoids every
closed vertex disk, and the two cuts occur in disjoint thirds even when the edge is a loop. -/
structure DiskCuts where
  /-- Radius at each declared vertex. -/
  radius : ℕ → ℝ
  /-- Start cut time for each indexed edge. -/
  start : Fin G.edges.length → ℝ
  /-- Finish cut time for each indexed edge. -/
  finish : Fin G.edges.length → ℝ
  /-- Every declared radius is positive. -/
  radius_pos : ∀ v ∈ G.vertices, 0 < radius v
  /-- Closed disks at distinct declared vertices are disjoint. -/
  disks_disjoint : ∀ v ∈ G.vertices, ∀ w ∈ G.vertices, v ≠ w →
    Disjoint (Metric.closedBall (D.vertex v) (radius v)) (Metric.closedBall (D.vertex w) (radius w))
  /-- The start cut is interior to the first third of the edge. -/
  start_mem : ∀ e, start e ∈ Ioo 0 (1 / 3)
  /-- The finish cut is interior to the last third of the edge. -/
  finish_mem : ∀ e, finish e ∈ Ioo (2 / 3) 1
  /-- The start contact lies on its endpoint circle. -/
  start_sphere : ∀ e : Fin G.edges.length, let v := G.edgeEndpoint e false
    (D.route e).extend (start e) ∈ Metric.sphere (D.vertex v) (radius v)
  /-- The finish contact lies on its endpoint circle. -/
  finish_sphere : ∀ e : Fin G.edges.length, let v := G.edgeEndpoint e true
    (D.route e).extend (finish e) ∈ Metric.sphere (D.vertex v) (radius v)
  /-- The open trimmed path misses all closed vertex disks. -/
  outside : ∀ e t, t ∈ Ioo (start e) (finish e) → ∀ v ∈ G.vertices,
    (D.route e).extend t ∉ Metric.closedBall (D.vertex v) (radius v)

private theorem exists_last_level_before {f : ℝ → ℝ} (hf : Continuous f) {a b r : ℝ}
    (hab : a ≤ b) (ha : f a ≤ r) (hb : r < f b) :
    ∃ t ∈ Ico a b, f t = r ∧ ∀ u ∈ Ioc t b, r < f u := by
  let sublevel := Icc a b ∩ f ⁻¹' Iic r
  have hc : IsCompact sublevel := isCompact_Icc.inter_right (isClosed_Iic.preimage hf)
  obtain ⟨t, ⟨⟨hta, htb⟩, ht⟩, greatest⟩ := hc.exists_isGreatest ⟨a, ⟨le_rfl, hab⟩, ha⟩
  have hbefore : t < b := htb.lt_of_ne (fun he => hb.not_ge (he ▸ ht))
  have hafter (u : ℝ) (hu : u ∈ Ioc t b) : r < f u := by
    exact lt_of_not_ge (fun he => hu.1.not_ge (greatest ⟨⟨hta.trans hu.1.le, hu.2⟩, he⟩))
  refine ⟨t, ⟨hta, hbefore⟩, le_antisymm ht (le_of_not_gt fun hlt => ?_), hafter⟩
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc htb hf.continuousOn ⟨hlt.le, hb.le⟩
  have hut : t < u := hu.1.lt_of_ne (fun h => hlt.ne (h.symm ▸ he))
  exact (hafter u ⟨hut, hu.2⟩).ne he.symm

private theorem exists_first_level_after {f : ℝ → ℝ} (hf : Continuous f) {a b r : ℝ}
    (hab : a ≤ b) (ha : r < f a) (hb : f b ≤ r) :
    ∃ t ∈ Ioc a b, f t = r ∧ ∀ u ∈ Ico a t, r < f u := by
  obtain ⟨t, ht, he, hafter⟩ := exists_last_level_before (hf.comp continuous_neg)
    (neg_le_neg hab) (by simpa using hb) (by simpa using ha)
  exact ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simpa using he, fun u hu => by
    simpa using hafter (-u) ⟨by linarith [hu.2], neg_le_neg hu.1⟩⟩

private noncomputable def cutWindow (δ : Fin G.edges.length → ℝ) (v : ℕ)
    (e : Fin G.edges.length) : Set ℝ :=
  Icc (if G.edgeEndpoint e false = v then δ e else 0)
    (if G.edgeEndpoint e true = v then 1 - δ e else 1)

open RotationSystem in
private theorem exists_disjoint_vertex_disks (h : D.IsEmbedding)
    (δ : Fin G.edges.length → ℝ) (hδ : ∀ e, δ e ∈ Ioc 0 (1 / 3))
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (K : ℕ → Set ℂ) (hK : ∀ v, IsClosed (K v))
    (hKvertices : ∀ v ∈ G.vertices, D.vertex v ∉ K v) :
    ∃ radius : ℕ → ℝ, (∀ v ∈ G.vertices, 0 < radius v) ∧
      (∀ v ∈ G.vertices, ∀ w ∈ G.vertices, v ≠ w →
        Disjoint (Metric.closedBall (D.vertex v) (radius v))
          (Metric.closedBall (D.vertex w) (radius w))) ∧
      (∀ v ∈ G.vertices, ∀ e t, t ∈ cutWindow δ v e →
        radius v < dist ((D.route e).extend t) (D.vertex v)) ∧
      ∀ v ∈ G.vertices, Disjoint (Metric.closedBall (D.vertex v) (radius v)) (K v) := by
  let obstacles (v : ℕ) := (D.vertex '' {w | w ∈ G.vertices ∧ w ≠ v} ∪
    ⋃ e : Fin G.edges.length, (D.route e).extend '' cutWindow δ v e) ∪ K v
  have hclosed (v : ℕ) : IsClosed (obstacles v) := by
    have hfinite : {w | w ∈ G.vertices ∧ w ≠ v}.Finite :=
      G.vertices.toFinset.finite_toSet.subset (fun _ hw => List.mem_toFinset.mpr hw.1)
    exact ((hfinite.image _).isClosed.union
      (isClosed_iUnion_of_finite fun e =>
        (isCompact_Icc.image (D.route e).continuous_extend).isClosed)).union (hK v)
  have hcenter (v : ℕ) (hv : v ∈ G.vertices) : D.vertex v ∉ obstacles v := by
    rintro ((⟨w, ⟨hw, hne⟩, he⟩ | he) | hmem)
    · exact hne (h.vertices_injective hw hv he)
    · obtain ⟨e, t, ht, he⟩ := mem_iUnion.mp he
      have ht0 : 0 ≤ t := le_trans (by split <;> linarith [(hδ e).1]) ht.1
      have ht1 : t ≤ 1 := le_trans ht.2 (by split <;> linarith [(hδ e).1])
      rcases ht0.eq_or_lt with hzero | hpos
      · subst t
        have hne : G.edgeEndpoint e false ≠ v := by
          intro he
          have hl := ht.1
          simp only [he, ite_true] at hl
          linarith [(hδ e).1]
        exact hne (h.vertices_injective (vertex_mem hG (e, false)) hv
          ((D.route e).extend_zero.symm.trans he))
      rcases ht1.eq_or_lt with hone | hlt
      · subst t
        have hne : G.edgeEndpoint e true ≠ v := by
          intro he
          have hl := ht.2
          simp only [he, ite_true] at hl
          linarith [(hδ e).1]
        exact hne (h.vertices_injective (vertex_mem hG (e, true)) hv
          ((D.route e).extend_one.symm.trans he))
      exact h.vertex_contacts e t ⟨hpos, hlt⟩ v hv he
    · exact hKvertices v hv hmem
  have hball (v : ℕ) : ∃ r > 0, v ∈ G.vertices →
      Metric.ball (D.vertex v) r ⊆ (obstacles v)ᶜ := by
    by_cases hv : v ∈ G.vertices
    · obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (hclosed v).isOpen_compl _ (hcenter v hv)
      exact ⟨r, hr, fun _ => hsub⟩
    · exact ⟨1, by norm_num, fun he => (hv he).elim⟩
  choose raw hraw havoid using hball
  have hdist (v : ℕ) (hv : v ∈ G.vertices) (z : ℂ) (hz : z ∈ obstacles v) :
      raw v ≤ dist z (D.vertex v) :=
    le_of_not_gt (fun he => havoid v hv (Metric.mem_ball.mpr he) hz)
  refine ⟨fun v => raw v / 3, fun v _ => by linarith [hraw v], ?_, ?_, ?_⟩
  · intro v hv w hw hne
    apply Set.disjoint_left.mpr
    intro z hzv hzw
    have h₁ := hdist v hv (D.vertex w) (Or.inl (Or.inl ⟨w, ⟨hw, hne.symm⟩, rfl⟩))
    have h₂ := hdist w hw (D.vertex v) (Or.inl (Or.inl ⟨v, ⟨hv, hne⟩, rfl⟩))
    have htri := dist_triangle (D.vertex v) z (D.vertex w)
    rw [dist_comm (D.vertex v) z] at htri
    rw [dist_comm (D.vertex w) (D.vertex v)] at h₁
    linarith [Metric.mem_closedBall.mp hzv, Metric.mem_closedBall.mp hzw, hraw v]
  · intro v hv e t ht
    have hd := hdist v hv _ (Or.inl (Or.inr (mem_iUnion.mpr ⟨e, t, ht, rfl⟩)))
    linarith [hraw v]
  · intro v hv
    apply Set.disjoint_left.mpr
    intro z hz hmem
    linarith [hdist v hv z (Or.inr hmem), Metric.mem_closedBall.mp hz, hraw v]

/-- Small disjoint vertex disks meet only the declared center vertex and the
first or last third of the incident edges and avoid a prescribed closed set. -/
theorem IsEmbedding.exists_vertex_disks_avoiding_other_arcs {D : ContinuousDrawing G}
    (h : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {K : Set ℂ} (hK : IsClosed K) (hKvertex : ∀ v ∈ G.vertices, D.vertex v ∉ K) :
    ∃ radius : ℕ → ℝ, (∀ v ∈ G.vertices, 0 < radius v) ∧
      (∀ v ∈ G.vertices, ∀ w ∈ G.vertices, v ≠ w →
        Disjoint (Metric.closedBall (D.vertex v) (radius v))
          (Metric.closedBall (D.vertex w) (radius w))) ∧
      (∀ v ∈ G.vertices, Disjoint (Metric.closedBall (D.vertex v) (radius v)) K) ∧
      ∀ v ∈ G.vertices, ∀ e t, t ∈ Icc (0 : ℝ) 1 →
        (D.route e).extend t ∈ Metric.closedBall (D.vertex v) (radius v) →
        (G.edgeEndpoint e false = v ∧ t < 1 / 3) ∨
          (G.edgeEndpoint e true = v ∧ 2 / 3 < t) := by
  obtain ⟨radius, hpos, hdisj, hwindow, hclear⟩ := D.exists_disjoint_vertex_disks h
    (fun _ => 1 / 3) (fun _ => ⟨by norm_num, le_rfl⟩) hG (fun _ => K) (fun _ => hK) hKvertex
  refine ⟨radius, hpos, hdisj, hclear, fun v hv e t ht hb => ?_⟩
  by_contra! hbad
  have hw : t ∈ cutWindow (fun _ => 1 / 3) v e := by
    unfold cutWindow
    constructor
    · split
      · exact hbad.1 ‹_›
      · exact ht.1
    · split
      · have ht' := hbad.2 ‹_›
        linarith
      · exact ht.2
  exact (hwindow v hv e t hw).not_ge (Metric.mem_closedBall.mp hb)

/-- All edges of a continuous embedding can be trimmed simultaneously at disjoint round
vertex disks. Prescribed positive windows of at most a third of each path bound where
the cuts are made. The open trimmed paths stay outside every disk. The disks
avoid the prescribed closed obstacle at each vertex, which must miss that vertex. -/
theorem IsEmbedding.exists_diskCuts_within {D : ContinuousDrawing G} (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (δ : Fin G.edges.length → ℝ) (hδ : ∀ e, δ e ∈ Ioc 0 (1 / 3))
    (K : ℕ → Set ℂ) (hK : ∀ v, IsClosed (K v))
    (hKvertices : ∀ v ∈ G.vertices, D.vertex v ∉ K v) :
    ∃ cuts : D.DiskCuts, (∀ e, cuts.start e < δ e ∧ 1 - δ e < cuts.finish e) ∧
      ∀ v ∈ G.vertices, Disjoint (Metric.closedBall (D.vertex v) (cuts.radius v)) (K v) := by
  obtain ⟨radius, hpos, hdisj, hwindow, hclear⟩ :=
    D.exists_disjoint_vertex_disks h δ hδ hG K hK hKvertices
  have hδlow e : 0 < δ e := (hδ e).1
  have hδhigh e : δ e ≤ 1 / 3 := (hδ e).2
  let first (e : Fin G.edges.length) := G.edgeEndpoint e false
  let last (e : Fin G.edges.length) := G.edgeEndpoint e true
  have hfirst e : first e ∈ G.vertices := RotationSystem.vertex_mem hG (e, false)
  have hlast e : last e ∈ G.vertices := RotationSystem.vertex_mem hG (e, true)
  have hmiddle (e : Fin G.edges.length) (t : ℝ) (ht : t ∈ Icc (δ e) (1 - δ e))
      (v : ℕ) (hv : v ∈ G.vertices) : radius v < dist ((D.route e).extend t) (D.vertex v) := by
    apply hwindow v hv e t
    exact ⟨le_trans (by split <;> linarith [hδlow e]) ht.1,
      le_trans ht.2 (by split <;> linarith [hδlow e])⟩
  have hstart (e : Fin G.edges.length) : ∃ s ∈ Ioo 0 (δ e),
      dist ((D.route e).extend s) (D.vertex (first e)) = radius (first e) ∧
      ∀ t ∈ Ioc s (δ e), radius (first e) < dist ((D.route e).extend t) (D.vertex (first e)) := by
    obtain ⟨s, hs, he, hout⟩ := exists_last_level_before
      ((D.route e).continuous_extend.dist continuous_const) (hδlow e).le
      (by simpa only [Path.extend_zero, first, dist_self] using (hpos _ (hfirst e)).le)
      (hmiddle e _ ⟨le_rfl, by linarith [hδhigh e]⟩ _ (hfirst e))
    refine ⟨s, ⟨hs.1.lt_of_ne ?_, hs.2⟩, he, hout⟩
    intro hz
    simp only [← hz, Path.extend_zero, first, dist_self] at he
    exact (hpos _ (hfirst e)).ne' he.symm
  have hfinish (e : Fin G.edges.length) : ∃ s ∈ Ioo (1 - δ e) 1,
      dist ((D.route e).extend s) (D.vertex (last e)) = radius (last e) ∧
      ∀ t ∈ Ico (1 - δ e) s, radius (last e) < dist ((D.route e).extend t) (D.vertex (last e)) := by
    obtain ⟨s, hs, he, hout⟩ := exists_first_level_after
      ((D.route e).continuous_extend.dist continuous_const) (by linarith [hδlow e] : 1 - δ e ≤ 1)
      (hmiddle e _ ⟨by linarith [hδhigh e], le_rfl⟩ _ (hlast e))
      (by simpa only [Path.extend_one, last, dist_self] using (hpos _ (hlast e)).le)
    refine ⟨s, ⟨hs.1, hs.2.lt_of_ne ?_⟩, he, hout⟩
    intro hz
    simp only [hz, Path.extend_one, last, dist_self] at he
    exact (hpos _ (hlast e)).ne' he.symm
  choose start hs using hstart
  choose finish hf using hfinish
  refine ⟨⟨radius, start, finish, hpos, hdisj,
    fun e => ⟨(hs e).1.1, (hs e).1.2.trans_le (hδhigh e)⟩,
    fun e => ⟨(by linarith [hδhigh e] : (2 / 3 : ℝ) ≤ 1 - δ e).trans_lt (hf e).1.1,
      (hf e).1.2⟩, fun e => (hs e).2.1, fun e => (hf e).2.1, ?_⟩,
    fun e => ⟨(hs e).1.2, (hf e).1.1⟩, hclear⟩
  intro e t ht v hv hz
  have ht0 : 0 ≤ t := (lt_trans (hs e).1.1 ht.1).le
  have ht1 : t ≤ 1 := (lt_trans ht.2 (hf e).1.2).le
  have hout : radius v < dist ((D.route e).extend t) (D.vertex v) := by
    by_cases h0 : first e = v ∧ t < δ e
    · rw [← h0.1]
      exact (hs e).2.2 t ⟨ht.1, h0.2.le⟩
    by_cases h1 : last e = v ∧ 1 - δ e < t
    · rw [← h1.1]
      exact (hf e).2.2 t ⟨h1.2.le, ht.2⟩
    apply hwindow v hv e t
    change (if first e = v then δ e else 0) ≤ t ∧
      t ≤ (if last e = v then 1 - δ e else 1)
    constructor
    · split
      next he => exact le_of_not_gt fun ht => h0 ⟨he, ht⟩
      next => exact ht0
    · split
      next he => exact le_of_not_gt fun ht => h1 ⟨he, ht⟩
      next => exact ht1
  exact hout.not_ge (Metric.mem_closedBall.mp hz)

/-- Simultaneous cuts at disjoint round vertex disks. -/
theorem IsEmbedding.exists_diskCuts {D : ContinuousDrawing G} (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) : Nonempty D.DiskCuts := by
  obtain ⟨cuts, _⟩ := h.exists_diskCuts_within hG (fun _ => 1 / 3)
    (fun _ => ⟨by norm_num, le_rfl⟩) (fun _ => ∅) (fun _ => isClosed_empty)
    (fun _ _ => notMem_empty _)
  exact ⟨cuts⟩

/-- The boundary contact of a dart is the cut at that end of its edge. -/
@[expose] noncomputable def DiskCuts.contact {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    (d : G.Dart) : ℂ :=
  (D.route d.1).extend (if d.2 then cuts.finish d.1 else cuts.start d.1)

/-- The contacts distinguish all indexed edge ends, including the two ends of a loop. -/
theorem DiskCuts.contact_injective {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    (h : D.IsEmbedding) : Function.Injective cuts.contact := by
  let time (e : Fin G.edges.length) (side : Bool) := if side then cuts.finish e else cuts.start e
  have htime (e : Fin G.edges.length) (side : Bool) : time e side ∈ Ioo 0 1 := by
    cases side
    · exact ⟨(cuts.start_mem e).1, lt_trans (cuts.start_mem e).2 (by norm_num)⟩
    · exact ⟨lt_trans (by norm_num) (cuts.finish_mem e).1, (cuts.finish_mem e).2⟩
  rintro ⟨e, a⟩ ⟨f, b⟩ heq
  change (D.route e).extend (time e a) = (D.route f).extend (time f b) at heq
  have hef : e = f := by
    by_contra hn
    exact h.edge_contacts e f hn _ _ (htime e a) (htime f b) heq
  subst f
  have ht := h.simple e (htime e a) (htime e b) heq
  cases a <;> cases b
  · rfl
  · change cuts.start e = cuts.finish e at ht
    linarith [(cuts.start_mem e).2, (cuts.finish_mem e).1]
  · change cuts.finish e = cuts.start e at ht
    linarith [(cuts.start_mem e).2, (cuts.finish_mem e).1]
  · rfl

/-- The closed trimmed arc includes both boundary contacts. -/
@[expose] noncomputable def DiskCuts.trimmed {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    (e : Fin G.edges.length) : Set ℂ :=
  (D.route e).extend '' Icc (cuts.start e) (cuts.finish e)

/-- The time of the first cut precedes that of the second cut, including for a loop. -/
theorem DiskCuts.trimmedTime_lt {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    (e : Fin G.edges.length) : cuts.start e < cuts.finish e := by
  linarith [(cuts.start_mem e).2, (cuts.finish_mem e).1]

private theorem DiskCuts.trimmedTimes_subset {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    (e : Fin G.edges.length) : Icc (cuts.start e) (cuts.finish e) ⊆ Ioo 0 1 :=
  fun _ ht => ⟨(cuts.start_mem e).1.trans_le ht.1, ht.2.trans_lt (cuts.finish_mem e).2⟩

/-- Traverse the trimmed arc from its first boundary contact to its second. -/
@[expose] noncomputable def DiskCuts.trimmedPath {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    (e : Fin G.edges.length) : Path (cuts.contact (e, false)) (cuts.contact (e, true)) :=
  Path.ofLine (f := fun t =>
    (D.route e).extend (AffineMap.lineMap (cuts.start e) (cuts.finish e) t))
    ((D.route e).continuous_extend.comp (by fun_prop)).continuousOn
    (congrArg (D.route e).extend (AffineMap.lineMap_apply_zero _ _))
    (congrArg (D.route e).extend (AffineMap.lineMap_apply_one _ _))

/-- The trimmed path traverses the entire closed trimmed arc. -/
theorem DiskCuts.range_trimmedPath {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    (e : Fin G.edges.length) : range (cuts.trimmedPath e) = cuts.trimmed e := by
  change range ((D.route e).extend ∘
    (AffineMap.lineMap (cuts.start e) (cuts.finish e) : ℝ → ℝ) ∘
    ((↑) : unitInterval → ℝ)) = cuts.trimmed e
  rw [range_comp, range_comp, Subtype.range_coe, ← segment_eq_image_lineMap ℝ,
    segment_eq_Icc (cuts.trimmedTime_lt e).le]
  rfl

/-- Trimming gives an injective path, including when the original edge is a loop. -/
theorem DiskCuts.trimmedPath_injective {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    (h : D.IsEmbedding) (e : Fin G.edges.length) : Function.Injective (cuts.trimmedPath e) := by
  intro s t he
  let f : ℝ →ᵃ[ℝ] ℝ := AffineMap.lineMap (cuts.start e) (cuts.finish e)
  have hmem (u : unitInterval) : f u ∈ Ioo 0 1 := by
    apply cuts.trimmedTimes_subset e
    rw [← segment_eq_Icc (cuts.trimmedTime_lt e).le]
    exact lineMap_mem_segment ℝ _ _ u.property
  change (D.route e).extend (f s) = (D.route e).extend (f t) at he
  exact Subtype.ext (AffineMap.lineMap_injective ℝ (cuts.trimmedTime_lt e).ne
    (h.simple e (hmem s) (hmem t) he))

/-- A trimmed arc remains compact. -/
theorem DiskCuts.isCompact_trimmed {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    (e : Fin G.edges.length) : IsCompact (cuts.trimmed e) :=
  isCompact_Icc.image (D.route e).continuous_extend

/-- The trimmed arcs of distinct edges are disjoint even for edges sharing their original
endpoints. This includes their contacts on the disk boundaries. -/
theorem DiskCuts.trimmed_disjoint {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    (h : D.IsEmbedding) : Pairwise fun e f => Disjoint (cuts.trimmed e) (cuts.trimmed f) := by
  intro e f hef
  apply Set.disjoint_left.mpr
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, heq⟩
  exact h.edge_contacts e f hef a b (cuts.trimmedTimes_subset e ha)
    (cuts.trimmedTimes_subset f hb) heq.symm

/-- Each dart's boundary contact lies on the circle of its declared endpoint. -/
theorem DiskCuts.contact_mem_sphere {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    (d : G.Dart) : cuts.contact d ∈ Metric.sphere (D.vertex d.vertex) (cuts.radius d.vertex) := by
  rcases d with ⟨e, b⟩
  cases b
  · exact cuts.start_sphere e
  · exact cuts.finish_sphere e

/-- The straight segment from a vertex to the corresponding contact on its disk. -/
@[expose] noncomputable def DiskCuts.radialSegment {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    (d : G.Dart) : Set ℂ :=
  segment ℝ (D.vertex d.vertex) (cuts.contact d)

/-- A radial segment stays in its vertex's closed disk. -/
theorem DiskCuts.radialSegment_subset_disk {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    (d : G.Dart) (hd : d.vertex ∈ G.vertices) :
    cuts.radialSegment d ⊆ Metric.closedBall (D.vertex d.vertex) (cuts.radius d.vertex) :=
  (convex_closedBall _ _).segment_subset (Metric.mem_closedBall_self (cuts.radius_pos _ hd).le)
    (Metric.sphere_subset_closedBall (cuts.contact_mem_sphere d))

/-- Positive disk radii separate contacts from their vertices. -/
theorem DiskCuts.contact_ne_vertex {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    (d : G.Dart) (hd : d.vertex ∈ G.vertices) : cuts.contact d ≠ D.vertex d.vertex := by
  intro he
  have hdisk := Metric.mem_sphere.mp (cuts.contact_mem_sphere d)
  rw [he, dist_self] at hdisk
  exact (cuts.radius_pos _ hd).ne' hdisk.symm

/-- Two different radial segments can meet only at the vertex they share. -/
theorem DiskCuts.eq_vertex_of_mem_radialSegments {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    (h : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {a b : G.Dart} (hne : a ≠ b) {z : ℂ}
    (ha : z ∈ cuts.radialSegment a) (hb : z ∈ cuts.radialSegment b) :
    a.vertex = b.vertex ∧ z = D.vertex a.vertex := by
  have hva := RotationSystem.vertex_mem hG a
  have hvb := RotationSystem.vertex_mem hG b
  have hv : a.vertex = b.vertex := by
    by_contra hd
    exact Set.disjoint_left.mp (cuts.disks_disjoint _ hva _ hvb hd)
      (cuts.radialSegment_subset_disk a hva ha) (cuts.radialSegment_subset_disk b hvb hb)
  refine ⟨hv, ?_⟩
  by_contra hz
  let v := D.vertex a.vertex
  change z ∈ segment ℝ v (cuts.contact a) at ha
  change z ∈ segment ℝ (D.vertex b.vertex) (cuts.contact b) at hb
  rw [← hv] at hb
  rw [segment_eq_image_lineMap] at ha hb
  obtain ⟨s, hs, he⟩ := ha
  obtain ⟨t, ht, hf⟩ := hb
  have hsne : s ≠ 0 := by
    intro h0
    exact hz (by simpa only [h0, AffineMap.lineMap_apply_zero] using he.symm)
  have hmul : s • (cuts.contact a - v) = t • (cuts.contact b - v) := by
    have heq : AffineMap.lineMap v (cuts.contact a) s =
        AffineMap.lineMap v (cuts.contact b) t := he.trans hf.symm
    simpa only [AffineMap.lineMap_apply_module', add_left_inj] using heq
  have hra : ‖cuts.contact a - v‖ = cuts.radius a.vertex := by
    rw [← dist_eq_norm]
    exact cuts.contact_mem_sphere a
  have hrb : ‖cuts.contact b - v‖ = cuts.radius a.vertex := by
    rw [← dist_eq_norm]
    change dist (cuts.contact b) (D.vertex a.vertex) = cuts.radius a.vertex
    rw [hv]
    exact cuts.contact_mem_sphere b
  have hnorm := congrArg norm hmul
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hs.1, Real.norm_of_nonneg ht.1, hra, hrb] at hnorm
  obtain rfl : s = t := mul_right_cancel₀ (cuts.radius_pos _ hva).ne' hnorm
  have hcontacts := congrArg (· + v) ((smul_right_inj hsne).mp hmul)
  exact hne (cuts.contact_injective h (by simpa only [sub_add_cancel] using hcontacts))

open RotationSystem in
private theorem DiskCuts.contact_of_trimmed_mem_disk {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) {e : Fin G.edges.length} {v : ℕ}
    (hv : v ∈ G.vertices) {z : ℂ} (hz : z ∈ cuts.trimmed e)
    (hdisk : z ∈ Metric.closedBall (D.vertex v) (cuts.radius v)) :
    ∃ d : G.Dart, d.1 = e ∧ d.vertex = v ∧ cuts.contact d = z := by
  have sameDisk (d : G.Dart) (he : cuts.contact d = z) : d.vertex = v := by
    by_contra hne
    have hc := Metric.sphere_subset_closedBall (cuts.contact_mem_sphere d)
    exact Set.disjoint_left.mp (cuts.disks_disjoint _ (vertex_mem hG d) v hv hne)
      hc (he.symm ▸ hdisk)
  obtain ⟨t, ht, rfl⟩ := hz
  rcases ht.1.eq_or_lt with hstart | hstart
  · subst t
    exact ⟨(e, false), rfl, sameDisk (e, false) rfl, rfl⟩
  rcases ht.2.eq_or_lt with hfinish | hfinish
  · subst t
    exact ⟨(e, true), rfl, sameDisk (e, true) rfl, rfl⟩
  exact (cuts.outside e t ⟨hstart, hfinish⟩ v hv hdisk).elim

private theorem DiskCuts.trimmed_disjoint_inner_disk {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (e : Fin G.edges.length)
    (v : ℕ) (hv : v ∈ G.vertices) :
    Disjoint (cuts.trimmed e) (Metric.closedBall (D.vertex v) (cuts.radius v / 2)) := by
  apply Set.disjoint_left.mpr
  intro z hz hd
  have hdist := Metric.mem_closedBall.mp hd
  have hpos := cuts.radius_pos v hv
  obtain ⟨d, _, he, rfl⟩ := cuts.contact_of_trimmed_mem_disk hG hv hz
    (Metric.mem_closedBall.mpr (by linarith))
  have hs := Metric.mem_sphere.mp (cuts.contact_mem_sphere d)
  rw [he] at hs
  linarith

open RotationSystem in
/-- A trimmed arc meets a radial segment only at that end of its own edge. -/
theorem DiskCuts.eq_contact_of_mem_trimmed_radialSegment {D : ContinuousDrawing G}
    (cuts : D.DiskCuts) (h : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {e : Fin G.edges.length} {d : G.Dart} {z : ℂ}
    (hz : z ∈ cuts.trimmed e) (hr : z ∈ cuts.radialSegment d) :
    d.1 = e ∧ z = cuts.contact d := by
  have hd := vertex_mem hG d
  obtain ⟨k, hk, _, rfl⟩ :=
    cuts.contact_of_trimmed_mem_disk hG hd hz (cuts.radialSegment_subset_disk d hd hr)
  have he : k = d := by
    by_contra hne
    have hkseg : cuts.contact k ∈ cuts.radialSegment k := right_mem_segment ℝ _ _
    have hvertex := (cuts.eq_vertex_of_mem_radialSegments h hG hne hkseg hr).2
    exact cuts.contact_ne_vertex k (vertex_mem hG k) hvertex
  exact ⟨he ▸ hk, congrArg cuts.contact he⟩

/-- A radial segment is compact. -/
theorem DiskCuts.isCompact_radialSegment {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    (d : G.Dart) : IsCompact (cuts.radialSegment d) := by
  unfold radialSegment
  rw [segment_eq_image_lineMap]
  exact isCompact_Icc.image AffineMap.lineMap_continuous

/-- The set obtained by retaining each closed trimmed arc, replacing its two end
portions by radial segments, and including all declared vertices. -/
@[expose] noncomputable def DiskCuts.support {D : ContinuousDrawing G} (cuts : D.DiskCuts) :
    Set ℂ :=
  (D.vertex '' {v | v ∈ G.vertices} ∪ ⋃ e, cuts.trimmed e) ∪ ⋃ d, cuts.radialSegment d

open RotationSystem in
/-- A set avoided by the original support and by the vertex disks is also
avoided by the support with radial ends. -/
theorem DiskCuts.support_disjoint {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) {K : Set ℂ}
    (hK : Disjoint D.support K)
    (hdisks : ∀ v ∈ G.vertices, Disjoint (Metric.closedBall (D.vertex v) (cuts.radius v)) K) :
    Disjoint cuts.support K := by
  apply Set.disjoint_left.mpr
  rintro z ((hv | he) | hd) hz
  · exact Set.disjoint_left.mp hK (Or.inl hv) hz
  · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.mp he
    exact Set.disjoint_left.mp hK (Or.inr (mem_iUnion.mpr ⟨e, t,
      ⟨(cuts.start_mem e).1.le.trans ht.1, ht.2.trans (cuts.finish_mem e).2.le⟩, rfl⟩)) hz
  · obtain ⟨d, hmem⟩ := mem_iUnion.mp hd
    exact Set.disjoint_left.mp (hdisks _ (vertex_mem hG d))
      (cuts.radialSegment_subset_disk d (vertex_mem hG d) hmem) hz

/-- The support after the disk cuts is compact, including the finitely many
declared vertex points and all retained arcs and radial segments. -/
theorem DiskCuts.isCompact_support {D : ContinuousDrawing G} (cuts : D.DiskCuts) :
    IsCompact cuts.support :=
  (((G.vertices.finite_toSet.image D.vertex).isCompact).union
    (isCompact_iUnion cuts.isCompact_trimmed)).union (isCompact_iUnion cuts.isCompact_radialSegment)

open RotationSystem in
/-- Choose disjoint disk cuts so that each disk and the original end arcs it
replaces stay in that vertex's prescribed open neighborhood. -/
theorem IsEmbedding.exists_diskCuts_within_vertex_neighborhoods {D : ContinuousDrawing G}
    (h : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (U : ℕ → Set ℂ) (hU : ∀ v, IsOpen (U v)) (hV : ∀ v ∈ G.vertices, D.vertex v ∈ U v) :
    ∃ cuts : D.DiskCuts,
      (∀ v ∈ G.vertices, Metric.closedBall (D.vertex v) (cuts.radius v) ⊆ U v) ∧
      (∀ e t, t ∈ Icc 0 (cuts.start e) → (D.route e).extend t ∈ U (G.edgeEndpoint e false)) ∧
      ∀ e t, t ∈ Icc (cuts.finish e) 1 → (D.route e).extend t ∈ U (G.edgeEndpoint e true) := by
  have near_ends (e : Fin G.edges.length) :
      ∃ δ ∈ Ioc (0 : ℝ) (1 / 3),
        (∀ t ∈ Icc 0 δ, (D.route e).extend t ∈ U (G.edgeEndpoint e false)) ∧
        (∀ t ∈ Icc (1 - δ) 1, (D.route e).extend t ∈ U (G.edgeEndpoint e true)) := by
    let p := (D.route e).extend
    have hp : Continuous p := (D.route e).continuous_extend
    have hp0 : p 0 ∈ U (G.edgeEndpoint e false) := by
      change (D.route e).extend 0 ∈ U (G.edgeEndpoint e false)
      rw [Path.extend_zero]
      exact hV _ (vertex_mem hG (e, false))
    have hp1 : p 1 ∈ U (G.edgeEndpoint e true) := by
      change (D.route e).extend 1 ∈ U (G.edgeEndpoint e true)
      rw [Path.extend_one]
      exact hV _ (vertex_mem hG (e, true))
    obtain ⟨a, ha, hnear0⟩ := Metric.isOpen_iff.mp ((hU _).preimage hp) 0 hp0
    obtain ⟨b, hb, hnear1⟩ := Metric.isOpen_iff.mp ((hU _).preimage hp) 1 hp1
    let δ := min (min a b / 2) (1 / 3)
    have hab : 0 < min a b := lt_min ha hb
    have hδa : δ < a := (min_le_left _ _).trans_lt
      ((half_lt_self hab).trans_le (min_le_left _ _))
    have hδb : δ < b := (min_le_left _ _).trans_lt
      ((half_lt_self hab).trans_le (min_le_right _ _))
    refine ⟨δ, ⟨lt_min (half_pos hab) (by norm_num), min_le_right _ _⟩, ?_, ?_⟩
    · intro t ht
      apply hnear0
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact ht.2.trans_lt hδa
    · intro t ht
      apply hnear1
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2)]
      have hlt := ht.1.trans_lt' (sub_lt_sub_left hδb 1)
      linarith
  choose δ hδ hbegin hend using near_ends
  obtain ⟨cuts, htimes, hclear⟩ := h.exists_diskCuts_within hG δ hδ (fun v => (U v)ᶜ)
    (fun v => (hU v).isClosed_compl) (fun v hv hn => hn (hV v hv))
  refine ⟨cuts, ?_, ?_, ?_⟩
  · intro v hv z hz
    by_contra hn
    exact Set.disjoint_left.mp (hclear v hv) hz hn
  · exact fun e t ht => hbegin e t ⟨ht.1, ht.2.trans (htimes e).1.le⟩
  · exact fun e t ht => hend e t ⟨(htimes e).2.le.trans ht.1, ht.2⟩

open RotationSystem in
/-- The disk cuts can be confined to any open neighborhood of the declared
vertex points. The cut drawing and original embedding have identical support
outside that neighborhood. -/
theorem IsEmbedding.exists_diskCuts_preserving_support_outside {D : ContinuousDrawing G}
    (h : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {U : Set ℂ} (hU : IsOpen U) (hV : ∀ v ∈ G.vertices, D.vertex v ∈ U) :
    ∃ cuts : D.DiskCuts, cuts.support \ U = D.support \ U := by
  obtain ⟨cuts, hclear, hbegin, hend⟩ :=
    h.exists_diskCuts_within_vertex_neighborhoods hG (fun _ => U) (fun _ => hU) hV
  refine ⟨cuts, Set.ext fun w => ⟨?_, ?_⟩⟩
  · rintro ⟨hw, hnU⟩
    refine ⟨?_, hnU⟩
    rcases hw with (hv | hm) | hr
    · exact Or.inl hv
    · obtain ⟨e, ht⟩ := mem_iUnion.mp hm
      obtain ⟨t, ht, rfl⟩ := ht
      have htime := cuts.trimmedTimes_subset e ht
      exact Or.inr (mem_iUnion.mpr ⟨e, ⟨t, ⟨htime.1.le, htime.2.le⟩, rfl⟩⟩)
    · obtain ⟨d, hd⟩ := mem_iUnion.mp hr
      have hv := vertex_mem hG d
      exact (hnU (hclear d.vertex hv (cuts.radialSegment_subset_disk d hv hd))).elim
  · rintro ⟨hw, hnU⟩
    refine ⟨?_, hnU⟩
    rcases hw with hv | hRoutes
    · exact Or.inl (Or.inl hv)
    · obtain ⟨e, he⟩ := mem_iUnion.mp hRoutes
      have hWitness : ∃ t : ℝ, t ∈ Icc 0 1 ∧ (D.route e).extend t = w := he
      obtain ⟨t, ht, hpoint⟩ := hWitness
      have hnotU : (D.route e).extend t ∉ U := by rwa [hpoint]
      have hstart : cuts.start e ≤ t := by
        by_contra! hs
        exact hnotU (hbegin e t ⟨ht.1, hs.le⟩)
      have hfinish : t ≤ cuts.finish e := by
        by_contra! hf
        exact hnotU (hend e t ⟨hf.le, ht.2⟩)
      exact Or.inl (Or.inr (mem_iUnion.mpr ⟨e, ⟨t, ⟨hstart, hfinish⟩, hpoint⟩⟩))

/-- Distance along a radial segment is the nonnegative segment parameter times
the disk radius. -/
theorem DiskCuts.dist_on_radial {D : ContinuousDrawing G} (cuts : D.DiskCuts) (d : G.Dart)
    {t : ℝ} (ht : 0 ≤ t) :
    dist (AffineMap.lineMap (D.vertex d.vertex) (cuts.contact d) t) (D.vertex d.vertex) =
      t * cuts.radius d.vertex := by
  rw [AffineMap.lineMap_apply_module', dist_eq_norm, add_sub_cancel_right, norm_smul,
    Real.norm_of_nonneg ht, ← dist_eq_norm]
  exact congrArg (t * ·) (Metric.mem_sphere.mp (cuts.contact_mem_sphere d))

open RotationSystem in
/-- In a closed vertex disk, the cut support consists of the vertex and its
incident radial segments. The retained middle arcs meet it at their contacts. -/
theorem DiskCuts.mem_support_iff_in_disk {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {v : ℕ} (hv : v ∈ G.vertices) {z : ℂ}
    (hz : z ∈ Metric.closedBall (D.vertex v) (cuts.radius v)) :
    z ∈ cuts.support ↔ z = D.vertex v ∨ ∃ d : G.Dart, d.vertex = v ∧ z ∈ cuts.radialSegment d := by
  have hp := cuts.radius_pos v hv
  have in_same_disk {w : ℕ} (hw : w ∈ G.vertices)
      (hzw : z ∈ Metric.closedBall (D.vertex w) (cuts.radius w)) : w = v := by
    by_contra hne
    exact Set.disjoint_left.mp (cuts.disks_disjoint w hw v hv hne) hzw hz
  refine ⟨?_, ?_⟩
  · rintro ((hvertex | htrimmed) | hradial)
    · obtain ⟨w, hw, rfl⟩ := hvertex
      have he := in_same_disk hw (Metric.mem_closedBall_self (cuts.radius_pos w hw).le)
      exact Or.inl (congrArg D.vertex he)
    · obtain ⟨e, he⟩ := mem_iUnion.mp htrimmed
      obtain ⟨d, _, hd, rfl⟩ := cuts.contact_of_trimmed_mem_disk hG hv he hz
      exact Or.inr ⟨d, hd, right_mem_segment ℝ _ _⟩
    · obtain ⟨d, hd⟩ := mem_iUnion.mp hradial
      exact Or.inr ⟨d, in_same_disk (vertex_mem hG d)
        (cuts.radialSegment_subset_disk d (vertex_mem hG d) hd), hd⟩
  · rintro (rfl | ⟨d, _, hd⟩)
    · exact Or.inl (Or.inl ⟨v, hv, rfl⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨d, hd⟩)

open RotationSystem in
/-- Follow the last contact of a complement access path radially into the cut
disk. The ray stays in the same cut-complement component as the path's target. -/
theorem DiskCuts.exists_last_contact_with_access_ray {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    (hG : ∀ w ∈ G.incidenceVertices, w ∈ G.vertices)
    {v : ℕ} (hv : v ∈ G.vertices) {x : ℂ} (p : Path (D.vertex v) x)
    (hp : ∀ t : unitInterval, t ≠ 0 → p t ∉ D.support)
    (hx : cuts.radius v < dist x (D.vertex v))
    (hclear : ∀ w ∈ G.vertices, w ≠ v →
      Disjoint (range p) (Metric.closedBall (D.vertex w) (cuts.radius w))) :
    ∃ t : unitInterval, p t ∈ Metric.sphere (D.vertex v) (cuts.radius v) ∧
      (∀ u : unitInterval, t < u → cuts.radius v < dist (p u) (D.vertex v)) ∧
      ∀ s ∈ Ioc (0 : ℝ) 1,
        JoinedIn cuts.supportᶜ x (AffineMap.lineMap (D.vertex v) (p t) s) := by
  let f (t : ℝ) := dist (p.extend t) (D.vertex v)
  have hf : Continuous f := p.continuous_extend.dist continuous_const
  have hr := cuts.radius_pos v hv
  have hf₀ : f 0 = 0 := by simp [f]
  have hf₁ : f 1 = dist x (D.vertex v) := by simp [f]
  obtain ⟨t, ht, he, hafter⟩ := exists_last_level_before hf zero_le_one
    (hf₀.symm ▸ hr.le) (hf₁.symm ▸ hx)
  let u : unitInterval := ⟨t, ht.1, ht.2.le⟩
  have hu : dist (p u) (D.vertex v) = cuts.radius v := by
    change dist (p.extend (u : ℝ)) (D.vertex v) = cuts.radius v at he
    rwa [p.extend_apply u.property] at he
  have hu₀ : u ≠ 0 := by
    intro h
    rw [h, p.source, dist_self] at hu
    exact hr.ne' hu.symm
  have htail (w : unitInterval) (hw : u < w) : cuts.radius v < dist (p w) (D.vertex v) := by
    simpa only [f, p.extend_apply w.property] using hafter (w : ℝ) ⟨hw, w.property.2⟩
  have hcontact (d : G.Dart) : cuts.contact d ∈ D.support := by
    obtain ⟨e, side⟩ := d
    apply Or.inr
    apply mem_iUnion.mpr
    refine ⟨e, ?_⟩
    cases side
    · exact ⟨cuts.start e, Ioo_subset_Icc_self
        ⟨(cuts.start_mem e).1, (cuts.start_mem e).2.trans (by norm_num)⟩, rfl⟩
    · exact ⟨cuts.finish e, Ioo_subset_Icc_self
        ⟨(by norm_num : (0 : ℝ) < 2 / 3).trans (cuts.finish_mem e).1, (cuts.finish_mem e).2⟩, rfl⟩
  have hray (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) :
      AffineMap.lineMap (D.vertex v) (p u) s ∉ cuts.support := by
    let z := AffineMap.lineMap (D.vertex v) (p u) s
    have hdist : dist z (D.vertex v) = s * cuts.radius v := by
      dsimp only [z]
      rw [dist_lineMap_left, Real.norm_of_nonneg hs.1.le, dist_comm, hu]
    have hz : z ∈ Metric.closedBall (D.vertex v) (cuts.radius v) :=
      Metric.mem_closedBall.mpr (hdist.trans_le (mul_le_of_le_one_left hr.le hs.2))
    have hzne : z ≠ D.vertex v := by
      intro he
      rw [he, dist_self] at hdist
      exact (mul_pos hs.1 hr).ne' hdist.symm
    intro hm
    rcases (cuts.mem_support_iff_in_disk hG hv hz).mp hm with he | ⟨d, hd, hseg⟩
    · exact hzne he
    · have ha : (z - D.vertex v).arg = (p u - D.vertex v).arg := by
        dsimp only [z]
        rw [AffineMap.lineMap_apply_module', add_sub_cancel_right,
          Complex.real_smul, Complex.arg_ofReal_mul hs.1]
      have hb := arg_sub_eq_of_mem_segment_left hseg (by simpa only [hd] using hzne)
      rw [hd, ha] at hb
      have hc : ‖p u - D.vertex v‖ = ‖cuts.contact d - D.vertex v‖ := by
        rw [← dist_eq_norm, ← dist_eq_norm, hu, ← hd]
        exact (Metric.mem_sphere.mp (cuts.contact_mem_sphere d)).symm
      have he : p u = cuts.contact d :=
        sub_left_inj.mp (Complex.ext_norm_arg hc hb)
      exact hp u hu₀ (by rw [he]; exact hcontact d)
  have hcutTail (w : unitInterval) (hw : u ≤ w) : p w ∉ cuts.support := by
    rcases hw.eq_or_lt with rfl | hw
    · simpa only [AffineMap.lineMap_apply_one] using hray 1 ⟨zero_lt_one, le_rfl⟩
    have hw₀ : w ≠ 0 := fun h => (h ▸ hw).not_ge u.property.1
    rintro ((hvertex | htrimmed) | hradial)
    · exact hp w hw₀ (Or.inl hvertex)
    · obtain ⟨e, k, hk, he⟩ := mem_iUnion.mp htrimmed
      exact hp w hw₀ (Or.inr (mem_iUnion.mpr
        ⟨e, k, Ioo_subset_Icc_self (cuts.trimmedTimes_subset e hk), he⟩))
    · obtain ⟨d, hd⟩ := mem_iUnion.mp hradial
      have hdecl := vertex_mem hG d
      have hball := cuts.radialSegment_subset_disk d hdecl hd
      by_cases hdv : d.vertex = v
      · rw [hdv] at hball
        exact (htail w hw).not_ge (Metric.mem_closedBall.mp hball)
      · exact Set.disjoint_left.mp (hclear _ hdecl hdv) (mem_range_self w) hball
  have hj : JoinedIn cuts.supportᶜ (p u) x := by
    refine ⟨(p.subpath u 1).cast rfl p.target.symm, fun w => ?_⟩
    change p (Icc.convexComb u 1 w) ∉ cuts.support
    exact hcutTail _ (Icc.le_convexComb u.property.2 _)
  refine ⟨u, Metric.mem_sphere.mpr hu, htail, fun s hs => hj.symm.trans ?_⟩
  let A := (AffineMap.lineMap (D.vertex v) (p u)) '' Ioc (0 : ℝ) 1
  have hA : IsPathConnected A :=
    ((convex_Ioc (0 : ℝ) 1).isPathConnected ⟨1, zero_lt_one, le_rfl⟩).image
      AffineMap.lineMap_continuous
  exact (hA.joinedIn _ ⟨1, ⟨zero_lt_one, le_rfl⟩, AffineMap.lineMap_apply_one _ _⟩ _
    ⟨s, hs, rfl⟩).mono (by rintro _ ⟨a, ha, rfl⟩; exact hray a ha)

/-- Sample the trimmed arcs on one sufficiently fine mesh. Their endpoints are the
prescribed contacts, their supports are disjoint, and each support avoids the half-radius
vertex disks and the radial segments belonging to other edges. Each route stays in its prescribed
open neighborhood of the trimmed arc. -/
theorem DiskCuts.exists_polygonal_middle_routes {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    (h : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {W : Fin G.edges.length → Set ℂ} (hW : ∀ e, IsOpen (W e))
    (hsub : ∀ e, cuts.trimmed e ⊆ W e) :
    ∃ p : Fin G.edges.length → Route,
      (∀ e, (p e).start = cuts.contact (e, false) ∧ (p e).finish = cuts.contact (e, true)) ∧
      (Pairwise fun e f => Disjoint (p e).support (p f).support) ∧
      (∀ e v, v ∈ G.vertices →
        Disjoint (p e).support (Metric.closedBall (D.vertex v) (cuts.radius v / 2))) ∧
      (∀ e (d : G.Dart), d.1 ≠ e → Disjoint (p e).support (cuts.radialSegment d)) ∧
      ∀ e, (p e).support ⊆ W e := by
  let γ (e : Fin G.edges.length) : ℝ → ℂ := (cuts.trimmedPath e).extend
  have hγ (e : Fin G.edges.length) : ContinuousOn (γ e) (Icc 0 1) :=
    (cuts.trimmedPath e).continuous_extend.continuousOn
  have himage (e : Fin G.edges.length) : γ e '' Icc 0 1 = cuts.trimmed e :=
    ((cuts.trimmedPath e).image_extend_of_subset Subset.rfl).trans (cuts.range_trimmedPath e)
  have hsep := Route.eventually_pairwise_disjoint_sampled γ hγ
    (by simpa only [himage] using cuts.trimmed_disjoint h)
  have avoid (e : Fin G.edges.length) {K : Set ℂ} (hK : IsClosed K)
      (hd : Disjoint (cuts.trimmed e) K) :
      ∀ᶠ m : ℕ in atTop, Disjoint (Route.sampled (γ e) m).support K := by
    obtain ⟨ε, hε, hdisjoint⟩ := hd.exists_thickenings (cuts.isCompact_trimmed e) hK
    refine (Route.eventually_sampled_support_subset (γ e) (hγ e) hε).mono fun _ hsub => ?_
    exact hdisjoint.mono (himage e ▸ hsub) (Metric.self_subset_thickening hε K)
  have hdisks : ∀ᶠ m : ℕ in atTop, ∀ e (v : G.vertices.toFinset),
      Disjoint (Route.sampled (γ e) m).support
        (Metric.closedBall (D.vertex v) (cuts.radius v / 2)) :=
    Filter.eventually_all.mpr fun e => Filter.eventually_all.mpr fun v =>
      avoid e Metric.isClosed_closedBall
        (cuts.trimmed_disjoint_inner_disk hG e v (List.mem_toFinset.mp v.property))
  have hsegments : ∀ᶠ m : ℕ in atTop, ∀ e (d : G.Dart), d.1 ≠ e →
      Disjoint (Route.sampled (γ e) m).support (cuts.radialSegment d) := by
    refine Filter.eventually_all.mpr fun e => Filter.eventually_all.mpr fun d => ?_
    by_cases hd : d.1 ≠ e
    · have hdisj : Disjoint (cuts.trimmed e) (cuts.radialSegment d) :=
        Set.disjoint_left.mpr fun _ hz hr =>
          hd (cuts.eq_contact_of_mem_trimmed_radialSegment h hG hz hr).1
      exact (avoid e (cuts.isCompact_radialSegment d).isClosed hdisj).mono
        fun _ hdisj _ => hdisj
    · exact Filter.Eventually.of_forall fun _ he => (hd he).elim
  have hneighborhood : ∀ᶠ m : ℕ in atTop, ∀ e, (Route.sampled (γ e) m).support ⊆ W e :=
    Filter.eventually_all.mpr fun e => (avoid e (hW e).isClosed_compl
      (disjoint_compl_right_iff_subset.mpr (hsub e))).mono fun _ hd =>
        disjoint_compl_right_iff_subset.mp hd
  obtain ⟨m, hm, hv, hs, hneighborhood⟩ :=
    (hsep.and (hdisks.and (hsegments.and hneighborhood))).exists
  refine ⟨fun e => Route.sampled (γ e) m, ?_, hm, fun e v hmem =>
    hv e ⟨v, List.mem_toFinset.mpr hmem⟩, hs, hneighborhood⟩
  intro e
  exact ⟨(Route.sampled_start _ _).trans (cuts.trimmedPath e).extend_zero,
    (Route.sampled_finish _ _).trans (cuts.trimmedPath e).extend_one⟩

end ContinuousDrawing
end Cslib.Complexity.Graph
