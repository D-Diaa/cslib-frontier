/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing
public import Mathlib.Topology.Homotopy.Contractible
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.ComplementTransport
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Certificate
import CslibFrontier.Foundations.Geometry.ArcComplement
import CslibFrontier.Foundations.Geometry.ComplementLogarithm
import CslibFrontier.Foundations.Topology.PathConnected
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex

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

private theorem IsEmbedding.exists_vertex_stars_avoiding (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {K : Set ℂ} (hK : IsClosed K) (hKvertex : ∀ v ∈ G.vertices, D.vertex v ∉ K) :
    ∃ radius : ℕ → ℝ, (∀ v ∈ G.vertices, 0 < radius v) ∧
      (∀ v ∈ G.vertices, ∀ w ∈ G.vertices, v ≠ w →
        Disjoint (closedBall (D.vertex v) (radius v)) (closedBall (D.vertex w) (radius w))) ∧
      (∀ v ∈ G.vertices, Disjoint (closedBall (D.vertex v) (radius v)) K) ∧
      ∀ v ∈ G.vertices, ∃ A : Set ℂ, IsCompact A ∧ ContractibleSpace ↥A ∧
        A ⊆ D.support ∧ D.support ∩ closedBall (D.vertex v) (radius v) ⊆ A := by
  obtain ⟨radius, hpos, hdisj, hclear, hlocal⟩ :=
    h.exists_vertex_disks_avoiding_other_arcs hG hK hKvertex
  refine ⟨radius, hpos, hdisj, hclear, fun v hv => ?_⟩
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

/-- Disjoint vertex disks in the original drawing have their local support
covered by compact contractible stars within the drawing. -/
theorem IsEmbedding.exists_vertex_stars (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) :
    ∃ radius : ℕ → ℝ, (∀ v ∈ G.vertices, 0 < radius v) ∧
      (∀ v ∈ G.vertices, ∀ w ∈ G.vertices, v ≠ w →
        Disjoint (closedBall (D.vertex v) (radius v)) (closedBall (D.vertex w) (radius w))) ∧
      ∀ v ∈ G.vertices, ∃ A : Set ℂ, IsCompact A ∧ ContractibleSpace ↥A ∧
        A ⊆ D.support ∧ D.support ∩ closedBall (D.vertex v) (radius v) ⊆ A := by
  obtain ⟨radius, hpos, hdisj, _, hstar⟩ :=
    h.exists_vertex_stars_avoiding hG isClosed_empty (fun _ _ => notMem_empty _)
  exact ⟨radius, hpos, hdisj, hstar⟩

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

private theorem exists_componentEquiv_of_shared_points {A B S : Set ℂ} (hA : IsClosed A)
    (hB : IsClosed B) (hsA : S ⊆ Aᶜ) (hsB : S ⊆ Bᶜ)
    (hcoverA : ∀ x ∉ A, ∃ y ∈ S, JoinedIn Aᶜ x y)
    (hcoverB : ∀ x ∉ B, ∃ y ∈ S, JoinedIn Bᶜ x y)
    (hjoin : ∀ x ∈ S, ∀ y ∈ S, JoinedIn Aᶜ x y ↔ JoinedIn Bᶜ x y) :
    ∃ E : {C : Set ℂ | ∃ z ∉ A, connectedComponentIn Aᶜ z = C} ≃
        {C : Set ℂ | ∃ z ∉ B, connectedComponentIn Bᶜ z = C},
      (∀ C, ∃ z ∈ S, connectedComponentIn Aᶜ z = C.val ∧
        connectedComponentIn Bᶜ z = (E C).val) ∧
      ∀ C, ∀ z ∈ S, z ∈ C.val ↔ z ∈ (E C).val := by
  let CA := {C : Set ℂ | ∃ z ∉ A, connectedComponentIn Aᶜ z = C}
  let CB := {C : Set ℂ | ∃ z ∉ B, connectedComponentIn Bᶜ z = C}
  have hp (c : CA) : ∃ z ∈ S, connectedComponentIn Aᶜ z = c.val := by
    obtain ⟨x, hx, he⟩ := c.property
    obtain ⟨z, hz, hj⟩ := hcoverA x hx
    exact ⟨z, hz, hj.connectedComponentIn_eq.symm.trans he⟩
  choose p hpS hpA using hp
  let f (c : CA) : CB := ⟨_, p c, hsB (hpS c), rfl⟩
  have heqA (x y : ℂ) (hx : x ∈ S) (hy : y ∈ S) :=
    hA.isOpen_compl.joinedIn_iff_connectedComponentIn_eq (hsA hx) (hsA hy)
  have heqB (x y : ℂ) (hx : x ∈ S) (hy : y ∈ S) :=
    hB.isOpen_compl.joinedIn_iff_connectedComponentIn_eq (hsB hx) (hsB hy)
  have hinj : Function.Injective f := by
    intro a b he
    have hBj := (heqB (p a) (p b) (hpS a) (hpS b)).mpr (congrArg Subtype.val he)
    have hAj := (hjoin (p a) (hpS a) (p b) (hpS b)).mpr hBj
    exact Subtype.ext ((hpA a).symm.trans (hAj.connectedComponentIn_eq.trans (hpA b)))
  have hsurj : Function.Surjective f := by
    intro b
    obtain ⟨x, hx, he⟩ := b.property
    obtain ⟨y, hy, hj⟩ := hcoverB x hx
    let a : CA := ⟨_, y, hsA hy, rfl⟩
    have hAj := (heqA (p a) y (hpS a) hy).mpr (hpA a)
    have hBj := (hjoin (p a) (hpS a) y hy).mp hAj
    exact ⟨a, Subtype.ext (hBj.connectedComponentIn_eq.trans
      (hj.connectedComponentIn_eq.symm.trans he))⟩
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun c => ⟨p c, hpS c, hpA c, rfl⟩, ?_⟩
  intro c z hz
  change z ∈ c.val ↔ z ∈ (f c).val
  constructor
  · intro hm
    have hEq : connectedComponentIn Aᶜ (p c) = connectedComponentIn Aᶜ z :=
      connectedComponentIn_eq ((hpA c).symm ▸ hm)
    have hAj := (heqA (p c) z (hpS c) hz).mpr hEq
    have hBj := (hjoin (p c) (hpS c) z hz).mp hAj
    change z ∈ connectedComponentIn Bᶜ (p c)
    exact hBj.connectedComponentIn_eq.symm ▸ mem_connectedComponentIn (hsB hz)
  · intro hm
    have hEq : connectedComponentIn Bᶜ (p c) = connectedComponentIn Bᶜ z :=
      connectedComponentIn_eq hm
    have hBj := (heqB (p c) z (hpS c) hz).mpr hEq
    have hAj := (hjoin (p c) (hpS c) z hz).mpr hBj
    exact (hAj.connectedComponentIn_eq.symm.trans (hpA c)) ▸ mem_connectedComponentIn (hsA hz)

/-- Radial cuts can be chosen so that the original and cut supports and
the frontiers of matched complementary components agree on an open
neighborhood of a prescribed closed set missing the vertices. -/
theorem IsEmbedding.exists_diskCuts_preserving_frontiers (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {K : Set ℂ} (hK : IsClosed K) (hKvertex : ∀ v ∈ G.vertices, D.vertex v ∉ K) :
    ∃ (cuts : D.DiskCuts)
      (e : {C : Set ℂ | ∃ z ∉ D.support, connectedComponentIn D.supportᶜ z = C} ≃
        {C : Set ℂ | ∃ z ∉ cuts.support, connectedComponentIn cuts.supportᶜ z = C})
      (W : Set ℂ),
      IsOpen W ∧ K ⊆ W ∧ D.support ∩ W = cuts.support ∩ W ∧
      (∀ C, C.val ∩ W = (e C).val ∩ W) ∧
      (∀ C, frontier C.val ∩ W = frontier (e C).val ∩ W) ∧
      ∀ C, ∃ z ∉ D.support, z ∉ cuts.support ∧
        connectedComponentIn D.supportᶜ z = C.val ∧
        connectedComponentIn cuts.supportᶜ z = (e C).val := by
  obtain ⟨radius, hpos, hdisj, hclear, hstar⟩ := h.exists_vertex_stars_avoiding hG hK hKvertex
  let U (v : ℕ) := ball (D.vertex v) (radius v)
  obtain ⟨cuts, F, E, h0, h1, hloc⟩ := h.exists_diskCuts_with_local_supportHomotopy hG U
    (fun _ => isOpen_ball) (fun _ => convex_ball _ _) (fun v hv => mem_ball_self (hpos v hv))
  let exterior (z : ℂ) := ∀ v ∈ G.vertices, z ∉ U v
  have houtside {z : ℂ} (hz : exterior z) {s : unitInterval} {w : ↥D.support}
      (he : F (s, w) = z) : w.val = z := by
    rcases hloc s w with hf | ⟨v, hv, _, hw⟩
    · exact hf.symm.trans he
    · exact (hz v hv (he ▸ hw)).elim
  have hshared {z : ℂ} (hz : exterior z) : z ∈ D.support ↔ z ∈ cuts.support := by
    constructor
    · intro hm
      let w : ↥D.support := ⟨z, hm⟩
      have he : F (1, w) = z := by
        rcases hloc 1 w with hf | ⟨v, hv, hw, _⟩
        · exact hf
        · exact (hz v hv hw).elim
      exact ((h1 w).symm.trans he) ▸ (E w).property
    · intro hm
      let w := E.symm ⟨z, hm⟩
      have he : F (1, w) = z :=
        (h1 w).trans (congrArg Subtype.val (E.apply_symm_apply ⟨z, hm⟩))
      exact (houtside hz he) ▸ w.property
  have hcutStar (v : ℕ) (hv : v ∈ G.vertices) :
      ∃ B : Set ℂ, IsCompact B ∧ IsPathConnected Bᶜ ∧ B ⊆ cuts.support ∧
        cuts.support ∩ closedBall (D.vertex v) (radius v) ⊆ B := by
    obtain ⟨A, hA, hcontract, hs, hcover⟩ := hstar v hv
    let f (a : ↥A) : ℂ := (E ⟨a.val, hs a.property⟩).val
    have hf : Continuous f :=
      continuous_subtypeVal.comp (E.continuous.comp (continuous_subtypeVal.subtype_mk _))
    have hinj : Function.Injective f := by
      intro a b hab
      have heq : (⟨a.val, hs a.property⟩ : ↥D.support) = ⟨b.val, hs b.property⟩ :=
        E.injective (Subtype.ext hab)
      exact Subtype.ext (congrArg (fun z : ↥D.support => z.val) heq)
    have : CompactSpace ↥A := isCompact_iff_compactSpace.mp hA
    have : ContractibleSpace ↥(range f) :=
      (hf.isClosedEmbedding hinj).isEmbedding.toHomeomorph.symm.contractibleSpace
    have hcompact := isCompact_range hf
    refine ⟨range f, hcompact, isPathConnected_compl_of_compact_contractible hcompact, ?_, ?_⟩
    · rintro _ ⟨a, rfl⟩
      exact (E ⟨a.val, hs a.property⟩).property
    · rintro z ⟨hz, hzv⟩
      let w := E.symm ⟨z, hz⟩
      have he : F (1, w) = z :=
        (h1 w).trans (congrArg Subtype.val (E.apply_symm_apply ⟨z, hz⟩))
      have hwv : w.val ∈ closedBall (D.vertex v) (radius v) := by
        rcases hloc 1 w with hf' | ⟨u, hu, hw, hnew⟩
        · exact (he.symm.trans hf') ▸ hzv
        · by_cases huv : u = v
          · subst u
            exact ball_subset_closedBall hw
          · exact (Set.disjoint_left.mp (hdisj u hu v hv huv)
              (ball_subset_closedBall (he ▸ hnew)) hzv).elim
      let a : ↥A := ⟨w.val, hcover ⟨w.property, hwv⟩⟩
      exact ⟨a, congrArg Subtype.val (E.apply_symm_apply ⟨z, hz⟩)⟩
  let V := {v // v ∈ G.vertices}
  have hpair : Pairwise fun v w : V =>
      Disjoint (closedBall (D.vertex v) (radius v)) (closedBall (D.vertex w) (radius w)) :=
    fun v w hne => hdisj v v.property w w.property (fun he => hne (Subtype.ext he))
  let S := {z | z ∉ D.support ∧ exterior z}
  have hsD : S ⊆ D.supportᶜ := fun z hz => hz.1
  have hsC : S ⊆ cuts.supportᶜ := fun z hz hm => hz.1 ((hshared hz.2).mpr hm)
  have hrepD (x : ℂ) (hx : x ∉ D.support) : ∃ y ∈ S, JoinedIn D.supportᶜ x y := by
    obtain ⟨y, hj, hy⟩ := exists_joinedIn_outside_disjoint_disks_of_local_covers
      D.isCompact_support.isClosed (fun v : V => D.vertex v) (fun v => radius v) hpair
      (fun v => by
        obtain ⟨A, hA, hcontract, hs, hcover⟩ := hstar v v.property
        exact ⟨A, hA, isPathConnected_compl_of_compact_contractible hA, hs, hcover⟩) hx
    exact ⟨y, ⟨hj.target_mem, fun v hv => hy ⟨v, hv⟩⟩, hj⟩
  have hrepC (x : ℂ) (hx : x ∉ cuts.support) : ∃ y ∈ S, JoinedIn cuts.supportᶜ x y := by
    obtain ⟨y, hj, hy⟩ := exists_joinedIn_outside_disjoint_disks_of_local_covers
      cuts.isCompact_support.isClosed (fun v : V => D.vertex v) (fun v => radius v) hpair
      (fun v => hcutStar v v.property) hx
    have hy' : exterior y := fun v hv => hy ⟨v, hv⟩
    exact ⟨y, ⟨fun hm => hj.target_mem ((hshared hy').mp hm), hy'⟩, hj⟩
  have hj (x : ℂ) (hx : x ∈ S) (y : ℂ) (hy : y ∈ S) :
      JoinedIn D.supportᶜ x y ↔ JoinedIn cuts.supportᶜ x y := by
    have hav {z : ℂ} (hz : z ∈ S) (p : unitInterval × ↥D.support) : F p ≠ z :=
      fun he => hz.1 ((houtside hz.2 he) ▸ p.2.property)
    exact joinedIn_compl_iff_of_homotopy_homeomorph
      D.isCompact_support cuts.isCompact_support E F h0 h1 (hav hx) (hav hy)
  obtain ⟨e, he, hmatch⟩ := exists_componentEquiv_of_shared_points
    D.isCompact_support.isClosed cuts.isCompact_support.isClosed hsD hsC hrepD hrepC hj
  have : Finite V := G.vertices.finite_toSet
  let W := (⋃ v : V, closedBall (D.vertex v) (radius v))ᶜ
  have hopenW : IsOpen W := (isClosed_iUnion_of_finite fun _ => isClosed_closedBall).isOpen_compl
  have hKW : K ⊆ W := fun z hz hm => by
    obtain ⟨v, hv⟩ := mem_iUnion.mp hm
    exact Set.disjoint_left.mp (hclear v v.property) hv hz
  have hWext {z : ℂ} (hz : z ∈ W) : exterior z :=
    fun v hv hball => hz (mem_iUnion.mpr ⟨⟨v, hv⟩, ball_subset_closedBall hball⟩)
  have hsupport : D.support ∩ W = cuts.support ∩ W := by
    ext z
    exact ⟨fun hz => ⟨(hshared (hWext hz.2)).mp hz.1, hz.2⟩,
      fun hz => ⟨(hshared (hWext hz.2)).mpr hz.1, hz.2⟩⟩
  have hcomponents (C : {C : Set ℂ | ∃ z ∉ D.support, connectedComponentIn D.supportᶜ z = C}) :
      C.val ∩ W = (e C).val ∩ W := by
    ext z
    by_cases hz : z ∈ W
    · simp only [mem_inter_iff, hz, and_true]
      by_cases hm : z ∈ D.support
      · have hC : C.val ⊆ D.supportᶜ := by
          obtain ⟨_, _, hc⟩ := C.property
          rw [← hc]
          exact connectedComponentIn_subset _ _
        have hC' : (e C).val ⊆ cuts.supportᶜ := by
          obtain ⟨_, _, hc⟩ := (e C).property
          rw [← hc]
          exact connectedComponentIn_subset _ _
        exact ⟨fun h => (hC h hm).elim, fun h => (hC' h ((hshared (hWext hz)).mp hm)).elim⟩
      · exact hmatch C z ⟨hm, hWext hz⟩
    · simp only [mem_inter_iff, hz, and_false]
  refine ⟨cuts, e, W, hopenW, hKW, hsupport, hcomponents, ?_, fun C => ?_⟩
  · intro C
    rw [← frontier_inter_open_inter (s := C.val) hopenW,
      ← frontier_inter_open_inter (s := (e C).val) hopenW, hcomponents C]
  · obtain ⟨z, hz, hD, hC⟩ := he C
    exact ⟨z, hsD hz, hsC hz, hD, hC⟩

/-- Some radial cuts match all original and cut complementary components
bijectively. Each matched pair contains a common point. The construction
chooses these points outside the neighborhoods where the support changes. -/
theorem IsEmbedding.exists_diskCuts_complementEquiv (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) :
    ∃ (cuts : D.DiskCuts)
      (e : {C : Set ℂ | ∃ z ∉ D.support, connectedComponentIn D.supportᶜ z = C} ≃
        {C : Set ℂ | ∃ z ∉ cuts.support, connectedComponentIn cuts.supportᶜ z = C}),
      ∀ C, ∃ z ∉ D.support, z ∉ cuts.support ∧
        connectedComponentIn D.supportᶜ z = C.val ∧
        connectedComponentIn cuts.supportᶜ z = (e C).val := by
  obtain ⟨cuts, e, _, _, _, _, _, _, hcommon⟩ :=
    h.exists_diskCuts_preserving_frontiers hG isClosed_empty (fun _ _ => notMem_empty _)
  exact ⟨cuts, e, hcommon⟩

end Cslib.Complexity.Graph.ContinuousDrawing
