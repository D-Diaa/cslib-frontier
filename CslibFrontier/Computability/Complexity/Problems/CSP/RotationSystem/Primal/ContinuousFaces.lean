/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.CSP.RotationSystem.Primal.GeneralFaces
public import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.VertexSectors
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.SectorChains
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Equality

/-!
# Scope-face walks in continuous embeddings

Geometric turns use only the contact rays of a continuous embedding and the
incident darts. The direction of every designated boundary is read from these
turns. Continuous and polygonal witnesses describe the same ordered instances.
In a connected witness, the designated corners of each scope give access to
one component of the complement, distinct from the components of other scopes.
-/

public section

namespace Cslib.Complexity.CSP

open Cslib.Logic.PL
open Metric Set

variable {Rel V : Type}

/-- Designated oriented face walks in a continuous drawing with vertex-disk contacts.
A nullary constraint has no argument positions. A repeated variable retains each
of its oriented boundary occurrences. -/
structure ContinuousScopeFaceWalks (F : CSP Rel V) {G : Graph}
    {D : G.ContinuousDrawing} (cuts : D.DiskCuts) where
  /-- The directed edge at each actual argument position. -/
  darts : F.Occurrence ↪ G.Dart
  /-- The indices at a vertex are exactly the positions of one variable. -/
  vertex_eq_iff : ∀ o p, (darts o).vertex = (darts p).vertex ↔ o.var = p.var
  /-- The reversed incoming and outgoing rays bound the empty corner of the face. -/
  turn : ∀ o, cuts.IsCounterclockwiseTurn (darts o) (darts (argumentPermutation F o))

/-- The corners of each positive-arity scope access a common component of the drawing's
complement through their prescribed sectors. Distinct scopes access distinct components. -/
@[expose] def ContinuousScopeFaceWalks.HasComplementFaces {F : CSP Rel V} {G : Graph}
    {D : G.ContinuousDrawing} {cuts : D.DiskCuts}
    (walks : ContinuousScopeFaceWalks F cuts) : Prop :=
  ∃ r : G.RotationSystem, cuts.ClockwiseOrder r ∧
    ∃ faces : PositiveConstraint F ↪ {C : Set ℂ | ∃ z ∉ D.support,
        connectedComponentIn D.supportᶜ z = C},
      ∀ o : F.Occurrence, let d := walks.darts o
        ∃ (x : ℂ) (p : Path (D.vertex d.vertex) x),
          (∀ t : unitInterval, t ≠ 0 → p t ∉ D.support) ∧
          (∃ t : unitInterval, p t ∈ sphere (D.vertex d.vertex) (cuts.radius d.vertex) ∧
            (∀ u : unitInterval, t < u → cuts.radius d.vertex < dist (p u) (D.vertex d.vertex)) ∧
            cuts.InVertexSector r d ((p t - D.vertex d.vertex).arg : Real.Angle)) ∧
          (faces ⟨o.1, Nat.zero_lt_of_lt o.2.isLt⟩).val = connectedComponentIn D.supportᶜ x

/-- A continuous embedding realizes every nonempty scope as an oriented face walk.
The cuts and the walks are witnesses for the bare instance. -/
@[expose] def AdmitsContinuousScopeFaceDrawing (F : CSP Rel V) : Prop :=
  ∃ (G : Graph) (D : G.ContinuousDrawing) (_ : D.IsEmbedding),
    (∀ v ∈ G.incidenceVertices, v ∈ G.vertices) ∧
    ∃ cuts : D.DiskCuts, Nonempty (ContinuousScopeFaceWalks F cuts)

private theorem ScopeFaceWalks.exists_continuous {F : CSP Rel V} {G : Graph}
    {P : G.PolygonalDrawing} {hP : P.IsEmbedding} (walks : ScopeFaceWalks F hP.rotation)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) {ε : ℝ} (hε : 0 < ε) :
    ∃ (cuts : P.toContinuousDrawing.DiskCuts) (w : ContinuousScopeFaceWalks F cuts),
      (∀ v ∈ G.vertices, cuts.radius v < ε) ∧ cuts.ClockwiseOrder hP.rotation ∧
      w.darts = walks.darts := by
  obtain ⟨cuts, hsmall, hcontact, _⟩ := hP.exists_diskCuts_along_germs hG hε
  have hclock : cuts.ClockwiseOrder hP.rotation := by
    simpa only [Graph.ContinuousDrawing.DiskCuts.ClockwiseOrder,
      cuts.direction_eq_of_contact_eq hcontact] using hP.realizes_rotation.clockwise
  exact ⟨cuts, ⟨walks.darts, walks.vertex_eq_iff, fun o =>
    (cuts.faceNext_eq_iff_counterclockwiseTurn hclock _ _).mp (walks.successor o)⟩, hsmall,
    hclock, rfl⟩

private theorem ScopeFaceWalks.exists_continuous_with_complement_faces {F : CSP Rel V} {G : Graph}
    {P : G.PolygonalDrawing} {hP : P.IsEmbedding} (walks : ScopeFaceWalks F hP.rotation)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (hconn : G.induced.Preconnected) :
    ∃ (cuts : P.toContinuousDrawing.DiskCuts) (w : ContinuousScopeFaceWalks F cuts),
      w.darts = walks.darts ∧ w.HasComplementFaces := by
  by_cases hE : G.edges = []
  · obtain ⟨cuts, w, _, hclock, hw⟩ := walks.exists_continuous hG zero_lt_one
    have noOccurrence (o : F.Occurrence) : False := by
      simpa only [hE, List.length_nil, Nat.not_lt_zero] using (walks.darts o).1.isLt
    let _ : IsEmpty (PositiveConstraint F) := ⟨fun i => noOccurrence ⟨i.val, ⟨0, i.property⟩⟩⟩
    exact ⟨cuts, w, hw, hP.rotation, hclock, Function.Embedding.ofIsEmpty,
      fun o => (noOccurrence o).elim⟩
  · obtain ⟨_, r, δ, f, x, p, hδ, _, hstable, _, _, hsame, hfree, hsector, hface⟩ :=
      hP.toContinuousDrawing.exists_face_map_with_sector_accesses hG hE
    obtain ⟨cuts, w, hsmall, hclock, hw⟩ := walks.exists_continuous hG hδ
    have hr : r = hP.rotation :=
      Graph.RotationSystem.ext_rotate (Equiv.ext ((hstable cuts hsmall).rotate_eq hclock))
    subst r
    have hinj : Function.Injective f := by
      intro A B
      refine Quotient.inductionOn₂ A B fun a b hab => ?_
      have ha := Graph.RotationSystem.vertex_mem hG a
      have hb := Graph.RotationSystem.vertex_mem hG b
      exact Quotient.sound ((hsame a b ⟨ha, hb, hconn ⟨_, ha⟩ ⟨_, hb⟩⟩).mp hab)
    refine ⟨cuts, w, hw, hP.rotation, hclock, walks.faceEmbedding.trans ⟨f, hinj⟩, ?_⟩
    intro o
    simp only [hw]
    refine ⟨x _, p _, hfree _, hsector cuts hsmall _, ?_⟩
    change (f (walks.faceEmbedding _)).val = _
    rw [walks.faceEmbedding_eq_of_occurrence, hface]

/-- Reading the geometric turns of a continuous drawing or using a polygonal drawing
gives the same planar restriction, with the same indexed occurrences. -/
theorem admitsContinuousScopeFaceDrawing_iff (F : CSP Rel V) :
    AdmitsContinuousScopeFaceDrawing F ↔ AdmitsScopeFaceDrawing F := by
  classical
  constructor
  · rintro ⟨G, D, hD, hG, cuts, ⟨walks⟩⟩
    obtain ⟨r, hz, hr⟩ := cuts.exists_rotation hD hG
    let w : ScopeFaceWalks F r :=
      ⟨walks.darts, walks.vertex_eq_iff, fun o =>
        (cuts.faceNext_eq_iff_counterclockwiseTurn hr _ _).mpr (walks.turn o)⟩
    exact (admitsScopeFaceDrawing_iff_ordered_incidence F).mpr
      (w.exists_ordered_incidence_rotation hG hz)
  · rintro ⟨G, P, hP, hG, ⟨walks⟩⟩
    obtain ⟨cuts, w, _⟩ := walks.exists_continuous hG zero_lt_one
    exact ⟨G, P.toContinuousDrawing, hP.toContinuousDrawing, hG, cuts, ⟨w⟩⟩

/-- The continuous drawing can be connected with exactly the prescribed nonempty finite
set of vertices. The vertex bijection respects every argument position, and each nonempty
scope follows the corners of a distinct component of the complement. -/
theorem AdmitsContinuousScopeFaceDrawing.exists_connected_on_declaredVars {F : CSP Rel V}
    (h : AdmitsContinuousScopeFaceDrawing F) {declared : Finset V} (hne : declared.Nonempty)
    (cover : ∀ v ∈ F.vars, v ∈ declared) :
    ∃ (G : Graph) (D : G.ContinuousDrawing) (_ : D.IsEmbedding),
      G.induced.Connected ∧ (∀ v ∈ G.incidenceVertices, v ∈ G.vertices) ∧
      ∃ (cuts : D.DiskCuts) (names : declared ≃ G.vertices.toFinset)
        (walks : ContinuousScopeFaceWalks F cuts),
        (∀ o, (names ⟨o.var, cover _ o.var_mem⟩).val = (walks.darts o).vertex) ∧
        walks.HasComplementFaces := by
  classical
  obtain ⟨G, P, hP, hconn, hG, names, walks, hnames⟩ :=
    ((admitsContinuousScopeFaceDrawing_iff F).mp h).exists_connected_on_declaredVars hne cover
  obtain ⟨cuts, w, hw, hfaces⟩ :=
    walks.exists_continuous_with_complement_faces hG hconn.preconnected
  exact ⟨G, P.toContinuousDrawing, hP.toContinuousDrawing, hconn, hG, cuts, names, w,
    fun o => hw.symm ▸ hnames o, hfaces⟩

end Cslib.Complexity.CSP
