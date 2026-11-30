/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.CSP.RotationSystem.Primal.GeneralFaces
public import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.VertexSectors

/-!
# Scope-face walks in continuous embeddings

Geometric turns use only the contact rays of a continuous embedding and the
incident darts. The direction of every designated boundary is read from these
turns. Continuous and polygonal witnesses describe the same ordered instances.
-/

public section

namespace Cslib.Complexity.CSP

open Cslib.Logic.PL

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

/-- A continuous embedding realizes every nonempty scope as an oriented face walk.
The cuts and the walks are witnesses for the bare instance. -/
@[expose] def AdmitsContinuousScopeFaceDrawing (F : CSP Rel V) : Prop :=
  ∃ (G : Graph) (D : G.ContinuousDrawing) (_ : D.IsEmbedding),
    (∀ v ∈ G.incidenceVertices, v ∈ G.vertices) ∧
    ∃ cuts : D.DiskCuts, Nonempty (ContinuousScopeFaceWalks F cuts)

private theorem ScopeFaceWalks.exists_continuous {F : CSP Rel V} {G : Graph}
    {P : G.PolygonalDrawing} {hP : P.IsEmbedding} (walks : ScopeFaceWalks F hP.rotation)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) :
    ∃ (cuts : P.toContinuousDrawing.DiskCuts) (w : ContinuousScopeFaceWalks F cuts),
      w.darts = walks.darts := by
  obtain ⟨cuts, hcontact, _⟩ := hP.exists_diskCuts_along_germs hG
  have hclock : cuts.ClockwiseOrder hP.rotation := by
    simpa only [Graph.ContinuousDrawing.DiskCuts.ClockwiseOrder,
      cuts.direction_eq_of_contact_eq hcontact] using hP.realizes_rotation.clockwise
  exact ⟨cuts, ⟨walks.darts, walks.vertex_eq_iff, fun o =>
    (cuts.faceNext_eq_iff_counterclockwiseTurn hclock _ _).mp (walks.successor o)⟩, rfl⟩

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
    obtain ⟨cuts, w, _⟩ := walks.exists_continuous hG
    exact ⟨G, P.toContinuousDrawing, hP.toContinuousDrawing, hG, cuts, ⟨w⟩⟩

/-- The continuous drawing can be connected with exactly the prescribed nonempty finite
set of vertices. The vertex bijection respects the variable at every argument position. -/
theorem AdmitsContinuousScopeFaceDrawing.exists_connected_on_declaredVars {F : CSP Rel V}
    (h : AdmitsContinuousScopeFaceDrawing F) {declared : Finset V} (hne : declared.Nonempty)
    (cover : ∀ v ∈ F.vars, v ∈ declared) :
    ∃ (G : Graph) (D : G.ContinuousDrawing) (_ : D.IsEmbedding),
      G.induced.Connected ∧ (∀ v ∈ G.incidenceVertices, v ∈ G.vertices) ∧
      ∃ (cuts : D.DiskCuts) (names : declared ≃ G.vertices.toFinset)
        (walks : ContinuousScopeFaceWalks F cuts),
        ∀ o, (names ⟨o.var, cover _ o.var_mem⟩).val = (walks.darts o).vertex := by
  classical
  obtain ⟨G, P, hP, hconn, hG, names, walks, hnames⟩ :=
    ((admitsContinuousScopeFaceDrawing_iff F).mp h).exists_connected_on_declaredVars hne cover
  obtain ⟨cuts, w, hw⟩ := walks.exists_continuous hG
  exact ⟨G, P.toContinuousDrawing, hP.toContinuousDrawing, hconn, hG, cuts, names, w,
    fun o => hw.symm ▸ hnames o⟩

end Cslib.Complexity.CSP
