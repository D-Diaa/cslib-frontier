/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.CSP.RotationSystem.Primal.Recognition
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.CornerGenus
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.FaceRestriction
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.ParallelFace
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.Equivalence
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Transport

/-!
# Scope faces in an arbitrary polygonal drawing

Each constraint is represented by its cyclic walk in the face permutation. Distinct
occurrences use distinct oriented darts, so the two sides of an edge can lie on separate
designated faces, or on one face that walks the edge twice. Auxiliary vertices and edges
are allowed. A nullary constraint contributes no dart and needs no face.

The normalization copies each designated dart onto a separate edge, then discards all
auxiliary edges and transports the resulting rotation to the occurrence-indexed scope
graph. This is an original construction for the polygonal facial convention.
-/

public section

namespace Cslib.Complexity.CSP

open Cslib.Logic.PL
open Graph.RotationSystem

variable {Rel V : Type} [DecidableEq V]

/-- An indexed facial representation of the nonempty scopes of a CSP.
Variable names may be relabeled injectively on the occurring variables. -/
structure ScopeFaceWalks (F : CSP Rel V) {G : Graph} (r : Graph.RotationSystem G) where
  /-- The forward boundary dart at each actual argument position. -/
  darts : F.Occurrence ↪ Graph.Dart G
  /-- Argument positions representing the same variable have the same boundary vertex. -/
  vertex_eq_iff : ∀ o p, (darts o).vertex = (darts p).vertex ↔ o.var = p.var
  /-- Each constraint's designated boundary follows its cyclic scope. -/
  successor : ∀ o, r.faceNext (darts o) = darts (argumentPermutation F o)

/-- A genus-zero facial representation induces an ordered genus-zero incidence rotation.
This allows shared and auxiliary edges in the facial representation. -/
theorem ScopeFaceWalks.exists_ordered_incidence_rotation {F : CSP Rel V} {G : Graph}
    {r : Graph.RotationSystem G} (walks : ScopeFaceWalks F r)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (hr : r.NumericalGenusZero) :
    ∃ q : Graph.RotationSystem (incidenceGraph F),
      q.NumericalGenusZero ∧ RespectsArgumentOrder q := by
  let index := polygonEdgeEquiv F
  obtain ⟨H, s, lift, _, hlen, hH, hs, hvert, hnext, hindex⟩ :=
    r.exists_copy_faceDarts hG hr (index.symm.toEmbedding.trans walks.darts)
  let chosen (i : Fin (polygonGraph F).edges.length) := lift (walks.darts (index.symm i))
  obtain ⟨t, ht, hstep⟩ := s.exists_restrict_to_oriented_suffix hH hs chosen hlen hindex
  let K := orientedEdgeGraph chosen
  let e : Graph.Dart (polygonGraph F) ≃ Graph.Dart K :=
    (finCongr (show (polygonGraph F).edges.length = K.edges.length by
      simp [K, orientedEdgeGraph])).prodCongr (Equiv.refl Bool)
  have heDart (o : F.Occurrence) (b : Bool) :
      e (polygonDart o b) = orientedEdgeDart chosen (index o) b := rfl
  have hchosen (o : F.Occurrence) :
      s.faceNext (chosen (index o)) = chosen (index (argumentPermutation F o)) := by
    simpa only [chosen, Equiv.symm_apply_apply, walks.successor] using hnext (walks.darts o)
  have hVertex (o : F.Occurrence) : (chosen (index o)).vertex = (walks.darts o).vertex := by
    simpa only [chosen, Equiv.symm_apply_apply] using hvert (walks.darts o)
  have hReverse (o : F.Occurrence) :
      (chosen (index o)).reverse.vertex = (walks.darts (argumentPermutation F o)).vertex := by
    calc
      _ = (s.faceNext (chosen (index o))).vertex :=
        (s.mirror.vertex_rotate (chosen (index o)).reverse).symm
      _ = _ := (congrArg Graph.Dart.vertex (hchosen o)).trans (hVertex _)
  let endpoint (o : F.Occurrence) (b : Bool) := if b then argumentPermutation F o else o
  have hOrient (o : F.Occurrence) (b : Bool) :
      (e (polygonDart o b)).vertex = (walks.darts (endpoint o b)).vertex := by
    rw [heDart, vertex_orientedEdgeDart]
    cases b
    · exact hVertex o
    · exact hReverse o
  have hPolygon (o : F.Occurrence) (b : Bool) :
      (polygonDart o b).vertex = F.distinctVars.idxOf (endpoint o b).var := by
    cases b <;> exact vertex_polygonDart o _
  have hf (a b : Graph.Dart (polygonGraph F)) :
      (e a).vertex = (e b).vertex ↔ a.vertex = b.vertex := by
    obtain ⟨⟨o, tag⟩, rfl⟩ := (polygonDartEquiv F).surjective a
    obtain ⟨⟨p, bit⟩, rfl⟩ := (polygonDartEquiv F).surjective b
    simp only [polygonDartEquiv_apply, hOrient, hPolygon, walks.vertex_eq_iff]
    exact (List.idxOf_inj (CSP.mem_distinctVars.mpr (endpoint o tag).var_mem)).symm
  have hInv (a b : Graph.Dart K) : (e.symm a).vertex = (e.symm b).vertex ↔
      a.vertex = b.vertex := by
    simpa only [Equiv.apply_symm_apply] using (hf (e.symm a) (e.symm b)).symm
  have hrev (a : Graph.Dart K) : e.symm a.reverse = (e.symm a).reverse := rfl
  let t' := t.transport e.symm hInv
  have ht' : t'.NumericalGenusZero := t.numericalGenusZero_transport e.symm hInv hrev
    (orientedEdgeGraph_endpoints_declared chosen hH) polygon_endpoints_declared ht
  have horder (o : F.Occurrence) : t'.faceNext (polygonDart o false) =
      polygonDart (argumentPermutation F o) false := by
    have h := t.faceNext_transport e.symm hInv hrev (e (polygonDart o false))
    rw [Equiv.symm_apply_apply] at h
    rw [← h, heDart, hstep _ _ (hchosen o), ← heDart, Equiv.symm_apply_apply]
  obtain ⟨q, hq, heq⟩ := (exists_ordered_rotation_polygon_iff t').mpr horder
  exact ⟨q, (numericalGenusZero_polygon_iff q hq).mp (heq.symm ▸ ht'), hq⟩

/-- A polygonal drawing of a listed graph realizes the nonempty scopes as designated face
walks. The face permutation is read from the drawing itself. -/
@[expose] def AdmitsScopeFaceDrawing (F : CSP Rel V) : Prop :=
  ∃ (G : Graph) (D : Graph.PolygonalDrawing G) (hD : D.IsEmbedding),
    (∀ v ∈ G.incidenceVertices, v ∈ G.vertices) ∧ Nonempty (ScopeFaceWalks F hD.rotation)

/-- The arbitrary polygonal facial representation and the ordered incidence rotation
represent the same inputs. -/
theorem admitsScopeFaceDrawing_iff_ordered_incidence (F : CSP Rel V) :
    AdmitsScopeFaceDrawing F ↔
    ∃ r : Graph.RotationSystem (incidenceGraph F),
      r.NumericalGenusZero ∧ RespectsArgumentOrder r := by
  constructor
  · rintro ⟨G, D, hD, hG, ⟨walks⟩⟩
    exact walks.exists_ordered_incidence_rotation hG
      (hD.numericalGenusZero hG hD.realizes_rotation)
  · intro hr
    obtain ⟨D, hD, horder⟩ := (exists_polygonal_scope_faces_iff F).mpr hr
    have hinj : Function.Injective (fun o : F.Occurrence => polygonDart o false) := by
      intro o p h
      have hp : (o, false) = (p, false) := polygonDart_injective h
      exact congrArg Prod.fst hp
    refine ⟨polygonGraph F, D, hD, polygon_endpoints_declared,
      ⟨⟨⟨fun o => polygonDart o false, hinj⟩, ?_, horder⟩⟩⟩
    intro o p
    simp only [Function.Embedding.coeFn_mk, vertex_polygonDart, Bool.false_eq_true, ite_false]
    exact List.idxOf_inj (CSP.mem_distinctVars.mpr o.var_mem)

end Cslib.Complexity.CSP
