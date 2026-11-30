/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.SubdivisionFaces
public import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.VertexSectors
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.SectorChains
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.SubdivisionCuts
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.VertexStars

/-!
# Access to the two sides of a marked edge interior

Subdividing every edge at a marked point preserves the support. The two directed
pieces of an original dart lie on the same original face. Their complementary
accesses therefore assign both the original corner and the marked side to that
face's component of the original complement.
-/

public section

namespace Cslib.Complexity.Graph.ContinuousDrawing

open Metric Set

variable {G : Graph} {D : ContinuousDrawing G}

/-- Simultaneously realize the sectors at the original corners and at the
marked interior points of a continuous embedding. For each directed edge,
both access paths reach the original complement component of its face.
The side at the mark is specified by the clockwise sector of the second
directed piece in the subdivided drawing. -/
theorem IsEmbedding.exists_face_map_with_edge_side_accesses (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (hE : G.edges ≠ [])
    (m : Fin G.edges.length → unitInterval) (hm : ∀ e, m e ∈ Ioo 0 1) :
    ∃ (H : Graph) (P : ContinuousDrawing H) (Q : D.DiskCuts) (R : P.DiskCuts)
      (r : RotationSystem G) (s : RotationSystem H)
      (edge : (Fin G.edges.length × Bool) ≃ Fin H.edges.length)
      (f : r.Face → {C : Set ℂ | ∃ z ∉ D.support, connectedComponentIn D.supportᶜ z = C}),
      P.IsEmbedding ∧ P.support = D.support ∧ r.NumericalGenusZero ∧
      Q.ClockwiseOrder r ∧ R.ClockwiseOrder s ∧
      Function.Semiconj (subdivisionFaceDartEquiv edge)
        (Equiv.Perm.doubled r.faceNext) s.faceNext ∧ Function.Surjective f ∧
      ∀ d : G.Dart, ∀ b : Bool,
        let a := subdivisionFaceDartEquiv edge (d, b)
        P.vertex a.vertex = (if b then D.route d.1 (m d.1) else D.vertex d.vertex) ∧
        ∃ (x : ℂ) (p : Path (P.vertex a.vertex) x),
          (∀ t : unitInterval, t ≠ 0 → p t ∉ D.support) ∧
          (∃ t : unitInterval, p t ∈ sphere (P.vertex a.vertex) (R.radius a.vertex) ∧
            (∀ u : unitInterval, t < u → R.radius a.vertex < dist (p u) (P.vertex a.vertex)) ∧
            R.InVertexSector s a ((p t - P.vertex a.vertex).arg : Real.Angle)) ∧
          (f (Quotient.mk _ d)).val = connectedComponentIn D.supportᶜ x := by
  obtain ⟨H, P, vi, ei, hP, hH, hverts, hends, hpoint, hmark, hroute, hsupport⟩ :=
    h.exists_subdivide_edges hG m hm
  have hHE : H.edges ≠ [] := by
    intro he
    let e : Fin G.edges.length := ⟨0, List.length_pos_iff.mpr hE⟩
    exact Nat.not_lt_zero _ ((ei (e, false)).isLt.trans_eq (congrArg List.length he))
  obtain ⟨_, s, δ, g, x, p, hδ, _, hs, _, hsurj, _, hfree, hsector, hface⟩ :=
    hP.exists_face_map_with_sector_accesses hH hHE
  obtain ⟨ε, r, hε, hgenus, _, hr⟩ := h.exists_stable_diskCuts_rotation hG
  obtain ⟨Q, R, hrad, hsmall, hcontact⟩ :=
    hP.exists_compatible_subdivision_cuts hG hH m hm vi ei hverts hends hpoint hroute
      (lt_min hε hδ)
  have hR : ∀ v ∈ H.vertices, R.radius v < δ :=
    fun v hv => (hsmall v hv).trans_le (min_le_right _ _)
  have hQ : ∀ v ∈ G.vertices, Q.radius v < ε := by
    intro v hv
    have hvi := mem_range_self (f := vi) (.inl ⟨v, hv⟩)
    rw [hverts] at hvi
    rw [hrad ⟨v, hv⟩]
    exact (hsmall _ hvi).trans_le (min_le_left _ _)
  let E := subdivisionFaceDartEquiv ei
  have hwalk := DiskCuts.faceNext_subdivision (hr Q hQ) (hs R hR)
    hG vi ei hends hpoint hcontact
  have horbit (a b : G.Dart × Bool) : s.faceNext.SameCycle (E a) (E b) ↔
      r.faceNext.SameCycle a.1 b.1 :=
    (Equiv.Perm.sameCycle_equiv_iff E _ _ hwalk a b).trans
      (Equiv.Perm.sameCycle_doubled _ a b)
  let liftFace : r.Face → s.Face :=
    Quotient.map (fun d => E (d, false)) (fun a b hab => (horbit (a, false) (b, false)).mpr hab)
  have hlift : Function.Surjective liftFace := by
    intro F
    obtain ⟨a, rfl⟩ := Quotient.exists_rep F
    obtain ⟨⟨d, b⟩, rfl⟩ := E.surjective a
    exact ⟨Quotient.mk _ d, Quotient.sound ((horbit (d, false) (d, b)).mpr .rfl)⟩
  let transport :
      {C : Set ℂ | ∃ z ∉ P.support, connectedComponentIn P.supportᶜ z = C} ≃
      {C : Set ℂ | ∃ z ∉ D.support, connectedComponentIn D.supportᶜ z = C} :=
    Equiv.subtypeEquivRight (fun _ => by rw [hsupport])
  refine ⟨H, P, Q, R, r, s, ei, transport ∘ g ∘ liftFace, hP, hsupport, hgenus, hr Q hQ,
    hs R hR, hwalk, transport.surjective.comp (hsurj.comp hlift), ?_⟩
  intro d b
  change P.vertex (E (d, b)).vertex = _ ∧ _
  have hsource : P.vertex (E (d, b)).vertex =
      (if b then D.route d.1 (m d.1) else D.vertex d.vertex) := by
    rcases d with ⟨e, c⟩
    cases b <;> cases c <;>
      simp [E, subdivisionFaceDartEquiv, Dart.vertex, Dart.reverse, hends, hpoint, hmark]
  refine ⟨hsource, x (E (d, b)), p (E (d, b)), ?_, hsector R hR _, ?_⟩
  · simpa only [← hsupport] using hfree (E (d, b))
  · change (g (Quotient.mk _ (E (d, false)))).val = _
    have he : (Quotient.mk _ (E (d, false)) : s.Face) = Quotient.mk _ (E (d, b)) :=
      Quotient.sound ((horbit (d, false) (d, b)).mpr .rfl)
    rw [he, hface, hsupport]

end Cslib.Complexity.Graph.ContinuousDrawing
