/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.Rotation
public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Certificate
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.FaceColors
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.Germs
import CslibFrontier.Foundations.Geometry.Polygonal.Germs
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Face samples beside protected radial segments

Polygonal replacements sharing a disk cut have a common support close to the vertices.
A fixed sample to the right of each protected segment remains on the same side in every
such replacement. A path joining two samples in the cut complement transfers to a
polygonal replacement, where distinct face orbits in one graph component are separated.
-/

public section

namespace Cslib.Complexity.Graph.ContinuousDrawing

open Set Cslib.Polygonal
open RotationSystem

variable {G : Graph} {D : ContinuousDrawing G}

private theorem end_midpoint (P : PolygonalDrawing G) (d : G.Dart) :
    (P.route d.1).eval (P.segmentEnd d).1.2 (1 / 2) =
      P.vertex d.vertex + (1 / 2 : ℝ) • P.germ d := by
  have ht : Route.endTime d.2 (1 / 2 : ℝ) = 1 / 2 := by
    cases d.2 <;> norm_num [Route.endTime]
  simpa only [PolygonalDrawing.segmentEnd, ht, P.endpoint_eq, PolygonalDrawing.germ] using
    (P.route d.1).eval_near_end d.2 (1 / 2)

private theorem end_side_eq {P Q : PolygonalDrawing G} (hv : Q.vertex = P.vertex)
    (hg : ∀ d, Q.germ d = P.germ d) (d : G.Dart) :
    Q.segmentSide (Q.segmentEnd d).1 = P.segmentSide (P.segmentEnd d).1 := by
  let i := (P.segmentEnd d).1
  let j := (Q.segmentEnd d).1
  have hpt := (Q.segmentEnd_endpoint d).trans
    ((congrFun hv d.vertex).trans (P.segmentEnd_endpoint d).symm)
  have hvec := (Q.segmentEnd_vector d).trans ((hg d).trans (P.segmentEnd_vector d).symm)
  have hends : Q.segmentStart j = P.segmentStart i ∧ Q.segmentFinish j = P.segmentFinish i := by
    rcases d with ⟨e, b⟩
    cases b
    · change Q.segmentStart j = P.segmentStart i at hpt
      change Q.segmentFinish j - Q.segmentStart j = P.segmentFinish i - P.segmentStart i at hvec
      rw [hpt] at hvec
      exact ⟨hpt, sub_left_inj.mp hvec⟩
    · change Q.segmentFinish j = P.segmentFinish i at hpt
      change Q.segmentStart j - Q.segmentFinish j = P.segmentStart i - P.segmentFinish i at hvec
      rw [hpt] at hvec
      exact ⟨sub_left_inj.mp hvec, hpt⟩
  funext z
  change ((z - Q.segmentStart j) / (Q.segmentFinish j - Q.segmentStart j)).im =
    ((z - P.segmentStart i) / (P.segmentFinish i - P.segmentStart i)).im
  rw [hends.1, hends.2]

private theorem exists_stable_right_sample (cuts : D.DiskCuts)
    {P : PolygonalDrawing G} (hP : P.IsEmbedding)
    (hv : P.vertex = D.vertex)
    (hg : ∀ d, P.germ d = (1 / 4 : ℝ) • (cuts.contact d - D.vertex d.vertex))
    (hlocal : ∀ v ∈ G.vertices, ∀ z ∈ Metric.ball (D.vertex v) (cuts.radius v / 4),
      z ∈ P.support ↔ z ∈ cuts.support)
    (d : G.Dart) (hd : d.vertex ∈ G.vertices) :
    ∃ w ∈ Metric.ball (D.vertex d.vertex) (cuts.radius d.vertex / 4) \ cuts.support,
      ∀ {Q : PolygonalDrawing G}, Q.vertex = D.vertex →
        (∀ e, Q.germ e = (1 / 4 : ℝ) • (cuts.contact e - D.vertex e.vertex)) →
        (∀ z ∈ Metric.ball (D.vertex d.vertex) (cuts.radius d.vertex / 4),
          z ∈ Q.support ↔ z ∈ cuts.support) →
        ∀ {face : Set ℂ},
          Q.IsSegmentSideComponent (Q.segmentEnd d).1 (if d.2 then 1 else -1) face →
          connectedComponentIn Q.supportᶜ w = face := by
  let i := (P.segmentEnd d).1
  let z := (P.route i.1).eval i.2 (1 / 2)
  let R := cuts.radius d.vertex / 16
  let sign : ℝ := if d.2 then 1 else -1
  have ht : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hsign : sign ≠ 0 := by cases h : d.2 <;> norm_num [sign, h]
  have hr := cuts.radius_pos _ hd
  have hR : 0 < R := by dsimp [R]; positivity
  have hcenter : z = AffineMap.lineMap (D.vertex d.vertex) (cuts.contact d) (1 / 8 : ℝ) := by
    change (P.route d.1).eval i.2 (1 / 2) = _
    rw [end_midpoint, hv, hg, smul_smul, AffineMap.lineMap_apply_module']
    norm_num [add_comm]
  have hdist : dist z (D.vertex d.vertex) = cuts.radius d.vertex / 8 := by
    rw [hcenter, cuts.dist_on_radial d (by norm_num)]
    ring
  have hsub : Metric.ball z R ⊆ Metric.ball (D.vertex d.vertex) (cuts.radius d.vertex / 4) := by
    apply Metric.ball_subset_ball'
    rw [hdist]
    dsimp [R]
    linarith
  obtain ⟨w, hw, hstable⟩ := hP.exists_stable_segment_side_sample i ht hR hsign
  refine ⟨w, ⟨hsub hw.1, fun h => hw.2 ((hlocal _ hd _ (hsub hw.1)).mpr h)⟩, ?_⟩
  intro Q hqv hqg hqlocal face hface
  have he : ∀ e, Q.germ e = P.germ e := fun e => (hqg e).trans (hg e).symm
  apply hstable (Q.segmentEnd d).1 ht _ (end_side_eq (hqv.trans hv.symm) he d) _ hface
  · change (Q.route d.1).eval (Q.segmentEnd d).1.2 (1 / 2) =
      (P.route d.1).eval (P.segmentEnd d).1.2 (1 / 2)
    rw [end_midpoint, end_midpoint, hqv, hv, he]
  · intro p hp
    exact (hqlocal p (hsub hp)).trans (hlocal _ hd p (hsub hp)).symm

/-- For the rotation read from the disk contacts, choose a fixed sample in the cut
complement beside each protected dart segment. If two darts of the same graph component
have samples in the same complement component, they belong to the same face orbit. -/
theorem DiskCuts.exists_complement_samples_distinguishing_face_orbits (cuts : D.DiskCuts)
    (hD : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {r : RotationSystem G} (hR : cuts.ClockwiseOrder r) :
    ∃ sample : G.Dart → ℂ,
      (∀ d, sample d ∈ Metric.ball (D.vertex d.vertex) (cuts.radius d.vertex / 4) \ cuts.support) ∧
      ∀ d e, RotationCertificate.SameComponent G d.vertex e.vertex →
        connectedComponentIn cuts.supportᶜ (sample d) =
          connectedComponentIn cuts.supportᶜ (sample e) → r.faceNext.SameCycle d e := by
  obtain ⟨P, hP, hv, hg, _, hlocal⟩ :=
    cuts.exists_polygonal_embedding hD hG isClosed_empty disjoint_bot_right
  choose sample hs hstable using fun d : G.Dart =>
    exists_stable_right_sample cuts hP hv hg hlocal d (vertex_mem hG d)
  refine ⟨sample, hs, fun d e hde heq => ?_⟩
  have hopen : IsOpen (connectedComponentIn cuts.supportᶜ (sample d)) :=
    cuts.isCompact_support.isClosed.isOpen_compl.connectedComponentIn
  have hpc := hopen.isConnected_iff_isPathConnected.mp
    (isConnected_connectedComponentIn_iff.mpr (hs d).2)
  obtain ⟨p, hp⟩ := hpc.joinedIn _ (mem_connectedComponentIn (hs d).2)
    _ (heq.symm ▸ mem_connectedComponentIn (hs e).2)
  have hj : JoinedIn cuts.supportᶜ (sample d) (sample e) :=
    ⟨p, fun t => connectedComponentIn_subset _ _ (hp t)⟩
  obtain ⟨Q, hQ, hqv, hqg, hjQ, hqLocal⟩ := cuts.exists_polygonal_embedding_preserving_joins hD hG
    (fun _ : Unit => sample d) (fun _ => sample e) (fun _ => hj)
  have hqR := (cuts.clockwiseOrder_iff_realizes_of_germ_eq hQ hqg).mp hR
  obtain ⟨comp, hcomp, horbit⟩ := hQ.exists_dart_components_sameFace_iff hqR hG
  have hlabel (a : G.Dart) : connectedComponentIn Q.supportᶜ (sample a) = comp a :=
    hstable a hqv hqg (hqLocal _ (vertex_mem hG a)) (hcomp a _)
  obtain ⟨p, hp⟩ := hjQ ()
  let _ : PreconnectedSpace unitInterval := Subtype.preconnectedSpace isPreconnected_Icc
  have hpre := isPreconnected_range p.continuous
  have hfrom : sample d ∈ Set.range p := ⟨0, p.source⟩
  have hto : sample e ∈ Set.range p := ⟨1, p.target⟩
  have hc := connectedComponentIn_eq (hpre.subset_connectedComponentIn hfrom
    (by rintro _ ⟨t, rfl⟩; exact hp t) hto)
  exact (horbit d e hde).mp ((hlabel d).symm.trans (hc.trans (hlabel e)))

end Cslib.Complexity.Graph.ContinuousDrawing
