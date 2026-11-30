/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.SectorTransport
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.AccessSectors
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.Rotation
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.VertexStars
import CslibFrontier.Foundations.Geometry.Polygonal.Germs
import CslibFrontier.Foundations.Topology.RelativeComponents
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Face orbits and access paths in a continuous embedding

One family of small radial cuts assigns each face orbit a component of the
original complement. The last contacts of finitely many prescribed access
paths identify the orbits mapped to their target components.
-/

public section

namespace Cslib.Complexity.Graph.ContinuousDrawing

open Metric RotationSystem Set

variable {G : Graph} {D : ContinuousDrawing G}

private theorem IsEmbedding.exists_access_cutoff (h : D.IsEmbedding)
    {v : ℕ} (hv : v ∈ G.vertices) {x : ℂ} (p : Path (D.vertex v) x)
    (hp : ∀ t : unitInterval, t ≠ 0 → p t ∉ D.support) :
    ∃ δ > (0 : ℝ), ∀ cuts : D.DiskCuts, (∀ w ∈ G.vertices, cuts.radius w < δ) →
      cuts.radius v < dist x (D.vertex v) ∧
      (∀ w ∈ G.vertices, w ≠ v →
        Disjoint (range p) (closedBall (D.vertex w) (cuts.radius w))) := by
  let W : Set ℕ := {w | w ∈ G.vertices ∧ w ≠ v}
  let Z := D.vertex '' W
  have hW : W.Finite := G.vertices.finite_toSet.subset (fun _ hw => hw.1)
  have hZD : Disjoint (range p) Z := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨s, rfl⟩ ⟨w, ⟨hw, hwv⟩, he⟩
    by_cases hs : s = 0
    · rw [hs, p.source] at he
      exact hwv (h.vertices_injective hw hv he)
    · exact hp s hs (Or.inl ⟨w, hw, he⟩)
  obtain ⟨ρ, hρ, hsep⟩ := Metric.exists_pos_forall_lt_edist (isCompact_range p.continuous)
    (hW.image D.vertex).isClosed hZD
  have hx : x ≠ D.vertex v := fun he =>
    hp 1 one_ne_zero (Or.inl ⟨v, hv, he.symm.trans p.target.symm⟩)
  have hρ₀ : 0 < (ρ : ℝ) := by exact_mod_cast hρ
  refine ⟨min (ρ : ℝ) (dist x (D.vertex v)), lt_min hρ₀ (dist_pos.mpr hx), fun cuts hcuts =>
    ⟨(hcuts v hv).trans_le (min_le_right _ _), fun w hw hne => ?_⟩⟩
  apply Set.disjoint_left.mpr
  rintro _ ⟨s, rfl⟩ hm
  have hh := hsep (p s) (mem_range_self s) (D.vertex w) (mem_image_of_mem _ ⟨hw, hne⟩)
  rw [edist_nndist, ENNReal.coe_lt_coe] at hh
  have hdist : (ρ : ℝ) < dist (p s) (D.vertex w) := by exact_mod_cast hh
  exact ((hcuts w hw).trans ((min_le_left _ _).trans_lt hdist)).not_ge (mem_closedBall.mp hm)

/-- For an embedded graph with an edge, arbitrarily small cuts give a genus-zero
rotation whose face orbits map onto the original complement components. Within
each graph component, distinct orbits have distinct images. For each of finitely
many specified access paths, the sector of its last contact maps to the
component of its target. Every choice of cuts below the returned radius bound
has the same clockwise rotation. -/
theorem IsEmbedding.exists_face_map_complement (hD : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (hE : G.edges ≠ [])
    {ε : ℝ} (hε : 0 < ε) {ι : Type*} [Finite ι]
    (a : ι → G.Dart) (x : ι → ℂ) (p : ∀ i, Path (D.vertex (a i).vertex) (x i))
    (hp : ∀ i (t : unitInterval), t ≠ 0 → p i t ∉ D.support) :
    ∃ (cuts : D.DiskCuts) (r : RotationSystem G)
      (f : r.Face → {C : Set ℂ | ∃ z ∉ D.support, connectedComponentIn D.supportᶜ z = C}),
      ∃ η ∈ Ioc 0 ε,
      (∀ v ∈ G.vertices, cuts.radius v < η) ∧
      (∀ Q : D.DiskCuts, (∀ v ∈ G.vertices, Q.radius v < η) → Q.ClockwiseOrder r) ∧
      r.NumericalGenusZero ∧
      Function.Surjective f ∧
      (∀ d e, RotationCertificate.SameComponent G d.vertex e.vertex →
        (f (Quotient.mk _ d) = f (Quotient.mk _ e) ↔ r.faceNext.SameCycle d e)) ∧
      ∀ i, ∃ (t : unitInterval) (d : G.Dart),
        p i t ∈ sphere (D.vertex (a i).vertex) (cuts.radius (a i).vertex) ∧
        (∀ u : unitInterval, t < u →
          cuts.radius (a i).vertex < dist (p i u) (D.vertex (a i).vertex)) ∧
        d.vertex = (a i).vertex ∧
        cuts.InVertexSector r d ((p i t - D.vertex (a i).vertex).arg : Real.Angle) ∧
        (f (Quotient.mk _ d)).val = connectedComponentIn D.supportᶜ (x i) := by
  have hxD (i : ι) : x i ∉ D.support := by simpa only [Path.target] using hp i 1 one_ne_zero
  have hKvertex (v : ℕ) (hv : v ∈ G.vertices) : D.vertex v ∉ range x := by
    rintro ⟨i, he⟩
    exact hxD i (he.symm ▸ Or.inl ⟨v, hv, rfl⟩)
  choose δ hδ hcutoff using fun i =>
    hD.exists_access_cutoff (vertex_mem hG (a i)) (p i) (hp i)
  obtain ⟨ρ, r, hρ, hgenus, _, hstable⟩ := hD.exists_stable_diskCuts_rotation hG
  let bound := min ε ρ
  have hfinite : (insert bound (range δ)).Finite := (finite_range δ).insert bound
  obtain ⟨η, hηmem, hηle⟩ := hfinite.isCompact.exists_isLeast ⟨bound, mem_insert _ _⟩
  have hη : 0 < η := by
    rcases hηmem with he | ⟨i, rfl⟩
    · exact he.symm ▸ lt_min hε hρ
    · exact hδ i
  have hηbound : η ≤ bound := hηle (mem_insert _ _)
  obtain ⟨cuts, E, W, _, hsmall, _, hxW, _, hWmatch, _, _, _, _⟩ :=
    hD.exists_diskCuts_preserving_frontiers hG hη (finite_range x).isClosed hKvertex
  have hrad (v : ℕ) (hv : v ∈ G.vertices) : cuts.radius v < η :=
    (hsmall v hv).1.trans_le (hsmall v hv).2
  have hsmallRotation (Q : D.DiskCuts) (hQ : ∀ v ∈ G.vertices, Q.radius v < η) :
      Q.ClockwiseOrder r := hstable Q (fun v hv => (hQ v hv).trans_le
        (hηbound.trans (min_le_right _ _)))
  have hclock := hsmallRotation cuts hrad
  obtain ⟨cutFace, hsurj, hsame, hsector⟩ := cuts.exists_face_map_complement hD hG hclock hE
  refine ⟨cuts, r, E.symm ∘ cutFace, η, ⟨hη, hηbound.trans (min_le_left _ _)⟩,
    hrad, hsmallRotation, hgenus, E.symm.surjective.comp hsurj,
    fun d e hde => E.symm.injective.eq_iff.trans (hsame d e hde), fun i => ?_⟩
  obtain ⟨hfar, hclear⟩ := hcutoff i cuts
    (fun v hv => (hrad v hv).trans_le (hηle (mem_insert_of_mem _ (mem_range_self i))))
  obtain ⟨t, ht, hpost, hray, d, ⟨hd, hangle⟩, _⟩ :=
    cuts.exists_access_vertexSector hD hG hclock (a i) (p i) (hp i) hfar hclear
  refine ⟨t, d, ht, hpost, hd, hangle, ?_⟩
  let z := D.vertex (a i).vertex
  let w := AffineMap.lineMap z (p i t) (1 / 8 : ℝ)
  have hw : dist w z = (1 / 8) * cuts.radius (a i).vertex := by
    change dist (AffineMap.lineMap z (p i t) (1 / 8 : ℝ)) z = _
    rw [dist_lineMap_left, dist_comm z, mem_sphere.mp ht]
    norm_num
  have hpos := cuts.radius_pos _ (vertex_mem hG (a i))
  have hdisk : dist w (D.vertex d.vertex) ∈ Ioo 0 (cuts.radius d.vertex / 4) := by
    rw [hd]
    change dist w z ∈ Ioo 0 (cuts.radius (a i).vertex / 4)
    rw [hw]
    exact ⟨by linarith, by linarith⟩
  have hwne : w ≠ z := dist_pos.mp (by rw [hw]; positivity)
  have hwseg : w ∈ segment ℝ z (p i t) :=
    lineMap_mem_segment ℝ _ _ (by constructor <;> norm_num)
  have harg := Cslib.Polygonal.arg_sub_eq_of_mem_segment_left hwseg hwne
  have hangle' : cuts.InVertexSector r d ((w - D.vertex d.vertex).arg : Real.Angle) := by
    rw [hd]
    change cuts.InVertexSector r d ((w - z).arg : Real.Angle)
    rw [harg]
    exact hangle
  let C : {C : Set ℂ | ∃ z ∉ D.support, connectedComponentIn D.supportᶜ z = C} :=
    ⟨_, x i, hxD i, rfl⟩
  have hxmatch : x i ∈ (E C).val := by
    have hm : x i ∈ C.val ∩ W := ⟨mem_connectedComponentIn (hxD i), hxW (mem_range_self i)⟩
    rw [hWmatch C] at hm
    exact hm.1
  obtain ⟨y, _, hy⟩ := (E C).property
  have hcutEq : cutFace (Quotient.mk _ d) = E C := Subtype.ext
    ((hsector d w hdisk hangle').trans
      ((hray (1 / 8) (by constructor <;> norm_num)).connectedComponentIn_eq.symm.trans
        ((connectedComponentIn_eq (hy.symm ▸ hxmatch)).symm.trans hy)))
  change (E.symm (cutFace (Quotient.mk _ d))).val = C.val
  rw [hcutEq, E.symm_apply_apply]

end Cslib.Complexity.Graph.ContinuousDrawing
