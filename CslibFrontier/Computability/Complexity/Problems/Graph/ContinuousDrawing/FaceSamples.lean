/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.Rotation
public import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.TopologicalSectors
public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Certificate
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.ComplementTransport
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.VertexStars
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.FaceColors
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.ConnectedEuler
import CslibFrontier.Foundations.Geometry.Polygonal.Neighborhood
import CslibFrontier.Foundations.Topology.FirstContact
import CslibFrontier.Foundations.Topology.PathConnected
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Face samples beside protected radial segments

Polygonal replacements sharing a disk cut have a common support close to the vertices.
At each vertex, one sample sits in a sector between successive radial segments.
It records both boundary sides of the sector in every replacement. A single
polygonal replacement preserves all sample joins and separations. The polygonal
face-orbit theorem then identifies the cut complement components within each
graph component.
-/

public section

namespace Cslib.Complexity.Graph.ContinuousDrawing

open Set Cslib.Polygonal
open RotationSystem

variable {G : Graph} {D : ContinuousDrawing G}

private theorem joinedIn_circle_sector (K : Set ℂ) (z : ℂ) {R α β ρ₁ ρ₂ θ₁ θ₂ : ℝ}
    (havoid : ∀ ρ ∈ Ioo 0 R, ∀ θ ∈ Ioo α β, circlePoint z ρ θ ∉ K)
    (hρ₁ : ρ₁ ∈ Ioo 0 R) (hθ₁ : θ₁ ∈ Ioo α β) (hρ₂ : ρ₂ ∈ Ioo 0 R) (hθ₂ : θ₂ ∈ Ioo α β) :
    JoinedIn Kᶜ (circlePoint z ρ₁ θ₁) (circlePoint z ρ₂ θ₂) := by
  let T := (fun p : ℝ × ℝ => circlePoint z p.1 p.2) '' (Ioo 0 R ×ˢ Ioo α β)
  have hT : IsPathConnected T := by
    apply (((convex_Ioo 0 R).prod (convex_Ioo α β)).isPathConnected
      ⟨(ρ₁, θ₁), hρ₁, hθ₁⟩).image
    unfold circlePoint
    fun_prop
  exact (hT.joinedIn _ ⟨(ρ₁, θ₁), ⟨hρ₁, hθ₁⟩, rfl⟩ _ ⟨(ρ₂, θ₂), ⟨hρ₂, hθ₂⟩, rfl⟩).mono
    (by rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩; exact havoid a ha b hb)

private theorem exists_lift_in_open_sector {α β θ : ℝ} (hβ : β ∈ Ioo α (α + 2 * Real.pi))
    (hθ : sbtw (α : Real.Angle) (θ : Real.Angle) (β : Real.Angle)) :
    ∃ τ ∈ Ioo α β, (τ : Real.Angle) = θ := by
  obtain ⟨τ, hτ, he⟩ := exists_lift_in_open_turn (α := α) (θ := θ)
    (fun h => sbtw_irrefl_left (h ▸ hθ))
  have ht : sbtw (α : Real.Angle) (τ : Real.Angle) (β : Real.Angle) := by rwa [he]
  exact ⟨τ, ⟨hτ.1, (sbtw_angle_cut_iff_lt hτ hβ).mp ht⟩, he⟩

private theorem DiskCuts.joinedIn_of_near_sector_side (cuts : D.DiskCuts)
    (hD : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (d : G.Dart) {α β : ℝ} (hab : α < β) (upper : Bool)
    (hφ : cuts.direction d = ((if upper then β else α : ℝ) : Real.Angle))
    (havoid : ∀ ρ ∈ Ioo 0 (cuts.radius d.vertex / 4), ∀ θ ∈ Ioo α β,
      circlePoint (D.vertex d.vertex) ρ θ ∉ cuts.support)
    {ρ θ t : ℝ} (hρ : ρ ∈ Ioo 0 (cuts.radius d.vertex / 4)) (hθ : θ ∈ Ioo α β)
    (ht : t ∈ Ioo 0 1) :
    let v := D.vertex d.vertex
    let u := cuts.innerContact d - v
    let z := AffineMap.lineMap v (cuts.innerContact d) t
    ∃ ε > 0, ∀ w ∈ Metric.ball z ε,
      0 < ((w - v) / u).im * (if upper then -1 else 1) →
      JoinedIn cuts.supportᶜ (circlePoint v ρ θ) w := by
  intro v u z
  let R := cuts.radius d.vertex / 4
  have hu : u ≠ 0 := sub_ne_zero.mpr (cuts.innerContact_ne_vertex d (vertex_mem hG d))
  have hρ' : ‖u‖ = R := by
    rw [show u = cuts.innerContact d - D.vertex d.vertex from rfl, cuts.innerContact_sub_vertex,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), ← dist_eq_norm,
      Metric.mem_sphere.mp (cuts.contact_mem_sphere d)]
    dsimp only [R]
    ring
  have harg : (u.arg : Real.Angle) = ((if upper then β else α : ℝ) : Real.Angle) := by
    rw [show u = cuts.innerContact d - D.vertex d.vertex from rfl, cuts.innerContact_sub_vertex,
      Complex.real_smul, Complex.arg_ofReal_mul (by norm_num : (0 : ℝ) < 1 / 4)]
    exact hφ
  have hzv : z = t • u + v := AffineMap.lineMap_apply_module' _ _ _
  have hdist : dist z v = t * R := by
    rw [dist_eq_norm, hzv, add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, hρ']
  have hR : 0 < R := hρ' ▸ norm_pos_iff.mpr hu
  let W := Metric.ball v R \ {v}
  have hW : IsOpen W := Metric.isOpen_ball.sdiff isClosed_singleton
  have hzW : z ∈ W := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, hdist]
      exact mul_lt_of_lt_one_left hR ht.2
    · intro hz
      have hz' := mem_singleton_iff.mp hz
      rw [hz', dist_self] at hdist
      exact (mul_pos ht.1 hR).ne' hdist.symm
  obtain ⟨δ, hδ, hlocalW⟩ := Metric.isOpen_iff.mp hW z hzW
  obtain ⟨η, hη, hlocal⟩ := exists_ball_only_incident_segments
    (fun a : G.Dart => D.vertex a.vertex) cuts.contact z
  let ε := min δ η
  have hε : 0 < ε := lt_min hδ hη
  have hzRadial : z ∈ cuts.radialSegment d :=
    cuts.innerSegment_subset_radialSegment d
      (lineMap_mem_segment ℝ _ _ ⟨ht.1.le, ht.2.le⟩)
  have hzero {q : ℂ} (hq : q ∈ Metric.ball z ε) (hcut : q ∈ cuts.support) :
      ((q - v) / u).im = 0 := by
    have hqW := hlocalW (Metric.ball_subset_ball (min_le_left _ _) hq)
    have hqDisk : q ∈ Metric.closedBall v (cuts.radius d.vertex) := by
      apply Metric.mem_closedBall.mpr
      have hm : dist q v < R := hqW.1
      dsimp only [R] at hm
      linarith [cuts.radius_pos _ (vertex_mem hG d)]
    rcases (cuts.mem_support_iff_in_disk hG (vertex_mem hG d) hqDisk).mp hcut
      with he | ⟨a, _, haq⟩
    · exact (hqW.2 (mem_singleton_iff.mpr he)).elim
    have haz : z ∈ cuts.radialSegment a :=
      hlocal a q (Metric.ball_subset_ball (min_le_right _ _) hq) haq
    have ha : a = d := by
      by_contra hne
      have he := (cuts.eq_vertex_of_mem_radialSegments hD hG (Ne.symm hne) hzRadial haz).2
      exact hzW.2 (mem_singleton_iff.mpr he)
    subst a
    change q ∈ segment ℝ v (cuts.contact d) at haq
    rw [segment_eq_image_lineMap] at haq
    obtain ⟨s, _, rfl⟩ := haq
    have hu' : cuts.contact d - v = (4 : ℝ) • u := by
      change cuts.contact d - D.vertex d.vertex = _
      rw [show u = cuts.innerContact d - D.vertex d.vertex from rfl, cuts.innerContact_sub_vertex,
        smul_smul, show (4 : ℝ) * (1 / 4) = 1 by norm_num, one_smul]
    rw [AffineMap.lineMap_apply_module', add_sub_cancel_right, hu', smul_smul, Complex.real_smul,
      mul_div_cancel_right₀ _ hu, Complex.ofReal_im]
  let φ := if upper then β else α
  let r := t * R
  have hr : r ∈ Ioo 0 R := ⟨mul_pos ht.1 hR, mul_lt_of_lt_one_left hR ht.2⟩
  have hzCircle : circlePoint v r φ = z := by
    rw [show r = t * ‖u‖ from congrArg (t * ·) hρ'.symm,
      circlePoint_of_arg v t φ harg, hzv, add_comm]
  obtain ⟨τ, hτ, hq, hqside⟩ :=
    exists_circlePoint_near_sector_end_on_side hu v hr.1 hab upper harg hε
  let q := circlePoint v r τ
  have hqBall : q ∈ Metric.ball z ε := hzCircle ▸ hq
  have hjoin : JoinedIn cuts.supportᶜ (circlePoint v ρ θ) q :=
    joinedIn_circle_sector cuts.support v havoid hρ hθ hr hτ
  refine ⟨ε, hε, fun w hw hws => hjoin.trans ?_⟩
  refine ⟨Path.segment q w, fun x => ?_⟩
  change AffineMap.lineMap q w (x : ℝ) ∉ cuts.support
  intro hcut
  have hx := x.property
  have hp := (convex_ball z ε).segment_subset hqBall hw (lineMap_mem_segment ℝ q w hx)
  have he := hzero hp hcut
  let σ : ℝ := if upper then -1 else 1
  have h₁ (s : ℝ) (p : ℂ) : ((s • p) / u).im = s * (p / u).im := by
    rw [Complex.real_smul, mul_div_assoc, ← Complex.real_smul, Complex.smul_im, smul_eq_mul]
  have hsum :
      AffineMap.lineMap q w (x : ℝ) - v = (1 - (x : ℝ)) • (q - v) + (x : ℝ) • (w - v) := by
    rw [AffineMap.lineMap_apply_module]
    module
  rw [hsum, add_div, Complex.add_im, h₁, h₁] at he
  have hf : 0 < (1 - (x : ℝ)) * (((q - v) / u).im * σ) +
      (x : ℝ) * (((w - v) / u).im * σ) := by
    have h₀ : (1 - (x : ℝ)) + (x : ℝ) = 1 := by ring
    have hc : 0 < (1 - (x : ℝ)) * min (((q - v) / u).im * σ) (((w - v) / u).im * σ) +
        (x : ℝ) * min (((q - v) / u).im * σ) (((w - v) / u).im * σ) := by
      rw [← add_mul, h₀, one_mul]
      exact lt_min hqside hws
    exact hc.trans_le (add_le_add
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr hx.2))
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hx.1))
  have hz' := congrArg (· * σ) he
  rw [add_mul, mul_assoc, mul_assoc, zero_mul] at hz'
  exact hf.ne' hz'

/-- A point of the cut complement joins every nearby point on the indicated side
of the strict interior of a protected tail. The upper sector endpoint selects
the right side of its outward ray and the lower endpoint selects the left. -/
def DiskCuts.JoinsRadialSide (cuts : D.DiskCuts) (sample : ℂ) (d : G.Dart) (upper : Bool) : Prop :=
  let v := D.vertex d.vertex
  let u := cuts.innerContact d - v
  ∀ t ∈ Ioo (0 : ℝ) 1, ∃ ε > 0, ∀ w ∈ Metric.ball (AffineMap.lineMap v (cuts.innerContact d) t) ε,
    0 < ((w - v) / u).im * (if upper then -1 else 1) → JoinedIn cuts.supportᶜ sample w

/-- Choose an angular witness in each cut vertex sector that joins every point in
that sector within the quarter-radius disk.
In every replacement with the same directions and local support, the sample is to
the right of the indexed dart and to the left of its rotation successor.
It also joins nearby points on those sides throughout the two protected tails. -/
theorem DiskCuts.exists_vertex_sector_samples (cuts : D.DiskCuts)
    (hD : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {r : RotationSystem G} (hR : cuts.ClockwiseOrder r) :
    ∃ sample : G.Dart → ℂ,
      (∀ d, sample d ∈ Metric.ball (D.vertex d.vertex) (cuts.radius d.vertex / 4) \ cuts.support) ∧
      (∀ d, cuts.InVertexSector r d ((sample d - D.vertex d.vertex).arg : Real.Angle)) ∧
      (∀ {Q : PolygonalDrawing G}, Q.IsEmbedding → Q.vertex = D.vertex →
        (∀ e, Q.direction e = cuts.direction e) →
        (∀ v ∈ G.vertices, ∀ z ∈ Metric.ball (D.vertex v) (cuts.radius v / 4),
          z ∈ Q.support ↔ z ∈ cuts.support) →
        ∀ d, let face := connectedComponentIn Q.supportᶜ (sample d)
          Q.IsSegmentSideComponent (Q.segmentEnd (r.rotate d)).1
            (if (r.rotate d).2 then -1 else 1) face ∧
          Q.IsSegmentSideComponent (Q.segmentEnd d).1 (if d.2 then 1 else -1) face) ∧
      (∀ d, cuts.JoinsRadialSide (sample d) d true ∧
        cuts.JoinsRadialSide (sample d) (r.rotate d) false) ∧
      ∀ d w, dist w (D.vertex d.vertex) ∈ Ioo 0 (cuts.radius d.vertex / 4) →
        cuts.InVertexSector r d ((w - D.vertex d.vertex).arg : Real.Angle) →
        JoinedIn cuts.supportᶜ w (sample d) := by
  obtain ⟨P, hP, _, hg, _, _⟩ :=
    cuts.exists_polygonal_embedding hD hG isClosed_empty disjoint_bot_right
  have hr := (cuts.clockwiseOrder_iff_realizes_of_germ_eq hP hg).mp hR
  have exists_sample (d : G.Dart) :
      ∃ w ∈ Metric.ball (D.vertex d.vertex) (cuts.radius d.vertex / 4) \ cuts.support,
        cuts.InVertexSector r d ((w - D.vertex d.vertex).arg : Real.Angle) ∧
        (∀ {Q : PolygonalDrawing G}, Q.IsEmbedding → Q.vertex = D.vertex →
          (∀ e, Q.direction e = cuts.direction e) →
          (∀ z ∈ Metric.ball (D.vertex d.vertex) (cuts.radius d.vertex / 4),
            z ∈ Q.support ↔ z ∈ cuts.support) →
          let face := connectedComponentIn Q.supportᶜ w
          Q.IsSegmentSideComponent (Q.segmentEnd (r.rotate d)).1
            (if (r.rotate d).2 then -1 else 1) face ∧
          Q.IsSegmentSideComponent (Q.segmentEnd d).1 (if d.2 then 1 else -1) face) ∧
        cuts.JoinsRadialSide w d true ∧ cuts.JoinsRadialSide w (r.rotate d) false ∧
        ∀ x, dist x (D.vertex d.vertex) ∈ Ioo 0 (cuts.radius d.vertex / 4) →
          cuts.InVertexSector r d ((x - D.vertex d.vertex).arg : Real.Angle) →
          JoinedIn cuts.supportᶜ x w := by
    let a := r.rotate d
    have ha₀ : a.vertex = d.vertex := r.vertex_rotate d
    obtain ⟨α, β, hab, hspan, ha, hb, hgap⟩ := hr.exists_empty_sector_of_inverse_rotate a
    have hb' : P.direction d = β := by simpa only [a, Equiv.symm_apply_apply] using hb
    let R := cuts.radius d.vertex / 4
    have hRpos : 0 < R := div_pos (cuts.radius_pos _ (vertex_mem hG d)) (by norm_num)
    let z := D.vertex d.vertex
    have hwBall {ρ : ℝ} (hρ : ρ ∈ Ioo 0 R) (θ : ℝ) :
        circlePoint z ρ θ ∈ Metric.ball z (cuts.radius d.vertex / 4) := by
      have hdist : dist (circlePoint z ρ θ) z = ρ := circlePoint_mem_sphere z hρ.1.le θ
      exact hdist.trans_lt hρ.2
    have hcut {ρ θ : ℝ} (hρ : ρ ∈ Ioo 0 R) (hθ : θ ∈ Ioo α β) :
        circlePoint z ρ θ ∉ cuts.support := by
      intro hm
      let w := circlePoint z ρ θ
      have hdist : dist w z = ρ := circlePoint_mem_sphere z hρ.1.le θ
      have hne : w ≠ z := by
        intro he
        rw [he, dist_self] at hdist
        exact hρ.1.ne' hdist.symm
      have hfull : w ∈ Metric.closedBall z (cuts.radius d.vertex) := by
        apply Metric.mem_closedBall.mpr
        rw [hdist]
        have hlt := hρ.2
        change ρ < cuts.radius d.vertex / 4 at hlt
        linarith [cuts.radius_pos _ (vertex_mem hG d)]
      rcases (cuts.mem_support_iff_in_disk hG (vertex_mem hG d) hfull).mp hm
        with he | ⟨e, he, hseg⟩
      · exact hne he
      have hray : w ∈ segment ℝ z (cuts.contact e) := by
        change w ∈ segment ℝ (D.vertex e.vertex) (cuts.contact e) at hseg
        rwa [he] at hseg
      have hangle : ((w - z).arg : Real.Angle) = cuts.direction e := by
        rw [ContinuousDrawing.DiskCuts.direction, he]
        exact congrArg (fun t : ℝ => (t : Real.Angle)) (arg_sub_eq_of_mem_segment_left hray hne)
      apply hgap θ hθ e (he.trans ha₀.symm)
      exact (arg_circlePoint_sub z hρ.1 θ).symm.trans
        (hangle.trans (cuts.direction_eq_of_germ_eq hg e).symm)
    obtain ⟨ρ, hρ⟩ := exists_between hRpos
    obtain ⟨θ, hθ⟩ := exists_between hab
    have hα := (cuts.direction_eq_of_germ_eq hg a).symm.trans ha
    have hβ := (cuts.direction_eq_of_germ_eq hg d).symm.trans hb'
    have hturn : r.rotate.symm a = d := r.rotate.symm_apply_apply d
    rw [hturn] at hspan
    refine ⟨circlePoint z ρ θ, ⟨hwBall hρ θ, hcut hρ hθ⟩, ?_, ?_, ?_, ?_, ?_⟩
    · change if a = d then
        ((circlePoint z ρ θ - z).arg : Real.Angle) ≠ cuts.direction d
      else sbtw (cuts.direction a) ((circlePoint z ρ θ - z).arg : Real.Angle) (cuts.direction d)
      rw [arg_circlePoint_sub _ hρ.1]
      by_cases he : a = d
      · rw [ite_eq_left he, hβ]
        exact fun ht => hgap θ hθ d ha₀.symm (ht.trans hb'.symm)
      · rw [ite_eq_right he, hα, hβ]
        simp only [Ne.symm he, ↓reduceIte] at hspan
        exact sbtw_angle_of_lt_of_span_lt hθ.1 hθ.2 (by linarith)
    · intro Q hQ hqv hqd hqLocal
      have hdir (e : G.Dart) : Q.direction e = P.direction e :=
        (hqd e).trans (cuts.direction_eq_of_germ_eq hg e).symm
      have havoid (s : ℝ) (hs : s ∈ Ioo 0 R) (t : ℝ) (ht : t ∈ Ioo α β) :
          circlePoint (Q.vertex a.vertex) s t ∉ Q.support := by
        rw [hqv, ha₀]
        exact fun hm => hcut hs ht ((hqLocal _ (hwBall hs t)).mp hm)
      have hf := hQ.vertex_sector_side_components a d ha₀.symm hRpos hab
        ((hdir _).trans ha) ((hdir _).trans hb') havoid hρ hθ
      simpa only [hqv, ha₀] using hf
    · intro t ht
      exact cuts.joinedIn_of_near_sector_side hD hG d hab true
        ((cuts.direction_eq_of_germ_eq hg d).symm.trans hb')
        (fun _ hs _ hθ => hcut hs hθ) hρ hθ ht
    · intro t ht
      have hcut' (s : ℝ) (hs : s ∈ Ioo 0 (cuts.radius a.vertex / 4)) (u : ℝ) (hu : u ∈ Ioo α β) :
          circlePoint (D.vertex a.vertex) s u ∉ cuts.support := by
        rw [ha₀] at hs ⊢
        exact hcut hs hu
      have hρ' : ρ ∈ Ioo 0 (cuts.radius a.vertex / 4) := by rwa [ha₀]
      simpa only [a, r.vertex_rotate, z] using cuts.joinedIn_of_near_sector_side hD hG a hab false
        ((cuts.direction_eq_of_germ_eq hg a).symm.trans ha) hcut' hρ' hθ ht
    · intro x hx hxsector
      change (if a = d then _ else sbtw (cuts.direction a) _ _) at hxsector
      have hlift : ∃ τ ∈ Ioo α β, (τ : Real.Angle) = (x - z).arg := by
        by_cases he : a = d
        · simp only [he.symm, ↓reduceIte] at hspan
          have hαβ : (β : Real.Angle) = α := by
            rw [hspan, Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]
          simp only [he, ↓reduceIte, hβ, hαβ] at hxsector
          rw [hspan]
          exact exists_lift_in_open_turn hxsector
        · simp only [Ne.symm he, ↓reduceIte] at hspan
          simp only [he, ↓reduceIte, hα, hβ] at hxsector
          exact exists_lift_in_open_sector ⟨hab, hspan⟩ hxsector
      obtain ⟨τ, hτ, harg⟩ := hlift
      have hpoint : circlePoint z (dist x z) τ = x := by
        rw [dist_eq_norm, ← one_mul ‖x - z‖, circlePoint_of_arg z 1 τ harg.symm,
          one_smul, add_sub_cancel]
      rw [← hpoint]
      exact joinedIn_circle_sector cuts.support z (fun _ hs _ ht => hcut hs ht) hx hτ hρ hθ
  choose sample hs hangle hside hright hleft hsector using exists_sample
  exact ⟨sample, hs, hangle, (fun hQ hv hg hlocal d =>
    hside d hQ hv hg (hlocal _ (vertex_mem hG d))), (fun d => ⟨hright d, hleft d⟩), hsector⟩

/-- A single genus-zero rotation labels exits for every sector on any finite
family of sufficiently small circles about a vertex. For each labelled sector,
its exits join inside every ball in the family strictly containing both exits. -/
theorem IsEmbedding.exists_joined_vertex_sector_exits (h : D.IsEmbedding)
    (hG : ∀ w ∈ G.incidenceVertices, w ∈ G.vertices) {v : ℕ} (hv : v ∈ G.vertices) :
    ∃ η : RotationSystem G, η.NumericalGenusZero ∧ ∃ R > (0 : ℝ),
      ∃ x : Ioc (0 : ℝ) R → {d : G.Dart // d.vertex = v} → ℂ,
        (∀ r d, x r d ∈ Metric.sphere (D.vertex v) r.val ∩ D.support) ∧
        ∀ {ι : Type*} [Finite ι] (r : ι → Ioc (0 : ℝ) R),
          ∃ y : {d : G.Dart // d.vertex = v} → ι → ℂ,
            (∀ d i, y d i ∈ Metric.sphere (D.vertex v) (r i).val \ D.support) ∧
            (∀ d i j k, (r i).val < (r k).val → (r j).val < (r k).val →
              JoinedIn (Metric.ball (D.vertex v) (r k).val \ D.support) (y d i) (y d j)) ∧
            ∀ d i,
              let a : {d : G.Dart // d.vertex = v} :=
                ⟨η.rotate d.val, (η.vertex_rotate d.val).trans d.property⟩
              if η.rotate d.val = d.val then
                ((y d i - D.vertex v).arg : Real.Angle) ≠ (x (r i) d - D.vertex v).arg
              else sbtw ((x (r i) a - D.vertex v).arg : Real.Angle)
                ((y d i - D.vertex v).arg : Real.Angle)
                ((x (r i) d - D.vertex v).arg : Real.Angle) := by
  obtain ⟨ε, η, hε, hgenus, _, hrotation⟩ := h.exists_stable_diskCuts_rotation hG
  obtain ⟨R, hR, x, hx, hexits⟩ := h.exists_joined_vertex_circle_exits hG hv
  refine ⟨η, hgenus, R, hR, x, hx, ?_⟩
  intro ι _ r
  obtain ⟨cuts, hsmall, hcuts⟩ := hexits r ε hε
  obtain ⟨sample, hsample, hangle, _, _, _⟩ :=
    cuts.exists_vertex_sector_samples h hG (hrotation cuts hsmall)
  let DartAt := {d : G.Dart // d.vertex = v}
  let prev (d : DartAt) : DartAt := ⟨η.rotate d.val, (η.vertex_rotate d.val).trans d.property⟩
  have hexit (d : DartAt) : ∃ y : ι → ℂ,
      (∀ i, y i ∈ Metric.sphere (D.vertex v) (r i).val \ D.support) ∧
      (∀ i j k, (r i).val < (r k).val → (r j).val < (r k).val →
        JoinedIn (Metric.ball (D.vertex v) (r k).val \ D.support) (y i) (y j)) ∧
      ∀ i, if η.rotate d.val = d.val then
        ((y i - D.vertex v).arg : Real.Angle) ≠ (x (r i) d - D.vertex v).arg
      else sbtw ((x (r i) (prev d) - D.vertex v).arg : Real.Angle)
        ((y i - D.vertex v).arg : Real.Angle) ((x (r i) d - D.vertex v).arg : Real.Angle) := by
    have hz : sample d.val ∈ Metric.ball (D.vertex v) (cuts.radius v / 4) \ cuts.support := by
      simpa only [d.property] using hsample d.val
    have hclosed : sample d.val ∈ Metric.closedBall (D.vertex v) (cuts.radius v) :=
      Metric.closedBall_subset_closedBall (by linarith [cuts.radius_pos v hv])
        (Metric.ball_subset_closedBall hz.1)
    obtain ⟨y, hy, hj, ho⟩ := hcuts _ hclosed hz.2
    refine ⟨y, hy, hj, fun i => ?_⟩
    by_cases hfix : η.rotate d.val = d.val
    · rw [ite_eq_left hfix]
      intro he
      have hnorm : ‖y i - D.vertex v‖ = ‖x (r i) d - D.vertex v‖ := by
        rw [← dist_eq_norm, ← dist_eq_norm, Metric.mem_sphere.mp (hy i).1,
          Metric.mem_sphere.mp (hx (r i) d).1]
      have harg := congrArg Real.Angle.toReal he
      have heq : y i = x (r i) d := sub_left_injective (Complex.ext_norm_arg hnorm
        (by simpa only [Complex.arg_coe_angle_toReal_eq_arg] using harg))
      exact (hy i).2 (heq.symm ▸ (hx (r i) d).2)
    · rw [ite_eq_right hfix]
      have hs := hangle d.val
      rw [DiskCuts.InVertexSector, ite_eq_right hfix, d.property] at hs
      exact (ho i (prev d) d (fun he => hfix (congrArg Subtype.val he))).mp hs
  choose y hy hj hsector using hexit
  exact ⟨y, hy, hj, hsector⟩

private theorem DiskCuts.join_sample_of_tail_hit (cuts : D.DiskCuts)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) {r : RotationSystem G}
    {sample : G.Dart → ℂ}
    (hsample : ∀ d, cuts.JoinsRadialSide (sample d) d true ∧
      cuts.JoinsRadialSide (sample d) (r.rotate d) false)
    {p : ℝ → ℂ} (hp : Continuous p) {s : ℝ} (hs : 0 < s)
    (hprefix : ∀ t ∈ Ico 0 s, p t ∉ cuts.support)
    (d : G.Dart) {t : ℝ} (ht : t ∈ Ioo 0 1)
    (he : p s = AffineMap.lineMap (D.vertex d.vertex) (cuts.innerContact d) t) :
    ∃ a, JoinedIn cuts.supportᶜ (p 0) (sample a) := by
  let a := r.rotate.symm d
  have hl := (hsample a).2
  have hrotate : r.rotate a = d := r.rotate.apply_symm_apply d
  rw [hrotate] at hl
  obtain ⟨R, hR, hright⟩ := (hsample d).1 t ht
  obtain ⟨S, hS, hleft⟩ := hl t ht
  obtain ⟨δ, hδ, hline⟩ := exists_ball_subset_segment_of_im_eq_zero
    (cuts.innerContact_ne_vertex d (vertex_mem hG d)).symm ht
  let ρ := min δ (min R S)
  have hρ : 0 < ρ := lt_min hδ (lt_min hR hS)
  obtain ⟨w, hw, hj⟩ := hp.exists_joinedIn_near_end hs hprefix
    (U := Metric.ball (p s) ρ) Metric.isOpen_ball (Metric.mem_ball_self hρ)
  rw [he] at hw
  let side := ((w - D.vertex d.vertex) / (cuts.innerContact d - D.vertex d.vertex)).im
  have hside : side ≠ 0 := fun h =>
    hj.target_mem (cuts.innerSegment_subset_support d
      (hline w (Metric.ball_subset_ball (min_le_left _ _) hw) h))
  rcases lt_or_gt_of_ne hside with h | h
  · exact ⟨d, hj.trans (hright w
      (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hw)
      (by simpa only [↓reduceIte, mul_neg_one, neg_pos] using h)).symm⟩
  · exact ⟨a, hj.trans (hleft w
      (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hw)
      (by simpa only [Bool.false_eq_true, ↓reduceIte, mul_one] using h)).symm⟩

private theorem DiskCuts.join_sample_near_middlePath (cuts : D.DiskCuts)
    (hD : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {r : RotationSystem G} {sample : G.Dart → ℂ}
    (hsample : ∀ d, cuts.JoinsRadialSide (sample d) d true ∧
      cuts.JoinsRadialSide (sample d) (r.rotate d) false) (e : Fin G.edges.length) :
    ∃ U : Set ℂ, IsOpen U ∧ range (cuts.middlePath e) ⊆ U ∧
      ∀ w ∈ U, w ∉ cuts.support → ∃ a, JoinedIn cuts.supportᶜ w (sample a) := by
  let A := range (cuts.middlePath e)
  obtain ⟨ε, hε, hvertex, htrim, hradial, hconn, _⟩ := cuts.exists_thickening_middlePath hD hG e
  let U := Metric.thickening ε A
  have hU : IsOpen U := Metric.isOpen_thickening
  have hAU : A ⊆ U := Metric.self_subset_thickening hε A
  let d : G.Dart := (e, false)
  let f : ℝ →ᵃ[ℝ] ℂ := AffineMap.lineMap (D.vertex d.vertex) (cuts.innerContact d)
  have hf : Continuous f := AffineMap.lineMap_continuous
  have hf1 : f 1 ∈ U := by
    change AffineMap.lineMap _ _ (1 : ℝ) ∈ U
    rw [AffineMap.lineMap_apply_one]
    exact hAU (cuts.innerContact_mem_range_middlePath e false)
  have hcl : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact ⟨zero_le_one, le_rfl⟩
  obtain ⟨t, htU, ht⟩ := mem_closure_iff.mp hcl (f ⁻¹' U) (hU.preimage hf) hf1
  have htTail : f t ∈ cuts.innerSegment d := lineMap_mem_segment ℝ _ _ ⟨ht.1.le, ht.2.le⟩
  have htA : f t ∉ A := by
    intro hA
    have he := (cuts.eq_innerContact_of_mem_middlePath_innerSegment hD hG hA htTail).2
    have hf1' : f 1 = cuts.innerContact d := AffineMap.lineMap_apply_one _ _
    exact ht.2.ne (AffineMap.lineMap_injective ℝ
      (cuts.innerContact_ne_vertex d (vertex_mem hG d)).symm (he.trans hf1'.symm))
  refine ⟨U, hU, hAU, fun w hw havoid => ?_⟩
  have hwA : w ∉ A := fun hA => havoid (cuts.range_middlePath_subset_support e hA)
  obtain ⟨γ, hγ⟩ := hconn.joinedIn w ⟨hw, hwA⟩ (f t) ⟨htU, htA⟩
  have h0 : γ.extend 0 ∉ cuts.support := by rwa [γ.extend_zero]
  have h1 : γ.extend 1 ∈ cuts.support := by
    rw [γ.extend_one]
    exact cuts.innerSegment_subset_support d htTail
  obtain ⟨s, hs, hhit, hprefix⟩ := γ.continuous_extend.exists_first_mem_closed zero_le_one
    cuts.isCompact_support.isClosed h0 h1
  have hsU : γ.extend s ∈ U \ A := by
    rw [Path.extend_apply _ ⟨hs.1.le, hs.2⟩]
    exact hγ _
  have htTail' : ∃ side : Bool, γ.extend s ∈ cuts.innerSegment (e, side) := by
    rcases cuts.inter_support_subset_middlePath_union_innerSegments e hvertex htrim hradial
        ⟨hsU.1, hhit⟩ with hA | hfalse | htrue
    · exact (hsU.2 hA).elim
    · exact ⟨false, hfalse⟩
    · exact ⟨true, htrue⟩
  obtain ⟨side, hnear⟩ := htTail'
  let b : G.Dart := (e, side)
  have hopen : γ.extend s ∈ openSegment ℝ (D.vertex b.vertex) (cuts.innerContact b) := by
    apply mem_openSegment_of_ne_left_right _ _ hnear
    · intro he
      exact hvertex _ (vertex_mem hG b) (he.symm ▸ hsU.1)
    · intro he
      exact hsU.2 (he ▸ cuts.innerContact_mem_range_middlePath e side)
  rw [openSegment_eq_image_lineMap] at hopen
  obtain ⟨u, hu, he⟩ := hopen
  obtain ⟨a, ha⟩ :=
    cuts.join_sample_of_tail_hit hG hsample γ.continuous_extend hs.1 hprefix b hu he.symm
  exact ⟨a, γ.extend_zero ▸ ha⟩

private theorem DiskCuts.exists_joinedIn_sample (cuts : D.DiskCuts)
    (hD : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {r : RotationSystem G} {sample : G.Dart → ℂ}
    (hsample : ∀ d, cuts.JoinsRadialSide (sample d) d true ∧
      cuts.JoinsRadialSide (sample d) (r.rotate d) false)
    (hE : G.edges ≠ []) (w : ℂ) (hw : w ∉ cuts.support) :
    ∃ d, JoinedIn cuts.supportᶜ w (sample d) := by
  let V := D.vertex '' {v | v ∈ G.vertices}
  let d : G.Dart := (⟨0, List.length_pos_iff.mpr hE⟩, false)
  let f : ℝ →ᵃ[ℝ] ℂ := AffineMap.lineMap (D.vertex d.vertex) (cuts.innerContact d)
  let q := f (1 / 2)
  have hq : q ∈ cuts.innerSegment d := lineMap_mem_segment ℝ _ _ ⟨by norm_num, by norm_num⟩
  have hqV : q ∈ Vᶜ := by
    rintro ⟨v, hv, hve⟩
    by_cases he : d.vertex = v
    · have h₀ : f 0 = D.vertex d.vertex := AffineMap.lineMap_apply_zero _ _
      have hq₀ : f (1 / 2) = f 0 :=
        hve.symm.trans ((congrArg D.vertex he.symm).trans h₀.symm)
      have hz := AffineMap.lineMap_injective ℝ
        (cuts.innerContact_ne_vertex d (vertex_mem hG d)).symm hq₀
      norm_num at hz
    · have hqDisk := cuts.radialSegment_subset_disk d (vertex_mem hG d)
        (cuts.innerSegment_subset_radialSegment d hq)
      exact Set.disjoint_left.mp (cuts.disks_disjoint _ (vertex_mem hG d) _ hv he) hqDisk
        (hve ▸ Metric.mem_closedBall_self (cuts.radius_pos _ hv).le)
  have hV : V.Finite := G.vertices.finite_toSet.image D.vertex
  have hcomp := hV.countable.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)
  obtain ⟨p, hp⟩ := hcomp.joinedIn w (fun h => hw (.inl (.inl h))) q hqV
  have h0 : p.extend 0 ∉ cuts.support := by rwa [p.extend_zero]
  have h1 : p.extend 1 ∈ cuts.support := by
    rw [p.extend_one]
    exact cuts.innerSegment_subset_support d hq
  obtain ⟨s, hs, hhit, hprefix⟩ := p.continuous_extend.exists_first_mem_closed zero_le_one
    cuts.isCompact_support.isClosed h0 h1
  have hsV : p.extend s ∉ V := by
    rw [Path.extend_apply _ ⟨hs.1.le, hs.2⟩]
    exact hp _
  rcases cuts.mem_support_cases hG hhit with hV | ⟨e, he⟩ | ⟨b, hb⟩
  · exact (hsV hV).elim
  · obtain ⟨U, hU, hAU, hj⟩ := cuts.join_sample_near_middlePath hD hG hsample e
    obtain ⟨x, hx, hwx⟩ := p.continuous_extend.exists_joinedIn_near_end hs.1 hprefix hU (hAU he)
    obtain ⟨a, hxa⟩ := hj x hx hwx.target_mem
    exact ⟨a, p.extend_zero ▸ hwx.trans hxa⟩
  · rw [openSegment_eq_image_lineMap] at hb
    obtain ⟨t, ht, htEq⟩ := hb
    obtain ⟨a, ha⟩ := cuts.join_sample_of_tail_hit hG hsample p.continuous_extend hs.1 hprefix
      b ht htEq.symm
    exact ⟨a, p.extend_zero ▸ ha⟩

-- Use germ cuts of the polygonal drawing to find a side in each complementary component.
private theorem polygonal_side_samples_cover {Q : PolygonalDrawing G} (hQ : Q.IsEmbedding)
    {r : RotationSystem G} (hqR : Q.Realizes r)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {sample : G.Dart → ℂ} (hmem : ∀ d, sample d ∉ Q.support)
    (hsides : ∀ d, Q.IsSegmentSideComponent (Q.segmentEnd d).1
      (if d.2 then (1 : ℝ) else -1) (connectedComponentIn Q.supportᶜ (sample d)))
    (hE : G.edges ≠ []) (z : ℂ) (hz : z ∉ Q.support) :
    ∃ d, JoinedIn Q.supportᶜ z (sample d) := by
  obtain ⟨cuts, hcontact, hsupport⟩ := hQ.exists_diskCuts_along_germs hG
  have hdir := cuts.direction_eq_of_contact_eq hcontact
  have hclock : cuts.ClockwiseOrder r := by
    simpa only [DiskCuts.ClockwiseOrder, hdir] using hqR.clockwise
  obtain ⟨s, _, _, hstable, hradial, _⟩ :=
    cuts.exists_vertex_sector_samples hQ.toContinuousDrawing hG hclock
  obtain ⟨d, hd⟩ := cuts.exists_joinedIn_sample hQ.toContinuousDrawing hG hradial hE z
    (hsupport.symm ▸ hz)
  rw [hsupport] at hd
  have hlocal v (_ : v ∈ G.vertices) w
      (_ : w ∈ Metric.ball (Q.toContinuousDrawing.vertex v) (cuts.radius v / 4)) :
      w ∈ Q.support ↔ w ∈ cuts.support := hsupport.symm ▸ Iff.rfl
  have hside := (hstable hQ Q.toContinuousDrawing_vertex.symm hdir hlocal d).2
  have hsign : (if d.2 then (1 : ℝ) else -1) ≠ 0 := by cases h : d.2 <;> norm_num [h]
  have he := hQ.segment_side_component_unique _ hsign hside (hsides d)
  exact ⟨d, (Q.isCompact_support.isClosed.isOpen_compl.joinedIn_iff_connectedComponentIn_eq
    hz (hmem d)).mpr (hd.connectedComponentIn_eq.trans he)⟩

private theorem DiskCuts.exists_polygonal_embedding_with_samples (cuts : D.DiskCuts)
    (hD : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {r : RotationSystem G} (hR : cuts.ClockwiseOrder r) :
    ∃ (Q : PolygonalDrawing G) (sample : G.Dart → ℂ),
      Q.IsEmbedding ∧ Q.vertex = D.vertex ∧ Q.Realizes r ∧
      (∀ d, sample d ∈ Metric.ball (D.vertex d.vertex) (cuts.radius d.vertex / 4) \ cuts.support) ∧
      (∀ d, sample d ∉ Q.support) ∧
      (∀ d, Q.IsSegmentSideComponent (Q.segmentEnd d).1 (if d.2 then 1 else -1)
        (connectedComponentIn Q.supportᶜ (sample d))) ∧
      (∀ d e, JoinedIn cuts.supportᶜ (sample d) (sample e) ↔
        JoinedIn Q.supportᶜ (sample d) (sample e)) ∧
      (∀ d w, dist w (D.vertex d.vertex) ∈ Ioo 0 (cuts.radius d.vertex / 4) →
        cuts.InVertexSector r d ((w - D.vertex d.vertex).arg : Real.Angle) →
        JoinedIn cuts.supportᶜ w (sample d)) ∧
      (G.edges ≠ [] → ∀ z ∉ cuts.support, ∃ d, JoinedIn cuts.supportᶜ z (sample d)) := by
  obtain ⟨sample, hs, _, hstable, hradial, hsector⟩ := cuts.exists_vertex_sector_samples hD hG hR
  let K := range sample
  have hK : IsClosed K := (finite_range sample).isClosed
  have havoid : Disjoint cuts.support K := by
    apply Set.disjoint_left.mpr
    rintro _ hz ⟨d, rfl⟩
    exact (hs d).2 hz
  obtain ⟨Q, hQ, hqv, hqg, hdisj, hjoin, hqLocal⟩ :=
    cuts.exists_polygonal_embedding_preserving_joins_on_closed hD hG hK havoid
  have hqR := (cuts.clockwiseOrder_iff_realizes_of_germ_eq hQ hqg).mp hR
  exact ⟨Q, sample, hQ, hqv, hqR, hs,
    (fun d hm => Set.disjoint_left.mp hdisj hm (mem_range_self d)),
    (fun d => (hstable hQ hqv (cuts.direction_eq_of_germ_eq hqg) hqLocal d).2),
    (fun d e => (hjoin _ (mem_range_self d) _ (mem_range_self e)).symm),
    hsector, cuts.exists_joinedIn_sample hD hG hradial⟩

/-- A polygonal replacement identifies all complementary components of the cut drawing.
Every matched pair shares a dart sample. At each dart, the matched polygonal component
is the component on the corresponding directed side of every segment of its edge. -/
theorem DiskCuts.exists_polygonal_embedding_with_complement_equiv (cuts : D.DiskCuts)
    (hD : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {r : RotationSystem G} (hR : cuts.ClockwiseOrder r) (hE : G.edges ≠ []) :
    ∃ (Q : PolygonalDrawing G), Q.IsEmbedding ∧ Q.vertex = D.vertex ∧ Q.Realizes r ∧
      ∃ (sample : G.Dart → ℂ) (hs : ∀ d, sample d ∉ cuts.support)
        (E : {C : Set ℂ | ∃ z ∉ cuts.support, connectedComponentIn cuts.supportᶜ z = C} ≃
          {C : Set ℂ | ∃ z ∉ Q.support, connectedComponentIn Q.supportᶜ z = C}),
        (∀ C, ∃ d, connectedComponentIn cuts.supportᶜ (sample d) = C.val ∧
          connectedComponentIn Q.supportᶜ (sample d) = (E C).val) ∧
        (∀ d w, dist w (D.vertex d.vertex) ∈ Ioo 0 (cuts.radius d.vertex / 4) →
          cuts.InVertexSector r d ((w - D.vertex d.vertex).arg : Real.Angle) →
          JoinedIn cuts.supportᶜ w (sample d)) ∧
        ∀ d (i : Fin (Q.route d.1).segments),
          Q.IsSegmentSideComponent ⟨d.1, i⟩ (if d.2 then 1 else -1)
            (E ⟨_, sample d, hs d, rfl⟩).val := by
  obtain ⟨Q, sample, hQ, hqv, hqR, hs, hmem, hsides, hjoin, hsector, hcover⟩ :=
    cuts.exists_polygonal_embedding_with_samples hD hG hR
  have hcut (d : G.Dart) := (hs d).2
  obtain ⟨E, hEshared, hmatch⟩ := IsOpen.exists_componentEquiv_of_shared_points
    (S := range sample) cuts.isCompact_support.isClosed.isOpen_compl
    Q.isCompact_support.isClosed.isOpen_compl
    (by rintro _ ⟨d, rfl⟩; exact hcut d) (by rintro _ ⟨d, rfl⟩; exact hmem d)
    (fun z hz => by
      obtain ⟨d, hd⟩ := hcover hE z hz
      exact ⟨sample d, mem_range_self d, hd⟩)
    (fun z hz => by
      obtain ⟨d, hd⟩ := polygonal_side_samples_cover hQ hqR hG hmem hsides hE z hz
      exact ⟨sample d, mem_range_self d, hd⟩)
    (by rintro _ ⟨d, rfl⟩ _ ⟨e, rfl⟩; exact hjoin d e)
  refine ⟨Q, hQ, hqv, hqR, sample, hcut, E, (fun C => ?_), hsector, fun d i => ?_⟩
  · obtain ⟨_, ⟨d, rfl⟩, hC, hP⟩ := hEshared C
    exact ⟨d, hC, hP⟩
  · let C : {C : Set ℂ | ∃ z ∉ cuts.support, connectedComponentIn cuts.supportᶜ z = C} :=
      ⟨_, sample d, hcut d, rfl⟩
    have hm := (hmatch C (sample d) (mem_range_self d)).mp (mem_connectedComponentIn (hcut d))
    obtain ⟨z, _, hz⟩ := (E C).property
    have hq : connectedComponentIn Q.supportᶜ (sample d) = (E C).val :=
      (connectedComponentIn_eq (hz.symm ▸ hm)).symm.trans hz
    have hsign : (if d.2 then (1 : ℝ) else -1) ≠ 0 := by cases h : d.2 <;> norm_num [h]
    obtain ⟨comp, hcomp⟩ := hQ.exists_component_along_route_side d.1 d.2
    have heq := hQ.segment_side_component_unique _ hsign (hsides d) (hcomp _)
    change Q.IsSegmentSideComponent ⟨d.1, i⟩ (if d.2 then 1 else -1) (E C).val
    rw [← hq, heq]
    exact hcomp i

/-- For the rotation read from the disk contacts, choose a fixed sample in the cut
complement beside each protected dart segment. Within each graph component, two
samples belong to the same complement component exactly when their darts are in
the same face orbit. If there is an edge, every complement component has
a sample. -/
theorem DiskCuts.exists_complement_samples_same_face_iff (cuts : D.DiskCuts)
    (hD : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {r : RotationSystem G} (hR : cuts.ClockwiseOrder r) :
    ∃ sample : G.Dart → ℂ,
      (∀ d, sample d ∈ Metric.ball (D.vertex d.vertex) (cuts.radius d.vertex / 4) \ cuts.support) ∧
      (∀ d e, RotationCertificate.SameComponent G d.vertex e.vertex →
        (connectedComponentIn cuts.supportᶜ (sample d) =
          connectedComponentIn cuts.supportᶜ (sample e) ↔ r.faceNext.SameCycle d e)) ∧
      (G.edges ≠ [] → ∀ w ∉ cuts.support, ∃ d, JoinedIn cuts.supportᶜ w (sample d)) := by
  obtain ⟨Q, sample, hQ, _, hqR, hs, hmem, hsides, hjoin, _, hcover⟩ :=
    cuts.exists_polygonal_embedding_with_samples hD hG hR
  obtain ⟨comp, hcomp, horbit⟩ := hQ.exists_dart_components_sameFace_iff hqR hG
  have hlabel (d : G.Dart) : connectedComponentIn Q.supportᶜ (sample d) = comp d := by
    have hsign : (if d.2 then (1 : ℝ) else -1) ≠ 0 := by cases h : d.2 <;> norm_num [h]
    exact hQ.segment_side_component_unique _ hsign (hsides d) (hcomp d _)
  refine ⟨sample, hs, fun d e hde => ?_, hcover⟩
  have horb := horbit d e hde
  rw [← hlabel d, ← hlabel e] at horb
  have hcut := cuts.isCompact_support.isClosed.isOpen_compl.joinedIn_iff_connectedComponentIn_eq
    (hs d).2 (hs e).2
  have hpoly := Q.isCompact_support.isClosed.isOpen_compl.joinedIn_iff_connectedComponentIn_eq
    (hmem d) (hmem e)
  exact hcut.symm.trans ((hjoin d e).trans (hpoly.trans horb))

/-- With at least one edge, the face orbits of the disk-contact rotation
surject onto the components of the cut complement. Orbits in a single graph
component have distinct images when they differ. -/
theorem DiskCuts.exists_face_map_complement (cuts : D.DiskCuts)
    (hD : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {r : RotationSystem G} (hR : cuts.ClockwiseOrder r) (hE : G.edges ≠ []) :
    ∃ f : r.Face → {C : Set ℂ | ∃ z ∉ cuts.support, connectedComponentIn cuts.supportᶜ z = C},
      Function.Surjective f ∧ ∀ d e, RotationCertificate.SameComponent G d.vertex e.vertex →
        (f (Quotient.mk _ d) = f (Quotient.mk _ e) ↔ r.faceNext.SameCycle d e) := by
  obtain ⟨sample, hs, horbit, hcover⟩ := cuts.exists_complement_samples_same_face_iff hD hG hR
  let comp (d : G.Dart) := connectedComponentIn cuts.supportᶜ (sample d)
  let f : r.Face → {C : Set ℂ | ∃ z ∉ cuts.support, connectedComponentIn cuts.supportᶜ z = C} :=
    Quotient.lift (fun d => ⟨comp d, sample d, (hs d).2, rfl⟩)
      (fun d e he => Subtype.ext ((horbit d e (r.sameComponent_of_sameFace hG he)).mpr he))
  refine ⟨f, ?_, fun d e hde => ?_⟩
  · rintro ⟨C, z, hz, rfl⟩
    obtain ⟨d, hd⟩ := hcover hE z hz
    exact ⟨Quotient.mk _ d, Subtype.ext hd.connectedComponentIn_eq.symm⟩
  · exact ⟨fun he => (horbit d e hde).mp (congrArg Subtype.val he),
      fun he => congrArg f (Quotient.sound he)⟩

/-- For a connected graph with an edge, the face orbits of its disk-contact
rotation are in bijection with the components of the cut complement. -/
theorem DiskCuts.exists_face_equiv_complement (cuts : D.DiskCuts)
    (hD : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {r : RotationSystem G} (hR : cuts.ClockwiseOrder r) (hconn : G.induced.Preconnected)
    (hE : G.edges ≠ []) :
    Nonempty
      (r.Face ≃ {C : Set ℂ | ∃ z ∉ cuts.support, connectedComponentIn cuts.supportᶜ z = C}) := by
  obtain ⟨f, hsurj, horbit⟩ := cuts.exists_face_map_complement hD hG hR hE
  have hinj : Function.Injective f := by
    intro a b
    refine Quotient.inductionOn₂ a b fun d e he => ?_
    have hde : RotationCertificate.SameComponent G d.vertex e.vertex :=
      ⟨vertex_mem hG d, vertex_mem hG e, hconn _ _⟩
    exact Quotient.sound ((horbit d e hde).mp he)
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩⟩

/-- A polygonal replacement realizes the common rotation of sufficiently small
radial cuts and matches every component of the original complement. For a finite
family of complement access paths, one radius bound fixes all their last-contact
sectors. Each selected dart's face orbit maps to its access path's original
complement component. Distinct face orbits of one graph component have distinct
images. -/
theorem IsEmbedding.exists_original_face_map_with_polygonal_sides (hD : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (hE : G.edges ≠ [])
    {ι : Type*} [Finite ι] (a : ι → G.Dart) (x : ι → ℂ)
    (p : ∀ i, Path (D.vertex (a i).vertex) (x i))
    (hp : ∀ i (t : unitInterval), t ≠ 0 → p i t ∉ D.support) :
    ∃ (ε : ℝ) (cuts : D.DiskCuts) (r : RotationSystem G) (Q : PolygonalDrawing G)
      (d : ι → G.Dart), 0 < ε ∧ (∀ v ∈ G.vertices, cuts.radius v < ε) ∧
      (∀ C : D.DiskCuts, (∀ v ∈ G.vertices, C.radius v < ε) → C.ClockwiseOrder r) ∧
      r.NumericalGenusZero ∧ Q.IsEmbedding ∧ Q.vertex = D.vertex ∧ Q.Realizes r ∧
      (∀ i, (d i).vertex = (a i).vertex) ∧
      (∀ C : D.DiskCuts, (∀ v ∈ G.vertices, C.radius v < ε) →
        ∀ i, ∃ t : unitInterval,
          p i t ∈ Metric.sphere (D.vertex (a i).vertex) (C.radius (a i).vertex) ∧
          (∀ u : unitInterval, t < u →
            C.radius (a i).vertex < dist (p i u) (D.vertex (a i).vertex)) ∧
          C.InVertexSector r (d i) ((p i t - D.vertex (a i).vertex).arg : Real.Angle)) ∧
      let A := {C : Set ℂ | ∃ z ∉ D.support, connectedComponentIn D.supportᶜ z = C}
      let B := {C : Set ℂ | ∃ z ∉ Q.support, connectedComponentIn Q.supportᶜ z = C}
      ∃ (f : r.Face → A) (E : A ≃ B), Function.Surjective f ∧
        (∀ b c, RotationCertificate.SameComponent G b.vertex c.vertex →
          (f (Quotient.mk _ b) = f (Quotient.mk _ c) ↔ r.faceNext.SameCycle b c)) ∧
        (∀ b (j : Fin (Q.route b.1).segments),
          Q.IsSegmentSideComponent ⟨b.1, j⟩ (if b.2 then 1 else -1)
            (E (f (Quotient.mk _ b))).val) ∧
        ∀ i, (f (Quotient.mk _ (d i))).val = connectedComponentIn D.supportᶜ (x i) := by
  obtain ⟨ε₀, r, hε₀, hgenus, _, hrotation⟩ := hD.exists_stable_diskCuts_rotation hG
  obtain ⟨ε, d, hε, hεle, hd, hsectors⟩ :=
    hD.exists_stable_access_vertexSectors hG hε₀ hrotation a p hp
  have hxD (i : ι) : x i ∉ D.support := by simpa only [(p i).target] using hp i 1 one_ne_zero
  have hKvertex (v : ℕ) (hv : v ∈ G.vertices) : D.vertex v ∉ range x := by
    rintro ⟨i, he⟩
    apply hxD i
    rw [he]
    exact Or.inl ⟨v, hv, rfl⟩
  obtain ⟨cuts, E₁, W, _, hneighborhood, _, hKW, _, hWmatch, _, _, _, _⟩ :=
    hD.exists_diskCuts_preserving_frontiers hG hε (finite_range x).isClosed hKvertex
  have hsmall v hv := (hneighborhood v hv).1.trans_le (hneighborhood v hv).2
  have hstable (C : D.DiskCuts) (hC : ∀ v ∈ G.vertices, C.radius v < ε) :=
    hrotation C (fun v hv => (hC v hv).trans_le hεle)
  have hR := hstable cuts hsmall
  obtain ⟨Q, hQ, hqv, hqR, sample, hs, E₂, hshared, hsector, hside⟩ :=
    cuts.exists_polygonal_embedding_with_complement_equiv hD hG hR hE
  let cutComponent (d : G.Dart) :
      {C : Set ℂ | ∃ z ∉ cuts.support, connectedComponentIn cuts.supportᶜ z = C} :=
    ⟨_, sample d, hs d, rfl⟩
  obtain ⟨comp, hcomp, horbit⟩ := hQ.exists_dart_components_sameFace_iff hqR hG
  have hlabel (d : G.Dart) : (E₂ (cutComponent d)).val = comp d := by
    have hsign : (if d.2 then (1 : ℝ) else -1) ≠ 0 := by cases h : d.2 <;> norm_num [h]
    exact hQ.segment_side_component_unique ⟨d.1, 0⟩ hsign (hside d 0) (hcomp d 0)
  have heq (d e : G.Dart) : cutComponent d = cutComponent e ↔ comp d = comp e := by
    rw [← hlabel d, ← hlabel e]
    exact ⟨congrArg (fun C => (E₂ C).val), fun h => E₂.injective (Subtype.ext h)⟩
  let f : r.Face → {C : Set ℂ | ∃ z ∉ D.support, connectedComponentIn D.supportᶜ z = C} :=
    Quotient.lift (E₁.symm ∘ cutComponent)
      (fun d e h => congrArg E₁.symm ((heq d e).mpr
        ((horbit d e (r.sameComponent_of_sameFace hG h)).mpr h)))
  refine ⟨ε, cuts, r, Q, d, hε, hsmall, hstable, hgenus, hQ, hqv, hqR, hd, ?_,
    f, E₁.trans E₂, ?_, ?_, ?_, ?_⟩
  · intro C hC i
    obtain ⟨t, ht, htail, _, hangle⟩ := hsectors C hC i
    exact ⟨t, ht, htail, hangle⟩
  · intro C
    obtain ⟨d, hd, _⟩ := hshared (E₁ C)
    have he : cutComponent d = E₁ C := Subtype.ext hd
    exact ⟨Quotient.mk _ d, (congrArg E₁.symm he).trans (E₁.symm_apply_apply C)⟩
  · intro d e hde
    change E₁.symm (cutComponent d) = E₁.symm (cutComponent e) ↔ r.faceNext.SameCycle d e
    exact (E₁.symm.injective.eq_iff).trans ((heq d e).trans (horbit d e hde))
  · intro d i
    change Q.IsSegmentSideComponent ⟨d.1, i⟩ (if d.2 then 1 else -1)
      (E₂ (E₁ (E₁.symm (cutComponent d)))).val
    rw [Equiv.apply_symm_apply]
    exact hside d i
  · intro i
    obtain ⟨t, ht, _, hray, hangle⟩ := hsectors cuts hsmall i
    have hv := vertex_mem hG (a i)
    let z := D.vertex (a i).vertex
    let w := AffineMap.lineMap z (p i t) (1 / 8 : ℝ)
    have hw : dist w z = (1 / 8) * cuts.radius (a i).vertex := by
      change dist (AffineMap.lineMap z (p i t) (1 / 8 : ℝ)) z = _
      rw [dist_lineMap_left, dist_comm z, Metric.mem_sphere.mp ht]
      norm_num
    have hdisk : dist w z ∈ Ioo 0 (cuts.radius (a i).vertex / 4) := by
      rw [hw]
      constructor <;> linarith [cuts.radius_pos _ hv]
    have harg : (w - z).arg = (p i t - z).arg := by
      change ((AffineMap.lineMap z (p i t) (1 / 8 : ℝ)) - z).arg = _
      rw [AffineMap.lineMap_apply_module', add_sub_cancel_right, Complex.real_smul,
        Complex.arg_ofReal_mul (by norm_num : (0 : ℝ) < 1 / 8)]
    have hangle' : cuts.InVertexSector r (d i) ((w - D.vertex (d i).vertex).arg : Real.Angle) := by
      rw [hd i]
      change cuts.InVertexSector r (d i) ((w - z).arg : Real.Angle)
      rw [harg]
      exact hangle
    have hxsample : JoinedIn cuts.supportᶜ (x i) (sample (d i)) :=
      (hray (1 / 8) (by constructor <;> norm_num)).trans
        (hsector (d i) w (by simpa only [hd i, z] using hdisk) hangle')
    let C := (⟨_, x i, hxD i, rfl⟩ : {C : Set ℂ | ∃ z ∉ D.support,
      connectedComponentIn D.supportᶜ z = C})
    have hxmatch : x i ∈ (E₁ C).val := by
      have hm : x i ∈ C.val ∩ W := ⟨mem_connectedComponentIn (hxD i), hKW (mem_range_self i)⟩
      rw [hWmatch C] at hm
      exact hm.1
    obtain ⟨y, _, hy⟩ := (E₁ C).property
    have he : cutComponent (d i) = E₁ C := Subtype.ext
      (hxsample.connectedComponentIn_eq.symm.trans
        ((connectedComponentIn_eq (hy.symm ▸ hxmatch)).symm.trans hy))
    change (E₁.symm (cutComponent (d i))).val = C.val
    rw [he, E₁.symm_apply_apply]

/-- The face orbits of a disk-contact rotation cover the components of the
original complement. Different orbits of a single graph component map to
different components of the original complement. -/
theorem IsEmbedding.exists_original_face_map (hD : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (hE : G.edges ≠ []) :
    ∃ (cuts : D.DiskCuts) (r : RotationSystem G)
      (f : r.Face → {C : Set ℂ | ∃ z ∉ D.support, connectedComponentIn D.supportᶜ z = C}),
      cuts.ClockwiseOrder r ∧ Function.Surjective f ∧
        ∀ d e, RotationCertificate.SameComponent G d.vertex e.vertex →
          (f (Quotient.mk _ d) = f (Quotient.mk _ e) ↔ r.faceNext.SameCycle d e) := by
  obtain ⟨_, cuts, r, _, _, _, hsmall, hstable, _, _, _, _, _, _, f, _, hsurj, horbit, _, _⟩ :=
    hD.exists_original_face_map_with_polygonal_sides hG hE
      (fun i : Fin 0 => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
  exact ⟨cuts, r, f, hstable cuts hsmall, hsurj, horbit⟩

/-- If the graph has an edge, the original drawing has finitely many complementary
components, with cardinality at most the number of darts. -/
theorem IsEmbedding.finite_compl_components
    (hD : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (hE : G.edges ≠ []) :
    let C := {C : Set ℂ | ∃ z ∉ D.support, connectedComponentIn D.supportᶜ z = C}
    Finite C ∧ Nat.card C ≤ Nat.card G.Dart := by
  obtain ⟨_, r, f, _, hsurj, _⟩ := hD.exists_original_face_map hG hE
  exact ⟨Finite.of_surjective f hsurj, (Nat.card_le_card_of_surjective f hsurj).trans
    (Nat.card_le_card_of_surjective (Quotient.mk _ : G.Dart → r.Face) Quotient.mk_surjective)⟩

/-- A choice of disk cuts represents every component of the original complement
in distinct components of the cut complement, with a common point witnessing
each original and cut component pair. -/
theorem IsEmbedding.exists_diskCuts_with_complement_embedding
    (hD : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) :
    ∃ (cuts : D.DiskCuts)
      (f : {C : Set ℂ | ∃ z ∉ D.support, connectedComponentIn D.supportᶜ z = C} ↪
        {C : Set ℂ | ∃ z ∉ cuts.support, connectedComponentIn cuts.supportᶜ z = C}),
      ∀ C, ∃ z ∉ D.support, z ∉ cuts.support ∧
        connectedComponentIn D.supportᶜ z = C.val ∧
        connectedComponentIn cuts.supportᶜ z = (f C).val := by
  obtain ⟨cuts, e, _, he⟩ := hD.exists_diskCuts_complementEquiv hG zero_lt_one
  exact ⟨cuts, e.toEmbedding, he⟩

/-- Euler's formula for the complementary components of a continuous
embedding of a connected graph with at least one edge. -/
theorem IsEmbedding.compl_components_euler
    (hD : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (hconn : G.induced.Preconnected) (hE : G.edges ≠ []) :
    let C := {C : Set ℂ | ∃ z ∉ D.support, connectedComponentIn D.supportᶜ z = C}
    G.vertices.toFinset.card + Nat.card C = G.edges.length + 2 := by
  obtain ⟨cuts, e, _, _⟩ := hD.exists_diskCuts_complementEquiv hG zero_lt_one
  obtain ⟨r, hgenus, hR⟩ := cuts.exists_rotation hD hG
  obtain ⟨f⟩ := cuts.exists_face_equiv_complement hD hG hR hconn hE
  have hc : ∀ u ∈ G.vertices, ∀ v ∈ G.vertices, RotationCertificate.SameComponent G u v :=
    fun u hu v hv => ⟨hu, hv, hconn ⟨u, hu⟩ ⟨v, hv⟩⟩
  let d : G.Dart := (⟨0, List.length_pos_iff.mpr hE⟩, false)
  have hEuler := (r.numericalGenusZero_iff_connected_euler hG hc d).mp hgenus
  rwa [Nat.card_congr (f.trans e.symm)] at hEuler

/-- For a connected embedded graph with an edge, the Euler face count bounds
the number of components of the original complement. -/
theorem IsEmbedding.compl_components_euler_bound
    (hD : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (hconn : G.induced.Preconnected) (hE : G.edges ≠ []) :
    let C := {C : Set ℂ | ∃ z ∉ D.support, connectedComponentIn D.supportᶜ z = C}
    G.vertices.toFinset.card + Nat.card C ≤ G.edges.length + 2 :=
  (hD.compl_components_euler hG hconn hE).le

/-- The complement of an edgeless drawing is the plane minus finitely many points,
so it is path connected. -/
theorem isPathConnected_compl_support_of_edges_eq_nil (D : ContinuousDrawing G)
    (hE : G.edges = []) : IsPathConnected D.supportᶜ := by
  have : IsEmpty (Fin G.edges.length) := by rw [hE, List.length_nil]; infer_instance
  simp only [support, iUnion_of_empty, union_empty]
  exact (G.vertices.finite_toSet.image D.vertex).countable.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)

/-- For an edgeless graph, cutting preserves the support and the complement
is path connected. -/
theorem DiskCuts.isPathConnected_compl_support_of_edges_eq_nil (cuts : D.DiskCuts)
    (hE : G.edges = []) : IsPathConnected cuts.supportᶜ := by
  have : IsEmpty (Fin G.edges.length) := by rw [hE, List.length_nil]; infer_instance
  have hs : cuts.support = D.support := by
    simp only [DiskCuts.support, ContinuousDrawing.support, iUnion_of_empty, union_empty]
  rw [hs]
  exact D.isPathConnected_compl_support_of_edges_eq_nil hE

end Cslib.Complexity.Graph.ContinuousDrawing

namespace Cslib.Complexity.Graph.PolygonalDrawing

open Set

variable {G : Graph}

/-- For cuts made along the ends of a polygonal embedding, samples of darts in
one graph component lie in the same cut-complement component exactly when their
face orbits agree. These cuts preserve the full drawing support. -/
theorem IsEmbedding.exists_diskCuts_with_face_samples {P : PolygonalDrawing G}
    (hP : P.IsEmbedding) {r : RotationSystem G} (hR : P.Realizes r)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) :
    ∃ (cuts : P.toContinuousDrawing.DiskCuts) (sample : G.Dart → ℂ),
      cuts.support = P.support ∧ cuts.ClockwiseOrder r ∧
      (∀ d, sample d ∈ Metric.ball (P.vertex d.vertex) (cuts.radius d.vertex / 4) \ cuts.support) ∧
      ∀ d e, RotationCertificate.SameComponent G d.vertex e.vertex →
        (connectedComponentIn cuts.supportᶜ (sample d) =
          connectedComponentIn cuts.supportᶜ (sample e) ↔ r.faceNext.SameCycle d e) := by
  obtain ⟨cuts, hcontact, hsupport⟩ := hP.exists_diskCuts_along_germs hG
  have hdir := cuts.direction_eq_of_contact_eq hcontact
  have hclock : cuts.ClockwiseOrder r := by
    simpa only [ContinuousDrawing.DiskCuts.ClockwiseOrder, hdir] using hR.clockwise
  obtain ⟨sample, hs, horbit, _⟩ :=
    cuts.exists_complement_samples_same_face_iff hP.toContinuousDrawing hG hclock
  rw [P.toContinuousDrawing_vertex] at hs
  exact ⟨cuts, sample, hsupport, hclock, hs, horbit⟩

end Cslib.Complexity.Graph.PolygonalDrawing
