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
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.GridBoundary
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.FaceColors
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.ConnectedEuler
import CslibFrontier.Foundations.Geometry.Polygonal.Neighborhood
import CslibFrontier.Foundations.Topology.PathConnected
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Face samples beside protected radial segments

Polygonal replacements sharing a disk cut have a common support close to the vertices.
At each vertex, one sample sits in a sector between successive radial segments.
It records both boundary sides of the sector in every replacement. A path joining
two samples in the cut complement transfers to a polygonal replacement, where
distinct face orbits in one graph component are separated. In the other direction,
the boundary arcs of each protected middle path connect the samples of a dart
and its face successor inside the cut complement.
-/

public section

namespace Cslib.Complexity.Graph.ContinuousDrawing

open Set Cslib.Polygonal
open RotationSystem

variable {G : Graph} {D : ContinuousDrawing G}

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
    have hqHalf : q ∈ Metric.closedBall v (cuts.radius d.vertex / 2) := by
      apply Metric.mem_closedBall.mpr
      have hm : dist q v < R := hqW.1
      dsimp only [R] at hm
      linarith [cuts.radius_pos _ (vertex_mem hG d)]
    rcases (cuts.mem_support_iff_in_halfDisk hG (vertex_mem hG d) hqHalf).mp hcut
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
  let T := (fun p : ℝ × ℝ => circlePoint v p.1 p.2) '' (Ioo 0 R ×ˢ Ioo α β)
  have hT : IsPathConnected T := by
    apply (((convex_Ioo 0 R).prod (convex_Ioo α β)).isPathConnected
      ⟨(ρ, θ), hρ, hθ⟩).image
    unfold circlePoint
    fun_prop
  have hjoin : JoinedIn cuts.supportᶜ (circlePoint v ρ θ) q :=
    (hT.joinedIn _ ⟨(ρ, θ), ⟨hρ, hθ⟩, rfl⟩ _ ⟨(r, τ), ⟨hr, hτ⟩, rfl⟩).mono
      (by rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩; exact havoid a ha b hb)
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

/-- Choose a sample in each cut vertex disk that records both sides of the corner.
In every replacement with the same directions and local support, the sample is to
the right of the indexed dart and to the left of its rotation successor.
It also joins nearby points on those sides throughout the two protected tails. -/
theorem DiskCuts.exists_vertex_sector_samples (cuts : D.DiskCuts)
    (hD : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {r : RotationSystem G} (hR : cuts.ClockwiseOrder r) :
    ∃ sample : G.Dart → ℂ,
      (∀ d, sample d ∈ Metric.ball (D.vertex d.vertex) (cuts.radius d.vertex / 4) \ cuts.support) ∧
      (∀ {Q : PolygonalDrawing G}, Q.IsEmbedding → Q.vertex = D.vertex →
        (∀ e, Q.direction e = cuts.direction e) →
        (∀ v ∈ G.vertices, ∀ z ∈ Metric.ball (D.vertex v) (cuts.radius v / 4),
          z ∈ Q.support ↔ z ∈ cuts.support) →
        ∀ d, let face := connectedComponentIn Q.supportᶜ (sample d)
          Q.IsSegmentSideComponent (Q.segmentEnd (r.rotate d)).1
            (if (r.rotate d).2 then -1 else 1) face ∧
          Q.IsSegmentSideComponent (Q.segmentEnd d).1 (if d.2 then 1 else -1) face) ∧
      (∀ d, cuts.JoinsRadialSide (sample d) d true ∧
        cuts.JoinsRadialSide (sample d) (r.rotate d) false) := by
  obtain ⟨P, hP, _, hg, _, _⟩ :=
    cuts.exists_polygonal_embedding hD hG isClosed_empty disjoint_bot_right
  have hr := (cuts.clockwiseOrder_iff_realizes_of_germ_eq hP hg).mp hR
  have exists_sample (d : G.Dart) :
      ∃ w ∈ Metric.ball (D.vertex d.vertex) (cuts.radius d.vertex / 4) \ cuts.support,
        (∀ {Q : PolygonalDrawing G}, Q.IsEmbedding → Q.vertex = D.vertex →
          (∀ e, Q.direction e = cuts.direction e) →
          (∀ z ∈ Metric.ball (D.vertex d.vertex) (cuts.radius d.vertex / 4),
            z ∈ Q.support ↔ z ∈ cuts.support) →
          let face := connectedComponentIn Q.supportᶜ w
          Q.IsSegmentSideComponent (Q.segmentEnd (r.rotate d)).1
            (if (r.rotate d).2 then -1 else 1) face ∧
          Q.IsSegmentSideComponent (Q.segmentEnd d).1 (if d.2 then 1 else -1) face) ∧
        cuts.JoinsRadialSide w d true ∧ cuts.JoinsRadialSide w (r.rotate d) false := by
    let a := r.rotate d
    have ha₀ : a.vertex = d.vertex := r.vertex_rotate d
    obtain ⟨α, β, hab, ha, hb, hgap⟩ := hr.exists_empty_sector_of_inverse_rotate a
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
      have hhalf : w ∈ Metric.closedBall z (cuts.radius d.vertex / 2) := by
        apply Metric.mem_closedBall.mpr
        rw [hdist]
        have hlt := hρ.2
        change ρ < cuts.radius d.vertex / 4 at hlt
        linarith [cuts.radius_pos _ (vertex_mem hG d)]
      rcases (cuts.mem_support_iff_in_halfDisk hG (vertex_mem hG d) hhalf).mp hm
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
    refine ⟨circlePoint z ρ θ, ⟨hwBall hρ θ, hcut hρ hθ⟩, ?_, ?_, ?_⟩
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
  choose sample hs hside hright hleft using exists_sample
  exact ⟨sample, hs, (fun hQ hv hg hlocal d =>
    hside d hQ hv hg (hlocal _ (vertex_mem hG d))), fun d => ⟨hright d, hleft d⟩⟩

private theorem DiskCuts.MiddleBoundary.joinedIn_of_tail_samples {cuts : D.DiskCuts}
    {e : Fin G.edges.length} (B : cuts.MiddleBoundary e) (side : Bool) {x y : ℂ}
    (hx : cuts.JoinsRadialSide x (e, side) true)
    (hy : cuts.JoinsRadialSide y (e, !side) false) : JoinedIn cuts.supportᶜ x y := by
  obtain ⟨hA, hC, _, hcover⟩ := B.arcs
  obtain ⟨early, sign, hsign, hports⟩ := B.arcs_approach_tail_sides
  let σ (b : Bool) := if b = early then sign else -sign
  have hflip : σ (!side) = -σ side := by cases side <;> cases early <;> simp [σ]
  have hcases : σ side = -1 ∨ σ side = 1 := by
    rcases hsign with he | he <;> by_cases h : side = early <;> simp [σ, he, h]
  obtain ⟨δ, hδ, hx⟩ := hx (B.tailTime side) (B.tailTime_mem side)
  obtain ⟨ε, hε, hy⟩ := hy (B.tailTime (!side)) (B.tailTime_mem (!side))
  let z (b : Bool) := B.route.eval (B.index b) (B.boundaryTime b)
  let raySide (b : Bool) (w : ℂ) := ((w - D.vertex (G.edgeEndpoint e b)) /
    (cuts.innerContact (e, b) - D.vertex (G.edgeEndpoint e b))).im
  have hx' (w : ℂ) (hw : w ∈ Metric.ball (z side) δ) (h : 0 < raySide side w * (-1)) :
      JoinedIn cuts.supportᶜ x w :=
    hx w (by
      change w ∈ Metric.ball (B.route.eval (B.index side) (B.boundaryTime side)) δ at hw
      rwa [B.contact_eq side] at hw) h
  have hy' (w : ℂ) (hw : w ∈ Metric.ball (z (!side)) ε) (h : 0 < raySide (!side) w * 1) :
      JoinedIn cuts.supportᶜ y w :=
    hy w (by
      change w ∈ Metric.ball (B.route.eval (B.index (!side)) (B.boundaryTime (!side))) ε at hw
      rwa [B.contact_eq (!side)] at hw) h
  have hsub : (_ ∪ _) ⊆ cuts.supportᶜ := fun _ hw =>
    (show _ ∈ B.route.support \ cuts.support from hcover ▸ hw).2
  rcases hcases with h | h
  · have h' : σ (!side) = 1 := by rw [hflip, h]; norm_num
    obtain ⟨w, hw, hws⟩ := (hports side δ hδ).1
    obtain ⟨t, ht, hts⟩ := (hports (!side) ε hε).1
    have hwSign : 0 < raySide side w * σ side := hws
    have htSign : 0 < raySide (!side) t * σ (!side) := hts
    rw [h] at hwSign
    rw [h'] at htSign
    exact (hx' w hw.2 hwSign).trans
      (((hA.joinedIn _ hw.1 _ ht.1).mono (subset_union_left.trans hsub)).trans
        (hy' t ht.2 htSign).symm)
  · have h' : σ (!side) = -1 := by rw [hflip, h]
    obtain ⟨w, hw, hws⟩ := (hports side δ hδ).2
    obtain ⟨t, ht, hts⟩ := (hports (!side) ε hε).2
    have hwSign : 0 < raySide side w * (-σ side) := hws
    have htSign : 0 < raySide (!side) t * (-σ (!side)) := hts
    rw [h] at hwSign
    rw [h', neg_neg] at htSign
    exact (hx' w hw.2 hwSign).trans
      (((hC.joinedIn _ hw.1 _ ht.1).mono (subset_union_right.trans hsub)).trans
        (hy' t ht.2 htSign).symm)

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
  obtain ⟨sample, hs, hstable, hradial⟩ := cuts.exists_vertex_sector_samples hD hG hR
  let comp (d : G.Dart) := connectedComponentIn cuts.supportᶜ (sample d)
  have hsem : Function.Semiconj comp r.faceNext (1 : Equiv.Perm (Set ℂ)) := by
    intro d
    have hrot : r.rotate (r.faceNext d) = d.reverse := r.rotate.apply_symm_apply d.reverse
    have hl := (hradial (r.faceNext d)).2
    rw [hrot] at hl
    obtain ⟨B⟩ := cuts.exists_middleBoundary hD hG d.1
    have hj := B.joinedIn_of_tail_samples d.2 (hradial d).1 hl
    exact hj.connectedComponentIn_eq.symm
  refine ⟨sample, hs, (fun d e hde => ⟨?_, fun he => ?_⟩),
    cuts.exists_joinedIn_sample hD hG hradial⟩
  · intro heq
    have hj := (cuts.isCompact_support.isClosed.isOpen_compl.joinedIn_iff_connectedComponentIn_eq
      (hs d).2 (hs e).2).mpr heq
    obtain ⟨Q, hQ, hqv, hqg, hjQ, hqLocal⟩ := cuts.exists_polygonal_embedding_preserving_joins hD hG
      (fun _ : Unit => sample d) (fun _ => sample e) (fun _ => hj)
    have hqR := (cuts.clockwiseOrder_iff_realizes_of_germ_eq hQ hqg).mp hR
    obtain ⟨comp, hcomp, horbit⟩ := hQ.exists_dart_components_sameFace_iff hqR hG
    have hlabel (a : G.Dart) : connectedComponentIn Q.supportᶜ (sample a) = comp a := by
      have hsign : (if a.2 then (1 : ℝ) else -1) ≠ 0 := by cases h : a.2 <;> norm_num [h]
      have hsides := hstable hQ hqv (cuts.direction_eq_of_germ_eq hqg) hqLocal a
      exact hQ.segment_side_component_unique _ hsign hsides.2 (hcomp a _)
    have hc := (hjQ ()).connectedComponentIn_eq
    exact (horbit d e hde).mp ((hlabel d).symm.trans (hc.trans (hlabel e)))
  · exact Equiv.Perm.sameCycle_one.mp (he.map_of_semiconj hsem)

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

private theorem IsEmbedding.exists_component_embedding_of_finite_family
    (hD : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {ι : Type*} [Finite ι]
    (f : ι ↪ {C : Set ℂ | ∃ z ∉ D.support, connectedComponentIn D.supportᶜ z = C}) :
    ∃ (cuts : D.DiskCuts)
      (g : ι ↪ {C : Set ℂ | ∃ z ∉ cuts.support, connectedComponentIn cuts.supportᶜ z = C}),
      ∀ i, ∃ z ∉ D.support, z ∉ cuts.support ∧
        connectedComponentIn D.supportᶜ z = (f i).val ∧
        connectedComponentIn cuts.supportᶜ z = (g i).val := by
  choose x hx hcomp using fun i => (f i).property
  obtain ⟨cuts, hcut, hjoins⟩ := hD.exists_diskCuts_preserving_joins hG x hx
  let g (i : ι) : {C : Set ℂ | ∃ z ∉ cuts.support, connectedComponentIn cuts.supportᶜ z = C} :=
    ⟨_, x i, hcut i, rfl⟩
  refine ⟨cuts, ⟨g, fun i j he => f.injective (Subtype.ext ?_)⟩,
    fun i => ⟨x i, hx i, hcut i, hcomp i, rfl⟩⟩
  have hg : connectedComponentIn cuts.supportᶜ (x i) = connectedComponentIn cuts.supportᶜ (x j) :=
    congrArg Subtype.val he
  have hj := (cuts.isCompact_support.isClosed.isOpen_compl.joinedIn_iff_connectedComponentIn_eq
    (hcut i) (hcut j)).mpr hg
  exact (hcomp i).symm.trans (((hjoins i j).mp hj).connectedComponentIn_eq.trans (hcomp j))

/-- If the graph has an edge, the original drawing has finitely many complementary
components, with cardinality at most the number of darts. -/
theorem IsEmbedding.finite_compl_components
    (hD : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (hE : G.edges ≠ []) :
    let C := {C : Set ℂ | ∃ z ∉ D.support, connectedComponentIn D.supportᶜ z = C}
    Finite C ∧ Nat.card C ≤ Nat.card G.Dart := by
  let C := {C : Set ℂ | ∃ z ∉ D.support, connectedComponentIn D.supportᶜ z = C}
  have hcap {ι : Type} [Finite ι] (f : ι ↪ C) : Nat.card ι ≤ Nat.card G.Dart := by
    obtain ⟨cuts, g, _⟩ := hD.exists_component_embedding_of_finite_family hG f
    obtain ⟨r, _, hR⟩ := cuts.exists_rotation hD hG
    obtain ⟨v, hv, _⟩ := cuts.exists_face_map_complement hD hG hR hE
    have := Finite.of_surjective v hv
    exact (Nat.card_le_card_of_injective g g.injective).trans
      ((Nat.card_le_card_of_surjective v hv).trans
        (Nat.card_le_card_of_surjective _ Quotient.mk_surjective))
  rcases finite_or_infinite C with hfin | hinf
  · exact ⟨hfin, hcap (Function.Embedding.refl C)⟩
  · let f : Fin (Nat.card G.Dart + 1) ↪ C :=
      Fin.valEmbedding.trans (Infinite.natEmbedding C)
    have hf := hcap f
    rw [Nat.card_fin] at hf
    omega

/-- A choice of disk cuts represents every component of the original complement
in distinct components of the cut complement, with a common point witnessing
each original and cut component pair. -/
theorem IsEmbedding.exists_diskCuts_with_complement_embedding
    (hD : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (hE : G.edges ≠ []) :
    ∃ (cuts : D.DiskCuts)
      (f : {C : Set ℂ | ∃ z ∉ D.support, connectedComponentIn D.supportᶜ z = C} ↪
        {C : Set ℂ | ∃ z ∉ cuts.support, connectedComponentIn cuts.supportᶜ z = C}),
      ∀ C, ∃ z ∉ D.support, z ∉ cuts.support ∧
        connectedComponentIn D.supportᶜ z = C.val ∧
        connectedComponentIn cuts.supportᶜ z = (f C).val := by
  have := (hD.finite_compl_components hG hE).1
  exact hD.exists_component_embedding_of_finite_family hG (Function.Embedding.refl _)

/-- For a connected embedded graph with an edge, the Euler face count bounds
the number of components of the original complement. -/
theorem IsEmbedding.compl_components_euler_bound
    (hD : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (hconn : G.induced.Preconnected) (hE : G.edges ≠ []) :
    let C := {C : Set ℂ | ∃ z ∉ D.support, connectedComponentIn D.supportᶜ z = C}
    G.vertices.toFinset.card + Nat.card C ≤ G.edges.length + 2 := by
  obtain ⟨cuts, f, _⟩ := hD.exists_diskCuts_with_complement_embedding hG hE
  obtain ⟨r, hgenus, hR⟩ := cuts.exists_rotation hD hG
  obtain ⟨e⟩ := cuts.exists_face_equiv_complement hD hG hR hconn hE
  have hcard := Nat.card_le_card_of_injective (f.trans e.symm.toEmbedding)
    (f.trans e.symm.toEmbedding).injective
  have hc : ∀ u ∈ G.vertices, ∀ v ∈ G.vertices, RotationCertificate.SameComponent G u v :=
    fun u hu v hv => ⟨hu, hv, hconn ⟨u, hu⟩ ⟨v, hv⟩⟩
  let d : G.Dart := (⟨0, List.length_pos_iff.mpr hE⟩, false)
  exact (Nat.add_le_add_left hcard _).trans_eq
    ((r.numericalGenusZero_iff_connected_euler hG hc d).mp hgenus)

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
