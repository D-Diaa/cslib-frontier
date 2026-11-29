/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.VertexSectors
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.IntervalOrder
import CslibFrontier.Foundations.Geometry.Polygonal.CircleGaps
import Mathlib.Analysis.Convex.PathConnected

/-!
# Representatives of clockwise sectors in a vertex disk

A real angular interval parametrizes a whole clockwise sector, including the full turn
at a leaf. Its product with a positive radial interval is convex. The polar image gives
paths to a sector representative that avoid the cut support.

## Main results

* `Cslib.Complexity.Graph.ContinuousDrawing.DiskCuts.exists_vertex_sector_sample`.
-/

public section

namespace Cslib.Complexity.Graph.ContinuousDrawing.DiskCuts

open Cslib.Polygonal RotationSystem Set

variable {G : Graph} {D : ContinuousDrawing G}

private theorem exists_lift_in_open_turn {α : ℝ} {θ : Real.Angle}
    (hne : θ ≠ α) : ∃ t ∈ Ioo α (α + 2 * Real.pi), (t : Real.Angle) = θ := by
  let t := toIcoMod Real.two_pi_pos α θ.toReal
  have ht := toIcoMod_mem_Ico Real.two_pi_pos α θ.toReal
  have he : (t : Real.Angle) = θ :=
    (Real.Angle.coe_toIcoMod _ _).trans (Real.Angle.coe_toReal _)
  exact ⟨t, ⟨ht.1.lt_of_ne (fun h => hne (he.symm.trans
    (congrArg (fun s : ℝ => (s : Real.Angle)) h.symm))), ht.2⟩, he⟩

private theorem exists_sector_lifts (cuts : D.DiskCuts) (hD : D.IsEmbedding)
    (r : RotationSystem G) (d : G.Dart) :
    ∃ α β : ℝ, α < β ∧ ∀ θ : Real.Angle,
      cuts.InVertexSector r d θ ↔ ∃ t ∈ Ioo α β, (t : Real.Angle) = θ := by
  let α := (cuts.direction (r.rotate d)).toReal
  have hα : (α : Real.Angle) = cuts.direction (r.rotate d) := Real.Angle.coe_toReal _
  by_cases hfixed : r.rotate d = d
  · have hbase : (α : Real.Angle) = cuts.direction d := hα.trans (congrArg cuts.direction hfixed)
    have hturn : α < α + 2 * Real.pi := lt_add_of_pos_right _ Real.two_pi_pos
    refine ⟨α, _, hturn, fun θ => ?_⟩
    rw [InVertexSector, ite_eq_left hfixed, ← hbase]
    refine ⟨exists_lift_in_open_turn, fun ⟨t, ht, he⟩ h => ht.1.ne' ?_⟩
    let : Fact ((0 : ℝ) < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := 2 * Real.pi) ⟨ht.1.le, ht.2⟩
      ⟨le_rfl, hturn⟩).mp (he.trans h)
  · have hne : cuts.direction d ≠ (α : Real.Angle) := fun he =>
      hfixed (cuts.directions_injective hD (r.vertex_rotate d) (he.trans hα).symm)
    obtain ⟨β, hβ, hangle⟩ := exists_lift_in_open_turn hne
    refine ⟨α, β, hβ.1, fun θ => ?_⟩
    rw [InVertexSector, ite_eq_right hfixed, ← hα, ← hangle]
    constructor
    · intro h
      obtain ⟨t, ht, he⟩ := exists_lift_in_open_turn (fun hθ => sbtw_irrefl_left (hθ ▸ h))
      exact ⟨t, ⟨ht.1, (sbtw_angle_cut_iff_lt ht hβ).mp (he.symm ▸ h)⟩, he⟩
    · rintro ⟨t, ht, rfl⟩
      exact (sbtw_angle_cut_iff_lt ⟨ht.1, ht.2.trans hβ.2⟩ hβ).mpr ht.2

private theorem ne_direction_of_inVertexSector (cuts : D.DiskCuts)
    {r : RotationSystem G} (horder : cuts.ClockwiseOrder r) {d e : G.Dart}
    (hv : e.vertex = d.vertex) {θ : Real.Angle} (hθ : cuts.InVertexSector r d θ) :
    θ ≠ cuts.direction e := by
  let a := r.rotate d
  have ha : a.vertex = d.vertex := r.vertex_rotate d
  by_cases hf : a = d
  · have he : e = d := (((r.sameCycle_iff d e).mpr hv.symm).eq_of_left hf).symm
    subst e
    have hfixed : r.rotate d = d := hf
    simpa only [InVertexSector, ite_eq_left hfixed] using hθ
  · have hstep : r.faceNext a.reverse = d := by
      change r.rotate.symm a.reverse.reverse = d
      rw [Dart.reverse_reverse]
      exact r.rotate.symm_apply_apply d
    have he : a.reverse.reverse.vertex = d.vertex := by rw [Dart.reverse_reverse, ha]
    have hh := (cuts.faceNext_eq_and_inVertexSector_iff horder he).mp ⟨hstep, hθ⟩
    rw [Dart.reverse_reverse, ite_eq_right hf] at hh
    intro h
    exact hh.2 e hv (h ▸ hh.1)

/-- A clockwise sector truncated at any positive radius within the vertex disk has a
representative in the cut complement. Every point of the truncated sector can be joined
to the representative in that complement. -/
theorem exists_vertex_sector_sample (cuts : D.DiskCuts) (hD : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {r : RotationSystem G} (horder : cuts.ClockwiseOrder r) (d : G.Dart)
    {R : ℝ} (hR : 0 < R) (hRle : R ≤ cuts.radius d.vertex) :
    let z := D.vertex d.vertex
    ∃ w ∈ Metric.ball z R \ cuts.support,
      cuts.InVertexSector r d ((w - z).arg : Real.Angle) ∧
      ∀ x, dist x z ∈ Ioo 0 R → cuts.InVertexSector r d ((x - z).arg : Real.Angle) →
        JoinedIn cuts.supportᶜ x w := by
  intro z
  obtain ⟨α, β, hab, hlifts⟩ := cuts.exists_sector_lifts hD r d
  let T := (fun p : ℝ × ℝ => circlePoint z p.1 p.2) '' (Ioo 0 R ×ˢ Ioo α β)
  have hTsub : T ⊆ Metric.ball z R \ cuts.support := by
    rintro _ ⟨⟨ρ, θ⟩, ⟨hρ, hθ⟩, rfl⟩
    let w := circlePoint z ρ θ
    have hw : dist w z = ρ := Metric.mem_sphere.mp (circlePoint_mem_sphere z hρ.1.le θ)
    have hsector : cuts.InVertexSector r d ((w - z).arg : Real.Angle) := by
      rw [arg_circlePoint_sub z hρ.1 θ]
      exact (hlifts _).mpr ⟨θ, hθ, rfl⟩
    refine ⟨Metric.mem_ball.mpr (hw.trans_lt hρ.2), ?_⟩
    intro hm
    have hne : w ≠ z := fun he => hρ.1.ne ((dist_eq_zero.mpr he).symm.trans hw)
    have hball : w ∈ Metric.closedBall z (cuts.radius d.vertex) :=
      Metric.mem_closedBall.mpr (hw.trans_le (hρ.2.le.trans hRle))
    rcases (cuts.mem_support_iff_in_disk hG (vertex_mem hG d) hball).mp hm with he | ⟨e, he, hs⟩
    · exact hne he
    · have harg := arg_sub_eq_of_mem_segment_left hs (by simpa only [he] using hne)
      apply cuts.ne_direction_of_inVertexSector horder he hsector
      simpa only [direction, he] using congrArg (fun t : ℝ => (t : Real.Angle)) harg
  obtain ⟨ρ, hρ⟩ := exists_between hR
  obtain ⟨θ, hθ⟩ := exists_between hab
  let w := circlePoint z ρ θ
  have hwT : w ∈ T := ⟨(ρ, θ), ⟨hρ, hθ⟩, rfl⟩
  have hT : IsPathConnected T := by
    apply (((convex_Ioo 0 R).prod (convex_Ioo α β)).isPathConnected
      ⟨(ρ, θ), hρ, hθ⟩).image
    unfold circlePoint
    fun_prop
  refine ⟨w, hTsub hwT, ?_, fun x hx hs => ?_⟩
  · rw [show w = circlePoint z ρ θ from rfl, arg_circlePoint_sub z hρ.1 θ]
    exact (hlifts _).mpr ⟨θ, hθ, rfl⟩
  · obtain ⟨t, ht, harg⟩ := (hlifts _).mp hs
    have hdiff : circlePoint z (dist x z) t - z = x - z := by
      apply Complex.ext_norm_arg
      · rw [← dist_eq_norm, ← dist_eq_norm]
        exact Metric.mem_sphere.mp (circlePoint_mem_sphere z hx.1.le t)
      · exact Complex.arg_coe_angle_eq_iff.mp ((arg_circlePoint_sub z hx.1 t).trans harg)
    have hpoint := sub_left_inj.mp hdiff
    exact (hT.joinedIn x ⟨(dist x z, t), ⟨hx, ht⟩, hpoint⟩ w hwT).mono
      (fun _ hp => (hTsub hp).2)

end Cslib.Complexity.Graph.ContinuousDrawing.DiskCuts
