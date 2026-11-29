/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.TopologicalSupport
import CslibFrontier.Foundations.Geometry.Polygonal.CircleGaps
import CslibFrontier.Foundations.Geometry.Polygonal.Germs
import CslibFrontier.Foundations.Geometry.Polygonal.RouteInterior
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Local sectors of an embedded polygonal drawing

Near a route bend, only the two adjacent segments remain. An angular sector avoiding those
directions links the right sides of the two segments in the complement of the drawing.
-/

public section

namespace Cslib.Complexity.Graph.PolygonalDrawing

open Cslib.Polygonal Set

variable {G : Graph} {D : PolygonalDrawing G}

private theorem eval_eq_at_bend {p : Route} (i j : Fin p.segments) (hij : j.val = i.val + 1) :
    p.eval i 1 = p.point j.castSucc := by
  rw [Route.eval, AffineMap.lineMap_apply_one]
  exact congrArg p.point (Fin.ext hij.symm)

/-- A sufficiently small ball about an interior listed bend meets the drawing only
along its two adjacent segments. This also applies to the bends of a loop route. -/
private theorem IsEmbedding.exists_bend_ball_only_adjacent (hD : D.IsEmbedding)
    (e : Fin G.edges.length)
    (i j : Fin (D.route e).segments) (hij : j.val = i.val + 1) :
    let z := (D.route e).point i.succ
    ∃ R > 0, ∀ w ∈ Metric.ball z R, w ∈ D.support →
      w ∈ segment ℝ z ((D.route e).point i.castSucc) ∪
        segment ℝ z ((D.route e).point j.succ) := by
  let p := D.route e
  let z := p.point i.succ
  obtain ⟨R, hR, hlocal⟩ := exists_support_ball_only_incident D z
  have hz : p.eval i 1 = z := AffineMap.lineMap_apply_one _ _
  have hpt : z = p.point j.castSucc := hz.symm.trans (eval_eq_at_bend i j hij)
  have htime : p.position i 1 ∈ Ioo 0 (p.segments : ℝ) := by
    have hj : (i.val : ℝ) + 1 = j.val := by exact_mod_cast hij.symm
    rw [Route.position, hj]
    exact ⟨by exact_mod_cast (show 0 < j.val by omega), by exact_mod_cast j.isLt⟩
  have hnot (b : Bool) : ¬p.AtEnd i 1 b := by
    cases b
    · exact htime.1.ne'
    · exact htime.2.ne
  refine ⟨R, hR, fun w hw hs => ?_⟩
  rcases hlocal w hw hs with rfl | ⟨⟨f, k⟩, hwk, hzk⟩
  · exact Or.inl (left_mem_segment ℝ _ _)
  rw [segment_eq_image_lineMap] at hzk
  obtain ⟨t, ht, heq⟩ := hzk
  have he : p.eval i 1 = (D.route f).eval k t := hz.trans heq.symm
  by_cases h : f = e
  · subst f
    rcases hD.simple e i k 1 t ⟨zero_le_one, le_rfl⟩ ht he with hpos | ⟨h, _⟩ | ⟨h, _⟩
    · change (i.val : ℝ) + 1 = (k.val : ℝ) + t at hpos
      have hlo : i.val ≤ k.val := by
        exact_mod_cast (show (i.val : ℝ) ≤ k.val by linarith [ht.2])
      have hhi : k.val ≤ i.val + 1 := by
        exact_mod_cast (show (k.val : ℝ) ≤ (i.val : ℝ) + 1 by linarith [ht.1])
      have hcase : k = i ∨ k = j := by
        rcases (show k.val = i.val ∨ k.val = j.val by omega) with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      rcases hcase with hki | hkj
      · subst k
        exact Or.inl ((segment_symm ℝ (p.point i.castSucc) z) ▸ hwk)
      · subst k
        have hwj : w ∈ segment ℝ (p.point j.castSucc) (p.point j.succ) := hwk
        rw [← hpt] at hwj
        exact Or.inr hwj
    · exact (hnot false h).elim
    · exact (hnot true h).elim
  · obtain ⟨b, _, hb, _, _⟩ := hD.edge_contacts e f (Ne.symm h) i k 1 t
      ⟨zero_le_one, le_rfl⟩ ht he
    exact (hnot b hb).elim

private theorem arg_sub_eq_of_mem_segment_left {z q w : ℂ}
    (hw : w ∈ segment ℝ z q) (hne : w ≠ z) : (w - z).arg = (q - z).arg := by
  rw [segment_eq_image_lineMap] at hw
  obtain ⟨s, hs, rfl⟩ := hw
  have hp : 0 < s := hs.1.lt_of_ne (fun h => hne (by rw [← h, AffineMap.lineMap_apply_zero]))
  rw [AffineMap.lineMap_apply_module', add_sub_cancel_right, Complex.real_smul,
    Complex.arg_ofReal_mul hp]

private theorem exists_component_of_avoiding_circle_points (K : Set ℂ) (z : ℂ)
    {R α β : ℝ} (hR : 0 < R) (hαβ : α < β)
    (havoid : ∀ ρ ∈ Ioo 0 R, ∀ θ ∈ Ioo α β, circlePoint z ρ θ ∉ K) :
    ∃ face : Set ℂ, ∀ ρ ∈ Ioo 0 R, ∀ θ ∈ Ioo α β,
      circlePoint z ρ θ ∉ K ∧ connectedComponentIn Kᶜ (circlePoint z ρ θ) = face := by
  let C := (fun p : ℝ × ℝ => circlePoint z p.1 p.2) '' (Ioo 0 R ×ˢ Ioo α β)
  have hC : IsPreconnected C :=
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (by unfold circlePoint; fun_prop)
  have hsub : C ⊆ Kᶜ := by
    rintro _ ⟨⟨ρ, θ⟩, ⟨hρ, hθ⟩, rfl⟩
    exact havoid ρ hρ θ hθ
  obtain ⟨ρ, hρ⟩ := exists_between hR
  obtain ⟨θ, hθ⟩ := exists_between hαβ
  have hc : circlePoint z ρ θ ∈ C := ⟨(ρ, θ), ⟨hρ, hθ⟩, rfl⟩
  refine ⟨connectedComponentIn Kᶜ (circlePoint z ρ θ), fun s hs t ht =>
    ⟨havoid s hs t ht, ?_⟩⟩
  exact (connectedComponentIn_eq (hC.subset_connectedComponentIn hc hsub
    ⟨(s, t), ⟨hs, ht⟩, rfl⟩)).symm

/-- The open counterclockwise sector from the backward ray to the forward ray at a bend
lies in one component of the plane complement. The real representatives specify a turn
strictly shorter than one full revolution. -/
private theorem IsEmbedding.exists_component_of_bend_sector (hD : D.IsEmbedding)
    (e : Fin G.edges.length)
    (i j : Fin (D.route e).segments) (hij : j.val = i.val + 1) {α β : ℝ} (hαβ : α < β)
    (hspan : β - α < 2 * Real.pi)
    (ha : (((D.route e).point i.castSucc - (D.route e).point i.succ).arg : Real.Angle) = α)
    (hb : (((D.route e).point j.succ - (D.route e).point i.succ).arg : Real.Angle) = β) :
    let z := (D.route e).point i.succ
    ∃ R > 0, ∃ face : Set ℂ, ∀ ρ ∈ Ioo 0 R, ∀ θ ∈ Ioo α β,
      circlePoint z ρ θ ∉ D.support ∧
        connectedComponentIn D.supportᶜ (circlePoint z ρ θ) = face := by
  obtain ⟨R, hR, hlocal⟩ := hD.exists_bend_ball_only_adjacent e i j hij
  refine ⟨R, hR, exists_component_of_avoiding_circle_points D.support _ hR hαβ ?_⟩
  intro ρ hρ θ hθ hs
  let z := (D.route e).point i.succ
  let w := circlePoint z ρ θ
  have hdist : dist w z = ρ := circlePoint_mem_sphere z hρ.1.le θ
  have hw : w ∈ Metric.ball z R := hdist.trans_lt hρ.2
  have hne : w ≠ z := fun he => hρ.1.ne' (hdist.symm.trans (he ▸ dist_self z))
  have hangle : ((w - z).arg : Real.Angle) = (θ : Real.Angle) := arg_circlePoint_sub z hρ.1 θ
  have hsbtw := sbtw_angle_of_lt_of_span_lt hθ.1 hθ.2 hspan
  rcases hlocal w hw hs with hleft | hright
  · have he := (congrArg (fun t : ℝ => (t : Real.Angle))
      (arg_sub_eq_of_mem_segment_left hleft hne)).trans ha
    exact sbtw_irrefl_left ((hangle.symm.trans he) ▸ hsbtw)
  · have he := (congrArg (fun t : ℝ => (t : Real.Angle))
      (arg_sub_eq_of_mem_segment_left hright hne)).trans hb
    exact sbtw_irrefl_right ((hangle.symm.trans he) ▸ hsbtw)

private theorem circlePoint_of_arg {u : ℂ} (z : ℂ) (s φ : ℝ)
    (hφ : (u.arg : Real.Angle) = φ) :
    circlePoint z (s * ‖u‖) φ = z + s • u := by
  have hc : Real.cos u.arg = Real.cos φ := by
    simpa only [Real.Angle.cos_coe] using congrArg Real.Angle.cos hφ
  have hs : Real.sin u.arg = Real.sin φ := by
    simpa only [Real.Angle.sin_coe] using congrArg Real.Angle.sin hφ
  rw [circlePoint, ← hc, ← hs, Complex.ofReal_mul, mul_assoc, Complex.ofReal_cos,
    Complex.ofReal_sin, Complex.norm_mul_cos_add_sin_mul_I, Complex.real_smul]

private theorem im_circlePoint_div {u : ℂ} (hu : u ≠ 0) (z : ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (θ φ : ℝ) (hφ : (u.arg : Real.Angle) = φ) :
    ((circlePoint z ρ θ - z) / u).im = ρ / ‖u‖ * Real.sin (θ - φ) := by
  have hdist : dist (circlePoint z ρ θ) z = ρ := circlePoint_mem_sphere z hρ.le θ
  have hne : circlePoint z ρ θ - z ≠ 0 := by
    intro he
    rw [sub_eq_zero.mp he, dist_self] at hdist
    exact hρ.ne' hdist.symm
  have harg := Complex.arg_div_coe_angle hne hu
  rw [arg_circlePoint_sub z hρ θ, hφ, ← Real.Angle.coe_sub] at harg
  have he := congrArg Real.Angle.sin harg
  simp only [Real.Angle.sin_coe] at he
  have hnorm : ‖(circlePoint z ρ θ - z) / u‖ = ρ / ‖u‖ := by
    rw [norm_div, ← dist_eq_norm, hdist]
  rw [← hnorm, ← he, Complex.norm_mul_sin_arg]

private theorem exists_circle_point_near_end (z : ℂ) (ρ α β : ℝ) (hαβ : α < β)
    (endTag : Bool) {ε : ℝ} (hε : 0 < ε) :
    let φ := if endTag then β else α
    ∃ θ ∈ Ioo α β, |θ - φ| < Real.pi ∧
      circlePoint z ρ θ ∈ Metric.ball (circlePoint z ρ φ) ε := by
  let φ := if endTag then β else α
  let U := (circlePoint z ρ) ⁻¹' Metric.ball (circlePoint z ρ φ) ε ∩
    Metric.ball φ Real.pi
  have hcont : Continuous (circlePoint z ρ) := by unfold circlePoint; fun_prop
  have hU : IsOpen U := (Metric.isOpen_ball.preimage hcont).inter Metric.isOpen_ball
  have hφ : φ ∈ closure (Ioo α β) := by
    rw [closure_Ioo hαβ.ne]
    cases endTag
    · exact ⟨le_rfl, hαβ.le⟩
    · exact ⟨hαβ.le, le_rfl⟩
  obtain ⟨θ, hθ, hbetween⟩ := mem_closure_iff.mp hφ U hU
    ⟨Metric.mem_ball_self hε, Metric.mem_ball_self Real.pi_pos⟩
  exact ⟨θ, hbetween, by simpa only [Metric.mem_ball, Real.dist_eq] using hθ.2, hθ.1⟩

/-- The component immediately to the right of a route is preserved through an interior bend.
The angle representatives specify the counterclockwise gap from the backward to the
forward ray. -/
private theorem IsEmbedding.exists_right_component_at_bend_of_angles (hD : D.IsEmbedding)
    (e : Fin G.edges.length) (i j : Fin (D.route e).segments) (hij : j.val = i.val + 1)
    {α β : ℝ} (hαβ : α < β) (hspan : β - α < 2 * Real.pi)
    (ha : (((D.route e).point i.castSucc - (D.route e).point i.succ).arg : Real.Angle) = α)
    (hb : (((D.route e).point j.succ - (D.route e).point i.succ).arg : Real.Angle) = β) :
    ∃ face : Set ℂ, D.IsSegmentSideComponent ⟨e, i⟩ (-1) face ∧
      D.IsSegmentSideComponent ⟨e, j⟩ (-1) face := by
  obtain ⟨R, hR, face, hsector⟩ := hD.exists_component_of_bend_sector e i j hij hαβ hspan ha hb
  let p := D.route e
  let z := p.point i.succ
  let a := p.point i.castSucc
  let b := p.point j.succ
  have hz : z = p.point j.castSucc := (AffineMap.lineMap_apply_one a z).symm.trans
    (eval_eq_at_bend i j hij)
  have hu : a - z ≠ 0 := sub_ne_zero.mpr ((hD.simple e).segment_ne i)
  have hv : b - z ≠ 0 := sub_ne_zero.mpr (by
    rw [hz]
    exact ((hD.simple e).segment_ne j).symm)
  let radius := min R (min ‖a - z‖ ‖b - z‖)
  let ρ := radius / 2
  have hpos : 0 < radius := lt_min hR (lt_min (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv))
  have hρ : 0 < ρ := half_pos hpos
  have hρR : ρ ∈ Ioo 0 R := ⟨hρ, (half_lt_self hpos).trans_le (min_le_left _ _)⟩
  have smallLeft : ρ < ‖a - z‖ := (half_lt_self hpos).trans_le
    ((min_le_right _ _).trans (min_le_left _ _))
  have smallRight : ρ < ‖b - z‖ := (half_lt_self hpos).trans_le
    ((min_le_right _ _).trans (min_le_right _ _))
  let s := ρ / ‖a - z‖
  let t := ρ / ‖b - z‖
  have hs : s ∈ Ioo 0 1 := ⟨div_pos hρ (norm_pos_iff.mpr hu),
    (div_lt_one (norm_pos_iff.mpr hu)).mpr smallLeft⟩
  have ht : t ∈ Ioo 0 1 := ⟨div_pos hρ (norm_pos_iff.mpr hv),
    (div_lt_one (norm_pos_iff.mpr hv)).mpr smallRight⟩
  have hleft : circlePoint z ρ α = p.eval i (1 - s) := by
    have he := circlePoint_of_arg z s α ha
    have hr : s * ‖a - z‖ = ρ := div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hu)
    rw [hr] at he
    rw [Route.eval, AffineMap.lineMap_apply_one_sub, AffineMap.lineMap_apply_module', add_comm]
    exact he
  have hright : circlePoint z ρ β = p.eval j t := by
    have he := circlePoint_of_arg z t β hb
    have hr : t * ‖b - z‖ = ρ := div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)
    rw [hr] at he
    rw [Route.eval, ← hz, AffineMap.lineMap_apply_module', add_comm]
    exact he
  obtain ⟨leftFace, hLF⟩ := hD.exists_component_along_segment_side ⟨e, i⟩ (-1) (by norm_num)
  obtain ⟨rightFace, hRF⟩ := hD.exists_component_along_segment_side ⟨e, j⟩ (-1) (by norm_num)
  have hLF' : leftFace = face := by
    obtain ⟨ε, hε, hnear⟩ := hLF (1 - s) ⟨sub_pos.mpr hs.2, sub_lt_self _ hs.1⟩
    obtain ⟨θ, hθ, hdiff, hball⟩ := exists_circle_point_near_end z ρ α β hαβ false hε
    let w := circlePoint z ρ θ
    have hposSide : 0 < ((w - z) / (a - z)).im := by
      rw [im_circlePoint_div hu z hρ θ α ha]
      exact mul_pos hs.1 (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hθ.1) (abs_lt.mp hdiff).2)
    have hside : D.segmentSide ⟨e, i⟩ w < 0 := by
      have he : w - a = (w - z) + (z - a) := by abel
      change ((w - a) / (z - a)).im < 0
      rw [he, add_div, div_self (sub_ne_zero.mpr ((hD.simple e).segment_ne i).symm),
        Complex.add_im, Complex.one_im, add_zero, ← neg_sub a z, div_neg, Complex.neg_im]
      exact neg_neg_of_pos hposSide
    have hnear' := hnear w ⟨hleft ▸ hball, (hsector ρ hρR θ hθ).1⟩
      (mul_pos_of_neg_of_neg hside (by norm_num))
    exact hnear'.symm.trans (hsector ρ hρR θ hθ).2
  have hRF' : rightFace = face := by
    obtain ⟨ε, hε, hnear⟩ := hRF t ht
    obtain ⟨θ, hθ, hdiff, hball⟩ := exists_circle_point_near_end z ρ α β hαβ true hε
    let w := circlePoint z ρ θ
    have hside : D.segmentSide ⟨e, j⟩ w < 0 := by
      change ((w - p.point j.castSucc) / (b - p.point j.castSucc)).im < 0
      rw [← hz, im_circlePoint_div hv z hρ θ β hb]
      exact mul_neg_of_pos_of_neg ht.1
        (Real.sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr hθ.2) (abs_lt.mp hdiff).1)
    have hnear' := hnear w ⟨hright ▸ hball, (hsector ρ hρR θ hθ).1⟩
      (mul_pos_of_neg_of_neg hside (by norm_num))
    exact hnear'.symm.trans (hsector ρ hρR θ hθ).2
  exact ⟨face, hLF' ▸ hLF, hRF' ▸ hRF⟩

/-- Both consecutive segments of a route have the same plane-complement component
on their right sides at a bend. -/
theorem IsEmbedding.exists_right_component_at_bend (hD : D.IsEmbedding) (e : Fin G.edges.length)
    (i j : Fin (D.route e).segments) (hij : j.val = i.val + 1) :
    ∃ face : Set ℂ, D.IsSegmentSideComponent ⟨e, i⟩ (-1) face ∧
      D.IsSegmentSideComponent ⟨e, j⟩ (-1) face := by
  let p := D.route e
  let z := p.point i.succ
  let u := p.point i.castSucc - z
  let v := p.point j.succ - z
  have hz : z = p.point j.castSucc := (AffineMap.lineMap_apply_one _ _).symm.trans
    (eval_eq_at_bend i j hij)
  have hu : u ≠ 0 := sub_ne_zero.mpr ((hD.simple e).segment_ne i)
  have hv : v ≠ 0 := sub_ne_zero.mpr (by
    rw [hz]
    exact ((hD.simple e).segment_ne j).symm)
  have hne : u.arg ≠ v.arg := by
    intro he
    obtain ⟨s, hs, t, ht, hst⟩ := exists_small_smul_eq_of_arg_eq hu hv he zero_lt_one
    have heq : p.eval i (1 - s) = p.eval j t := by
      rw [Route.eval, AffineMap.lineMap_apply_one_sub, Route.eval, ← hz,
        AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module']
      exact congrArg (· + z) hst
    have hmem : 1 - s ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hs.2, sub_lt_self _ hs.1⟩
    have heq' := ((hD.simple e).index_time_eq_of_eval_eq_of_mem_Ioo i j hmem
      ⟨ht.1.le, ht.2.le⟩ heq).1
    omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hD.exists_right_component_at_bend_of_angles e i j hij hlt
      (by linarith [Complex.arg_le_pi v, Complex.neg_pi_lt_arg u]) rfl rfl
  · have hlt : u.arg < v.arg + 2 * Real.pi := by
      linarith [Complex.arg_le_pi u, Complex.neg_pi_lt_arg v]
    have hβ : (v.arg : Real.Angle) = ((v.arg + 2 * Real.pi : ℝ) : Real.Angle) := by
      rw [Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]
    exact hD.exists_right_component_at_bend_of_angles e i j hij hlt (by linarith) rfl hβ

/-- One component of the plane complement runs along the right side of an entire
listed route, including across all its interior bends. -/
theorem IsEmbedding.exists_right_component_along_route (hD : D.IsEmbedding)
    (e : Fin G.edges.length) :
    ∃ face : Set ℂ, ∀ i : Fin (D.route e).segments, D.IsSegmentSideComponent ⟨e, i⟩ (-1) face := by
  have hsign : (-1 : ℝ) ≠ 0 := by norm_num
  obtain ⟨face, hface⟩ := hD.exists_component_along_segment_side ⟨e, 0⟩ (-1) hsign
  refine ⟨face, fun i => ?_⟩
  induction i using Fin.induction with
  | zero => exact hface
  | succ i hi =>
    obtain ⟨next, hprev, hnext⟩ := hD.exists_right_component_at_bend e i.castSucc i.succ rfl
    exact hD.segment_side_component_unique _ hsign hprev hi ▸ hnext

end Cslib.Complexity.Graph.PolygonalDrawing
