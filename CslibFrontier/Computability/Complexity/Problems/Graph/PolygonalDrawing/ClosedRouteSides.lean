/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polygonal.Route
public import Mathlib.Topology.Connected.PathConnected
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.FaceColors
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.Rotation
import CslibFrontier.Foundations.Geometry.Polygonal.Neighborhood
import Mathlib.Analysis.Convex.PathConnected

/-!
# The two sides of a simple closed polygonal route

A simple closed route is the drawing of a one-loop graph. The side components
of its two darts therefore give distinct complement components that can be
used along every oriented segment of the route.
-/

public section

namespace Cslib.Polygonal.Route

open Set Cslib.Complexity Cslib.Complexity.Graph

/-- The right and left sides of an oriented simple closed route have distinct
plane-complement components. The respective component is the same along every
segment, with `false` for the right side and `true` for the left side. -/
theorem IsSimple.exists_distinct_side_components {p : Route} (hp : p.IsSimple)
    (hclosed : p.finish = p.start) :
    ∃ labels : Bool → Set ℂ, labels false ≠ labels true ∧
      ∀ (side : Bool) (i : Fin p.segments) (t : ℝ), t ∈ Ioo 0 1 →
        ∃ r > 0, ∀ z ∈ Metric.ball (p.eval i t) r \ p.support,
          0 < ((z - p.point i.castSucc) / (p.point i.succ - p.point i.castSucc)).im *
            (if side then 1 else -1) →
          connectedComponentIn p.supportᶜ z = labels side := by
  let G : Graph := ⟨[0], [(0, 0)]⟩
  let e₀ : Fin G.edges.length := 0
  have hvertex : ∀ d : (⟨[0], [(0, 0)]⟩ : Graph).Dart, d.vertex = 0 := by decide
  let D : PolygonalDrawing G :=
    { vertex := fun _ => p.start
      route := fun _ => p
      endpoint_eq := fun _ side => by
        cases side
        · rfl
        · exact hclosed }
  have hstart : p.eval 0 0 = p.start := by simp [Route.eval, Route.start]
  have hzero : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hEmb : D.IsEmbedding := by
    constructor
    · intro u hu v hv _
      exact (List.mem_singleton.mp hu).trans (List.mem_singleton.mp hv).symm
    · exact fun _ => hp
    · intro e i t ht v hv h
      obtain rfl := List.mem_singleton.mp hv
      have eq : p.eval i t = p.eval 0 0 := h.trans hstart.symm
      rcases hp i 0 t 0 ht hzero eq with h | ⟨h, _⟩ | ⟨h, _⟩
      · exact ⟨false, by simpa [Route.AtEnd, Route.position] using h, hvertex (e, false)⟩
      · exact ⟨false, h, hvertex (e, false)⟩
      · exact ⟨true, h, hvertex (e, true)⟩
    · intro e f h
      change Fin 1 at e f
      exact (h (Subsingleton.elim e f)).elim
  have hsupport : D.support = p.support := by
    have hmem : p.start ∈ p.support := hstart ▸ p.at_mem_support 0 hzero
    ext z
    constructor
    · rintro (⟨_, _, rfl⟩ | h)
      · exact hmem
      · obtain ⟨_, he⟩ := mem_iUnion.mp h
        exact he
    · exact fun h => .inr (mem_iUnion.mpr ⟨e₀, h⟩)
  have hdecl : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices := by
    intro v hv
    simpa [G, Graph.incidenceVertices] using hv
  obtain ⟨comp, hsides, _, hcolors⟩ :=
    hEmb.exists_complement_component_colors hEmb.realizes_rotation hdecl
  have heven : G.VertexEven (fun _ => true) := by
    intro v
    change (∑ d : Fin 1 × Bool, if Dart.vertex (G := G) d = v then true else (0 : Bool)) = false
    simp only [hvertex, Fintype.sum_prod_type, Fin.sum_univ_one, Fintype.sum_bool,
      BooleanRing.add_self, Bool.zero_eq_false]
  obtain ⟨color, hcolor⟩ := hcolors _ heven
  refine ⟨fun side => comp (e₀, side), ?_, ?_⟩
  · intro he
    change comp (e₀, false) = comp (e₀, true) at he
    have hc := hcolor e₀
    rw [he, BooleanRing.add_self, Bool.zero_eq_false] at hc
    contradiction
  · intro side i t ht
    obtain ⟨r, hr, hside⟩ := hsides (e₀, side) i t ht
    exact ⟨r, hr, fun z hz hsign => by
      rw [← hsupport]
      exact hside z (hsupport.symm ▸ hz) hsign⟩

private theorem component_eq_of_joinedIn {U : Set ℂ} {x y : ℂ} (h : JoinedIn U x y) :
    connectedComponentIn U y = connectedComponentIn U x := by
  let _ : PreconnectedSpace unitInterval := Subtype.preconnectedSpace isPreconnected_Icc
  let γ := h.somePath
  exact (connectedComponentIn_eq ((isPreconnected_range γ.continuous).subset_connectedComponentIn
    ⟨0, γ.source⟩ (range_subset_iff.mpr h.somePath_mem) ⟨1, γ.target⟩)).symm

/-- Two straight segments entering a simple closed route from the same complement
component cross its oriented segments in the same direction. The crossings are
unique and interior to both segments. -/
theorem IsSimple.mul_direction_im_pos_of_joinedIn {p : Route} (hp : p.IsSimple)
    (hclosed : p.finish = p.start) (a b : Bool → ℂ) (hne : ∀ side, a side ≠ b side)
    (i : Bool → Fin p.segments) (s t : Bool → ℝ)
    (hs : ∀ side, s side ∈ Ioo 0 1) (ht : ∀ side, t side ∈ Ioo 0 1)
    (he : ∀ side, p.eval (i side) (s side) = AffineMap.lineMap (a side) (b side) (t side))
    (huniq : ∀ side, (segment ℝ (a side) (b side) ∩ p.support).Subsingleton)
    (hj : JoinedIn p.supportᶜ (a false) (a true)) :
    let direction side := ((b side - a side) /
      (p.point (i side).succ - p.point (i side).castSucc)).im
    0 < direction false * direction true := by
  intro direction
  obtain ⟨labels, hlabels, hnear⟩ := hp.exists_distinct_side_components hclosed
  have hne' (side : Bool) : direction side ≠ 0 := by
    apply div_direction_im_ne_zero_of_unique_intersection (hp.segment_ne (i side))
      (hne side) (hs side) (ht side) (he side)
    intro x hx y hy
    exact huniq side ⟨hx.2, mem_iUnion.mpr ⟨i side, hx.1⟩⟩ ⟨hy.2, mem_iUnion.mpr ⟨i side, hy.1⟩⟩
  let tag (side : Bool) := decide (direction side < 0)
  have hcomp (side : Bool) : connectedComponentIn p.supportᶜ (a side) = labels (tag side) := by
    let γ : ℝ →ᵃ[ℝ] ℂ := AffineMap.lineMap (a side) (b side)
    have hγ : Continuous γ := AffineMap.lineMap_continuous
    obtain ⟨R, hR, hball⟩ := hnear (tag side) (i side) (s side) (hs side)
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp
      hγ.continuousAt R hR
    let ε := min δ (t side) / 2
    have hε : 0 < ε := half_pos (lt_min hδ (ht side).1)
    have hεδ : ε < δ := (half_lt_self (lt_min hδ (ht side).1)).trans_le (min_le_left _ _)
    have hεt : ε < t side := (half_lt_self (lt_min hδ (ht side).1)).trans_le (min_le_right _ _)
    let r := t side - ε
    have hr0 : 0 ≤ r := sub_nonneg.mpr hεt.le
    have hrt : r < t side := sub_lt_self _ hε
    have hpt : γ (t side) ∈ p.support := he side ▸
      p.at_mem_support (i side) ⟨(hs side).1.le, (hs side).2.le⟩
    have hbefore (x : ℝ) (hx : x ∈ Icc 0 r) : γ x ∈ p.supportᶜ := by
      intro h
      have hxt : x < t side := hx.2.trans_lt hrt
      have heq : γ x = γ (t side) := huniq side
        ⟨lineMap_mem_segment ℝ _ _ ⟨hx.1, (hxt.trans (ht side).2).le⟩, h⟩
        ⟨lineMap_mem_segment ℝ _ _ ⟨(ht side).1.le, (ht side).2.le⟩, hpt⟩
      exact hxt.ne (AffineMap.lineMap_injective ℝ (hne side) heq)
    have hconn : IsPathConnected (γ '' Icc 0 r) :=
      ((convex_Icc 0 r).isPathConnected ⟨r, hr0, le_rfl⟩).image hγ
    have hjoin : JoinedIn p.supportᶜ (a side) (γ r) :=
      hconn.joinedIn _ ⟨0, ⟨le_rfl, hr0⟩, AffineMap.lineMap_apply_zero _ _⟩
        _ ⟨r, ⟨hr0, le_rfl⟩, rfl⟩ |>.mono (by
          rintro _ ⟨x, hx, rfl⟩
          exact hbefore x hx)
    have hrball : γ r ∈ Metric.ball (p.eval (i side) (s side)) R := by
      rw [he side]
      apply hclose
      rw [Real.dist_eq, show r - t side = -ε by dsimp [r]; ring, abs_neg, abs_of_pos hε]
      exact hεδ
    have hsign : 0 < (r - t side) * direction side * (if tag side then 1 else -1) := by
      have hrneg : r - t side < 0 := sub_neg.mpr hrt
      by_cases h : direction side < 0
      · simpa only [tag, decide_eq_true h, ↓reduceIte, mul_one] using mul_pos_of_neg_of_neg hrneg h
      · have hd : 0 < direction side := (le_of_not_gt h).lt_of_ne (hne' side).symm
        simpa only [tag, decide_eq_false h, Bool.false_eq_true, ↓reduceIte, mul_neg_one, neg_pos]
          using mul_neg_of_neg_of_pos hrneg hd
    apply (component_eq_of_joinedIn hjoin).symm.trans
    refine hball _ ⟨hrball, hbefore r ⟨hr0, le_rfl⟩⟩ ?_
    rw [lineMap_side_eq_mul_of_intersection (hp.segment_ne (i side)) (he side)]
    exact hsign
  have hinj : Function.Injective labels := by
    intro x y he
    cases x <;> cases y
    · rfl
    · exact (hlabels he).elim
    · exact (hlabels he.symm).elim
    · rfl
  have htag := hinj ((hcomp false).symm.trans ((component_eq_of_joinedIn hj).symm.trans
    (hcomp true)))
  by_cases h : direction false < 0
  · have ht' : tag true = true := htag.symm.trans (decide_eq_true h)
    have h' : direction true < 0 := decide_eq_true_eq.mp ht'
    exact mul_pos_of_neg_of_neg h h'
  · have ht' : tag true = false := htag.symm.trans (decide_eq_false h)
    have h' : ¬ direction true < 0 := decide_eq_false_iff_not.mp ht'
    exact mul_pos ((le_of_not_gt h).lt_of_ne (hne' false).symm)
      ((le_of_not_gt h').lt_of_ne (hne' true).symm)

end Cslib.Polygonal.Route
