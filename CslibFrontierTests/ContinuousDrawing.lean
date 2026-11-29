/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

-- upstream: candidate

import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.ComplementTransport
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.GridBoundary
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.FaceSamples
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.ProtectedMiddle
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.VertexStars
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.Star
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.TopologicalSupport
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.IntervalOrder
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Star
import CslibFrontier.Foundations.Geometry.ArcComplement
import CslibFrontier.Foundations.Geometry.ComplementLogarithm
import CslibFrontier.Foundations.Geometry.Polygonal.RayParity
import CslibFrontier.Foundations.Geometry.Polygonal.Segment
import CslibFrontier.Foundations.Geometry.Polygonal.SimpleReplacement
import CslibFrontier.Foundations.Geometry.StripCrossing
import CslibFrontier.Foundations.Topology.PathConnected
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Continuous disk cuts for a nonempty drawing -/

open Cslib.Complexity Cslib.Polygonal Set

private abbrev twoEdges : Graph := ⟨[0, 1, 2, 3], [(0, 1), (1, 2)]⟩

private theorem edgeEndpoint_twoEdges (e : Fin twoEdges.edges.length) (side : Bool) :
    twoEdges.edgeEndpoint e side = e.val + if side then 1 else 0 := by
  fin_cases e <;> cases side <;> decide

private noncomputable def drawing : twoEdges.ContinuousDrawing where
  vertex := fun v => (v : ℂ)
  route e :=
    { toFun := fun t : unitInterval => (((e.val : ℝ) + t : ℝ) : ℂ)
      continuous_toFun := Complex.continuous_ofReal.comp
        (continuous_const.add continuous_subtypeVal)
      source' := by
        change (((e.val : ℝ) + 0 : ℝ) : ℂ) = (twoEdges.edgeEndpoint e false : ℂ)
        rw [edgeEndpoint_twoEdges]
        norm_num
      target' := by
        change (((e.val : ℝ) + 1 : ℝ) : ℂ) = (twoEdges.edgeEndpoint e true : ℂ)
        rw [edgeEndpoint_twoEdges]
        norm_num }

private theorem extend_drawing (e : Fin twoEdges.edges.length) {t : ℝ}
    (ht : t ∈ Icc 0 1) : (drawing.route e).extend t = (((e.val : ℝ) + t : ℝ) : ℂ) :=
  (Path.extend_apply _ ht).trans rfl

private theorem drawing_embedding : drawing.IsEmbedding where
  vertices_injective := by
    intro u _ v _ h
    change (u : ℂ) = (v : ℂ) at h
    exact_mod_cast h
  simple := by
    intro e a ha b hb h
    rw [extend_drawing e ⟨ha.1.le, ha.2.le⟩, extend_drawing e ⟨hb.1.le, hb.2.le⟩] at h
    exact add_left_cancel (Complex.ofReal_injective h)
  vertex_contacts := by
    intro e t ht v hv h
    rw [extend_drawing e ⟨ht.1.le, ht.2.le⟩] at h
    change (((e.val : ℝ) + t : ℝ) : ℂ) = (v : ℂ) at h
    have hre := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.natCast_re] at hre
    have hv' : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by
      simpa [twoEdges] using hv
    rcases hv' with rfl | rfl | rfl | rfl <;> fin_cases e <;>
      norm_num at hre <;> linarith [ht.1, ht.2]
  edge_contacts := by
    intro e f hne a b ha hb heq
    rw [extend_drawing e ⟨ha.1.le, ha.2.le⟩, extend_drawing f ⟨hb.1.le, hb.2.le⟩] at heq
    have hre := Complex.ofReal_injective heq
    fin_cases e <;> fin_cases f <;> try exact hne rfl
    all_goals
      norm_num at hre
      linarith [ha.1, ha.2, hb.1, hb.2]

-- The two ends of an edge can be confined in different neighborhoods.
example :
    let e : Fin twoEdges.edges.length := ⟨0, by decide⟩
    ∃ cuts : drawing.DiskCuts,
      (∀ t ∈ Icc 0 (cuts.start e), ((drawing.route e).extend t).re < 1 / 4) ∧
      ∀ t ∈ Icc (cuts.finish e) 1, 3 / 4 < ((drawing.route e).extend t).re := by
  dsimp only
  let U (v : ℕ) := {z : ℂ | |z.re - (v : ℝ)| < 1 / 4}
  have hU (v : ℕ) : IsOpen (U v) :=
    isOpen_lt (Complex.continuous_re.sub continuous_const).abs continuous_const
  have hV (v : ℕ) : drawing.vertex v ∈ U v := by
    change |(v : ℂ).re - (v : ℝ)| < 1 / 4
    rw [Complex.natCast_re, sub_self, abs_zero]
    norm_num
  have hdecl : ∀ v ∈ twoEdges.incidenceVertices, v ∈ twoEdges.vertices := by decide
  obtain ⟨cuts, _, hstart, hfinish⟩ :=
    drawing_embedding.exists_diskCuts_within_vertex_neighborhoods hdecl U hU (fun v _ => hV v)
  let e : Fin twoEdges.edges.length := ⟨0, by decide⟩
  refine ⟨cuts, ?_, ?_⟩
  · intro t ht
    have hl : |((drawing.route e).extend t).re - ((0 : ℕ) : ℝ)| < 1 / 4 := hstart e t ht
    linarith [(abs_lt.mp hl).2]
  · intro t ht
    have hr : |((drawing.route e).extend t).re - ((1 : ℕ) : ℝ)| < 1 / 4 := hfinish e t ht
    linarith [(abs_lt.mp hr).1]

-- A specified edge midpoint survives cuts confined to the complement of that point.
example : ∃ cuts : drawing.DiskCuts, ((1 / 2 : ℝ) : ℂ) ∈ cuts.support := by
  let q : ℂ := ((1 / 2 : ℝ) : ℂ)
  have hdecl : ∀ v ∈ twoEdges.incidenceVertices, v ∈ twoEdges.vertices := by decide
  have hV : ∀ v ∈ twoEdges.vertices, drawing.vertex v ∈ ({q} : Set ℂ)ᶜ := by
    intro v hv
    have hv' : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by simpa [twoEdges] using hv
    intro he
    have hr := congrArg Complex.re (mem_singleton_iff.mp he)
    simp only [drawing, Complex.natCast_re, q, Complex.ofReal_re] at hr
    rcases hv' with rfl | rfl | rfl | rfl <;> norm_num at hr
  obtain ⟨cuts, hs⟩ := drawing_embedding.exists_diskCuts_preserving_support_outside hdecl
    isClosed_singleton.isOpen_compl hV
  let e : Fin twoEdges.edges.length := ⟨0, by decide⟩
  have he : (drawing.route e).extend (1 / 2) = q := by
    rw [extend_drawing e ⟨by norm_num, by norm_num⟩]
    norm_num [e, q]
  have hD : q ∈ drawing.support \ ({q} : Set ℂ)ᶜ :=
    ⟨Or.inr (mem_iUnion.mpr ⟨e, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, he⟩⟩), by simp⟩
  exact ⟨cuts, (hs.symm ▸ hD).1⟩

-- The adjacent edges keep distinct contacts at their shared vertex and miss the isolated disk.
example :
    let e : Fin twoEdges.edges.length := ⟨0, by decide⟩
    let f : Fin twoEdges.edges.length := ⟨1, by decide⟩
    ∃ (cuts : drawing.DiskCuts) (p q : Route), Function.Injective cuts.contact ∧
      p.finish = cuts.contact (e, true) ∧ q.start = cuts.contact (f, false) ∧
      Disjoint p.support q.support ∧ Disjoint p.support (cuts.radialSegment (f, false)) ∧
      Disjoint p.support (Metric.closedBall (drawing.vertex 3) (cuts.radius 3 / 2)) ∧
      p.support ⊆ {z : ℂ | z.re < 3} ∧
      (∀ z ∈ cuts.radialSegment (e, true), z ∈ cuts.radialSegment (f, false) →
        z = drawing.vertex 1) := by
  have hdecl : ∀ v ∈ twoEdges.incidenceVertices, v ∈ twoEdges.vertices := by decide
  obtain ⟨cuts⟩ := drawing_embedding.exists_diskCuts hdecl
  let W : Set ℂ := {z | z.re < 3}
  have hW : IsOpen W := isOpen_lt Complex.continuous_re continuous_const
  have htrim (e : Fin twoEdges.edges.length) : cuts.trimmed e ⊆ W := by
    rintro _ ⟨t, ht, rfl⟩
    have ht' : t ∈ Icc 0 1 :=
      ⟨(cuts.start_mem e).1.le.trans ht.1, ht.2.trans (cuts.finish_mem e).2.le⟩
    change ((drawing.route e).extend t).re < 3
    rw [extend_drawing e ht', Complex.ofReal_re]
    fin_cases e <;> norm_num <;> linarith [ht'.2]
  obtain ⟨p, hends, hsep, hdisks, hsegments, hWroute⟩ :=
    cuts.exists_polygonal_middle_routes drawing_embedding hdecl
      (W := fun _ => W) (fun _ => hW) htrim
  let e : Fin twoEdges.edges.length := ⟨0, by decide⟩
  let f : Fin twoEdges.edges.length := ⟨1, by decide⟩
  refine ⟨cuts, p e, p f, cuts.contact_injective drawing_embedding,
    (hends e).2, (hends f).1, hsep (by decide), hsegments e (f, false) (by decide),
    hdisks e 3 (by decide), hWroute e, ?_⟩
  intro z hz hz'
  exact (cuts.eq_vertex_of_mem_radialSegments drawing_embedding hdecl
    (by decide) hz hz').2

-- The attached edges meet at the common named vertex, using their correct endpoints.
example :
    let e : Fin twoEdges.edges.length := ⟨0, by decide⟩
    let f : Fin twoEdges.edges.length := ⟨1, by decide⟩
    ∃ P : twoEdges.PolygonalDrawing, P.IsEmbedding ∧ (P.route e).finish = (P.route f).start ∧
      ∀ (i : Fin (P.route e).segments) (j : Fin (P.route f).segments) (s t : ℝ),
        s ∈ Icc 0 1 → t ∈ Icc 0 1 → (P.route e).eval i s = (P.route f).eval j t →
          (P.route e).AtEnd i s true ∧ (P.route f).AtEnd j t false := by
  have hdecl : ∀ v ∈ twoEdges.incidenceVertices, v ∈ twoEdges.vertices := by decide
  obtain ⟨cuts⟩ := drawing_embedding.exists_diskCuts hdecl
  obtain ⟨P, hP, _, _⟩ :=
    cuts.exists_polygonal_embedding drawing_embedding hdecl isClosed_empty disjoint_bot_right
  let e : Fin twoEdges.edges.length := ⟨0, by decide⟩
  let f : Fin twoEdges.edges.length := ⟨1, by decide⟩
  have hshared : Graph.Dart.vertex (G := twoEdges) (e, true) =
      Graph.Dart.vertex (G := twoEdges) (f, false) := by decide
  have he : (P.route e).finish = P.vertex (Graph.Dart.vertex (G := twoEdges) (e, true)) :=
    P.endpoint_eq e true
  have hf : (P.route f).start = P.vertex (Graph.Dart.vertex (G := twoEdges) (f, false)) :=
    P.endpoint_eq f false
  refine ⟨P, hP, he.trans ((congrArg P.vertex hshared).trans hf.symm), ?_⟩
  intro i j s t hs ht heq
  obtain ⟨b, c, hb, hc, hbc⟩ := hP.edge_contacts e f (by decide) i j s t hs ht heq
  have onlyShared : ∀ b c : Bool, Graph.Dart.vertex (G := twoEdges) (e, b) =
      Graph.Dart.vertex (G := twoEdges) (f, c) → b = true ∧ c = false := by decide
  obtain ⟨rfl, rfl⟩ := onlyShared b c hbc
  exact ⟨hb, hc⟩

-- The route from 0 to 4 retraces part of its real-axis support.
private noncomputable def backtracking : Route := ((Route.line 0 3).append 1).append 4

example : ∃ q : Route, q.IsSimple ∧ q.start = 0 ∧ q.finish = 4 ∧
    q.support ⊆ backtracking.support := by
  have hs : backtracking.start = 0 := rfl
  have hf : backtracking.finish = 4 := rfl
  have hne : backtracking.start ≠ backtracking.finish := by
    rw [hs, hf]
    norm_num
  obtain ⟨q, hq, hstart, hfinish, hsub⟩ :=
    backtracking.exists_simple_replacement_subset_support hne
  exact ⟨q, hq, hstart.trans hs, hfinish.trans hf, hsub⟩

-- A simple middle route avoids the protected segment of the adjacent edge.
example :
    let e : Fin twoEdges.edges.length := ⟨0, by decide⟩
    let f : Fin twoEdges.edges.length := ⟨1, by decide⟩
    ∃ (cuts : drawing.DiskCuts) (q : Route), q.IsSimple ∧
      q.finish = cuts.innerContact (e, true) ∧
      Disjoint q.support (cuts.innerSegment (f, false)) := by
  have hdecl : ∀ v ∈ twoEdges.incidenceVertices, v ∈ twoEdges.vertices := by decide
  obtain ⟨cuts⟩ := drawing_embedding.exists_diskCuts hdecl
  obtain ⟨q, hends, _, _, _, hstub⟩ :=
    cuts.exists_simple_middle_routes drawing_embedding hdecl
      (U := fun _ => univ) (fun _ => isOpen_univ) (fun _ => subset_univ _)
  let e : Fin twoEdges.edges.length := ⟨0, by decide⟩
  let f : Fin twoEdges.edges.length := ⟨1, by decide⟩
  refine ⟨cuts, q e, (hends e).1, (hends e).2.2, Set.disjoint_left.mpr ?_⟩
  intro z hz hseg
  exact (by decide : f ≠ e) (hstub e (f, false) z hseg hz).1

private abbrev oneLoop : Graph := ⟨[0], [(0, 0)]⟩

private noncomputable def loopDrawing : oneLoop.ContinuousDrawing where
  vertex := fun _ => 1
  route _ :=
    { toFun := fun t : unitInterval => circleMap 0 1 ((2 * Real.pi) * (t : ℝ))
      continuous_toFun := by
        unfold circleMap
        fun_prop
      source' := by simp [circleMap]
      target' := by
        change circleMap 0 1 ((2 * Real.pi) * 1) = 1
        rw [mul_one, ← zero_add (2 * Real.pi), periodic_circleMap]
        simp [circleMap] }

private theorem loopDrawing_extend (e : Fin oneLoop.edges.length) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (loopDrawing.route e).extend t = circleMap 0 1 ((2 * Real.pi) * t) :=
  (Path.extend_apply _ ht).trans rfl

private theorem loopDrawing_injOn (e : Fin oneLoop.edges.length) :
    InjOn (loopDrawing.route e).extend (Ico 0 1) := by
  intro s hs t ht he
  have hpos : 0 < 2 * Real.pi := by positivity
  have hscale {u : ℝ} (hu : u ∈ Ico 0 1) : (2 * Real.pi) * u ∈ Ico 0 (2 * Real.pi) :=
    ⟨mul_nonneg hpos.le hu.1, mul_lt_of_lt_one_right hpos hu.2⟩
  rw [loopDrawing_extend e ⟨hs.1, hs.2.le⟩,
    loopDrawing_extend e ⟨ht.1, ht.2.le⟩] at he
  exact mul_left_cancel₀ hpos.ne'
    ((injOn_circleMap_of_abs_sub_le' (c := 0) one_ne_zero (by rw [sub_zero]))
      (hscale hs) (hscale ht) he)

private theorem loopDrawing_embedding : loopDrawing.IsEmbedding where
  vertices_injective := by
    intro u hu v hv _
    exact (List.mem_singleton.mp hu).trans (List.mem_singleton.mp hv).symm
  simple := fun e => (loopDrawing_injOn e).mono Ioo_subset_Ico_self
  vertex_contacts := by
    intro e t ht v _ he
    have hz : (loopDrawing.route e).extend 0 = loopDrawing.vertex v :=
      (loopDrawing.route e).extend_zero
    exact ht.1.ne'
      (loopDrawing_injOn e ⟨ht.1.le, ht.2⟩ ⟨le_rfl, zero_lt_one⟩ (he.trans hz.symm))
  edge_contacts := by
    intro e f hne
    apply (hne ?_).elim
    fin_cases e
    fin_cases f
    rfl

private theorem loopDrawing_support : loopDrawing.support = Metric.sphere (0 : ℂ) 1 := by
  ext z
  constructor
  · rintro (hz | hz)
    · obtain ⟨v, _, rfl⟩ := hz
      exact mem_sphere_zero_iff_norm.mpr norm_one
    · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.mp hz
      rw [loopDrawing_extend e ht, mem_sphere_zero_iff_norm, norm_circleMap_zero, abs_one]
  · intro hz
    let θ := if z.arg < 0 then z.arg + 2 * Real.pi else z.arg
    have hθ : θ ∈ Icc (0 : ℝ) (2 * Real.pi) := by
      unfold θ
      split_ifs with h
      · constructor <;> linarith [Complex.neg_pi_lt_arg z, Real.pi_pos]
      · constructor <;> linarith [Complex.arg_le_pi z, Real.pi_pos]
    have hcircle : circleMap 0 1 θ = z := by
      have he := circleMap_zero_norm_arg z
      rw [mem_sphere_zero_iff_norm.mp hz] at he
      unfold θ
      split_ifs
      · exact (periodic_circleMap 0 1 z.arg).trans he
      · exact he
    let e : Fin oneLoop.edges.length := ⟨0, by decide⟩
    let t := θ / (2 * Real.pi)
    have hp : 0 < 2 * Real.pi := by positivity
    have ht : t ∈ Icc 0 1 := ⟨div_nonneg hθ.1 hp.le, (div_le_one hp).mpr hθ.2⟩
    apply Or.inr
    refine mem_iUnion.mpr ⟨e, t, ht, ?_⟩
    rw [loopDrawing_extend e ht, show 2 * Real.pi * t = θ by
      exact mul_div_cancel₀ _ hp.ne']
    exact hcircle

private theorem joinedIn_loopDrawing_compl : JoinedIn loopDrawing.supportᶜ (2 : ℂ) 3 := by
  rw [loopDrawing_support]
  let U := {z : ℂ | 1 < z.re}
  have hU : Convex ℝ U := (convex_Ioi 1).linear_preimage Complex.reLm
  have h2U : (2 : ℂ) ∈ U := by norm_num [U]
  have h3U : (3 : ℂ) ∈ U := by norm_num [U]
  refine ((hU.isPathConnected ⟨2, h2U⟩).joinedIn _ h2U _ h3U).mono ?_
  intro z hz hmem
  exact (show 1 < z.re from hz).not_ge
    ((Complex.re_le_norm z).trans (mem_sphere_zero_iff_norm.mp hmem).le)

private theorem not_joinedIn_loopDrawing_compl_of_norm {w : ℂ} (hw : 1 ≤ ‖w‖) :
    ¬ JoinedIn loopDrawing.supportᶜ (0 : ℂ) w := by
  rw [loopDrawing_support]
  intro hj
  have hp := isPreconnected_range hj.somePath.continuous
  obtain ⟨z, ⟨t, rfl⟩, hz⟩ := hp.intermediate_value
    (⟨0, hj.somePath.source⟩ : (0 : ℂ) ∈ range hj.somePath)
    (⟨1, hj.somePath.target⟩ : w ∈ range hj.somePath)
    continuous_norm.continuousOn ⟨by rw [norm_zero]; exact zero_le_one, hw⟩
  exact hj.somePath_mem t (mem_sphere_zero_iff_norm.mpr hz)

private theorem not_joinedIn_loopDrawing_compl : ¬ JoinedIn loopDrawing.supportᶜ (0 : ℂ) 2 :=
  not_joinedIn_loopDrawing_compl_of_norm (by norm_num)

-- Access paths to the loop's vertex continue into the cut disk on opposite sides.
example : ∃ (cuts : loopDrawing.DiskCuts) (a b : ℂ),
    a ∈ Metric.ball 1 (cuts.radius 0 / 4) ∧ b ∈ Metric.ball 1 (cuts.radius 0 / 4) ∧
      JoinedIn cuts.supportᶜ 0 a ∧ JoinedIn cuts.supportᶜ 2 b ∧
      ¬ JoinedIn cuts.supportᶜ a b ∧
      ∃ (ρ : ℝ) (a' b' : ℂ), a' ∈ Metric.sphere 1 ρ ∧ b' ∈ Metric.sphere 1 ρ ∧
        a' ∉ loopDrawing.support ∧ b' ∉ loopDrawing.support ∧
        JoinedIn (cuts.supportᶜ ∩ Metric.closedBall 1 ρ) a a' ∧
        JoinedIn (cuts.supportᶜ ∩ Metric.closedBall 1 ρ) b b' ∧
        ¬ JoinedIn loopDrawing.supportᶜ a' b' := by
  have hdecl : ∀ v ∈ oneLoop.incidenceVertices, v ∈ oneLoop.vertices := by decide
  have hv : 0 ∈ oneLoop.vertices := by decide
  let K : Set ℂ := {0, 2}
  have hK : IsClosed K := ((Set.finite_singleton (2 : ℂ)).insert 0).isClosed
  have hKvertex (v : ℕ) (_ : v ∈ oneLoop.vertices) : loopDrawing.vertex v ∉ K := by
    change (1 : ℂ) ∉ K
    norm_num [K]
  obtain ⟨cuts, E, W, ρ, hscale, _, hKW, _, hmatch, _, _, _, hanchors⟩ :=
    loopDrawing_embedding.exists_diskCuts_preserving_frontiers hdecl zero_lt_one hK hKvertex
  let x (side : Bool) : ℂ := if side then 2 else 0
  let p (side : Bool) : Path (loopDrawing.vertex 0) (x side) := Path.segment _ _
  have hp (side : Bool) (t : unitInterval) (ht : t ≠ 0) : p side t ∉ loopDrawing.support := by
    have ht₀ : 0 < (t : ℝ) := t.property.1.lt_of_ne (fun h => ht (Subtype.ext h.symm))
    have ht₁ : (t : ℝ) ≤ 1 := t.property.2
    rw [loopDrawing_support, mem_sphere_zero_iff_norm]
    change ‖AffineMap.lineMap (1 : ℂ) (x side) (t : ℝ)‖ ≠ 1
    cases side
    · have he : AffineMap.lineMap (1 : ℂ) (x false) (t : ℝ) = ((1 - (t : ℝ) : ℝ) : ℂ) := by
        simp [x, AffineMap.lineMap_apply_module, Complex.ofReal_sub, Complex.real_smul]
      rw [he, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ht₁)]
      linarith
    · have he : AffineMap.lineMap (1 : ℂ) (x true) (t : ℝ) = ((1 + (t : ℝ) : ℝ) : ℂ) := by
        simp only [x, ↓reduceIte, AffineMap.lineMap_apply_module, Complex.real_smul,
          Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one]
        ring
      rw [he, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
  have hpoint (side : Bool) : cuts.radius 0 < dist (x side) (loopDrawing.vertex 0) := by
    have h := (hscale 0 hv).1.trans_le (hscale 0 hv).2
    change cuts.radius 0 < dist (x side) 1
    cases side <;> norm_num [x, dist_eq_norm] <;> linarith
  have hacc (side : Bool) :
      ∃ z ∈ Metric.ball 1 (cuts.radius 0 / 4), JoinedIn cuts.supportᶜ (x side) z := by
    obtain ⟨t, ht, _, hj⟩ := cuts.exists_last_contact_with_access_ray hdecl hv (p side)
      (hp side) (hpoint side) (fun w hw hne => (hne (by simpa using hw)).elim)
    refine ⟨AffineMap.lineMap _ (p side t) (1 / 8), ?_, hj (1 / 8) (by constructor <;> norm_num)⟩
    change dist (AffineMap.lineMap (loopDrawing.vertex 0) (p side t) (1 / 8))
      (loopDrawing.vertex 0) < cuts.radius 0 / 4
    rw [dist_lineMap_left, dist_comm (loopDrawing.vertex 0), Metric.mem_sphere.mp ht]
    norm_num
    linarith [cuts.radius_pos 0 hv]
  obtain ⟨a, haDisk, ha⟩ := hacc false
  obtain ⟨b, hbDisk, hb⟩ := hacc true
  suffices hsep : ¬ JoinedIn cuts.supportᶜ a b by
    have hbound : cuts.radius 0 / 4 ≤ ρ 0 := by
      linarith [(hscale 0 hv).1, cuts.radius_pos 0 hv]
    obtain ⟨a', ha', haD, haPath, haLabel⟩ :=
      hanchors 0 hv a (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall hbound) haDisk) ha.target_mem
    obtain ⟨b', hb', hbD, hbPath, hbLabel⟩ :=
      hanchors 0 hv b (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall hbound) hbDisk) hb.target_mem
    refine ⟨cuts, a, b, haDisk, hbDisk, ha, hb, hsep,
      ρ 0, a', b', ha', hb', haD, hbD, haPath, hbPath, fun hj => ?_⟩
    apply hsep
    apply (cuts.isCompact_support.isClosed.isOpen_compl.joinedIn_iff_connectedComponentIn_eq
      ha.target_mem hb.target_mem).mpr
    exact haLabel.symm.trans
      ((congrArg (fun C => (E C).val) (Subtype.ext hj.connectedComponentIn_eq)).trans hbLabel)
  intro hab
  have h0 : (0 : ℂ) ∉ loopDrawing.support := by
    have h := hp false 1 one_ne_zero
    rwa [(p false).target] at h
  let C : {C : Set ℂ | ∃ z ∉ loopDrawing.support,
      connectedComponentIn loopDrawing.supportᶜ z = C} := ⟨_, 0, h0, rfl⟩
  have h0W : (0 : ℂ) ∈ W := hKW (mem_insert _ _)
  have h2W : (2 : ℂ) ∈ W := hKW (mem_insert_of_mem _ (mem_singleton _))
  have h0C : (0 : ℂ) ∈ (E C).val := by
    have hm : (0 : ℂ) ∈ C.val ∩ W := ⟨mem_connectedComponentIn h0, h0W⟩
    rw [hmatch C] at hm
    exact hm.1
  obtain ⟨z, _, hz⟩ := (E C).property
  have h0cut : connectedComponentIn cuts.supportᶜ (0 : ℂ) = (E C).val :=
    (connectedComponentIn_eq (hz.symm ▸ h0C)).symm.trans hz
  have hjoined : JoinedIn cuts.supportᶜ (0 : ℂ) 2 := ha.trans (hab.trans hb.symm)
  have h2cut : (2 : ℂ) ∈ (E C).val := by
    rw [← h0cut, hjoined.connectedComponentIn_eq]
    exact mem_connectedComponentIn hjoined.target_mem
  have h2C : (2 : ℂ) ∈ C.val := by
    have hm : (2 : ℂ) ∈ (E C).val ∩ W := ⟨h2cut, h2W⟩
    rw [← hmatch C] at hm
    exact hm.1
  have h2 : (2 : ℂ) ∉ loopDrawing.support := connectedComponentIn_subset _ _ h2C
  exact not_joinedIn_loopDrawing_compl
    ((loopDrawing.isCompact_support.isClosed.isOpen_compl.joinedIn_iff_connectedComponentIn_eq
      h0 h2).mpr (connectedComponentIn_eq h2C))

-- One choice of cuts protects an entire exterior circle from the interior point.
example : ∃ cuts : loopDrawing.DiskCuts, Disjoint cuts.support (insert 0 (Metric.sphere 0 2)) ∧
    ∀ z ∈ Metric.sphere (0 : ℂ) 2, ¬ JoinedIn cuts.supportᶜ (0 : ℂ) z := by
  have hdecl : ∀ v ∈ oneLoop.incidenceVertices, v ∈ oneLoop.vertices := by decide
  let K := insert (0 : ℂ) (Metric.sphere 0 2)
  have hK : IsClosed K := by
    simpa only [singleton_union] using
      (isClosed_singleton (x := (0 : ℂ))).union (isCompact_sphere (0 : ℂ) 2).isClosed
  have havoid : Disjoint loopDrawing.support K := by
    apply Set.disjoint_left.mpr
    intro z hz hzK
    have hnorm := mem_sphere_zero_iff_norm.mp (loopDrawing_support ▸ hz)
    rcases hzK with hz0 | hz2
    · rw [hz0, norm_zero] at hnorm
      exact zero_ne_one hnorm
    · have he := mem_sphere_zero_iff_norm.mp hz2
      linarith
  obtain ⟨cuts, hc, hj⟩ := loopDrawing_embedding.exists_diskCuts_preserving_joins_on_closed
    hdecl hK havoid
  refine ⟨cuts, hc, fun z hz hj' => ?_⟩
  have hz' : 1 ≤ ‖z‖ := by rw [mem_sphere_zero_iff_norm.mp hz]; norm_num
  exact not_joinedIn_loopDrawing_compl_of_norm hz'
    ((hj 0 (mem_insert _ _) z (mem_insert_of_mem _ hz)).mp hj')

-- Small cuts preserve a point on the frontier of the component containing the loop's center.
example : ∃ cuts : loopDrawing.DiskCuts, (∀ v ∈ oneLoop.vertices, cuts.radius v < 1 / 100) ∧
    (0 : ℂ) ∉ cuts.support ∧
    (-1 : ℂ) ∈ frontier (connectedComponentIn cuts.supportᶜ (0 : ℂ)) := by
  have hdecl : ∀ v ∈ oneLoop.incidenceVertices, v ∈ oneLoop.vertices := by decide
  have hcenter : (0 : ℂ) ∉ loopDrawing.support := by
    rw [loopDrawing_support, mem_sphere_zero_iff_norm, norm_zero]
    exact zero_ne_one
  let C : {C : Set ℂ | ∃ z ∉ loopDrawing.support,
      connectedComponentIn loopDrawing.supportᶜ z = C} := ⟨_, 0, hcenter, rfl⟩
  have hball : Metric.ball (0 : ℂ) 1 ⊆ C.val := by
    intro z hz
    have hj := ((convex_ball (0 : ℂ) 1).isPathConnected
      ⟨0, Metric.mem_ball_self zero_lt_one⟩).joinedIn _ (Metric.mem_ball_self zero_lt_one) _ hz
    have hsub : Metric.ball (0 : ℂ) 1 ⊆ loopDrawing.supportᶜ := fun {_} hw hs =>
      (mem_ball_zero_iff.mp hw).ne (mem_sphere_zero_iff_norm.mp (loopDrawing_support ▸ hs))
    change z ∈ connectedComponentIn loopDrawing.supportᶜ (0 : ℂ)
    rw [(hj.mono hsub).connectedComponentIn_eq]
    exact mem_connectedComponentIn (hsub hz)
  have hboundary : (-1 : ℂ) ∈ frontier C.val := by
    rw [frontier_eq_closure_inter_closure]
    refine ⟨closure_mono hball ?_, subset_closure ?_⟩
    · rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff, norm_neg, norm_one]
    · intro hm
      have hout := connectedComponentIn_subset _ _ hm
      apply hout
      rw [loopDrawing_support, mem_sphere_zero_iff_norm, norm_neg, norm_one]
  let K : Set ℂ := {0, -1}
  have hK : IsClosed K := ((Set.finite_singleton (-1 : ℂ)).insert 0).isClosed
  have hKvertex (v : ℕ) (_ : v ∈ oneLoop.vertices) : loopDrawing.vertex v ∉ K := by
    change (1 : ℂ) ∉ K
    norm_num [K]
  obtain ⟨cuts, e, W, _, hscale, _, hKW, hsupport, hcomponents, hfrontiers, _, _, _⟩ :=
    loopDrawing_embedding.exists_diskCuts_preserving_frontiers hdecl
      (show (0 : ℝ) < 1 / 100 by norm_num) hK hKvertex
  have hsmall v hv := (hscale v hv).1.trans_le (hscale v hv).2
  have h0W : (0 : ℂ) ∈ W := hKW (mem_insert _ _)
  have h0cut : (0 : ℂ) ∉ cuts.support := by
    intro hm
    have hmem : (0 : ℂ) ∈ cuts.support ∩ W := ⟨hm, h0W⟩
    rw [← hsupport] at hmem
    exact hcenter hmem.1
  have h0component : (0 : ℂ) ∈ (e C).val := by
    have hm : (0 : ℂ) ∈ C.val ∩ W := ⟨mem_connectedComponentIn hcenter, h0W⟩
    rw [hcomponents C] at hm
    exact hm.1
  obtain ⟨z, _, hz⟩ := (e C).property
  have hcomponent : connectedComponentIn cuts.supportᶜ (0 : ℂ) = (e C).val :=
    (connectedComponentIn_eq (hz.symm ▸ h0component)).symm.trans hz
  have hm : (-1 : ℂ) ∈ frontier C.val ∩ W :=
    ⟨hboundary, hKW (mem_insert_of_mem _ (mem_singleton _))⟩
  rw [hfrontiers C] at hm
  exact ⟨cuts, hsmall, h0cut, hcomponent.symm ▸ hm.1⟩

-- The unit circle distinguishes an exterior pair from an interior/exterior pair.
example :
    let A := Metric.sphere (0 : ℂ) 1
    (∃ g : C(↥A, ℂ), ∀ z, Complex.exp (g z) = ((z : ℂ) - 2) / ((z : ℂ) - 3)) ∧
    ¬ (∃ g : C(↥A, ℂ), ∀ z, Complex.exp (g z) = (z : ℂ) / ((z : ℂ) - 2)) := by
  let A := Metric.sphere (0 : ℂ) 1
  have hA : IsCompact A := isCompact_sphere _ _
  have hnorm : ∀ z ∈ A, ‖z‖ = 1 := fun _ hz => mem_sphere_zero_iff_norm.mp hz
  have h0 : (0 : ℂ) ∉ A := fun h => by simpa only [norm_zero, zero_ne_one] using hnorm 0 h
  have h2 : (2 : ℂ) ∉ A := fun h => by have hn := hnorm 2 h; norm_num at hn
  have h3 : (3 : ℂ) ∉ A := fun h => by have hn := hnorm 3 h; norm_num at hn
  change (∃ g : C(↥A, ℂ), ∀ z, Complex.exp (g z) = ((z : ℂ) - 2) / ((z : ℂ) - 3)) ∧ _
  constructor
  · apply (Cslib.joinedIn_compl_iff_exists_log_ratio hA h2 h3).mp
    simpa only [loopDrawing_support, A] using joinedIn_loopDrawing_compl
  · intro h
    have hlog : ∃ g : C(↥A, ℂ), ∀ z,
        Complex.exp (g z) = ((z : ℂ) - 0) / ((z : ℂ) - 2) := by simpa only [sub_zero] using h
    have hj := (Cslib.joinedIn_compl_iff_exists_log_ratio hA h0 h2).mpr hlog
    exact not_joinedIn_loopDrawing_compl (loopDrawing_support.symm ▸ hj)

-- A single polygonal replacement preserves both a join and a separation of the original loop.
example : ∃ P : oneLoop.PolygonalDrawing, P.IsEmbedding ∧
    JoinedIn P.supportᶜ (2 : ℂ) 3 ∧ ¬ JoinedIn P.supportᶜ (0 : ℂ) 2 := by
  let x : Fin 3 → ℂ := ![0, 2, 3]
  let K := range x
  have hK : IsClosed K := (finite_range x).isClosed
  have hd : Disjoint loopDrawing.support K := by
    apply Set.disjoint_left.mpr
    rintro _ hz ⟨i, rfl⟩
    have he := mem_sphere_zero_iff_norm.mp (loopDrawing_support ▸ hz)
    fin_cases i <;> norm_num [x] at he
  have hdecl : ∀ v ∈ oneLoop.incidenceVertices, v ∈ oneLoop.vertices := by decide
  obtain ⟨cuts, hdisj, hcut⟩ :=
    loopDrawing_embedding.exists_diskCuts_preserving_joins_on_closed hdecl hK hd
  obtain ⟨P, hP, _, _, _, hpoly, _⟩ :=
    cuts.exists_polygonal_embedding_preserving_joins_on_closed loopDrawing_embedding hdecl hK hdisj
  have hj (i j : Fin 3) := (hpoly _ (mem_range_self i) _ (mem_range_self j)).trans
    (hcut _ (mem_range_self i) _ (mem_range_self j))
  exact ⟨P, hP, (hj 1 2).mpr joinedIn_loopDrawing_compl,
    fun h => not_joinedIn_loopDrawing_compl ((hj 0 1).mp h)⟩

-- A complementary point close to the loop vertex can reach the circle without leaving the disk.
example : ∃ (r : ℝ) (x y : ℂ), x ∈ Metric.ball 1 r ∧ y ∈ Metric.sphere 1 r ∧
    JoinedIn (loopDrawing.supportᶜ ∩ Metric.closedBall 1 r) x y := by
  have hdecl : ∀ v ∈ oneLoop.incidenceVertices, v ∈ oneLoop.vertices := by decide
  obtain ⟨radius, hpos, _, hstars⟩ := loopDrawing_embedding.exists_vertex_stars hdecl
  have hv : 0 ∈ oneLoop.vertices := by decide
  have hr := hpos 0 hv
  let x : ℂ := ((1 + radius 0 / 2 : ℝ) : ℂ)
  have hx : x ∉ loopDrawing.support := by
    rw [loopDrawing_support, mem_sphere_zero_iff_norm]
    change ‖((1 + radius 0 / 2 : ℝ) : ℂ)‖ ≠ 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have hxball : x ∈ Metric.ball 1 (radius 0) := by
    have hxsub : x - 1 = ((radius 0 / 2 : ℝ) : ℂ) := by
      dsimp only [x]
      rw [Complex.ofReal_add, Complex.ofReal_one]
      abel
    rw [Metric.mem_ball, dist_eq_norm, hxsub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    linarith
  obtain ⟨A, hA, hcontract, hsub, hcover⟩ := hstars 0 hv
  let : ContractibleSpace ↥A := hcontract
  have hcover' : loopDrawing.support ∩ Metric.closedBall 1 (radius 0) ⊆ A := hcover
  have hconn := Cslib.isPathConnected_compl_of_compact_contractible hA
  obtain ⟨y, hy, hj⟩ := Cslib.exists_joinedIn_sphere_of_local_cover
    loopDrawing.isCompact_support.isClosed hA hconn hsub hcover' hx (Metric.mem_ball.mp hxball).le
  exact ⟨radius 0, x, y, hxball, hy, hj⟩

-- The loop gives distinct contacts, a free point, and a simple sector boundary.
example : ∃ R > (0 : ℝ), ∀ r ∈ Ioc 0 R, ∃ x y : ℂ, x ≠ y ∧
    x ∈ loopDrawing.support ∩ Metric.sphere 1 r ∧
    y ∈ loopDrawing.support ∩ Metric.sphere 1 r ∧
    (∃ z ∈ Metric.sphere 1 r \ loopDrawing.support,
      sbtw ((x - 1).arg : Real.Angle) ((z - 1).arg : Real.Angle) ((y - 1).arg : Real.Angle)) ∧
    ∃ (pa : Path x (1 : ℂ)) (pb : Path (1 : ℂ) y) (arc : Path y x),
      InjOn ((pa.trans pb).trans arc).extend (Ico 0 1) := by
  have hdecl : ∀ v ∈ oneLoop.incidenceVertices, v ∈ oneLoop.vertices := by decide
  let e : Fin oneLoop.edges.length := ⟨0, by decide⟩
  let a : {d : oneLoop.Dart // d.vertex = 0} := ⟨(e, false), by decide⟩
  let b : {d : oneLoop.Dart // d.vertex = 0} := ⟨(e, true), by decide⟩
  obtain ⟨R, hR, hstar⟩ := loopDrawing_embedding.exists_vertex_star_to_sphere hdecl
    (show 0 ∈ oneLoop.vertices by decide)
  refine ⟨R, hR, fun r hr => ?_⟩
  obtain ⟨x, p, _, hs, hinj, hinside, hmeet, hsub, hfree, _, _⟩ := hstar r hr
  have hne : x a ≠ x b := by
    intro he
    have hcontact := hmeet a b (by decide) 1 1 ((p a).target.trans (he.trans (p b).target.symm))
    have hdist := Metric.mem_sphere.mp (hs a)
    rw [← (p a).target, hcontact, dist_self] at hdist
    exact hr.1.ne hdist
  have hsupp (d : {d : oneLoop.Dart // d.vertex = 0}) : x d ∈ loopDrawing.support :=
    hsub d ⟨1, (p d).target⟩
  refine ⟨x a, x b, hne, ⟨hsupp a, hs a⟩, ⟨hsupp b, hs b⟩, hfree a b (by decide), ?_⟩
  have hreverse (t : unitInterval) (ht : t ≠ 0) :
      (p a).symm t ∈ Metric.ball (loopDrawing.vertex 0) r := by
    change p a (unitInterval.symm t) ∈ _
    exact hinside a _ (fun he => ht (unitInterval.symm_involutive.injective
      (he.trans unitInterval.symm_zero.symm)))
  obtain ⟨arc, _, _, _, hloop⟩ := exists_sector_boundary_loop hr.1 hne (hs a) (hs b)
    (p a).symm (p b) ((hinj a).comp unitInterval.symm_involutive.injective) (hinj b)
    hreverse (hinside b) (fun s t => hmeet a b (by decide) (unitInterval.symm s) t)
  exact ⟨(p a).symm, p b, arc, hloop⟩

open Graph.RotationSystem in
-- The sector of a specified loop dart has three exits and two joins in shrinking balls.
example :
    let e : Fin oneLoop.edges.length := ⟨0, by decide⟩
    let a : {d : oneLoop.Dart // d.vertex = 0} := ⟨(e, false), by decide⟩
    let b : {d : oneLoop.Dart // d.vertex = 0} := ⟨(e, true), by decide⟩
    ∃ (R : ℝ) (x : Fin 4 → {d : oneLoop.Dart //
        d.vertex = 0} → ℂ) (y : Fin 4 → ℂ),
      0 < R ∧
      (∀ i, y i ∈ Metric.sphere (1 : ℂ) (![R / 2, R / 4, R / 8, R] i) \
        loopDrawing.support) ∧
      JoinedIn (Metric.ball (1 : ℂ) R \ loopDrawing.support) (y 0) (y 1) ∧
      JoinedIn (Metric.ball (1 : ℂ) (R / 2) \ loopDrawing.support) (y 1) (y 2) ∧
      ∀ i, sbtw ((x i b - 1).arg : Real.Angle) ((y i - 1).arg : Real.Angle)
        ((x i a - 1).arg : Real.Angle) := by
  let e : Fin oneLoop.edges.length := ⟨0, by decide⟩
  let a : {d : oneLoop.Dart // d.vertex = 0} := ⟨(e, false), by decide⟩
  let b : {d : oneLoop.Dart // d.vertex = 0} := ⟨(e, true), by decide⟩
  have hv : 0 ∈ oneLoop.vertices := by decide
  have hdecl : ∀ v ∈ oneLoop.incidenceVertices, v ∈ oneLoop.vertices := by decide
  obtain ⟨η, _, R, hR, x, _, hjoins⟩ :=
    loopDrawing_embedding.exists_joined_vertex_sector_exits hdecl hv
  let rad : Fin 4 → ℝ := ![R / 2, R / 4, R / 8, R]
  have hrad (i : Fin 4) : rad i ∈ Ioc (0 : ℝ) R := by
    fin_cases i
    · change R / 2 ∈ Ioc (0 : ℝ) R
      exact ⟨by linarith, by linarith⟩
    · change R / 4 ∈ Ioc (0 : ℝ) R
      exact ⟨by linarith, by linarith⟩
    · change R / 8 ∈ Ioc (0 : ℝ) R
      exact ⟨by linarith, by linarith⟩
    · exact ⟨hR, le_rfl⟩
  let r (i : Fin 4) : Ioc (0 : ℝ) R := ⟨rad i, hrad i⟩
  obtain ⟨y, hy, hj, ho⟩ := hjoins r
  have hne : η.rotate a.val ≠ a.val := fun he => (by decide : a.val ≠ b.val)
    (((η.sameCycle_iff a.val b.val).mpr (a.property.trans b.property.symm)).eq_of_left he)
  have hcases : ∀ d : oneLoop.Dart, d = a.val ∨ d = b.val := by decide
  have he : η.rotate a.val = b.val := (hcases _).resolve_left hne
  have hprev : (⟨η.rotate a.val, (η.vertex_rotate a.val).trans a.property⟩ :
      {d : oneLoop.Dart // d.vertex = 0}) = b := Subtype.ext he
  refine ⟨R, fun i => x (r i), y a, hR, hy a,
    hj a 0 1 3 (by change R / 2 < R; linarith) (by change R / 4 < R; linarith),
    hj a 1 2 0 (by change R / 4 < R / 2; linarith) (by change R / 8 < R / 2; linarith),
    fun i => ?_⟩
  change sbtw ((x (r i) b - loopDrawing.vertex 0).arg : Real.Angle)
    ((y a i - loopDrawing.vertex 0).arg : Real.Angle)
    ((x (r i) a - loopDrawing.vertex 0).arg : Real.Angle)
  simpa only [ite_eq_right hne, hprev] using ho a i

private theorem oneLoop_preconnected : oneLoop.induced.Preconnected := by
  intro a b
  have ha : a.val = 0 := List.mem_singleton.mp a.property
  have hb : b.val = 0 := List.mem_singleton.mp b.property
  have h : a = b := Subtype.ext (ha.trans hb.symm)
  subst b
  exact .refl a

-- The original loop and its matched polygonal replacement both have two regions.
example : ∃ P : oneLoop.PolygonalDrawing, P.IsEmbedding ∧
    Nat.card {C : Set ℂ | ∃ z ∉ loopDrawing.support,
      connectedComponentIn loopDrawing.supportᶜ z = C} = 2 ∧
    Nat.card {C : Set ℂ | ∃ z ∉ P.support, connectedComponentIn P.supportᶜ z = C} = 2 := by
  have hdecl : ∀ v ∈ oneLoop.incidenceVertices, v ∈ oneLoop.vertices := by decide
  have hcard : Nat.card {C : Set ℂ | ∃ z ∉ loopDrawing.support,
      connectedComponentIn loopDrawing.supportᶜ z = C} = 2 := by
    have he := loopDrawing_embedding.compl_components_euler hdecl oneLoop_preconnected (by decide)
    change 1 + Nat.card {C : Set ℂ | ∃ z ∉ loopDrawing.support,
      connectedComponentIn loopDrawing.supportᶜ z = C} = 3 at he
    omega
  obtain ⟨_, _, _, P, _, _, _, _, _, hP, _, _, _, _, _, E, _, _, _, _⟩ :=
    loopDrawing_embedding.exists_original_face_map_with_polygonal_sides hdecl (by decide)
      (fun i : Fin 0 => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
  exact ⟨P, hP, hcard, (Nat.card_congr E).symm.trans hcard⟩

private theorem loopDrawing_support_disjoint_zero_two :
    Disjoint loopDrawing.support ({0, 2} : Set ℂ) := by
  rw [loopDrawing_support]
  apply Set.disjoint_left.mpr
  intro z hz hk
  have hn := mem_sphere_zero_iff_norm.mp hz
  rcases hk with rfl | hk
  · norm_num at hn
  · obtain rfl := mem_singleton_iff.mp hk
    norm_num at hn

-- The loop and its radial replacement are homotopic while avoiding a point on each side.
example : ∃ cuts : loopDrawing.DiskCuts, ∀ e,
    ∃ H : (loopDrawing.route e).Homotopy (cuts.routeWithRadialEnds e),
      ∀ st, H st ≠ 0 ∧ H st ≠ 2 := by
  let K : Set ℂ := {0, 2}
  have hK : IsClosed K := ((Set.finite_singleton (2 : ℂ)).insert 0).isClosed
  have hdecl : ∀ v ∈ oneLoop.incidenceVertices, v ∈ oneLoop.vertices := by decide
  obtain ⟨cuts, hs⟩ := loopDrawing_embedding.exists_diskCuts_homotopic_avoiding
    hdecl hK loopDrawing_support_disjoint_zero_two
  refine ⟨cuts, fun e => ?_⟩
  obtain ⟨H, hH⟩ := hs e
  exact ⟨H, fun st => ⟨fun he => hH st (Or.inl he), fun he => hH st (Or.inr he)⟩⟩

-- The full radial loop can be straightened while avoiding its center and an exterior point.
example : ∃ (cuts : loopDrawing.DiskCuts) (e : Fin oneLoop.edges.length) (q : Route)
    (hs : q.start = cuts.innerContact (e, false)) (hf : q.finish = cuts.innerContact (e, true)),
    q.IsSimple ∧ ∃ H : (cuts.routeWithRadialEnds e).Homotopy
      (((Path.segment (loopDrawing.vertex (oneLoop.edgeEndpoint e false))
        (cuts.innerContact (e, false))).trans (q.toPath.cast hs.symm hf.symm)).trans
        (Path.segment (cuts.innerContact (e, true))
          (loopDrawing.vertex (oneLoop.edgeEndpoint e true)))),
      ∀ st, H st ≠ 0 ∧ H st ≠ 2 := by
  let K : Set ℂ := {0, 2}
  have hK : IsClosed K := ((Set.finite_singleton (2 : ℂ)).insert 0).isClosed
  have hdecl : ∀ v ∈ oneLoop.incidenceVertices, v ∈ oneLoop.vertices := by decide
  obtain ⟨cuts, hc, _⟩ := loopDrawing_embedding.exists_diskCuts_preserving_joins_on_closed
    hdecl hK loopDrawing_support_disjoint_zero_two
  obtain ⟨q, hends, hhom, _⟩ := cuts.exists_simple_middle_routes loopDrawing_embedding hdecl
    (U := fun _ => Kᶜ) (fun _ => hK.isOpen_compl) (fun e z hz hk =>
      Set.disjoint_left.mp hc (cuts.range_middlePath_subset_support e hz) hk)
  let e : Fin oneLoop.edges.length := ⟨0, by decide⟩
  obtain ⟨H, hH⟩ := hhom e
  have hroute : range (cuts.routeWithRadialEnds e) ⊆ Kᶜ := by
    intro z hz hk
    apply Set.disjoint_left.mp hc _ hk
    rw [← cuts.toContinuousDrawing_support]
    exact Or.inr (mem_iUnion.mpr ⟨e,
      ((cuts.routeWithRadialEnds e).image_extend_of_subset Subset.rfl).symm ▸ hz⟩)
  obtain ⟨J, hJ⟩ := cuts.exists_routeHomotopy_of_middle e H hroute hH
  exact ⟨cuts, e, q e, (hends e).2.1, (hends e).2.2, (hends e).1, J,
    fun st => ⟨fun he => hJ st (Or.inl he), fun he => hJ st (Or.inr he)⟩⟩

-- The cuts on a loop are distinct points on the same sphere. The simple middle path
-- has path-connected complement.
example : ∃ (cuts : loopDrawing.DiskCuts) (e : Fin oneLoop.edges.length),
    Function.Injective (cuts.trimmedPath e) ∧ range (cuts.trimmedPath e) = cuts.trimmed e ∧
      cuts.contact (e, false) ∈ Metric.sphere (loopDrawing.vertex 0) (cuts.radius 0) ∧
      cuts.contact (e, true) ∈ Metric.sphere (loopDrawing.vertex 0) (cuts.radius 0) ∧
      cuts.contact (e, false) ≠ cuts.contact (e, true) ∧
      IsPathConnected (range (cuts.middlePath e))ᶜ ∧
      range (cuts.middlePath e) ∩ cuts.innerSegment (e, false) =
        {cuts.innerContact (e, false)} := by
  have hdecl : ∀ v ∈ oneLoop.incidenceVertices, v ∈ oneLoop.vertices := by decide
  obtain ⟨cuts⟩ := loopDrawing_embedding.exists_diskCuts hdecl
  let e : Fin oneLoop.edges.length := ⟨0, by decide⟩
  refine ⟨cuts, e, cuts.trimmedPath_injective loopDrawing_embedding e, cuts.range_trimmedPath e,
    cuts.start_sphere e, cuts.finish_sphere e,
    (cuts.contact_injective loopDrawing_embedding).ne (by decide),
    Cslib.isPathConnected_compl_range_of_injective_path _
      (cuts.middlePath_injective loopDrawing_embedding hdecl e), ?_⟩
  ext z
  constructor
  · rintro ⟨hz, hd⟩
    exact (cuts.eq_innerContact_of_mem_middlePath_innerSegment
      loopDrawing_embedding hdecl hz hd).2
  · rintro rfl
    exact ⟨⟨0, (cuts.middlePath e).source⟩, right_mem_segment ℝ _ _⟩

-- A loop closes at its declared vertex while its polygonal route remains simple.
example : ∃ P : oneLoop.PolygonalDrawing, P.IsEmbedding ∧
    (∀ e, (P.route e).start = (P.route e).finish) ∧
    ∃ cuts : P.toContinuousDrawing.DiskCuts,
      (∀ d : oneLoop.Dart, ∃ u ∈ Ioo (0 : ℝ) 1, cuts.contact d = P.vertex d.vertex + u • P.germ d) ∧
      cuts.support = P.support := by
  have hdecl : ∀ v ∈ oneLoop.incidenceVertices, v ∈ oneLoop.vertices := by decide
  obtain ⟨cuts⟩ := loopDrawing_embedding.exists_diskCuts hdecl
  obtain ⟨P, hP, _, _⟩ :=
    cuts.exists_polygonal_embedding loopDrawing_embedding hdecl isClosed_empty disjoint_bot_right
  refine ⟨P, hP, ?_, hP.exists_diskCuts_along_germs hdecl⟩
  intro e
  have h : Graph.Dart.vertex (G := oneLoop) (e, false) =
      Graph.Dart.vertex (G := oneLoop) (e, true) := by
    fin_cases e
    decide
  exact (P.endpoint_eq e false).trans ((congrArg P.vertex h).trans (P.endpoint_eq e true).symm)

private def oneLoopRotation : Graph.RotationSystem oneLoop where
  rotate := Graph.Dart.reversal oneLoop
  sameCycle_iff := by decide

-- The two face orbits exhaust the complement components of the cut circular loop.
example : ∃ cuts : loopDrawing.DiskCuts, Nat.card {C : Set ℂ | ∃ z ∉ cuts.support,
    connectedComponentIn cuts.supportᶜ z = C} = 2 := by
  have hdecl : ∀ v ∈ oneLoop.incidenceVertices, v ∈ oneLoop.vertices := by decide
  obtain ⟨cuts⟩ := loopDrawing_embedding.exists_diskCuts hdecl
  have hclock : cuts.ClockwiseOrder oneLoopRotation := by
    intro a b c _ _ hab hbc hac
    have h : ∀ a b c : oneLoop.Dart, a = b ∨ b = c ∨ a = c := by decide
    rcases h a b c with h | h | h
    · exact (hab h).elim
    · exact (hbc h).elim
    · exact (hac h).elim
  obtain ⟨f⟩ :=
    cuts.exists_face_equiv_complement loopDrawing_embedding hdecl hclock oneLoop_preconnected
      (by decide)
  let orbit : oneLoop.Dart → oneLoopRotation.Face := Quotient.mk _
  have hfix : ∀ d, oneLoopRotation.faceNext d = d := by decide
  have hinj : Function.Injective orbit := by
    intro a b h
    have hs : oneLoopRotation.faceNext.SameCycle a b := Quotient.exact h
    exact hs.eq_of_left (hfix a)
  have hsurj : Function.Surjective orbit := fun q =>
    Quotient.inductionOn q (fun d => ⟨d, rfl⟩)
  refine ⟨cuts, ?_⟩
  rw [Nat.card_congr ((Equiv.ofBijective orbit ⟨hinj, hsurj⟩).trans f).symm,
    Nat.card_eq_fintype_card]
  decide

open Graph.RotationSystem in
-- The face successor of a dart goes to a different vertex of the two-edge path.
-- Its sector sample stays in the same component of the continuous cut complement.
example : ∃ (cuts : drawing.DiskCuts) (w z : ℂ), w ≠ z ∧ w ∉ cuts.support ∧ z ∉ cuts.support ∧
    connectedComponentIn cuts.supportᶜ w = connectedComponentIn cuts.supportᶜ z := by
  have hdecl : ∀ v ∈ twoEdges.incidenceVertices, v ∈ twoEdges.vertices := by decide
  obtain ⟨cuts⟩ := drawing_embedding.exists_diskCuts hdecl
  obtain ⟨r, _, hclock⟩ := cuts.exists_rotation drawing_embedding hdecl
  obtain ⟨sample, hs, horbit, _⟩ :=
    cuts.exists_complement_samples_same_face_iff drawing_embedding hdecl hclock
  let a : twoEdges.Dart := (⟨0, by decide⟩, false)
  let b := r.faceNext a
  have hrot : r.rotate b = a.reverse := r.rotate.apply_symm_apply a.reverse
  have hb : b.vertex = a.reverse.vertex :=
    (r.vertex_rotate b).symm.trans (congrArg Graph.Dart.vertex hrot)
  have hverts : a.vertex ≠ b.vertex := fun he => (by decide : a.vertex ≠ a.reverse.vertex)
    (he.trans hb)
  have hDisk (d : twoEdges.Dart) :
      sample d ∈ Metric.closedBall (drawing.vertex d.vertex) (cuts.radius d.vertex) :=
    Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by linarith [cuts.radius_pos _ (vertex_mem hdecl d)]) (hs d).1)
  have hne : sample a ≠ sample b := fun he =>
    Set.disjoint_left.mp (cuts.disks_disjoint _ (vertex_mem hdecl a) _ (vertex_mem hdecl b) hverts)
      (hDisk a) (he.symm ▸ hDisk b)
  have hf : r.faceNext.SameCycle a b := (Equiv.Perm.sameCycle_apply_left.mpr .rfl).symm
  exact ⟨cuts, sample a, sample b, hne, (hs a).2, (hs b).2,
    (horbit a b (r.sameComponent_of_sameFace hdecl hf)).mpr hf⟩

open Graph.RotationSystem in
-- Three distinct ports at the center retain their clockwise order on the cut circle.
example :
    let a := starDartEquiv 3 (0, true)
    let b := starDartEquiv 3 (1, true)
    let c := starDartEquiv 3 (2, true)
    ∃ (D : (starGraph 3).ContinuousDrawing) (_ : D.IsEmbedding) (cuts : D.DiskCuts),
      sbtw (cuts.direction c) (cuts.direction b) (cuts.direction a) := by
  let a := starDartEquiv 3 (0, true)
  let b := starDartEquiv 3 (1, true)
  let c := starDartEquiv 3 (2, true)
  let r := starRotation 3
  obtain ⟨D, hD, cuts, horder⟩ :=
    (r.numericalGenusZero_iff_exists_continuous_diskCuts (starGraph_endpoints_declared 3)).mp
      (numericalGenusZero_starRotation 3)
  have hab : a.vertex = b.vertex := by simp [a, b]
  have hbc : b.vertex = c.vertex := by simp [b, c]
  have hnab : a ≠ b := (starDartEquiv 3).injective.ne (by decide)
  have hnbc : b ≠ c := (starDartEquiv 3).injective.ne (by decide)
  have hnac : a ≠ c := (starDartEquiv 3).injective.ne (by decide)
  refine ⟨D, hD, cuts, (horder a b c hab hbc hnab hnbc hnac).mpr ?_⟩
  rw [rotationInterval]
  exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr
    (r.rotationDistance_pos_of_ne a c (hab.trans hbc) hnac.symm), by rw [zero_add, pow_one]; rfl⟩

open Graph.RotationSystem in
-- At the three-port star, small cuts retain the outer contacts and their rotation.
-- Every radial sector sample can reach the corresponding sector on the outer circle.
example : ∃ (D : (starGraph 3).ContinuousDrawing) (_ : D.IsEmbedding)
    (ε : ℝ) (P : D.DiskCuts) (r : Graph.RotationSystem (starGraph 3)),
    0 < ε ∧ r.NumericalGenusZero ∧ (∀ v ∈ (starGraph 3).vertices, P.radius v < ε) ∧
    P.ClockwiseOrder r ∧
    (∀ Q : D.DiskCuts, (∀ v ∈ (starGraph 3).vertices, Q.radius v < ε) → Q.ClockwiseOrder r) ∧
    ∃ (Q : D.DiskCuts) (R : ℝ) (x : {d : (starGraph 3).Dart // d.vertex = 3} → ℂ), 0 < R ∧
      (∀ d, x d ∈ Metric.sphere (D.vertex 3) R) ∧
      (∀ d, x d ∈ Q.support) ∧
      (∀ d : {d : (starGraph 3).Dart // d.vertex = 3},
        ∃ z ∈ Metric.ball (D.vertex 3) (Q.radius 3 / 4),
          Q.JoinsRadialSide z d.val true ∧
            ∃ y ∈ Metric.sphere (D.vertex 3) R,
              JoinedIn (Q.supportᶜ ∩ Metric.closedBall (D.vertex 3) R) z y ∧
                ∀ a b, a ≠ b →
                  (sbtw (Q.direction a.val) ((z - D.vertex 3).arg : Real.Angle)
                    (Q.direction b.val) ↔
                    sbtw ((x a - D.vertex 3).arg : Real.Angle)
                      ((y - D.vertex 3).arg : Real.Angle) ((x b - D.vertex 3).arg : Real.Angle))) ∧
      ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
        (sbtw ((x c - D.vertex 3).arg : Real.Angle) ((x b - D.vertex 3).arg : Real.Angle)
          ((x a - D.vertex 3).arg : Real.Angle) ↔ b.val ∈ r.rotationInterval a.val c.val) := by
  let hdecl := starGraph_endpoints_declared 3
  obtain ⟨D, hD, _, _⟩ :=
    ((starRotation 3).numericalGenusZero_iff_exists_continuous_diskCuts hdecl).mp
      (numericalGenusZero_starRotation 3)
  obtain ⟨ε, r, hε, hr, ⟨P, hP⟩, hall⟩ := hD.exists_stable_diskCuts_rotation hdecl
  refine ⟨D, hD, ε, P, r, hε, hr, hP, hall P hP, hall, ?_⟩
  have hv : 3 ∈ (starGraph 3).vertices := by decide
  obtain ⟨B, hB, hescape⟩ := hD.exists_cut_complement_escape_radius hdecl
  obtain ⟨R₀, hR₀, hstar⟩ := hD.exists_vertex_star_to_sphere hdecl hv
  let R := min R₀ B
  have hR : 0 < R := lt_min hR₀ hB
  obtain ⟨x, _, _, hsphere, _, _, _, _, _, _, δ, hδ, hδR, _, hcompare⟩ :=
    hstar R ⟨hR, min_le_left _ _⟩
  obtain ⟨Q, _, hQ, _⟩ := hD.exists_diskCuts_complementEquiv hdecl (lt_min (lt_min hε hδ) hB)
  have hrot := hall Q (fun w hw => (hQ w hw).trans_le
    ((min_le_left _ _).trans (min_le_left _ _)))
  have hradius : Q.radius 3 < δ := (hQ 3 hv).trans_le
    ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨horder, q, hq, hmeet, hqs, hfirst, hradial⟩ := hcompare Q hradius
  obtain ⟨sample, hsample, _, _, hside, _⟩ := Q.exists_vertex_sector_samples hD hdecl hrot
  refine ⟨Q, R, x, hR, hsphere, fun d => hqs d ⟨1, (q d).target⟩, ?_, ?_⟩
  · intro d
    have hz : sample d.val ∈ Metric.ball (D.vertex 3) (Q.radius 3 / 4) \ Q.support := by
      simpa only [d.property] using hsample d.val
    have hzDisk : sample d.val ∈ Metric.closedBall (D.vertex 3) (Q.radius 3) :=
      Metric.closedBall_subset_closedBall
        (by linarith [Q.radius_pos 3 hv]) (Metric.ball_subset_closedBall hz.1)
    have hcutR := hradius.trans hδR
    obtain ⟨y, hy, hj⟩ := hescape Q
      (fun w hw => (hQ w hw).le.trans (min_le_right _ _)) 3 hv R (min_le_right _ _) _
      (Metric.closedBall_subset_closedBall hcutR.le hzDisk) hz.2
    exact ⟨sample d.val, hz.1, (hside d.val).1,
      Q.exists_escape_preserving_contact_order hdecl hv hcutR q hsphere hq hmeet hqs hfirst
        hradial hzDisk hy (hj.mono inter_subset_left)⟩
  · intro a b c hab hac hbc
    exact (horder c b a hbc.symm hac.symm hab.symm).symm.trans
      (hrot a.val b.val c.val (a.property.trans b.property.symm) (b.property.trans c.property.symm)
        (fun he => hab (Subtype.ext he)) (fun he => hbc (Subtype.ext he))
        (fun he => hac (Subtype.ext he)))

open Graph.RotationSystem in
-- The third arm of a three-port star lies in the unbounded complement off the center.
example : ∃ (D : (starGraph 3).ContinuousDrawing) (x y : ℂ)
    (pa : Path x (D.vertex 3)) (pb : Path (D.vertex 3) y) (arc : Path y x)
    (w : ℂ) (pc : Path (D.vertex 3) w),
    InjOn ((pa.trans pb).trans arc).extend (Ico 0 1) ∧
      ∀ z ∈ range pc \ {D.vertex 3},
        ¬ Bornology.IsBounded (connectedComponentIn (range ((pa.trans pb).trans arc))ᶜ z) := by
  let hdecl := starGraph_endpoints_declared 3
  obtain ⟨D, hD, _, _⟩ :=
    ((starRotation 3).numericalGenusZero_iff_exists_continuous_diskCuts hdecl).mp
      (numericalGenusZero_starRotation 3)
  obtain ⟨η, _, R, hR, hstar⟩ :=
    hD.exists_vertex_sector_boundaries hdecl (show 3 ∈ (starGraph 3).vertices by decide)
  obtain ⟨x, p, _, _, hboundary⟩ := hstar R ⟨hR, le_rfl⟩
  let dart (i : Fin 3) : {d : (starGraph 3).Dart // d.vertex = 3} :=
    ⟨starDartEquiv 3 (i, true), by simp⟩
  have hinj : Function.Injective fun i => (dart i).val :=
    fun _ _ he => congrArg Prod.fst ((starDartEquiv 3).injective he)
  have hmove : η.rotate (dart 0).val ≠ (dart 0).val := by
    intro hfix
    exact hinj.ne (by decide : (0 : Fin 3) ≠ 1)
      (((η.sameCycle_iff (dart 0).val (dart 1).val).2
        ((dart 0).property.trans (dart 1).property.symm)).eq_of_left hfix)
  obtain ⟨arc, hsimple, _, _, _, hmiss⟩ := hboundary (dart 0) hmove
  let a := (⟨η.rotate (dart 0).val, (η.vertex_rotate _).trans (dart 0).property⟩ :
    {d : (starGraph 3).Dart // d.vertex = 3})
  have ht (i : Fin 3) (hi : i ≠ 0) (ha : dart i ≠ a) := hmiss (dart i) ha
    (fun he => hinj.ne hi (congrArg Subtype.val he))
  by_cases ha : dart 1 = a
  · refine ⟨D, _, _, _, _, arc, _, _, hsimple, ht 2 (by decide) ?_⟩
    exact fun he => hinj.ne (by decide : (2 : Fin 3) ≠ 1)
      (congrArg Subtype.val (he.trans ha.symm))
  · exact ⟨D, _, _, _, _, arc, _, _, hsimple, ht 1 (by decide) ha⟩

-- A closed disk chart gives inward access at the loop's vertex in a prescribed neighborhood.
example : ∃ b, ∃ p : Path (1 : ℂ) b, ∀ t : unitInterval, t ≠ 0 →
    p t ∈ Metric.ball 1 (1 / 2) \ loopDrawing.support := by
  let Q := Metric.closedBall (0 : ℂ) 1
  let a : Q := ⟨1, by simp [Q]⟩
  have hint : (interior Q).Nonempty := by
    rw [show Q = Metric.closedBall (0 : ℂ) 1 from rfl, interior_closedBall _ one_ne_zero]
    exact ⟨0, Metric.mem_ball_self zero_lt_one⟩
  obtain ⟨b, p, hp⟩ := (ContinuousMap.subtypeVal Q).exists_access_path_of_convex
    (convex_closedBall _ _) hint a (U := Metric.ball 1 (1 / 2)) Metric.isOpen_ball
    (Metric.mem_ball_self (by norm_num))
  have ha : (ContinuousMap.subtypeVal Q) a = (1 : ℂ) := rfl
  refine ⟨b, p.cast ha.symm rfl, fun t ht => ?_⟩
  obtain ⟨hb, z, hz, he⟩ := hp t ht
  change z.val ∈ interior (Metric.closedBall (0 : ℂ) 1) at hz
  rw [interior_closedBall _ one_ne_zero] at hz
  change p t ∈ Metric.ball 1 (1 / 2) \ loopDrawing.support
  refine ⟨hb, fun hs => ?_⟩
  rw [loopDrawing_support, ← he] at hs
  exact (Metric.mem_ball.mp hz).ne (Metric.mem_sphere.mp hs)

-- The same chart joins specified antipodes through the open disk.
example : ∃ p : Path (1 : ℂ) (-1), ∀ t : unitInterval, t ≠ 0 → t ≠ 1 →
    p t ∈ Metric.ball 0 1 := by
  let Q := Metric.closedBall (0 : ℂ) 1
  let a : Q := ⟨1, by simp [Q]⟩
  let b : Q := ⟨-1, by simp [Q]⟩
  have hQ : interior Q = Metric.ball (0 : ℂ) 1 := interior_closedBall _ one_ne_zero
  obtain ⟨p, hp⟩ := (ContinuousMap.subtypeVal Q).exists_path_through_interior_of_convex
    (convex_closedBall _ _) (hQ.symm ▸ ⟨0, Metric.mem_ball_self zero_lt_one⟩) a b
  have ha : (ContinuousMap.subtypeVal Q) a = (1 : ℂ) := rfl
  have hb : (ContinuousMap.subtypeVal Q) b = (-1 : ℂ) := rfl
  refine ⟨p.cast ha.symm hb.symm, fun t ht₀ ht₁ => ?_⟩
  obtain ⟨z, hz, he⟩ := hp t ht₀ ht₁
  change p t ∈ Metric.ball 0 1
  exact he ▸ (hQ ▸ hz)

-- An interior point on the first edge has points on both local sides of its segment.
example : ∃ (P : twoEdges.PolygonalDrawing) (i : P.SegmentIndex),
    let z := (P.route i.1).eval i.2 (1 / 2)
    ∃ ε > 0, ∃ a ∈ Metric.ball z ε \ P.support, ∃ b ∈ Metric.ball z ε \ P.support,
      b ∉ connectedComponentIn (Metric.ball z ε \ P.support) a := by
  have hdecl : ∀ v ∈ twoEdges.incidenceVertices, v ∈ twoEdges.vertices := by decide
  obtain ⟨cuts⟩ := drawing_embedding.exists_diskCuts hdecl
  obtain ⟨P, hP, _, _⟩ :=
    cuts.exists_polygonal_embedding drawing_embedding hdecl isClosed_empty disjoint_bot_right
  let i : P.SegmentIndex := ⟨⟨0, by decide⟩, 0⟩
  obtain ⟨ε, hε, hwitness⟩ :=
    hP.exists_segment_ball_component_eq i (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  obtain ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩, hcomp⟩ := hwitness ε ⟨hε, le_rfl⟩
  refine ⟨P, i, ε, hε, a, ha, b, hb, ?_⟩
  rw [hcomp a ha]
  exact fun hm => (mul_neg_of_neg_of_pos hb' ha').not_gt hm.2

private theorem drawing_route_im (e : Fin twoEdges.edges.length) {t : ℝ} (ht : t ∈ Icc 0 1) :
    ((drawing.route e).extend t).im = 0 := by
  rw [extend_drawing e ht, Complex.ofReal_im]

private theorem drawing_support_im {z : ℂ} (hz : z ∈ drawing.support) : z.im = 0 := by
  rcases hz with hv | he
  · obtain ⟨v, _, rfl⟩ := hv
    exact Complex.natCast_im v
  · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.mp he
    exact drawing_route_im e ht

-- The two real edges cross the ball at their common vertex and separate its upper
-- and lower halves. Cutting near the vertex preserves this separation in the ball.
example :
    let a : ℂ := ((1 / 4 : ℝ) : ℂ) * Complex.I
    let U := Metric.ball (1 : ℂ) (1 / 2)
    ∃ cuts : drawing.DiskCuts, (1 + a) ∈ U \ cuts.support ∧ (1 - a) ∈ U \ cuts.support ∧
      ¬ JoinedIn (U \ cuts.support) (1 + a) (1 - a) := by
  dsimp only
  let a : ℂ := ((1 / 4 : ℝ) : ℂ) * Complex.I
  let x := 1 + a
  let y := 1 - a
  let U := Metric.ball (1 : ℂ) (1 / 2)
  let K : Set ℂ := {x, y} ∪ Metric.sphere (1 : ℂ) (1 / 2)
  have hxIm : x.im = 1 / 4 := by simp [x, a, Complex.add_im, Complex.mul_im]
  have hyIm : y.im = -(1 / 4) := by simp [y, a, Complex.sub_im, Complex.mul_im]
  have hd : Disjoint drawing.support ({x, y} : Set ℂ) := by
    apply Set.disjoint_left.mpr
    rintro z hz (rfl | rfl)
    · linarith [drawing_support_im hz]
    · linarith [drawing_support_im hz]
  have ha : ‖a‖ = 1 / 4 := by norm_num [a, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hx : x ∈ U := by
    change dist (1 + a) (1 : ℂ) < 1 / 2
    rw [dist_eq_norm, add_sub_cancel_left, ha]
    norm_num
  have hy : y ∈ U := by
    change dist (1 - a) (1 : ℂ) < 1 / 2
    rw [dist_eq_norm, show 1 - a - 1 = -a by abel, norm_neg, ha]
    norm_num
  have hboundary : ∀ v ∈ twoEdges.vertices, drawing.vertex v ∉ Metric.sphere (1 : ℂ) (1 / 2) := by
    intro v hv
    have hv' : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by simpa [twoEdges] using hv
    rcases hv' with rfl | rfl | rfl | rfl <;>
      norm_num [drawing, Metric.mem_sphere, dist_eq_norm, ← Complex.ofReal_natCast,
        ← Complex.ofReal_one, ← Complex.ofReal_sub]
  have hdecl : ∀ v ∈ twoEdges.incidenceVertices, v ∈ twoEdges.vertices := by decide
  have hK : IsClosed K := ((Set.finite_singleton y).insert x).isClosed.union Metric.isClosed_sphere
  have hKvertex (v : ℕ) (hv : v ∈ twoEdges.vertices) : drawing.vertex v ∉ K := fun hm =>
    hm.elim (Set.disjoint_left.mp hd (Or.inl ⟨v, hv, rfl⟩)) (hboundary v hv)
  obtain ⟨cuts, _, W, _, _, _, hKW, hsupport, _, _, _, hj, _⟩ :=
    drawing_embedding.exists_diskCuts_preserving_frontiers hdecl (ε := 1 / 8) (by norm_num)
      hK hKvertex
  have hxW : x ∈ W := hKW (Or.inl (Or.inl rfl))
  have hyW : y ∈ W := hKW (Or.inl (Or.inr rfl))
  have hxD : x ∉ drawing.support := fun hm => Set.disjoint_left.mp hd hm (Or.inl rfl)
  have hyD : y ∉ drawing.support := fun hm => Set.disjoint_left.mp hd hm (Or.inr rfl)
  have hcut {z : ℂ} (hz : z ∈ W) (hzD : z ∉ drawing.support) : z ∉ cuts.support := by
    intro hm
    have hmem : z ∈ cuts.support ∩ W := ⟨hm, hz⟩
    rw [← hsupport] at hmem
    exact hzD hmem.1
  refine ⟨cuts, ⟨hx, hcut hxW hxD⟩, ⟨hy, hcut hyW hyD⟩, fun h => ?_⟩
  have hjoin := (hj 1 (1 / 2) subset_union_right x ⟨hxW, hx⟩ hxD y ⟨hyW, hy⟩ hyD).mpr h
  obtain ⟨z, ⟨t, rfl⟩, hz⟩ := (isPreconnected_range hjoin.somePath.continuous).intermediate_value
    (⟨1, hjoin.somePath.target⟩ : y ∈ range hjoin.somePath)
    (⟨0, hjoin.somePath.source⟩ : x ∈ range hjoin.somePath)
    Complex.continuous_im.continuousOn (show (0 : ℝ) ∈ Icc y.im x.im by rw [hxIm, hyIm]; norm_num)
  let w := hjoin.somePath t
  have hw : ‖w - 1‖ < 1 / 2 := by
    rw [← dist_eq_norm]
    exact (hjoin.somePath_mem t).1
  have hre := (Complex.abs_re_le_norm (w - 1)).trans_lt hw
  rw [Complex.sub_re, Complex.one_re, abs_lt] at hre
  have hwIm : w.im = 0 := hz
  have he : (w.re : ℂ) = w :=
    Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans hwIm.symm)
  apply (hjoin.somePath_mem t).2
  apply Or.inr
  by_cases hle : w.re ≤ 1
  · let e : Fin twoEdges.edges.length := ⟨0, by decide⟩
    have ht : w.re ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hre.1], hle⟩
    refine mem_iUnion.mpr ⟨e, w.re, ht, ?_⟩
    change (drawing.route e).extend w.re = w
    rw [extend_drawing e ht]
    change (((0 : ℝ) + w.re : ℝ) : ℂ) = w
    rwa [zero_add]
  · let e : Fin twoEdges.edges.length := ⟨1, by decide⟩
    have ht : w.re - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hre.2]⟩
    refine mem_iUnion.mpr ⟨e, w.re - 1, ht, ?_⟩
    change (drawing.route e).extend (w.re - 1) = w
    rw [extend_drawing e ht]
    change (((1 : ℝ) + (w.re - 1) : ℝ) : ℂ) = w
    rwa [add_comm, sub_add_cancel]

private theorem cut_support_im (cuts : drawing.DiskCuts) {z : ℂ} (hz : z ∈ cuts.support) :
    z.im = 0 := by
  rcases hz with (hv | ht) | hr
  · obtain ⟨v, _, rfl⟩ := hv
    exact Complex.natCast_im v
  · obtain ⟨e, he⟩ := mem_iUnion.mp ht
    obtain ⟨t, hu, heq⟩ :
        ∃ t ∈ Icc (cuts.start e) (cuts.finish e), (drawing.route e).extend t = z := he
    rw [← heq]
    exact drawing_route_im e
      ⟨(cuts.start_mem e).1.le.trans hu.1, hu.2.trans (cuts.finish_mem e).2.le⟩
  · obtain ⟨⟨e, b⟩, hb⟩ := mem_iUnion.mp hr
    have htime : (if b then cuts.finish e else cuts.start e) ∈ Icc (0 : ℝ) 1 := by
      cases b
      · exact ⟨(cuts.start_mem e).1.le, (cuts.start_mem e).2.le.trans (by norm_num)⟩
      · exact ⟨(by norm_num : (0 : ℝ) ≤ 2 / 3).trans (cuts.finish_mem e).1.le,
          (cuts.finish_mem e).2.le⟩
    have hc : (cuts.contact (e, b)).im = 0 := drawing_route_im e htime
    change z ∈ segment ℝ (drawing.vertex _) (cuts.contact (e, b)) at hb
    rw [segment_eq_image_lineMap] at hb
    obtain ⟨t, _, rfl⟩ := hb
    rw [lineMap_im, hc]
    simp only [drawing, Complex.natCast_im, sub_self, mul_zero, add_zero]

-- The same shrinking joins give access at both a leaf and the shared vertex.
open scoped Topology in
private theorem exists_verticalAccess (v : ℕ) :
    ∃ p : Path (drawing.vertex v) (drawing.vertex v + Complex.I),
      ∀ t : unitInterval, t ≠ 0 → p t ∉ drawing.support := by
  let z := drawing.vertex v
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let x (n : ℕ) : ℂ := z + δ n • Complex.I
  let B (n : ℕ) := Metric.ball z (2 * δ n)
  let H := {w : ℂ | 0 < w.im}
  have hδ (n : ℕ) : 0 < δ n := by dsimp only [δ]; positivity
  have hdist (n : ℕ) : dist (x n) z = δ n := by
    simp only [x, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_I, mul_one,
      Real.norm_eq_abs, abs_of_pos (hδ n)]
  have hupper (n : ℕ) : x n ∈ H := by
    change 0 < (z + δ n • Complex.I).im
    simpa only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.I_im, Complex.I_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_one, zero_mul, add_zero, drawing,
      Complex.natCast_im, zero_add, z] using hδ n
  have hH : Convex ℝ H := (convex_Ioi 0).linear_preimage Complex.imLm
  have hj (n : ℕ) : JoinedIn (drawing.supportᶜ ∩ B n) (x n) (x (n + 1)) := by
    have hmono : δ (n + 1) ≤ δ n := by
      dsimp only [δ]
      simp only [Nat.cast_add, Nat.cast_one]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    have hleft : x n ∈ H ∩ B n := ⟨hupper n, by
      change dist (x n) z < 2 * δ n
      rw [hdist]
      linarith [hδ n]⟩
    have hright : x (n + 1) ∈ H ∩ B n := ⟨hupper _, by
      change dist (x (n + 1)) z < 2 * δ n
      rw [hdist]
      linarith [hδ n]⟩
    have hconn := (hH.inter (convex_ball z (2 * δ n))).isPathConnected ⟨x n, hleft⟩
    exact (hconn.joinedIn _ hleft _ hright).mono fun w hw =>
      ⟨fun hm => (show 0 < w.im from hw.1).ne' (drawing_support_im hm), hw.2⟩
  have hr : Filter.Tendsto (fun n => 2 * δ n) Filter.atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  have hx : x 0 = drawing.vertex v + Complex.I := by simp [x, z, δ]
  rw [← hx]
  exact exists_access_path_of_shrinking_joins x (fun n => 2 * δ n) hr hj

private noncomputable def verticalAccess (v : ℕ) :
    Path (drawing.vertex v) (drawing.vertex v + Complex.I) := (exists_verticalAccess v).choose

private theorem verticalAccess_avoids_drawing (v : ℕ) (t : unitInterval) (ht : t ≠ 0) :
    verticalAccess v t ∉ drawing.support := (exists_verticalAccess v).choose_spec t ht

open Graph.RotationSystem in
-- Accesses at both leaves select their respective darts in the same original face.
-- That face also has the reverse occurrence of the first bridge.
example :
    let a : Fin 2 → twoEdges.Dart := ![(⟨0, by decide⟩, false), (⟨1, by decide⟩, true)]
    let C := connectedComponentIn drawing.supportᶜ Complex.I
    ∃ (r : Graph.RotationSystem twoEdges)
      (f : r.Face → {B : Set ℂ | ∃ z ∉ drawing.support,
        connectedComponentIn drawing.supportᶜ z = B}),
      Function.Surjective f ∧ (a 0).reverse ≠ a 0 ∧ r.faceNext (a 0).reverse = a 0 ∧
        (f (Quotient.mk _ (a 0).reverse)).val = C ∧
        ∀ i, (f (Quotient.mk _ (a i))).val = C := by
  let a : Fin 2 → twoEdges.Dart := ![(⟨0, by decide⟩, false), (⟨1, by decide⟩, true)]
  let x (i : Fin 2) := drawing.vertex (a i).vertex + Complex.I
  let p (i : Fin 2) := verticalAccess (a i).vertex
  have hdecl : ∀ v ∈ twoEdges.incidenceVertices, v ∈ twoEdges.vertices := by decide
  obtain ⟨_, cuts, r, _, d, _, hsmall, hclock, _, _, _, _, hd, hcontacts,
    f, _, hsurj, _, _, hface⟩ :=
    drawing_embedding.exists_original_face_map_with_polygonal_sides hdecl (by decide) a x p
      (fun i => verticalAccess_avoids_drawing (a i).vertex)
  have hsingle (i : Fin 2) : ∀ b : twoEdges.Dart, b.vertex = (a i).vertex → b = a i := by
    fin_cases i <;> decide
  have hfirst : drawing.vertex (a 0).vertex = 0 := rfl
  have hx₀ : x 0 = Complex.I := by
    change drawing.vertex (a 0).vertex + Complex.I = Complex.I
    rw [hfirst, zero_add]
  have hxim (i : Fin 2) : (x i).im = 1 := by simp [x, drawing, Complex.add_im]
  have hj : JoinedIn drawing.supportᶜ (x 0) (x 1) := by
    refine ⟨Path.segment _ _, fun t hs => ?_⟩
    have he := drawing_support_im hs
    rw [Path.segment_apply, lineMap_im, hxim, hxim] at he
    norm_num at he
  have hface' (i : Fin 2) :
      (f (Quotient.mk _ (a i))).val = connectedComponentIn drawing.supportᶜ Complex.I := by
    have hmark := hface i
    rw [hsingle i (d i) (hd i)] at hmark
    refine hmark.trans ?_
    rw [← hx₀]
    fin_cases i
    · rfl
    · exact hj.connectedComponentIn_eq.symm
  have hleaf : r.rotate (a 0) = a 0 := hsingle _ _ (r.vertex_rotate _)
  have hnext : r.faceNext (a 0).reverse = a 0 := by
    obtain ⟨t, _, _, ht⟩ := hcontacts cuts hsmall 0
    rw [hsingle 0 (d 0) (hd 0), Graph.ContinuousDrawing.DiskCuts.InVertexSector,
      ite_eq_left hleaf] at ht
    have hturn := cuts.faceNext_eq_and_inVertexSector_iff (hclock cuts hsmall)
      (a := (a 0).reverse) (b := a 0)
      (θ := ((p 0 t - drawing.vertex (a 0).vertex).arg : Real.Angle))
      (by rw [Graph.Dart.reverse_reverse])
    exact (hturn.mpr (by
      rw [Graph.Dart.reverse_reverse, ite_eq_left rfl]
      exact ⟨hsingle 0, ht⟩)).1
  have hcycle : r.faceNext.SameCycle (a 0).reverse (a 0) := by
    have h : r.faceNext.SameCycle (a 0).reverse (r.faceNext (a 0).reverse) :=
      Equiv.Perm.sameCycle_apply_right.mpr .rfl
    simpa only [hnext] using h
  refine ⟨r, f, hsurj, by decide, hnext, ?_, hface'⟩
  rw [Quotient.sound hcycle]
  exact hface' 0

open Graph.RotationSystem in
-- A vertical access path at the shared vertex chooses one of its two sectors
-- even when the disks are chosen again.
example :
    let a : twoEdges.Dart := (⟨0, by decide⟩, true)
    let p := verticalAccess a.vertex
    ∃ (r : Graph.RotationSystem twoEdges) (ε : ℝ) (d : twoEdges.Dart),
      0 < ε ∧ d.vertex = a.vertex ∧ r.rotate d ≠ d ∧
      (∃ cuts : drawing.DiskCuts, ∀ v ∈ twoEdges.vertices, cuts.radius v < ε) ∧
      ∀ cuts : drawing.DiskCuts, (∀ v ∈ twoEdges.vertices, cuts.radius v < ε) →
        ∃ t : unitInterval, p t ∈ Metric.sphere (drawing.vertex a.vertex) (cuts.radius a.vertex) ∧
          cuts.InVertexSector r d ((p t - drawing.vertex a.vertex).arg : Real.Angle) ∧
          ∀ b : twoEdges.Dart, b.vertex = d.vertex →
            ¬ sbtw (cuts.direction (r.rotate d)) (cuts.direction b) (cuts.direction d) := by
  let a : twoEdges.Dart := (⟨0, by decide⟩, true)
  let p := verticalAccess a.vertex
  have hdecl : ∀ v ∈ twoEdges.incidenceVertices, v ∈ twoEdges.vertices := by decide
  obtain ⟨ε₀, r, hε₀, _, _, hrot⟩ := drawing_embedding.exists_stable_diskCuts_rotation hdecl
  obtain ⟨ε, d, hε, hle, hd, hcuts, hsector⟩ :=
    drawing_embedding.exists_stable_access_vertexSector hdecl hε₀ hrot a p
      (verticalAccess_avoids_drawing a.vertex)
  have hpeer : ∀ d : twoEdges.Dart, d.vertex = a.vertex →
      ∃ e : twoEdges.Dart, e.vertex = d.vertex ∧ e ≠ d := by decide
  obtain ⟨e, he, hne⟩ := hpeer d hd
  have hmove : r.rotate d ≠ d :=
    fun hf => hne (((r.sameCycle_iff d e).mpr he.symm).eq_of_left hf).symm
  refine ⟨r, ε, d, hε, hd, hmove, hcuts, fun cuts hsmall => ?_⟩
  obtain ⟨t, ht, _, _, hangle⟩ := hsector cuts hsmall
  have hstep : r.faceNext (r.rotate d).reverse = d := by
    change r.rotate.symm (r.rotate d).reverse.reverse = d
    rw [Graph.Dart.reverse_reverse, Equiv.symm_apply_apply]
  have hturn := cuts.faceNext_eq_and_inVertexSector_iff
    (hrot cuts (fun v hv => (hsmall v hv).trans_le hle))
    (a := (r.rotate d).reverse) (b := d) (θ := ((p t - drawing.vertex a.vertex).arg : Real.Angle))
    (by rw [Graph.Dart.reverse_reverse, r.vertex_rotate])
  have hgap := hturn.mp ⟨hstep, hangle⟩
  rw [Graph.Dart.reverse_reverse, ite_eq_right hmove] at hgap
  exact ⟨t, ht, hangle, hgap.2⟩

-- The same approximation preserves paths above and below the real-axis drawing
-- and leaves the isolated vertex alone in its quarter-radius disk.
example : ∃ (cuts : drawing.DiskCuts) (P : twoEdges.PolygonalDrawing), P.IsEmbedding ∧
    JoinedIn P.supportᶜ Complex.I (3 + Complex.I) ∧
    JoinedIn P.supportᶜ (-Complex.I) (3 - Complex.I) ∧
    ∀ z ∈ Metric.ball (drawing.vertex 3) (cuts.radius 3 / 4),
      z ∈ P.support ↔ z = drawing.vertex 3 := by
  have hdecl : ∀ v ∈ twoEdges.incidenceVertices, v ∈ twoEdges.vertices := by decide
  obtain ⟨cuts⟩ := drawing_embedding.exists_diskCuts hdecl
  let x : Bool → ℂ := fun b => if b then -Complex.I else Complex.I
  let y : Bool → ℂ := fun b => 3 + x b
  have hj (b : Bool) : JoinedIn cuts.supportᶜ (x b) (y b) := by
    refine ⟨Path.segment _ _, fun t ht => ?_⟩
    have h := cut_support_im cuts ht
    rw [Path.segment_apply, lineMap_im] at h
    cases b <;> norm_num [x, y, Complex.add_im] at h
  obtain ⟨P, hP, _, _, hjoin, hlocal⟩ :=
    cuts.exists_polygonal_embedding_preserving_joins drawing_embedding hdecl x y hj
  have hv : 3 ∈ twoEdges.vertices := by decide
  have hno : ∀ d : twoEdges.Dart, d.vertex ≠ 3 := by decide
  refine ⟨cuts, P, hP, hjoin false, hjoin true, fun z hz => (hlocal 3 hv z hz).trans ?_⟩
  have hfull : z ∈ Metric.closedBall (drawing.vertex 3) (cuts.radius 3) :=
    Metric.closedBall_subset_closedBall (by linarith [cuts.radius_pos 3 hv])
      (Metric.ball_subset_closedBall hz)
  rw [cuts.mem_support_iff_in_disk hdecl hv hfull]
  exact ⟨fun h => h.elim id (fun ⟨d, hd, _⟩ => (hno d hd).elim), Or.inl⟩

-- Choose disks and a replacement that preserve a path in the original complement.
example : ∃ P : twoEdges.PolygonalDrawing, P.IsEmbedding ∧ P.vertex = drawing.vertex ∧
    JoinedIn P.toContinuousDrawing.supportᶜ Complex.I (3 + Complex.I) := by
  let p := Path.segment Complex.I (3 + Complex.I)
  have hK : IsClosed (Set.range p) := (isCompact_range p.continuous).isClosed
  have havoid : Disjoint drawing.support (Set.range p) := by
    apply Set.disjoint_left.mpr
    intro z hz hp
    have hzero : z.im = 0 := by
      rcases hz with hvertex | hedge
      · obtain ⟨v, _, rfl⟩ := hvertex
        exact Complex.natCast_im v
      · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.mp hedge
        rw [extend_drawing e ht, Complex.ofReal_im]
    obtain ⟨t, rfl⟩ := hp
    dsimp only [p] at hzero
    rw [Path.segment_apply, lineMap_im] at hzero
    norm_num [Complex.add_im] at hzero
  have hdecl : ∀ v ∈ twoEdges.incidenceVertices, v ∈ twoEdges.vertices := by decide
  obtain ⟨P, hP, hv, hdisj⟩ := drawing_embedding.exists_polygonal_embedding_avoiding hdecl hK havoid
  rw [← P.toContinuousDrawing_support] at hdisj
  exact ⟨P, hP, hv, p, fun t ht => Set.disjoint_left.mp hdisj ht (mem_range_self t)⟩

-- The middle neighborhood is still path connected after deleting the arc and misses the next edge.
example :
    let e : Fin twoEdges.edges.length := ⟨0, by decide⟩
    let d : twoEdges.Dart := (⟨1, by decide⟩, false)
    ∃ (cuts : drawing.DiskCuts) (ε : ℝ), 0 < ε ∧
      let U := Metric.thickening ε (range (cuts.middlePath e))
      cuts.innerContact (e, true) ∈ U ∧ Disjoint U (cuts.radialSegment d) ∧
      IsPathConnected (U \ range (cuts.middlePath e)) ∧
      JoinedIn Uᶜ (drawing.vertex (twoEdges.edgeEndpoint e false))
        (drawing.vertex (twoEdges.edgeEndpoint e true)) := by
  let e : Fin twoEdges.edges.length := ⟨0, by decide⟩
  let d : twoEdges.Dart := (⟨1, by decide⟩, false)
  have hdecl : ∀ v ∈ twoEdges.incidenceVertices, v ∈ twoEdges.vertices := by decide
  obtain ⟨cuts⟩ := drawing_embedding.exists_diskCuts hdecl
  obtain ⟨ε, hε, _, _, hradial, hpath, hjoin⟩ :=
    cuts.exists_thickening_middlePath drawing_embedding hdecl e
  exact ⟨cuts, ε, hε, Metric.self_subset_thickening hε _ ⟨1, (cuts.middlePath e).target⟩,
    hradial d (by decide), hpath, hjoin⟩

-- One simple boundary cycle crosses both tails in the adjacent-edge drawing.
example :
    let e : Fin twoEdges.edges.length := ⟨0, by decide⟩
    ∃ (cuts : drawing.DiskCuts) (p : Route), p.IsSimple ∧ p.finish = p.start ∧
      Disjoint p.support (range (cuts.middlePath e)) ∧
      p.support ∩ cuts.support ⊆ cuts.innerSegment (e, false) ∪ cuts.innerSegment (e, true) ∧
      JoinedIn p.supportᶜ (drawing.vertex (twoEdges.edgeEndpoint e false))
        (drawing.vertex (twoEdges.edgeEndpoint e true)) ∧
      ∀ side : Bool, (∀ k : Fin (p.segments + 1), p.point k ∉ cuts.innerSegment (e, side)) ∧
        ∃! z, z ∈ cuts.innerSegment (e, side) ∩ p.support := by
  have hdecl : ∀ v ∈ twoEdges.incidenceVertices, v ∈ twoEdges.vertices := by decide
  obtain ⟨cuts⟩ := drawing_embedding.exists_diskCuts hdecl
  exact ⟨cuts, cuts.exists_middlePath_boundary_cycle drawing_embedding hdecl _⟩

-- The same conclusion holds when both tails start at the same graph vertex.
example :
    ∃ (cuts : loopDrawing.DiskCuts) (p : Route), p.IsSimple ∧ p.finish = p.start ∧
      ∀ side : Bool, ∃! z, z ∈ cuts.innerSegment (⟨0, by decide⟩, side) ∩ p.support := by
  have hdecl : ∀ v ∈ oneLoop.incidenceVertices, v ∈ oneLoop.vertices := by decide
  obtain ⟨cuts⟩ := loopDrawing_embedding.exists_diskCuts hdecl
  obtain ⟨p, hsimple, hclosed, _, _, _, hcross⟩ :=
    cuts.exists_middlePath_boundary_cycle loopDrawing_embedding hdecl ⟨0, by decide⟩
  exact ⟨cuts, p, hsimple, hclosed, fun side => (hcross side).2⟩

-- A complementary arc joins points on opposite sides of the two outward tails
-- of a loop, arbitrarily close to the two crossings.
example :
    let e : Fin oneLoop.edges.length := ⟨0, by decide⟩
    ∃ (cuts : loopDrawing.DiskCuts) (B : cuts.MiddleBoundary e),
      ∀ r > 0, ∃ x y : ℂ,
        x ∈ Metric.ball (B.route.eval (B.index false) (B.boundaryTime false)) r ∧
        y ∈ Metric.ball (B.route.eval (B.index true) (B.boundaryTime true)) r ∧
        let raySide (side : Bool) (w : ℂ) :=
          ((w - 1) / (cuts.innerContact (e, side) - 1)).im
        raySide false x * raySide true y < 0 ∧ JoinedIn cuts.supportᶜ x y := by
  let e : Fin oneLoop.edges.length := ⟨0, by decide⟩
  have hdecl : ∀ v ∈ oneLoop.incidenceVertices, v ∈ oneLoop.vertices := by decide
  obtain ⟨cuts⟩ := loopDrawing_embedding.exists_diskCuts hdecl
  obtain ⟨B⟩ := cuts.exists_middleBoundary loopDrawing_embedding hdecl e
  obtain ⟨hA, _, _, hcover⟩ := B.arcs
  obtain ⟨early, sign, hsign, hports⟩ := B.arcs_approach_tail_sides
  refine ⟨cuts, B, fun r hr => ?_⟩
  obtain ⟨x, hx, hxs⟩ := (hports false r hr).1
  obtain ⟨y, hy, hys⟩ := (hports true r hr).1
  refine ⟨x, y, hx.2, hy.2, ?_, (hA.joinedIn _ hx.1 _ hy.1).mono ?_⟩
  · cases early <;> rcases hsign with hsg | hsg <;>
      simp only [hsg, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, mul_one,
        mul_neg_one, neg_neg, neg_pos] at hxs hys
    · exact mul_neg_of_pos_of_neg hxs hys
    · exact mul_neg_of_neg_of_pos hxs hys
    · exact mul_neg_of_neg_of_pos hxs hys
    · exact mul_neg_of_pos_of_neg hxs hys
  · intro w hw
    exact (show w ∈ B.route.support \ cuts.support from hcover ▸ Or.inl hw).2

-- The corner at the shared vertex of the two edges has both boundary sides.
example :
    let a : twoEdges.Dart := (⟨0, by decide⟩, true)
    let b : twoEdges.Dart := (⟨1, by decide⟩, false)
    ∃ (P : twoEdges.PolygonalDrawing) (_ : P.IsEmbedding) (face : Set ℂ),
      P.IsSegmentSideComponent (P.segmentEnd a).1 1 face ∧
      P.IsSegmentSideComponent (P.segmentEnd b).1 1 face := by
  let a : twoEdges.Dart := (⟨0, by decide⟩, true)
  let b : twoEdges.Dart := (⟨1, by decide⟩, false)
  have hdecl : ∀ v ∈ twoEdges.incidenceVertices, v ∈ twoEdges.vertices := by decide
  obtain ⟨cuts⟩ := drawing_embedding.exists_diskCuts hdecl
  obtain ⟨r, _, hR⟩ := cuts.exists_rotation drawing_embedding hdecl
  have heq : a.vertex = b.vertex := by decide
  have hne : a ≠ b := by decide
  have hnot : r.rotate a ≠ a := fun h =>
    hne (((r.sameCycle_iff a b).mpr heq).eq_of_left h)
  have hcases : ∀ d : twoEdges.Dart, d.vertex = a.vertex → d = a ∨ d = b := by decide
  have hrot : r.rotate a = b := (hcases (r.rotate a) (r.vertex_rotate a)).resolve_left hnot
  obtain ⟨sample, _, _, hsides, _, _⟩ :=
    cuts.exists_vertex_sector_samples drawing_embedding hdecl hR
  obtain ⟨P, hP, hv, hg, _, hlocal⟩ :=
    cuts.exists_polygonal_embedding drawing_embedding hdecl isClosed_empty disjoint_bot_right
  obtain ⟨hleft, hright⟩ := hsides hP hv (cuts.direction_eq_of_germ_eq hg) hlocal a
  rw [hrot] at hleft
  exact ⟨P, hP, connectedComponentIn P.supportᶜ (sample a), hright, hleft⟩

open Graph.RotationSystem in
-- The opposite ends of a polygonal bridge have distinct samples in the same cut face.
example : ∃ (cuts : (Graph.PolygonalDrawing.star 1).toContinuousDrawing.DiskCuts) (z w : ℂ),
    z ≠ w ∧ z ∉ cuts.support ∧ w ∉ cuts.support ∧
    connectedComponentIn cuts.supportᶜ z = connectedComponentIn cuts.supportᶜ w := by
  let hP := Graph.PolygonalDrawing.star_isEmbedding 1
  let r := hP.rotation
  let a := starDartEquiv 1 (0, false)
  let hdecl := starGraph_endpoints_declared 1
  obtain ⟨cuts, sample, _, _, hs, horbit⟩ :=
    hP.exists_diskCuts_with_face_samples hP.realizes_rotation hdecl
  have hsingle : ∀ d e : (starGraph 1).Dart, e.vertex = d.vertex → e = d := by decide
  have hrotate (d : (starGraph 1).Dart) : r.rotate d = d :=
    hsingle d (r.rotate d) (r.vertex_rotate d)
  have hstep : r.faceNext a = a.reverse := by
    change r.rotate.symm a.reverse = a.reverse
    apply r.rotate.injective
    rw [Equiv.apply_symm_apply, hrotate]
  have hcycle : r.faceNext.SameCycle a a.reverse := by
    rw [← hstep]
    exact Equiv.Perm.sameCycle_apply_right.mpr .rfl
  refine ⟨cuts, sample a, sample a.reverse, ?_, (hs a).2, (hs a.reverse).2,
    (horbit a a.reverse (sameComponent_reverse hdecl a)).mpr hcycle⟩
  have hin (d : (starGraph 1).Dart) :
      sample d ∈ Metric.closedBall ((Graph.PolygonalDrawing.star 1).vertex d.vertex)
        (cuts.radius d.vertex) :=
    Metric.closedBall_subset_closedBall (by linarith [cuts.radius_pos _ (vertex_mem hdecl d)])
      (Metric.ball_subset_closedBall (hs d).1)
  intro he
  exact Set.disjoint_left.mp (cuts.disks_disjoint _ (vertex_mem hdecl a)
    _ (vertex_mem hdecl a.reverse) (by decide)) (hin a) (he.symm ▸ hin a.reverse)

open Graph.RotationSystem in
-- At a leaf, one straight access reaches the component on both sides of the bridge.
example :
    let P := Graph.PolygonalDrawing.star 1
    let d := starDartEquiv 1 (0, false)
    ∃ x : ℂ, (∀ t : unitInterval, t ≠ 0 → Path.segment (P.vertex d.vertex) x t ∉ P.support) ∧
      let face := connectedComponentIn P.supportᶜ x
      P.IsSegmentSideComponent (P.segmentEnd d).1 1 face ∧
      P.IsSegmentSideComponent (P.segmentEnd d).1 (-1) face := by
  dsimp only
  let hP := Graph.PolygonalDrawing.star_isEmbedding 1
  let d := starDartEquiv 1 (0, false)
  have hsingle : ∀ a b : (starGraph 1).Dart, b.vertex = a.vertex → b = a := by decide
  have hfixed : hP.rotation.rotate d = d := hsingle d _ (hP.rotation.vertex_rotate d)
  have hinv : hP.rotation.rotate.symm d = d := (Equiv.symm_apply_eq _).mpr hfixed.symm
  obtain ⟨x, hx, hleft, hright⟩ := hP.exists_vertex_sector_access hP.realizes_rotation d
    (vertex_mem (starGraph_endpoints_declared 1) d)
  rw [hinv] at hright
  exact ⟨x, hx, hleft, hright⟩
