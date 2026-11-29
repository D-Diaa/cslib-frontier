/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Orthogonal.GridCover
public import CslibFrontier.Foundations.Geometry.Polygonal.Route
import CslibFrontier.Foundations.Geometry.Orthogonal.Polygonal
import CslibFrontier.Foundations.Geometry.Orthogonal.UnitSegments

/-!
# Polygonal routes of grid boundary cycles

A cycle in the exposed-side graph of a square grid gives a simple closed polygonal
route, with each segment following the corresponding exposed side.
-/

public section

namespace Cslib.Orthogonal.SquareGrid

open Set

private noncomputable def place (g : SquareGrid) : ℂ →ᵃ[ℝ] ℂ :=
  AffineMap.const ℝ ℂ g.origin + g.mesh • AffineMap.id ℝ ℂ

private theorem place_injective (g : SquareGrid) : Function.Injective g.place := by
  intro x y h
  exact smul_right_injective ℂ g.mesh_pos.ne' (add_left_cancel h)

private theorem place_complexPoint (g : SquareGrid) (p : Point) :
    g.place (complexPoint p) = g.point p := by
  change g.origin + g.mesh • complexPoint p = g.point p
  apply Complex.ext
  · rw [g.point_re]
    simp [complexPoint, realPoint, Complex.equivRealProdCLM_symm_apply, Complex.add_re,
      Complex.mul_re]
  · rw [g.point_im]
    simp [complexPoint, realPoint, Complex.equivRealProdCLM_symm_apply, Complex.add_im,
      Complex.mul_im]

private theorem point_injective (g : SquareGrid) : Function.Injective g.point := by
  intro x y h
  exact complexPoint_injective (g.place_injective (by simpa only [g.place_complexPoint] using h))

/-- Place the vertices of a nonempty boundary walk in order on the affine grid. -/
@[expose] noncomputable def walkRoute (g : SquareGrid) {cells : Finset Point} {u v : Point}
    (w : (gridBoundary cells).Walk u v) : Polygonal.Route where
  bends := w.length - 1
  point i := g.point (w.getVert i.val)

/-- A nonempty walk and its route have the same number of steps. -/
theorem walkRoute_segments (g : SquareGrid) {cells : Finset Point} {u v : Point}
    {w : (gridBoundary cells).Walk u v} (hw : 0 < w.length) :
    (g.walkRoute w).segments = w.length := Nat.sub_add_cancel hw

/-- Each segment traces exactly its walk edge's geometric side. -/
theorem walkRoute_segment (g : SquareGrid) {cells : Finset Point} {u v : Point}
    (w : (gridBoundary cells).Walk u v) (i : Fin (g.walkRoute w).segments) :
    _root_.segment ℝ ((g.walkRoute w).point i.castSucc) ((g.walkRoute w).point i.succ) =
      g.sideSupport s(w.getVert i.val, w.getVert (i.val + 1)) := by rfl

/-- The route covers exactly the geometric sides traversed by the nonempty walk. -/
theorem support_walkRoute (g : SquareGrid) {cells : Finset Point} {u v : Point}
    {w : (gridBoundary cells).Walk u v} (hw : 0 < w.length) :
    (g.walkRoute w).support = ⋃ e ∈ w.edges, g.sideSupport e := by
  ext z
  simp only [Polygonal.Route.support, mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    have hi' : i.val < w.length := g.walkRoute_segments hw ▸ i.isLt
    rw [g.walkRoute_segment] at hi
    exact ⟨_, (w.mk_mem_edges_iff_exists).mpr ⟨_, hi', rfl⟩, hi⟩
  · rintro ⟨e, he, hz⟩
    obtain ⟨a, b⟩ := e
    obtain ⟨i, hi, h⟩ := (w.mk_mem_edges_iff_exists).mp he
    refine ⟨⟨i, g.walkRoute_segments hw ▸ hi⟩, ?_⟩
    rw [g.walkRoute_segment]
    exact h.symm ▸ hz

/-- A closed walk has coinciding polygonal endpoints. -/
theorem start_eq_finish_walkRoute (g : SquareGrid) {cells : Finset Point} {v : Point}
    (w : (gridBoundary cells).Walk v v) :
    (g.walkRoute w).start = (g.walkRoute w).finish := by
  change g.point (w.getVert 0) = g.point (w.getVert ((g.walkRoute w).segments))
  rw [SimpleGraph.Walk.getVert_zero, w.getVert_of_length_le]
  change w.length ≤ w.length - 1 + 1
  omega

private theorem real_mem_walkRoute_segment (g : SquareGrid) {cells : Finset Point}
    {u v : Point} (w : (gridBoundary cells).Walk u v) (i : Fin (g.walkRoute w).segments)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    Complex.equivRealProdCLM (AffineMap.lineMap
      (complexPoint (w.getVert i.val)) (complexPoint (w.getVert (i.val + 1))) t) ∈
        segment (w.getVert i.val) (w.getVert (i.val + 1)) := by
  rw [show Complex.equivRealProdCLM
      (AffineMap.lineMap (complexPoint (w.getVert i.val))
        (complexPoint (w.getVert (i.val + 1))) t) =
      AffineMap.lineMap (realPoint (w.getVert i.val)) (realPoint (w.getVert (i.val + 1))) t by
    rw [← equivRealProd_complexPoint (w.getVert i.val),
      ← equivRealProd_complexPoint (w.getVert (i.val + 1))]
    exact AffineMap.apply_lineMap Complex.equivRealProdCLM.toLinearMap.toAffineMap _ _ _]
  exact lineMap_mem_segment ℝ _ _ ht

/-- The route of a boundary cycle is simple, with its two chain endpoints identified. -/
theorem isSimple_walkRoute_of_isCycle (g : SquareGrid) {cells : Finset Point} {v : Point}
    {w : (gridBoundary cells).Walk v v} (hw : w.IsCycle) : (g.walkRoute w).IsSimple := by
  let P := g.walkRoute w
  have hlen := g.walkRoute_segments (show 0 < w.length from by have := hw.three_le_length; omega)
  have nv (i : Fin P.segments) : i.val < w.length := hlen ▸ i.isLt
  have step (i : Fin P.segments) : length (w.getVert i.val) (w.getVert (i.val + 1)) = 1 :=
    length_eq_one_of_mem_gridBoundaryEdges
      (edgeSet_gridBoundary cells ▸
        (gridBoundary cells).mem_edgeSet.mpr (w.adj_getVert_succ (nv i)))
  have point_ne (i : Fin P.segments) : P.point i.castSucc ≠ P.point i.succ :=
    g.point_injective.ne (w.adj_getVert_succ (nv i)).ne
  have eval_eq (i : Fin P.segments) (t : ℝ) : P.eval i t =
      g.place (AffineMap.lineMap (complexPoint (w.getVert i.val))
        (complexPoint (w.getVert (i.val + 1))) t) :=
    by rw [AffineMap.apply_lineMap, g.place_complexPoint, g.place_complexPoint]; rfl
  have noEdge (i j : Fin P.segments) (hne : i ≠ j) :
      s(w.getVert i.val, w.getVert (i.val + 1)) ≠
        s(w.getVert j.val, w.getVert (j.val + 1)) := by
    intro he
    have hi : i.val < w.edges.length := w.length_edges ▸ nv i
    have hj : j.val < w.edges.length := w.length_edges ▸ nv j
    apply hne
    exact Fin.ext (hw.isTrail.edges_nodup.getElem_inj_iff.mp
      ((SimpleGraph.Walk.getElem_edges hi).trans
        (he.trans (SimpleGraph.Walk.getElem_edges hj).symm)))
  have parameter_at (i : Fin P.segments) (t : ℝ)
      (hc : P.eval i t = P.point i.castSucc ∨ P.eval i t = P.point i.succ) :
      ∃ k ≤ w.length, P.position i t = (k : ℝ) ∧ P.eval i t = g.point (w.getVert k) := by
    rcases hc with he | he
    · have ht := (AffineMap.lineMap_eq_left_iff.mp he).resolve_left (point_ne i)
      exact ⟨i.val, (nv i).le, by simp [Polygonal.Route.position, ht], he⟩
    · have ht := (AffineMap.lineMap_eq_right_iff.mp he).resolve_left (point_ne i)
      exact ⟨i.val + 1, nv i, by simp [Polygonal.Route.position, ht], he⟩
  have index_eq {i j : ℕ} (hi : i < w.length) (hj : j < w.length)
      (he : w.getVert i = w.getVert j) : i = j := by
    have hi' : i < w.support.dropLast.length := by simpa [w.length_support] using hi
    have hj' : j < w.support.dropLast.length := by simpa [w.length_support] using hj
    apply (hw.nodup_dropLast_support.getElem_inj_iff (hi := hi') (hj := hj')).mp
    simpa only [List.getElem_dropLast] using
      (w.getVert_eq_support_getElem hi.le).symm.trans
        (he.trans (w.getVert_eq_support_getElem hj.le))
  intro i j s t hs ht he
  by_cases hij : i = j
  · subst j
    exact .inl (congrArg (P.position i) (AffineMap.lineMap_injective ℝ (point_ne i) he))
  have hp := (eval_eq i s).symm.trans (he.trans (eval_eq j t))
  have hreal := congrArg Complex.equivRealProdCLM (g.place_injective hp)
  have hcontact := endpointContacts_unit (step i) (step j)
    (fun h => noEdge i j hij (congrArg (fun p : Point × Point => s(p.1, p.2)) h))
    (fun h => noEdge i j hij
      ((congrArg (fun p : Point × Point => s(p.1, p.2)) h).trans (Sym2.eq_swap)))
    (Complex.equivRealProdCLM _) (g.real_mem_walkRoute_segment w i hs)
    (hreal.symm ▸ g.real_mem_walkRoute_segment w j ht)
  have at_endpoint (k : Fin P.segments) (u : ℝ)
      (hk : Complex.equivRealProdCLM (AffineMap.lineMap (complexPoint (w.getVert k.val))
          (complexPoint (w.getVert (k.val + 1))) u) =
        realPoint (w.getVert k.val) ∨
        Complex.equivRealProdCLM (AffineMap.lineMap (complexPoint (w.getVert k.val))
          (complexPoint (w.getVert (k.val + 1))) u) = realPoint (w.getVert (k.val + 1))) :
      P.eval k u = P.point k.castSucc ∨ P.eval k u = P.point k.succ :=
    have recover {a : Point} (h : Complex.equivRealProdCLM
        (AffineMap.lineMap (complexPoint (w.getVert k.val))
          (complexPoint (w.getVert (k.val + 1))) u) = realPoint a) :
        P.eval k u = g.point a :=
      (eval_eq k u).trans ((congrArg g.place
        (Complex.equivRealProdCLM.injective (h.trans (equivRealProd_complexPoint a).symm))).trans
        (g.place_complexPoint a))
    hk.imp recover recover
  obtain ⟨a, ha, hpa, hza⟩ := parameter_at i s (at_endpoint i s hcontact.1)
  obtain ⟨b, hb, hpb, hzb⟩ := parameter_at j t (at_endpoint j t (hreal ▸ hcontact.2))
  have hab := g.point_injective (hza.symm.trans (he.trans hzb))
  rcases ha.lt_or_eq with ha | rfl <;> rcases hb.lt_or_eq with hb | rfl
  · exact .inl (hpa.trans ((congrArg (Nat.cast : ℕ → ℝ) (index_eq ha hb hab)).trans hpb.symm))
  · have ha0 := index_eq ha (by omega : 0 < w.length) (by simpa only [w.getVert_length,
      w.getVert_zero] using hab)
    have hstart : P.AtEnd i s false := hpa.trans (by simp [ha0])
    have hfinish : P.AtEnd j t true := hpb.trans (by
      change (w.length : ℝ) = (P.segments : ℝ)
      rw [hlen])
    exact .inr (.inl ⟨hstart, hfinish⟩)
  · have hb0 := index_eq hb (by omega : 0 < w.length) (by simpa only [w.getVert_length,
      w.getVert_zero] using hab.symm)
    have hfinish : P.AtEnd i s true := hpa.trans (by
      change (w.length : ℝ) = (P.segments : ℝ)
      rw [hlen])
    have hstart : P.AtEnd j t false := hpb.trans (by simp [hb0])
    exact .inr (.inr ⟨hfinish, hstart⟩)
  · exact .inl (hpa.trans hpb.symm)

end Cslib.Orthogonal.SquareGrid
