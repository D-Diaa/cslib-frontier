/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Orthogonal
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic

/-!
# Boundary cycles of lattice cells

Mark a finite set of unit squares by their lower-left corners. Their boundary consists
of the lattice edges used an odd number of times by the squares. Each boundary edge
lies on a simple cycle of boundary edges. Indeed, the four sides of each square
cross every vertex cut evenly, so their sum modulo two does too.
-/

public section

namespace Cslib.Orthogonal

/-- The four sides of the unit square with lower-left corner `c`, starting at the
bottom side and proceeding counterclockwise. The sides themselves are unoriented. -/
@[expose] def cellSide (c : Point) (i : Fin 4) : Sym2 Point :=
  ![s(c, (c.1 + 1, c.2)), s((c.1 + 1, c.2), (c.1 + 1, c.2 + 1)),
    s((c.1 + 1, c.2 + 1), (c.1, c.2 + 1)), s((c.1, c.2 + 1), c)] i

/-- The lower-left corner of the unit square across the given side. -/
@[expose] def cellAcross (c : Point) (i : Fin 4) : Point :=
  ![(c.1, c.2 - 1), (c.1 + 1, c.2), (c.1, c.2 + 1), (c.1 - 1, c.2)] i

/-- The cell across a side is different from the original cell. -/
theorem cellAcross_ne (c : Point) (i : Fin 4) : cellAcross c i ≠ c := by
  rcases c with ⟨x, y⟩
  fin_cases i <;> simp [cellAcross]

private theorem cellSide_eq_cellSide_iff {c d : Point} {i j : Fin 4} :
    cellSide d j = cellSide c i ↔ (d = c ∧ j = i) ∨ (d = cellAcross c i ∧ j = i + 2) := by
  rcases c with ⟨x, y⟩
  rcases d with ⟨u, v⟩
  fin_cases i <;> fin_cases j <;> simp [cellSide, cellAcross] <;> omega

/-- The opposite square names the same unoriented side with the opposite side index. -/
theorem cellSide_cellAcross (c : Point) (i : Fin 4) :
    cellSide (cellAcross c i) (i + 2) = cellSide c i :=
  cellSide_eq_cellSide_iff.mpr (Or.inr ⟨rfl, rfl⟩)

private def allSides (cells : Finset Point) : Finset (Sym2 Point) :=
  cells.biUnion fun c => Finset.univ.image (cellSide c)

private def sideParity (cells : Finset Point) (e : Sym2 Point) : ZMod 2 :=
  ∑ c ∈ cells, ∑ i : Fin 4, if cellSide c i = e then 1 else 0

/-- The edges left after cancelling the occurrences of square sides in pairs. -/
def gridBoundaryEdges (cells : Finset Point) : Finset (Sym2 Point) :=
  (allSides cells).filter fun e => sideParity cells e ≠ 0

/-- The graph of the boundary unit edges of a finite collection of marked squares. -/
def gridBoundary (cells : Finset Point) : SimpleGraph Point :=
  SimpleGraph.fromEdgeSet (gridBoundaryEdges cells : Set (Sym2 Point))

private theorem cellSide_mem_allSides (cells : Finset Point) {c : Point}
    (hc : c ∈ cells) (i : Fin 4) : cellSide c i ∈ allSides cells :=
  Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩

private theorem sideParity_cellSide (cells : Finset Point) (c : Point) (i : Fin 4) :
    sideParity cells (cellSide c i) =
      (if c ∈ cells then 1 else 0) + (if cellAcross c i ∈ cells then 1 else 0) := by
  have single (d : Point) (j : Fin 4) :
      (∑ b ∈ cells, ∑ k : Fin 4, if b = d ∧ k = j then (1 : ZMod 2) else 0) =
        if d ∈ cells then 1 else 0 := by
    simp [ite_and, Finset.sum_ite_eq']
  calc
    _ = ∑ b ∈ cells, ∑ k : Fin 4,
        ((if b = c ∧ k = i then (1 : ZMod 2) else 0) +
          (if b = cellAcross c i ∧ k = i + 2 then 1 else 0)) := by
      rw [sideParity]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => ?_
      simp only [cellSide_eq_cellSide_iff]
      by_cases h : b = c ∧ k = i <;> simp [h]
    _ = _ := by simp only [Finset.sum_add_distrib, single]

/-- A unit edge lies on the boundary exactly when one of its adjacent squares is marked. -/
theorem cellSide_mem_gridBoundaryEdges_iff (cells : Finset Point) (c : Point) (i : Fin 4) :
    cellSide c i ∈ gridBoundaryEdges cells ↔
      (c ∈ cells ∧ cellAcross c i ∉ cells) ∨ (c ∉ cells ∧ cellAcross c i ∈ cells) := by
  have hop := cellSide_cellAcross c i
  rw [gridBoundaryEdges, Finset.mem_filter, sideParity_cellSide]
  by_cases hc : c ∈ cells <;> by_cases hn : cellAcross c i ∈ cells
  · simp [hc, hn, ZModModule.add_self]
  · simp [hc, hn, cellSide_mem_allSides _ hc]
  · have h := hop ▸ cellSide_mem_allSides _ hn (i + 2)
    simp [hc, hn, h]
  · simp [hc, hn]

/-- Each boundary edge is a side of a marked square. -/
theorem exists_cellSide_of_mem_gridBoundaryEdges {cells : Finset Point} {e : Sym2 Point}
    (he : e ∈ gridBoundaryEdges cells) : ∃ c ∈ cells, ∃ i : Fin 4, cellSide c i = e := by
  obtain ⟨c, hc, hside⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp he).1
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hside
  exact ⟨c, hc, i, hi⟩

/-- Every boundary edge is a lattice unit segment. -/
theorem length_eq_one_of_mem_gridBoundaryEdges {cells : Finset Point} {a b : Point}
    (he : s(a, b) ∈ gridBoundaryEdges cells) : length a b = 1 := by
  obtain ⟨c, _, i, hi⟩ := exists_cellSide_of_mem_gridBoundaryEdges he
  rcases c with ⟨x, y⟩
  fin_cases i <;>
    rcases Sym2.eq_iff.mp hi with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    subst a <;> subst b <;> simp [length]

/-- The boundary graph retains all edges selected by the square boundary. -/
theorem edgeSet_gridBoundary (cells : Finset Point) :
    (gridBoundary cells).edgeSet = (gridBoundaryEdges cells : Set (Sym2 Point)) := by
  ext e
  obtain ⟨a, b⟩ := e
  constructor
  · exact fun h => ((gridBoundary cells).mem_edgeSet.mp h).1
  · intro h
    apply (gridBoundary cells).mem_edgeSet.mpr
    refine ⟨h, ?_⟩
    rintro rfl
    simpa [length] using length_eq_one_of_mem_gridBoundaryEdges h

private def cutLabel (χ : Point → ZMod 2) : Sym2 Point → ZMod 2 :=
  Sym2.lift ⟨fun a b => χ a + χ b, fun a b => add_comm (χ a) (χ b)⟩

private theorem sum_cutLabel_cellSide (χ : Point → ZMod 2) (c : Point) :
    ∑ i : Fin 4, cutLabel χ (cellSide c i) = 0 := by
  let w := χ c
  let x := χ (c.1 + 1, c.2)
  let y := χ (c.1 + 1, c.2 + 1)
  let z := χ (c.1, c.2 + 1)
  rw [Fin.sum_univ_four]
  change (w + x) + (x + y) + (y + z) + (z + w) = 0
  calc
    _ = (w + w) + (x + x) + (y + y) + (z + z) := by ac_rfl
    _ = 0 := by simp only [ZModModule.add_self]

private theorem sum_cutLabel_gridBoundaryEdges (cells : Finset Point) (χ : Point → ZMod 2) :
    ∑ e ∈ gridBoundaryEdges cells, cutLabel χ e = 0 := by
  calc
    _ = ∑ e ∈ allSides cells, sideParity cells e * cutLabel χ e := by
      rw [gridBoundaryEdges, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e _
      have h : ∀ a : ZMod 2, (if a ≠ 0 then (1 : ZMod 2) else 0) = a := by decide
      by_cases he : sideParity cells e = 0
      · simp [he]
      · rw [ite_eq_left he, ← h (sideParity cells e), ite_eq_left he, one_mul]
    _ = ∑ c ∈ cells, ∑ i : Fin 4, cutLabel χ (cellSide c i) := by
      simp only [sideParity, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq]
      exact ite_eq_left (cellSide_mem_allSides _ hc i)
    _ = 0 := by simp only [sum_cutLabel_cellSide, Finset.sum_const_zero]

/-- Each selected grid edge belongs to a simple cycle consisting of selected edges. -/
theorem exists_cycle_mem_edges_gridBoundary {cells : Finset Point} {e : Sym2 Point}
    (he : e ∈ gridBoundaryEdges cells) :
    ∃ (v : Point) (w : (gridBoundary cells).Walk v v), w.IsCycle ∧ e ∈ w.edges := by
  classical
  have hmem : e ∈ (gridBoundary cells).edgeSet := (edgeSet_gridBoundary cells).symm ▸ he
  by_contra! hcycle
  have hb := (SimpleGraph.isBridge_iff_forall_cycle_notMem hmem).mpr hcycle
  obtain ⟨a, b⟩ := e
  let H := (gridBoundary cells).deleteEdges {s(a, b)}
  have hab : ¬ H.Reachable a b := SimpleGraph.isBridge_iff.mp hb
  let χ (v : Point) : ZMod 2 := if H.Reachable a v then 0 else 1
  have hlabel : cutLabel χ s(a, b) = 1 := by
    simp [cutLabel, χ, hab]
  have hzero : ∀ f ∈ gridBoundaryEdges cells, f ≠ s(a, b) → cutLabel χ f = 0 := by
    intro f hf hne
    obtain ⟨u, v⟩ := f
    have hf' : s(u, v) ∈ (gridBoundary cells).edgeSet := (edgeSet_gridBoundary cells).symm ▸ hf
    have huv : H.Adj u v := SimpleGraph.deleteEdges_adj.mpr
      ⟨(gridBoundary cells).mem_edgeSet.mp hf', hne⟩
    have hr : H.Reachable a u ↔ H.Reachable a v :=
      ⟨fun h => h.trans huv.reachable, fun h => h.trans huv.symm.reachable⟩
    rw [cutLabel, Sym2.lift_mk]
    by_cases h : H.Reachable a u
    · simp [χ, h, ← hr]
    · simp only [χ, ← hr, ite_eq_right h, ZModModule.add_self]
  have hs := sum_cutLabel_gridBoundaryEdges cells χ
  rw [Finset.sum_eq_single_of_mem _ he hzero, hlabel] at hs
  exact one_ne_zero hs

end Cslib.Orthogonal
