/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module

public import CslibFrontier.Computability.Complexity.Problems.Graph.OrthogonalDrawing.Polygonal
import CslibFrontier.Foundations.Geometry.Orthogonal.GridCycle

/-!
A genuine one-edge integer drawing supplies the polygonal embedding contract, including
full real segment contacts. The route is supplied in the opposite orientation to its edge,
so this also checks that shared normalization retains the actual graph endpoints.
-/

open Cslib.Complexity Cslib.Complexity.Graph Cslib.Orthogonal

public section

namespace CslibFrontierTests.OrthogonalPolygonal

/-- One indexed edge with sparse original endpoint labels. -/
def oneEdge : Graph := ⟨[7, 23], [(7, 23)]⟩

private def edge : Fin oneEdge.edges.length := ⟨0, by simp [oneEdge]⟩

private def reversedDrawing : OrthogonalDrawing :=
  ([(0, 0), (2, 0)], [[(2, 0), (0, 0)]])

private theorem validDrawing : IsPlanarOrthogonalDrawing oneEdge reversedDrawing where
  vertexCount := rfl
  edgeCount := rfl
  labelsNodup := by decide
  positionsNodup := by decide
  endpointsDeclared := by simp [oneEdge]
  loopless := by simp [oneEdge]
  endpoints i hi := by
    have hi0 : i = 0 := by simpa [oneEdge] using hi
    subst i
    exact .inr ⟨rfl, rfl⟩
  orthogonal i hi := by
    have hi0 : i = 0 := by simpa [oneEdge] using hi
    subst i
    simp [reversedDrawing, IsOrthogonal, List.consecutivePairs, AxisAligned]
  simple i hi := by
    have hi0 : i = 0 := by simpa [oneEdge] using hi
    subst i
    simp [reversedDrawing, IsSimple, List.consecutivePairs]
  avoidsVertices i hi v hv _ := by
    have hi0 : i = 0 := by simpa [oneEdge] using hi
    subst i
    simpa [oneEdge] using hv
  contacts i hi j hj hij := by
    have hi0 : i = 0 := by simpa [oneEdge] using hi
    have hj0 : j = 0 := by simpa [oneEdge] using hj
    exact False.elim (hij (hi0.trans hj0.symm))

example : validDrawing.polygonalDrawing.IsEmbedding :=
  validDrawing.isEmbedding_polygonalDrawing

example : (validDrawing.polygonalDrawing.route edge).bends = 0 := rfl

example : (validDrawing.polygonalDrawing.route edge).endpoint false =
    validDrawing.polygonalDrawing.vertex 7 :=
  validDrawing.polygonalDrawing.endpoint_eq edge false

example : validDrawing.polygonalDrawing.vertex 7 ≠ validDrawing.polygonalDrawing.vertex 23 :=
  validDrawing.isEmbedding_polygonalDrawing.vertex_ne (by decide) (by decide) (by decide)

private def adjacentCells : Finset Point := {(0, 0), (1, 0)}

-- The seam disappears, and an exterior side belongs to a cycle on the remaining sides.
example : cellSide (0, 0) 1 ∉ gridBoundaryEdges adjacentCells ∧
    ∃ (v : Point) (w : (gridBoundary adjacentCells).Walk v v),
      w.IsCycle ∧ cellSide (0, 0) 0 ∈ w.edges := by
  have hout : cellSide (0, 0) 0 ∈ gridBoundaryEdges adjacentCells := by
    rw [cellSide_mem_gridBoundaryEdges_iff]
    decide
  refine ⟨?_, exists_cycle_mem_edges_gridBoundary hout⟩
  rw [cellSide_mem_gridBoundaryEdges_iff]
  decide

-- The cycle of two adjacent cells remains simple and keeps the selected side
-- after changing the origin and scale.
example :
    let g : SquareGrid := ⟨1, 2, by norm_num⟩
    ∃ p : Cslib.Polygonal.Route, p.IsSimple ∧ p.start = p.finish ∧
      g.sideSupport (cellSide (0, 0) 0) ⊆ p.support ∧
      p.support ⊆ g.boundarySupport adjacentCells := by
  let g : SquareGrid := ⟨1, 2, by norm_num⟩
  have hout : cellSide (0, 0) 0 ∈ gridBoundaryEdges adjacentCells := by
    rw [cellSide_mem_gridBoundaryEdges_iff]
    decide
  obtain ⟨v, w, hw, he⟩ := exists_cycle_mem_edges_gridBoundary hout
  have hlen : 0 < w.length := by have := hw.three_le_length; omega
  refine ⟨g.walkRoute w, g.isSimple_walkRoute_of_isCycle hw, g.start_eq_finish_walkRoute w,
    ?_, ?_⟩
  · rw [g.support_walkRoute hlen]
    exact fun z hz => Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨he, hz⟩⟩
  · rw [g.support_walkRoute hlen]
    intro z hz
    obtain ⟨e, hz⟩ := Set.mem_iUnion.mp hz
    obtain ⟨hmem, hside⟩ := Set.mem_iUnion.mp hz
    have hmarked := edgeSet_gridBoundary adjacentCells ▸ w.edges_subset_edgeSet hmem
    exact Set.mem_iUnion.mpr ⟨e, Set.mem_iUnion.mpr ⟨hmarked, hside⟩⟩

private def unitGrid : SquareGrid := ⟨0, 1, zero_lt_one⟩

-- A point on a grid corner marks the cells on both sides of its incident sides.
example : ∃ cells : Finset Point,
    cellSide (0, 0) 0 ∉ gridBoundaryEdges cells ∧
    cellSide (0, 0) 2 ∈ gridBoundaryEdges cells ∧
    ∀ e ∈ gridBoundaryEdges cells, 0 ∉ unitGrid.sideSupport e := by
  obtain ⟨cells, hmark, _, hboundary⟩ :=
    unitGrid.exists_cover (K := {(0 : ℂ)}) isCompact_singleton
  have hzero (c : Point) : c ∈ cells ↔ (0 : ℂ) ∈ unitGrid.cell c := by
    rw [hmark]
    simp
  have hbase : (0, 0) ∈ cells := (hzero _).mpr (by norm_num [SquareGrid.mem_cell_iff, unitGrid])
  have hbelow : cellAcross (0, 0) 0 ∈ cells :=
    (hzero _).mpr (by norm_num [SquareGrid.mem_cell_iff, cellAcross, unitGrid])
  have habove : cellAcross (0, 0) 2 ∉ cells := by
    rw [hzero]
    norm_num [SquareGrid.mem_cell_iff, cellAcross, unitGrid]
  refine ⟨cells, ?_, (cellSide_mem_gridBoundaryEdges_iff _ _ _).mpr (.inl ⟨hbase, habove⟩), ?_⟩
  · rw [cellSide_mem_gridBoundaryEdges_iff]
    simp [hbase, hbelow]
  · exact fun e he hz => (hboundary e he hz).2 rfl

-- A segment entering the interior from the left meets the square frontier once.
example :
    let v : ℂ := ⟨-1, 1 / 2⟩
    let a : ℂ := ⟨1 / 2, 1 / 2⟩
    ∃! z, z ∈ _root_.segment ℝ v a ∧ z ∈ frontier (unitGrid.cell (0, 0)) := by
  apply unitGrid.existsUnique_mem_frontier_of_segment
  · norm_num [SquareGrid.mem_cell_iff, unitGrid]
  · norm_num [SquareGrid.mem_openCell_iff, unitGrid]

end CslibFrontierTests.OrthogonalPolygonal
