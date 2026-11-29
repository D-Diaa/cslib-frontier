/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Orthogonal.GridBoundary
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.Thickening
import CslibFrontier.Foundations.Geometry.Orthogonal.Macrocell
import CslibFrontier.Foundations.Geometry.Orthogonal.Polygonal
import Mathlib.Analysis.Convex.Basic
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Square covers of compact plane sets

A translated and uniformly scaled square grid meets a compact set in finitely many
cells. Mark exactly those cells. Every marked boundary side lies near the set
and misses it, since a point of the set on that side would mark both cells.
-/

public section

namespace Cslib.Orthogonal

open Set

/-- A translated square grid of positive real mesh in the complex plane. -/
structure SquareGrid where
  /-- The coordinate of the lattice origin. -/
  origin : ℂ
  /-- The length of a side of each square. -/
  mesh : ℝ
  /-- The mesh is positive. -/
  mesh_pos : 0 < mesh

namespace SquareGrid

/-- The actual location of a lattice vertex. -/
noncomputable def point (g : SquareGrid) (c : Point) : ℂ :=
  g.origin + g.mesh • complexPoint c

/-- The closed cell indexed by its lower-left vertex. Apply the inverse grid
coordinates to the existing lattice square of side two. -/
def cell (g : SquareGrid) (c : Point) : Set ℂ :=
  {z | (2 * ((z.re - g.origin.re) / g.mesh), 2 * ((z.im - g.origin.im) / g.mesh)) ∈
    closedCell 1 c}

/-- Membership in a closed cell is the pair of inclusive coordinate bounds. -/
theorem mem_cell_iff {g : SquareGrid} {c : Point} {z : ℂ} :
    z ∈ g.cell c ↔
      (g.origin.re + g.mesh * (c.1 : ℝ) ≤ z.re ∧
        z.re ≤ g.origin.re + g.mesh * ((c.1 : ℝ) + 1)) ∧
      (g.origin.im + g.mesh * (c.2 : ℝ) ≤ z.im ∧
        z.im ≤ g.origin.im + g.mesh * ((c.2 : ℝ) + 1)) := by
  have axis (k : ℤ) (x a : ℝ) :
      ((2 * k : ℤ) : ℝ) ≤ 2 * ((x - a) / g.mesh) ∧
        2 * ((x - a) / g.mesh) ≤ ((2 * (k + 1) : ℤ) : ℝ) ↔
      a + g.mesh * (k : ℝ) ≤ x ∧ x ≤ a + g.mesh * ((k : ℝ) + 1) := by
    simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_add, Int.cast_one,
      mul_le_mul_iff_right₀ two_pos, le_div_iff₀ g.mesh_pos, div_le_iff₀ g.mesh_pos]
    rw [mul_comm (k : ℝ) g.mesh, mul_comm ((k : ℝ) + 1) g.mesh]
    constructor <;> rintro ⟨hl, hr⟩ <;> exact ⟨by linarith, by linarith⟩
  simp only [cell, closedCell, mem_ofPred_eq, mul_one]
  rw [← and_assoc, axis c.1 z.re g.origin.re, axis c.2 z.im g.origin.im]

/-- Inclusion of integer coordinates commutes with the two affine coordinate maps. -/
theorem point_re (g : SquareGrid) (c : Point) :
    (g.point c).re = g.origin.re + g.mesh * (c.1 : ℝ) := by
  simp [point, complexPoint, realPoint, Complex.equivRealProdCLM_symm_apply, Complex.add_re,
    Complex.mul_re]

/-- The imaginary coordinate of a grid vertex comes from the second integer coordinate. -/
theorem point_im (g : SquareGrid) (c : Point) :
    (g.point c).im = g.origin.im + g.mesh * (c.2 : ℝ) := by
  simp [point, complexPoint, realPoint, Complex.equivRealProdCLM_symm_apply, Complex.add_im,
    Complex.mul_im]

private theorem convex_cell (g : SquareGrid) (c : Point) : Convex ℝ (g.cell c) := by
  rw [show g.cell c =
      (Complex.reCLM ⁻¹' Icc (g.origin.re + g.mesh * (c.1 : ℝ))
        (g.origin.re + g.mesh * ((c.1 : ℝ) + 1))) ∩
      (Complex.imCLM ⁻¹' Icc (g.origin.im + g.mesh * (c.2 : ℝ))
        (g.origin.im + g.mesh * ((c.2 : ℝ) + 1))) by ext; exact mem_cell_iff]
  exact ((convex_Icc _ _).linear_preimage Complex.reCLM.toLinearMap).inter
    ((convex_Icc _ _).linear_preimage Complex.imCLM.toLinearMap)

/-- The geometric segment of the unoriented lattice edge. -/
noncomputable def sideSupport (g : SquareGrid) : Sym2 Point → Set ℂ :=
  Sym2.lift ⟨fun a b => _root_.segment ℝ (g.point a) (g.point b),
    fun a b => segment_symm ℝ (g.point a) (g.point b)⟩

/-- A square side is contained in the closed cell. -/
theorem sideSupport_cellSide_subset (g : SquareGrid) (c : Point) (i : Fin 4) :
    g.sideSupport (cellSide c i) ⊆ g.cell c := by
  fin_cases i <;> apply (g.convex_cell c).segment_subset <;> rw [mem_cell_iff] <;>
    simp only [point_re, point_im, Int.cast_add, Int.cast_one] <;>
    exact ⟨⟨by nlinarith [g.mesh_pos], by nlinarith [g.mesh_pos]⟩,
      ⟨by nlinarith [g.mesh_pos], by nlinarith [g.mesh_pos]⟩⟩

private theorem mem_some_cell (g : SquareGrid) (z : ℂ) : ∃ c, z ∈ g.cell c := by
  let x := (z.re - g.origin.re) / g.mesh
  let y := (z.im - g.origin.im) / g.mesh
  refine ⟨(⌊x⌋, ⌊y⌋), mem_cell_iff.mpr ?_⟩
  have lower (a b : ℝ) (h : a ≤ b / g.mesh) : g.mesh * a ≤ b :=
    (mul_comm a g.mesh) ▸ (le_div_iff₀ g.mesh_pos).mp h
  have upper (a b : ℝ) (h : b / g.mesh ≤ a) : b ≤ g.mesh * a :=
    (mul_comm a g.mesh) ▸ (div_le_iff₀ g.mesh_pos).mp h
  have hx₀ := lower _ (z.re - g.origin.re) (Int.floor_le x)
  have hx₁ := upper _ (z.re - g.origin.re) (Int.lt_floor_add_one x).le
  have hy₀ := lower _ (z.im - g.origin.im) (Int.floor_le y)
  have hy₁ := upper _ (z.im - g.origin.im) (Int.lt_floor_add_one y).le
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem finite_cells (g : SquareGrid) {K : Set ℂ} (hK : IsCompact K) :
    {c : Point | (g.cell c ∩ K).Nonempty}.Finite := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall g.origin
  obtain ⟨m, hm⟩ := exists_int_gt (R / g.mesh + 1)
  have hm' : R < g.mesh * ((m : ℝ) - 1) := by
    have h := (div_lt_iff₀ g.mesh_pos).mp (show R / g.mesh < (m : ℝ) - 1 by linarith)
    linarith [mul_comm ((m : ℝ) - 1) g.mesh]
  refine ((Set.finite_Icc (-m) m).prod (Set.finite_Icc (-m) m)).subset ?_
  rintro c ⟨z, hzc, hzK⟩
  have hdist : ‖z - g.origin‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hR hzK
  have hre := abs_le.mp ((Complex.abs_re_le_norm _).trans hdist)
  have him := abs_le.mp ((Complex.abs_im_le_norm _).trans hdist)
  rw [Complex.sub_re] at hre
  rw [Complex.sub_im] at him
  obtain ⟨⟨h₀, h₁⟩, ⟨h₂, h₃⟩⟩ := mem_cell_iff.mp hzc
  have bound (k : ℤ) (x a : ℝ) (hl : a + g.mesh * (k : ℝ) ≤ x)
      (hu : x ≤ a + g.mesh * ((k : ℝ) + 1)) (hx : -R ≤ x - a ∧ x - a ≤ R) :
      k ∈ Icc (-m) m := by
    have hlo : -(m : ℝ) ≤ k :=
      (mul_le_mul_iff_of_pos_left g.mesh_pos).mp (by nlinarith [hx.1])
    have hup : (k : ℝ) ≤ m :=
      (mul_le_mul_iff_of_pos_left g.mesh_pos).mp (by nlinarith [hx.2, g.mesh_pos])
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hup⟩
  exact ⟨bound c.1 _ _ h₀ h₁ hre, bound c.2 _ _ h₂ h₃ him⟩

private theorem dist_le_two_mesh_of_mem_cell {g : SquareGrid} {c : Point} {z w : ℂ}
    (hz : z ∈ g.cell c) (hw : w ∈ g.cell c) : dist z w ≤ 2 * g.mesh := by
  obtain ⟨⟨h₀, h₁⟩, ⟨h₂, h₃⟩⟩ := mem_cell_iff.mp hz
  obtain ⟨⟨h₄, h₅⟩, ⟨h₆, h₇⟩⟩ := mem_cell_iff.mp hw
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im]
  have hx : |z.re - w.re| ≤ g.mesh := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hy : |z.im - w.im| ≤ g.mesh := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  linarith

/-- Mark exactly the cells meeting a compact set. Their union covers the set and
each exposed side is disjoint from the set and lies within three mesh lengths of it. -/
theorem exists_cover (g : SquareGrid) {K : Set ℂ} (hK : IsCompact K) :
    ∃ cells : Finset Point,
      (∀ c, c ∈ cells ↔ (g.cell c ∩ K).Nonempty) ∧
      K ⊆ (⋃ c ∈ cells, g.cell c) ∧
      ∀ e ∈ gridBoundaryEdges cells, g.sideSupport e ⊆ Metric.thickening (3 * g.mesh) K \ K := by
  let hfin := g.finite_cells hK
  let cells := hfin.toFinset
  have hmark (c : Point) : c ∈ cells ↔ (g.cell c ∩ K).Nonempty := hfin.mem_toFinset
  refine ⟨cells, hmark, ?_, ?_⟩
  · intro z hz
    obtain ⟨c, hc⟩ := g.mem_some_cell z
    exact mem_iUnion.mpr ⟨c, mem_iUnion.mpr ⟨(hmark c).mpr ⟨z, hc, hz⟩, hc⟩⟩
  · intro e he z hz
    obtain ⟨c, hc, i, rfl⟩ := exists_cellSide_of_mem_gridBoundaryEdges he
    have hother : cellAcross c i ∉ cells :=
      ((cellSide_mem_gridBoundaryEdges_iff cells c i).mp he).elim And.right
        (fun h => (h.1 hc).elim)
    have hzc := g.sideSupport_cellSide_subset c i hz
    obtain ⟨w, hwc, hwK⟩ := (hmark c).mp hc
    refine ⟨Metric.mem_thickening_iff.mpr ⟨w, hwK,
      (dist_le_two_mesh_of_mem_cell hzc hwc).trans_lt (by linarith [g.mesh_pos])⟩, ?_⟩
    intro hzK
    rw [← cellSide_cellAcross c i] at hz
    exact hother ((hmark _).mpr ⟨z, g.sideSupport_cellSide_subset _ _ hz, hzK⟩)

end SquareGrid
end Cslib.Orthogonal
