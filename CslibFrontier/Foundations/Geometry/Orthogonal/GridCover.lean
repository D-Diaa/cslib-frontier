/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Orthogonal.GridBoundary
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Between
public import Mathlib.Topology.MetricSpace.Thickening
import CslibFrontier.Foundations.Geometry.Orthogonal.Macrocell
import CslibFrontier.Foundations.Geometry.Orthogonal.Polygonal
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Algebra.Affine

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

private noncomputable def normalizedCoordinates (g : SquareGrid) (z : ℂ) : ℝ × ℝ :=
  (2 * ((z.re - g.origin.re) / g.mesh), 2 * ((z.im - g.origin.im) / g.mesh))

/-- The closed cell indexed by its lower-left vertex. Apply the inverse grid
coordinates to the existing lattice square of side two. -/
noncomputable def cell (g : SquareGrid) (c : Point) : Set ℂ :=
  g.normalizedCoordinates ⁻¹' closedCell 1 c

/-- The open cell indexed by its lower-left vertex. -/
noncomputable def openCell (g : SquareGrid) (c : Point) : Set ℂ :=
  g.normalizedCoordinates ⁻¹' Cslib.Orthogonal.openCell 1 c

/-- Only the corresponding closed cell contains a point in an open cell. -/
theorem cell_eq_of_mem_openCell_of_mem_cell {g : SquareGrid} {c d : Point} {z : ℂ}
    (hc : z ∈ g.openCell c) (hd : z ∈ g.cell d) : c = d :=
  cell_eq_of_mem_open_closed zero_lt_one hc hd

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
  simp only [cell, mem_preimage, normalizedCoordinates, closedCell, mem_ofPred_eq, mul_one]
  rw [← and_assoc, axis c.1 z.re g.origin.re, axis c.2 z.im g.origin.im]

private theorem mem_openCell_iff_normalized {g : SquareGrid} {c : Point} {z : ℂ} :
    z ∈ g.openCell c ↔
      ((c.1 : ℝ) < (z.re - g.origin.re) / g.mesh ∧
        (z.re - g.origin.re) / g.mesh < (c.1 : ℝ) + 1) ∧
      ((c.2 : ℝ) < (z.im - g.origin.im) / g.mesh ∧
        (z.im - g.origin.im) / g.mesh < (c.2 : ℝ) + 1) := by
  simp only [openCell, mem_preimage, normalizedCoordinates, Cslib.Orthogonal.openCell,
    mem_ofPred_eq, mul_one, Int.cast_mul, Int.cast_ofNat, Int.cast_add, Int.cast_one,
    mul_lt_mul_iff_right₀ two_pos, and_assoc]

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

/-- The geometric union of the exposed grid sides. -/
@[expose] noncomputable def boundarySupport (g : SquareGrid) (cells : Finset Point) : Set ℂ :=
  ⋃ e ∈ gridBoundaryEdges cells, g.sideSupport e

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

/-- For a sufficiently fine grid, every cell meeting both a compact set and a
straight segment approaching it contains their unique contact, provided the compact
set locally continues along the same line beyond that contact. -/
theorem exists_mesh_bound_for_tail {K : Set ℂ} (hK : IsCompact K) {v a b : ℂ}
    (hbetween : Wbtw ℝ v a b)
    (hcontact : ∀ z ∈ _root_.segment ℝ v a, z ∈ K → z = a)
    {r : ℝ} (hr : 0 < r) (hlocal : K ∩ Metric.ball a r ⊆ _root_.segment ℝ a b) :
    ∃ δ > 0, ∀ (g : SquareGrid), g.mesh < δ → ∀ (c : Point),
      (g.cell c ∩ K).Nonempty → (g.cell c ∩ _root_.segment ℝ v a).Nonempty → a ∈ g.cell c := by
  let T := _root_.segment ℝ v a \ Metric.ball a (r / 2)
  have hs : IsCompact (_root_.segment ℝ v a) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  have hT : IsCompact T := hs.diff Metric.isOpen_ball
  have hdisj : Disjoint T K := by
    refine Set.disjoint_left.mpr fun z hz hzK => ?_
    exact hz.2 (hcontact z hz.1 hzK ▸ Metric.mem_ball_self (by linarith))
  obtain ⟨ε, hε, hsep⟩ := hdisj.exists_thickenings hT hK.isClosed
  refine ⟨min (ε / 3) (r / 6), lt_min (by linarith) (by linarith), ?_⟩
  rintro g hg c ⟨w, hwc, hwK⟩ ⟨z, hzc, hzT⟩
  have hzw := dist_le_two_mesh_of_mem_cell hzc hwc
  have hmeshε : g.mesh < ε / 3 := hg.trans_le (min_le_left _ _)
  have hmeshr : g.mesh < r / 6 := hg.trans_le (min_le_right _ _)
  have hz : z ∈ Metric.ball a (r / 2) := by
    by_contra hz
    exact Set.disjoint_left.mp hsep (Metric.self_subset_thickening hε T ⟨hzT, hz⟩)
      (Metric.mem_thickening_iff.mpr ⟨w, hwK, hzw.trans_lt (by linarith [g.mesh_pos])⟩)
  have hw : w ∈ Metric.ball a r := by
    have h := dist_triangle w z a
    rw [dist_comm w z] at h
    exact Metric.mem_ball.mpr (by linarith [Metric.mem_ball.mp hz])
  have hza := hbetween.trans_left_right (mem_segment_iff_wbtw.mp hzT)
  have haw := hza.symm.trans_left_right (mem_segment_iff_wbtw.mp (hlocal ⟨hwK, hw⟩)).symm
  exact (g.convex_cell c).segment_subset hzc hwc haw.symm.mem_segment

private theorem exists_notMem_real {A : Set ℝ} (hA : A.Countable) : ∃ x, x ∉ A := by
  by_contra! h
  exact not_countable_univ ((eq_univ_of_forall h) ▸ hA)

private theorem exists_openCell_of_avoids_lines (g : SquareGrid) (z : ℂ)
    (hx : ∀ k : ℤ, z.re ≠ g.origin.re + g.mesh * (k : ℝ))
    (hy : ∀ k : ℤ, z.im ≠ g.origin.im + g.mesh * (k : ℝ)) :
    ∃ c, z ∈ g.openCell c := by
  have axis (x a : ℝ) (h : ∀ k : ℤ, x ≠ a + g.mesh * (k : ℝ)) :
      (⌊(x - a) / g.mesh⌋ : ℤ) < (x - a) / g.mesh := by
    refine (Int.floor_le _).lt_of_ne fun he => h ⌊(x - a) / g.mesh⌋ ?_
    have he' := (eq_div_iff g.mesh_pos.ne').mp he
    rw [mul_comm] at he'
    linarith
  let x := (z.re - g.origin.re) / g.mesh
  let y := (z.im - g.origin.im) / g.mesh
  exact ⟨(⌊x⌋, ⌊y⌋), mem_openCell_iff_normalized.mpr
    ⟨⟨axis _ _ hx, Int.lt_floor_add_one x⟩, ⟨axis _ _ hy, Int.lt_floor_add_one y⟩⟩⟩

/-- At any positive mesh, translate the grid so every specified point is inside
an open cell and no grid vertex belongs to any specified segment. -/
theorem exists_translation_avoiding_contacts {ι κ : Type*} [Countable ι] [Countable κ]
    (h : ℝ) (hpos : 0 < h) (p : ι → ℂ) (a b : κ → ℂ) :
    ∃ g : SquareGrid, g.mesh = h ∧
      (∀ i, ∃ c, p i ∈ g.openCell c) ∧
      ∀ i c, g.point c ∉ _root_.segment ℝ (a i) (b i) := by
  let badPointX (s : ι × ℤ) := (p s.1).re - h * (s.2 : ℝ)
  let badLineX (s : κ × ℤ) := (a s.1).re - h * (s.2 : ℝ)
  obtain ⟨x, hx⟩ := exists_notMem_real
    ((countable_range badPointX).union (countable_range badLineX))
  let badPointY (s : ι × ℤ) := (p s.1).im - h * (s.2 : ℝ)
  let badLineY (s : κ × Point) :=
    (a s.1).im - h * (s.2.2 : ℝ) + ((b s.1).im - (a s.1).im) *
      ((x + h * (s.2.1 : ℝ) - (a s.1).re) / ((b s.1).re - (a s.1).re))
  obtain ⟨y, hy⟩ := exists_notMem_real
    ((countable_range badPointY).union (countable_range badLineY))
  let g : SquareGrid := ⟨⟨x, y⟩, h, hpos⟩
  refine ⟨g, rfl, ?_, ?_⟩
  · intro i
    apply exists_openCell_of_avoids_lines
    · intro k he
      apply hx (.inl ⟨(i, k), ?_⟩)
      change (p i).re = x + h * (k : ℝ) at he
      dsimp only [badPointX]
      linarith
    · intro k he
      apply hy (.inl ⟨(i, k), ?_⟩)
      change (p i).im = y + h * (k : ℝ) at he
      dsimp only [badPointY]
      linarith
  · intro i c hc
    obtain ⟨t, _, ht⟩ := (show g.point c ∈
      AffineMap.lineMap (a i) (b i) '' Icc (0 : ℝ) 1 by rwa [← segment_eq_image_lineMap])
    have hre := congrArg Complex.re ht
    have him := congrArg Complex.im ht
    simp only [point_re, AffineMap.lineMap_apply_module', Complex.add_re,
      Complex.smul_re, Complex.sub_re, smul_eq_mul] at hre
    simp only [point_im, AffineMap.lineMap_apply_module', Complex.add_im,
      Complex.smul_im, Complex.sub_im, smul_eq_mul] at him
    change t * ((b i).re - (a i).re) + (a i).re = x + h * (c.1 : ℝ) at hre
    change t * ((b i).im - (a i).im) + (a i).im = y + h * (c.2 : ℝ) at him
    by_cases he : (b i).re = (a i).re
    · apply hx (.inr ⟨(i, c.1), ?_⟩)
      simp only [he, sub_self, mul_zero, zero_add] at hre
      dsimp only [badLineX]
      linarith
    · apply hy (.inr ⟨(i, c), ?_⟩)
      have hparam : t =
          (x + h * (c.1 : ℝ) - (a i).re) / ((b i).re - (a i).re) :=
        (eq_div_iff (sub_ne_zero.mpr he)).mpr (by linarith)
      dsimp only [badLineY]
      rw [← hparam]
      linarith

end SquareGrid
end Cslib.Orthogonal
