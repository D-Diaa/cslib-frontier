/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

import CslibFrontier.Foundations.Geometry.Polygonal.CircleConnector
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.EdgeTransport
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.Star
import CslibFrontier.Foundations.Geometry.StripCrossing
import Mathlib.Analysis.Convex.PathConnected

/-!
Automatic two-fan geometry on actual finite circle points, including arbitrary degrees and
empty blocks. These clients choose no centers, affine separator or connector order. They
test all real spoke parameters. They do not assert general graph restoration.
-/

namespace CslibFrontierTests.PolygonalSplitFans

open Cslib Cslib.Polygonal Cslib.Complexity Cslib.Complexity.Graph

private theorem one_mem_unit_circle : (1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by
  norm_num [Metric.mem_sphere, dist_eq_norm]

private theorem I_mem_unit_circle : Complex.I ∈ Metric.sphere (0 : ℂ) 1 := by
  norm_num [Metric.mem_sphere, dist_eq_norm]

private theorem neg_mem_unit_circle {w : ℂ} (hw : w ∈ Metric.sphere (0 : ℂ) 1) :
    -w ∈ Metric.sphere (0 : ℂ) 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right, norm_neg] using hw

-- The two diameters meet at zero, and arbitrary paths with these endpoints also meet.
example :
    ∀ (p : Path (-1 : ℂ) 1) (q : Path (-Complex.I) Complex.I),
      Set.range p ⊆ Metric.closedBall 0 1 → Set.range q ⊆ Metric.closedBall 0 1 →
      ∃ s t : unitInterval, p s = q t := by
  have hab : (-1 : ℂ) ≠ 1 := by norm_num [Complex.ext_iff]
  have hcd : -Complex.I ≠ Complex.I := by norm_num [Complex.ext_iff]
  have hac : (-1 : ℂ) ≠ -Complex.I := by norm_num [Complex.ext_iff]
  have hcb : -Complex.I ≠ 1 := by norm_num [Complex.ext_iff]
  have had : (-1 : ℂ) ≠ Complex.I := by norm_num [Complex.ext_iff]
  have hdb : Complex.I ≠ 1 := by norm_num [Complex.ext_iff]
  have ha := neg_mem_unit_circle one_mem_unit_circle
  have hc := neg_mem_unit_circle I_mem_unit_circle
  have hmid (w : ℂ) : (0 : ℂ) ∈ openSegment ℝ (-w) w := by
    simpa only [midpoint_neg_self] using midpoint_mem_openSegment (𝕜 := ℝ) (-w) w
  have halt := (circle_chord_inter_iff_alternates ha one_mem_unit_circle hc I_mem_unit_circle
    hab hcd hac hcb had hdb).mp ⟨0, hmid 1, hmid Complex.I⟩
  exact exists_eq_of_paths_in_closedBall_of_alternates ha one_mem_unit_circle hc I_mem_unit_circle
    hab hcd hac hcb had hdb halt

-- A single radial segment leaves one boundary gap, so any two free points can join.
example {a b : ℂ} (ha : a ∈ Metric.sphere (0 : ℂ) 1 \ ({1} : Set ℂ))
    (hb : b ∈ Metric.sphere (0 : ℂ) 1 \ ({1} : Set ℂ)) :
    JoinedIn (Metric.closedBall (0 : ℂ) 1 \ segment ℝ 0 1) a b := by
  let x : Unit → ℂ := fun _ => 1
  let p : ∀ i, Path (0 : ℂ) (x i) := fun _ => Path.segment 0 1
  have hp : ∀ i (t : unitInterval), t ≠ 1 → p i t ∈ Metric.ball (0 : ℂ) 1 := by
    intro i t ht
    change Path.segment (0 : ℂ) 1 t ∈ Metric.ball 0 1
    rw [Path.segment_apply, AffineMap.lineMap_apply_module, smul_zero, zero_add,
      Complex.real_smul, mul_one, Metric.mem_ball, dist_zero_right, Complex.norm_real,
      Real.norm_of_nonneg t.property.1]
    exact t.property.2.lt_of_ne (fun he => ht (Subtype.ext he))
  have hcontact : Set.range x = ({1} : Set ℂ) := by simp [x]
  have hstar : insert (0 : ℂ) (⋃ i, Set.range (p i)) = segment ℝ 0 1 := by
    simp [p, Path.range_segment, Set.iUnion_const, left_mem_segment]
  have h := joinedIn_closedBall_sdiff_star_iff zero_lt_one p (fun _ => one_mem_unit_circle)
    hp (hcontact.symm ▸ ha) (hcontact.symm ▸ hb)
  rw [← hstar]
  apply h.mpr
  by_cases hs : sbtw ((a - 0).arg : Real.Angle) ((1 : ℂ) - 0).arg ((b - 0).arg : Real.Angle)
  · exact Or.inr (fun _ => hs.not_sbtw)
  · exact Or.inl (fun _ => hs)

-- Opposite sides of the inscribed square have no interior contact.
example :
    ¬Xor (sbtw ((1 : ℂ).arg : Real.Angle) ((-1 : ℂ).arg : Real.Angle)
        (Complex.I.arg : Real.Angle))
      (sbtw ((1 : ℂ).arg : Real.Angle) ((-Complex.I).arg : Real.Angle)
        (Complex.I.arg : Real.Angle)) := by
  have h := circle_chord_inter_iff_alternates one_mem_unit_circle I_mem_unit_circle
    (neg_mem_unit_circle one_mem_unit_circle) (neg_mem_unit_circle I_mem_unit_circle)
    (by norm_num [Complex.ext_iff]) (by norm_num [Complex.ext_iff])
    (by norm_num [Complex.ext_iff]) (by norm_num [Complex.ext_iff])
    (by norm_num [Complex.ext_iff]) (by norm_num [Complex.ext_iff])
  simp only [sub_zero] at h
  apply mt h.mpr
  rintro ⟨w, hw₁, hw₂⟩
  rw [openSegment_eq_image_lineMap] at hw₁ hw₂
  obtain ⟨s, _, hs⟩ := hw₁
  obtain ⟨t, _, ht⟩ := hw₂
  have he := congrArg (fun z : ℂ => z.re + z.im) (hs.trans ht.symm)
  norm_num [AffineMap.lineMap_apply_module'] at he

private noncomputable def angle (n : ℕ) (i : Fin n) : ℝ :=
  ((i.val : ℝ) + 1) * Real.pi / (n + 1)

private theorem angle_pos {n : ℕ} (i : Fin n) : 0 < angle n i := by
  unfold angle
  positivity

private theorem angle_lt_pi {n : ℕ} (i : Fin n) : angle n i < Real.pi := by
  have hi : (i.val : ℝ) < n := by exact_mod_cast i.isLt
  rw [angle, div_lt_iff₀ (by positivity)]
  nlinarith [Real.pi_pos]

private noncomputable def upper (n : ℕ) (i : Fin n) : ℂ := circlePoint 0 1 (angle n i)

private noncomputable def lower (n : ℕ) (i : Fin n) : ℂ := circlePoint 0 1 (-angle n i)

private theorem upper_im {n : ℕ} (i : Fin n) : 0 < (upper n i).im := by
  rw [upper, circlePoint, zero_add, Complex.ofReal_one, one_mul]
  simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, Complex.I_re, mul_one, mul_zero, zero_add, add_zero] using
    Real.sin_pos_of_pos_of_lt_pi (angle_pos i) (angle_lt_pi i)

private theorem lower_im {n : ℕ} (i : Fin n) : (lower n i).im < 0 := by
  rw [lower, circlePoint, zero_add, Complex.ofReal_one, one_mul]
  simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, Complex.I_re, mul_one, mul_zero, zero_add, add_zero, Real.sin_neg] using
    neg_lt_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (angle_pos i) (angle_lt_pi i))

private noncomputable def upperPorts (n : ℕ) : Finset ℂ := Finset.univ.image (upper n)

private noncomputable def lowerPorts (n : ℕ) : Finset ℂ := Finset.univ.image (lower n)

-- There is no degree bound; n or m may be zero, and the full real segment is tested.
private theorem automatic_fans (n m : ℕ) :
    ∃ a ∈ Metric.ball (0 : ℂ) 1, ∃ b ∈ Metric.ball (0 : ℂ) 1,
      ∀ (i : Fin n) (j : Fin m) (s t : ℝ), s ∈ Set.Icc 0 1 → t ∈ Set.Icc 0 1 →
        AffineMap.lineMap a (upper n i) s ≠ AffineMap.lineMap b (lower m j) t := by
  classical
  have hA (x : ℂ) (hx : x ∈ upperPorts n) : x ∈ Metric.sphere (0 : ℂ) 1 ∧
      turnArg x ∈ Set.Ioo 0 (0 + 2 * Real.pi) ∧
      ((x - 0).arg : Real.Angle) = (turnArg x : Real.Angle) := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    refine ⟨circlePoint_mem_sphere 0 (by norm_num) _, ?_, ?_⟩
    · simpa only [zero_add] using turnArg_mem (upper_im i).ne'
    · simp only [sub_zero, turnArg_coe_angle]
  have hB (x : ℂ) (hx : x ∈ lowerPorts m) : x ∈ Metric.sphere (0 : ℂ) 1 ∧
      turnArg x ∈ Set.Ioo 0 (0 + 2 * Real.pi) ∧
      ((x - 0).arg : Real.Angle) = (turnArg x : Real.Angle) := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    refine ⟨circlePoint_mem_sphere 0 (by norm_num) _, ?_, ?_⟩
    · simpa only [zero_add] using turnArg_mem (lower_im i).ne
    · simp only [sub_zero, turnArg_coe_angle]
  have hAB : ∀ x ∈ upperPorts n, ∀ y ∈ lowerPorts m, turnArg x < turnArg y := by
    intro x hx y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact (turnArg_lt_iff (upper_im i).ne' (lower_im j).ne).mpr
      (Or.inl ⟨upper_im i, lower_im j⟩)
  obtain ⟨a, ha, b, hb, f, hsep, hpa, hpb, _, _⟩ :=
    exists_split_fans_of_finite_blocks (by norm_num) (upperPorts n) (lowerPorts m)
      turnArg 0 hA hB hAB
  refine ⟨a, ha, b, hb, fun i j s t hs ht => split_spokes_ne f hsep
    (hpa _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
    (hpb _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)) hs ht⟩

example : ∃ a ∈ Metric.ball (0 : ℂ) 1, ∃ b ∈ Metric.ball (0 : ℂ) 1,
    ∀ (i : Fin 9) (j : Fin 7) (s t : ℝ), s ∈ Set.Icc 0 1 → t ∈ Set.Icc 0 1 →
      AffineMap.lineMap a (upper 9 i) s ≠ AffineMap.lineMap b (lower 7 j) t :=
  automatic_fans 9 7

example : ∃ a ∈ Metric.ball (0 : ℂ) 1, ∃ b ∈ Metric.ball (0 : ℂ) 1,
    ∀ (i : Fin 0) (j : Fin 6) (s t : ℝ), s ∈ Set.Icc 0 1 → t ∈ Set.Icc 0 1 →
      AffineMap.lineMap a (upper 0 i) s ≠ AffineMap.lineMap b (lower 6 j) t :=
  automatic_fans 0 6

example : ∃ a ∈ Metric.ball (0 : ℂ) 1, ∃ b ∈ Metric.ball (0 : ℂ) 1,
    ∀ (i : Fin 0) (j : Fin 0) (s t : ℝ), s ∈ Set.Icc 0 1 → t ∈ Set.Icc 0 1 →
      AffineMap.lineMap a (upper 0 i) s ≠ AffineMap.lineMap b (lower 0 j) t :=
  automatic_fans 0 0

-- Moving an actual selected edge of a high-degree star last retains its embedding.
example : ∃ H u v,
    ∃ e : Fin (RotationSystem.starGraph 9).edges.length ≃
        Fin (RotationSystem.lastEdgeGraph H u v).edges.length,
      ∃ D : PolygonalDrawing (RotationSystem.lastEdgeGraph H u v),
        D.IsEmbedding ∧ H.edges = (RotationSystem.starGraph 9).edges.eraseIdx 3 ∧
          (e ⟨4, by decide⟩).val = 3 := by
  obtain ⟨H, u, v, e, hV, hedges, _, hv, hindex, _⟩ :=
    exists_lastEdge_reindex (RotationSystem.starGraph 9) ⟨3, by decide⟩
  refine ⟨H, u, v, e, (PolygonalDrawing.star 9).edgeTransport e hv, ?_, hedges,
    hindex ⟨4, by decide⟩ (by decide)⟩
  exact (PolygonalDrawing.star_isEmbedding 9).edgeTransport e hv (fun w => by
    change w ∈ (RotationSystem.starGraph 9).vertices ↔ w ∈ H.vertices
    rw [hV])

end CslibFrontierTests.PolygonalSplitFans
