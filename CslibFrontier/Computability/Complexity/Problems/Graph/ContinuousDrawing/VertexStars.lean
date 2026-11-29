/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.Rotation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.Topology.Homotopy.Contractible
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.ComplementTransport
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Certificate
import CslibFrontier.Foundations.Geometry.ArcComplement
import CslibFrontier.Foundations.Geometry.ComplementLogarithm
import CslibFrontier.Foundations.Geometry.Polygonal.AnnularPaths
import CslibFrontier.Foundations.Geometry.Polygonal.CircleGaps
import CslibFrontier.Foundations.Geometry.StripCrossing
import CslibFrontier.Foundations.Topology.FirstContact
import CslibFrontier.Foundations.Topology.PathConnected
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Subpath

/-!
# Contractible neighborhoods in continuous graph drawings

At each vertex, a small closed disk meets only the initial arcs of the
incident darts. Those arcs form a compact contractible subset of the drawing.
Their prefixes to a first contact with a surrounding circle still cover the
drawing near the vertex.
For a disk cut the corresponding subset consists of radial segments.
-/

public section

namespace Cslib.Complexity.Graph.ContinuousDrawing

open Cslib.Polygonal Metric RotationSystem Set

variable {G : Graph} {D : ContinuousDrawing G}

private noncomputable def endTime (side : Bool) (t : ℝ) : ℝ :=
  if side then 1 - t / 3 else t / 3

private theorem endTime_mem {t : ℝ} (ht : t ∈ Icc 0 1) (side : Bool) :
    endTime side t ∈ Icc 0 1 := by
  cases side <;> simp only [endTime, Bool.false_eq_true, ↓reduceIte] <;>
    constructor <;> linarith [ht.1, ht.2]

private theorem endTime_mem_interior (t : unitInterval) (ht : t ≠ 0) (side : Bool) :
    endTime side t ∈ Ioo 0 1 := by
  have hpos : 0 < (t : ℝ) := t.property.1.lt_of_ne (fun hz => ht (Subtype.ext hz.symm))
  cases side <;> simp only [endTime, Bool.false_eq_true, ↓reduceIte] <;>
    constructor <;> linarith [t.property.2]

private noncomputable def endArc {v : ℕ} (d : {d : G.Dart // d.vertex = v}) :
    Path (D.vertex v) ((D.route d.val.1).extend (endTime d.val.2 1)) :=
  Path.ofLine (f := fun t => (D.route d.val.1).extend (endTime d.val.2 t))
    ((D.route d.val.1).continuous_extend.comp
      (by unfold endTime; split <;> fun_prop)).continuousOn
    (by
      have he := congrArg D.vertex d.property
      obtain ⟨⟨e, side⟩, hd⟩ := d
      cases side
      · change (D.route e).extend (0 / 3) = D.vertex v
        rw [zero_div, Path.extend_zero]
        exact he
      · change (D.route e).extend (1 - 0 / 3) = D.vertex v
        rw [zero_div, sub_zero, Path.extend_one]
        exact he)
    rfl

private theorem endArc_injective (h : D.IsEmbedding) {v : ℕ} (hv : v ∈ G.vertices)
    (d : {d : G.Dart // d.vertex = v}) : Function.Injective (endArc (D := D) d) := by
  intro t u he
  by_cases ht : t = 0
  · subst t
    by_cases hu : u = 0
    · exact hu.symm
    · exact (h.vertex_contacts d.val.1 _ (endTime_mem_interior u hu _) v hv
        (he.symm.trans (endArc (D := D) d).source)).elim
  by_cases hu : u = 0
  · subst u
    exact (h.vertex_contacts d.val.1 _ (endTime_mem_interior t ht _) v hv
      (he.trans (endArc (D := D) d).source)).elim
  have htime := h.simple d.val.1 (endTime_mem_interior t ht d.val.2)
    (endTime_mem_interior u hu d.val.2) he
  apply Subtype.ext
  unfold endTime at htime
  split at htime <;> linarith

private theorem endArc_meet (h : D.IsEmbedding) {v : ℕ}
    (d e : {d : G.Dart // d.vertex = v}) (hne : d ≠ e) (t u : unitInterval)
    (he : endArc (D := D) d t = endArc (D := D) e u) :
    endArc (D := D) d t = D.vertex v := by
  by_cases ht : t = 0
  · subst t
    exact (endArc d).source
  by_cases hu : u = 0
  · subst u
    exact he.trans (endArc e).source
  have hsame : d.val.1 = e.val.1 := by
    by_contra hne'
    exact h.edge_contacts _ _ hne' _ _ (endTime_mem_interior t ht _)
      (endTime_mem_interior u hu _) he
  have hside : d.val.2 ≠ e.val.2 :=
    fun h => hne (Subtype.ext (Prod.ext hsame h))
  have hp : (D.route d.val.1).extend (endTime d.val.2 t) =
      (D.route d.val.1).extend (endTime e.val.2 u) := by
    change (D.route d.val.1).extend (endTime d.val.2 t) =
      (D.route e.val.1).extend (endTime e.val.2 u) at he
    rwa [← hsame] at he
  have htime := h.simple _ (endTime_mem_interior t ht _) (endTime_mem_interior u hu _) hp
  have hclock {s r : Bool} {a b : ℝ} (ha : a ≤ 1) (hb : b ≤ 1)
      (heq : endTime s a = endTime r b) : s = r := by
    cases s <;> cases r
    · rfl
    · change a / 3 = 1 - b / 3 at heq
      linarith
    · change 1 - a / 3 = b / 3 at heq
      linarith
    · rfl
  exact (hside (hclock t.property.2 u.property.2 htime)).elim

private theorem endArc_avoids_center (h : D.IsEmbedding) {v : ℕ} (hv : v ∈ G.vertices)
    (d : {d : G.Dart // d.vertex = v}) {t : unitInterval} (ht : t ≠ 0) :
    endArc (D := D) d t ≠ D.vertex v :=
  fun he => ht (endArc_injective h hv d (he.trans (endArc d).source.symm))

private theorem endArc_mem_support {v : ℕ} (d : {d : G.Dart // d.vertex = v}) (t : unitInterval) :
    endArc (D := D) d t ∈ D.support :=
  Or.inr (mem_iUnion.mpr ⟨d.val.1, endTime d.val.2 t, endTime_mem t.property _, rfl⟩)

private theorem strictMono_prefix_time {t : unitInterval} (ht : (0 : ℝ) < t) :
    StrictMono (Icc.convexComb (0 : unitInterval) t) := by
  intro a b hab
  change (Icc.convexComb (0 : unitInterval) t a : ℝ) <
    (Icc.convexComb (0 : unitInterval) t b : ℝ)
  simpa only [Icc.coe_convexComb, show ((0 : unitInterval) : ℝ) = 0 from rfl, mul_zero, zero_add]
    using mul_lt_mul_of_pos_right (show (a : ℝ) < b from hab) ht

private theorem injective_triple {α : Type*} {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Function.Injective ![a, b, c] := by
  simp only [Matrix.vecCons, Fin.cons_injective_iff]
  simp [hab, hac, hbc, Function.Injective, eq_iff_true_of_subsingleton]

private theorem exists_stable_path_contact_order {z : ℂ} {x : Fin 3 → ℂ}
    (p : ∀ i, Path z (x i))
    (hnz : ∀ i (t : unitInterval), t ≠ 0 → p i t ≠ z)
    (hdisj : ∀ i j, i ≠ j → ∀ (s t : unitInterval), s ≠ 0 → t ≠ 0 → p i s ≠ p j t) :
    ∃ δ > (0 : ℝ), ∀ {r R : ℝ}, 0 < r → r < δ → 0 < R → R < δ →
      ∀ (s t : Fin 3 → unitInterval),
        (∀ i, dist (p i (s i)) z = r) →
        (∀ i (u : unitInterval), s i < u → r < dist (p i u) z) →
        (∀ i, dist (p i (t i)) z = R) →
        (∀ i (u : unitInterval), t i < u → R < dist (p i u) z) →
        (sbtw ((p 0 (s 0) - z).arg : Real.Angle) ((p 1 (s 1) - z).arg : Real.Angle)
          ((p 2 (s 2) - z).arg : Real.Angle) ↔
        sbtw ((p 0 (t 0) - z).arg : Real.Angle) ((p 1 (t 1) - z).arg : Real.Angle)
          ((p 2 (t 2) - z).arg : Real.Angle)) := by
  let A (i : Fin 3) := ((p i).map
    (continuous_id.sub (continuous_const (y := z)))).cast (sub_self z).symm rfl
  have hA (i : Fin 3) (t : unitInterval) : A i t = p i t - z := rfl
  have hne (i : Fin 3) (t : unitInterval) (ht : t ≠ 0) : A i t ≠ 0 := by
    rw [hA, sub_ne_zero]
    exact hnz i t ht
  have hAdisj (i j : Fin 3) (hij : i ≠ j) (s t : unitInterval) (hs : s ≠ 0) (ht : t ≠ 0) :
      A i s ≠ A j t := by
    rw [hA, hA]
    exact fun he => hdisj i j hij s t hs ht (sub_left_injective he)
  let q := min (min ‖A 0 1‖ ‖A 1 1‖) ‖A 2 1‖
  have hq : 0 < q := lt_min (lt_min (norm_pos_iff.mpr (hne 0 1 one_ne_zero))
    (norm_pos_iff.mpr (hne 1 1 one_ne_zero))) (norm_pos_iff.mpr (hne 2 1 one_ne_zero))
  have hfar (i : Fin 3) : q / 2 < ‖A i 1‖ := by
    apply (half_lt_self hq).trans_le
    fin_cases i
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact min_le_right _ _
  obtain ⟨δ, _, hδ, _, hstable⟩ := exists_stable_sbtw_last_contacts A (half_pos hq)
    (fun i => (hfar i).trans_eq (congrArg norm (A i).target)) hne hAdisj
  refine ⟨δ, hδ, fun hr hsmall hR hsmall' s t hs hpostS ht hpostT => ?_⟩
  have hdist (i : Fin 3) (u : unitInterval) : ‖A i u‖ = dist (p i u) z := by
    rw [hA, dist_eq_norm]
  exact (hstable hr hsmall s (fun i => (hdist i _).trans (hs i))
    (fun i u hu => (hpostS i u hu).trans_eq (hdist i u).symm)).trans
    (hstable hR hsmall' t (fun i => (hdist i _).trans (ht i))
      (fun i u hu => (hpostT i u hu).trans_eq (hdist i u).symm)).symm

private theorem DiskCuts.exists_endArc_last_contact (cuts : D.DiskCuts) {v : ℕ}
    (hv : v ∈ G.vertices) (d : {d : G.Dart // d.vertex = v}) :
    ∃ t : unitInterval, endArc (D := D) d t = cuts.contact d.val ∧
      dist (endArc (D := D) d t) (D.vertex v) = cuts.radius v ∧
      (∀ u : unitInterval, t < u → cuts.radius v < dist (endArc (D := D) d u) (D.vertex v)) ∧
      (∀ u : unitInterval, t ≤ u →
        endArc (D := cuts.toContinuousDrawing) d u = endArc (D := D) d u) ∧
      ∀ u : unitInterval, u ≤ t →
        endArc (D := cuts.toContinuousDrawing) d u ∈ cuts.radialSegment d.val := by
  let t : unitInterval :=
    ⟨if d.val.2 then 3 * (1 - cuts.finish d.val.1) else 3 * cuts.start d.val.1,
      by split <;> linarith [(cuts.finish_mem d.val.1).2, (cuts.start_mem d.val.1).1],
      by split <;> linarith [(cuts.finish_mem d.val.1).1, (cuts.start_mem d.val.1).2]⟩
  have he : endArc (D := D) d t = cuts.contact d.val := by
    change (D.route d.val.1).extend (endTime d.val.2 t) = cuts.contact d.val
    rw [DiskCuts.contact]
    congr 1
    cases he : d.val.2 <;> simp only [endTime, t, he, Bool.false_eq_true, ↓reduceIte] <;> ring
  refine ⟨t, he, ?_, ?_, ?_, ?_⟩
  · rw [he]
    simpa only [d.property] using Metric.mem_sphere.mp (cuts.contact_mem_sphere d.val)
  · intro u hu
    have hlt : (t : ℝ) < (u : ℝ) := hu
    have hin : endTime d.val.2 u ∈ Ioo (cuts.start d.val.1) (cuts.finish d.val.1) := by
      cases he : d.val.2 <;> simp only [endTime, t, he, Bool.false_eq_true, ↓reduceIte] at hlt ⊢ <;>
        constructor <;> linarith [u.property.2, (cuts.start_mem d.val.1).2,
          (cuts.finish_mem d.val.1).1]
    exact lt_of_not_ge fun hle => cuts.outside d.val.1 _ hin v hv (mem_closedBall.mpr hle)
  · intro u hu
    have hle : (t : ℝ) ≤ (u : ℝ) := hu
    apply cuts.toContinuousDrawing_extend_eq_of_mem_trimmed
    cases hs : d.val.2 <;> simp only [endTime, t, hs, Bool.false_eq_true, ↓reduceIte] at hle ⊢ <;>
      constructor <;> linarith [u.property.2, (cuts.start_mem d.val.1).2,
        (cuts.finish_mem d.val.1).1]
  · intro u hu
    have hle : (u : ℝ) ≤ (t : ℝ) := hu
    apply cuts.toContinuousDrawing_extend_mem_radialSegment
    cases hs : d.val.2 <;> simp only [endTime, t, hs, Bool.false_eq_true, ↓reduceIte] at hle ⊢ <;>
      constructor <;> linarith [u.property.1]

/-- At a declared vertex, the order of any three distinct outgoing contacts is
independent of the disk cuts once the radius at that vertex is sufficiently small. -/
theorem IsEmbedding.exists_stable_disk_contact_order (h : D.IsEmbedding)
    {a b c : G.Dart} (ha : a.vertex ∈ G.vertices)
    (hab : a.vertex = b.vertex) (hac : a.vertex = c.vertex)
    (hnab : a ≠ b) (hnac : a ≠ c) (hnbc : b ≠ c) :
    ∃ δ > (0 : ℝ), ∀ (P Q : D.DiskCuts), P.radius a.vertex < δ → Q.radius a.vertex < δ →
      (sbtw ((P.contact a - D.vertex a.vertex).arg : Real.Angle)
          ((P.contact b - D.vertex a.vertex).arg : Real.Angle)
          ((P.contact c - D.vertex a.vertex).arg : Real.Angle) ↔
        sbtw ((Q.contact a - D.vertex a.vertex).arg : Real.Angle)
          ((Q.contact b - D.vertex a.vertex).arg : Real.Angle)
          ((Q.contact c - D.vertex a.vertex).arg : Real.Angle)) := by
  let d : Fin 3 → {x : G.Dart // x.vertex = a.vertex} := ![⟨a, rfl⟩, ⟨b, hab.symm⟩, ⟨c, hac.symm⟩]
  have hd : Function.Injective d := injective_triple (fun he => hnab (congrArg Subtype.val he))
    (fun he => hnac (congrArg Subtype.val he)) (fun he => hnbc (congrArg Subtype.val he))
  obtain ⟨δ, hδ, hstable⟩ := exists_stable_path_contact_order
    (fun i => endArc (D := D) (d i)) (fun i _ => endArc_avoids_center h ha (d i))
    (fun i j hij s t hs _ he => endArc_avoids_center h ha (d i) hs
      (endArc_meet h (d i) (d j) (hd.ne hij) s t he))
  have hdata (P : D.DiskCuts) (i : Fin 3) := P.exists_endArc_last_contact ha (d i)
  choose time hpoint hnorm hpost _ _ using hdata
  refine ⟨δ, hδ, fun P Q hp hq => ?_⟩
  have he := hstable (P.radius_pos _ ha) hp (Q.radius_pos _ ha) hq
    (time P) (time Q) (hnorm P) (hpost P) (hnorm Q) (hpost Q)
  have hda : (d 0).val = a := rfl
  have hdb : (d 1).val = b := rfl
  have hdc : (d 2).val = c := rfl
  simpa only [hpoint, hda, hdb, hdc] using he

/-- A path from an embedded vertex into the complement has a stable angular
position relative to any two distinct outgoing darts at sufficiently small
last-contact circles. -/
theorem IsEmbedding.exists_stable_access_contact_order (h : D.IsEmbedding)
    {a b : G.Dart} (ha : a.vertex ∈ G.vertices) (hab : a.vertex = b.vertex) (hne : a ≠ b)
    {x : ℂ} (p : Path (D.vertex a.vertex) x)
    (hp : ∀ t : unitInterval, t ≠ 0 → p t ∉ D.support) :
    ∃ δ > (0 : ℝ), ∀ (P Q : D.DiskCuts), P.radius a.vertex < δ → Q.radius a.vertex < δ →
      ∀ s t : unitInterval,
        p s ∈ sphere (D.vertex a.vertex) (P.radius a.vertex) →
        (∀ u : unitInterval, s < u → P.radius a.vertex < dist (p u) (D.vertex a.vertex)) →
        p t ∈ sphere (D.vertex a.vertex) (Q.radius a.vertex) →
        (∀ u : unitInterval, t < u → Q.radius a.vertex < dist (p u) (D.vertex a.vertex)) →
        (sbtw (P.direction a) ((p s - D.vertex a.vertex).arg : Real.Angle) (P.direction b) ↔
          sbtw (Q.direction a) ((p t - D.vertex a.vertex).arg : Real.Angle) (Q.direction b)) := by
  let v := a.vertex
  let da : {d : G.Dart // d.vertex = v} := ⟨a, rfl⟩
  let db : {d : G.Dart // d.vertex = v} := ⟨b, hab.symm⟩
  let xEnd : Fin 3 → ℂ := Fin.cases ((D.route a.1).extend (endTime a.2 1))
    (Fin.cases x (fun _ => (D.route b.1).extend (endTime b.2 1)))
  let q : ∀ i : Fin 3, Path (D.vertex v) (xEnd i) :=
    Fin.cases (endArc (D := D) da) (Fin.cases p (fun _ => endArc (D := D) db))
  have hvertex : D.vertex v ∈ D.support := Or.inl ⟨v, ha, rfl⟩
  have hneq (i : Fin 3) (t : unitInterval) (ht : t ≠ 0) : q i t ≠ D.vertex v := by
    fin_cases i
    · exact endArc_avoids_center h ha da ht
    · exact fun he => hp t ht (he.symm ▸ hvertex)
    · exact endArc_avoids_center h ha db ht
  have hdisj (i j : Fin 3) (hij : i ≠ j) (s t : unitInterval) (hs : s ≠ 0) (ht : t ≠ 0)
      (he : q i s = q j t) : False := by
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · exact hp t ht (he ▸ endArc_mem_support da s)
    · exact endArc_avoids_center h ha da hs
        (endArc_meet h da db (fun h => hne (congrArg Subtype.val h)) s t he)
    · exact hp s hs (he.symm ▸ endArc_mem_support da t)
    · exact hij rfl
    · exact hp s hs (he.symm ▸ endArc_mem_support db t)
    · exact endArc_avoids_center h ha db hs
        (endArc_meet h db da (fun h => hne (congrArg Subtype.val h.symm)) s t he)
    · exact hp t ht (he ▸ endArc_mem_support db s)
    · exact hij rfl
  obtain ⟨δ, hδ, hstable⟩ := exists_stable_path_contact_order q hneq hdisj
  have hdata (C : D.DiskCuts) (u : unitInterval) (hu : p u ∈ sphere (D.vertex v) (C.radius v))
      (hpost : ∀ w : unitInterval, u < w → C.radius v < dist (p w) (D.vertex v)) :
      ∃ k : Fin 3 → unitInterval,
        (∀ i, dist (q i (k i)) (D.vertex v) = C.radius v) ∧
        (∀ i w, k i < w → C.radius v < dist (q i w) (D.vertex v)) ∧
        q 0 (k 0) = C.contact a ∧ q 1 (k 1) = p u ∧ q 2 (k 2) = C.contact b := by
    obtain ⟨sa, heA, hdA, hA, _, _⟩ := C.exists_endArc_last_contact ha da
    obtain ⟨sb, heB, hdB, hB, _, _⟩ := C.exists_endArc_last_contact ha db
    let k : Fin 3 → unitInterval := ![sa, u, sb]
    refine ⟨k, ?_, ?_, heA, rfl, heB⟩
    · intro i
      fin_cases i
      · exact hdA
      · exact mem_sphere.mp hu
      · exact hdB
    · intro i
      fin_cases i
      · exact hA
      · exact hpost
      · exact hB
  refine ⟨δ, hδ, fun P Q hP hQ s t hs hpostS ht hpostT => ?_⟩
  obtain ⟨j, hj, hjpost, hja, hjp, hjb⟩ := hdata P s hs hpostS
  obtain ⟨k, hk, hkpost, hka, hkp, hkb⟩ := hdata Q t ht hpostT
  have he := hstable (P.radius_pos _ ha) hP (Q.radius_pos _ ha) hQ j k hj hjpost hk hkpost
  simpa only [hja, hjp, hjb, hka, hkp, hkb, DiskCuts.direction, ← hab, v] using he

private theorem radius_lt_of_closedBall_subset_ball {z : ℂ} {r ε : ℝ} (hε : 0 ≤ ε)
    (h : closedBall z r ⊆ ball z ε) : r < ε := by
  by_contra! hn
  have hz : dist (z + (ε : ℂ)) z = ε := by
    rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hε]
  exact (mem_ball.mp (h (mem_closedBall.mpr (hz.trans_le hn)))).ne hz

private theorem exists_pos_le_finite_family {ι : Type*} [Finite ι] (radius : ι → ℝ)
    (hpos : ∀ i, 0 < radius i) : ∃ ε > (0 : ℝ), ∀ i, ε ≤ radius i := by
  let S : Set ℝ := insert 1 (range radius)
  have hS : S.Finite := (finite_range radius).insert 1
  obtain ⟨ε, hε, hle⟩ := hS.isCompact.exists_isLeast ⟨1, mem_insert _ _⟩
  refine ⟨ε, ?_, fun i => hle (mem_insert_of_mem _ (mem_range_self i))⟩
  rcases hε with he | ⟨i, rfl⟩
  · rw [he]
    exact zero_lt_one
  · exact hpos i

/-- The rotation read from the last contacts of an embedded drawing is fixed for
all sufficiently small choices of vertex disks. Such cuts exist, and their
common rotation has numerical genus zero. -/
theorem IsEmbedding.exists_stable_diskCuts_rotation (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) :
    ∃ (ε : ℝ) (r : RotationSystem G), 0 < ε ∧ r.NumericalGenusZero ∧
      (∃ P : D.DiskCuts, ∀ v ∈ G.vertices, P.radius v < ε) ∧
      ∀ Q : D.DiskCuts, (∀ v ∈ G.vertices, Q.radius v < ε) → Q.ClockwiseOrder r := by
  let T := {p : G.Dart × G.Dart × G.Dart //
    p.1.vertex = p.2.1.vertex ∧ p.1.vertex = p.2.2.vertex ∧
      p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2}
  have htriple (t : T) := h.exists_stable_disk_contact_order (vertex_mem hG t.val.1)
    t.property.1 t.property.2.1 t.property.2.2.1 t.property.2.2.2.1 t.property.2.2.2.2
  choose radius hpos hstable using htriple
  obtain ⟨ε, hε₀, hle⟩ := exists_pos_le_finite_family radius hpos
  let U (v : ℕ) := ball (D.vertex v) ε
  obtain ⟨P, hP, _, _⟩ := h.exists_diskCuts_within_vertex_neighborhoods hG U
    (fun _ => isOpen_ball) (fun v _ => mem_ball_self hε₀)
  have hsmall (v : ℕ) (hv : v ∈ G.vertices) : P.radius v < ε :=
    radius_lt_of_closedBall_subset_ball hε₀.le (hP v hv)
  obtain ⟨r, hr, hPr⟩ := P.exists_rotation h hG
  refine ⟨ε, r, hε₀, hr, ⟨P, hsmall⟩, fun Q hQ a b c hab hbc hneab hnebc hneac => ?_⟩
  let t : T := ⟨(c, b, a), hbc.symm, (hab.trans hbc).symm, hnebc.symm,
    hneac.symm, hneab.symm⟩
  have hδ : ε ≤ radius t := hle t
  have hv := vertex_mem hG c
  have horder := hstable t P Q ((hsmall _ hv).trans_le hδ) ((hQ _ hv).trans_le hδ)
  have heq : sbtw (P.direction c) (P.direction b) (P.direction a) ↔
      sbtw (Q.direction c) (Q.direction b) (Q.direction a) := by
    simpa only [DiskCuts.direction, hab, hbc] using horder
  exact heq.symm.trans (hPr a b c hab hbc hneab hnebc hneac)

private theorem extend_mem_iUnion_endArc_ranges {v : ℕ} {e : Fin G.edges.length} {t : ℝ}
    (ht : t ∈ Icc 0 1)
    (hnear : (G.edgeEndpoint e false = v ∧ t ≤ 1 / 3) ∨
      (G.edgeEndpoint e true = v ∧ 2 / 3 ≤ t)) :
    (D.route e).extend t ∈ ⋃ d : {d : G.Dart // d.vertex = v}, range (endArc (D := D) d) := by
  rcases hnear with ⟨he, htime⟩ | ⟨he, htime⟩
  · let d : {d : G.Dart // d.vertex = v} := ⟨(e, false), he⟩
    let u : unitInterval := ⟨3 * t, by constructor <;> linarith [ht.1]⟩
    refine mem_iUnion.mpr ⟨d, u, ?_⟩
    change (D.route e).extend (3 * t / 3) = _
    congr 1
    ring
  · let d : {d : G.Dart // d.vertex = v} := ⟨(e, true), he⟩
    let u : unitInterval := ⟨3 * (1 - t), by constructor <;> linarith [ht.2]⟩
    refine mem_iUnion.mpr ⟨d, u, ?_⟩
    change (D.route e).extend (1 - 3 * (1 - t) / 3) = _
    congr 1
    ring

private theorem IsEmbedding.exists_vertex_disks_with_endArcs (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {K : Set ℂ} (hK : IsClosed K) (hKvertex : ∀ v ∈ G.vertices, D.vertex v ∉ K) :
    ∃ radius : ℕ → ℝ, (∀ v ∈ G.vertices, 0 < radius v) ∧
      (∀ v ∈ G.vertices, ∀ w ∈ G.vertices, v ≠ w →
        Disjoint (closedBall (D.vertex v) (radius v)) (closedBall (D.vertex w) (radius w))) ∧
      (∀ v ∈ G.vertices, Disjoint (closedBall (D.vertex v) (radius v)) K) ∧
      ∀ v ∈ G.vertices,
        (∀ d : {d : G.Dart // d.vertex = v},
          radius v < dist (endArc (D := D) d 1) (D.vertex v)) ∧
        D.support ∩ closedBall (D.vertex v) (radius v) ⊆
          insert (D.vertex v) (⋃ d : {d : G.Dart // d.vertex = v}, range (endArc (D := D) d)) := by
  obtain ⟨radius, hpos, hdisj, hclear, hlocal⟩ :=
    h.exists_vertex_disks_avoiding_other_arcs hG hK hKvertex
  refine ⟨radius, hpos, hdisj, hclear, fun v hv => ?_⟩
  constructor
  · intro d
    apply lt_of_not_ge
    intro hd
    change dist ((D.route d.val.1).extend (endTime d.val.2 1)) (D.vertex v) ≤ radius v at hd
    rcases hlocal v hv d.val.1 _ (endTime_mem (1 : unitInterval).property d.val.2)
      (mem_closedBall.mpr hd) with ⟨_, hnear⟩ | ⟨_, hnear⟩ <;>
      cases hs : d.val.2 <;> norm_num [endTime, hs] at hnear
  · rintro z ⟨hz, hball⟩
    rcases hz with ⟨w, hw, rfl⟩ | he
    · have hwv : w = v := by
        by_contra hn
        exact Set.disjoint_left.mp (hdisj w hw v hv hn) (mem_closedBall_self (hpos w hw).le) hball
      subst w
      exact mem_insert _ _
    · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.mp he
      exact mem_insert_of_mem _ (extend_mem_iUnion_endArc_ranges ht <|
        (hlocal v hv e t ht hball).imp (fun hh => ⟨hh.1, hh.2.le⟩) (fun hh => ⟨hh.1, hh.2.le⟩))

private theorem IsEmbedding.isCompact_contractible_endArc_star (h : D.IsEmbedding)
    {v : ℕ} (hv : v ∈ G.vertices) :
    let A := insert (D.vertex v) (⋃ d : {d : G.Dart // d.vertex = v}, range (endArc (D := D) d))
    IsCompact A ∧ ContractibleSpace ↥A ∧ A ⊆ D.support := by
  let p := fun d : {d : G.Dart // d.vertex = v} => endArc (D := D) d
  refine ⟨(isCompact_iUnion fun d => isCompact_range (p d).continuous).insert _,
    contractibleSpace_insert_iUnion_range_of_paths p (endArc_injective h hv) (endArc_meet h), ?_⟩
  rintro z (rfl | hz)
  · exact Or.inl ⟨v, hv, rfl⟩
  · obtain ⟨d, t, rfl⟩ := mem_iUnion.mp hz
    exact endArc_mem_support d t

private theorem IsEmbedding.exists_vertex_stars_avoiding (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {K : Set ℂ} (hK : IsClosed K) (hKvertex : ∀ v ∈ G.vertices, D.vertex v ∉ K) :
    ∃ radius : ℕ → ℝ, (∀ v ∈ G.vertices, 0 < radius v) ∧
      (∀ v ∈ G.vertices, ∀ w ∈ G.vertices, v ≠ w →
        Disjoint (closedBall (D.vertex v) (radius v)) (closedBall (D.vertex w) (radius w))) ∧
      (∀ v ∈ G.vertices, Disjoint (closedBall (D.vertex v) (radius v)) K) ∧
      ∀ v ∈ G.vertices, ∃ A : Set ℂ, IsCompact A ∧ ContractibleSpace ↥A ∧
        A ⊆ D.support ∧ D.support ∩ closedBall (D.vertex v) (radius v) ⊆ A := by
  obtain ⟨radius, hpos, hdisj, hclear, hlocal⟩ :=
    h.exists_vertex_disks_with_endArcs hG hK hKvertex
  refine ⟨radius, hpos, hdisj, hclear, fun v hv => ?_⟩
  obtain ⟨hcompact, hcontract, hsub⟩ := h.isCompact_contractible_endArc_star hv
  exact ⟨_, hcompact, hcontract, hsub, (hlocal v hv).2⟩

/-- Disjoint vertex disks in the original drawing have their local support
covered by compact contractible stars within the drawing. -/
theorem IsEmbedding.exists_vertex_stars (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) :
    ∃ radius : ℕ → ℝ, (∀ v ∈ G.vertices, 0 < radius v) ∧
      (∀ v ∈ G.vertices, ∀ w ∈ G.vertices, v ≠ w →
        Disjoint (closedBall (D.vertex v) (radius v)) (closedBall (D.vertex w) (radius w))) ∧
      ∀ v ∈ G.vertices, ∃ A : Set ℂ, IsCompact A ∧ ContractibleSpace ↥A ∧
        A ⊆ D.support ∧ D.support ∩ closedBall (D.vertex v) (radius v) ⊆ A := by
  obtain ⟨radius, hpos, hdisj, _, hstar⟩ :=
    h.exists_vertex_stars_avoiding hG isClosed_empty (fun _ _ => notMem_empty _)
  exact ⟨radius, hpos, hdisj, hstar⟩

private theorem IsEmbedding.exists_free_sphere_point_between (h : D.IsEmbedding)
    {v : ℕ} {r : ℝ} (hr : 0 < r)
    (hlocal : D.support ∩ sphere (D.vertex v) r ⊆ insert (D.vertex v)
      (⋃ d : {d : G.Dart // d.vertex = v}, range (endArc (D := D) d)))
    {d e : {d : G.Dart // d.vertex = v}} (hde : d ≠ e) {s t : unitInterval}
    (ha : endArc (D := D) d s ∈ sphere (D.vertex v) r)
    (hb : endArc (D := D) e t ∈ sphere (D.vertex v) r) :
    ∃ z ∈ sphere (D.vertex v) r \ D.support,
      sbtw ((endArc (D := D) d s - D.vertex v).arg : Real.Angle)
        ((z - D.vertex v).arg : Real.Angle)
        ((endArc (D := D) e t - D.vertex v).arg : Real.Angle) := by
  let DartAt := {d : G.Dart // d.vertex = v}
  let E := sphere (D.vertex v) r
  let A := E ∩ range (endArc (D := D) d)
  let B := E ∩ ⋃ j : {j : DartAt // j ≠ d}, range (endArc (D := D) j.val)
  have hA : IsClosed A := isClosed_sphere.inter
    (isCompact_range (endArc (D := D) d).continuous).isClosed
  have hB : IsClosed B := isClosed_sphere.inter
    (isCompact_iUnion fun j : {j : DartAt // j ≠ d} =>
      isCompact_range (endArc (D := D) j.val).continuous).isClosed
  have hcenter : D.vertex v ∉ E := fun he => hr.ne
    (by simpa only [dist_self] using mem_sphere.mp he)
  have hdisj : Disjoint A B := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨hz, s, rfl⟩ ⟨_, hb⟩
    obtain ⟨j, t, heq⟩ := mem_iUnion.mp hb
    exact hcenter ((endArc_meet h d j.val (Ne.symm j.property) s t heq.symm) ▸ hz)
  have hcover : D.support ∩ E ⊆ A ∪ B := by
    rintro w ⟨hw, hwE⟩
    rcases hlocal ⟨hw, hwE⟩ with rfl | hwStar
    · exact (hcenter hwE).elim
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hwStar
      by_cases heq : j = d
      · subst j
        exact Or.inl ⟨hwE, hj⟩
      · exact Or.inr ⟨hwE, mem_iUnion.mpr ⟨⟨j, heq⟩, hj⟩⟩
  obtain ⟨z, hz, horder⟩ := exists_sphere_sdiff_between_of_disjoint_closed hr
    hA hB hdisj ⟨ha, ha, mem_range_self s⟩
    ⟨hb, hb, mem_iUnion.mpr ⟨⟨e, hde.symm⟩, mem_range_self t⟩⟩
  exact ⟨z, ⟨hz.1, fun hw => hz.2 (hcover ⟨hw, hz.1⟩)⟩, horder⟩

private theorem DiskCuts.exists_vertex_paths_of_last_le_first (cuts : D.DiskCuts)
    (h : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {v : ℕ} (hv : v ∈ G.vertices) {r : ℝ} (hr : cuts.radius v < r)
    {τ s : {d : G.Dart // d.vertex = v} → unitInterval}
    (hst : ∀ d, s d < τ d)
    (hbefore : ∀ d u, u < τ d → endArc (D := D) d u ∈ ball (D.vertex v) r)
    (hpost : ∀ d u, s d < u → cuts.radius v < dist (endArc (D := D) d u) (D.vertex v))
    (hkeep : ∀ d u, s d ≤ u →
      endArc (D := cuts.toContinuousDrawing) d u = endArc (D := D) d u)
    (hradial : ∀ d u, u ≤ s d → endArc (D := cuts.toContinuousDrawing) d u ∈
      cuts.radialSegment d.val) :
    ∃ q : ∀ d : {d : G.Dart // d.vertex = v}, Path (D.vertex v) (endArc (D := D) d (τ d)),
      (∀ d, Function.Injective (q d)) ∧
      (∀ d e, d ≠ e → ∀ t u, q d t = q e u → q d t = D.vertex v) ∧
      (∀ d, range (q d) ⊆ cuts.support) ∧
      (∀ d (t : unitInterval), t ≠ 1 → q d t ∈ ball (D.vertex v) r) ∧
      ∀ d, range (q d) ∩ closedBall (D.vertex v) (cuts.radius v) ⊆ cuts.radialSegment d.val := by
  let DartAt := {d : G.Dart // d.vertex = v}
  let a (d : DartAt) := endArc (D := cuts.toContinuousDrawing) d
  let q (d : DartAt) : Path (D.vertex v) (endArc (D := D) d (τ d)) :=
    ((a d).subpath 0 (τ d)).cast (a d).source.symm (hkeep d _ (hst d).le).symm
  let time (d : DartAt) := Icc.convexComb (0 : unitInterval) (τ d)
  have hq (d : DartAt) (t : unitInterval) : q d t = a d (time d t) := rfl
  have ht (d : DartAt) : StrictMono (time d) :=
    strictMono_prefix_time ((s d).property.1.trans_lt (hst d))
  have hD := cuts.toContinuousDrawing_isEmbedding h hG
  have hradialBall (d : DartAt) {z : ℂ} (hz : z ∈ cuts.radialSegment d.val) :
      z ∈ closedBall (D.vertex v) (cuts.radius v) := by
    simpa only [d.property] using cuts.radialSegment_subset_disk d.val (d.property.symm ▸ hv) hz
  refine ⟨q, fun d => (endArc_injective hD hv d).comp (ht d).injective, ?_, ?_, ?_, ?_⟩
  · intro d e hde t u he
    exact endArc_meet hD d e hde _ _ he
  · rintro d _ ⟨t, rfl⟩
    rw [← cuts.toContinuousDrawing_support, hq]
    exact endArc_mem_support d (time d t)
  · intro d t ht₁
    rw [hq]
    by_cases hle : time d t ≤ s d
    · exact mem_ball.mpr ((mem_closedBall.mp
        (hradialBall d (hradial d _ hle))).trans_lt hr)
    · rw [show a d (time d t) = endArc (D := D) d (time d t) from
        hkeep d _ (le_of_not_ge hle)]
      apply hbefore
      have hlt : t < 1 := t.property.2.lt_of_ne (fun he => ht₁ (Subtype.ext he))
      simpa only [time, Icc.convexComb_one] using (ht d) hlt
  · rintro d _ ⟨⟨t, rfl⟩, hball⟩
    have hle : time d t ≤ s d := by
      by_contra! hlt
      have hdist := mem_closedBall.mp hball
      rw [hq, show a d (time d t) = endArc (D := D) d (time d t) from
        hkeep d _ hlt.le] at hdist
      exact (hpost d _ hlt).not_ge hdist
    exact hradial d _ hle

/-- Inside a sufficiently small circle about a vertex, each incident dart has an
injective initial path to its first point on the circle. The paths meet only at
the vertex, and together with the vertex they exhaust the drawing in some
neighborhood of the vertex. This includes the two darts of a loop and the empty
family at an isolated vertex. Two of the initial paths separate the two open
boundary intervals between their endpoints in the disk complement. Each such
interval contains a point outside the original drawing. The angular
order of the first contacts agrees with the last contacts of any disk cut whose
radius is below the smaller neighborhood bound. That cut also gives initial
paths with the same outer endpoints and straight portions in the cut disk. -/
theorem IsEmbedding.exists_vertex_star_to_sphere (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) {v : ℕ} (hv : v ∈ G.vertices) :
    ∃ R > (0 : ℝ), ∀ r ∈ Ioc 0 R,
      ∃ (x : {d : G.Dart // d.vertex = v} → ℂ) (p : ∀ d, Path (D.vertex v) (x d)),
        (∀ d, ∃ s ∈ Ioo (0 : ℝ) 1, ∀ t : unitInterval,
          p d t = (D.route d.val.1).extend (if d.val.2 then 1 - t.val * s else t.val * s)) ∧
        (∀ d, x d ∈ sphere (D.vertex v) r) ∧
        (∀ d, Function.Injective (p d)) ∧
        (∀ d (t : unitInterval), t ≠ 1 → p d t ∈ ball (D.vertex v) r) ∧
        (∀ d e, d ≠ e → ∀ s t, p d s = p e t → p d s = D.vertex v) ∧
        (∀ d, range (p d) ⊆ D.support) ∧
        (∀ d e, d ≠ e → ∃ z ∈ sphere (D.vertex v) r \ D.support,
          sbtw ((x d - D.vertex v).arg : Real.Angle) ((z - D.vertex v).arg : Real.Angle)
            ((x e - D.vertex v).arg : Real.Angle)) ∧
        (∀ d e, d ≠ e → ∀ {a b}, a ∈ sphere (D.vertex v) r → b ∈ sphere (D.vertex v) r →
          Xor (sbtw ((x d - D.vertex v).arg : Real.Angle) ((a - D.vertex v).arg : Real.Angle)
              ((x e - D.vertex v).arg : Real.Angle))
            (sbtw ((x d - D.vertex v).arg : Real.Angle) ((b - D.vertex v).arg : Real.Angle)
              ((x e - D.vertex v).arg : Real.Angle)) →
          ¬ JoinedIn (closedBall (D.vertex v) r \ D.support) a b) ∧
        ∃ δ > (0 : ℝ), δ < r ∧
          (D.support ∩ ball (D.vertex v) δ =
            insert (D.vertex v) (⋃ d, range (p d)) ∩ ball (D.vertex v) δ) ∧
          ∀ cuts : D.DiskCuts, cuts.radius v < δ →
            (∀ a b c, a ≠ b → a ≠ c → b ≠ c →
              (sbtw (cuts.direction a.val) (cuts.direction b.val) (cuts.direction c.val) ↔
              sbtw ((x a - D.vertex v).arg : Real.Angle) ((x b - D.vertex v).arg : Real.Angle)
                ((x c - D.vertex v).arg : Real.Angle))) ∧
            ∃ q : ∀ d, Path (D.vertex v) (x d),
              (∀ d, Function.Injective (q d)) ∧
              (∀ d e, d ≠ e → ∀ t u, q d t = q e u → q d t = D.vertex v) ∧
              (∀ d, range (q d) ⊆ cuts.support) ∧
              (∀ d (t : unitInterval), t ≠ 1 → q d t ∈ ball (D.vertex v) r) ∧
              ∀ d, range (q d) ∩ closedBall (D.vertex v) (cuts.radius v) ⊆
                cuts.radialSegment d.val := by
  obtain ⟨R, hR, _, _, hlocal⟩ := h.exists_vertex_disks_with_endArcs hG isClosed_empty
    (fun _ _ => notMem_empty _)
  refine ⟨R v, hR v hv, fun r hr => ?_⟩
  let DartAt := {d : G.Dart // d.vertex = v}
  have hfirst (d : DartAt) : ∃ t : unitInterval, 0 < (t : ℝ) ∧
      endArc (D := D) d t ∈ sphere (D.vertex v) r ∧
      ∀ u : unitInterval, u < t → endArc (D := D) d u ∈ ball (D.vertex v) r := by
    let q := endArc (D := D) d
    obtain ⟨t, ht, he, hpre⟩ := q.exists_first_sphere_contact (c := D.vertex v)
      (by simpa only [dist_self] using hr.1) (hr.2.trans_lt ((hlocal v hv).1 d)).le
    exact ⟨t, t.property.1.lt_of_ne (fun he => ht (Subtype.ext he.symm)),
      mem_sphere.mpr he, fun s hs => mem_ball.mpr (hpre s hs)⟩
  choose τ hτ hsphere hbefore using hfirst
  let time (d : DartAt) := Icc.convexComb (0 : unitInterval) (τ d)
  have htime (d : DartAt) (s : unitInterval) : (time d s : ℝ) = (s : ℝ) * (τ d : ℝ) := by
    simp [time]
  let p (d : DartAt) := ((endArc (D := D) d).subpath 0 (τ d)).cast (endArc d).source.symm rfl
  have hp (d : DartAt) (s : unitInterval) : p d s = endArc (D := D) d (time d s) := rfl
  have hinside (d : DartAt) (s : unitInterval) (hs : s ≠ 1) : p d s ∈ ball (D.vertex v) r := by
    rw [hp]
    apply hbefore d
    change (time d s : ℝ) < (τ d : ℝ)
    rw [htime]
    simpa only [one_mul] using
      mul_lt_mul_of_pos_right (s.property.2.lt_of_ne (fun he => hs (Subtype.ext he))) (hτ d)
  have hmeet {d e : DartAt} (hde : d ≠ e) (s t : unitInterval)
      (he : p d s = p e t) : p d s = D.vertex v := by
    rw [hp, hp] at he
    rw [hp]
    exact endArc_meet h d e hde _ _ he
  have hsupp (d : DartAt) : range (p d) ⊆ D.support := by
    rintro _ ⟨s, rfl⟩
    exact endArc_mem_support d (time d s)
  refine ⟨_, p, ?_, hsphere, ?_, hinside, fun _ _ => hmeet, hsupp, ?_, ?_, ?_⟩
  · intro d
    refine ⟨(τ d : ℝ) / 3, ⟨div_pos (hτ d) (by norm_num), by linarith [(τ d).property.2]⟩,
      fun t => ?_⟩
    rw [hp]
    change (D.route d.val.1).extend (endTime d.val.2 (time d t)) = _
    rw [htime]
    unfold endTime
    split <;> congr 1 <;> ring
  · intro d s t he
    exact ((endArc_injective h hv d).comp (strictMono_prefix_time (hτ d)).injective) he
  · intro d e hde
    exact h.exists_free_sphere_point_between hr.1
      (fun _ hz => (hlocal v hv).2
        ⟨hz.1, closedBall_subset_closedBall hr.2 (sphere_subset_closedBall hz.2)⟩)
      hde (hsphere d) (hsphere e)
  · intro d e hde a b ha hb halt hj
    have hball (d : DartAt) : range (p d) ⊆ closedBall (D.vertex v) r := by
      rintro _ ⟨s, rfl⟩
      by_cases hs : s = 1
      · rw [hs, (p d).target]
        exact sphere_subset_closedBall (hsphere d)
      · exact ball_subset_closedBall (hinside d s hs)
    let q := (p d).symm.trans (p e)
    have hrange : range q = range (p d) ∪ range (p e) := by
      change range ((p d).symm.trans (p e)) = _
      rw [Path.trans_range, Path.symm_range]
    have hqball : range q ⊆ closedBall (D.vertex v) r := by
      rw [hrange]
      exact union_subset (hball d) (hball e)
    have hqsupp : range q ⊆ D.support := by
      rw [hrange]
      exact union_subset (hsupp d) (hsupp e)
    have hend : ∀ d : DartAt, endArc (D := D) d (τ d) ∈ D.support :=
      fun d => hsupp d ⟨1, (p d).target⟩
    have hne : endArc (D := D) d (τ d) ≠ endArc (D := D) e (τ e) := by
      intro he
      have hz := hmeet hde 1 1 ((p d).target.trans (he.trans (p e).target.symm))
      exact hr.1.ne (by simpa only [← (p d).target, hz, dist_self] using mem_sphere.mp (hsphere d))
    have hab : a ≠ b := by
      intro he
      subst b
      exact (not_xor _ _).mpr Iff.rfl halt
    obtain ⟨i, j, hij⟩ := exists_eq_of_paths_in_closedBall_of_alternates
      (hsphere d) (hsphere e) ha hb hne hab
      (fun he => hj.source_mem.2 (he ▸ hend d))
      (fun he => hj.source_mem.2 (he.symm ▸ hend e))
      (fun he => hj.target_mem.2 (he ▸ hend d))
      (fun he => hj.target_mem.2 (he.symm ▸ hend e))
      halt q hj.somePath hqball
      (by rintro _ ⟨j, rfl⟩; exact (hj.somePath_mem j).1)
    exact (hj.somePath_mem j).2 (hij ▸ hqsupp (mem_range_self i))
  · let tails := ⋃ d : DartAt, endArc (D := D) d '' Icc (τ d) 1
    have hclosed : IsClosed tails := (isCompact_iUnion fun d : DartAt =>
      isCompact_Icc.image (endArc (D := D) d).continuous).isClosed
    have hcenter : D.vertex v ∉ tails := by
      intro hm
      obtain ⟨d, s, hmem, he⟩ := mem_iUnion.mp hm
      apply endArc_avoids_center h hv d _ he
      intro hzero
      have hle : (τ d : ℝ) ≤ (s : ℝ) := hmem.1
      rw [hzero] at hle
      exact (hτ d).not_ge hle
    obtain ⟨η, hη, hη'⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl (D.vertex v) hcenter
    let δ := min (r / 2) η
    have hδ : δ ≤ r / 2 := min_le_left _ _
    have hδr : δ < r := hδ.trans_lt (half_lt_self hr.1)
    have before (d : DartAt) {s : unitInterval}
        (hs : endArc (D := D) d s ∈ ball (D.vertex v) δ) : s < τ d :=
      lt_of_not_ge fun hle => hη' (ball_subset_ball (min_le_right _ _) hs)
        (mem_iUnion.mpr ⟨d, s, ⟨hle, s.property.2⟩, rfl⟩)
    refine ⟨δ, lt_min (half_pos hr.1) hη, hδr, ?_, ?_⟩
    · ext z
      constructor
      · rintro ⟨hz, hb⟩
        have hsmall : z ∈ closedBall (D.vertex v) (R v) :=
          mem_closedBall.mpr ((mem_ball.mp hb).le.trans (hδr.le.trans hr.2))
        refine ⟨?_, hb⟩
        rcases (hlocal v hv).2 ⟨hz, hsmall⟩ with rfl | hz
        · exact mem_insert _ _
        · obtain ⟨d, s, rfl⟩ := mem_iUnion.mp hz
          apply mem_insert_of_mem
          refine mem_iUnion.mpr ⟨d, ?_⟩
          change endArc d s ∈ range (((endArc (D := D) d).subpath 0 (τ d)).cast
            (endArc d).source.symm rfl)
          rw [Path.cast_coe, Path.range_subpath_of_le _ _ _ (τ d).property.1]
          exact ⟨s, ⟨s.property.1, (before d hb).le⟩, rfl⟩
      · rintro ⟨rfl | hz, hb⟩
        · exact ⟨Or.inl ⟨v, hv, rfl⟩, hb⟩
        · obtain ⟨d, s, rfl⟩ := mem_iUnion.mp hz
          exact ⟨by simpa only [hp] using endArc_mem_support d (time d s), hb⟩
    · intro cuts hcuts
      choose s hpoint hdist hpost hkeep hradial using cuts.exists_endArc_last_contact hv
      have hslt (d : DartAt) : s d < τ d :=
        before d (mem_ball.mpr ((hdist d).trans_lt hcuts))
      refine ⟨?_, cuts.exists_vertex_paths_of_last_le_first h hG hv (hcuts.trans hδr)
        hslt hbefore hpost hkeep hradial⟩
      intro a b c hab hac hbc
      let d : Fin 3 → DartAt := ![a, b, c]
      have hd : Function.Injective d := injective_triple hab hac hbc
      have horder := sbtw_arg_last_contacts_iff_first_contacts
        (fun i => endArc (D := D) (d i)) (cuts.radius_pos v hv) (hcuts.trans hδr)
        (fun i => s (d i)) (fun i => τ (d i)) (fun i => hslt (d i))
        (fun i => hdist (d i)) (fun i => mem_sphere.mp (hsphere (d i)))
        (fun i => hpost (d i)) (fun i u hu => mem_ball.mp (hbefore (d i) u hu))
        (fun i j hij t u ht _ he => endArc_avoids_center h hv (d i) ht
          (endArc_meet h (d i) (d j) (hd.ne hij) t u he))
      let angle (time : DartAt → unitInterval) (d : DartAt) : Real.Angle :=
        (endArc (D := D) d (time d) - D.vertex v).arg
      change (sbtw (angle s a) (angle s b) (angle s c) ↔
        sbtw (angle τ a) (angle τ b) (angle τ c)) at horder
      simpa only [angle, hpoint, DiskCuts.direction, a.property, b.property, c.property]
        using horder

private theorem not_isBounded_componentIn_compl_of_sphere {K : Set ℂ} {c x : ℂ}
    {r : ℝ} (hr : 0 < r) (hK : K ⊆ closedBall c r)
    (hx : x ∈ sphere c r) (hfree : x ∉ K) :
    ¬ Bornology.IsBounded (connectedComponentIn Kᶜ x) := by
  let ray (t : ℝ) := c + t • (x - c)
  have hstart : ray 1 = x := by simp [ray]
  have hdist (t : ℝ) (ht : t ∈ Ici (1 : ℝ)) : dist (ray t) c = t * r := by
    change dist (c + t • (x - c)) c = t * r
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (zero_le_one.trans ht), ← dist_eq_norm, mem_sphere.mp hx]
  have hsub : ray '' Ici 1 ⊆ Kᶜ := by
    rintro _ ⟨t, ht, rfl⟩ hk
    rcases eq_or_lt_of_le ht with rfl | hlt
    · exact hfree (hstart ▸ hk)
    · have hle := mem_closedBall.mp (hK hk)
      rw [hdist t ht] at hle
      linarith [mul_lt_mul_of_pos_right hlt hr]
  have hcont : Continuous ray := by unfold ray; fun_prop
  have hcomponent := (isPreconnected_Ici.image ray hcont.continuousOn).subset_connectedComponentIn
    (⟨1, le_rfl, hstart⟩ : x ∈ ray '' Ici 1) hsub
  intro hbounded
  obtain ⟨R, hR⟩ := hbounded.subset_closedBall c
  let t := max 1 (R / r + 1)
  have ht : t ∈ Ici (1 : ℝ) := le_max_left _ _
  have hle := mem_closedBall.mp (hR (hcomponent (mem_image_of_mem ray ht)))
  rw [hdist t ht] at hle
  have hlarge : R / r + 1 ≤ t := le_max_right _ _
  linarith [(div_le_iff₀ hr).mp (show R / r ≤ t - 1 by linarith)]

/-- One genus-zero rotation labels the first contacts on every sufficiently small
vertex circle. For a dart moved by this rotation, its two bounding arms and the
oriented circle arc form a simple closed path. Away from the common vertex,
each other cropped arm lies in an unbounded component of its complement. The
cropped star agrees with the drawing in a smaller neighborhood of the vertex. -/
theorem IsEmbedding.exists_vertex_sector_boundaries (h : D.IsEmbedding)
    (hG : ∀ w ∈ G.incidenceVertices, w ∈ G.vertices) {v : ℕ} (hv : v ∈ G.vertices) :
    ∃ η : RotationSystem G, η.NumericalGenusZero ∧ ∃ R > (0 : ℝ), ∀ r ∈ Ioc 0 R,
      ∃ (x : {d : G.Dart // d.vertex = v} → ℂ) (p : ∀ d, Path (D.vertex v) (x d)),
        (∀ d, range (p d) ⊆ D.support) ∧
        (∃ δ > (0 : ℝ), δ < r ∧ D.support ∩ ball (D.vertex v) δ =
          insert (D.vertex v) (⋃ d, range (p d)) ∩ ball (D.vertex v) δ) ∧
        ∀ d, η.rotate d.val ≠ d.val →
          let a : {e : G.Dart // e.vertex = v} :=
            ⟨η.rotate d.val, (η.vertex_rotate d.val).trans d.property⟩
          ∃ arc : Path (x a) (x d),
            let boundary := ((p d).symm.trans (p a)).trans arc
            InjOn boundary.extend (Ico 0 1) ∧
            (∀ t, arc t ∈ sphere (D.vertex v) r) ∧
            (∀ t : unitInterval, t ≠ 0 → t ≠ 1 →
              sbtw ((x a - D.vertex v).arg : Real.Angle) ((arc t - D.vertex v).arg : Real.Angle)
                ((x d - D.vertex v).arg : Real.Angle)) ∧
            range boundary ⊆ closedBall (D.vertex v) r ∧
            ∀ e, e ≠ a → e ≠ d → ∀ z ∈ range (p e) \ {D.vertex v},
              ¬ Bornology.IsBounded (connectedComponentIn (range boundary)ᶜ z) := by
  obtain ⟨ε, η, hε, hgenus, _, hrotation⟩ := h.exists_stable_diskCuts_rotation hG
  obtain ⟨R, hR, hstar⟩ := h.exists_vertex_star_to_sphere hG hv
  refine ⟨η, hgenus, R, hR, fun r hr => ?_⟩
  obtain ⟨x, p, _, hsphere, hinj, hinside, hmeet, hsupp, _, _, δ, hδ, hδr, hcover, hcompare⟩ :=
    hstar r hr
  obtain ⟨cuts, hcuts, _, _⟩ := h.exists_diskCuts_within_vertex_neighborhoods hG
    (fun w => ball (D.vertex w) (min δ ε)) (fun _ => isOpen_ball)
    (fun _ _ => mem_ball_self (lt_min hδ hε))
  have hsmall (w : ℕ) (hw : w ∈ G.vertices) : cuts.radius w < min δ ε :=
    radius_lt_of_closedBall_subset_ball (lt_min hδ hε).le (hcuts w hw)
  have hclock := hrotation cuts (fun w hw => (hsmall w hw).trans_le (min_le_right _ _))
  have horder := (hcompare cuts ((hsmall v hv).trans_le (min_le_left _ _))).1
  refine ⟨x, p, hsupp, ⟨δ, hδ, hδr, hcover⟩, ?_⟩
  intro d hmove
  dsimp only
  let a : {e : G.Dart // e.vertex = v} :=
    ⟨η.rotate d.val, (η.vertex_rotate d.val).trans d.property⟩
  change ∃ arc : Path (x a) (x d), _
  have had : a ≠ d := fun he => hmove (congrArg Subtype.val he)
  have hxa : x d ≠ x a := by
    intro he
    have hc := hmeet d a had.symm 1 1 ((p d).target.trans (he.trans (p a).target.symm))
    exact hr.1.ne (by simpa only [← (p d).target, hc, dist_self] using mem_sphere.mp (hsphere d))
  have hreverse (t : unitInterval) (ht : t ≠ 0) :
      (p d).symm t ∈ ball (D.vertex v) r :=
    hinside d _ (fun he => ht (unitInterval.symm_involutive.injective
      (he.trans unitInterval.symm_zero.symm)))
  obtain ⟨arc, _, harc, hsector, hsimple⟩ :=
    exists_sector_boundary_loop hr.1 hxa (hsphere d) (hsphere a)
      (p d).symm (p a) ((hinj d).comp unitInterval.symm_involutive.injective) (hinj a)
      hreverse (hinside a) (fun s t => hmeet d a had.symm (unitInterval.symm s) t)
  have harm (e) : range (p e) ⊆ closedBall (D.vertex v) r := by
    rintro _ ⟨t, rfl⟩
    by_cases ht : t = 1
    · rw [ht, (p e).target]
      exact sphere_subset_closedBall (hsphere e)
    · exact ball_subset_closedBall (hinside e t ht)
  have hgap (e) (hea : e ≠ a) (hed : e ≠ d) :
      ¬ sbtw ((x a - D.vertex v).arg : Real.Angle) ((x e - D.vertex v).arg : Real.Angle)
        ((x d - D.vertex v).arg : Real.Angle) := by
    intro hs
    have hm := (hclock d.val e.val a.val (d.property.trans e.property.symm)
      (e.property.trans a.property.symm) (fun he => hed (Subtype.ext he.symm))
      (fun he => hea (Subtype.ext he)) (fun he => had (Subtype.ext he.symm))).mp
      ((horder a e d hea.symm had hed).mpr hs)
    exact (η.rotate_eq_iff_no_intermediate d.val a.val (d.property.trans a.property.symm)
      (Ne.symm hmove)).mp rfl e.val (e.property.trans d.property.symm)
      (fun he => hed (Subtype.ext he)) (fun he => hea (Subtype.ext he)) hm
  let boundary := ((p d).symm.trans (p a)).trans arc
  have hrange : range boundary = (range (p d) ∪ range (p a)) ∪ range arc := by
    dsimp only [boundary]
    rw [Path.trans_range, Path.trans_range, Path.symm_range]
  have hball : range boundary ⊆ closedBall (D.vertex v) r := by
    rw [hrange]
    exact union_subset (union_subset (harm d) (harm a))
      (by rintro _ ⟨t, rfl⟩; exact sphere_subset_closedBall (harc t))
  have hmiss (e) (hea : e ≠ a) (hed : e ≠ d) :
      Disjoint (range (p e) \ {D.vertex v}) (range boundary) := by
    rw [hrange]
    apply Set.disjoint_left.mpr
    rintro z ⟨⟨s, rfl⟩, hz⟩ ((⟨t, he⟩ | ⟨t, he⟩) | ⟨t, he⟩)
    · exact hz (hmeet e d hed s t he.symm)
    · exact hz (hmeet e a hea s t he.symm)
    · have he₁ : s = 1 :=
        not_ne_iff.mp (fun hs => (mem_ball.mp (hinside e s hs)).ne
          (mem_sphere.mp (he ▸ harc t)))
      by_cases ht₀ : t = 0
      · rw [ht₀, arc.source] at he
        exact hz (hmeet e a hea s 1 (he.symm.trans (p a).target.symm))
      by_cases ht₁ : t = 1
      · rw [ht₁, arc.target] at he
        exact hz (hmeet e d hed s 1 (he.symm.trans (p d).target.symm))
      rw [he₁, (p e).target] at he
      exact hgap e hea hed (he ▸ hsector t ht₀ ht₁)
  refine ⟨arc, hsimple, harc, hsector, hball, ?_⟩
  rintro e hea hed _ ⟨⟨s, rfl⟩, hs⟩
  have hs₀ : (0 : unitInterval) < s := by
    refine s.property.1.lt_of_ne fun he => hs ?_
    have hzero : s = 0 := Subtype.ext he.symm
    rw [hzero, (p e).source]
    exact mem_singleton _
  have htail : (p e) '' Ici s ⊆ (range boundary)ᶜ := by
    rintro _ ⟨t, ht, rfl⟩ hm
    have htz : p e t ≠ D.vertex v := fun he =>
      ((hs₀.trans_le ht).ne') (hinj e (he.trans (p e).source.symm))
    exact Set.disjoint_left.mp (hmiss e hea hed) ⟨mem_range_self _, htz⟩ hm
  have hcomponent := (isPreconnected_Ici.image (p e) (p e).continuous.continuousOn)
    |>.subset_connectedComponentIn (mem_image_of_mem (p e) (show s ∈ Ici s from le_rfl)) htail
  have hx : x e ∈ (p e) '' Ici s := ⟨1, s.property.2, (p e).target⟩
  change ¬ Bornology.IsBounded (connectedComponentIn (range boundary)ᶜ (p e s))
  rw [connectedComponentIn_eq (hcomponent hx)]
  exact not_isBounded_componentIn_compl_of_sphere hr.1 hball (hsphere e) (htail hx)

private theorem bounded_side_disjoint_cropped_star {ι : Type*} {c : ℂ} {x : ι → ℂ}
    (arm : ∀ e, Path c (x e)) {a d : ι} (arc : Path (x a) (x d)) (y : ℂ) :
    let B := range (((arm d).symm.trans (arm a)).trans arc)
    let S := connectedComponentIn Bᶜ y
    Bornology.IsBounded S →
    (∀ e, e ≠ a → e ≠ d → ∀ z ∈ range (arm e) \ {c},
      ¬ Bornology.IsBounded (connectedComponentIn Bᶜ z)) →
    S ⊆ (insert c (⋃ e, range (arm e)))ᶜ := by
  dsimp only
  let B := range (((arm d).symm.trans (arm a)).trans arc)
  let S := connectedComponentIn Bᶜ y
  change Bornology.IsBounded S → _ → S ⊆ _
  intro hb hother z hz hm
  have hbound : range (arm d) ∪ range (arm a) ⊆ B := by
    dsimp only [B]
    rw [Path.trans_range, Path.trans_range, Path.symm_range]
    exact subset_union_left
  have hcB : c ∈ B := hbound (Or.inl ⟨0, (arm d).source⟩)
  have hfree := connectedComponentIn_subset _ _ hz
  have hzc : z ∉ {c} := fun he => hfree ((mem_singleton_iff.mp he).symm ▸ hcB)
  rcases hm with he | he
  · exact hzc he
  obtain ⟨e, he⟩ := mem_iUnion.mp he
  by_cases hea : e = a
  · exact hfree (hbound (Or.inr (hea ▸ he)))
  by_cases hed : e = d
  · exact hfree (hbound (Or.inl (hed ▸ he)))
  exact hother e hea hed z ⟨he, hzc⟩ (connectedComponentIn_eq hz ▸ hb)

/-- A chart into the bounded side of a sector boundary gives an access path in
the original drawing. In the chosen neighborhood, the two bounding arms lie
on the boundary and every other cropped arm lies off the bounded side. -/
theorem exists_vertex_access_of_sector_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℕ} {U : Set ℂ} (hU : IsOpen U) (hvU : D.vertex v ∈ U)
    {x : {d : G.Dart // d.vertex = v} → ℂ} (arm : ∀ d, Path (D.vertex v) (x d))
    {a d : {d : G.Dart // d.vertex = v}} (arc : Path (x a) (x d))
    (hcover : D.support ∩ U ⊆ insert (D.vertex v) (⋃ e, range (arm e)))
    {Q : Set E} (hQ : Convex ℝ Q) (hint : (interior Q).Nonempty)
    (F : C(Q, ℂ)) (q : Q) (hq : F q = D.vertex v) (y : ℂ) :
    let boundary := range (((arm d).symm.trans (arm a)).trans arc)
    let side := connectedComponentIn boundaryᶜ y
    Bornology.IsBounded side →
    (∀ q' : Q, q'.val ∈ interior Q → F q' ∈ side) →
    (∀ e, e ≠ a → e ≠ d → ∀ z ∈ range (arm e) \ {D.vertex v},
      ¬ Bornology.IsBounded (connectedComponentIn boundaryᶜ z)) →
    ∃ w, ∃ p : Path (D.vertex v) w, ∀ t : unitInterval, t ≠ 0 →
      p t ∈ side ∩ (U \ D.support) := by
  dsimp only
  let B := range (((arm d).symm.trans (arm a)).trans arc)
  let S := connectedComponentIn Bᶜ y
  change Bornology.IsBounded S → (∀ q' : Q, q'.val ∈ interior Q → F q' ∈ S) → _
  intro hb hinto hother
  have havoid := bounded_side_disjoint_cropped_star arm arc y hb hother
  obtain ⟨w, p, hp⟩ := F.exists_access_path_of_convex hQ hint q hU (hq.symm ▸ hvU)
  refine ⟨w, p.cast hq.symm rfl, fun t ht => ?_⟩
  obtain ⟨htU, q', hq', he⟩ := hp t ht
  have htS : p t ∈ S := he ▸ hinto q' hq'
  exact ⟨htS, htU, fun hD => havoid htS (hcover ⟨hD, htU⟩)⟩

/-- With chart preimages for the center and a chosen point of the closing arc,
one path runs from the center to that point. Every intermediate value stays
strictly inside the outer disk and avoids the cropped star. -/
theorem exists_path_to_sector_arc_of_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} {c : ℂ} {x : ι → ℂ} (arm : ∀ e, Path c (x e))
    {a d : ι} (arc : Path (x a) (x d)) (s : unitInterval) {r : ℝ} (hr : 0 < r)
    {Q : Set E} (hQ : Convex ℝ Q) (hint : (interior Q).Nonempty)
    (F : C(Q, ℂ)) (q₀ q₁ : Q) (h₀ : F q₀ = c) (h₁ : F q₁ = arc s) (y : ℂ) :
    let B := range (((arm d).symm.trans (arm a)).trans arc)
    let S := connectedComponentIn Bᶜ y
    B ⊆ closedBall c r → Bornology.IsBounded S →
    (∀ q : Q, q.val ∈ interior Q → F q ∈ S) →
    (∀ e, e ≠ a → e ≠ d → ∀ z ∈ range (arm e) \ {c},
      ¬ Bornology.IsBounded (connectedComponentIn Bᶜ z)) →
    ∃ p : Path c (arc s), ∀ t : unitInterval, t ≠ 0 → t ≠ 1 →
      p t ∈ ball c r \ insert c (⋃ e, range (arm e)) := by
  dsimp only
  let B := range (((arm d).symm.trans (arm a)).trans arc)
  let S := connectedComponentIn Bᶜ y
  change B ⊆ closedBall c r → Bornology.IsBounded S →
    (∀ q : Q, q.val ∈ interior Q → F q ∈ S) → _
  intro hB hb hinto hother
  have hball : S ⊆ ball c r := by
    intro z hz
    by_contra h
    have hle : r ≤ dist z c := le_of_not_gt fun hlt => h (mem_ball.mpr hlt)
    exact not_isBounded_componentIn_compl_of_sphere (hr.trans_le hle)
      (hB.trans (closedBall_subset_closedBall hle)) (mem_sphere.mpr rfl)
      (connectedComponentIn_subset _ _ hz) (connectedComponentIn_eq hz ▸ hb)
  have havoid := bounded_side_disjoint_cropped_star arm arc y hb hother
  obtain ⟨p, hp⟩ := F.exists_path_through_interior_of_convex hQ hint q₀ q₁
  refine ⟨p.cast h₀.symm h₁.symm, fun t ht₀ ht₁ => ?_⟩
  obtain ⟨q, hq, he⟩ := hp t ht₀ ht₁
  have htS : p t ∈ S := he ▸ hinto q hq
  exact ⟨hball htS, havoid htS⟩

private theorem DiskCuts.extend_mem_endArc_ranges_of_mem_disk (cuts : D.DiskCuts)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) {R : ℕ → ℝ}
    (hdisj : ∀ v ∈ G.vertices, ∀ w ∈ G.vertices, v ≠ w →
      Disjoint (closedBall (D.vertex v) (R v)) (closedBall (D.vertex w) (R w)))
    (hsmall : ∀ w ∈ G.vertices, cuts.radius w ≤ R w)
    {v : ℕ} (hv : v ∈ G.vertices) {e : Fin G.edges.length} {t : ℝ} (ht : t ∈ Icc 0 1)
    (hlocal : (D.route e).extend t ∈ closedBall (D.vertex v) (R v) →
      (G.edgeEndpoint e false = v ∧ t < 1 / 3) ∨
      (G.edgeEndpoint e true = v ∧ 2 / 3 < t))
    (hball : (cuts.toContinuousDrawing.route e).extend t ∈ closedBall (D.vertex v) (R v)) :
    (cuts.toContinuousDrawing.route e).extend t ∈
      ⋃ d : {d : G.Dart // d.vertex = v}, range (endArc (D := cuts.toContinuousDrawing) d) := by
  have hvertex (d : G.Dart)
      (hradial : (cuts.toContinuousDrawing.route e).extend t ∈ cuts.radialSegment d) :
      d.vertex = v := by
    have hd := vertex_mem hG d
    by_contra hne
    exact Set.disjoint_left.mp (hdisj d.vertex hd v hv hne)
      (closedBall_subset_closedBall (hsmall d.vertex hd)
        (cuts.radialSegment_subset_disk d hd hradial)) hball
  apply extend_mem_iUnion_endArc_ranges ht
  by_cases hstart : t ≤ cuts.start e
  · exact Or.inl ⟨hvertex (e, false)
      (cuts.toContinuousDrawing_extend_mem_radialSegment (e, false) ⟨ht.1, hstart⟩),
      hstart.trans (cuts.start_mem e).2.le⟩
  by_cases hfinish : cuts.finish e ≤ t
  · exact Or.inr ⟨hvertex (e, true)
      (cuts.toContinuousDrawing_extend_mem_radialSegment (e, true) ⟨hfinish, ht.2⟩),
      (cuts.finish_mem e).1.le.trans hfinish⟩
  have he := cuts.toContinuousDrawing_extend_eq_of_mem_trimmed e
    ⟨(le_of_not_ge hstart), (le_of_not_ge hfinish)⟩
  exact (hlocal (he ▸ hball)).imp (fun hh => ⟨hh.1, hh.2.le⟩) (fun hh => ⟨hh.1, hh.2.le⟩)

private theorem DiskCuts.radial_access_avoids_support (cuts : D.DiskCuts)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) {v : ℕ} (hv : v ∈ G.vertices)
    {z : ℂ} (hz : z ∈ closedBall (D.vertex v) (cuts.radius v)) (hfree : z ∉ cuts.support)
    {w : ℂ} (hw : w ∈ segment ℝ (D.vertex v) z) (hwv : w ≠ D.vertex v) :
    w ∉ cuts.support := by
  intro hm
  have hwBall := (convex_closedBall (D.vertex v) (cuts.radius v)).segment_subset
    (mem_closedBall_self (cuts.radius_pos v hv).le) hz hw
  rcases (cuts.mem_support_iff_in_disk hG hv hwBall).mp hm with he | ⟨d, hd, hray⟩
  · exact hwv he
  have hseg : w ∈ segment ℝ (D.vertex v) (cuts.contact d) := by
    simpa only [DiskCuts.radialSegment, hd] using hray
  have hang := (arg_sub_eq_of_mem_segment_left hseg hwv).symm.trans
    (arg_sub_eq_of_mem_segment_left hw hwv)
  let s := dist z (D.vertex v) / cuts.radius v
  have hs : s ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg dist_nonneg (cuts.radius_pos v hv).le,
      (div_le_one (cuts.radius_pos v hv)).mpr (mem_closedBall.mp hz)⟩
  let a := AffineMap.lineMap (D.vertex v) (cuts.contact d) s
  have ha : a ∈ segment ℝ (D.vertex v) (cuts.contact d) := lineMap_mem_segment ℝ _ _ hs
  have hdist : dist a (D.vertex v) = dist z (D.vertex v) := by
    have he := cuts.dist_on_radial d hs.1
    rw [hd, div_mul_cancel₀ _ (cuts.radius_pos v hv).ne'] at he
    exact he
  have hzv : z ≠ D.vertex v := fun he => hfree (Or.inl (Or.inl ⟨v, hv, he.symm⟩))
  have hav : a ≠ D.vertex v := fun he => (dist_pos.mpr hzv).ne'
    (by simpa only [he, dist_self] using hdist.symm)
  have heq : a = z := sub_left_injective (Complex.ext_norm_arg
    (by simpa only [dist_eq_norm] using hdist) ((arg_sub_eq_of_mem_segment_left ha hav).trans hang))
  apply hfree
  exact Or.inr (mem_iUnion.mpr ⟨d, by simpa only [DiskCuts.radialSegment, hd, heq] using ha⟩)

private theorem exists_proper_radial_access {S : Set ℂ} {c z y : ℂ} {r : ℝ}
    (hc : c ∈ S) (hz : z ∈ ball c r) (hy : y ∈ sphere c r)
    (hseg : ∀ w ∈ segment ℝ c z, w ≠ c → w ∉ S) (hj : JoinedIn Sᶜ z y) :
    ∃ w ∈ sphere c r, JoinedIn (Sᶜ ∩ closedBall c r) z w ∧ ∃ p : Path c w,
      (∀ t : unitInterval, t ≠ 0 → p t ∉ S) ∧
      (∀ t : unitInterval, t ≠ 1 → p t ∈ ball c r) ∧
      ∃ ρ > (0 : ℝ), ∀ t : unitInterval, dist (p t) c ≤ ρ → p t ∈ segment ℝ c z := by
  let q := hj.somePath
  obtain ⟨t, ht, hdist, hpre⟩ := q.exists_first_sphere_contact
    (mem_ball.mp hz) (mem_sphere.mp hy).ge
  let s := Path.segment c z
  let tail := (q.subpath 0 t).cast q.source.symm rfl
  let p := s.trans tail
  have hr : 0 < r := dist_nonneg.trans_lt (mem_ball.mp hz)
  have htime : StrictMono (Icc.convexComb (0 : unitInterval) t) :=
    strictMono_prefix_time (t.property.1.lt_of_ne (fun h => ht (Subtype.ext h.symm)))
  have htail (u : unitInterval) : tail u ∉ S :=
    hj.somePath_mem (Icc.convexComb 0 t u)
  have htailBall (u : unitInterval) (hu : u ≠ 1) : tail u ∈ ball c r := by
    apply mem_ball.mpr
    apply hpre
    have hu' : u < 1 := u.property.2.lt_of_ne (fun h => hu (Subtype.ext h))
    simpa only [Icc.convexComb_one] using htime hu'
  have hf : Continuous (fun u => dist (tail u) c) := tail.continuous.dist continuous_const
  obtain ⟨u, _, hmin⟩ := isCompact_univ.exists_isMinOn ⟨0, mem_univ _⟩ hf.continuousOn
  have hpos : 0 < dist (tail u) c :=
    dist_pos.mpr (fun he => htail u (he.symm ▸ hc))
  have hs (u : unitInterval) : s u ∈ segment ℝ c z := by
    rw [← Path.range_segment]
    exact mem_range_self u
  refine ⟨q t, mem_sphere.mpr hdist, ?_, p, ?_, ?_, dist (tail u) c / 2, half_pos hpos, ?_⟩
  · refine ⟨tail, fun a => ⟨htail a, ?_⟩⟩
    by_cases ha : a = 1
    · rw [ha, tail.target]
      exact mem_closedBall.mpr hdist.le
    · exact ball_subset_closedBall (htailBall a ha)
  · intro a ha
    change (s.trans tail) a ∉ S
    rw [Path.trans_apply]
    split
    · refine hseg _ (hs _) (fun he => ha (Subtype.ext ?_))
      have hn : c ≠ z := fun he => hj.source_mem (he ▸ hc)
      have he' := (Path.segment_injective_of_ne hn) (he.trans s.source.symm)
      have he'' := congrArg Subtype.val he'
      change 2 * (a : ℝ) = 0 at he''
      change (a : ℝ) = 0
      linarith only [he'']
    · exact htail _
  · intro a ha
    change (s.trans tail) a ∈ ball c r
    rw [Path.trans_apply]
    split
    · exact (convex_ball c r).segment_subset (mem_ball_self hr) hz (hs _)
    · apply htailBall
      intro he
      have he' := congrArg Subtype.val he
      change 2 * (a : ℝ) - 1 = 1 at he'
      apply ha
      apply Subtype.ext
      change (a : ℝ) = 1
      linarith only [he']
  · intro a hclose
    have hmem : p a ∈ range s ∪ range tail := Path.trans_range s tail ▸ mem_range_self a
    rcases hmem with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact hj ▸ hs j
    · have hcj : dist (tail j) c ≤ dist (tail u) c / 2 := by rwa [hj]
      exact (((hmin (mem_univ j)).trans hcj).not_gt (half_lt_self hpos)).elim

private theorem sbtw_arg_radial_germs_iff_ends {c : ℂ} {a b : Fin 3 → ℂ} {r ρ : ℝ}
    (p : ∀ i, Path c (b i)) (hr : 0 < r) (hρ : 0 < ρ)
    (hend : ∀ i, b i ∈ sphere c r)
    (hinside : ∀ i (t : unitInterval), t ≠ 1 → p i t ∈ ball c r)
    (hradial : ∀ i (t : unitInterval), dist (p i t) c ≤ ρ → p i t ∈ segment ℝ c (a i))
    (hdisj : ∀ i j, i ≠ j → ∀ (s t : unitInterval), s ≠ 0 → t ≠ 0 → p i s ≠ p j t) :
    sbtw ((a 0 - c).arg : Real.Angle) ((a 1 - c).arg : Real.Angle)
      ((a 2 - c).arg : Real.Angle) ↔
    sbtw ((b 0 - c).arg : Real.Angle) ((b 1 - c).arg : Real.Angle)
      ((b 2 - c).arg : Real.Angle) := by
  let ρ' := min ρ (r / 2)
  have hρ' : 0 < ρ' := lt_min hρ (half_pos hr)
  have hρr : ρ' < r := (min_le_right _ _).trans_lt (half_lt_self hr)
  have hcontact (i : Fin 3) : ∃ t : unitInterval, t < 1 ∧ dist (p i t) c = ρ' ∧
      ∀ u : unitInterval, t < u → ρ' < dist (p i u) c := by
    let f (u : ℝ) := dist ((p i).extend u) c
    have hf : Continuous f := (p i).continuous_extend.dist continuous_const
    obtain ⟨t, ht, he, hpost⟩ := hf.exists_last_level_before zero_le_one
      (by simpa only [f, Path.extend_zero, dist_self] using hρ'.le)
      (by simpa only [f, Path.extend_one, mem_sphere.mp (hend i)] using hρr)
    let s : unitInterval := ⟨t, ht.1, ht.2.le⟩
    refine ⟨s, ht.2, ?_, fun u hu => ?_⟩
    · change dist ((p i).extend (s : ℝ)) c = ρ' at he
      rwa [(p i).extend_apply s.property] at he
    · simpa only [f, (p i).extend_apply u.property] using hpost u ⟨hu, u.property.2⟩
  choose t ht hdist hpost using hcontact
  have harg (i : Fin 3) : (p i (t i) - c).arg = (a i - c).arg := by
    apply arg_sub_eq_of_mem_segment_left
      (hradial i (t i) ((hdist i).trans_le (min_le_left _ _)))
    exact dist_pos.mp (hρ'.trans_eq (hdist i).symm)
  have ho := sbtw_arg_last_contacts_iff_first_contacts p hρ' hρr t (fun _ => 1) ht hdist
    (fun i => by simpa only [Path.target] using mem_sphere.mp (hend i)) hpost
    (fun i u hu => mem_ball.mp (hinside i u hu.ne)) hdisj
  simpa only [Path.target, harg] using ho

/-- A complement point inside a cut disk can follow its bounded escape to the
outer circle without changing its sector relative to any pair of incident arms.
The arms reach the outer circle for the first time at their given endpoints. -/
theorem DiskCuts.exists_escape_preserving_contact_order (cuts : D.DiskCuts)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) {v : ℕ} (hv : v ∈ G.vertices)
    {r : ℝ} (hr : cuts.radius v < r) {x : {d : G.Dart // d.vertex = v} → ℂ}
    (q : ∀ d, Path (D.vertex v) (x d))
    (hx : ∀ d, x d ∈ sphere (D.vertex v) r)
    (hq : ∀ d, Function.Injective (q d))
    (hmeet : ∀ d e, d ≠ e → ∀ t u, q d t = q e u → q d t = D.vertex v)
    (hsupport : ∀ d, range (q d) ⊆ cuts.support)
    (hfirst : ∀ d (t : unitInterval), t ≠ 1 → q d t ∈ ball (D.vertex v) r)
    (hradial : ∀ d, range (q d) ∩ closedBall (D.vertex v) (cuts.radius v) ⊆
      cuts.radialSegment d.val)
    {z y : ℂ} (hz : z ∈ closedBall (D.vertex v) (cuts.radius v))
    (hy : y ∈ sphere (D.vertex v) r) (hjoin : JoinedIn cuts.supportᶜ z y) :
    ∃ w ∈ sphere (D.vertex v) r, JoinedIn (cuts.supportᶜ ∩ closedBall (D.vertex v) r) z w ∧
      ∀ a b, a ≠ b →
        (sbtw (cuts.direction a.val) ((z - D.vertex v).arg : Real.Angle)
          (cuts.direction b.val) ↔
          sbtw ((x a - D.vertex v).arg : Real.Angle) ((w - D.vertex v).arg : Real.Angle)
            ((x b - D.vertex v).arg : Real.Angle)) := by
  let c := D.vertex v
  have hc : c ∈ cuts.support := Or.inl (Or.inl ⟨v, hv, rfl⟩)
  have hz' : z ∈ ball c r := mem_ball.mpr ((mem_closedBall.mp hz).trans_lt hr)
  obtain ⟨w, hw, hj, p, hfree, hp, ρ, hρ, hray⟩ := exists_proper_radial_access hc hz' hy
    (fun u hu huc =>
      cuts.radial_access_avoids_support hG hv hz hjoin.source_mem hu huc) hjoin
  refine ⟨w, hw, hj, fun a b hab => ?_⟩
  · let ends : Fin 3 → ℂ := Fin.cases (x a) (Fin.cases w (fun _ => x b))
    let rays : Fin 3 → ℂ :=
      Fin.cases (cuts.contact a.val) (Fin.cases z (fun _ => cuts.contact b.val))
    let paths : ∀ i, Path c (ends i) := Fin.cases (q a) (Fin.cases p (fun _ => q b))
    have hdisj (i j : Fin 3) (hij : i ≠ j) (s t : unitInterval) (hs : s ≠ 0) (ht : t ≠ 0)
        (he : paths i s = paths j t) : False := by
      fin_cases i <;> fin_cases j
      · exact hij rfl
      · exact hfree t ht (he ▸ hsupport a (mem_range_self s))
      · exact hs (hq a ((hmeet a b hab s t he).trans (q a).source.symm))
      · exact hfree s hs (he.symm ▸ hsupport a (mem_range_self t))
      · exact hij rfl
      · exact hfree s hs (he.symm ▸ hsupport b (mem_range_self t))
      · exact hs (hq b ((hmeet b a hab.symm s t he).trans (q b).source.symm))
      · exact hfree t ht (he ▸ hsupport b (mem_range_self s))
      · exact hij rfl
    have hray' (d : {d : G.Dart // d.vertex = v}) (t : unitInterval)
        (ht : dist (q d t) c ≤ min (cuts.radius v) ρ) :
        q d t ∈ segment ℝ c (cuts.contact d.val) := by
      simpa only [c, DiskCuts.radialSegment, d.property] using hradial d
        ⟨mem_range_self t, mem_closedBall.mpr (ht.trans (min_le_left _ _))⟩
    have ho := sbtw_arg_radial_germs_iff_ends (a := rays) paths
      ((cuts.radius_pos v hv).trans hr) (lt_min (cuts.radius_pos v hv) hρ)
      (fun i => by fin_cases i; exacts [hx a, hw, hx b])
      (fun i t ht => by fin_cases i; exacts [hfirst a t ht, hp t ht, hfirst b t ht])
      (fun i t ht => by
        fin_cases i
        · exact hray' a t ht
        · exact hray t (ht.trans (min_le_right _ _))
        · exact hray' b t ht)
      hdisj
    change (sbtw ((cuts.contact a.val - c).arg : Real.Angle) ((z - c).arg : Real.Angle)
      ((cuts.contact b.val - c).arg : Real.Angle) ↔
      sbtw ((x a - c).arg : Real.Angle) ((w - c).arg : Real.Angle)
        ((x b - c).arg : Real.Angle)) at ho
    simpa only [DiskCuts.direction, a.property, b.property, c] using ho

/-- For sufficiently small vertex disks, a point of the cut complement inside
any concentric subdisk can reach that subdisk's boundary through the complement.
The full incident end arcs cover even those parts of the cut drawing that return
to the subdisk after their first boundary contacts. -/
theorem IsEmbedding.exists_cut_complement_escape_radius (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) :
    ∃ R > (0 : ℝ), ∀ cuts : D.DiskCuts, (∀ w ∈ G.vertices, cuts.radius w ≤ R) →
        ∀ v ∈ G.vertices, ∀ r ≤ R, ∀ z ∈ closedBall (D.vertex v) r, z ∉ cuts.support →
          ∃ y ∈ sphere (D.vertex v) r,
            JoinedIn (cuts.supportᶜ ∩ closedBall (D.vertex v) r) z y := by
  obtain ⟨radius, hpos, hdisj, _, hlocal⟩ :=
    h.exists_vertex_disks_avoiding_other_arcs hG isClosed_empty (fun _ _ => notMem_empty _)
  let V := {v // v ∈ G.vertices}
  obtain ⟨R, hR, hle⟩ := exists_pos_le_finite_family (fun v : V => radius v)
    (fun v => hpos v v.property)
  refine ⟨R, hR, fun cuts hsmall v hv r hr z hz hfree => ?_⟩
  let A := insert (D.vertex v)
    (⋃ d : {d : G.Dart // d.vertex = v}, range (endArc (D := cuts.toContinuousDrawing) d))
  obtain ⟨hcompact, hcontract, hsub⟩ :=
    (cuts.toContinuousDrawing_isEmbedding h hG).isCompact_contractible_endArc_star hv
  have hcover : cuts.support ∩ closedBall (D.vertex v) r ⊆ A := by
    rw [← cuts.toContinuousDrawing_support]
    rintro x ⟨hs, hball⟩
    have hb := closedBall_subset_closedBall (hr.trans (hle ⟨v, hv⟩)) hball
    rcases hs with ⟨w, hw, rfl⟩ | he
    · have heq : w = v := by
        by_contra hne
        exact Set.disjoint_left.mp (hdisj w hw v hv hne) (mem_closedBall_self (hpos w hw).le) hb
      exact Or.inl (congrArg D.vertex heq)
    · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.mp he
      exact mem_insert_of_mem _ (cuts.extend_mem_endArc_ranges_of_mem_disk hG hdisj
        (fun w hw => (hsmall w hw).trans (hle ⟨w, hw⟩)) hv ht (hlocal v hv e t ht) hb)
  rw [cuts.toContinuousDrawing_support] at hsub
  exact exists_joinedIn_sphere_of_local_cover cuts.isCompact_support.isClosed
    hcompact (isPathConnected_compl_of_compact_contractible hcompact) hsub hcover
    hfree (mem_closedBall.mp hz)

/-- Inside the half-radius disk the cut support is covered by the compact
contractible star of all the incident radial segments. -/
theorem DiskCuts.exists_vertex_star (cuts : D.DiskCuts) (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) {v : ℕ} (hv : v ∈ G.vertices) :
    ∃ A : Set ℂ, IsCompact A ∧ ContractibleSpace ↥A ∧ A ⊆ cuts.support ∧
      cuts.support ∩ closedBall (D.vertex v) (cuts.radius v / 2) ⊆ A := by
  let p (d : {d : G.Dart // d.vertex = v}) := Path.segment (D.vertex v) (cuts.contact d.val)
  have hrange (d : {d : G.Dart // d.vertex = v}) : range (p d) = cuts.radialSegment d.val := by
    rw [show range (p d) = _ from Path.range_segment _ _, DiskCuts.radialSegment, d.property]
  let A := insert (D.vertex v) (⋃ d, range (p d))
  have hinj (d : {d : G.Dart // d.vertex = v}) : Function.Injective (p d) := by
    apply Path.segment_injective_of_ne
    have hv' : d.val.vertex ∈ G.vertices := d.property.symm ▸ hv
    exact fun he => cuts.contact_ne_vertex d.val hv'
      (he.symm.trans (congrArg D.vertex d.property).symm)
  have hmeet (d e : {d : G.Dart // d.vertex = v}) (hne : d ≠ e) (t u : unitInterval)
      (he : p d t = p e u) : p d t = D.vertex v := by
    have hne' : d.val ≠ e.val := fun h => hne (Subtype.ext h)
    have hleft : p d t ∈ cuts.radialSegment d.val := hrange d ▸ mem_range_self t
    have hright : p d t ∈ cuts.radialSegment e.val := he.symm ▸ (hrange e ▸ mem_range_self u)
    exact (cuts.eq_vertex_of_mem_radialSegments h hG hne' hleft hright).2.trans
      (congrArg D.vertex d.property)
  refine ⟨A, (isCompact_iUnion fun d => isCompact_range (p d).continuous).insert _,
    contractibleSpace_insert_iUnion_range_of_paths p hinj hmeet, ?_, ?_⟩
  · rintro z (rfl | hz)
    · exact Or.inl (Or.inl ⟨v, hv, rfl⟩)
    · obtain ⟨d, hd⟩ := mem_iUnion.mp hz
      exact Or.inr (mem_iUnion.mpr ⟨d.val, hrange d ▸ hd⟩)
  · rintro z ⟨hz, hball⟩
    have hfull := closedBall_subset_closedBall (show cuts.radius v / 2 ≤ cuts.radius v
      by linarith [cuts.radius_pos v hv]) hball
    rcases (cuts.mem_support_iff_in_disk hG hv hfull).mp hz with rfl | ⟨d, hd, ht⟩
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ (mem_iUnion.mpr ⟨⟨d, hd⟩, (hrange ⟨d, hd⟩).symm ▸ ht⟩)

/-- For one family of disjoint vertex disks, every original complementary
component has a point outside all their interiors. -/
theorem IsEmbedding.exists_vertex_disks_with_exterior_complement_points (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) :
    ∃ radius : ℕ → ℝ, (∀ v ∈ G.vertices, 0 < radius v) ∧
      (∀ v ∈ G.vertices, ∀ w ∈ G.vertices, v ≠ w →
        Disjoint (closedBall (D.vertex v) (radius v)) (closedBall (D.vertex w) (radius w))) ∧
      ∀ x ∉ D.support, ∃ y, JoinedIn D.supportᶜ x y ∧
        ∀ v ∈ G.vertices, y ∉ ball (D.vertex v) (radius v) := by
  obtain ⟨radius, hpos, hdisj, hstars⟩ := h.exists_vertex_stars hG
  refine ⟨radius, hpos, hdisj, fun x hx => ?_⟩
  let V := {v // v ∈ G.vertices}
  obtain ⟨y, hj, hy⟩ := exists_joinedIn_outside_disjoint_disks_of_local_covers
    D.isCompact_support.isClosed (fun v : V => D.vertex v) (fun v => radius v)
    (fun v w hne => hdisj v v.property w w.property (fun he => hne (Subtype.ext he)))
    (fun v => by
      obtain ⟨B, hB, hcontract, hs, hcover⟩ := hstars v v.property
      exact ⟨B, hB, isPathConnected_compl_of_compact_contractible hB, hs, hcover⟩) hx
  exact ⟨y, hj, fun v hv => hy ⟨v, hv⟩⟩

/-- Every complementary component of a cut drawing has a point outside all
the open half-radius vertex disks. -/
theorem DiskCuts.exists_exterior_complement_point (cuts : D.DiskCuts) (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) {x : ℂ} (hx : x ∉ cuts.support) :
    ∃ y, JoinedIn cuts.supportᶜ x y ∧
      ∀ v ∈ G.vertices, y ∉ ball (D.vertex v) (cuts.radius v / 2) := by
  let V := {v // v ∈ G.vertices}
  have hd (v : V) : closedBall (D.vertex v) (cuts.radius v / 2) ⊆
      closedBall (D.vertex v) (cuts.radius v) :=
    closedBall_subset_closedBall (by linarith [cuts.radius_pos v v.property])
  obtain ⟨y, hj, hy⟩ := exists_joinedIn_outside_disjoint_disks_of_local_covers
    cuts.isCompact_support.isClosed (fun v : V => D.vertex v) (fun v => cuts.radius v / 2)
    (fun v w hne => (cuts.disks_disjoint v v.property w w.property
      (fun he => hne (Subtype.ext he))).mono (hd v) (hd w))
    (fun v => by
      obtain ⟨B, hB, hcontract, hs, hcover⟩ := cuts.exists_vertex_star h hG v.property
      exact ⟨B, hB, isPathConnected_compl_of_compact_contractible hB, hs, hcover⟩) hx
  exact ⟨y, hj, fun v hv => hy ⟨v, hv⟩⟩

/-- Radial cuts of radius below any positive bound can be chosen so that the
original and cut supports and the frontiers of matched complementary components
agree near a prescribed closed set missing the vertices. A cut-complement point
in a deformation disk can reach its boundary within that closed disk. The boundary
point lies in the corresponding original component. The same cuts preserve joins
inside balls whose spheres are protected, for complementary points in the common
neighborhood. -/
theorem IsEmbedding.exists_diskCuts_preserving_frontiers (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {ε : ℝ} (hε : 0 < ε)
    {K : Set ℂ} (hK : IsClosed K) (hKvertex : ∀ v ∈ G.vertices, D.vertex v ∉ K) :
    ∃ (cuts : D.DiskCuts)
      (e : {C : Set ℂ | ∃ z ∉ D.support, connectedComponentIn D.supportᶜ z = C} ≃
        {C : Set ℂ | ∃ z ∉ cuts.support, connectedComponentIn cuts.supportᶜ z = C})
      (W : Set ℂ) (ρ : ℕ → ℝ),
      (∀ v ∈ G.vertices, cuts.radius v < ρ v ∧ ρ v ≤ ε) ∧
      IsOpen W ∧ K ⊆ W ∧ D.support ∩ W = cuts.support ∩ W ∧
      (∀ C, C.val ∩ W = (e C).val ∩ W) ∧
      (∀ C, frontier C.val ∩ W = frontier (e C).val ∩ W) ∧
      (∀ C, ∃ z ∉ D.support, z ∉ cuts.support ∧
        connectedComponentIn D.supportᶜ z = C.val ∧
        connectedComponentIn cuts.supportᶜ z = (e C).val) ∧
      (∀ (c : ℂ) (R : ℝ), sphere c R ⊆ K →
        ∀ x ∈ W ∩ ball c R, x ∉ D.support → ∀ y ∈ W ∩ ball c R, y ∉ D.support →
          (JoinedIn (ball c R \ D.support) x y ↔ JoinedIn (ball c R \ cuts.support) x y)) ∧
      ∀ v ∈ G.vertices, ∀ x ∈ closedBall (D.vertex v) (ρ v), x ∉ cuts.support →
        ∃ y ∈ sphere (D.vertex v) (ρ v), ∃ hy : y ∉ D.support,
          JoinedIn (cuts.supportᶜ ∩ closedBall (D.vertex v) (ρ v)) x y ∧
          (e ⟨_, y, hy, rfl⟩).val = connectedComponentIn cuts.supportᶜ x := by
  obtain ⟨radius, hpos, hdisj, hclear, hstar⟩ := h.exists_vertex_stars_avoiding hG hK hKvertex
  let ρ (v : ℕ) := min (radius v) ε
  have hρ (v : ℕ) (hv : v ∈ G.vertices) : 0 < ρ v := lt_min (hpos v hv) hε
  have hsub (v : ℕ) : closedBall (D.vertex v) (ρ v) ⊆ closedBall (D.vertex v) (radius v) :=
    closedBall_subset_closedBall (min_le_left _ _)
  let U (v : ℕ) := ball (D.vertex v) (ρ v)
  obtain ⟨cuts, F, E, hcuts, h0, h1, hloc⟩ := h.exists_diskCuts_with_local_supportHomotopy hG U
    (fun _ => isOpen_ball) (fun _ => convex_ball _ _) (fun v hv => mem_ball_self (hρ v hv))
  have hsmall (v : ℕ) (hv : v ∈ G.vertices) : cuts.radius v < ρ v ∧ ρ v ≤ ε :=
    ⟨radius_lt_of_closedBall_subset_ball (hρ v hv).le (hcuts v hv), min_le_right _ _⟩
  have hdisj' (v : ℕ) (hv : v ∈ G.vertices) (w : ℕ) (hw : w ∈ G.vertices) (hne : v ≠ w) :
      Disjoint (closedBall (D.vertex v) (ρ v)) (closedBall (D.vertex w) (ρ w)) :=
    (hdisj v hv w hw hne).mono (hsub v) (hsub w)
  let exterior (z : ℂ) := ∀ v ∈ G.vertices, z ∉ U v
  have houtside {z : ℂ} (hz : exterior z) {s : unitInterval} {w : ↥D.support}
      (he : F (s, w) = z) : w.val = z := by
    rcases hloc s w with hf | ⟨v, hv, _, hw⟩
    · exact hf.symm.trans he
    · exact (hz v hv (he ▸ hw)).elim
  have hshared {z : ℂ} (hz : exterior z) : z ∈ D.support ↔ z ∈ cuts.support := by
    constructor
    · intro hm
      let w : ↥D.support := ⟨z, hm⟩
      have he : F (1, w) = z := by
        rcases hloc 1 w with hf | ⟨v, hv, hw, _⟩
        · exact hf
        · exact (hz v hv hw).elim
      exact ((h1 w).symm.trans he) ▸ (E w).property
    · intro hm
      let w := E.symm ⟨z, hm⟩
      have he : F (1, w) = z :=
        (h1 w).trans (congrArg Subtype.val (E.apply_symm_apply ⟨z, hm⟩))
      exact (houtside hz he) ▸ w.property
  have hcutStar (v : ℕ) (hv : v ∈ G.vertices) :
      ∃ B : Set ℂ, IsCompact B ∧ IsPathConnected Bᶜ ∧ B ⊆ cuts.support ∧
        cuts.support ∩ closedBall (D.vertex v) (ρ v) ⊆ B := by
    obtain ⟨A, hA, hcontract, hs, hcover⟩ := hstar v hv
    let f (a : ↥A) : ℂ := (E ⟨a.val, hs a.property⟩).val
    have hf : Continuous f :=
      continuous_subtypeVal.comp (E.continuous.comp (continuous_subtypeVal.subtype_mk _))
    have hinj : Function.Injective f := by
      intro a b hab
      have heq : (⟨a.val, hs a.property⟩ : ↥D.support) = ⟨b.val, hs b.property⟩ :=
        E.injective (Subtype.ext hab)
      exact Subtype.ext (congrArg (fun z : ↥D.support => z.val) heq)
    have : CompactSpace ↥A := isCompact_iff_compactSpace.mp hA
    have : ContractibleSpace ↥(range f) :=
      (hf.isClosedEmbedding hinj).isEmbedding.toHomeomorph.symm.contractibleSpace
    have hcompact := isCompact_range hf
    refine ⟨range f, hcompact, isPathConnected_compl_of_compact_contractible hcompact, ?_, ?_⟩
    · rintro _ ⟨a, rfl⟩
      exact (E ⟨a.val, hs a.property⟩).property
    · rintro z ⟨hz, hzv⟩
      let w := E.symm ⟨z, hz⟩
      have he : F (1, w) = z :=
        (h1 w).trans (congrArg Subtype.val (E.apply_symm_apply ⟨z, hz⟩))
      have hwv : w.val ∈ closedBall (D.vertex v) (ρ v) := by
        rcases hloc 1 w with hf' | ⟨u, hu, hw, hnew⟩
        · exact (he.symm.trans hf') ▸ hzv
        · by_cases huv : u = v
          · subst u
            exact ball_subset_closedBall hw
          · exact (Set.disjoint_left.mp (hdisj' u hu v hv huv)
              (ball_subset_closedBall (he ▸ hnew)) hzv).elim
      let a : ↥A := ⟨w.val, hcover ⟨w.property, hsub v hwv⟩⟩
      exact ⟨a, congrArg Subtype.val (E.apply_symm_apply ⟨z, hz⟩)⟩
  let V := {v // v ∈ G.vertices}
  have hpair : Pairwise fun v w : V =>
      Disjoint (closedBall (D.vertex v) (ρ v)) (closedBall (D.vertex w) (ρ w)) :=
    fun v w hne => hdisj' v v.property w w.property (fun he => hne (Subtype.ext he))
  let S := {z | z ∉ D.support ∧ exterior z}
  have hsD : S ⊆ D.supportᶜ := fun z hz => hz.1
  have hsC : S ⊆ cuts.supportᶜ := fun z hz hm => hz.1 ((hshared hz.2).mpr hm)
  have hrepD (x : ℂ) (hx : x ∉ D.support) : ∃ y ∈ S, JoinedIn D.supportᶜ x y := by
    obtain ⟨y, hj, hy⟩ := exists_joinedIn_outside_disjoint_disks_of_local_covers
      D.isCompact_support.isClosed (fun v : V => D.vertex v) (fun v => ρ v) hpair
      (fun v => by
        obtain ⟨A, hA, hcontract, hs, hcover⟩ := hstar v v.property
        exact ⟨A, hA, isPathConnected_compl_of_compact_contractible hA, hs,
          fun _ hz => hcover ⟨hz.1, hsub v hz.2⟩⟩) hx
    exact ⟨y, ⟨hj.target_mem, fun v hv => hy ⟨v, hv⟩⟩, hj⟩
  have hrepC (x : ℂ) (hx : x ∉ cuts.support) : ∃ y ∈ S, JoinedIn cuts.supportᶜ x y := by
    obtain ⟨y, hj, hy⟩ := exists_joinedIn_outside_disjoint_disks_of_local_covers
      cuts.isCompact_support.isClosed (fun v : V => D.vertex v) (fun v => ρ v) hpair
      (fun v => hcutStar v v.property) hx
    have hy' : exterior y := fun v hv => hy ⟨v, hv⟩
    exact ⟨y, ⟨fun hm => hj.target_mem ((hshared hy').mp hm), hy'⟩, hj⟩
  have hav {z : ℂ} (hz : z ∈ S) (p : unitInterval × ↥D.support) : F p ≠ z :=
    fun he => hz.1 ((houtside hz.2 he) ▸ p.2.property)
  have hj (x : ℂ) (hx : x ∈ S) (y : ℂ) (hy : y ∈ S) :
      JoinedIn D.supportᶜ x y ↔ JoinedIn cuts.supportᶜ x y :=
    joinedIn_compl_iff_of_homotopy_homeomorph
      D.isCompact_support cuts.isCompact_support E F h0 h1 (hav hx) (hav hy)
  obtain ⟨e, he, hmatch⟩ := IsOpen.exists_componentEquiv_of_shared_points
    D.isCompact_support.isClosed.isOpen_compl cuts.isCompact_support.isClosed.isOpen_compl
    hsD hsC hrepD hrepC hj
  have : Finite V := G.vertices.finite_toSet
  let W := (⋃ v : V, closedBall (D.vertex v) (ρ v))ᶜ
  have hopenW : IsOpen W := (isClosed_iUnion_of_finite fun _ => isClosed_closedBall).isOpen_compl
  have hKW : K ⊆ W := fun z hz hm => by
    obtain ⟨v, hv⟩ := mem_iUnion.mp hm
    exact Set.disjoint_left.mp (hclear v v.property) (hsub v hv) hz
  have hWext {z : ℂ} (hz : z ∈ W) : exterior z :=
    fun v hv hball => hz (mem_iUnion.mpr ⟨⟨v, hv⟩, ball_subset_closedBall hball⟩)
  have hsupport : D.support ∩ W = cuts.support ∩ W := by
    ext z
    exact ⟨fun hz => ⟨(hshared (hWext hz.2)).mp hz.1, hz.2⟩,
      fun hz => ⟨(hshared (hWext hz.2)).mpr hz.1, hz.2⟩⟩
  have hcomponents (C : {C : Set ℂ | ∃ z ∉ D.support, connectedComponentIn D.supportᶜ z = C}) :
      C.val ∩ W = (e C).val ∩ W := by
    ext z
    by_cases hz : z ∈ W
    · simp only [mem_inter_iff, hz, and_true]
      by_cases hm : z ∈ D.support
      · have hC : C.val ⊆ D.supportᶜ := by
          obtain ⟨_, _, hc⟩ := C.property
          rw [← hc]
          exact connectedComponentIn_subset _ _
        have hC' : (e C).val ⊆ cuts.supportᶜ := by
          obtain ⟨_, _, hc⟩ := (e C).property
          rw [← hc]
          exact connectedComponentIn_subset _ _
        exact ⟨fun h => (hC h hm).elim, fun h => (hC' h ((hshared (hWext hz)).mp hm)).elim⟩
      · exact hmatch C z ⟨hm, hWext hz⟩
    · simp only [mem_inter_iff, hz, and_false]
  refine ⟨cuts, e, W, ρ, hsmall, hopenW, hKW, hsupport, hcomponents, ?_, fun C => ?_, ?_, ?_⟩
  · intro C
    rw [← frontier_inter_open_inter (s := C.val) hopenW,
      ← frontier_inter_open_inter (s := (e C).val) hopenW, hcomponents C]
  · obtain ⟨z, hz, hD, hC⟩ := he C
    exact ⟨z, hsD hz, hsC hz, hD, hC⟩
  · intro c R hsphere x hx hxD y hy hyD
    have havoid (v : ℕ) (hv : v ∈ G.vertices) {z : ℂ} (hz : z ∈ U v) : z ∉ sphere c R :=
      fun hm => Set.disjoint_left.mp (hclear v hv) (hsub v (ball_subset_closedBall hz)) (hsphere hm)
    have hfixed (t : unitInterval) (z : ↥D.support) :
        F (t, z) = z ∨ z.val ∉ sphere c R ∧ F (t, z) ∉ sphere c R := by
      rcases hloc t z with he | ⟨v, hv, hz, hto⟩
      · exact Or.inl he
      · exact Or.inr ⟨havoid v hv hz, havoid v hv hto⟩
    exact joinedIn_ball_sdiff_iff_of_homotopy_homeomorph D.isCompact_support
      cuts.isCompact_support E F h0 h1 hfixed hx.2 hy.2
      (hav ⟨hxD, hWext hx.1⟩) (hav ⟨hyD, hWext hy.1⟩)
  · intro v hv x hx hxcut
    obtain ⟨B, hB, hBconn, hBsub, hcover⟩ := hcutStar v hv
    obtain ⟨y, hy, hpath⟩ := exists_joinedIn_sphere_of_local_cover
      cuts.isCompact_support.isClosed hB hBconn hBsub hcover hxcut (mem_closedBall.mp hx)
    have hyext : exterior y := by
      intro w hw hyw
      by_cases heq : v = w
      · subst w
        exact (mem_ball.mp hyw).ne (mem_sphere.mp hy)
      · exact Set.disjoint_left.mp (hdisj' v hv w hw heq)
          (sphere_subset_closedBall hy) (ball_subset_closedBall hyw)
    have hj := hpath.mono inter_subset_left
    have hyD : y ∉ D.support := fun hm => hj.target_mem ((hshared hyext).mp hm)
    let C := (⟨_, y, hyD, rfl⟩ : {C : Set ℂ | ∃ z ∉ D.support,
      connectedComponentIn D.supportᶜ z = C})
    have hyC : y ∈ (e C).val := (hmatch C y ⟨hyD, hyext⟩).mp (mem_connectedComponentIn hyD)
    obtain ⟨z, _, hz⟩ := (e C).property
    have heq : (e C).val = connectedComponentIn cuts.supportᶜ y :=
      hz.symm.trans (connectedComponentIn_eq (hz.symm ▸ hyC))
    exact ⟨y, hy, hyD, hpath, heq.trans hj.connectedComponentIn_eq.symm⟩

/-- Radial cuts of radius below any positive bound match the original and cut
complementary components bijectively. Each matched pair contains a common
point outside the neighborhoods where the support changes. -/
theorem IsEmbedding.exists_diskCuts_complementEquiv (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) {ε : ℝ} (hε : 0 < ε) :
    ∃ (cuts : D.DiskCuts)
      (e : {C : Set ℂ | ∃ z ∉ D.support, connectedComponentIn D.supportᶜ z = C} ≃
        {C : Set ℂ | ∃ z ∉ cuts.support, connectedComponentIn cuts.supportᶜ z = C}),
      (∀ v ∈ G.vertices, cuts.radius v < ε) ∧
      ∀ C, ∃ z ∉ D.support, z ∉ cuts.support ∧
        connectedComponentIn D.supportᶜ z = C.val ∧
        connectedComponentIn cuts.supportᶜ z = (e C).val := by
  obtain ⟨cuts, e, _, _, hsmall, _, _, _, _, _, hcommon, _, _⟩ :=
    h.exists_diskCuts_preserving_frontiers hG hε isClosed_empty (fun _ _ => notMem_empty _)
  exact ⟨cuts, e, fun v hv => (hsmall v hv).1.trans_le (hsmall v hv).2, hcommon⟩

/-- A finite family of small concentric vertex circles has simultaneous labelled
exits. A single cut-complement point in the inner radial disk gives one exit
on each circle. Their angular orders relative to incident contacts agree with
the sample's order in the cut, and the exits join in the original complement
inside every ball in the family that strictly contains their two circles. -/
theorem IsEmbedding.exists_joined_vertex_circle_exits (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) {v : ℕ} (hv : v ∈ G.vertices) :
    ∃ R₀ > (0 : ℝ),
      ∃ x : Ioc (0 : ℝ) R₀ → {d : G.Dart // d.vertex = v} → ℂ,
        (∀ r d, x r d ∈ sphere (D.vertex v) r.val ∩ D.support) ∧
        ∀ {ι : Type*} [Finite ι] (r : ι → Ioc (0 : ℝ) R₀) (ε : ℝ), 0 < ε →
          ∃ cuts : D.DiskCuts,
            (∀ w ∈ G.vertices, cuts.radius w < ε) ∧
            ∀ z ∈ closedBall (D.vertex v) (cuts.radius v), z ∉ cuts.support →
              ∃ y : ι → ℂ,
                (∀ i, y i ∈ sphere (D.vertex v) (r i).val \ D.support) ∧
                (∀ i j k, (r i).val < (r k).val → (r j).val < (r k).val →
                  JoinedIn (ball (D.vertex v) (r k).val \ D.support) (y i) (y j)) ∧
                ∀ i a b, a ≠ b →
                  (sbtw (cuts.direction a.val) ((z - D.vertex v).arg : Real.Angle)
                    (cuts.direction b.val) ↔
                    sbtw ((x (r i) a - D.vertex v).arg : Real.Angle)
                      ((y i - D.vertex v).arg : Real.Angle)
                      ((x (r i) b - D.vertex v).arg : Real.Angle)) := by
  obtain ⟨limit, hlimit, hstar⟩ := h.exists_vertex_star_to_sphere hG hv
  obtain ⟨escape, hescape, hesc⟩ := h.exists_cut_complement_escape_radius hG
  obtain ⟨radius, hpos, hdisj, _⟩ := h.exists_vertex_stars hG
  let R₀ := min limit (min escape (radius v))
  have hlim : R₀ ≤ limit := min_le_left _ _
  have hescLim : R₀ ≤ escape := (min_le_right _ _).trans (min_le_left _ _)
  have hradLim : R₀ ≤ radius v := (min_le_right _ _).trans (min_le_right _ _)
  let Small := Ioc (0 : ℝ) R₀
  have hstars (r : Small) := hstar r.val ⟨r.property.1, r.property.2.trans hlim⟩
  choose x p _ hsphere _ _ _ hsupp _ _ δ hδ hδr _ hcompare using hstars
  have hclear (r : Small) (w : ℕ) (hw : w ∈ G.vertices) :
      D.vertex w ∉ sphere (D.vertex v) r.val := by
    intro hmem
    by_cases he : w = v
    · subst w
      exact r.property.1.ne (by simpa only [dist_self] using mem_sphere.mp hmem)
    · exact Set.disjoint_left.mp (hdisj w hw v hv he) (mem_closedBall_self (hpos w hw).le)
        (closedBall_subset_closedBall (r.property.2.trans hradLim) (sphere_subset_closedBall hmem))
  refine ⟨R₀, lt_min hlimit (lt_min hescape (hpos v hv)), x,
    fun r d => ⟨hsphere r d, hsupp r d ⟨1, (p r d).target⟩⟩, ?_⟩
  intro ι _ r ε hε
  obtain ⟨bound, hbound, hle⟩ := exists_pos_le_finite_family (fun i => δ (r i)) (fun i => hδ (r i))
  let ε' := min ε (min bound escape)
  let K := ⋃ i, sphere (D.vertex v) (r i).val
  have hK : IsClosed K := isClosed_iUnion_of_finite fun _ => isClosed_sphere
  have hKv (w : ℕ) (hw : w ∈ G.vertices) : D.vertex w ∉ K := by
    intro hm
    obtain ⟨i, hi⟩ := mem_iUnion.mp hm
    exact hclear (r i) w hw hi
  obtain ⟨cuts, _, W, ρ, hsmall, _, hKW, hsupport, _, _, _, htransport, _⟩ :=
    h.exists_diskCuts_preserving_frontiers hG (lt_min hε (lt_min hbound hescape)) hK hKv
  have hcut (w : ℕ) (hw : w ∈ G.vertices) : cuts.radius w < ε' :=
    (hsmall w hw).1.trans_le (hsmall w hw).2
  have hcutEsc (w : ℕ) (hw : w ∈ G.vertices) : cuts.radius w ≤ escape :=
    (hcut w hw).le.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨cuts, fun w hw => (hcut w hw).trans_le (min_le_left _ _), ?_⟩
  intro z hz hfree
  have exits (i : ι) : ∃ y ∈ sphere (D.vertex v) (r i).val,
      JoinedIn (cuts.supportᶜ ∩ closedBall (D.vertex v) (r i).val) z y ∧
      ∀ a b, a ≠ b →
        (sbtw (cuts.direction a.val) ((z - D.vertex v).arg : Real.Angle) (cuts.direction b.val) ↔
          sbtw ((x (r i) a - D.vertex v).arg : Real.Angle) ((y - D.vertex v).arg : Real.Angle)
            ((x (r i) b - D.vertex v).arg : Real.Angle)) := by
    have hlt : cuts.radius v < δ (r i) :=
      (hcut v hv).trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (hle i)))
    have hlt' := hlt.trans (hδr (r i))
    obtain ⟨y, hy, hj⟩ := hesc cuts hcutEsc v hv (r i).val
      ((r i).property.2.trans hescLim) z (closedBall_subset_closedBall hlt'.le hz) hfree
    obtain ⟨_, q, hq, hmeet, hqs, hfirst, hradial⟩ := hcompare (r i) cuts hlt
    exact cuts.exists_escape_preserving_contact_order hG hv hlt' q (hsphere (r i)) hq hmeet
      hqs hfirst hradial hz hy (hj.mono inter_subset_left)
  choose y hy hjoin horder using exits
  have hyW (i : ι) : y i ∈ W := hKW (mem_iUnion.mpr ⟨i, hy i⟩)
  have hyD (i : ι) : y i ∉ D.support := by
    intro hm
    have hmem : y i ∈ D.support ∩ W := ⟨hm, hyW i⟩
    rw [hsupport] at hmem
    exact (hjoin i).target_mem.1 hmem.1
  refine ⟨y, fun i => ⟨hy i, hyD i⟩, fun i j k hi hj => ?_, horder⟩
  have hjoin' (s : ι) (hs : (r s).val < (r k).val) :
      JoinedIn (ball (D.vertex v) (r k).val \ cuts.support) z (y s) :=
    (hjoin s).mono fun _ hm => ⟨mem_ball.mpr ((mem_closedBall.mp hm.2).trans_lt hs), hm.1⟩
  have hKk : sphere (D.vertex v) (r k).val ⊆ K :=
    subset_iUnion (fun s => sphere (D.vertex v) (r s).val) k
  have hball (s : ι) (hs : (r s).val < (r k).val) : y s ∈ W ∩ ball (D.vertex v) (r k).val :=
    ⟨hyW s, mem_ball.mpr ((mem_sphere.mp (hy s)).trans_lt hs)⟩
  exact (htransport _ _ hKk _ (hball i hi) (hyD i) _ (hball j hj) (hyD j)).mpr
    ((hjoin' i hi).symm.trans (hjoin' j hj))

private theorem IsEmbedding.exists_diskCuts_access_cutoff (h : D.IsEmbedding)
    {v : ℕ} (hv : v ∈ G.vertices) {x : ℂ} (p : Path (D.vertex v) x)
    (hp : ∀ t : unitInterval, t ≠ 0 → p t ∉ D.support) :
    ∃ δ > (0 : ℝ), ∀ cuts : D.DiskCuts, (∀ w ∈ G.vertices, cuts.radius w < δ) →
      cuts.radius v < dist x (D.vertex v) ∧
      (∀ w ∈ G.vertices, w ≠ v →
        Disjoint (range p) (closedBall (D.vertex w) (cuts.radius w))) := by
  let W : Set ℕ := {w | w ∈ G.vertices ∧ w ≠ v}
  let Z := D.vertex '' W
  have hW : W.Finite := G.vertices.finite_toSet.subset (fun _ hw => hw.1)
  have hZD : Disjoint (range p) Z := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨s, rfl⟩ ⟨w, ⟨hw, hwv⟩, he⟩
    by_cases hs : s = 0
    · rw [hs, p.source] at he
      exact hwv (h.vertices_injective hw hv he)
    · exact hp s hs (Or.inl ⟨w, hw, he⟩)
  obtain ⟨ρ, hρ, hsep⟩ := Metric.exists_pos_forall_lt_edist (isCompact_range p.continuous)
    (hW.image D.vertex).isClosed hZD
  have hx : x ≠ D.vertex v := fun he =>
    hp 1 one_ne_zero (Or.inl ⟨v, hv, he.symm.trans p.target.symm⟩)
  have hρ₀ : 0 < (ρ : ℝ) := by exact_mod_cast hρ
  let δ := min (ρ : ℝ) (dist x (D.vertex v))
  refine ⟨δ, lt_min hρ₀ (dist_pos.mpr hx), fun cuts hcuts =>
    ⟨(hcuts v hv).trans_le (min_le_right _ _), fun w hw hne => ?_⟩⟩
  apply Set.disjoint_left.mpr
  rintro _ ⟨s, rfl⟩ hm
  have hh := hsep (p s) (mem_range_self s) (D.vertex w) (mem_image_of_mem _ ⟨hw, hne⟩)
  rw [edist_nndist, ENNReal.coe_lt_coe] at hh
  have hdist : (ρ : ℝ) < dist (p s) (D.vertex w) := by exact_mod_cast hh
  exact ((hcuts w hw).trans ((min_le_left _ _).trans_lt hdist)).not_ge (mem_closedBall.mp hm)

/-- Once the rotations of all sufficiently small cuts agree, the sector chosen
by an original complement access path is also fixed for sufficiently small cuts.
The same dart is selected even when several sectors border one complement
component. -/
theorem IsEmbedding.exists_stable_access_vertexSector (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) {r : RotationSystem G}
    (hrot : ∀ cuts : D.DiskCuts, (∀ v ∈ G.vertices, cuts.radius v < ε₀) →
      cuts.ClockwiseOrder r)
    (a : G.Dart) {x : ℂ} (p : Path (D.vertex a.vertex) x)
    (hp : ∀ t : unitInterval, t ≠ 0 → p t ∉ D.support) :
    ∃ (ε : ℝ) (d : G.Dart), 0 < ε ∧ ε ≤ ε₀ ∧ d.vertex = a.vertex ∧
      (∃ P : D.DiskCuts, ∀ v ∈ G.vertices, P.radius v < ε) ∧
      ∀ Q : D.DiskCuts, (∀ v ∈ G.vertices, Q.radius v < ε) →
        ∃ t : unitInterval, p t ∈ sphere (D.vertex a.vertex) (Q.radius a.vertex) ∧
          (∀ u : unitInterval, t < u → Q.radius a.vertex < dist (p u) (D.vertex a.vertex)) ∧
          (∀ s ∈ Ioc (0 : ℝ) 1,
            JoinedIn Q.supportᶜ x (AffineMap.lineMap (D.vertex a.vertex) (p t) s)) ∧
          Q.InVertexSector r d ((p t - D.vertex a.vertex).arg : Real.Angle) := by
  let T := {b : G.Dart // b.vertex = a.vertex ∧ r.rotate b ≠ b}
  have hvert (b : T) : (r.rotate b.val).vertex = a.vertex :=
    (r.vertex_rotate b.val).trans b.property.1
  let q (b : T) : Path (D.vertex (r.rotate b.val).vertex) x :=
    p.cast (congrArg D.vertex (hvert b)) rfl
  have hdata (b : T) := h.exists_stable_access_contact_order
    (vertex_mem hG (r.rotate b.val)) (r.vertex_rotate b.val) b.property.2 (q b)
    (by simpa only [q, Path.cast_coe] using hp)
  choose radius hpos hstable using hdata
  obtain ⟨δ, hδ, hδle⟩ := exists_pos_le_finite_family radius hpos
  obtain ⟨η, hη, hcompat⟩ := h.exists_diskCuts_access_cutoff (vertex_mem hG a) p hp
  let ε := min ε₀ (min η δ)
  have hε : 0 < ε := lt_min hε₀ (lt_min hη hδ)
  have hεle : ε ≤ ε₀ := min_le_left _ _
  have hεη : ε ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have hεδ : ε ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨P, _, hP, _⟩ := h.exists_diskCuts_complementEquiv hG hε
  have haccess (Q : D.DiskCuts) (hQ : ∀ v ∈ G.vertices, Q.radius v < ε) :=
    Q.exists_access_vertexSector h hG (hrot Q (fun v hv => (hQ v hv).trans_le hεle))
      a p hp
      (hcompat Q (fun v hv => (hQ v hv).trans_le hεη)).1
      (hcompat Q (fun v hv => (hQ v hv).trans_le hεη)).2
  obtain ⟨s, hs, hsAfter, _, d, ⟨hd, hsSector⟩, _⟩ := haccess P hP
  refine ⟨ε, d, hε, hεle, hd, ⟨P, hP⟩, fun Q hQ => ?_⟩
  obtain ⟨t, ht, htAfter, htRay, e, ⟨he, htSector⟩, _⟩ := haccess Q hQ
  refine ⟨t, ht, htAfter, htRay, ?_⟩
  by_cases hleaf : r.rotate d = d
  · have heq := ((r.sameCycle_iff d e).2 (hd.trans he.symm)).eq_of_left hleaf
    simpa only [← heq] using htSector
  · let b : T := ⟨d, hd, hleaf⟩
    have hbound (R : D.DiskCuts) (hR : ∀ v ∈ G.vertices, R.radius v < ε) :
        R.radius (r.rotate b.val).vertex < radius b :=
      (hR _ (vertex_mem hG _)).trans_le (hεδ.trans (hδle b))
    have ho := hstable b P Q (hbound P hP) (hbound Q hQ) s t
      (by simpa only [q, Path.cast_coe, hvert] using hs)
      (by simpa only [q, Path.cast_coe, hvert] using hsAfter)
      (by simpa only [q, Path.cast_coe, hvert] using ht)
      (by simpa only [q, Path.cast_coe, hvert] using htAfter)
    rw [DiskCuts.InVertexSector, ite_eq_right hleaf] at hsSector ⊢
    have hvd := (r.vertex_rotate d).trans hd
    exact (by simpa only [q, Path.cast_coe, b, hvd] using ho :
      sbtw (P.direction (r.rotate d)) ((p s - D.vertex a.vertex).arg : Real.Angle)
          (P.direction d) ↔
        sbtw (Q.direction (r.rotate d)) ((p t - D.vertex a.vertex).arg : Real.Angle)
          (Q.direction d)).mp hsSector

/-- One radius bound fixes the sector labels of every path in a finite family
of complement accesses. Every cut below the bound also retains the connections
from the access targets to the corresponding inward rays. -/
theorem IsEmbedding.exists_stable_access_vertexSectors (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) {r : RotationSystem G}
    (hrot : ∀ cuts : D.DiskCuts, (∀ v ∈ G.vertices, cuts.radius v < ε₀) →
      cuts.ClockwiseOrder r)
    {ι : Type*} [Finite ι] (a : ι → G.Dart) {x : ι → ℂ}
    (p : ∀ i, Path (D.vertex (a i).vertex) (x i))
    (hp : ∀ i (t : unitInterval), t ≠ 0 → p i t ∉ D.support) :
    ∃ (ε : ℝ) (d : ι → G.Dart), 0 < ε ∧ ε ≤ ε₀ ∧ (∀ i, (d i).vertex = (a i).vertex) ∧
      ∀ Q : D.DiskCuts, (∀ v ∈ G.vertices, Q.radius v < ε) →
        ∀ i, ∃ t : unitInterval, p i t ∈ sphere (D.vertex (a i).vertex) (Q.radius (a i).vertex) ∧
          (∀ u : unitInterval, t < u →
            Q.radius (a i).vertex < dist (p i u) (D.vertex (a i).vertex)) ∧
          (∀ s ∈ Ioc (0 : ℝ) 1,
            JoinedIn Q.supportᶜ (x i) (AffineMap.lineMap (D.vertex (a i).vertex) (p i t) s)) ∧
          Q.InVertexSector r (d i) ((p i t - D.vertex (a i).vertex).arg : Real.Angle) := by
  have hi (i : ι) := h.exists_stable_access_vertexSector hG hε₀ hrot (a i) (p i) (hp i)
  choose radius d hpos _ hv _ hsector using hi
  obtain ⟨δ, hδ, hle⟩ := exists_pos_le_finite_family radius hpos
  refine ⟨min ε₀ δ, d, lt_min hε₀ hδ, min_le_left _ _, hv, fun Q hQ i => ?_⟩
  exact hsector i Q (fun v hv => (hQ v hv).trans_le ((min_le_right _ _).trans (hle i)))

end Cslib.Complexity.Graph.ContinuousDrawing
