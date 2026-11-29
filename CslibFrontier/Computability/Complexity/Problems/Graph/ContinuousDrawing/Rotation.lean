/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.Polygonal
public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.Equivalence
import CslibFrontier.Foundations.Geometry.Polygonal.CircleGaps
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Finset.Max

/-!
# Rotations read from round vertex-disk contacts

A rotation has numerical genus zero exactly when it is the clockwise order of the
disk contacts of some continuous embedding. In one direction a polygonal embedding
gives continuous paths with cuts on its outgoing segments. In the other direction a
polygonal replacement has the same outgoing directions as the given disk contacts.
-/

public section

namespace Cslib.Complexity.Graph.ContinuousDrawing.DiskCuts

open Cslib.Polygonal Set

variable {G : Graph} {D : ContinuousDrawing G}

/-- The direction from a declared endpoint to its disk contact. -/
@[expose] noncomputable def direction (cuts : D.DiskCuts) (d : G.Dart) : Real.Angle :=
  (cuts.contact d - D.vertex d.vertex).arg

/-- The literal clockwise betweenness of disk contacts agrees with the rotation. -/
@[expose] def ClockwiseOrder (cuts : D.DiskCuts) (r : RotationSystem G) : Prop :=
  ∀ a b c : G.Dart, a.vertex = b.vertex → b.vertex = c.vertex →
    a ≠ b → b ≠ c → a ≠ c →
      (sbtw (cuts.direction c) (cuts.direction b) (cuts.direction a) ↔
        b ∈ r.rotationInterval a c)

/-- A positive multiple of the disk contact vector has the same direction. -/
theorem direction_eq_of_germ_eq (cuts : D.DiskCuts) {P : PolygonalDrawing G}
    (hg : ∀ d, P.germ d = (1 / 4 : ℝ) • (cuts.contact d - D.vertex d.vertex))
    (d : G.Dart) : P.direction d = cuts.direction d := by
  rw [PolygonalDrawing.direction, hg, direction, Complex.real_smul,
    Complex.arg_ofReal_mul (by norm_num : (0 : ℝ) < 1 / 4)]

/-- A contact along a positive fraction of an outgoing segment has its direction. -/
theorem direction_eq_of_contact_eq {P : PolygonalDrawing G} (cuts : P.toContinuousDrawing.DiskCuts)
    (hc : ∀ d : G.Dart, ∃ u ∈ Set.Ioo (0 : ℝ) 1, cuts.contact d = P.vertex d.vertex + u • P.germ d)
    (d : G.Dart) : P.direction d = cuts.direction d := by
  obtain ⟨u, hu, he⟩ := hc d
  rw [direction, PolygonalDrawing.toContinuousDrawing_vertex, he, add_sub_cancel_left,
    PolygonalDrawing.direction, Complex.real_smul, Complex.arg_ofReal_mul hu.1]

/-- A polygonal embedding with the protected radial germs realizes exactly the
rotations with the clockwise order of the disk contacts. -/
theorem clockwiseOrder_iff_realizes_of_germ_eq (cuts : D.DiskCuts) {P : PolygonalDrawing G}
    (hP : P.IsEmbedding) {r : RotationSystem G}
    (hg : ∀ d, P.germ d = (1 / 4 : ℝ) • (cuts.contact d - D.vertex d.vertex)) :
    cuts.ClockwiseOrder r ↔ P.Realizes r := by
  have hdir := cuts.direction_eq_of_germ_eq hg
  refine ⟨fun hclock => ⟨hP.germ_ne_zero, hP.directions_injective, ?_⟩, fun hR => ?_⟩
  · simpa only [ClockwiseOrder, hdir] using hclock
  · simpa only [ClockwiseOrder, hdir] using hR.clockwise

/-- Every set of disk cuts of a continuous embedding gives a numerical genus-zero rotation
with the same clockwise order. -/
theorem exists_rotation (cuts : D.DiskCuts) (hD : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) :
    ∃ r : RotationSystem G, r.NumericalGenusZero ∧ cuts.ClockwiseOrder r := by
  obtain ⟨P, hP, _, hg, _⟩ :=
    cuts.exists_polygonal_embedding hD hG isClosed_empty disjoint_bot_right
  exact ⟨hP.rotation, hP.numericalGenusZero hG hP.realizes_rotation,
    (cuts.clockwiseOrder_iff_realizes_of_germ_eq hP hg).mpr hP.realizes_rotation⟩

/-- An angle lies in the open sector immediately clockwise of the given dart.
At a leaf the sector consists of every direction other than the outgoing ray. -/
@[expose] def InVertexSector (cuts : D.DiskCuts) (r : RotationSystem G) (d : G.Dart)
    (θ : Real.Angle) : Prop :=
  if r.rotate d = d then θ ≠ cuts.direction d
  else sbtw (cuts.direction (r.rotate d)) θ (cuts.direction d)

/-- Every direction away from the incident rays belongs to exactly one
open sector at a vertex with an outgoing dart. -/
theorem existsUnique_vertexSector (cuts : D.DiskCuts)
    (hD : D.IsEmbedding)
    {r : RotationSystem G} (hR : cuts.ClockwiseOrder r) (a : G.Dart) {θ : Real.Angle}
    (hθ : ∀ d : G.Dart, d.vertex = a.vertex → θ ≠ cuts.direction d) :
    ∃! d : G.Dart, d.vertex = a.vertex ∧ cuts.InVertexSector r d θ := by
  classical
  let V := {d : G.Dart // d.vertex = a.vertex}
  let _ : Fintype V := Fintype.ofFinite V
  let L (d : V) := toIcoMod Real.two_pi_pos θ.toReal (cuts.direction d.val).toReal
  have hLangle (d : V) : (L d : Real.Angle) = cuts.direction d.val :=
    (Real.Angle.coe_toIcoMod _ _).trans (Real.Angle.coe_toReal _)
  have hL (d : V) : L d ∈ Ioo θ.toReal (θ.toReal + 2 * Real.pi) := by
    have hm := toIcoMod_mem_Ico Real.two_pi_pos θ.toReal (cuts.direction d.val).toReal
    refine ⟨hm.1.lt_of_ne ?_, hm.2⟩
    intro he
    exact hθ d.val d.property ((Real.Angle.coe_toReal θ).symm.trans
      ((congrArg (fun s : ℝ => (s : Real.Angle)) he).trans (hLangle d)))
  have hLinj : Function.Injective L := by
    intro d e he
    have ha : cuts.direction d.val = cuts.direction e.val :=
      (hLangle d).symm.trans ((congrArg (fun s : ℝ => (s : Real.Angle)) he).trans (hLangle e))
    have hv (b : V) : ‖cuts.contact b.val - D.vertex a.vertex‖ = cuts.radius a.vertex := by
      simpa only [dist_eq_norm, b.property] using Metric.mem_sphere.mp
        (cuts.contact_mem_sphere b.val)
    have hang := congrArg Real.Angle.toReal ha
    simp only [direction, d.property, e.property, Complex.arg_coe_angle_toReal_eq_arg] at hang
    exact Subtype.ext (cuts.contact_injective hD
      (sub_left_inj.mp (Complex.ext_norm_arg ((hv d).trans (hv e).symm) hang)))
  have hV : (Finset.univ : Finset V).Nonempty := ⟨⟨a, rfl⟩, Finset.mem_univ _⟩
  obtain ⟨lo, _, hlo⟩ := Finset.exists_min_image Finset.univ L hV
  obtain ⟨hi, _, hhi⟩ := Finset.exists_max_image Finset.univ L hV
  have hmin (d : V) : L lo ≤ L d := hlo d (Finset.mem_univ d)
  have hmax (d : V) : L d ≤ L hi := hhi d (Finset.mem_univ d)
  have hspan (d e : V) : L d - L e < 2 * Real.pi := by linarith [(hL d).2, (hL e).1]
  have hrot : r.rotate lo.val = hi.val := by
    by_cases he : lo.val = hi.val
    · let w : V := ⟨r.rotate lo.val, (r.vertex_rotate lo.val).trans lo.property⟩
      have hle : L hi ≤ L w := (congrArg L (Subtype.ext he : lo = hi)).symm.le.trans (hmin w)
      exact congrArg Subtype.val (hLinj (le_antisymm (hmax w) hle))
    · have hv := lo.property.trans hi.property.symm
      apply (r.rotate_eq_iff_no_intermediate lo.val hi.val hv he).2
      intro d hd hda hdb hmem
      let q : V := ⟨d, hd.trans lo.property⟩
      have hlt₁ : L lo < L q := (hmin q).lt_of_ne (fun h =>
        hda (congrArg Subtype.val (hLinj h).symm))
      have hlt₂ : L q < L hi := (hmax q).lt_of_ne (fun h =>
        hdb (congrArg Subtype.val (hLinj h)))
      have horder :
          sbtw (cuts.direction lo.val) (cuts.direction q.val) (cuts.direction hi.val) := by
        simpa only [hLangle] using sbtw_angle_of_lt_of_span_lt hlt₁ hlt₂ (hspan hi lo)
      exact horder.not_sbtw ((hR lo.val q.val hi.val hd.symm
        (q.property.trans hi.property.symm) hda.symm hdb he).2 hmem)
  refine ⟨lo.val, ⟨lo.property, ?_⟩, fun d hd => ?_⟩
  · by_cases he : hi.val = lo.val
    · rw [DiskCuts.InVertexSector, ite_eq_left (hrot.trans he)]
      exact hθ _ lo.property
    · rw [DiskCuts.InVertexSector, ite_eq_right (fun hh => he (hrot.symm.trans hh)), hrot]
      have ht := (hmin hi).lt_of_ne (fun hh => he (congrArg Subtype.val (hLinj hh).symm))
      have hs := ((sbtw_angle_cut_iff_lt (hL lo) (hL hi)).2 ht).cyclic_right
      -- The cut is between the largest and smallest lifts in the cyclic order.
      simpa only [hLangle, Real.Angle.coe_toReal] using hs
  · let d' : V := ⟨d, hd.1⟩
    let w : V := ⟨r.rotate d, (r.vertex_rotate d).trans hd.1⟩
    by_cases hfixed : r.rotate d = d
    · exact ((r.sameCycle_iff d lo.val).2 (hd.1.trans lo.property.symm)).eq_of_left hfixed
    · have hs := hd.2
      rw [DiskCuts.InVertexSector, ite_eq_right hfixed] at hs
      have hlt : L d' < L w := (sbtw_angle_cut_iff_lt (hL d') (hL w)).1 (by
        rw [Real.Angle.coe_toReal, hLangle, hLangle]
        exact hs.cyclic_left)
      by_contra hne
      have hlt₀ : L lo < L d' := (hmin d').lt_of_ne (fun h =>
        hne (congrArg Subtype.val (hLinj h).symm))
      have hne' : lo.val ≠ r.rotate d := fun h =>
        (hlt₀.trans hlt).ne (congrArg L (Subtype.ext h : lo = w))
      have horder :
          sbtw (cuts.direction w.val) (cuts.direction lo.val) (cuts.direction d'.val) := by
        simpa only [hLangle] using
          (sbtw_angle_of_lt_of_span_lt hlt₀ hlt (hspan w lo)).cyclic_right
      have hinter := (hR d lo.val (r.rotate d) (hd.1.trans lo.property.symm)
        (lo.property.trans w.property.symm) hne hne' (Ne.symm hfixed)).1 horder
      exact ((r.rotate_eq_iff_no_intermediate d (r.rotate d) (r.vertex_rotate d).symm
        (Ne.symm hfixed)).1 rfl lo.val (lo.property.trans hd.1.symm) (fun h => hne h.symm) hne'
          hinter)

/-- The oriented face successor crosses the empty angular gap from the reversed
incoming ray to the outgoing ray. A turn at a leaf has one ray and a full turn
of complement directions. -/
theorem faceNext_eq_and_inVertexSector_iff (cuts : D.DiskCuts)
    {r : RotationSystem G} (hR : cuts.ClockwiseOrder r)
    {a b : G.Dart} {θ : Real.Angle} (hvertex : a.reverse.vertex = b.vertex) :
    r.faceNext a = b ∧ cuts.InVertexSector r b θ ↔
      if a.reverse = b then
        (∀ c : G.Dart, c.vertex = b.vertex → c = b) ∧ θ ≠ cuts.direction b
      else
        sbtw (cuts.direction a.reverse) θ (cuts.direction b) ∧
          ∀ c : G.Dart, c.vertex = b.vertex →
            ¬ sbtw (cuts.direction a.reverse) (cuts.direction c) (cuts.direction b) := by
  have hstep : r.faceNext a = b ↔ r.rotate b = a.reverse := by
    change r.rotate.symm a.reverse = b ↔ r.rotate b = a.reverse
    constructor
    · intro he
      simpa only [Equiv.apply_symm_apply] using (congrArg r.rotate he).symm
    · intro he
      exact r.rotate.injective ((r.rotate.apply_symm_apply a.reverse).trans he.symm)
  rw [hstep]
  by_cases hleaf : a.reverse = b
  · rw [ite_eq_left hleaf]
    constructor
    · rintro ⟨hrot, hsector⟩
      have hfixed := hrot.trans hleaf
      rw [InVertexSector, ite_eq_left hfixed] at hsector
      exact ⟨fun c hc => (((r.sameCycle_iff b c).2 hc.symm).eq_of_left hfixed).symm, hsector⟩
    · rintro ⟨hall, hangle⟩
      have hfixed := hall (r.rotate b) (r.vertex_rotate b)
      exact ⟨hfixed.trans hleaf.symm, by rwa [InVertexSector, ite_eq_left hfixed]⟩
  · rw [ite_eq_right hleaf]
    have hstep' := r.rotate_eq_iff_no_intermediate b a.reverse hvertex.symm (Ne.symm hleaf)
    have hbetween (c : G.Dart) (hc : c.vertex = b.vertex) (hcb : c ≠ b) (hca : c ≠ a.reverse) :=
      hR b c a.reverse hc.symm (hc.trans hvertex.symm) hcb.symm hca (Ne.symm hleaf)
    constructor
    · rintro ⟨hrot, hsector⟩
      have hmove : r.rotate b ≠ b := fun he => hleaf (hrot.symm.trans he)
      rw [InVertexSector, ite_eq_right hmove, hrot] at hsector
      refine ⟨hsector, fun c hc hangle => ?_⟩
      have hcb : c ≠ b := fun he => sbtw_irrefl_right (he ▸ hangle)
      have hca : c ≠ a.reverse := fun he => sbtw_irrefl_left (he ▸ hangle)
      exact hstep'.1 hrot c hc hcb hca ((hbetween c hc hcb hca).1 hangle)
    · rintro ⟨hangle, hgap⟩
      have hrot := hstep'.2 fun c hc hcb hca hm => hgap c hc ((hbetween c hc hcb hca).2 hm)
      have hmove : r.rotate b ≠ b := fun he => hleaf (hrot.symm.trans he)
      exact ⟨hrot, by rwa [InVertexSector, ite_eq_right hmove, hrot]⟩

/-- A complement access path from a vertex has a unique sector at its last contact
with the vertex circle. The inward ray at that contact joins the path's target
in the cut complement. -/
theorem exists_access_vertexSector (cuts : D.DiskCuts)
    (hD : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {r : RotationSystem G} (hR : cuts.ClockwiseOrder r) (a : G.Dart) {x : ℂ}
    (p : Path (D.vertex a.vertex) x) (hp : ∀ t : unitInterval, t ≠ 0 → p t ∉ D.support)
    (hfar : cuts.radius a.vertex < dist x (D.vertex a.vertex))
    (hclear : ∀ v ∈ G.vertices, v ≠ a.vertex →
      Disjoint (range p) (Metric.closedBall (D.vertex v) (cuts.radius v))) :
    ∃ t : unitInterval, p t ∈ Metric.sphere (D.vertex a.vertex) (cuts.radius a.vertex) ∧
      (∀ u : unitInterval, t < u → cuts.radius a.vertex < dist (p u) (D.vertex a.vertex)) ∧
      (∀ s ∈ Ioc (0 : ℝ) 1,
        JoinedIn cuts.supportᶜ x (AffineMap.lineMap (D.vertex a.vertex) (p t) s)) ∧
      ∃! d : G.Dart, d.vertex = a.vertex ∧
        cuts.InVertexSector r d ((p t - D.vertex a.vertex).arg : Real.Angle) := by
  have hv := RotationSystem.vertex_mem hG a
  obtain ⟨t, ht, hpost, hray⟩ := cuts.exists_last_contact_with_access_ray hG hv p hp hfar hclear
  let z := D.vertex a.vertex
  let θ : ℝ := (p t - z).arg
  have htNorm : ‖p t - z‖ = cuts.radius a.vertex :=
    (dist_eq_norm _ _).symm.trans (Metric.mem_sphere.mp ht)
  have hθ (b : G.Dart) (hb : b.vertex = a.vertex) : (θ : Real.Angle) ≠ cuts.direction b := by
    intro he
    have hnorm : ‖cuts.contact b - z‖ = cuts.radius a.vertex := by
      simpa only [hb, z, dist_eq_norm] using Metric.mem_sphere.mp (cuts.contact_mem_sphere b)
    have hang := congrArg Real.Angle.toReal he
    simp only [DiskCuts.direction, hb, z, θ, Complex.arg_coe_angle_toReal_eq_arg] at hang
    have hbSupport : cuts.contact b ∈ cuts.support :=
      Or.inr (mem_iUnion.mpr ⟨b, right_mem_segment ℝ _ _⟩)
    have hsame : p t = cuts.contact b :=
      sub_left_inj.mp (Complex.ext_norm_arg (htNorm.trans hnorm.symm) hang)
    have hdisj := (hray 1 ⟨zero_lt_one, le_rfl⟩).target_mem
    rw [AffineMap.lineMap_apply_one, hsame] at hdisj
    exact hdisj hbSupport
  exact ⟨t, ht, hpost, hray, cuts.existsUnique_vertexSector hD hR a hθ⟩

end Cslib.Complexity.Graph.ContinuousDrawing.DiskCuts

namespace Cslib.Complexity.Graph.RotationSystem

/-- Numerical genus zero is equivalent to realization by the clockwise order of
round disk contacts in a continuous embedding. -/
theorem numericalGenusZero_iff_exists_continuous_diskCuts {G : Graph} (r : RotationSystem G)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) :
    r.NumericalGenusZero ↔ ∃ (D : ContinuousDrawing G) (_ : D.IsEmbedding) (cuts : D.DiskCuts),
      cuts.ClockwiseOrder r := by
  constructor
  · intro h
    obtain ⟨P, hP, hR⟩ := r.exists_polygonalDrawing hG h
    obtain ⟨cuts, hcontact, _⟩ := hP.exists_diskCuts_along_germs hG
    exact ⟨P.toContinuousDrawing, hP.toContinuousDrawing, cuts, by
      simpa only [ContinuousDrawing.DiskCuts.ClockwiseOrder,
        cuts.direction_eq_of_contact_eq hcontact] using hR.clockwise⟩
  · rintro ⟨D, hD, cuts, hclock⟩
    obtain ⟨s, hs, hsclock⟩ := cuts.exists_rotation hD hG
    have hrot : r.rotate = s.rotate := by
      apply Equiv.ext
      intro a
      exact r.rotate_eq_of_same_incident_intervals s a (fun b c hab hbc hnab hnbc hnac =>
        (hclock a b c hab hbc hnab hnbc hnac).symm.trans (hsclock a b c hab hbc hnab hnbc hnac))
    have heq : r = s := by
      cases r
      cases s
      cases hrot
      rfl
    exact heq.symm ▸ hs

end Cslib.Complexity.Graph.RotationSystem
