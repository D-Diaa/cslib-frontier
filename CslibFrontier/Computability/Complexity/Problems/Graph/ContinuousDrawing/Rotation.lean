/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.Polygonal
public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.Equivalence
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Rotations read from round vertex-disk contacts

A rotation has numerical genus zero exactly when it is the clockwise order of the
disk contacts of some continuous embedding. In one direction a polygonal embedding
gives continuous paths with cuts on its outgoing segments. In the other direction a
polygonal replacement has the same outgoing directions as the given disk contacts.
-/

public section

namespace Cslib.Complexity.Graph.ContinuousDrawing.DiskCuts

variable {G : Graph} {D : ContinuousDrawing G}

/-- The direction from a declared endpoint to its disk contact. -/
@[expose] noncomputable def direction (cuts : D.DiskCuts) (d : G.Dart) : Real.Angle :=
  (cuts.contact d - D.vertex d.vertex).arg

end Cslib.Complexity.Graph.ContinuousDrawing.DiskCuts

namespace Cslib.Complexity.Graph.RotationSystem

/-- Numerical genus zero is equivalent to realization by the clockwise order of
round disk contacts in a continuous embedding. -/
theorem numericalGenusZero_iff_exists_continuous_diskCuts {G : Graph} (r : RotationSystem G)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) :
    r.NumericalGenusZero ↔ ∃ (D : ContinuousDrawing G) (_ : D.IsEmbedding) (cuts : D.DiskCuts),
      ∀ a b c : G.Dart, a.vertex = b.vertex → b.vertex = c.vertex →
        a ≠ b → b ≠ c → a ≠ c →
          (sbtw (cuts.direction c) (cuts.direction b) (cuts.direction a) ↔
            b ∈ r.rotationInterval a c) := by
  constructor
  · intro h
    obtain ⟨P, hP, hR⟩ := r.exists_polygonalDrawing hG h
    obtain ⟨cuts, hcontact⟩ := hP.exists_diskCuts_along_germs hG
    have hdir (d : G.Dart) : cuts.direction d = P.direction d := by
      obtain ⟨u, hu, he⟩ := hcontact d
      rw [ContinuousDrawing.DiskCuts.direction, PolygonalDrawing.toContinuousDrawing_vertex,
        he, add_sub_cancel_left, PolygonalDrawing.direction, Complex.real_smul,
        Complex.arg_ofReal_mul hu.1]
    exact ⟨P.toContinuousDrawing, hP.toContinuousDrawing, cuts, by
      simpa only [hdir] using hR.clockwise⟩
  · rintro ⟨D, hD, cuts, hclock⟩
    obtain ⟨P, hP, _, hg⟩ := cuts.exists_polygonal_embedding hD hG
    have hdir (d : G.Dart) : P.direction d = cuts.direction d := by
      rw [PolygonalDrawing.direction, hg, ContinuousDrawing.DiskCuts.direction,
        Complex.real_smul, Complex.arg_ofReal_mul (by norm_num : (0 : ℝ) < 1 / 4)]
    exact hP.numericalGenusZero hG ⟨hP.germ_ne_zero, hP.directions_injective, by
      simpa only [hdir] using hclock⟩

end Cslib.Complexity.Graph.RotationSystem
