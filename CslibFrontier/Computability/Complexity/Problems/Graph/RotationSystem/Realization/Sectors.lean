/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.Basic
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.IntervalOrder

/-!
# Empty geometric sectors of a literal clockwise realization

The inverse rotation successor is the next counterclockwise outgoing germ. The open
sector between these germs contains no other incident germ, at every finite degree.
-/

public section

namespace Cslib.Complexity.Graph.PolygonalDrawing

/-- Literal clockwise realization makes the inverse-rotation sector empty. -/
theorem Realizes.not_sbtw_inverse_rotate {G : Graph} {D : PolygonalDrawing G}
    {r : RotationSystem G} (hR : D.Realizes r) (d e : Dart G)
    (hvertex : e.vertex = d.vertex) (hed : e ≠ d) (heprev : e ≠ r.rotate.symm d) :
    ¬sbtw (D.direction d) (D.direction e) (D.direction (r.rotate.symm d)) := by
  classical
  set a := r.rotate.symm d
  have hrotate : r.rotate a = d := r.rotate.apply_symm_apply d
  have hav : a.vertex = d.vertex := by rw [← hrotate, r.vertex_rotate]
  by_cases had : a = d
  · rw [had]
    exact sbtw_irrefl_left_right
  intro h
  have hmem := (hR.clockwise a e d (hav.trans hvertex.symm) hvertex heprev.symm hed had).mp h
  exact (r.rotate_eq_iff_no_intermediate a d hav had).mp hrotate
    e (hvertex.trans hav.symm) heprev hed hmem

end Cslib.Complexity.Graph.PolygonalDrawing
