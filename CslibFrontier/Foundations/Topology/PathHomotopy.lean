/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Topology.Subpath

/-!
# Path homotopies confined to a range

A concatenation of three successive subpaths is homotopic to the direct
subpath through the range of the original path.
-/

public section

/-- Three consecutive subpaths are homotopic rel endpoints to the direct subpath
through the range of the original path. -/
theorem Path.exists_homotopy_three_subpaths {X : Type*} [TopologicalSpace X]
    {a b : X} (p : Path a b) (s t u v : unitInterval) :
    ∃ H : (((p.subpath s t).trans (p.subpath t u)).trans (p.subpath u v)).Homotopy
        (p.subpath s v),
      Set.range H ⊆ Set.range p := by
  let f (w : unitInterval) : ↥(Set.range p) := ⟨p w, Set.mem_range_self w⟩
  let q : Path (f 0) (f 1) := ⟨⟨f, p.continuous.subtype_mk _⟩, rfl, rfl⟩
  let j : C(↥(Set.range p), X) := ⟨Subtype.val, continuous_subtypeVal⟩
  let J := ((Path.Homotopy.subpathTransSubpath q s t u).hcomp
    (Path.Homotopy.refl (q.subpath u v))).trans (Path.Homotopy.subpathTransSubpath q s u v)
  have h₀ : (((q.subpath s t).trans (q.subpath t u)).trans (q.subpath u v)).map j.continuous =
      ((p.subpath s t).trans (p.subpath t u)).trans (p.subpath u v) := by
    rw [Path.map_trans, Path.map_trans]
    rfl
  refine ⟨(J.map j).cast h₀ rfl, ?_⟩
  rintro _ ⟨w, rfl⟩
  exact (J w).property
