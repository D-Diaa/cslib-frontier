/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Order.IntermediateValue

/-!
# A path lies in one connected component

Two points joined inside a set have the same relative connected component.
-/

public section

/-- Points joined by a path staying in a set have the same relative connected component. -/
theorem JoinedIn.connectedComponentIn_eq {X : Type*} [TopologicalSpace X]
    {U : Set X} {x y : X} (h : JoinedIn U x y) :
    connectedComponentIn U x = connectedComponentIn U y := by
  let _ : PreconnectedSpace unitInterval := Subtype.preconnectedSpace isPreconnected_Icc
  let γ := h.somePath
  exact _root_.connectedComponentIn_eq
    ((isPreconnected_range γ.continuous).subset_connectedComponentIn
      ⟨0, γ.source⟩ (Set.range_subset_iff.mpr h.somePath_mem) ⟨1, γ.target⟩)
