/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Topology.Connected.PathConnected
import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Subpath
import Mathlib.Topology.Order.IntermediateValue

/-!
# A path lies in one connected component

Two points joined inside a set have the same relative connected component.
A path entering a closed set has a first contact time. Its prefix in the
complement reaches every neighborhood of that contact.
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

/-- Points joined by a path staying in a set have the same relative connected component. -/
theorem JoinedIn.connectedComponentIn_eq {X : Type*} [TopologicalSpace X]
    {U : Set X} {x y : X} (h : JoinedIn U x y) :
    connectedComponentIn U x = connectedComponentIn U y := by
  let _ : PreconnectedSpace unitInterval := Subtype.preconnectedSpace isPreconnected_Icc
  let γ := h.somePath
  exact _root_.connectedComponentIn_eq
    ((isPreconnected_range γ.continuous).subset_connectedComponentIn
      ⟨0, γ.source⟩ (Set.range_subset_iff.mpr h.somePath_mem) ⟨1, γ.target⟩)


/-- In an open set of a locally path-connected space, two points are joined
within the set exactly when their relative connected components agree. -/
theorem IsOpen.joinedIn_iff_connectedComponentIn_eq {X : Type*}
    [TopologicalSpace X] [LocallyPathConnectedSpace X] {U : Set X} (hU : IsOpen U)
    {x y : X} (hx : x ∈ U) (hy : y ∈ U) :
    JoinedIn U x y ↔ connectedComponentIn U x = connectedComponentIn U y := by
  refine ⟨JoinedIn.connectedComponentIn_eq, fun he => ?_⟩
  have hp := hU.connectedComponentIn.isConnected_iff_isPathConnected.mp
    (isConnected_connectedComponentIn_iff.mpr hx)
  exact (hp.joinedIn x (mem_connectedComponentIn hx) y
    (he.symm ▸ mem_connectedComponentIn hy)).mono (connectedComponentIn_subset _ _)

open Set in
/-- If two open sets have a common set of component representatives and agree on
which pairs of representatives can be joined, their components correspond bijectively.
Matched components share a representative and contain the same representatives. -/
theorem IsOpen.exists_componentEquiv_of_shared_points {X : Type*} [TopologicalSpace X]
    [LocallyPathConnectedSpace X] {A B S : Set X} (hA : IsOpen A) (hB : IsOpen B)
    (hsA : S ⊆ A) (hsB : S ⊆ B)
    (hcoverA : ∀ x ∈ A, ∃ y ∈ S, JoinedIn A x y)
    (hcoverB : ∀ x ∈ B, ∃ y ∈ S, JoinedIn B x y)
    (hjoin : ∀ x ∈ S, ∀ y ∈ S, JoinedIn A x y ↔ JoinedIn B x y) :
    ∃ E : {C : Set X | ∃ z ∈ A, connectedComponentIn A z = C} ≃
        {C : Set X | ∃ z ∈ B, connectedComponentIn B z = C},
      (∀ C, ∃ z ∈ S, connectedComponentIn A z = C.val ∧
        connectedComponentIn B z = (E C).val) ∧
      ∀ C, ∀ z ∈ S, z ∈ C.val ↔ z ∈ (E C).val := by
  let CA := {C : Set X | ∃ z ∈ A, connectedComponentIn A z = C}
  let CB := {C : Set X | ∃ z ∈ B, connectedComponentIn B z = C}
  have hp (c : CA) : ∃ z ∈ S, connectedComponentIn A z = c.val := by
    obtain ⟨x, hx, he⟩ := c.property
    obtain ⟨z, hz, hj⟩ := hcoverA x hx
    exact ⟨z, hz, hj.connectedComponentIn_eq.symm.trans he⟩
  choose p hpS hpA using hp
  let f (c : CA) : CB := ⟨_, p c, hsB (hpS c), rfl⟩
  have heqA (x y : X) (hx : x ∈ S) (hy : y ∈ S) :=
    hA.joinedIn_iff_connectedComponentIn_eq (hsA hx) (hsA hy)
  have heqB (x y : X) (hx : x ∈ S) (hy : y ∈ S) :=
    hB.joinedIn_iff_connectedComponentIn_eq (hsB hx) (hsB hy)
  have hinj : Function.Injective f := by
    intro a b he
    have hBj := (heqB (p a) (p b) (hpS a) (hpS b)).mpr (congrArg Subtype.val he)
    have hAj := (hjoin (p a) (hpS a) (p b) (hpS b)).mpr hBj
    exact Subtype.ext ((hpA a).symm.trans (hAj.connectedComponentIn_eq.trans (hpA b)))
  have hsurj : Function.Surjective f := by
    intro b
    obtain ⟨x, hx, he⟩ := b.property
    obtain ⟨y, hy, hj⟩ := hcoverB x hx
    let a : CA := ⟨_, y, hsA hy, rfl⟩
    have hAj := (heqA (p a) y (hpS a) hy).mpr (hpA a)
    have hBj := (hjoin (p a) (hpS a) y hy).mp hAj
    exact ⟨a, Subtype.ext (hBj.connectedComponentIn_eq.trans
      (hj.connectedComponentIn_eq.symm.trans he))⟩
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun c => ⟨p c, hpS c, hpA c, rfl⟩, ?_⟩
  intro c z hz
  change z ∈ c.val ↔ z ∈ (f c).val
  constructor
  · intro hm
    have hEq : connectedComponentIn A (p c) = connectedComponentIn A z :=
      connectedComponentIn_eq ((hpA c).symm ▸ hm)
    have hAj := (heqA (p c) z (hpS c) hz).mpr hEq
    have hBj := (hjoin (p c) (hpS c) z hz).mp hAj
    change z ∈ connectedComponentIn B (p c)
    exact hBj.connectedComponentIn_eq.symm ▸ mem_connectedComponentIn (hsB hz)
  · intro hm
    have hEq : connectedComponentIn B (p c) = connectedComponentIn B z :=
      connectedComponentIn_eq hm
    have hBj := (heqB (p c) z (hpS c) hz).mpr hEq
    have hAj := (hjoin (p c) (hpS c) z hz).mpr hBj
    exact (hAj.connectedComponentIn_eq.symm.trans (hpA c)) ▸ mem_connectedComponentIn (hsA hz)

open Set in
/-- The boundary of a component of the complement of a closed set lies in that closed set. -/
theorem IsClosed.frontier_connectedComponentIn_compl_subset {X : Type*}
    [TopologicalSpace X] [LocallyConnectedSpace X] {A : Set X} (hA : IsClosed A) (x : X) :
    frontier (connectedComponentIn Aᶜ x) ⊆ A := by
  intro z hz
  by_contra hzA
  have hzo : z ∈ connectedComponentIn Aᶜ z := mem_connectedComponentIn hzA
  obtain ⟨w, hzw, hxw⟩ := mem_closure_iff.mp (frontier_subset_closure hz) _
    (hA.isOpen_compl.connectedComponentIn) hzo
  have he : connectedComponentIn Aᶜ x = connectedComponentIn Aᶜ z :=
    (connectedComponentIn_eq hxw).trans (connectedComponentIn_eq hzw).symm
  rw [he, (hA.isOpen_compl.connectedComponentIn).frontier_eq] at hz
  exact hz.2 hzo

open Bornology Metric Set in
/-- A point in an unbounded component of an open set can be joined within the
component to every sphere whose closed ball contains that point. -/
theorem IsOpen.exists_joinedIn_sphere_of_unbounded_component
    {X : Type*} [PseudoMetricSpace X] [LocallyPathConnectedSpace X] {U : Set X}
    (hU : IsOpen U) {x c : X} (hx : x ∈ U) {r : ℝ} (hr : dist x c ≤ r)
    (hu : ¬ IsBounded (connectedComponentIn U x)) :
    ∃ w ∈ sphere c r, JoinedIn U x w := by
  let K := connectedComponentIn U x
  have hxK : x ∈ K := mem_connectedComponentIn hx
  have hK := isConnected_connectedComponentIn_iff.mpr hx
  obtain ⟨y, hyK, hyr⟩ : ∃ y ∈ K, r < dist y c := by
    by_contra! hsmall
    exact hu (isBounded_closedBall.subset fun y hy => mem_closedBall.mpr (hsmall y hy))
  obtain ⟨w, hwK, hw⟩ := hK.isPreconnected.intermediate_value hxK hyK
    (continuous_id.dist continuous_const).continuousOn
      (show r ∈ Icc (dist x c) (dist y c) from ⟨hr, hyr.le⟩)
  have hpaths := hU.connectedComponentIn.isConnected_iff_isPathConnected.mp hK
  exact ⟨w, mem_sphere.mpr hw,
    (hpaths.joinedIn x hxK w hwK).mono (connectedComponentIn_subset _ _)⟩

/-- The first time on a compact interval that a continuous function reaches a closed
set, starting outside the set and ending in it. -/
theorem Continuous.exists_first_mem_closed {X : Type*} [TopologicalSpace X]
    {f : ℝ → X} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b) {K : Set X}
    (hK : IsClosed K) (ha : f a ∉ K) (hb : f b ∈ K) :
    ∃ s ∈ Set.Ioc a b, f s ∈ K ∧ ∀ t ∈ Set.Ico a s, f t ∉ K := by
  let T := Set.Icc a b ∩ f ⁻¹' K
  have hT : IsCompact T := isCompact_Icc.inter_right (hK.preimage hf)
  obtain ⟨s, ⟨hs, hhit⟩, hmin⟩ := hT.exists_isLeast ⟨b, ⟨hab, le_rfl⟩, hb⟩
  have hs' : a < s := hs.1.lt_of_ne fun h => ha (h.symm ▸ hhit)
  exact ⟨s, ⟨hs', hs.2⟩, hhit, fun t ht h => ht.2.not_ge
    (hmin ⟨⟨ht.1, ht.2.le.trans hs.2⟩, h⟩)⟩

/-- A continuous prefix avoiding a set can reach a point in any open neighborhood
of its terminal value while still avoiding the set. -/
theorem Continuous.exists_joinedIn_near_end {X : Type*} [TopologicalSpace X]
    {f : ℝ → X} (hf : Continuous f) {a b : ℝ} (hab : a < b) {K U : Set X}
    (hprefix : ∀ t ∈ Set.Ico a b, f t ∉ K) (hU : IsOpen U) (hb : f b ∈ U) :
    ∃ w ∈ U, JoinedIn Kᶜ (f a) w := by
  have hcl : b ∈ closure (Set.Ico a b) := by
    rw [closure_Ico hab.ne]
    exact ⟨hab.le, le_rfl⟩
  obtain ⟨t, ht, htab⟩ := mem_closure_iff.mp hcl (f ⁻¹' U) (hU.preimage hf) hb
  have hp : IsPathConnected (f '' Set.Ico a b) :=
    ((convex_Ico a b).isPathConnected ⟨a, le_rfl, hab⟩).image hf
  have hj := hp.joinedIn (f a) ⟨a, ⟨le_rfl, hab⟩, rfl⟩ (f t) ⟨t, htab, rfl⟩
  exact ⟨f t, ht, hj.mono (by rintro _ ⟨u, hu, rfl⟩; exact hprefix u hu)⟩
