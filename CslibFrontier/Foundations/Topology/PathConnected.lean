/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Subpath
import CslibFrontier.Foundations.Topology.FirstContact
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.LocallyFinite

/-!
# A path lies in one connected component

Two points joined inside a set have the same relative connected component.
A chain of joins in shrinking balls gives a path from their center into the set.
A continuous chart of a convex region supplies access paths from its boundary.
-/

public section

open Set in
private theorem ContinuousMap.exists_path_to_interior_of_convex {E X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] {Q : Set E}
    (F : C(Q, X)) (hQ : Convex ℝ Q) (a b : Q) (hb : b.val ∈ interior Q) :
    ∃ p : Path (F a) (F b), ∀ t : unitInterval, t ≠ 0 →
      ∃ x : Q, x.val ∈ interior Q ∧ F x = p t := by
  let s := Path.segment a.val b.val
  have hs (t : unitInterval) : s t ∈ Q := hQ.lineMap_mem a.property b.property t.property
  let f (t : unitInterval) := F ⟨s t, hs t⟩
  let p : Path (F a) (F b) := {
    toFun := f
    continuous_toFun := F.continuous.comp (s.continuous.subtype_mk _)
    source' := congrArg F (Subtype.ext s.source)
    target' := congrArg F (Subtype.ext s.target) }
  refine ⟨p, fun t ht => ⟨⟨s t, hs t⟩, ?_, rfl⟩⟩
  have ht' : 0 < (t : ℝ) := t.property.1.lt_of_ne fun he => ht (Subtype.ext he.symm)
  change AffineMap.lineMap a.val b.val (t : ℝ) ∈ interior Q
  rw [AffineMap.lineMap_apply_module', add_comm]
  exact hQ.add_smul_sub_mem_interior a.property hb ⟨ht', t.property.2⟩

open Set in
/-- Two points in a continuous chart of a convex set can be joined by a path
whose intermediate values lie in the image of the chart's interior. -/
theorem ContinuousMap.exists_path_through_interior_of_convex {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace X] {Q : Set E} (F : C(Q, X))
    (hQ : Convex ℝ Q) (hint : (interior Q).Nonempty) (a b : Q) :
    ∃ p : Path (F a) (F b), ∀ t : unitInterval, t ≠ 0 → t ≠ 1 →
      ∃ x : Q, x.val ∈ interior Q ∧ F x = p t := by
  obtain ⟨z, hz⟩ := hint
  let c : Q := ⟨z, interior_subset hz⟩
  obtain ⟨p, hp⟩ := F.exists_path_to_interior_of_convex hQ a c hz
  obtain ⟨q, hq⟩ := F.exists_path_to_interior_of_convex hQ b c hz
  refine ⟨p.trans q.symm, fun t ht₀ ht₁ => ?_⟩
  rw [Path.trans_apply]
  split
  · apply hp
    intro he
    have hval : 2 * (t : ℝ) = 0 := congrArg Subtype.val he
    exact ht₀ (Subtype.ext (show (t : ℝ) = 0 by linarith only [hval]))
  · apply hq
    intro he
    have hval : 1 - (2 * (t : ℝ) - 1) = 0 := congrArg Subtype.val he
    exact ht₁ (Subtype.ext (show (t : ℝ) = 1 by linarith only [hval]))

open Metric Set in
/-- A continuous map of a convex set gives a path from each mapped point into the
image of its interior. The path can stay in any open neighborhood of its source. -/
theorem ContinuousMap.exists_access_path_of_convex {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace X] {Q : Set E} {U : Set X} (F : C(Q, X))
    (hQ : Convex ℝ Q) (hint : (interior Q).Nonempty) (a : Q)
    (hU : IsOpen U) (ha : F a ∈ U) :
    ∃ b, ∃ p : Path (F a) b, ∀ t : unitInterval, t ≠ 0 →
      p t ∈ U ∧ ∃ x : Q, x.val ∈ interior Q ∧ F x = p t := by
  obtain ⟨q, hq⟩ := hint
  obtain ⟨s, hs⟩ := F.exists_path_to_interior_of_convex hQ a ⟨q, interior_subset hq⟩ hq
  obtain ⟨ε, hε, hsmall⟩ :=
    Metric.isOpen_iff.mp (hU.preimage s.continuous) 0 (show s 0 ∈ U from s.source.symm ▸ ha)
  let u : unitInterval := ⟨min (ε / 2) 1, (lt_min (half_pos hε) one_pos).le, min_le_right _ _⟩
  let time (t : unitInterval) := Icc.convexComb (0 : unitInterval) u t
  have htime (t : unitInterval) : (time t : ℝ) = (t : ℝ) * (u : ℝ) := by simp [time]
  let p := (s.subpath 0 u).cast s.source.symm rfl
  refine ⟨s u, p, fun t ht => ⟨hsmall ?_, hs (time t) ?_⟩⟩
  · change dist (time t : ℝ) 0 < ε
    rw [dist_zero_right, Real.norm_of_nonneg (time t).property.1, htime]
    exact (mul_le_of_le_one_left u.property.1 t.property.2).trans_lt
      ((min_le_left _ _).trans_lt (half_lt_self hε))
  · have ht' : 0 < (t : ℝ) := t.property.1.lt_of_ne fun he => ht (Subtype.ext he.symm)
    have hu' : 0 < (u : ℝ) := lt_min (half_pos hε) one_pos
    exact fun he => (mul_pos ht' hu').ne' ((htime t).symm.trans (congrArg Subtype.val he))

open Filter Metric Set in
open scoped Topology in
/-- A chain of joins staying in shrinking balls about `v` gives an access path
from `v` to its first point, staying in `U` at every positive time. -/
theorem exists_access_path_of_shrinking_joins {X : Type*} [PseudoMetricSpace X]
    {U : Set X} {v : X} (x : ℕ → X) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (hj : ∀ n, JoinedIn (U ∩ ball v (r n)) (x n) (x (n + 1))) :
    ∃ p : Path v (x 0), ∀ t : unitInterval, t ≠ 0 → p t ∈ U := by
  classical
  let q (u : ℝ) := (hj (Nat.floor u)).somePath.extend (u - Nat.floor u)
  have hqmem (u : ℝ) : q u ∈ U ∩ ball v (r (Nat.floor u)) := by
    have hm : q u ∈ range (hj (Nat.floor u)).somePath.extend := mem_range_self _
    rw [Path.extend_range] at hm
    obtain ⟨t, ht⟩ := hm
    exact ht ▸ (hj _).somePath_mem t
  let J (n : ℕ) := Icc (n : ℝ) ((n : ℝ) + 1)
  have hfinite : LocallyFinite J := by
    intro u
    obtain ⟨N, hN⟩ := exists_nat_gt (u + 1)
    refine ⟨Iio (u + 1), Iio_mem_nhds (lt_add_one _), (finite_Iio N).subset ?_⟩
    rintro n ⟨w, hw, hw'⟩
    exact_mod_cast hw.1.trans_lt (hw'.trans hN)
  have hcover : (⋃ n, J n) = Ici (0 : ℝ) := by
    ext u
    constructor
    · rintro hu
      obtain ⟨n, hn⟩ := mem_iUnion.mp hu
      exact (Nat.cast_nonneg n).trans hn.1
    · intro hu
      exact mem_iUnion.mpr ⟨Nat.floor u, Nat.floor_le hu, (Nat.lt_floor_add_one u).le⟩
  have hq : ContinuousOn q (Ici (0 : ℝ)) := by
    rw [← hcover]
    apply hfinite.continuousOn_iUnion (fun _ => isClosed_Icc)
    intro n
    have hshift : Continuous (fun u : ℝ => u - n) := continuous_id.sub continuous_const
    refine ((hj n).somePath.continuous_extend.comp hshift).continuousOn.congr ?_
    intro u hu
    change (hj (Nat.floor u)).somePath.extend (u - Nat.floor u) =
      (hj n).somePath.extend (u - n)
    have hu₀ : 0 ≤ u := (Nat.cast_nonneg n).trans hu.1
    rcases hu.2.eq_or_lt with he | hlt
    · have hn : ((n + 1 : ℕ) : ℝ) = u := by rw [Nat.cast_add, Nat.cast_one, he]
      have hfloor : Nat.floor u = n + 1 :=
        (Nat.floor_eq_iff hu₀).2 ⟨hn.le, hn.symm.trans_lt (lt_add_one _)⟩
      have hone : u - (n : ℝ) = 1 := by rw [he, add_sub_cancel_left]
      rw [hfloor, hn, sub_self, Path.extend_zero]
      change x (n + 1) = (hj n).somePath.extend (u - n)
      rw [hone, Path.extend_one]
    · have hfloor : Nat.floor u = n := (Nat.floor_eq_iff hu₀).2 ⟨hu.1, hlt⟩
      rw [hfloor]
  let time (t : unitInterval) := (t : ℝ)⁻¹ - 1
  let f (t : unitInterval) := if t = 0 then v else q (time t)
  have hpos (t : unitInterval) (ht : t ≠ 0) : 0 < (t : ℝ) :=
    t.property.1.lt_of_ne fun he => ht (Subtype.ext he.symm)
  have htime (t : unitInterval) (ht : t ≠ 0) : time t ∈ Ici (0 : ℝ) :=
    sub_nonneg.mpr ((one_le_inv₀ (hpos t ht)).2 t.property.2)
  have hf : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro t
    by_cases ht : t = 0
    · subst t
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hr.eventually (Iio_mem_nhds hε))
      refine ⟨((N : ℝ) + 1)⁻¹, by positivity, fun t ht => ?_⟩
      by_cases ht₀ : t = 0
      · simpa only [ht₀, dist_self] using hε
      have ht' : (t : ℝ) < ((N : ℝ) + 1)⁻¹ := by
        change dist (t : ℝ) (0 : ℝ) < _ at ht
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg t.property.1] at ht
      have hle : (N : ℝ) ≤ time t := by
        have hlt := (lt_inv_comm₀ (hpos t ht₀) (by positivity : 0 < (N : ℝ) + 1)).mp ht'
        change (N : ℝ) ≤ (t : ℝ)⁻¹ - 1
        linarith
      have hrad : r (Nat.floor (time t)) < ε := hN _ (Nat.le_floor hle)
      simpa only [f, ite_eq_right ht₀, ite_eq_left rfl] using (hqmem (time t)).2.trans hrad
    · let S : Set unitInterval := {0}ᶜ
      have hcts : ContinuousOn time S :=
        (continuous_subtypeVal.continuousOn.inv₀
          (fun s hs => (hpos s hs).ne')).sub continuousOn_const
      have hcf : ContinuousOn f S :=
        (hq.comp hcts (fun s hs => htime s hs)).congr (fun s hs => ite_eq_right hs)
      exact (hcf t ht).continuousAt (isClosed_singleton.isOpen_compl.mem_nhds ht)
  refine ⟨⟨⟨f, hf⟩, ite_eq_left rfl, ?_⟩, fun t ht => ?_⟩
  · change (if (1 : unitInterval) = 0 then v else q (time 1)) = x 0
    rw [ite_eq_right one_ne_zero]
    have htime₁ : time 1 = 0 := by simp [time]
    rw [htime₁]
    change (hj (Nat.floor (0 : ℝ))).somePath.extend (0 - Nat.floor (0 : ℝ)) = x 0
    rw [Nat.floor_zero, Nat.cast_zero, sub_zero, Path.extend_zero]
  · change (if t = 0 then v else q (time t)) ∈ U
    rw [ite_eq_right ht]
    exact (hqmem _).1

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
  have hpaths := hU.connectedComponentIn.isConnected_iff_isPathConnected.mp hK
  have hj : JoinedIn U x y :=
    (hpaths.joinedIn x hxK y hyK).mono (connectedComponentIn_subset _ _)
  obtain ⟨w, hw, hball⟩ := hj.exists_joinedIn_closedBall_sphere hr hyr
  exact ⟨w, hw, hball.mono inter_subset_left⟩
