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
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Subpath

/-!
# First contacts of paths with closed sets

A continuous path entering a closed set has a first contact time. Its prefix
in the complement reaches every neighborhood of that contact. A continuous real
function has a last crossing of a level between a lower starting value and a
higher ending value, or a first crossing between a higher starting value and a
lower ending value.
-/

public section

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

open Set in
/-- The last time on a compact interval at which a continuous real function
reaches a level, starting at or below it and ending strictly above it. -/
theorem Continuous.exists_last_level_before {f : ℝ → ℝ} (hf : Continuous f) {a b r : ℝ}
    (hab : a ≤ b) (ha : f a ≤ r) (hb : r < f b) :
    ∃ t ∈ Ico a b, f t = r ∧ ∀ u ∈ Ioc t b, r < f u := by
  let sublevel := Icc a b ∩ f ⁻¹' Iic r
  have hc : IsCompact sublevel := isCompact_Icc.inter_right (isClosed_Iic.preimage hf)
  obtain ⟨t, ⟨⟨hta, htb⟩, ht⟩, greatest⟩ := hc.exists_isGreatest ⟨a, ⟨le_rfl, hab⟩, ha⟩
  have hbefore : t < b := htb.lt_of_ne (fun he => hb.not_ge (he ▸ ht))
  have hafter (u : ℝ) (hu : u ∈ Ioc t b) : r < f u := by
    exact lt_of_not_ge (fun he => hu.1.not_ge (greatest ⟨⟨hta.trans hu.1.le, hu.2⟩, he⟩))
  refine ⟨t, ⟨hta, hbefore⟩, le_antisymm ht (le_of_not_gt fun hlt => ?_), hafter⟩
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc htb hf.continuousOn ⟨hlt.le, hb.le⟩
  have hut : t < u := hu.1.lt_of_ne (fun h => hlt.ne (h.symm ▸ he))
  exact (hafter u ⟨hut, hu.2⟩).ne he.symm

open Set in
/-- The first time on a compact interval at which a continuous real function
reaches a level, starting strictly above it and ending at or below it. -/
theorem Continuous.exists_first_level_after {f : ℝ → ℝ} (hf : Continuous f) {a b r : ℝ}
    (hab : a ≤ b) (ha : r < f a) (hb : f b ≤ r) :
    ∃ t ∈ Ioc a b, f t = r ∧ ∀ u ∈ Ico a t, r < f u := by
  obtain ⟨t, ht, he, hafter⟩ := (hf.comp continuous_neg).exists_last_level_before
    (neg_le_neg hab) (by simpa using hb) (by simpa using ha)
  exact ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simpa using he, fun u hu => by
    simpa using hafter (-u) ⟨by linarith [hu.2], neg_le_neg hu.1⟩⟩

open Set in
/-- A path from inside a closed ball to a point outside can be stopped on the
sphere, with its entire initial portion staying in the closed ball. -/
theorem JoinedIn.exists_joinedIn_closedBall_sphere {X : Type*} [PseudoMetricSpace X]
    {U : Set X} {x y c : X} {r : ℝ} (h : JoinedIn U x y)
    (hx : dist x c ≤ r) (hy : r < dist y c) :
    ∃ w ∈ Metric.sphere c r, JoinedIn (U ∩ Metric.closedBall c r) x w := by
  rcases hx.eq_or_lt with he | hx
  · exact ⟨x, Metric.mem_sphere.mpr he,
      JoinedIn.refl ⟨h.source_mem, Metric.mem_closedBall.mpr he.le⟩⟩
  let p := h.symm.somePath
  have hf : Continuous (fun t : ℝ => -dist (p.extend t) c) :=
    (p.continuous_extend.dist continuous_const).neg
  have hstart : -dist (p.extend 0) c ≤ -r := by
    rw [Path.extend_zero]
    exact neg_le_neg hy.le
  have hend : -r < -dist (p.extend 1) c := by
    rw [Path.extend_one]
    exact neg_lt_neg hx
  obtain ⟨t, ht, he, hafter⟩ := hf.exists_last_level_before zero_le_one hstart hend
  let s : unitInterval := ⟨t, ht.1, ht.2.le⟩
  have hdist : dist (p s) c = r := by
    change -dist (p.extend (s : ℝ)) c = -r at he
    rw [p.extend_apply s.property] at he
    exact neg_injective he
  let q := (p.subpath s 1).cast rfl p.target.symm
  refine ⟨p s, Metric.mem_sphere.mpr hdist, JoinedIn.symm ⟨q, fun u => ?_⟩⟩
  have hm : q u ∈ range q := mem_range_self u
  change q u ∈ range ((p.subpath s 1).cast rfl p.target.symm) at hm
  rw [Path.cast_coe, Path.range_subpath_of_le p s 1 s.property.2] at hm
  obtain ⟨w, hw, heq⟩ := hm
  have heq' : p w = q u := heq
  rw [← heq']
  refine ⟨h.symm.somePath_mem w, Metric.mem_closedBall.mpr ?_⟩
  rcases hw.1.eq_or_lt with hws | hsw
  · exact (hws ▸ hdist).le
  · have hlt := hafter w.val ⟨hsw, w.property.2⟩
    rw [p.extend_apply w.property] at hlt
    exact (neg_lt_neg_iff.mp hlt).le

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
