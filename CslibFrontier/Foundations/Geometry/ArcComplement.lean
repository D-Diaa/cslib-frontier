/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Connected.PathConnected
import CslibFrontier.Foundations.Geometry.ComplementLogarithm
import CslibFrontier.Foundations.Topology.PathConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.IntermediateValue

/-!
# Complements of plane arcs

The complement of an injectively parametrized closed plane arc is path connected.
This is the arc complement result of [Maehara1984], Lemma 1. Here it follows from
the continuous logarithm criterion for complements of compact plane sets and
contractibility of the arc.
Removal also preserves path connectedness within any open connected neighborhood of the arc.
The relative version uses the Phragmén–Brouwer property via lifting to the real line.

## References

* [Ryuji Maehara, *The Jordan Curve Theorem Via the Brouwer Fixed Point Theorem*][Maehara1984]
-/

public section

namespace Cslib

open Metric Set

/-- The complement of the range of an injective path in the complex plane is path connected. -/
theorem isPathConnected_compl_range_of_injective_path {a b : ℂ}
    (p : Path a b) (hp : Function.Injective p) : IsPathConnected (range p)ᶜ := by
  have : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, le_rfl, zero_le_one⟩
  have : ContractibleSpace ↥(range p) :=
    (p.continuous.isClosedEmbedding hp).isEmbedding.toHomeomorph.symm.contractibleSpace
  exact isPathConnected_compl_of_compact_contractible (isCompact_range p.continuous)

-- The two real lifts on the cover differ by one on all but one intersection component.
private theorem isConnected_inter_of_cover {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    (hUc : IsConnected U) (hVc : IsConnected V) (hcover : U ∪ V = univ)
    (hne : (U ∩ V).Nonempty) : IsConnected (U ∩ V) := by
  classical
  by_cases hu : (Uᶜ : Set ℂ).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hu
    simpa only [hu, univ_inter] using hVc
  by_cases hv : (Vᶜ : Set ℂ).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hv
    simpa only [hv, inter_univ] using hUc
  obtain ⟨x, hx⟩ := hne
  let K := connectedComponentIn (U ∩ V) x
  have hxK : x ∈ K := mem_connectedComponentIn hx
  suffices hsub : U ∩ V ⊆ K by
    have heq := hsub.antisymm (connectedComponentIn_subset (U ∩ V) x)
    exact heq ▸ isConnected_connectedComponentIn_iff.mpr hx
  intro y hy
  by_contra hyK
  have hfront : frontier K ⊆ (U ∩ V)ᶜ := by
    simpa only [K, compl_compl] using
      (hU.inter hV).isClosed_compl.frontier_connectedComponentIn_compl_subset x
  let dU (z : ℂ) := infDist z Uᶜ
  let dV (z : ℂ) := infDist z Vᶜ
  have posU {z : ℂ} (hz : z ∈ U) : 0 < dU z :=
    (infDist_pos_iff_notMem_closure hu).mp (by
      rw [hU.isClosed_compl.closure_eq]
      exact fun hz' => hz' hz)
  have posV {z : ℂ} (hz : z ∈ V) : 0 < dV z :=
    (infDist_pos_iff_notMem_closure hv).mp (by
      rw [hV.isClosed_compl.closure_eq]
      exact fun hz' => hz' hz)
  let f (z : ℂ) := dV z / (2 * (dU z + dV z))
  have hf : Continuous f := by
    apply (continuous_infDist_pt Vᶜ).div
      (continuous_const.mul ((continuous_infDist_pt Uᶜ).add (continuous_infDist_pt Vᶜ)))
    intro z
    rcases (show z ∈ U ∪ V from hcover.symm ▸ mem_univ z) with hz | hz
    · exact (mul_pos two_pos (add_pos_of_pos_of_nonneg (posU hz) infDist_nonneg)).ne'
    · exact (mul_pos two_pos (add_pos_of_nonneg_of_pos infDist_nonneg (posV hz))).ne'
  let u := K.piecewise f (fun z => -f z)
  let v := K.piecewise f (fun z => -f z + 1)
  have huc : ContinuousOn u U := by
    refine ContinuousOn.piecewise (fun z hz => ?_) hf.continuousOn hf.neg.continuousOn
    have hzV : z ∉ V := fun hzV => hfront hz.2 ⟨hz.1, hzV⟩
    simp [f, dV, infDist_zero_of_mem (show z ∈ Vᶜ from hzV)]
  have hvc : ContinuousOn v V := by
    refine ContinuousOn.piecewise (fun z hz => ?_) hf.continuousOn
      (hf.neg.add continuous_const).continuousOn
    have hzU : z ∉ U := fun hzU => hfront hz.2 ⟨hzU, hz.1⟩
    have he : f z = 1 / 2 := by
      simp only [f, show dU z = 0 from infDist_zero_of_mem (show z ∈ Uᶜ from hzU), zero_add]
      field_simp [(posV hz.1).ne']
    rw [he]
    norm_num
  let q : ℝ → AddCircle (1 : ℝ) := (↑)
  have hquv (z : ℂ) : q (u z) = q (v z) := by
    by_cases hz : z ∈ K
    · rw [show u z = f z from piecewise_eq_of_mem _ _ _ hz,
        show v z = f z from piecewise_eq_of_mem _ _ _ hz]
    · rw [show u z = -f z from piecewise_eq_of_notMem _ _ _ hz,
        show v z = -f z + 1 from piecewise_eq_of_notMem _ _ _ hz]
      exact (AddCircle.coe_add_period 1 _).symm
  have hc := AddCircle.isCoveringMap_coe (1 : ℝ)
  have hq : Continuous (q ∘ u) := by
    rw [← continuousOn_univ, ← hcover, continuousOn_union_iff_of_isOpen hU hV]
    exact ⟨hc.continuous.comp_continuousOn huc,
      (hc.continuous.comp_continuousOn hvc).congr (fun z _ => hquv z)⟩
  obtain ⟨F, ⟨hFx, hF⟩, _⟩ :=
    hc.existsUnique_continuousMap_lifts ⟨q ∘ u, hq⟩ x (f x)
      (congrArg q (show u x = f x from piecewise_eq_of_mem _ _ _ hxK).symm)
  have hFu : EqOn F u U :=
    hc.eqOn_of_comp_eqOn hUc.isPreconnected F.continuous.continuousOn huc
      (fun z _ => congrFun hF z) hx.1
      (hFx.trans (show u x = f x from piecewise_eq_of_mem _ _ _ hxK).symm)
  have hFv : EqOn F v V :=
    hc.eqOn_of_comp_eqOn hVc.isPreconnected F.continuous.continuousOn hvc
      (fun z _ => (congrFun hF z).trans (hquv z)) hx.2
      (hFx.trans (show v x = f x from piecewise_eq_of_mem _ _ _ hxK).symm)
  have he := (hFu hy.1).symm.trans (hFv hy.2)
  rw [show u y = -f y from piecewise_eq_of_notMem _ _ _ hyK,
    show v y = -f y + 1 from piecewise_eq_of_notMem _ _ _ hyK] at he
  linarith

/-- Removing a closed plane set with path-connected complement from an open
path-connected neighborhood containing it leaves that neighborhood path connected. -/
theorem isPathConnected_sdiff_of_isPathConnected_compl {U A : Set ℂ}
    (hU : IsOpen U) (hUc : IsPathConnected U)
    (hA : IsClosed A) (hpc : IsPathConnected Aᶜ) (hsub : A ⊆ U) :
    IsPathConnected (U \ A) := by
  have hcover : U ∪ Aᶜ = univ := by
    refine eq_univ_of_forall fun z => ?_
    by_cases hz : z ∈ A
    · exact Or.inl (hsub hz)
    · exact Or.inr hz
  have hne : (U ∩ Aᶜ).Nonempty := by
    by_contra h
    have he : A = U := hsub.antisymm fun z hz => by
      by_contra hz'
      exact h ⟨z, hz, hz'⟩
    have hc : IsClopen A := ⟨hA, he ▸ hU⟩
    rcases isClopen_iff.mp hc with h0 | h1
    · exact hUc.nonempty.ne_empty (he.symm.trans h0)
    · exact hpc.nonempty.ne_empty (by rw [h1, compl_univ])
  exact (hU.inter hA.isOpen_compl).isConnected_iff_isPathConnected.mp
    (isConnected_inter_of_cover hU hA.isOpen_compl hUc.isConnected hpc.isConnected hcover hne)

/-- Deleting an injectively parametrized plane arc from any open path-connected
neighborhood of its whole range leaves a path-connected set. -/
theorem isPathConnected_sdiff_range_of_injective_path {U : Set ℂ}
    (hU : IsOpen U) (hUc : IsPathConnected U) {a b : ℂ} (p : Path a b)
    (hp : Function.Injective p) (hsub : range p ⊆ U) : IsPathConnected (U \ range p) :=
  isPathConnected_sdiff_of_isPathConnected_compl hU hUc (isCompact_range p.continuous).isClosed
    (isPathConnected_compl_range_of_injective_path p hp) hsub

end Cslib
