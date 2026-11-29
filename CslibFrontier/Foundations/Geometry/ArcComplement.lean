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
import CslibFrontier.Foundations.Analysis.Kakutani
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Order.IntermediateValue

/-!
# Complements of plane arcs

The complement of an injectively parametrized closed plane arc is path connected.
Following the retraction argument in [Maehara1984], Lemma 1, extend the inverse arc
parameter by Tietze and replace a bounded complementary component by its retract
onto the arc. The resulting map fixes the plane outside a bounded set, so Brouwer
implies that it hits every point, including the point in the replaced component.
Removal also preserves path connectedness within any open connected neighborhood of the arc.
The relative version uses the Phragmén–Brouwer property via lifting to the real line.

## References

* [Ryuji Maehara, *The Jordan Curve Theorem Via the Brouwer Fixed Point Theorem*][Maehara1984]
-/

public section

namespace Cslib

open Bornology Metric Set

private theorem not_isBounded_of_frontier_subset_arc {a b : ℂ} (p : Path a b)
    (hp : Function.Injective p) {K : Set ℂ} (hfront : frontier K ⊆ range p)
    (hne : (K \ range p).Nonempty) : ¬ IsBounded K := by
  classical
  intro hk
  obtain ⟨o, ho, hno⟩ := hne
  let A := range p
  have hA : IsCompact A := isCompact_range p.continuous
  let e := (p.continuous.isClosedEmbedding hp).isEmbedding.toHomeomorph
  let : TietzeExtension ↥A := TietzeExtension.of_homeo e.symm
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hA.isClosed (ContinuousMap.id ↥A)
  let Q : ℂ → ℂ := K.piecewise (fun z => (g z : ℂ)) id
  have hQ : Continuous Q := by
    apply Continuous.piecewise _ (continuous_subtypeVal.comp g.continuous) continuous_id
    intro z hz
    exact congrArg Subtype.val (DFunLike.congr_fun hg ⟨z, hfront hz⟩)
  have hQin {z : ℂ} (hz : z ∈ K) : Q z ∈ A := by
    change K.piecewise (fun x => (g x : ℂ)) id z ∈ A
    rw [Set.piecewise_eq_of_mem _ _ _ hz]
    exact (g z).property
  have hQout {z : ℂ} (hz : z ∉ K) : Q z = z := Set.piecewise_eq_of_notMem K _ _ hz
  obtain ⟨rK, hrK⟩ := hk.subset_closedBall (0 : ℂ)
  obtain ⟨rA, hrA⟩ := hA.isBounded.subset_closedBall (0 : ℂ)
  let B := closedBall o (max 0 (rK + rA))
  let f (z : ℂ) := z - Q z + o
  have hf : MapsTo f B B := by
    intro z _
    change dist (f z) o ≤ max 0 (rK + rA)
    rw [dist_eq_norm]
    change ‖z - Q z + o - o‖ ≤ _
    rw [add_sub_cancel_right]
    by_cases hz : z ∈ K
    · exact (norm_sub_le _ _).trans ((add_le_add
        (mem_closedBall_zero_iff.mp (hrK hz)) (mem_closedBall_zero_iff.mp (hrA (hQin hz)))).trans
          (le_max_right _ _))
    · rw [hQout hz, sub_self, norm_zero]
      exact le_max_left _ _
  obtain ⟨z, _, hz⟩ := Brouwer.exists_isFixedPt_of_isCompact_convex
    ⟨o, mem_closedBall_self (le_max_left _ _)⟩ (isCompact_closedBall _ _)
    (convex_closedBall _ _) hf
    (continuous_id.sub hQ |>.add continuous_const).continuousOn
  have hzQ : Q z = o := by
    change z - Q z + o = z at hz
    calc
      Q z = (Q z - z) + z := by abel
      _ = (Q z - z) + (z - Q z + o) := congrArg ((Q z - z) + ·) hz.symm
      _ = o := by abel
  by_cases hzK : z ∈ K
  · exact hno (hzQ ▸ hQin hzK)
  · exact hzK ((hQout hzK).symm.trans hzQ ▸ ho)

private theorem frontier_component_subset {A : Set ℂ} (hA : IsClosed A) (x : ℂ) :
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

/-- The complement of the range of an injective path in the complex plane is path connected. -/
theorem isPathConnected_compl_range_of_injective_path {a b : ℂ}
    (p : Path a b) (hp : Function.Injective p) : IsPathConnected (range p)ᶜ := by
  let A := range p
  have hA : IsCompact A := isCompact_range p.continuous
  obtain ⟨r, hr⟩ := hA.isBounded.subset_closedBall (0 : ℂ)
  have hrank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  have hsphere {R : ℝ} (hR : r < R) : sphere (0 : ℂ) R ⊆ Aᶜ := by
    intro z hz hza
    exact hR.not_ge ((mem_sphere_zero_iff_norm.mp hz) ▸ mem_closedBall_zero_iff.mp (hr hza))
  have reaches {x : ℂ} (hx : x ∈ Aᶜ) {R : ℝ} (hxR : ‖x‖ ≤ R) :
      ∃ w ∈ sphere (0 : ℂ) R, JoinedIn Aᶜ x w := by
    let K := connectedComponentIn Aᶜ x
    have hxK : x ∈ K := mem_connectedComponentIn hx
    have hK := isConnected_connectedComponentIn_iff.mpr hx
    have hKu : ¬ IsBounded K := not_isBounded_of_frontier_subset_arc p hp
      (frontier_component_subset hA.isClosed x) ⟨x, hxK, hx⟩
    obtain ⟨y, hyK, hyR⟩ : ∃ y ∈ K, R < ‖y‖ := by
      by_contra! h
      exact hKu (isBounded_closedBall.subset fun y hy => mem_closedBall_zero_iff.mpr (h y hy))
    obtain ⟨w, hwK, hw⟩ := hK.isPreconnected.intermediate_value hxK hyK
      continuous_norm.continuousOn (show R ∈ Icc ‖x‖ ‖y‖ from ⟨hxR, hyR.le⟩)
    have hopen : IsOpen K := hA.isClosed.isOpen_compl.connectedComponentIn
    have hpaths := hopen.isConnected_iff_isPathConnected.mp hK
    exact ⟨w, mem_sphere_zero_iff_norm.mpr hw,
      (hpaths.joinedIn x hxK w hwK).mono (connectedComponentIn_subset _ _)⟩
  rw [isPathConnected_iff]
  constructor
  · have h := isPathConnected_sphere hrank (0 : ℂ) (r := max 0 r + 1) (by positivity)
    exact h.nonempty.mono (hsphere ((le_max_right _ _).trans_lt (lt_add_one _)))
  · intro x hx y hy
    let R := max r (max ‖x‖ ‖y‖) + 1
    have hmax : max ‖x‖ ‖y‖ ≤ R :=
      (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
    have hxR : ‖x‖ ≤ R := (le_max_left _ _).trans hmax
    have hyR : ‖y‖ ≤ R := (le_max_right _ _).trans hmax
    obtain ⟨u, hu, hxu⟩ := reaches hx hxR
    obtain ⟨v, hv, hyv⟩ := reaches hy hyR
    have hs := isPathConnected_sphere hrank (0 : ℂ) (norm_nonneg x |>.trans hxR)
    exact hxu.trans (((hs.joinedIn u hu v hv).mono
      (hsphere ((le_max_left _ _).trans_lt (lt_add_one _)))).trans hyv.symm)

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
    simpa only [K, compl_compl] using frontier_component_subset (hU.inter hV).isClosed_compl x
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

/-- Deleting an injectively parametrized plane arc from any open path-connected
neighborhood of its whole range leaves a path-connected set. -/
theorem isPathConnected_sdiff_range_of_injective_path {U : Set ℂ}
    (hU : IsOpen U) (hUc : IsPathConnected U) {a b : ℂ} (p : Path a b)
    (hp : Function.Injective p) (hsub : range p ⊆ U) : IsPathConnected (U \ range p) := by
  have hpc := isPathConnected_compl_range_of_injective_path p hp
  have hA := isCompact_range p.continuous |>.isClosed
  have hcover : U ∪ (range p)ᶜ = univ := by
    refine eq_univ_of_forall fun z => ?_
    by_cases hz : z ∈ range p
    · exact Or.inl (hsub hz)
    · exact Or.inr hz
  have hne : (U ∩ (range p)ᶜ).Nonempty := by
    by_contra h
    have he : range p = U := hsub.antisymm fun z hz => by
      by_contra hz'
      exact h ⟨z, hz, hz'⟩
    have hc : IsClopen (range p) := ⟨hA, he ▸ hU⟩
    rcases isClopen_iff.mp hc with h0 | h1
    · exact (range_nonempty p).ne_empty h0
    · exact hpc.nonempty.ne_empty (by rw [h1, compl_univ])
  exact (hU.inter hA.isOpen_compl).isConnected_iff_isPathConnected.mp
    (isConnected_inter_of_cover hU hA.isOpen_compl hUc.isConnected hpc.isConnected hcover hne)

end Cslib
