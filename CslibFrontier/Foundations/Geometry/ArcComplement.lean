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
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Homotopy.Path
import CslibFrontier.Foundations.Geometry.ComplementLogarithm
import CslibFrontier.Foundations.Topology.PathConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.TietzeExtension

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

/-- An embedded plane arc has arbitrarily small open neighborhoods in which every
replacement path with the same endpoints is homotopic to the arc inside a prescribed
open set. The homotopy fixes the endpoints. -/
theorem exists_open_forall_path_homotopy_of_injective {a b : ℂ}
    (p : Path a b) (hp : Function.Injective p) {U : Set ℂ}
    (hU : IsOpen U) (hsub : range p ⊆ U) :
    ∃ W : Set ℂ, IsOpen W ∧ range p ⊆ W ∧
      ∀ q : Path a b, range q ⊆ W → ∃ H : p.Homotopy q, ∀ st, H st ∈ U := by
  let e := (p.continuous.isClosedEmbedding hp).isEmbedding.toHomeomorph
  let time : C(↥(range p), ℝ) :=
    ⟨fun z => (e.symm z : ℝ), continuous_subtypeVal.comp e.symm.continuous⟩
  obtain ⟨f, hf, hfe⟩ := time.exists_restrict_eq_forall_mem_of_closed
    (t := Icc 0 1) (fun z => (e.symm z).property) ⟨0, left_mem_Icc.mpr zero_le_one⟩
    (isCompact_range p.continuous).isClosed
  let r : C(ℂ, unitInterval) := ⟨fun z => ⟨f z, hf z⟩, f.continuous.subtype_mk _⟩
  have hr (t : unitInterval) : r (p t) = t := by
    apply Subtype.ext
    exact (DFunLike.congr_fun hfe (e t)).trans (congrArg Subtype.val (e.symm_apply_apply t))
  let move (st : unitInterval × ℂ) : ℂ := AffineMap.lineMap (p (r st.2)) st.2 (st.1 : ℝ)
  have hmove : Continuous move := by
    dsimp only [move, AffineMap.lineMap_apply_module']
    fun_prop
  let W := (Prod.snd '' (move ⁻¹' Uᶜ))ᶜ
  have hW : IsOpen W :=
    (isClosedMap_snd_of_compactSpace _ (hU.isClosed_compl.preimage hmove)).isOpen_compl
  have hpW : range p ⊆ W := by
    rintro _ ⟨t, rfl⟩ ⟨⟨s, z⟩, hz, rfl⟩
    apply hz
    change AffineMap.lineMap (p (r (p t))) (p t) (s : ℝ) ∈ U
    rw [hr, AffineMap.lineMap_same_apply]
    exact hsub (mem_range_self _)
  refine ⟨W, hW, hpW, fun q hq => ?_⟩
  have hr0 : r (q 0) = 0 := by rw [q.source, ← p.source, hr]
  have hr1 : r (q 1) = 1 := by rw [q.target, ← p.target, hr]
  let hreparam := r.continuous.comp q.continuous
  let q' := p.reparam (fun t => r (q t)) hreparam hr0 hr1
  let H := Path.Homotopy.reparam p (fun t => r (q t)) hreparam hr0 hr1
  let J : q'.Homotopy q :=
    { toFun := fun st => move (st.1, q st.2)
      continuous_toFun := hmove.comp (continuous_fst.prodMk (q.continuous.comp continuous_snd))
      map_zero_left := fun _ => AffineMap.lineMap_apply_zero _ _
      map_one_left := fun _ => AffineMap.lineMap_apply_one _ _
      prop' := by
        intro s t ht
        rcases ht with rfl | ht
        · change AffineMap.lineMap (p (r (q 0))) (q 0) (s : ℝ) = (q' 0)
          rw [hr0, p.source, q.source, AffineMap.lineMap_same_apply, q'.source]
        · obtain rfl := mem_singleton_iff.mp ht
          change AffineMap.lineMap (p (r (q 1))) (q 1) (s : ℝ) = (q' 1)
          rw [hr1, p.target, q.target, AffineMap.lineMap_same_apply, q'.target] }
  refine ⟨H.trans J, fun st => ?_⟩
  rw [Path.Homotopy.trans_apply]
  split
  · exact hsub (mem_range_self _)
  · rename_i hs
    by_contra hn
    exact hq (mem_range_self st.2)
      ⟨(⟨2 * (st.1 : ℝ) - 1, unitInterval.two_mul_sub_one_mem_iff.2
        ⟨(not_le.mp hs).le, st.1.property.2⟩⟩, q st.2), hn, rfl⟩

/-- A finite family of embedded arcs meeting only at their common start
contracts to that start. The inserted center covers the empty family. -/
theorem contractibleSpace_insert_iUnion_range_of_paths
    {X : Type*} [TopologicalSpace X] [T2Space X] {ι : Type*} [Finite ι]
    {a : X} {b : ι → X} (p : ∀ i, Path a (b i)) (hinj : ∀ i, Function.Injective (p i))
    (hmeet : ∀ i j, i ≠ j → ∀ t u, p i t = p j u → p i t = a) :
    ContractibleSpace ↥(insert a (⋃ i, range (p i))) := by
  classical
  let A := insert a (⋃ i, range (p i))
  let center : ↥A := ⟨a, mem_insert a _⟩
  let point (i : ι) (t : unitInterval) : ↥A :=
    ⟨p i t, mem_insert_of_mem _ (mem_iUnion.mpr ⟨i, mem_range_self t⟩)⟩
  have hpoint (i : ι) : point i 0 = center := Subtype.ext (p i).source
  let shrink (s t : unitInterval) : unitInterval :=
    ⟨(unitInterval.symm s : ℝ) * t,
      mul_nonneg (unitInterval.symm s).property.1 t.property.1,
      (mul_le_of_le_one_left t.property.1 (unitInterval.symm s).property.2).trans t.property.2⟩
  have hshrink : Continuous (fun st : unitInterval × unitInterval => shrink st.1 st.2) :=
    (((continuous_subtypeVal.comp unitInterval.continuous_symm).comp continuous_fst).mul
      (continuous_subtypeVal.comp continuous_snd)).subtype_mk _
  have hzero (s : unitInterval) : shrink s 0 = 0 := Subtype.ext (mul_zero _)
  have hstart (t : unitInterval) : shrink 0 t = t := by
    apply Subtype.ext
    change (unitInterval.symm 0 : ℝ) * t = t
    rw [unitInterval.symm_zero]
    exact one_mul _
  have hfinish (t : unitInterval) : shrink 1 t = 0 := by
    apply Subtype.ext
    change (unitInterval.symm 1 : ℝ) * t = 0
    rw [unitInterval.symm_one]
    exact zero_mul _
  let : TopologicalSpace ι := ⊥
  let : DiscreteTopology ι := ⟨rfl⟩
  let T := unitInterval ⊕ (ι × (unitInterval × unitInterval))
  let q : T → unitInterval × ↥A :=
    Sum.elim (fun s => (s, center)) (fun ist => (ist.2.1, point ist.1 ist.2.2))
  let f : T → ↥A := Sum.elim (fun _ => center)
    (fun ist => point ist.1 (shrink ist.2.1 ist.2.2))
  have hpointc (i : ι) : Continuous (point i) := (p i).continuous.subtype_mk _
  have hq : Continuous q := continuous_sumElim.mpr
    ⟨continuous_id.prodMk continuous_const, continuous_prod_of_discrete_left.mpr
      fun i => continuous_fst.prodMk ((hpointc i).comp continuous_snd)⟩
  have hf : Continuous f := continuous_sumElim.mpr
    ⟨continuous_const, continuous_prod_of_discrete_left.mpr fun i => (hpointc i).comp hshrink⟩
  have hsurj : Function.Surjective q := by
    rintro ⟨s, z, hz⟩
    rcases hz with rfl | hz
    · exact ⟨Sum.inl s, rfl⟩
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.mp hz
      exact ⟨Sum.inr (i, s, t), rfl⟩
  have hat (i : ι) {t : unitInterval} (ht : p i t = a) : t = 0 :=
    hinj i (ht.trans (p i).source.symm)
  have hfactor : f.FactorsThrough q := by
    rintro (s | ⟨i, s, t⟩) (r | ⟨j, r, u⟩) he
    · rfl
    · have hu : u = 0 := hat j (congrArg (fun st => st.2.val) he).symm
      change center = point j (shrink r u)
      rw [hu, hzero, hpoint]
    · have ht : t = 0 := hat i (congrArg (fun st => st.2.val) he)
      change point i (shrink s t) = center
      rw [ht, hzero, hpoint]
    · have hsr : s = r := congrArg Prod.fst he
      subst r
      have heq : p i t = p j u := congrArg (fun st => st.2.val) he
      change point i (shrink s t) = point j (shrink s u)
      by_cases hij : i = j
      · subst j
        rw [hinj i heq]
      · have ht := hmeet i j hij t u heq
        rw [hat i ht, hat j (heq.symm.trans ht), hzero, hpoint, hpoint]
  obtain ⟨F, hF⟩ := (Function.factorsThrough_iff f).mp hfactor
  have hc : Continuous F :=
    (Topology.IsQuotientMap.of_surjective_continuous hsurj hq).continuous_iff.mpr (hF ▸ hf)
  have hval (w : T) : f w = F (q w) := congrFun hF w
  apply (contractible_iff_id_nullhomotopic ↥A).mpr
  refine ⟨center, ⟨{
    toFun := F
    continuous_toFun := hc
    map_zero_left := ?_
    map_one_left := ?_ }⟩⟩
  · intro z
    obtain ⟨w, hw⟩ := hsurj (0, z)
    change F (0, z) = z
    rw [← hw, ← hval]
    rcases w with s | ⟨i, s, t⟩
    · exact (congrArg Prod.snd hw)
    · have hs : s = 0 := congrArg Prod.fst hw
      subst s
      change point i (shrink 0 t) = z
      exact (congrArg (point i) (hstart t)).trans (congrArg Prod.snd hw)
  · intro z
    obtain ⟨w, hw⟩ := hsurj (1, z)
    change F (1, z) = center
    rw [← hw, ← hval]
    rcases w with s | ⟨i, s, t⟩
    · rfl
    · have hs : s = 1 := congrArg Prod.fst hw
      subst s
      change point i (shrink 1 t) = center
      rw [hfinish, hpoint]

/-- If the support inside a closed disk is covered by a compact subset with
path-connected complement, each complementary point in the disk can reach its circle. -/
theorem exists_joinedIn_sphere_of_local_cover {A B : Set ℂ} (hA : IsClosed A)
    (hB : IsCompact B) (hconn : IsPathConnected Bᶜ) (hBA : B ⊆ A)
    {x c : ℂ} {r : ℝ} (hcover : A ∩ closedBall c r ⊆ B)
    (hx : x ∉ A) (hxr : dist x c ≤ r) : ∃ y ∈ sphere c r, JoinedIn Aᶜ x y := by
  let K := connectedComponentIn Aᶜ x
  have hxK : x ∈ K := mem_connectedComponentIn hx
  have hopen : IsOpen K := hA.isOpen_compl.connectedComponentIn
  have hconnected : IsConnected K := isConnected_connectedComponentIn_iff.mpr hx
  have hfar : ∃ y ∈ K, r < dist y c := by
    by_contra! hsmall
    have hKball : K ⊆ closedBall c r := fun z hz => mem_closedBall.mpr (hsmall z hz)
    have hfront : frontier K ⊆ B := fun z hz =>
      hcover ⟨hA.frontier_connectedComponentIn_compl_subset x hz,
        (isClosed_closedBall.closure_subset_iff.mpr hKball) (frontier_subset_closure hz)⟩
    have hsub : Bᶜ ⊆ K := hconn.isConnected.isPreconnected.subset_of_closure_inter_subset hopen
      ⟨x, fun hm => hx (hBA hm), hxK⟩ (fun z hz => by
        by_contra hnot
        exact hz.2 (hfront ⟨hz.1, fun hzint => hnot (interior_subset hzint)⟩))
    obtain ⟨b, hb⟩ := hB.isBounded.subset_closedBall c
    let s := max 0 (max b r) + 1
    have hsp : 0 ≤ s := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
    let y := c + (s : ℂ)
    have hy : dist y c = s := by
      have he : y - c = (s : ℂ) := by dsimp only [y]; abel
      rw [dist_eq_norm, he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsp]
    have hs : max b r < s := (le_max_right _ _).trans_lt (lt_add_one _)
    have hyB : y ∉ B := fun hm =>
      ((le_max_left _ _).trans_lt (hs.trans_eq hy.symm)).not_ge (mem_closedBall.mp (hb hm))
    exact ((le_max_right _ _).trans_lt (hs.trans_eq hy.symm)).not_ge (hsmall y (hsub hyB))
  obtain ⟨y, hyK, hy⟩ := hfar
  obtain ⟨z, hzK, hzs⟩ := hconnected.isPreconnected.intermediate_value hxK hyK
    (continuous_id.dist continuous_const).continuousOn (show r ∈ Icc _ _ from ⟨hxr, hy.le⟩)
  have hpc := hopen.isConnected_iff_isPathConnected.mp hconnected
  exact ⟨z, mem_sphere.mpr hzs,
    (hpc.joinedIn x hxK z hzK).mono (connectedComponentIn_subset _ _)⟩

/-- Local covers by compact sets with path-connected complements allow each
component to reach outside a disjoint family of open disks. -/
theorem exists_joinedIn_outside_disjoint_disks_of_local_covers {A : Set ℂ} (hA : IsClosed A)
    {ι : Type*} (center : ι → ℂ) (radius : ι → ℝ)
    (hd : Pairwise fun i j => Disjoint (closedBall (center i) (radius i))
      (closedBall (center j) (radius j)))
    (hcover : ∀ i, ∃ B : Set ℂ, IsCompact B ∧ IsPathConnected Bᶜ ∧ B ⊆ A ∧
      A ∩ closedBall (center i) (radius i) ⊆ B)
    {x : ℂ} (hx : x ∉ A) :
    ∃ y, JoinedIn Aᶜ x y ∧ ∀ i, y ∉ ball (center i) (radius i) := by
  by_cases hin : ∃ i, x ∈ ball (center i) (radius i)
  · obtain ⟨i, hi⟩ := hin
    obtain ⟨B, hB, hpc, hs, hc⟩ := hcover i
    obtain ⟨y, hy, hj⟩ :=
      exists_joinedIn_sphere_of_local_cover hA hB hpc hs hc hx (mem_ball.mp hi).le
    refine ⟨y, hj, fun j hjin => ?_⟩
    by_cases he : i = j
    · subst j
      exact (mem_ball.mp hjin).ne (mem_sphere.mp hy)
    · exact Set.disjoint_left.mp (hd he) (sphere_subset_closedBall hy)
        (ball_subset_closedBall hjin)
  · exact ⟨x, JoinedIn.refl hx, fun i hi => hin ⟨i, hi⟩⟩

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
