/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Convex.Logconcave
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Superlevel volume and measure concentration for log-concave functions

This module establishes the 1D sublevel tail bound and finite-dimensional superlevel volume and
measure concentration inequalities for log-concave functions from Lovász–Vempala
[LovaszVempala2007] (author-hosted March 2005 version, §5.2 Lemma 5.6(a) and §5.4 Lemmas 5.16 and
5.19).

## Main results

* `Cslib.ForMathlib.Convex.setIntegral_le_div_sSup_mul`: 1D sublevel tail bound
  `∫ x in {x | g x ≤ c}, g x ≤ (c / sSup (Set.range g)) * ∫ x, g x`
  ([LovaszVempala2007], Lemma 5.6(a), pp. 18–19).
* `Cslib.ForMathlib.Convex.measure_superlevel_le`: superlevel volume scaling
  `μ {x | s ≤ f x} ≤ ENNReal.ofReal ((log (M / s) / log (M / t)) ^ finrank ℝ E) * μ {x | t ≤ f x}`
  ([LovaszVempala2007], Lemma 5.19, p. 30).
* `Cslib.ForMathlib.Convex.setIntegral_sublevel_exp_le`: high-dimensional sublevel measure bound
  `∫ x in {x | f x ≤ exp (-β * (n - 1)) * M}, f x ∂μ ≤ (exp (1 - β) * β) ^ (n - 1)` for `β ≥ 2`
  ([LovaszVempala2007], Lemma 5.16, pp. 27–28).

## References

* [LovaszVempala2007] L. Lovász and S. Vempala, *The Geometry of Logconcave Functions and Sampling
  Algorithms*, *Random Structures & Algorithms* 30(3), 307–358, 2007 (author-hosted March 2005
  version, §5.2 pp. 18–19 and §5.4 pp. 27–28, 30).
-/

public section

open MeasureTheory Real Set Filter Topology Cslib.ForMathlib.Analysis
open scoped ENNReal NNReal Pointwise

namespace Cslib.ForMathlib.Convex

section Sublevel1D

private theorem measure_superlevel_lt_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {f : E → ℝ} (hf : IsLogconcave f)
    {μ : Measure E} [μ.IsAddHaarMeasure] (hfi : Integrable f μ) {c : ℝ} (hc : 0 < c) :
    μ {y | c ≤ f y} < ⊤ := by
  let S : Set E := {y | c ≤ f y}
  have hS_meas : NullMeasurableSet S μ := (hf.convex_superlevel c).nullMeasurableSet μ
  have hmul : ENNReal.ofReal c * μ S ≤ ∫⁻ y, ENNReal.ofReal (f y) ∂μ := by
    rw [← setLIntegral_const S (ENNReal.ofReal c), ← lintegral_indicator₀ hS_meas]
    refine lintegral_mono fun y => ?_
    by_cases hy : y ∈ S
    · simp [hy, ENNReal.ofReal_le_ofReal (show c ≤ f y from hy)]
    · simp [hy]
  have hlt := hmul.trans_lt hfi.lintegral_lt_top
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne'] at hlt
  exact lt_irrefl _ hlt

private theorem bddAbove_of_isLogconcave {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {f : E → ℝ} (hf : IsLogconcave f)
    {μ : Measure E} [μ.IsAddHaarMeasure] (hfi : Integrable f μ) (hfpos : 0 < ∫ x, f x ∂μ) :
    BddAbove (Set.range f) ∧ 0 < sSup (Set.range f) := by
  have hex_c : ∃ c > (0 : ℝ), 0 < μ {y | c ≤ f y} := by
    by_contra hno
    push Not at hno
    have hzero (k : ℕ) : μ {y | (1 : ℝ) / (k + 1) ≤ f y} = 0 :=
      nonpos_iff_eq_zero.1 (hno _ (by positivity))
    have hunion : μ (⋃ k : ℕ, {y | (1 : ℝ) / (k + 1) ≤ f y}) = 0 := measure_iUnion_null hzero
    have hsub : {y | 0 < f y} ⊆ ⋃ k : ℕ, {y | (1 : ℝ) / (k + 1) ≤ f y} := fun y hy => by
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < f y from hy)
      exact mem_iUnion.2 ⟨k, show (1 : ℝ) / (k + 1) ≤ f y from hk.le⟩
    have hae : f =ᵐ[μ] 0 := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun y hy => ?_) (measure_mono_null hsub hunion)
      exact lt_of_le_of_ne (hf.nonneg y) (Ne.symm (by simpa using hy))
    linarith [integral_eq_zero_of_ae hae]
  obtain ⟨c, hc, hμpos⟩ := hex_c
  let S : Set E := {y | c ≤ f y}
  have hS_fin : μ S < ⊤ := measure_superlevel_lt_top hf hfi hc
  have hbdd : BddAbove (Set.range f) := by
    let r : ℝ := (2⁻¹ : ℝ) ^ Module.finrank ℝ E * μ.real S
    have hr : 0 < r := mul_pos (pow_pos (by positivity) _)
      (ENNReal.toReal_pos hμpos.ne' hS_fin.ne)
    refine ⟨((∫ w, f w ∂μ) / r) ^ 2 / c, ?_⟩
    rintro _ ⟨x, rfl⟩
    let T : Set E := (2⁻¹ : ℝ) • ((fun y => x + y) '' S)
    have hT_meas : NullMeasurableSet T μ :=
      (((hf.convex_superlevel c).translate x).smul (2⁻¹ : ℝ)).nullMeasurableSet μ
    have himg : (fun y => x + y) '' S = (fun w => w + (-x)) ⁻¹' S := by
      ext w
      simp [add_comm x]
    have hT_fin : μ T < ⊤ := by
      rw [Measure.addHaar_smul, himg, measure_preimage_add_right]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hS_fin
    have hT_vol : μ.real T = r := by
      have hS_ne : μ S ≠ ⊤ := hS_fin.ne
      rw [measureReal_def, Measure.addHaar_smul, himg, measure_preimage_add_right]
      ennreal_to_real
      rw [abs_of_pos (pow_pos (by positivity) _)]
      rfl
    have hlow : ∀ w ∈ T, √(c * f x) ≤ f w := by
      rintro w ⟨u, ⟨y, hy, rfl⟩, rfl⟩
      have hmid := hf.rpow_mul_le x y (2⁻¹ : ℝ) (by norm_num)
      have hpt : (1 - (2⁻¹ : ℝ)) • x + (2⁻¹ : ℝ) • y = (2⁻¹ : ℝ) • (x + y) := by
        rw [smul_add, show 1 - (2⁻¹ : ℝ) = 2⁻¹ by norm_num]
      rw [hpt, show 1 - (2⁻¹ : ℝ) = 2⁻¹ by norm_num] at hmid
      rw [sqrt_eq_rpow, show (1 : ℝ) / 2 = 2⁻¹ by norm_num, mul_comm c (f x),
        mul_rpow (hf.nonneg x) hc.le]
      exact (mul_le_mul_of_nonneg_left (rpow_le_rpow hc.le hy (by norm_num))
        (rpow_nonneg (hf.nonneg x) _)).trans hmid
    have hintT : ∫ _ in T, √(c * f x) ∂μ ≤ ∫ w, f w ∂μ :=
      (setIntegral_mono_on₀ (integrableOn_const hT_fin.ne) hfi.integrableOn hT_meas hlow).trans
        (setIntegral_le_integral hfi (.of_forall hf.nonneg))
    rw [setIntegral_const, smul_eq_mul, hT_vol] at hintT
    have hsq : √(c * f x) ≤ (∫ w, f w ∂μ) / r := (le_div_iff₀ hr).2 (by linarith)
    have hp := pow_le_pow_left₀ (sqrt_nonneg _) hsq 2
    rw [sq_sqrt (mul_nonneg hc.le (hf.nonneg x))] at hp
    exact (le_div_iff₀' hc).2 hp
  refine ⟨hbdd, ?_⟩
  by_contra hle
  push Not at hle
  have hf0 : ∀ x, f x = 0 := fun x =>
    le_antisymm ((le_csSup hbdd (mem_range_self x)).trans hle) (hf.nonneg x)
  linarith [integral_eq_zero_of_ae (ae_of_all μ hf0)]

private theorem superlevel_boundary_eq {g : ℝ → ℝ} (hg : IsLogconcave g) {c z x₀ : ℝ}
    (hc : 0 < c) (hgz : c < g z) (hbdd : BddAbove {x | c ≤ g x})
    (hx₀ : sSup {x | c ≤ g x} < x₀) (hgx₀ : 0 < g x₀) :
    let b := sSup {x | c ≤ g x}
    z < b ∧ g b = c := by
  intro b
  have hzb : z ≤ b := le_csSup hbdd hgz.le
  have hzb_lt : z < b := by
    rcases hzb.eq_or_lt with hzb_eq | hlt
    · have hcont : Tendsto (fun t : ℝ => g z ^ (1 - t) * g x₀ ^ t) (𝓝[>] 0) (𝓝 (g z)) := by
        have hgz_ne : g z ≠ 0 := by linarith
        have h1t : ContinuousAt (fun t : ℝ => g z ^ (1 - t)) 0 :=
          (continuousAt_const_rpow hgz_ne).comp
            (f := fun t : ℝ => 1 - t) (continuous_const.sub continuous_id).continuousAt
        have h1 : Tendsto (fun t : ℝ => g z ^ (1 - t)) (𝓝[>] 0) (𝓝 (g z ^ (1 : ℝ))) := by
          have h1' : Tendsto (fun t : ℝ => g z ^ (1 - t)) (𝓝 0) (𝓝 (g z ^ (1 : ℝ))) := by
            simpa using h1t.tendsto
          exact h1'.mono_left nhdsWithin_le_nhds
        have h2 : Tendsto (fun t : ℝ => g x₀ ^ t) (𝓝[>] 0) (𝓝 (g x₀ ^ (0 : ℝ))) :=
          (continuousAt_const_rpow hgx₀.ne').tendsto.mono_left nhdsWithin_le_nhds
        simpa using h1.mul h2
      have h1_mem : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 := nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
      obtain ⟨t, ⟨hgt, ht1⟩, ht0⟩ := (((hcont.eventually (Ioi_mem_nhds hgz)).and h1_mem).and
        self_mem_nhdsWithin).exists
      have hmid := hg.rpow_mul_le z x₀ t ⟨ht0.le, ht1.le⟩
      have hle := le_csSup hbdd (hgt.trans_le hmid).le
      simp only [smul_eq_mul] at hle
      nlinarith [ht0, hzb_eq]
    · exact hlt
  have hsupp_sub : Ioo z x₀ ⊆ Function.support g := fun x ⟨hxz, hxx₀⟩ => by
    let t := (x - z) / (x₀ - z)
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).2 (by linarith)⟩
    have hxz_ne : x₀ - z ≠ 0 := by linarith
    have hpt : (1 - t) • z + t • x₀ = x := by
      simp only [smul_eq_mul, t]
      field_simp
      ring
    have hmid := hg.rpow_mul_le z x₀ t ht
    rw [hpt] at hmid
    exact (lt_of_lt_of_le (mul_pos (rpow_pos_of_pos (by linarith) _) (rpow_pos_of_pos hgx₀ _))
      hmid).ne'
  have hb_int : b ∈ interior (Function.support g) :=
    mem_interior.2 ⟨Ioo z x₀, hsupp_sub, isOpen_Ioo, ⟨hzb_lt, hx₀⟩⟩
  have hg_cont : ContinuousAt g b := by
    have hconc := (isLogconcave_iff_convex_support_concaveOn_log.1 hg).2.2
    have hlog_cont : ContinuousAt (fun x => Real.log (g x)) b :=
      hconc.continuousOn_interior.continuousAt (isOpen_interior.mem_nhds hb_int)
    have hb_pos : 0 < g b := lt_of_le_of_ne (hg.nonneg b) (interior_subset hb_int : g b ≠ 0).symm
    have hcomp : Tendsto (fun x => exp (Real.log (g x))) (𝓝 b) (𝓝 (g b)) := by
      simpa [Function.comp_def, exp_log hb_pos] using
        (Real.continuous_exp.continuousAt.comp hlog_cont).tendsto
    exact hcomp.congr' (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨hzb_lt, hx₀⟩) fun x hx =>
      exp_log (lt_of_le_of_ne (hg.nonneg x) (hsupp_sub hx : g x ≠ 0).symm))
  refine ⟨hzb_lt, le_antisymm ?_ ?_⟩
  · have htend : Tendsto (fun k : ℕ => b + 1 / ((k : ℝ) + 1)) atTop (𝓝 b) := by
      simpa using (tendsto_const_nhds (x := b)).add tendsto_one_div_add_atTop_nhds_zero_nat
    refine le_of_tendsto (hg_cont.tendsto.comp htend) (.of_forall fun k => ?_)
    by_contra hlt
    push Not at hlt
    have hmem := le_csSup hbdd hlt.le
    have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  · have hseq : ∀ k : ℕ, ∃ x ∈ {x | c ≤ g x}, b - 1 / ((k : ℝ) + 1) < x := fun k =>
      (lt_csSup_iff hbdd ⟨z, hgz.le⟩).1
        (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
    choose x hx hxlt using hseq
    have htend : Tendsto x atTop (𝓝 b) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using (tendsto_const_nhds (x := b)).sub tendsto_one_div_add_atTop_nhds_zero_nat)
        tendsto_const_nhds (fun k => (hxlt k).le) (fun k => le_csSup hbdd (hx k))
    exact ge_of_tendsto (hg_cont.tendsto.comp htend) (.of_forall fun k => hx k)

private theorem right_tail_setIntegral_le {g : ℝ → ℝ} (hg : IsLogconcave g) (hgi : Integrable g)
    {c z : ℝ} (hc : 0 < c) (hgz : c < g z) (hbdd : BddAbove {x | c ≤ g x}) :
    let b := sSup {x | c ≤ g x}
    g z * ∫ x in Ioi b, g x ≤ c * ∫ x in Ioi z, g x := by
  intro b
  by_cases hall : ∀ x > b, g x = 0
  · rw [setIntegral_eq_zero_of_forall_eq_zero fun x hx => hall x hx, mul_zero]
    exact mul_nonneg hc.le (setIntegral_nonneg measurableSet_Ioi fun x _ => hg.nonneg x)
  push Not at hall
  obtain ⟨x₀, hx₀, hgx₀⟩ := hall
  obtain ⟨hzb_lt, hgb⟩ := superlevel_boundary_eq hg hc hgz hbdd hx₀
    (lt_of_le_of_ne (hg.nonneg x₀) (Ne.symm hgx₀))
  let γ : ℝ := Real.log (g z / c) / (b - z)
  have hγ : 0 < γ := div_pos (Real.log_pos ((one_lt_div hc).2 hgz)) (by linarith)
  let h : ℝ → ℝ := fun t => g z * exp (-γ * (t - z))
  have h_eq : (fun t => h t) = fun t => (g z * exp (γ * z)) * exp ((-γ) * t) := by
    ext t
    dsimp only [h]
    rw [mul_assoc, ← exp_add]
    congr 2
    ring
  have hi_h (w : ℝ) : IntegrableOn h (Ioi w) := by
    change IntegrableOn (fun t => h t) (Ioi w)
    rw [h_eq]
    exact (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hγ) w).const_mul _
  have hexp_bz : exp (-γ * (b - z)) = c / g z := by
    have hbz_ne : b - z ≠ 0 := by linarith
    dsimp only [γ]
    rw [neg_mul, div_mul_cancel₀ _ hbz_ne, exp_neg,
      exp_log (div_pos (lt_trans hc hgz) hc), inv_div]
  have hi_exp (w : ℝ) : ∫ t in Ioi w, h t = h w / γ := by
    rw [h_eq, integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.2 hγ) w]
    dsimp only [h]
    rw [show g z * exp (γ * z) * (-exp ((-γ) * w) / -γ) =
      g z * (exp (γ * z) * exp (-γ * w)) / γ by ring, ← exp_add,
      show γ * z + -γ * w = -γ * (w - z) by ring]
  have hi_exp_b : ∫ t in Ioi b, h t = c / γ := by
    rw [hi_exp b]
    dsimp only [h]
    rw [hexp_bz, mul_div_cancel₀ _ (lt_trans hc hgz).ne']
  have hi_exp_zb : ∫ t in Ioc z b, h t = (g z - c) / γ := by
    have hu := setIntegral_union (Ioc_disjoint_Ioi_same (a := z) (b := b)) measurableSet_Ioi
      ((hi_h z).mono_set Ioc_subset_Ioi_self) (hi_h b)
    rw [Ioc_union_Ioi_eq_Ioi hzb_lt.le, hi_exp z] at hu
    have hhz : h z = g z := by simp [h]
    rw [hhz, hi_exp_b] at hu
    linarith [show (g z - c) / γ = g z / γ - c / γ by ring]
  have hA_le : ∫ t in Ioi b, g t ≤ c / γ := by
    rw [← hi_exp_b]
    refine setIntegral_mono_on hgi.integrableOn (hi_h b) measurableSet_Ioi fun t ht => ?_
    · rcases (hg.nonneg t).eq_or_lt with ht0 | hgt_pos
      · dsimp only [h]
        rw [← ht0]
        exact mul_nonneg (hc.le.trans hgz.le) (exp_pos _).le
      let v := (b - z) / (t - z)
      have hv_pos : 0 < v := div_pos (by linarith) (by linarith [mem_Ioi.1 ht])
      have htz_ne : t - z ≠ 0 := by linarith [mem_Ioi.1 ht]
      have hpt : (1 - v) • z + v • t = b := by
        simp only [smul_eq_mul, v]
        field_simp
        ring
      have hmid := hg.rpow_mul_le z t v ⟨hv_pos.le, (div_le_one (by linarith [mem_Ioi.1 ht])).2
        (by linarith [mem_Ioi.1 ht])⟩
      rw [hpt, hgb] at hmid
      have hht_pow : g z ^ (1 - v) * h t ^ v = c := by
        have hv_eq : -γ * (t - z) * v = -γ * (b - z) := by
          dsimp only [v]
          field_simp
        dsimp only [h]
        rw [mul_rpow (hc.le.trans hgz.le) (exp_pos _).le, ← Real.exp_mul, hv_eq, hexp_bz,
          ← mul_assoc, ← rpow_add (lt_trans hc hgz), sub_add_cancel, rpow_one,
          mul_div_cancel₀ _ (lt_trans hc hgz).ne']
      have hpow : g t ^ v ≤ h t ^ v :=
        le_of_mul_le_mul_left (hmid.trans_eq hht_pow.symm) (rpow_pos_of_pos (lt_trans hc hgz) _)
      exact (rpow_le_rpow_iff hgt_pos.le (mul_nonneg (hc.le.trans hgz.le) (exp_pos _).le)
        hv_pos).1 hpow
  have hB_ge : (g z - c) / γ ≤ ∫ t in Ioc z b, g t := by
    rw [← hi_exp_zb]
    have hhi : IntegrableOn h (Ioc z b) :=
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
        (continuous_id.sub continuous_const)))).continuousOn.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    refine setIntegral_mono_on hhi hgi.integrableOn measurableSet_Ioc fun t ht => ?_
    let u := (t - z) / (b - z)
    have hu : u ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith [ht.1]) (by linarith),
      (div_le_one (by linarith)).2 (by linarith [ht.2])⟩
    have hbz_ne : b - z ≠ 0 := by linarith
    have hpt : (1 - u) • z + u • b = t := by
      simp only [smul_eq_mul, u]
      field_simp
      ring
    have hmid := hg.rpow_mul_le z b u hu
    rw [hpt, hgb] at hmid
    refine le_trans (le_of_eq ?_) hmid
    calc h t
        = exp (Real.log (g z) + -γ * (t - z)) := by
            dsimp only [h]
            rw [exp_add, exp_log (lt_trans hc hgz)]
      _ = exp (Real.log (g z) * (1 - u) + Real.log c * u) := by
            congr 1
            dsimp only [γ, u]
            rw [Real.log_div (lt_trans hc hgz).ne' hc.ne']
            field_simp
            ring
      _ = g z ^ (1 - u) * c ^ u := by
            rw [exp_add, Real.exp_mul, Real.exp_mul, exp_log (lt_trans hc hgz), exp_log hc]
  have hsplit : ∫ t in Ioi z, g t = (∫ t in Ioc z b, g t) + ∫ t in Ioi b, g t := by
    have h1 := setIntegral_union (Ioc_disjoint_Ioi_same (a := z) (b := b)) measurableSet_Ioi
      hgi.integrableOn hgi.integrableOn
    rwa [Ioc_union_Ioi_eq_Ioi hzb_lt.le] at h1
  have hmul : (g z - c) * ∫ t in Ioi b, g t ≤ c * ∫ t in Ioc z b, g t :=
    (mul_le_mul_of_nonneg_left hA_le (by linarith)).trans
      (by
        have hc_mul := mul_le_mul_of_nonneg_left hB_ge hc.le
        linarith [show (g z - c) * (c / γ) = c * ((g z - c) / γ) by ring])
  calc g z * ∫ x in Ioi b, g x
      = (g z - c) * (∫ x in Ioi b, g x) + c * (∫ x in Ioi b, g x) := by ring
    _ ≤ c * (∫ x in Ioc z b, g x) + c * (∫ x in Ioi b, g x) := add_le_add hmul le_rfl
    _ = c * ((∫ x in Ioc z b, g x) + ∫ x in Ioi b, g x) := by ring
    _ = c * ∫ x in Ioi z, g x := by rw [← hsplit]

private theorem setIntegral_sublevel_le_of_lt_sSup {g : ℝ → ℝ} (hg : IsLogconcave g)
    (hgi : Integrable g) {c M' : ℝ} (hc : 0 < c) (hcM' : c < M')
    (hM'M : M' < sSup (Set.range g)) (hbdd : BddAbove (Set.range g)) :
    M' * ∫ x in {x | g x ≤ c}, g x ≤ c * ∫ x, g x := by
  obtain ⟨_, ⟨z, rfl⟩, hgz⟩ := (lt_csSup_iff hbdd (range_nonempty g)).1 hM'M
  let L : Set ℝ := {x | c ≤ g x}
  have hL_bdd : BddAbove L ∧ BddBelow L := by
    obtain ⟨C, d, _, hd, hdec⟩ := hg.exists_exp_decay hgi
    let B : ℝ := (Real.log (max C c / c) + 1) / d
    have hB_pos : 0 < B := by
      have hlog : 0 ≤ Real.log (max C c / c) :=
        Real.log_nonneg ((one_le_div hc).2 (le_max_right C c))
      positivity
    have habs : ∀ x ∈ L, |x| ≤ B := fun x hx => by
      by_contra hbad
      push Not at hbad
      have h1 : c ≤ max C c * exp (-d * |x|) :=
        hx.trans ((hdec x).trans (mul_le_mul_of_nonneg_right (le_max_left C c) (exp_pos _).le))
      have h2 : exp (d * |x|) ≤ max C c / c := by
        rw [neg_mul, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)] at h1
        exact (le_div_iff₀' hc).2 h1
      have h3 := Real.log_le_log (exp_pos _) h2
      rw [Real.log_exp] at h3
      have h4 : |x| ≤ Real.log (max C c / c) / d := (le_div_iff₀' hd).2 h3
      have h4' : (Real.log (max C c / c) + 1) / d = Real.log (max C c / c) / d + 1 / d := by ring
      dsimp only [B] at hbad
      linarith [show 0 < 1 / d by positivity]
    exact ⟨⟨B, fun x hx => (abs_le.1 (habs x hx)).2⟩, ⟨-B, fun x hx => (abs_le.1 (habs x hx)).1⟩⟩
  let a := sInf L
  let b := sSup L
  have hright := right_tail_setIntegral_le hg hgi hc (hcM'.trans hgz) hL_bdd.1
  have hneg_lc : IsLogconcave (fun x => g (-x)) :=
    hg.comp_affineMap (-(LinearMap.id (R := ℝ) (M := ℝ))).toAffineMap
  have hL_neg_bdd : BddAbove {x | c ≤ g (-x)} :=
    ⟨-a, fun x hx => by
      have hinf : a ≤ -x := csInf_le hL_bdd.2 (show -x ∈ L by simpa [L] using hx)
      linarith⟩
  have hleft_raw := right_tail_setIntegral_le hneg_lc hgi.comp_neg hc (z := -z)
    (by simpa using hcM'.trans hgz) hL_neg_bdd
  have hsub_neg : sSup {x | c ≤ g (-x)} = -a := by
    refine le_antisymm (csSup_le ⟨-z, by simpa using (hcM'.trans hgz).le⟩ fun x hx => by
      have hinf : a ≤ -x := csInf_le hL_bdd.2 (show -x ∈ L by simpa [L] using hx)
      linarith) ?_
    have hinf : -sSup {x | c ≤ g (-x)} ≤ a :=
      le_csInf ⟨z, (hcM'.trans hgz).le⟩ fun x hx => by
        have hsup : -x ≤ sSup {y | c ≤ g (-y)} :=
          le_csSup hL_neg_bdd (by simpa using (show c ≤ g x from hx))
        linarith
    linarith
  have hint_neg (s : ℝ) : ∫ x in Ioi (-s), g (-x) = ∫ x in Iio s, g x := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding g (Iio s)
    have hpre : Neg.neg ⁻¹' Iio s = Ioi (-s) := by
      ext x
      simp
    simpa [hpre] using hmp
  dsimp only at hleft_raw
  rw [hsub_neg, hint_neg a, hint_neg z] at hleft_raw
  have hleft : g z * ∫ x in Iio a, g x ≤ c * ∫ x in Iio z, g x := by simpa using hleft_raw
  have hsub_ae : ({x | g x ≤ c} : Set ℝ) ≤ᵐ[volume] (Iio a ∪ Ioi b : Set ℝ) := by
    have hsub : {x | g x ≤ c} \ {a, b} ⊆ Iio a ∪ Ioi b := fun x ⟨hx, hxab⟩ => by
      by_contra hnot
      simp only [mem_union, mem_Iio, mem_Ioi, not_or, not_lt] at hnot
      have hax : a < x := lt_of_le_of_ne hnot.1 (fun h => hxab (Or.inl h.symm))
      have hxb : x < b := lt_of_le_of_ne hnot.2 (fun h => hxab (Or.inr h))
      obtain ⟨u, hu, hux⟩ := (csInf_lt_iff hL_bdd.2 ⟨z, (hcM'.trans hgz).le⟩).1 hax
      obtain ⟨v, hv, hxv⟩ := (lt_csSup_iff hL_bdd.1 ⟨z, (hcM'.trans hgz).le⟩).1 hxb
      have hmid_gt (w t : ℝ) (hw : c ≤ g w) (ht0 : 0 < t) (ht1 : t ≤ 1)
          (hpt : (1 - t) • w + t • z = x) : False := by
        have hmid := hg.rpow_mul_le w z t ⟨ht0.le, ht1⟩
        rw [hpt] at hmid
        have hgt : c < g w ^ (1 - t) * g z ^ t := by
          have h1 : c ^ (1 - t) ≤ g w ^ (1 - t) := rpow_le_rpow hc.le hw (sub_nonneg.2 ht1)
          have h2 : c ^ t < g z ^ t := rpow_lt_rpow hc.le (hcM'.trans hgz) ht0
          calc c = c ^ (1 - t) * c ^ t := by rw [← rpow_add hc, sub_add_cancel, rpow_one]
            _ < g w ^ (1 - t) * g z ^ t := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h1 h2
                (rpow_nonneg hc.le _) (rpow_pos_of_pos (lt_of_lt_of_le hc hw) _)
        linarith [show g x ≤ c from hx]
      rcases lt_trichotomy x z with hxz | rfl | hxz
      · exact hmid_gt u ((x - u) / (z - u)) hu (div_pos (by linarith) (by linarith))
          ((div_le_one (by linarith)).2 (by linarith)) (by
            have hzu : z - u ≠ 0 := by linarith
            simp only [smul_eq_mul]
            field_simp
            ring)
      · linarith [hcM'.trans hgz, show g x ≤ c from hx]
      · exact hmid_gt v ((v - x) / (v - z)) hv (div_pos (by linarith) (by linarith))
          ((div_le_one (by linarith)).2 (by linarith)) (by
            have hvz : v - z ≠ 0 := by linarith
            simp only [smul_eq_mul]
            field_simp
            ring)
    have hnull : volume ({a, b} : Set ℝ) = 0 :=
      measure_union_null (measure_singleton a) (measure_singleton b)
    change ∀ᵐ x, x ∈ {x | g x ≤ c} → x ∈ Iio a ∪ Ioi b
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) hnull
    by_contra hnot
    exact hx (fun hxmem => hsub ⟨hxmem, hnot⟩)
  have hint_sub : ∫ x in {x | g x ≤ c}, g x ≤ (∫ x in Iio a, g x) + ∫ x in Ioi b, g x := by
    have hle1 : ∫ x in {x | g x ≤ c}, g x ≤ ∫ x in Iio a ∪ Ioi b, g x :=
      setIntegral_mono_set hgi.integrableOn (.of_forall hg.nonneg) hsub_ae
    have hle2 : ∫ x in Iio a ∪ Ioi b, g x ≤ (∫ x in Iio a, g x) + ∫ x in Ioi b, g x := by
      rw [← integral_indicator (measurableSet_Iio.union measurableSet_Ioi),
        ← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
        ← integral_add (hgi.indicator measurableSet_Iio) (hgi.indicator measurableSet_Ioi)]
      refine integral_mono (hgi.indicator (measurableSet_Iio.union measurableSet_Ioi))
        ((hgi.indicator measurableSet_Iio).add (hgi.indicator measurableSet_Ioi)) fun x => ?_
      by_cases h1 : x ∈ Iio a <;> by_cases h2 : x ∈ Ioi b
      · simp only [mem_union, indicator_apply, h1, h2, or_self, ↓reduceIte]
        linarith [hg.nonneg x]
      · simp only [mem_union, indicator_apply, h1, h2, or_false, ↓reduceIte, add_zero, le_refl]
      · simp only [mem_union, indicator_apply, h1, h2, false_or, ↓reduceIte, zero_add, le_refl]
      · simp only [mem_union, indicator_apply, h1, h2, or_self, ↓reduceIte, add_zero, le_refl]
    exact hle1.trans hle2
  have hsplit_z : (∫ x in Iio z, g x) + (∫ x in Ioi z, g x) = ∫ x, g x := by
    have hcom := integral_add_compl (s := Iio z) measurableSet_Iio hgi
    rwa [compl_Iio, integral_Ici_eq_integral_Ioi] at hcom
  have hI_nn : 0 ≤ ∫ x in {x | g x ≤ c}, g x := integral_nonneg fun x => hg.nonneg x
  calc M' * ∫ x in {x | g x ≤ c}, g x
      ≤ g z * ∫ x in {x | g x ≤ c}, g x := mul_le_mul_of_nonneg_right hgz.le hI_nn
    _ ≤ g z * ((∫ x in Iio a, g x) + ∫ x in Ioi b, g x) :=
        mul_le_mul_of_nonneg_left hint_sub (hg.nonneg z)
    _ = (g z * ∫ x in Iio a, g x) + g z * ∫ x in Ioi b, g x := by ring
    _ ≤ (c * ∫ x in Iio z, g x) + c * ∫ x in Ioi z, g x := add_le_add hleft hright
    _ = c * ((∫ x in Iio z, g x) + ∫ x in Ioi z, g x) := by ring
    _ = c * ∫ x, g x := by rw [hsplit_z]

/-- For an integrable 1D log-concave function `g : ℝ → ℝ` and `c ≥ 0`,
`∫ x in {x | g x ≤ c}, g x ≤ (c / sSup (Set.range g)) * ∫ x, g x`
([LovaszVempala2007], Lemma 5.6(a), pp. 18–19). -/
theorem setIntegral_le_div_sSup_mul {g : ℝ → ℝ} (hg : IsLogconcave g) (hgi : Integrable g)
    {c : ℝ} (hc : 0 ≤ c) :
    ∫ x in {x | g x ≤ c}, g x ≤ c / sSup (Set.range g) * ∫ x, g x := by
  have hint_nn : 0 ≤ ∫ x, g x := integral_nonneg hg.nonneg
  rcases hint_nn.eq_or_lt with h0 | hpos
  · have hae : g =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg hg.nonneg hgi).1 h0.symm
    rw [← h0, mul_zero, integral_eq_zero_of_ae (ae_restrict_of_ae hae)]
  obtain ⟨hbdd_range, hM_pos⟩ := bddAbove_of_isLogconcave hg hgi hpos
  let M := sSup (Set.range g)
  rcases hc.eq_or_lt with rfl | hc_pos
  · have h0 : ∫ x in {x | g x ≤ 0}, g x = 0 := setIntegral_eq_zero_of_forall_eq_zero
      fun x hx => le_antisymm hx (hg.nonneg x)
    rw [h0, zero_div, zero_mul]
  rcases le_or_gt M c with hMc | hcM
  · have hle : ∫ x in {x | g x ≤ c}, g x ≤ ∫ x, g x :=
      setIntegral_le_integral hgi (.of_forall hg.nonneg)
    exact hle.trans (le_mul_of_one_le_left hint_nn ((one_le_div hM_pos).2 hMc))
  rw [div_mul_eq_mul_div, le_div_iff₀' hM_pos]
  by_contra hlt
  push Not at hlt
  have hI_pos : 0 < ∫ x in {x | g x ≤ c}, g x := by
    have hnn : 0 ≤ ∫ x in {x | g x ≤ c}, g x := integral_nonneg fun x => hg.nonneg x
    by_contra hle
    push Not at hle
    have hI0 : ∫ x in {x | g x ≤ c}, g x = 0 := le_antisymm hle hnn
    rw [hI0, mul_zero] at hlt
    linarith [mul_nonneg hc_pos.le hint_nn]
  let I := ∫ x in {x | g x ≤ c}, g x
  let M' := max ((c + M) / 2) (((c * ∫ x, g x) / I + M) / 2)
  have hdiv_lt : (c * ∫ x, g x) / I < M := (div_lt_iff₀ hI_pos).2 hlt
  have hcM' : c < M' := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hM'M : M' < M := max_lt (by linarith) (by linarith)
  have hbound := setIntegral_sublevel_le_of_lt_sSup hg hgi hc_pos hcM' hM'M hbdd_range
  have hgt_div : (c * ∫ x, g x) / I < M' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hlt_bound : c * ∫ x, g x < M' * I := (div_lt_iff₀ hI_pos).1 hgt_div
  linarith

end Sublevel1D

section SuperlevelVolume

private theorem measure_superlevel_le_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {f : E → ℝ} (hf : IsLogconcave f)
    {μ : Measure E} [μ.IsAddHaarMeasure] {s t M : ℝ} (hs : 0 < s) (hst : s < t) (htM : t < M)
    (hz : ∃ z : E, M ≤ f z) :
    μ {x | s ≤ f x} ≤
      ENNReal.ofReal ((Real.log (M / s) / Real.log (M / t)) ^ Module.finrank ℝ E) *
        μ {x | t ≤ f x} := by
  obtain ⟨z, hzM⟩ := hz
  have ht_pos : 0 < t := hs.trans hst
  have hM_pos : 0 < M := ht_pos.trans htM
  have hlog_t : 0 < Real.log (M / t) := Real.log_pos ((one_lt_div ht_pos).2 htM)
  have hlog_s : 0 < Real.log (M / s) := Real.log_pos ((one_lt_div hs).2 (hst.trans htM))
  let u : ℝ := Real.log (M / t) / Real.log (M / s)
  let r : ℝ := Real.log (M / s) / Real.log (M / t)
  have hu_pos : 0 < u := div_pos hlog_t hlog_s
  have hu_le : u ≤ 1 := (div_le_one hlog_s).2 (Real.log_le_log (div_pos hM_pos ht_pos)
    (div_le_div_of_nonneg_left hM_pos.le hs hst.le))
  have hr_pos : 0 < r := div_pos hlog_s hlog_t
  have hru : r * u = 1 := by
    dsimp only [r, u]
    field_simp
  have hsub : {x | s ≤ f x} ⊆
      (fun y => z + y) '' (r • ((fun y => y - z) '' {x | t ≤ f x})) := by
    intro a ha
    let b := (1 - u) • z + u • a
    have hfb : t ≤ f b := by
      have hmid := hf.rpow_mul_le z a u ⟨hu_pos.le, hu_le⟩
      refine le_trans (le_of_eq ?_) ((mul_le_mul (rpow_le_rpow hM_pos.le hzM (sub_nonneg.2 hu_le))
        (rpow_le_rpow hs.le ha hu_pos.le) (rpow_nonneg hs.le _)
        (rpow_nonneg (hf.nonneg z) _)).trans hmid)
      rw [← exp_log ht_pos, ← exp_log hM_pos, ← exp_log hs, ← Real.exp_mul, ← Real.exp_mul,
        ← exp_add]
      congr 1
      dsimp only [u]
      have hlogs_ne : Real.log M - Real.log s ≠ 0 := by
        rw [← Real.log_div hM_pos.ne' hs.ne']
        exact hlog_s.ne'
      rw [Real.log_div hM_pos.ne' ht_pos.ne', Real.log_div hM_pos.ne' hs.ne']
      field_simp
      ring
    refine ⟨a - z, ⟨(1 / r) • (a - z), ?_, ?_⟩, add_sub_cancel z a⟩
    · refine ⟨b, hfb, ?_⟩
      dsimp only [b]
      rw [show (1 - u) • z + u • a - z = u • (a - z) by
        rw [sub_smul, one_smul, smul_sub]
        abel]
      congr 1
      have hru' : 1 / r = u := by
        rw [one_div]
        exact (eq_inv_of_mul_eq_one_right hru).symm
      exact hru'.symm
    · dsimp only
      rw [smul_smul, mul_one_div_cancel hr_pos.ne', one_smul]
  have himg1 : ∀ S : Set E, μ ((fun y => z + y) '' S) = μ S := fun S => by
    have heq : (fun y => z + y) '' S = (fun w => -z + w) ⁻¹' S := by
      ext w
      refine ⟨fun ⟨y, hy, hyw⟩ => by simpa [← hyw] using hy,
        fun hw => ⟨-z + w, hw, add_neg_cancel_left z w⟩⟩
    rw [heq, measure_preimage_add]
  have himg2 : μ ((fun y => y - z) '' {x | t ≤ f x}) = μ {x | t ≤ f x} := by
    have heq : (fun y => y - z) '' {x | t ≤ f x} = (fun w => w + z) ⁻¹' {x | t ≤ f x} := by
      ext w
      simp [sub_eq_iff_eq_add]
    rw [heq, measure_preimage_add_right]
  refine (measure_mono hsub).trans_eq ?_
  rw [himg1, Measure.addHaar_smul, himg2, abs_of_pos (pow_pos hr_pos _)]

/-- Level-set volume scaling for finite-dimensional log-concave functions
([LovaszVempala2007], Lemma 5.19, p. 30): for `0 < s < t < sSup (Set.range f)` and an additive
Haar measure `μ` on a finite-dimensional real normed space `E`,
`μ {x | s ≤ f x} ≤ ENNReal.ofReal ((log (M / s) / log (M / t)) ^ finrank ℝ E) * μ {x | t ≤ f x}`
with `M = sSup (Set.range f)`. -/
theorem measure_superlevel_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {f : E → ℝ} (hf : IsLogconcave f)
    {μ : Measure E} [μ.IsAddHaarMeasure] (hbdd : BddAbove (Set.range f)) {s t : ℝ}
    (hs : 0 < s) (hst : s < t) (htM : t < sSup (Set.range f)) :
    let M := sSup (Set.range f)
    μ {x | s ≤ f x} ≤
      ENNReal.ofReal ((Real.log (M / s) / Real.log (M / t)) ^ Module.finrank ℝ E) *
        μ {x | t ≤ f x} := by
  intro M
  rcases eq_or_ne (μ {x | t ≤ f x}) ⊤ with htop | hfin
  · have ht_pos : 0 < t := hs.trans hst
    have hM_pos : 0 < M := ht_pos.trans htM
    have hpos : 0 < (Real.log (M / s) / Real.log (M / t)) ^ Module.finrank ℝ E :=
      pow_pos (div_pos (Real.log_pos ((one_lt_div hs).2 (hst.trans htM)))
        (Real.log_pos ((one_lt_div ht_pos).2 htM))) _
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hpos).ne']
    exact le_top
  let φ : ℝ → ℝ≥0∞ := fun m =>
    ENNReal.ofReal ((Real.log (m / s) / Real.log (m / t)) ^ Module.finrank ℝ E) *
      μ {x | t ≤ f x}
  have hcont : ContinuousAt (fun m : ℝ =>
      (Real.log (m / s) / Real.log (m / t)) ^ Module.finrank ℝ E) M := by
    have ht_pos : 0 < t := hs.trans hst
    have hM_pos : 0 < M := ht_pos.trans htM
    have hlog_ne : Real.log (M / t) ≠ 0 :=
      (Real.log_pos ((one_lt_div ht_pos).2 htM)).ne'
    refine ContinuousAt.pow ?_ _
    refine ContinuousAt.div ?_ ?_ hlog_ne
    · exact ((Real.continuousAt_log (div_pos hM_pos hs).ne').comp
        (f := fun m : ℝ => m / s) (continuousAt_id.div_const s))
    · exact ((Real.continuousAt_log (div_pos hM_pos ht_pos).ne').comp
        (f := fun m : ℝ => m / t) (continuousAt_id.div_const t))
  have htend : Tendsto φ (𝓝[<] M) (𝓝 (φ M)) := by
    have h1 := (ENNReal.continuous_ofReal.continuousAt.comp hcont).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio M))
    exact ENNReal.Tendsto.mul_const h1 (Or.inr hfin)
  refine ge_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsLT htM] with m hm
  obtain ⟨_, ⟨z, rfl⟩, hzm⟩ := (lt_csSup_iff hbdd (range_nonempty f)).1 hm.2
  exact measure_superlevel_le_of_le hf hs hst hm.1 ⟨z, hzm.le⟩

private theorem measureReal_superlevel_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {f : E → ℝ} (hf : IsLogconcave f)
    {μ : Measure E} [μ.IsAddHaarMeasure] (hbdd : BddAbove (Set.range f)) {s t : ℝ}
    (hs : 0 < s) (hst : s < t) (htM : t < sSup (Set.range f)) (hfin : μ {x | t ≤ f x} ≠ ⊤) :
    let M := sSup (Set.range f)
    μ.real {x | s ≤ f x} ≤
      (Real.log (M / s) / Real.log (M / t)) ^ Module.finrank ℝ E * μ.real {x | t ≤ f x} := by
  intro M
  have hr_nn : 0 ≤ (Real.log (M / s) / Real.log (M / t)) ^ Module.finrank ℝ E :=
    pow_nonneg (div_nonneg (Real.log_pos ((one_lt_div hs).2 (hst.trans htM))).le
      (Real.log_pos ((one_lt_div (hs.trans hst)).2 htM)).le) _
  have hm := measure_superlevel_le hf (μ := μ) hbdd hs hst htM
  dsimp only at hm
  ennreal_to_real at hm
  simpa only [← measureReal_def] using hm

private theorem measure_eq_level_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {f : E → ℝ} (hf : IsLogconcave f)
    {μ : Measure E} [μ.IsAddHaarMeasure] {c : ℝ} (hc : 0 < c) (hz : ∃ z : E, c < f z) :
    μ {x | f x = c} = 0 := by
  obtain ⟨z, hfz⟩ := hz
  have hsub : {x | f x = c} ⊆ frontier {y | c ≤ f y} := fun x hx => by
    refine ⟨subset_closure (le_of_eq hx.symm), fun hxint => ?_⟩
    have htend : Tendsto (fun ε : ℝ => x + ε • (x - z)) (𝓝[>] 0) (𝓝 x) := by
      have h0 : Tendsto (fun ε : ℝ => x + ε • (x - z)) (𝓝 0) (𝓝 (x + (0 : ℝ) • (x - z))) :=
        tendsto_const_nhds.add (continuousAt_id.smul_const _)
      simpa using h0.mono_left nhdsWithin_le_nhds
    obtain ⟨ε, hmem, hε⟩ :=
      ((htend.eventually (isOpen_interior.mem_nhds hxint)).and self_mem_nhdsWithin).exists
    let y := x + ε • (x - z)
    have hy : c ≤ f y := interior_subset hmem
    let t := ε / (1 + ε)
    have ht0 : 0 < t := div_pos hε (by linarith)
    have ht1 : t < 1 := (div_lt_one (by linarith)).2 (by linarith)
    have hpt : (1 - t) • y + t • z = x := by
      simp only [y, t]
      have h1e : (1 + ε : ℝ) ≠ 0 := by linarith
      have h1 : (1 - ε / (1 + ε)) * ε = ε / (1 + ε) := by
        field_simp
        ring
      have h2 : (1 - ε / (1 + ε)) + ε / (1 + ε) = 1 := by ring
      calc (1 - ε / (1 + ε)) • (x + ε • (x - z)) + (ε / (1 + ε)) • z
          = ((1 - ε / (1 + ε)) + ε / (1 + ε)) • x := by
              rw [smul_add, smul_smul, h1]
              module
        _ = x := by rw [h2, one_smul]
    have hmid := hf.rpow_mul_le y z t ⟨ht0.le, ht1.le⟩
    rw [hpt] at hmid
    have hgt : c < c ^ (1 - t) * f z ^ t := by
      calc c = c ^ (1 - t) * c ^ t := by rw [← rpow_add hc, sub_add_cancel, rpow_one]
        _ < c ^ (1 - t) * f z ^ t := mul_lt_mul_of_pos_left
            (rpow_lt_rpow hc.le hfz ht0) (rpow_pos_of_pos hc _)
    have hle : c ^ (1 - t) * f z ^ t ≤ f y ^ (1 - t) * f z ^ t :=
      mul_le_mul_of_nonneg_right (rpow_le_rpow hc.le hy (sub_nonneg.2 ht1.le))
        (rpow_nonneg (hf.nonneg z) _)
    linarith [show f x = c from hx]
  exact measure_mono_null hsub ((hf.convex_superlevel c).addHaar_frontier μ)

private theorem integrableOn_Ioi_pow_mul_exp_neg {A : ℝ} (hA : 0 ≤ A) (k : ℕ) :
    IntegrableOn (fun y : ℝ => y ^ k * exp (-y)) (Ioi A) := by
  refine ((integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (k : ℝ)) (b := 1)
    (by linarith) one_pos one_pos).mono_set (Ioi_subset_Ioi hA)).congr_fun (fun y _ => ?_)
    measurableSet_Ioi
  simp [rpow_natCast, rpow_one]

private theorem integral_Ioi_pow_mul_exp_neg (m : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    ∫ y in Ioi A, y ^ m * exp (-y) =
      (m.factorial : ℝ) * exp (-A) * ∑ k ∈ Finset.range (m + 1), A ^ k / (k.factorial : ℝ) := by
  induction m with
  | zero =>
    simpa [Finset.range_one] using integral_exp_mul_Ioi (a := -1) (by norm_num) A
  | succ m ih =>
    have hd : ∀ y ∈ Ici A,
        HasDerivAt (fun t => -(t ^ (m + 1) * exp (-t)))
          (y ^ (m + 1) * exp (-y) - (m + 1 : ℝ) * (y ^ m * exp (-y))) y := fun y _ => by
      have h1 : HasDerivAt (fun t : ℝ => t ^ (m + 1)) ((m + 1 : ℝ) * y ^ m) y := by
        simpa using hasDerivAt_pow (m + 1) y
      have h2 : HasDerivAt (fun t : ℝ => exp (-t)) (-exp (-y)) y := by
        simpa using (hasDerivAt_id y).neg.exp
      exact ((h1.mul h2).neg).congr_deriv (by simp only [pow_succ]; ring)
    have him := integrableOn_Ioi_pow_mul_exp_neg hA m
    have him1 := integrableOn_Ioi_pow_mul_exp_neg hA (m + 1)
    have him' : IntegrableOn (fun y => (m + 1 : ℝ) * (y ^ m * exp (-y))) (Ioi A) :=
      him.const_mul _
    have hsub : (fun y => y ^ (m + 1) * exp (-y) - (m + 1 : ℝ) * (y ^ m * exp (-y))) =
        (fun y => y ^ (m + 1) * exp (-y)) - (fun y => (m + 1 : ℝ) * (y ^ m * exp (-y))) := rfl
    have hint : IntegrableOn (fun y => y ^ (m + 1) * exp (-y) -
        (m + 1 : ℝ) * (y ^ m * exp (-y))) (Ioi A) :=
      hsub ▸ him1.sub him'
    have htend : Tendsto (fun t : ℝ => -(t ^ (m + 1) * exp (-t))) atTop (𝓝 0) := by
      have := (tendsto_pow_mul_exp_neg_atTop_nhds_zero (m + 1)).neg
      rwa [neg_zero] at this
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint htend
    rw [integral_sub him1 him', integral_const_mul, zero_sub, neg_neg] at hftc
    have heq : ∫ y in Ioi A, y ^ (m + 1) * exp (-y) =
        A ^ (m + 1) * exp (-A) + (m + 1 : ℝ) * ∫ y in Ioi A, y ^ m * exp (-y) := by linarith
    have hsum : ∑ k ∈ Finset.range (m + 1 + 1), A ^ k / (k.factorial : ℝ) =
        (∑ k ∈ Finset.range (m + 1), A ^ k / (k.factorial : ℝ)) +
          A ^ (m + 1) / ((m + 1).factorial : ℝ) := Finset.sum_range_succ _ _
    rw [heq, ih, hsum, Nat.factorial_succ, mul_add]
    push_cast
    have hfac_ne : (m.factorial : ℝ) ≠ 0 := by positivity
    have hm1_ne : (m + 1 : ℝ) ≠ 0 := by positivity
    field_simp
    ring

private theorem integral_Ioc_log_div_pow (m : ℕ) {M A : ℝ} (hM : 0 < M) (hA : 0 < A) :
    IntegrableOn (fun s => (Real.log (M / s)) ^ (m + 1)) (Ioc 0 (M * exp (-A))) ∧
      ∫ s in Ioc 0 (M * exp (-A)), (Real.log (M / s)) ^ (m + 1) =
        M * (A ^ (m + 1) * exp (-A) + (m + 1 : ℝ) * ∫ y in Ioi A, y ^ m * exp (-y)) ∧
      ∫ s in Ioc (M * exp (-A)) M, (Real.log (M / s)) ^ (m + 1) =
        M * (((m + 1).factorial : ℝ) - A ^ (m + 1) * exp (-A) -
          (m + 1 : ℝ) * ∫ y in Ioi A, y ^ m * exp (-y)) := by
  let φ : ℝ → ℝ := fun y => M * exp (-y)
  have hφ_deriv (y : ℝ) : HasDerivAt φ (-M * exp (-y)) y := by
    have := ((hasDerivAt_id y).neg.exp).const_mul M
    exact this.congr_deriv (by simp only [Pi.neg_apply, id_eq]; ring)
  have hφ_inj : InjOn φ univ := fun x _ y _ hxy => by
    dsimp only [φ] at hxy
    exact neg_inj.1 (exp_injective (mul_left_cancel₀ hM.ne' hxy))
  have himg1 : φ '' Ioi A = Ioo 0 (M * exp (-A)) := by
    ext s
    refine ⟨?_, fun ⟨hs0, hsM⟩ => ?_⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨mul_pos hM (exp_pos _), mul_lt_mul_of_pos_left (exp_lt_exp.2 (neg_lt_neg hy)) hM⟩
    · refine ⟨-Real.log (s / M), ?_, ?_⟩
      · have hlt : s / M < exp (-A) := (div_lt_iff₀ hM).2 (by linarith)
        have hl := Real.log_lt_log (div_pos hs0 hM) hlt
        rw [Real.log_exp] at hl
        rw [mem_Ioi]
        linarith
      · dsimp only [φ]
        rw [neg_neg, exp_log (div_pos hs0 hM), mul_div_cancel₀ _ hM.ne']
  have himg2 : φ '' Ioo 0 A = Ioo (M * exp (-A)) M := by
    ext s
    refine ⟨?_, fun ⟨hsA, hsM⟩ => ?_⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨mul_lt_mul_of_pos_left (exp_lt_exp.2 (neg_lt_neg hy.2)) hM, ?_⟩
      simpa [φ] using mul_lt_mul_of_pos_left (exp_lt_one_iff.2 (neg_lt_zero.2 hy.1)) hM
    · refine ⟨-Real.log (s / M), ⟨?_, ?_⟩, ?_⟩
      · have hl := Real.log_lt_log (div_pos (lt_trans (mul_pos hM (exp_pos _)) hsA) hM)
          ((div_lt_one hM).2 hsM)
        rw [Real.log_one] at hl
        linarith
      · have hlt : exp (-A) < s / M := (lt_div_iff₀ hM).2 (by linarith)
        have hl := Real.log_lt_log (exp_pos _) hlt
        rw [Real.log_exp] at hl
        linarith
      · dsimp only [φ]
        rw [neg_neg, exp_log (div_pos (lt_trans (mul_pos hM (exp_pos _)) hsA) hM),
          mul_div_cancel₀ _ hM.ne']
  have hlog_φ (y : ℝ) : Real.log (M / φ y) = y := by
    dsimp only [φ]
    rw [div_mul_eq_div_div, div_self hM.ne', one_div, Real.log_inv, Real.log_exp, neg_neg]
  have hcov_eq (y : ℝ) : |-M * exp (-y)| • (Real.log (M / φ y)) ^ (m + 1) =
      M * (y ^ (m + 1) * exp (-y)) := by
    rw [abs_of_neg (by linarith [mul_pos hM (exp_pos (-y))]), smul_eq_mul, hlog_φ]
    ring
  have h1_ioo : ∫ s in Ioo 0 (M * exp (-A)), (Real.log (M / s)) ^ (m + 1) =
      M * ∫ y in Ioi A, y ^ (m + 1) * exp (-y) := by
    rw [← himg1, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun y _ => (hφ_deriv y).hasDerivWithinAt) (hφ_inj.mono (subset_univ _)),
      ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun y _ => hcov_eq y
  have h2_ioo : ∫ s in Ioo (M * exp (-A)) M, (Real.log (M / s)) ^ (m + 1) =
      M * ∫ y in Ioo 0 A, y ^ (m + 1) * exp (-y) := by
    rw [← himg2, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun y _ => (hφ_deriv y).hasDerivWithinAt) (hφ_inj.mono (subset_univ _)),
      ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun y _ => hcov_eq y
  have hsplit_y : ∫ y in Ioi (0 : ℝ), y ^ (m + 1) * exp (-y) =
      (∫ y in Ioo 0 A, y ^ (m + 1) * exp (-y)) + ∫ y in Ioi A, y ^ (m + 1) * exp (-y) := by
    have hu := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      ((integrableOn_Ioi_pow_mul_exp_neg le_rfl (m + 1)).mono_set Ioc_subset_Ioi_self)
      (integrableOn_Ioi_pow_mul_exp_neg hA.le (m + 1))
    rwa [Ioc_union_Ioi_eq_Ioi hA.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc] at hu
  have hstep : ∫ y in Ioi A, y ^ (m + 1) * exp (-y) =
      A ^ (m + 1) * exp (-A) + (m + 1 : ℝ) * ∫ y in Ioi A, y ^ m * exp (-y) := by
    rw [integral_Ioi_pow_mul_exp_neg (m + 1) hA.le, integral_Ioi_pow_mul_exp_neg m hA.le,
      Finset.sum_range_succ, Nat.factorial_succ, mul_add]
    push_cast
    field_simp
    ring
  have h0_val : ∫ y in Ioi (0 : ℝ), y ^ (m + 1) * exp (-y) = ((m + 1).factorial : ℝ) := by
    have hsum0 : ∑ k ∈ Finset.range (m + 1 + 1), (0 : ℝ) ^ k / (k.factorial : ℝ) = 1 := by
      rw [Finset.sum_eq_single 0 (fun _ _ hk => by simp [hk]) (by simp)]
      simp
    rw [integral_Ioi_pow_mul_exp_neg (m + 1) le_rfl, neg_zero, exp_zero, mul_one, hsum0, mul_one]
  have h1_int_ioo :
      IntegrableOn (fun s => (Real.log (M / s)) ^ (m + 1)) (Ioo 0 (M * exp (-A))) := by
    rw [← himg1, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun y _ => (hφ_deriv y).hasDerivWithinAt) (hφ_inj.mono (subset_univ _))]
    exact IntegrableOn.congr_fun ((integrableOn_Ioi_pow_mul_exp_neg hA.le (m + 1)).const_mul M)
      (fun y _ => (hcov_eq y).symm) measurableSet_Ioi
  rw [← integrableOn_congr_set_ae Ioo_ae_eq_Ioc,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  refine ⟨h1_int_ioo, by rw [h1_ioo, hstep], ?_⟩
  have hsub_y : ∫ y in Ioo 0 A, y ^ (m + 1) * exp (-y) =
      ((m + 1).factorial : ℝ) - A ^ (m + 1) * exp (-A) -
        (m + 1 : ℝ) * ∫ y in Ioi A, y ^ m * exp (-y) := by linarith
  rw [h2_ioo, hsub_y]

private theorem exp_neg_sum_div_factorial_le (m : ℕ) (hm : 1 ≤ m) {β : ℝ} (hβ : 2 ≤ β) :
    exp (-β * (m : ℝ)) * ∑ k ∈ Finset.range (m + 1), (β * (m : ℝ)) ^ k / (k.factorial : ℝ) ≤
      (exp (1 - β) * β) ^ m := by
  let A : ℝ := β * (m : ℝ)
  have hA : 2 * (m : ℝ) ≤ A := by nlinarith
  have hsum : ∑ k ∈ Finset.range (m + 1), A ^ k / (k.factorial : ℝ) ≤
      2 * (A ^ m / (m.factorial : ℝ)) := by
    have hstep : ∀ k ≤ m,
        ∑ i ∈ Finset.range (k + 1), A ^ i / (i.factorial : ℝ) ≤
          (2 - 2⁻¹ ^ k) * (A ^ k / (k.factorial : ℝ)) := by
      intro k hk
      induction k with
      | zero =>
        simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
          Nat.cast_one, div_one]
        norm_num
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have hprev := ih (Nat.le_of_succ_le hk)
        have hratio :
            A ^ k / (k.factorial : ℝ) ≤ 2⁻¹ * (A ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
          have hk1 : 2 * (k + 1 : ℝ) ≤ A := by cast_linarith [hk]
          have hfac : ((k + 1).factorial : ℝ) = (k + 1 : ℝ) * (k.factorial : ℝ) := by
            rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          rw [hfac, pow_succ, show 2⁻¹ * (A ^ k * A / ((k + 1 : ℝ) * (k.factorial : ℝ))) =
            (A ^ k / (k.factorial : ℝ)) * (A / (2 * (k + 1 : ℝ))) by
              have : (k + 1 : ℝ) ≠ 0 := by positivity
              have : (k.factorial : ℝ) ≠ 0 := by positivity
              field_simp]
          exact le_mul_of_one_le_right (by positivity) ((one_le_div (by positivity)).2 hk1)
        have h1 : ∑ i ∈ Finset.range (k + 1), A ^ i / (i.factorial : ℝ) ≤
            (2 - (2 : ℝ)⁻¹ ^ k) * ((2 : ℝ)⁻¹ * (A ^ (k + 1) / ((k + 1).factorial : ℝ))) :=
          hprev.trans (mul_le_mul_of_nonneg_left hratio (by
            have : (2⁻¹ : ℝ) ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
            linarith))
        have heq : (2 - (2 : ℝ)⁻¹ ^ k) * (2 : ℝ)⁻¹ + 1 = 2 - (2 : ℝ)⁻¹ ^ (k + 1) := by
          rw [pow_succ]
          ring
        calc ∑ i ∈ Finset.range (k + 1), A ^ i / (i.factorial : ℝ) +
              A ^ (k + 1) / ((k + 1).factorial : ℝ)
            ≤ (2 - (2 : ℝ)⁻¹ ^ k) * ((2 : ℝ)⁻¹ * (A ^ (k + 1) / ((k + 1).factorial : ℝ))) +
                1 * (A ^ (k + 1) / ((k + 1).factorial : ℝ)) :=
              add_le_add h1 (by rw [one_mul])
          _ = ((2 - (2 : ℝ)⁻¹ ^ k) * (2 : ℝ)⁻¹ + 1) * (A ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
              ring
          _ = (2 - (2 : ℝ)⁻¹ ^ (k + 1)) * (A ^ (k + 1) / ((k + 1).factorial : ℝ)) := by rw [heq]
    have hfin := hstep m le_rfl
    have hnn : 0 ≤ (2⁻¹ : ℝ) ^ m := by positivity
    have hpos : 0 ≤ A ^ m / (m.factorial : ℝ) := div_nonneg (pow_nonneg (by positivity) _)
      (Nat.cast_nonneg _)
    nlinarith
  have hfac_bound : ∀ k : ℕ, 1 ≤ k → 2 * ((k : ℝ) ^ k / (k.factorial : ℝ)) ≤ exp k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      have : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
      simpa using this
    | succ k hk ih =>
      have hk_pos : (0 : ℝ) < k := by positivity
      have hexp1 : 1 + 1 / (k : ℝ) ≤ exp (1 / (k : ℝ)) := by
        linarith [add_one_le_exp (1 / (k : ℝ))]
      have hpow : (1 + 1 / (k : ℝ)) ^ k ≤ exp 1 := by
        have h1 := pow_le_pow_left₀ (by positivity) hexp1 k
        rwa [← exp_natCast_mul, mul_one_div_cancel hk_pos.ne'] at h1
      have hfac : ((k + 1).factorial : ℝ) = (k + 1 : ℝ) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
      have hkfac_ne : (k.factorial : ℝ) ≠ 0 := by positivity
      have hid : 2 * (((k + 1 : ℕ) : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) =
          (1 + 1 / (k : ℝ)) ^ k * (2 * ((k : ℝ) ^ k / (k.factorial : ℝ))) := by
        push_cast
        rw [hfac, pow_succ, show 1 + 1 / (k : ℝ) = (k + 1 : ℝ) / (k : ℝ) by field_simp, div_pow]
        field_simp
      rw [hid, Nat.cast_add, Nat.cast_one, exp_add, mul_comm (exp (k : ℝ))]
      exact mul_le_mul hpow ih (by positivity) (exp_pos _).le
  have h2m := hfac_bound m hm
  have hAm : 2 * (A ^ m / (m.factorial : ℝ)) ≤ (exp 1 * β) ^ m := by
    calc 2 * (A ^ m / (m.factorial : ℝ))
        = β ^ m * (2 * ((m : ℝ) ^ m / (m.factorial : ℝ))) := by
          dsimp only [A]
          rw [mul_pow]
          ring
      _ ≤ β ^ m * exp m := mul_le_mul_of_nonneg_left h2m (pow_nonneg (by positivity) _)
      _ = (exp 1 * β) ^ m := by rw [mul_pow, ← exp_natCast_mul, mul_one, mul_comm]
  calc exp (-β * (m : ℝ)) * ∑ k ∈ Finset.range (m + 1), A ^ k / (k.factorial : ℝ)
      ≤ exp (-β * (m : ℝ)) * (exp 1 * β) ^ m :=
        mul_le_mul_of_nonneg_left (hsum.trans hAm) (exp_pos _).le
    _ = (exp (1 - β) * β) ^ m := by
        rw [mul_pow, mul_pow, ← exp_natCast_mul, ← mul_assoc, ← exp_add]
        congr 2
        rw [← exp_natCast_mul]
        congr 1
        ring

private theorem setIntegral_sublevel_exp_le_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {f : E → ℝ} (hf : IsLogconcave f)
    {μ : Measure E} [μ.IsAddHaarMeasure] (hfi : Integrable f μ) (hf1 : ∫ x, f x ∂μ = 1)
    {β : ℝ} (hβ : 2 ≤ β) {m : ℕ} (hm : 1 ≤ m) (hnm : Module.finrank ℝ E = m + 1) :
    let M := sSup (Set.range f)
    ∫ x in {x | f x ≤ exp (-β * (m : ℝ)) * M}, f x ∂μ ≤ (exp (1 - β) * β) ^ m := by
  intro M
  obtain ⟨hbdd, hM_pos⟩ := bddAbove_of_isLogconcave hf hfi (by linarith)
  let A : ℝ := β * (m : ℝ)
  have hA_pos : 0 < A := by positivity
  let c : ℝ := exp (-A) * M
  rw [show exp (-β * (m : ℝ)) * M = c by simp only [c, A, neg_mul]]
  have hc_pos : 0 < c := by positivity
  have hcM : c < M := mul_lt_of_lt_one_left hM_pos (exp_lt_one_iff.2 (by linarith))
  have hz_gt : ∃ z : E, c < f z := by
    obtain ⟨_, ⟨z, rfl⟩, hfz⟩ := (lt_csSup_iff hbdd (range_nonempty f)).1 hcM
    exact ⟨z, hfz⟩
  have hnull : μ {x | f x = c} = 0 := measure_eq_level_zero hf hc_pos hz_gt
  let V : ℝ → ℝ := fun s => μ.real {x | s ≤ f x}
  have hV_fin (s : ℝ) (hs : 0 < s) : μ {x | s ≤ f x} < ⊤ := measure_superlevel_lt_top hf hfi hs
  have hV_scal (s : ℝ) (hs : 0 < s) (hsM : s < M) :
      (s ≤ c → V s ≤ V c * (Real.log (M / s) / A) ^ (m + 1)) ∧
        (c ≤ s → V c * (Real.log (M / s) / A) ^ (m + 1) ≤ V s) := by
    have hlogc : Real.log (M / c) = A := by
      dsimp only [c]
      rw [mul_comm, div_mul_eq_div_div, div_self hM_pos.ne', one_div, Real.log_inv,
        Real.log_exp, neg_neg]
    refine ⟨fun hsc => ?_, fun hcs => ?_⟩
    · rcases hsc.eq_or_lt with rfl | hlt
      · rw [hlogc, div_self hA_pos.ne', one_pow, mul_one]
      · have hm := measureReal_superlevel_le hf (μ := μ) hbdd hs hlt hcM (hV_fin c hc_pos).ne
        dsimp only at hm
        rw [hnm, hlogc, mul_comm] at hm
        exact hm
    · rcases hcs.eq_or_lt with rfl | hlt
      · rw [hlogc, div_self hA_pos.ne', one_pow, mul_one]
      · have hm := measureReal_superlevel_le hf (μ := μ) hbdd hc_pos hlt hsM
          (hV_fin s (hc_pos.trans hlt)).ne
        dsimp only at hm
        rw [hnm, hlogc] at hm
        have hlog_s : 0 < Real.log (M / s) := Real.log_pos ((one_lt_div (hc_pos.trans hlt)).2 hsM)
        have hpow_pos : 0 < (A / Real.log (M / s)) ^ (m + 1) := pow_pos (div_pos hA_pos hlog_s) _
        calc V c * (Real.log (M / s) / A) ^ (m + 1)
            = V c / (A / Real.log (M / s)) ^ (m + 1) := by
              rw [div_pow, div_pow]
              field_simp
          _ ≤ V s := (div_le_iff₀' hpow_pos).2 hm
  have hS1 : NullMeasurableSet {x | f x ≤ c} μ := (hf.nullMeasurable μ) measurableSet_Iic
  have hV_c_eq : μ.real {x | c < f x} = V c := by
    have hae : ({x | c < f x} : Set E) =ᵐ[μ] {x | c ≤ f x} := ae_iff.2 <|
      measure_mono_null (fun x hx => by
        by_cases h1 : c < f x
        · simp [h1, h1.le] at hx
        · simp only [mem_ofPred_eq, h1, false_iff, not_not] at hx
          exact le_antisymm (not_lt.1 h1) hx) hnull
    simp only [V, measureReal_def, measure_congr hae]
  have hmin_int : Integrable (fun x => min (f x) c) μ :=
    hfi.mono' ((continuous_id.min continuous_const).measurable.comp_aemeasurable
      (hf.nullMeasurable μ).aemeasurable).aestronglyMeasurable
      (.of_forall fun x => by
        rw [Real.norm_of_nonneg (le_min (hf.nonneg x) hc_pos.le)]
        exact min_le_left _ _)
  have hmin_lc : ∫ x, min (f x) c ∂μ = ∫ s in Ioc 0 c, V s :=
    (hmin_int.integral_eq_integral_Ioc_meas_le (M := c)
      (.of_forall fun x => le_min (hf.nonneg x) hc_pos.le)
      (.of_forall fun x => min_le_right _ _)).trans
      (setIntegral_congr_fun measurableSet_Ioc fun s hs => by
        simp only [V, show {x | s ≤ min (f x) c} = {x | s ≤ f x} from by ext x; simp [hs.2]])
  have hf_lc : 1 = ∫ s in Ioc 0 M, V s := by
    rw [← hf1]
    exact hfi.integral_eq_integral_Ioc_meas_le (.of_forall hf.nonneg)
      (.of_forall fun x => le_csSup hbdd (mem_range_self x))
  have hsplit_min : ∫ x, min (f x) c ∂μ = ∫ x in {x | f x ≤ c}, f x ∂μ + c * V c := by
    rw [← integral_add_compl₀ hS1 hmin_int,
      setIntegral_congr_fun₀ hS1 fun x hx => min_eq_left hx,
      setIntegral_congr_fun₀ hS1.compl fun x hx => min_eq_right (not_le.1 hx).le,
      show ({x | f x ≤ c} : Set E)ᶜ = {x | c < f x} from by ext x; simp,
      setIntegral_const, smul_eq_mul, hV_c_eq, mul_comm]
  have hV_int_M : IntegrableOn V (Ioc 0 M) := by
    refine ⟨(Measurable.ennreal_toReal (Antitone.measurable
      (f := fun s : ℝ => μ {x | s ≤ f x})
      fun _ _ hst => measure_mono fun _ h => hst.trans h)).aestronglyMeasurable, ?_⟩
    have hlt := (lintegral_eq_lintegral_meas_le μ (.of_forall hf.nonneg)
      (hf.nullMeasurable μ).aemeasurable).symm ▸ hfi.lintegral_lt_top
    refine (hasFiniteIntegral_iff_ofReal (.of_forall fun _ => measureReal_nonneg)).2 ?_
    calc ∫⁻ s in Ioc 0 M, ENNReal.ofReal (V s)
        = ∫⁻ s in Ioc 0 M, μ {x | s ≤ f x} := setLIntegral_congr_fun measurableSet_Ioc
          fun s hs => by simp only [V, measureReal_def, ENNReal.ofReal_toReal (hV_fin s hs.1).ne]
      _ < ⊤ := (lintegral_mono_set Ioc_subset_Ioi_self).trans_lt hlt
  have hsplit_V : ∫ s in Ioc 0 M, V s = (∫ s in Ioc 0 c, V s) + ∫ s in Ioc c M, V s := by
    have hu := setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hV_int_M.mono_set (Ioc_subset_Ioc_right hcM.le))
      (hV_int_M.mono_set (Ioc_subset_Ioc_left hc_pos.le))
    rwa [Ioc_union_Ioc_eq_Ioc hc_pos.le hcM.le] at hu
  let P := ∫ x in {x | f x ≤ c}, f x ∂μ
  let Q := c * V c + ∫ s in Ioc c M, V s
  have hPQ : P + Q = 1 := by
    dsimp only [P, Q]
    linarith [hmin_lc, hsplit_min, hf_lc, hsplit_V]
  rcases (measureReal_nonneg (μ := μ) (s := {x | c ≤ f x})).eq_or_lt with hVc0 | hVc_pos
  · have hV0 : ∀ s ∈ Ioc 0 c, V s = 0 := fun s hs => le_antisymm
      (((hV_scal s hs.1 (hs.2.trans_lt hcM)).1 hs.2).trans_eq (by simp [← hVc0, V]))
      measureReal_nonneg
    have hP0 : P = 0 := by
      rw [show V c = 0 from hVc0.symm, mul_zero, add_zero] at hsplit_min
      have hI0 : ∫ s in Ioc 0 c, V s = 0 := setIntegral_eq_zero_of_forall_eq_zero hV0
      dsimp only [P]
      linarith [hmin_lc, hsplit_min, hI0]
    change P ≤ (exp (1 - β) * β) ^ m
    rw [hP0]
    positivity
  let α : ℝ := V c / A ^ (m + 1)
  have hcV : c * V c = α * (M * A ^ (m + 1) * exp (-A)) := by
    dsimp only [α, c]
    field_simp
  have hα_mul (s : ℝ) :
      α * (Real.log (M / s)) ^ (m + 1) = V c * (Real.log (M / s) / A) ^ (m + 1) := by
    dsimp only [α]
    rw [div_pow]
    ring
  obtain ⟨hlog_low_int, hlog_low, hlog_high⟩ := integral_Ioc_log_div_pow m hM_pos hA_pos
  rw [mul_comm M (exp (-A)), show exp (-A) * M = c from rfl] at hlog_low_int hlog_low hlog_high
  let I_tail := ∫ y in Ioi A, y ^ m * exp (-y)
  have hP_le : P ≤ α * M * (m + 1 : ℝ) * I_tail := by
    have hmono : ∫ s in Ioc 0 c, V s ≤ ∫ s in Ioc 0 c, α * (Real.log (M / s)) ^ (m + 1) :=
      setIntegral_mono_on (hV_int_M.mono_set (Ioc_subset_Ioc_right hcM.le))
        (hlog_low_int.const_mul α) measurableSet_Ioc fun s hs =>
        ((hV_scal s hs.1 (hs.2.trans_lt hcM)).1 hs.2).trans_eq (hα_mul s).symm
    rw [integral_const_mul, hlog_low] at hmono
    change ∫ s in Ioc 0 c, V s ≤ α * (M * (A ^ (m + 1) * exp (-A) + (m + 1 : ℝ) * I_tail)) at hmono
    dsimp only [P]
    linarith [hmin_lc, hsplit_min, hcV]
  have hQ_ge : α * M * (m + 1 : ℝ) * ((m.factorial : ℝ) - I_tail) ≤ Q := by
    have hdiv : ContinuousOn (fun s => M / s) (Icc c M) :=
      continuousOn_const.div continuousOn_id fun s hs => (hc_pos.trans_le hs.1).ne'
    have hlog_int : IntegrableOn (fun s => α * (Real.log (M / s)) ^ (m + 1)) (Ioc c M) :=
      ((hdiv.log fun s hs => (div_pos hM_pos (hc_pos.trans_le hs.1)).ne').pow
        (m + 1) |>.integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul α
    have hmono : ∫ s in Ioo c M, α * (Real.log (M / s)) ^ (m + 1) ≤ ∫ s in Ioo c M, V s :=
      setIntegral_mono_on (hlog_int.mono_set Ioo_subset_Ioc_self)
        ((hV_int_M.mono_set (Ioc_subset_Ioc_left hc_pos.le)).mono_set Ioo_subset_Ioc_self)
        measurableSet_Ioo fun s hs =>
        (hα_mul s).trans_le ((hV_scal s (hc_pos.trans hs.1) hs.2).2 hs.1.le)
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_set Ioo_ae_eq_Ioc,
      integral_const_mul, hlog_high] at hmono
    change α * (M * (((m + 1).factorial : ℝ) - A ^ (m + 1) * exp (-A) - (m + 1 : ℝ) * I_tail)) ≤
      ∫ s in Ioc c M, V s at hmono
    have hfac : ((m + 1).factorial : ℝ) = (m + 1 : ℝ) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    calc α * M * (m + 1 : ℝ) * ((m.factorial : ℝ) - I_tail)
        = α * (M * A ^ (m + 1) * exp (-A)) +
            α * (M * (((m + 1).factorial : ℝ) -
              A ^ (m + 1) * exp (-A) - (m + 1 : ℝ) * I_tail)) := by
          rw [hfac]
          ring
      _ ≤ Q := by
          dsimp only [Q]
          linarith [hcV, hmono]
  let p : ℝ := I_tail / (m.factorial : ℝ)
  let K : ℝ := α * M * (m + 1 : ℝ) * (m.factorial : ℝ)
  have hK : 0 < K := by positivity
  have hP_K : P ≤ K * p := by
    have : K * p = α * M * (m + 1 : ℝ) * I_tail := by
      dsimp only [K, p]
      field_simp
    linarith
  have hQ_K : K * (1 - p) ≤ Q := by
    have : K * (1 - p) = α * M * (m + 1 : ℝ) * ((m.factorial : ℝ) - I_tail) := by
      dsimp only [K, p]
      field_simp
    linarith
  have hPp : P ≤ p := by
    have h0 : ∫ y in Ioi (0 : ℝ), y ^ m * exp (-y) = (m.factorial : ℝ) := by
      rw [integral_Ioi_pow_mul_exp_neg m le_rfl, neg_zero, exp_zero, mul_one,
        Finset.sum_eq_single 0 (fun _ _ h => by simp [h]) (by simp)]
      simp
    have hp1 : I_tail ≤ (m.factorial : ℝ) := h0 ▸
      setIntegral_mono_set (integrableOn_Ioi_pow_mul_exp_neg le_rfl m)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy =>
          mul_nonneg (pow_nonneg (mem_Ioi.1 hy).le m) (exp_pos _).le)
        (ae_of_all _ fun y hy => Ioi_subset_Ioi hA_pos.le hy)
    have h1p : 0 ≤ 1 - p := sub_nonneg.2 ((div_le_one (Nat.cast_pos.2 (Nat.factorial_pos m))).2 hp1)
    have hp_nn : 0 ≤ p := div_nonneg (setIntegral_nonneg measurableSet_Ioi fun y hy =>
      mul_nonneg (pow_nonneg (hA_pos.le.trans hy.le) m) (exp_pos _).le) (Nat.cast_nonneg _)
    have h1 := mul_le_mul_of_nonneg_right hP_K h1p
    have h2 := mul_le_mul_of_nonneg_right hQ_K hp_nn
    rw [show Q = 1 - P by linarith [hPQ]] at h2
    have hmul : P * (1 - p) ≤ (1 - P) * p := by linarith [h1, h2]
    nlinarith
  have hp_val : p = exp (-A) * ∑ k ∈ Finset.range (m + 1), A ^ k / (k.factorial : ℝ) := by
    dsimp only [p, I_tail]
    rw [integral_Ioi_pow_mul_exp_neg m hA_pos.le]
    field_simp
  rw [hp_val] at hPp
  dsimp only [A] at hPp
  rw [← neg_mul] at hPp
  exact hPp.trans (exp_neg_sum_div_factorial_le m hm hβ)

/-- Superlevel tail bound for finite-dimensional log-concave probability densities
([LovaszVempala2007], Lemma 5.16, pp. 27–28): for any integrable log-concave probability density
`f` on a nontrivial finite-dimensional real normed space `E` with additive Haar measure `μ` and
`β ≥ 2`, `∫ x in {x | f x ≤ exp (-β * (n - 1)) * M}, f x ∂μ ≤ (exp (1 - β) * β) ^ (n - 1)`
where `n = Module.finrank ℝ E` and `M = sSup (Set.range f)`. -/
theorem setIntegral_sublevel_exp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {f : E → ℝ}
    (hf : IsLogconcave f) {μ : Measure E} [μ.IsAddHaarMeasure] (hfi : Integrable f μ)
    (hf1 : ∫ x, f x ∂μ = 1) {β : ℝ} (hβ : 2 ≤ β) :
    let n := Module.finrank ℝ E
    let M := sSup (Set.range f)
    ∫ x in {x | f x ≤ exp (-β * ((n : ℝ) - 1)) * M}, f x ∂μ ≤ (exp (1 - β) * β) ^ (n - 1) := by
  intro n M
  have hn_pos : 1 ≤ n := Module.finrank_pos
  rcases hn_pos.eq_or_lt with hn1 | hn2
  · rw [← hn1]
    simp only [Nat.cast_one, sub_self, mul_zero, exp_zero, one_mul]
    exact (setIntegral_le_integral hfi (.of_forall hf.nonneg)).trans_eq hf1
  let m : ℕ := n - 1
  have hm : 1 ≤ m := by omega
  have hnm : n = m + 1 := by omega
  have hsub : (n : ℝ) - 1 = (m : ℝ) := by
    rw [hnm]
    push_cast
    ring
  rw [hsub]
  exact setIntegral_sublevel_exp_le_aux hf hfi hf1 hβ hm hnm

end SuperlevelVolume

section Witnesses

private example {c : ℝ} (hc : 0 ≤ c) :
    let g := (Ici (0 : ℝ)).indicator (fun t => exp (-t))
    ∫ x in {x | g x ≤ c}, g x ≤ c / sSup (Set.range g) * ∫ x, g x := by
  intro g
  have hconc : ConcaveOn ℝ (Ici (0 : ℝ)) (fun t : ℝ => -t) :=
    (-LinearMap.id (R := ℝ) (M := ℝ)).concaveOn (convex_Ici 0)
  have hg_lc : IsLogconcave g := by simpa [g] using isLogconcave_indicator_exp hconc
  have hgi : Integrable g := by
    rw [integrable_indicator_iff measurableSet_Ici, integrableOn_congr_set_ae Ioi_ae_eq_Ici.symm]
    exact (integrableOn_Ioi_pow_mul_exp_neg le_rfl 0).congr_fun
      (fun t _ => by simp) measurableSet_Ioi
  exact setIntegral_le_div_sSup_mul hg_lc hgi hc

private example (n : ℕ) [NeZero n] (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsLogconcave f)
    (hfi : Integrable f volume) (hf1 : ∫ x, f x = 1) (hbdd : BddAbove (Set.range f))
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (htM : t < sSup (Set.range f))
    {β : ℝ} (hβ : 2 ≤ β) :
    let M := sSup (Set.range f)
    volume {x | s ≤ f x} ≤
        ENNReal.ofReal ((Real.log (M / s) / Real.log (M / t)) ^ n) * volume {x | t ≤ f x} ∧
      ∫ x in {x | f x ≤ exp (-β * ((n : ℝ) - 1)) * M}, f x ≤
        (exp (1 - β) * β) ^ (n - 1) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  refine ⟨?_, ?_⟩
  · simpa [hfin] using measure_superlevel_le hf (μ := volume) hbdd hs hst htM
  · simpa [hfin] using setIntegral_sublevel_exp_le hf hfi hf1 hβ

end Witnesses

end Cslib.ForMathlib.Convex
