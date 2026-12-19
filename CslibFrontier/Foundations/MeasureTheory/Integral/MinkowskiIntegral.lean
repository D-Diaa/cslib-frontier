/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Positivity.Finset -- shake: keep
import Mathlib.Tactic.Ring

/-!
# Minkowski's Integral Inequality and Product Kernel Tensorization

This module proves Minkowski's integral inequality for `ℝ≥0∞`-valued functions, its iterated
`eLpNorm` commutation consequence, and Beckner's product kernel tensorization estimate
([Beckner1975], Lemma 2, p. 639):

* **Minkowski's integral inequality** (`lintegral_rpow_lintegral_le_lintegral_lintegral_rpow`)
  and **iterated `eLpNorm` commutation** (`lintegral_eLpNorm_rpow_le_eLpNorm_lintegral`): for
  `1 ≤ r` (`0 < p ≤ q`) on `σ`-finite measure spaces.
* **Product kernel estimate** (`eLpNorm_kernelOp_prod_le`): for `0 < p ≤ q`, the product of two
  integral kernel operators `kernelOp μ₁ K₁` and `kernelOp μ₂ K₂` bounded from `L^p` (`Integrable`
  inputs) to `L^q` with constants `C₁` and `C₂` satisfies the product-space `eLpNorm` bound
  `C₁ * C₂` on any `AEStronglyMeasurable` input `f` satisfying `σ`-finite measurability and
  explicit `hFubini`, `hInt₁`, and `hInt₂` integrability hypotheses (without constructing a full
  `L^p(μ₁.prod μ₂)` operator extension).

## Main definitions

* `Cslib.ForMathlib.MeasureTheory.kernelOp`: integral kernel operator
  `(T f)(y) = ∫ x, K y x * f x ∂μ`.

## Main results

* `Cslib.ForMathlib.MeasureTheory.lintegral_rpow_lintegral_le_lintegral_lintegral_rpow`:
  Minkowski's integral inequality for `ℝ≥0∞`-valued functions.
* `Cslib.ForMathlib.MeasureTheory.lintegral_eLpNorm_rpow_le_eLpNorm_lintegral`: iterated
  `eLpNorm` commutation inequality for `0 < p ≤ q`.
* `Cslib.ForMathlib.MeasureTheory.eLpNorm_kernelOp_prod_le`: product kernel estimate for
  `0 < p ≤ q` under `σ`-finite measurability and explicit Fubini/iterated-integrability
  hypotheses ([Beckner1975], Lemma 2).

## References

* [W. Beckner, *Inequalities in Fourier Analysis on $R^n$*][Beckner1975], Lemma 2, p. 639.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Cslib.ForMathlib.MeasureTheory

section KernelOp

/-- Integral operator `(T_K f)(y) = ∫ x, K y x * f x ∂μ` defined by a kernel `K`. -/
noncomputable def kernelOp {α β : Type*} [MeasurableSpace α] (μ : Measure α) (K : β → α → ℂ)
    (f : α → ℂ) (y : β) : ℂ :=
  ∫ x, K y x * f x ∂μ

/-- Unfolding lemma for `kernelOp`. -/
theorem kernelOp_apply {α β : Type*} [MeasurableSpace α] (μ : Measure α) (K : β → α → ℂ)
    (f : α → ℂ) (y : β) :
    kernelOp μ K f y = ∫ x, K y x * f x ∂μ := by
  rfl

end KernelOp

section Tensorization

/-- Finite-integral case of Minkowski's integral inequality (`1 < r`). -/
private theorem lintegral_rpow_lintegral_le_bounded {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [SFinite μ] [SFinite ν] {r : ℝ} (hr : 1 < r) {F : α → β → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F))
    (hI_lt_top : ∫⁻ y, (∫⁻ x, F x y ∂μ) ^ r ∂ν < ⊤) :
    (∫⁻ y, (∫⁻ x, F x y ∂μ) ^ r ∂ν) ^ (1 / r) ≤
      ∫⁻ x, (∫⁻ y, F x y ^ r ∂ν) ^ (1 / r) ∂μ := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hs : r.HolderConjugate (Real.conjExponent r) := .conjExponent hr
  set G : β → ℝ≥0∞ := fun y => ∫⁻ x, F x y ∂μ
  set I : ℝ≥0∞ := ∫⁻ y, G y ^ r ∂ν
  have hG_meas : Measurable G := hF.lintegral_prod_left
  rcases eq_or_ne I 0 with hI0 | hI0
  · simp [hI0, hr0]
  have hHolder : I ≤ (∫⁻ x, (∫⁻ y, F x y ^ r ∂ν) ^ (1 / r) ∂μ) * I ^ (1 / Real.conjExponent r) := by
    have hpm : Measurable fun p : α × β => F p.1 p.2 * G p.2 ^ (r - 1) :=
      hF.mul ((hG_meas.comp measurable_snd).pow_const _)
    calc I = ∫⁻ y, ∫⁻ x, F x y * G y ^ (r - 1) ∂μ ∂ν := lintegral_congr fun y => by
          rw [lintegral_mul_const _ (show Measurable (fun x => F x y) from
            hF.comp (measurable_id.prodMk measurable_const))]
          change G y ^ r = G y * G y ^ (r - 1)
          conv_rhs => enter [1]; rw [← ENNReal.rpow_one (G y)]
          rw [← ENNReal.rpow_add_of_nonneg _ _ zero_le_one (sub_nonneg.2 hr.le), add_sub_cancel]
      _ = ∫⁻ x, ∫⁻ y, F x y * G y ^ (r - 1) ∂ν ∂μ :=
          MeasureTheory.lintegral_lintegral_swap (hpm.comp measurable_swap).aemeasurable
      _ ≤ ∫⁻ x, (∫⁻ y, F x y ^ r ∂ν) ^ (1 / r) * I ^ (1 / Real.conjExponent r) ∂μ :=
          lintegral_mono fun x => (ENNReal.lintegral_mul_le_Lp_mul_Lq ν hs
            (hF.comp (measurable_const.prodMk measurable_id)).aemeasurable
            (hG_meas.pow_const _).aemeasurable).trans_eq <| by
              congr 2; refine lintegral_congr fun y => ?_
              rw [← ENNReal.rpow_mul, hs.sub_one_mul_conj]
      _ = _ := lintegral_mul_const _ (((hF.pow_const r).lintegral_prod_right).pow_const _)
  have hIs0 : I ^ (1 / Real.conjExponent r) ≠ 0 := by simp [hI0, hI_lt_top.ne]
  have hIsT : I ^ (1 / Real.conjExponent r) ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg hs.symm.one_div_pos.le hI_lt_top.ne).ne
  conv_lhs at hHolder =>
    rw [show I = I ^ (1 / r) * I ^ (1 / Real.conjExponent r) by
      rw [← ENNReal.rpow_add _ _ hI0 hI_lt_top.ne, one_div, one_div, hs.inv_add_inv_eq_one,
        ENNReal.rpow_one]]
  exact (ENNReal.mul_le_mul_iff_left hIs0 hIsT).1 hHolder

private theorem spanning_trunc_sup {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SigmaFinite μ] [SigmaFinite ν] (F : α → β → ℝ≥0∞)
    (x : α) (y : β) :
    ⨆ n : ℕ, ((spanningSets μ n ×ˢ spanningSets ν n).indicator
      (fun p => min (F p.1 p.2) (n : ℝ≥0∞)) (x, y)) = F x y := by
  classical
  refine le_antisymm (iSup_le fun n =>
    (Set.indicator_le_self' (fun _ _ => bot_le) (x, y)).trans (min_le_left _ _)) ?_
  obtain ⟨n₁, hn₁⟩ := Set.mem_iUnion.1 (iUnion_spanningSets μ ▸ Set.mem_univ x)
  obtain ⟨n₂, hn₂⟩ := Set.mem_iUnion.1 (iUnion_spanningSets ν ▸ Set.mem_univ y)
  refine le_iSup_iff.2 fun b hb => ?_
  by_contra hlt
  obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt
    (lt_top_iff_ne_top.1 <| (lt_of_not_ge hlt).trans_le le_top)
  set n := max k (max n₁ n₂)
  have hbn := hb n
  have hmem : (x, y) ∈ spanningSets μ n ×ˢ spanningSets ν n :=
    ⟨monotone_spanningSets μ (le_trans (le_max_left _ _) (le_max_right _ _)) hn₁,
      monotone_spanningSets ν (le_trans (le_max_right _ _) (le_max_right _ _)) hn₂⟩
  rw [Set.indicator_of_mem hmem] at hbn
  rcases le_or_gt (F x y) (n : ℝ≥0∞) with hFn | hFn
  · exact hlt ((min_eq_left hFn ▸ hbn))
  · exact not_le_of_gt (hk.trans_le (Nat.cast_le.2 (le_max_left _ _)))
      (min_eq_right hFn.le ▸ hbn)

/-- **Minkowski's integral inequality** for `ℝ≥0∞`-valued functions: for `1 ≤ r` and `σ`-finite
measures `μ` and `ν`,
`(∫⁻ y, (∫⁻ x, F x y ∂μ) ^ r ∂ν) ^ (1 / r) ≤ ∫⁻ x, (∫⁻ y, F x y ^ r ∂ν) ^ (1 / r) ∂μ`. -/
theorem lintegral_rpow_lintegral_le_lintegral_lintegral_rpow {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [SigmaFinite μ] [SigmaFinite ν] {r : ℝ} (hr : 1 ≤ r) {F : α → β → ℝ≥0∞}
    (hF : AEMeasurable (Function.uncurry F) (μ.prod ν)) :
    (∫⁻ y, (∫⁻ x, F x y ∂μ) ^ r ∂ν) ^ (1 / r) ≤
      ∫⁻ x, (∫⁻ y, F x y ^ r ∂ν) ^ (1 / r) ∂μ := by
  classical
  rcases hr.eq_or_lt with rfl | hr1
  · simp only [one_div, inv_one, ENNReal.rpow_one]
    exact ((lintegral_prod_symm _ hF).symm.trans (lintegral_prod _ hF)).le
  have hr0 : 0 < r := zero_lt_one.trans hr1
  let Fm : α → β → ℝ≥0∞ := fun x y => hF.mk (Function.uncurry F) (x, y)
  have hLHS : ∫⁻ y, (∫⁻ x, F x y ∂μ) ^ r ∂ν = ∫⁻ y, (∫⁻ x, Fm x y ∂μ) ^ r ∂ν :=
    lintegral_congr_ae <| (Measure.ae_ae_of_ae_prod (hF.ae_eq_mk.comp_tendsto
      (Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.tendsto_ae)).mono
      fun _ hy => congrArg (· ^ r) (lintegral_congr_ae hy)
  have hRHS : ∫⁻ x, (∫⁻ y, F x y ^ r ∂ν) ^ (1 / r) ∂μ =
      ∫⁻ x, (∫⁻ y, Fm x y ^ r ∂ν) ^ (1 / r) ∂μ :=
    lintegral_congr_ae <| (Measure.ae_ae_of_ae_prod hF.ae_eq_mk).mono fun _ hx =>
      congrArg (· ^ (1 / r)) (lintegral_congr_ae <| hx.mono fun _ hy => congrArg (· ^ r) hy)
  rw [hLHS, hRHS]
  let Fn : ℕ → α → β → ℝ≥0∞ := fun n x y =>
    (spanningSets μ n ×ˢ spanningSets ν n).indicator (fun p => min (Fm p.1 p.2) (n : ℝ≥0∞)) (x, y)
  have hFn_m (n : ℕ) : Measurable (Function.uncurry (Fn n)) :=
    (hF.measurable_mk.min measurable_const).indicator
      ((measurableSet_spanningSets μ n).prod (measurableSet_spanningSets ν n))
  have hFn_mono : Monotone Fn := fun m n hmn x y => by
    by_cases h : (x, y) ∈ spanningSets μ m ×ˢ spanningSets ν m
    · simp only [Fn, Set.indicator_of_mem h, Set.indicator_of_mem
        (Set.mk_mem_prod (monotone_spanningSets μ hmn h.1) (monotone_spanningSets ν hmn h.2))]
      exact min_le_min_left _ (Nat.cast_le (α := ℝ≥0∞).2 hmn)
    · simp [Fn, Set.indicator_of_notMem h]
  have hsup (y : β) : (∫⁻ x, Fm x y ∂μ) ^ r = ⨆ n, (∫⁻ x, Fn n x y ∂μ) ^ r := by
    rw [show ∫⁻ x, Fm x y ∂μ = ⨆ n, ∫⁻ x, Fn n x y ∂μ by
      rw [← lintegral_iSup (f := fun n x => Fn n x y)
        (fun n => (hFn_m n).comp (measurable_id.prodMk measurable_const))
        (fun _ _ h x => hFn_mono h x y)]
      exact lintegral_congr fun x => (spanning_trunc_sup μ ν Fm x y).symm]
    exact (ENNReal.orderIsoRpow r hr0).map_iSup _
  simp_rw [hsup]
  rw [lintegral_iSup (fun n => (hFn_m n).lintegral_prod_left.pow_const r)
    (fun _ _ h y => ENNReal.rpow_le_rpow (lintegral_mono (hFn_mono h · y)) hr0.le)]
  change (ENNReal.orderIsoRpow (1 / r) (one_div_pos.2 hr0)) _ ≤ _
  rw [map_iSup]
  refine iSup_le fun n => ?_
  have hI_lt : ∫⁻ y, (∫⁻ x, Fn n x y ∂μ) ^ r ∂ν < ⊤ := by
    have hμ := measure_spanningSets_lt_top μ n
    have hν := measure_spanningSets_lt_top ν n
    refine (lintegral_mono (g := (spanningSets ν n).indicator
      (fun _ => ((n : ℝ≥0∞) * μ (spanningSets μ n)) ^ r)) fun y => ?_).trans_lt (by
      rw [lintegral_indicator (measurableSet_spanningSets ν n), setLIntegral_const]
      finiteness)
    by_cases hy : y ∈ spanningSets ν n
    · rw [Set.indicator_of_mem hy]
      refine ENNReal.rpow_le_rpow ((lintegral_mono (g := (spanningSets μ n).indicator
        (fun _ => (n : ℝ≥0∞))) fun x => by
          by_cases hx : x ∈ spanningSets μ n <;> simp [Fn, hx, hy]).trans_eq ?_) hr0.le
      rw [lintegral_indicator (measurableSet_spanningSets μ n), setLIntegral_const]
    · simp [Fn, hy, ENNReal.zero_rpow_of_pos hr0]
  refine (lintegral_rpow_lintegral_le_bounded hr1 (hFn_m n) hI_lt).trans ?_
  exact lintegral_mono fun x => ENNReal.rpow_le_rpow (lintegral_mono fun y =>
    ENNReal.rpow_le_rpow ((le_iSup (Fn · x y) n).trans_eq (spanning_trunc_sup μ ν Fm x y))
      hr0.le) (by positivity)

/-- Iterated `eLpNorm` commutation inequality for `0 < p ≤ q`:
`(∫⁻ y, eLpNorm (G · y) p μ ^ q ∂ν) ^ (1 / q) ≤ (∫⁻ x, eLpNorm (G x ·) q ν ^ p ∂μ) ^ (1 / p)`. -/
theorem lintegral_eLpNorm_rpow_le_eLpNorm_lintegral {α β E : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]
    {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q) {G : α → β → E}
    (hG : AEStronglyMeasurable (Function.uncurry G) (μ.prod ν)) :
    (∫⁻ y, eLpNorm (fun x => G x y) (ENNReal.ofReal p) μ ^ q ∂ν) ^ (1 / q) ≤
      (∫⁻ x, eLpNorm (fun y => G x y) (ENNReal.ofReal q) ν ^ p ∂μ) ^ (1 / p) := by
  have hq0 : 0 < q := lt_of_lt_of_le hp0 hpq
  have hr : 1 ≤ q / p := (one_le_div hp0).2 hpq
  have hF : AEMeasurable (Function.uncurry fun x y => ‖G x y‖ₑ ^ p) (μ.prod ν) :=
    hG.eNorm.pow_const p
  have hmink := lintegral_rpow_lintegral_le_lintegral_lintegral_rpow (μ := μ) (ν := ν)
    (F := fun x y => ‖G x y‖ₑ ^ p) hr hF
  have hpow := ENNReal.rpow_le_rpow hmink (by positivity : 0 ≤ 1 / p)
  have hL : ((∫⁻ y, (∫⁻ x, ‖G x y‖ₑ ^ p ∂μ) ^ (q / p) ∂ν) ^ (1 / (q / p))) ^ (1 / p) =
      (∫⁻ y, eLpNorm (fun x => G x y) (ENNReal.ofReal p) μ ^ q ∂ν) ^ (1 / q) := by
    rw [← ENNReal.rpow_mul, show 1 / (q / p) * (1 / p) = 1 / q by field_simp]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hG.prodMk_right] with y hy
    dsimp only [Function.uncurry] at hy
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top hy, ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul,
      show 1 / p * q = q / p by ring]
  have hR : (∫⁻ x, (∫⁻ y, (‖G x y‖ₑ ^ p) ^ (q / p) ∂ν) ^ (1 / (q / p)) ∂μ) ^ (1 / p) =
      (∫⁻ x, eLpNorm (fun y => G x y) (ENNReal.ofReal q) ν ^ p ∂μ) ^ (1 / p) := by
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hG.prodMk_left] with x hx
    dsimp only [Function.uncurry] at hx
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq0).ne'
      ENNReal.ofReal_ne_top hx, ENNReal.toReal_ofReal hq0.le, ← ENNReal.rpow_mul]
    simp_rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hp0.ne']
    rw [show 1 / (q / p) = 1 / q * p by field_simp]
  rwa [hL, hR] at hpow

private theorem aestronglyMeasurable_kernelOp_snd {α₁ α₂ β₂ : Type*}
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β₂]
    {μ₁ : Measure α₁} {μ₂ : Measure α₂} {ν₂ : Measure β₂} [SFinite μ₂]
    {K₂ : β₂ → α₂ → ℂ} {f : α₁ × α₂ → ℂ}
    (hK₂ : AEStronglyMeasurable (Function.uncurry K₂) (ν₂.prod μ₂))
    (hf : AEStronglyMeasurable f (μ₁.prod μ₂)) :
    AEStronglyMeasurable (Function.uncurry fun x₁ y₂ => kernelOp μ₂ K₂ (fun x₂ => f (x₁, x₂)) y₂)
      (μ₁.prod ν₂) := by
  have hq1 : QuasiMeasurePreserving (Prod.map (Prod.snd : α₁ × β₂ → β₂) (id : α₂ → α₂))
      ((μ₁.prod ν₂).prod μ₂) (ν₂.prod μ₂) :=
    Measure.quasiMeasurePreserving_snd.prodMap (QuasiMeasurePreserving.id μ₂)
  have hq2 : QuasiMeasurePreserving (Prod.map (Prod.fst : α₁ × β₂ → α₁) (id : α₂ → α₂))
      ((μ₁.prod ν₂).prod μ₂) (μ₁.prod μ₂) :=
    Measure.quasiMeasurePreserving_fst.prodMap (QuasiMeasurePreserving.id μ₂)
  have hm : AEStronglyMeasurable
      (fun p : (α₁ × β₂) × α₂ => K₂ p.1.2 p.2 * f (p.1.1, p.2)) ((μ₁.prod ν₂).prod μ₂) :=
    (hK₂.comp_quasiMeasurePreserving hq1).mul (hf.comp_quasiMeasurePreserving hq2)
  exact hm.integral_prod_right'

private theorem eLpNorm_prod_eq_lintegral_snd {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [SigmaFinite ν] {r : ℝ} (hr0 : 0 < r) {g : α × β → ℂ}
    (hg : AEStronglyMeasurable g (μ.prod ν)) :
    eLpNorm g (ENNReal.ofReal r) (μ.prod ν) =
      (∫⁻ a, eLpNorm (fun b => g (a, b)) (ENNReal.ofReal r) ν ^ r ∂μ) ^ (1 / r) := by
  have hr : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr0).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr ENNReal.ofReal_ne_top hg,
    ENNReal.toReal_ofReal hr0.le, lintegral_prod _ (hg.eNorm.pow_const r)]
  congr 1
  refine lintegral_congr_ae <| hg.prodMk_left.mono fun a ha => ?_
  dsimp only
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr ENNReal.ofReal_ne_top ha,
    ENNReal.toReal_ofReal hr0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one]

private theorem lintegral_rpow_op_le {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {μ : Measure α} {ν : Measure β} {κ : Measure γ}
    {p q r : ℝ} (hr0 : 0 < r) (C : ℝ≥0∞) {K : β → α → ℂ}
    (hT : ∀ g : α → ℂ, Integrable g μ →
      eLpNorm (kernelOp μ K g) (ENNReal.ofReal q) ν ≤ C * eLpNorm g (ENNReal.ofReal p) μ)
    {L : γ → β → ℂ} {R : γ → α → ℂ}
    (hEq : ∀ᵐ c ∂κ, L c =ᵐ[ν] kernelOp μ K (R c)) (hInt : ∀ᵐ c ∂κ, Integrable (R c) μ)
    (hRm : AEMeasurable (fun c => eLpNorm (R c) (ENNReal.ofReal p) μ ^ r) κ) :
    (∫⁻ c, eLpNorm (L c) (ENNReal.ofReal q) ν ^ r ∂κ) ^ (1 / r) ≤
      C * (∫⁻ c, eLpNorm (R c) (ENNReal.ofReal p) μ ^ r ∂κ) ^ (1 / r) := by
  calc _ ≤ (∫⁻ c, C ^ r * eLpNorm (R c) (ENNReal.ofReal p) μ ^ r ∂κ) ^ (1 / r) := by
        refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by positivity)
        filter_upwards [hEq, hInt] with c hc hi
        rw [eLpNorm_congr_ae hc, ← ENNReal.mul_rpow_of_nonneg _ _ hr0.le]
        exact ENNReal.rpow_le_rpow (hT _ hi) hr0.le
    _ = _ := by
        rw [lintegral_const_mul'' _ hRm, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne', ENNReal.rpow_one]

/-- **Product kernel estimate** ([Beckner1975], Lemma 2, p. 639): if integral kernel
operators with kernels `K₁` and `K₂` have `L^p → L^q` bounds `C₁` and `C₂` on `Integrable`
inputs for `0 < p ≤ q`, then for any `AEStronglyMeasurable` function `f` satisfying joint
`σ`-finite measurability (`hK₁`, `hK₂`, `hf`) and explicit Fubini and iterated integrability
assumptions (`hFubini`, `hInt₁`, `hInt₂`), their product kernel operator
`(y₁, y₂) ↦ ∫ (x₁, x₂), K₁ y₁ x₁ * K₂ y₂ x₂ * f (x₁, x₂)` satisfies the `L^p(μ₁.prod μ₂)` to
`L^q(ν₁.prod ν₂)` `eLpNorm` bound with constant `C₁ * C₂` (stated as a single-input kernel
estimate rather than an extension to all of `L^p(μ₁.prod μ₂)`). -/
theorem eLpNorm_kernelOp_prod_le {α₁ α₂ β₁ β₂ : Type*}
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β₁] [MeasurableSpace β₂]
    {μ₁ : Measure α₁} {μ₂ : Measure α₂} {ν₁ : Measure β₁} {ν₂ : Measure β₂}
    [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite ν₁] [SigmaFinite ν₂]
    {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q) {C₁ C₂ : ℝ≥0∞}
    {K₁ : β₁ → α₁ → ℂ} {K₂ : β₂ → α₂ → ℂ}
    (hK₁ : AEStronglyMeasurable (Function.uncurry K₁) (ν₁.prod μ₁))
    (hK₂ : AEStronglyMeasurable (Function.uncurry K₂) (ν₂.prod μ₂))
    (hT₁ : ∀ g₁ : α₁ → ℂ, Integrable g₁ μ₁ →
      eLpNorm (kernelOp μ₁ K₁ g₁) (ENNReal.ofReal q) ν₁ ≤ C₁ * eLpNorm g₁ (ENNReal.ofReal p) μ₁)
    (hT₂ : ∀ g₂ : α₂ → ℂ, Integrable g₂ μ₂ →
      eLpNorm (kernelOp μ₂ K₂ g₂) (ENNReal.ofReal q) ν₂ ≤ C₂ * eLpNorm g₂ (ENNReal.ofReal p) μ₂)
    {f : α₁ × α₂ → ℂ} (hf : AEStronglyMeasurable f (μ₁.prod μ₂))
    (hFubini : ∀ᵐ (y : β₁ × β₂) ∂(ν₁.prod ν₂),
      Integrable (fun x => (K₁ y.1 x.1 * K₂ y.2 x.2) * f x) (μ₁.prod μ₂))
    (hInt₁ : ∀ᵐ y₂ ∂ν₂,
      Integrable (fun x₁ => kernelOp μ₂ K₂ (fun x₂ => f (x₁, x₂)) y₂) μ₁)
    (hInt₂ : ∀ᵐ x₁ ∂μ₁, Integrable (fun x₂ => f (x₁, x₂)) μ₂) :
    eLpNorm (kernelOp (μ₁.prod μ₂) (fun y x => K₁ y.1 x.1 * K₂ y.2 x.2) f)
        (ENNReal.ofReal q) (ν₁.prod ν₂) ≤
      (C₁ * C₂) * eLpNorm f (ENNReal.ofReal p) (μ₁.prod μ₂) := by
  have hq0 : 0 < q := hp0.trans_le hpq
  let Tprod := kernelOp (μ₁.prod μ₂) (fun (y : β₁ × β₂) (x : α₁ × α₂) => K₁ y.1 x.1 * K₂ y.2 x.2) f
  let H : α₁ → β₂ → ℂ := fun x₁ y₂ => kernelOp μ₂ K₂ (fun x₂ => f (x₁, x₂)) y₂
  have hT_m : AEStronglyMeasurable Tprod (ν₁.prod ν₂) :=
    (((hK₁.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_fst.prodMap
        Measure.quasiMeasurePreserving_fst)).mul
      (hK₂.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_snd.prodMap
        Measure.quasiMeasurePreserving_snd))).mul
      (hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).integral_prod_right'
  have hH_m := aestronglyMeasurable_kernelOp_snd hK₂ hf
  have hsw_mp := Measure.measurePreserving_swap (μ := ν₂) (ν := ν₁)
  have hFub_ae : ∀ᵐ y₂ ∂ν₂, (fun y₁ => Tprod (y₁, y₂)) =ᵐ[ν₁] kernelOp μ₁ K₁ (fun x₁ => H x₁ y₂) :=
    (Measure.ae_ae_of_ae_prod (hsw_mp.quasiMeasurePreserving.tendsto_ae hFubini)).mono fun y₂ h =>
      h.mono fun y₁ hy => by
        dsimp only [Tprod, H, kernelOp]
        rw [integral_prod _ (by simpa using hy)]
        congr 1
        ext x₁
        rw [← integral_const_mul]
        congr 1
        ext x₂
        ring
  have hHp_m : AEMeasurable (fun y₂ => eLpNorm (fun x₁ => H x₁ y₂) (ENNReal.ofReal p) μ₁ ^ q) ν₂ :=
    ((hH_m.eNorm.pow_const p).lintegral_prod_left.pow_const (q / p)).congr <|
      hH_m.prodMk_right.mono fun y₂ hy => by
        dsimp only [Function.uncurry] at hy ⊢
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
          ENNReal.ofReal_ne_top hy, ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul,
          show 1 / p * q = q / p by ring]
  have hfp_m : AEMeasurable (fun x₁ => eLpNorm (fun x₂ => f (x₁, x₂)) (ENNReal.ofReal p) μ₂ ^ p)
      μ₁ := ((hf.eNorm.pow_const p).lintegral_prod_right).congr <|
    hf.prodMk_left.mono fun x₁ hx => by
      dsimp only
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
        ENNReal.ofReal_ne_top hx, ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  calc eLpNorm Tprod (ENNReal.ofReal q) (ν₁.prod ν₂)
      = eLpNorm (Tprod ∘ Prod.swap) (ENNReal.ofReal q) (ν₂.prod ν₁) :=
        (eLpNorm_comp_measurePreserving hT_m hsw_mp).symm
    _ = (∫⁻ y₂, eLpNorm (fun y₁ => Tprod (y₁, y₂)) (ENNReal.ofReal q) ν₁ ^ q ∂ν₂) ^ (1 / q) :=
        eLpNorm_prod_eq_lintegral_snd hq0 (hT_m.comp_measurePreserving hsw_mp)
    _ ≤ C₁ * (∫⁻ y₂, eLpNorm (fun x₁ => H x₁ y₂) (ENNReal.ofReal p) μ₁ ^ q ∂ν₂) ^ (1 / q) :=
        lintegral_rpow_op_le hq0 C₁ hT₁ hFub_ae hInt₁ hHp_m
    _ ≤ C₁ * (∫⁻ x₁, eLpNorm (fun y₂ => H x₁ y₂) (ENNReal.ofReal q) ν₂ ^ p ∂μ₁) ^ (1 / p) := by
        gcongr
        exact lintegral_eLpNorm_rpow_le_eLpNorm_lintegral hp0 hpq hH_m
    _ ≤ C₁ * (C₂ * (∫⁻ x₁, eLpNorm (fun x₂ => f (x₁, x₂)) (ENNReal.ofReal p) μ₂ ^ p ∂μ₁) ^
          (1 / p)) := by
        gcongr
        exact lintegral_rpow_op_le hp0 C₂ hT₂ (.of_forall fun _ => .rfl) hInt₂ hfp_m
    _ = (C₁ * C₂) * eLpNorm f (ENNReal.ofReal p) (μ₁.prod μ₂) := by
        rw [← eLpNorm_prod_eq_lintegral_snd hp0 hf, mul_assoc]

end Tensorization

end Cslib.ForMathlib.MeasureTheory

end
