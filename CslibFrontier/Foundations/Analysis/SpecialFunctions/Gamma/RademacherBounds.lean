/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import CslibFrontier.Foundations.Analysis.Complex.PhragmenLindelofConvexity
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Gamma.StripBounds

/-!
# Rademacher's Gamma-ratio bounds on vertical strips

Convexity bounds for ratios of Gamma functions on the strip `-1 / 2 ≤ Re s ≤ 1 / 2`, proved from
the Phragmen-Lindelof convexity principle
(`Cslib.ForMathlib.Complex.norm_le_on_closed_strip_of_convex_rpow_of_quadratic_exp_growth`).

## Main results

* `Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.norm_gamma_one_sub_div_two_le`:
  `‖Γ((Q + 1 - s) / 2) / Γ((Q + s) / 2)‖ ≤ ((1 / 2) * ‖Q + 1 + s‖) ^ (1 / 2 - s.re)` for `Q ≥ 0`
  ([Rademacher1959], §5, Lemma 1, eq. (5.1)).
* `Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.norm_gamma_one_sub_div_two_le_of_half_le`:
  `‖Γ((Q + 1 - s) / 2) / Γ((Q + s) / 2)‖ ≤ ((1 / 2) * ‖Q + s‖) ^ (1 / 2 - s.re)` for `1 / 2 ≤ Q`
  ([Rademacher1959], §5, Lemma 2, eq. (5.3)).
* `Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.norm_gamma_one_sub_div_le`:
  `‖Γ(Q + 1 - s) / Γ(Q + s)‖ ≤ ‖Q + 1 + s‖ ^ (1 - 2 * s.re)` for `Q ≥ 0`
  ([Rademacher1959], §5, Lemma 3, eq. (5.4)).

## References

* [Rademacher1959], §5, Lemmas 1–3, Eqs. (5.1), (5.3), (5.4).
-/

public section

open Complex Real

namespace Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma

private lemma norm_sin_le_two_exp (z : ℂ) : ‖Complex.sin z‖ ≤ 2 * Real.exp |z.im| := by
  have hp := Real.exp_le_exp.mpr (le_abs_self z.im)
  have hn := Real.exp_le_exp.mpr (neg_le_abs z.im)
  have h1 : ‖Complex.sin ↑z.re * Complex.cosh ↑z.im‖ ≤ Real.exp |z.im| := by
    simpa [← Complex.ofReal_sin, ← Complex.ofReal_cosh, abs_of_pos (Real.cosh_pos z.im)] using
      mul_le_mul (Real.abs_sin_le_one z.re) (by rw [Real.cosh_eq]; linarith)
        (Real.cosh_pos z.im).le zero_le_one
  have h2 : ‖Complex.cos ↑z.re * Complex.sinh ↑z.im * I‖ ≤ Real.exp |z.im| := by
    have hsinh : |Real.sinh z.im| ≤ Real.exp |z.im| := by
      rw [Real.sinh_eq, abs_le]
      constructor <;> linarith [Real.exp_pos z.im, Real.exp_pos (-z.im)]
    simpa [← Complex.ofReal_cos, ← Complex.ofReal_sinh, mul_assoc] using
      mul_le_mul (Real.abs_cos_le_one z.re) hsinh (abs_nonneg _) zero_le_one
  rw [Complex.sin_eq]
  exact (norm_add_le _ _).trans (by linarith)

private lemma gamma_add_nat_eq_prod (w : ℂ) (hw : ∀ j : ℕ, w + j ≠ 0) (k : ℕ) :
    Complex.Gamma (w + k) = (∏ j ∈ Finset.range k, (w + j)) * Complex.Gamma w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ (hw k), ih, Finset.prod_range_succ]
    ring

private lemma norm_Gamma_affine_le_quadratic_exp {a₀ c₀ a : ℝ} (ha : 0 < a) {s : ℂ}
    (hlo : -1 / 2 ≤ s.re) (hhi : s.re ≤ 1 / 2) (hw : a ≤ ((a₀ : ℂ) + (c₀ : ℂ) * s).re) :
    ‖Complex.Gamma ((a₀ : ℂ) + (c₀ : ℂ) * s)‖ ≤
      (1 / a + Real.exp (-1) + 1) *
        Real.exp ((max (1 + |a₀| + |c₀| / 2) |c₀| + 1) ^ 2 * (1 + |s.im|) ^ 2) := by
  let w : ℂ := (a₀ : ℂ) + (c₀ : ℂ) * s
  let D : ℝ := max (1 + |a₀| + |c₀| / 2) |c₀| + 1
  have hs_re : |s.re| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hs_norm : ‖s‖ ≤ 1 / 2 + |s.im| := by linarith [Complex.norm_le_abs_re_add_abs_im s]
  have hbase : 1 + ‖w‖ ≤ (1 + |a₀| + |c₀| / 2) + |c₀| * |s.im| := by
    have ha₀ : ‖(a₀ : ℂ)‖ = |a₀| := by simp
    have hc₀ : ‖(c₀ : ℂ)‖ = |c₀| := by simp
    calc 1 + ‖w‖ ≤ 1 + (‖(a₀ : ℂ)‖ + ‖(c₀ : ℂ) * s‖) := by gcongr; exact norm_add_le _ _
      _ = 1 + |a₀| + |c₀| * ‖s‖ := by rw [ha₀, norm_mul, hc₀]; ring
      _ ≤ 1 + |a₀| + |c₀| * (1 / 2 + |s.im|) := by gcongr
      _ = (1 + |a₀| + |c₀| / 2) + |c₀| * |s.im| := by ring
  have hD1 : 1 + |a₀| + |c₀| / 2 ≤ D := by
    dsimp [D]; linarith [le_max_left (1 + |a₀| + |c₀| / 2) |c₀|]
  have hD2 : |c₀| ≤ D := by
    dsimp [D]; linarith [le_max_right (1 + |a₀| + |c₀| / 2) |c₀|]
  have hwD : 1 + ‖w‖ ≤ D * (1 + |s.im|) := by nlinarith [abs_nonneg s.im]
  have hsq : (1 + ‖w‖) ^ 2 ≤ D ^ 2 * (1 + |s.im|) ^ 2 := by
    calc (1 + ‖w‖) ^ 2 ≤ (D * (1 + |s.im|)) ^ 2 := pow_le_pow_left₀ (by positivity) hwD 2
      _ = D ^ 2 * (1 + |s.im|) ^ 2 := by ring
  by_cases hnorm : ‖w‖ < 1
  · have hle : ‖Complex.Gamma w‖ ≤ 1 / a + Real.exp (-1) :=
      norm_le_strip ha hw ((Complex.re_le_norm w).trans hnorm.le)
    have hexp : 1 ≤ Real.exp (D ^ 2 * (1 + |s.im|) ^ 2) := Real.one_le_exp (by positivity)
    nlinarith [show (0 : ℝ) < 1 / a + Real.exp (-1) + 1 by positivity]
  · push Not at hnorm
    have hlog : Real.log (1 + ‖w‖) ≤ ‖w‖ := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + ‖w‖)]
    have hpow : ‖w‖ * Real.log (1 + ‖w‖) ≤ D ^ 2 * (1 + |s.im|) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hlog (norm_nonneg w)
      nlinarith [norm_nonneg w]
    have hle : ‖Complex.Gamma w‖ ≤ Real.exp (D ^ 2 * (1 + |s.im|) ^ 2) :=
      (stirling_bound_re_ge_zero (ha.le.trans hw) hnorm).trans (Real.exp_le_exp.mpr hpow)
    have hC : 1 ≤ 1 / a + Real.exp (-1) + 1 := by
      linarith [show (0 : ℝ) < 1 / a by positivity, Real.exp_pos (-1)]
    exact hle.trans (le_mul_of_one_le_left (Real.exp_pos _).le hC)

private lemma norm_inv_prod_range_le {c : ℝ} (hc : 0 < c) (w : ℂ) (k : ℕ) (him : 1 < |w.im| / c)
    (hwj : ∀ j : ℕ, (w + j).im = w.im) :
    ‖(∏ j ∈ Finset.range k, (w + j))⁻¹‖ ≤ (c⁻¹) ^ k := by
  rw [norm_inv, norm_prod]
  have hc_le : c ≤ |w.im| := by linarith [(one_lt_div hc).mp him]
  have hfactor : ∀ j ∈ Finset.range k, c ≤ ‖w + j‖ := fun j _ =>
    hc_le.trans ((hwj j).symm ▸ Complex.abs_im_le_norm _)
  calc (∏ j ∈ Finset.range k, ‖w + j‖)⁻¹
      ≤ (∏ _j ∈ Finset.range k, c)⁻¹ := by
          rw [inv_le_inv₀ (Finset.prod_pos fun j hj => lt_of_lt_of_le hc (hfactor j hj))
            (Finset.prod_pos fun _ _ => hc)]
          exact Finset.prod_le_prod₀ (fun _ _ => hc.le) hfactor
    _ = (c⁻¹) ^ k := by simp [Finset.prod_const, inv_pow]

private lemma gamma_inv_reflection_eq {b c : ℝ} (hc : 0 < c) {s : ℂ}
    (hs : s.re ≤ 1 / 2) (him : s.im ≠ 0) :
    let k := Nat.ceil (b + c / 2)
    let w : ℂ := (b : ℂ) + (c : ℂ) * s - k
    (Complex.Gamma ((b : ℂ) + (c : ℂ) * s))⁻¹ =
      (∏ j ∈ Finset.range k, (w + j))⁻¹ * (Complex.sin (Real.pi * w) / Real.pi) *
        Complex.Gamma (1 - w) := by
  intro k w
  have hw_im : w.im ≠ 0 := by simpa [w] using mul_ne_zero hc.ne' him
  have hwj : ∀ j : ℕ, w + j ≠ 0 := fun j h =>
    hw_im (by simpa using congr_arg Complex.im h)
  have h1w_re : 1 ≤ (1 - w).re := by
    have hk : b + c / 2 ≤ k := Nat.le_ceil _
    have hre : w.re ≤ 0 := by
      have : w.re = b + c * s.re - k := by simp [w]
      linarith [mul_le_mul_of_nonneg_left hs hc.le]
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have hsin_ne : Complex.sin (Real.pi * w) ≠ 0 := by
    rw [ne_eq, Complex.sin_eq_zero_iff]
    rintro ⟨m, hm⟩
    have hm' : w = m := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      (by simpa [mul_comm] using hm)
    exact hw_im (by simp [hm'])
  have hg1w_ne : Complex.Gamma (1 - w) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hprod : Complex.Gamma ((b : ℂ) + (c : ℂ) * s) =
      (∏ j ∈ Finset.range k, (w + j)) * Complex.Gamma w := by
    simpa [w] using gamma_add_nat_eq_prod w hwj k
  have hw_inv : (Complex.Gamma w)⁻¹ =
      Complex.sin (Real.pi * w) / Real.pi * Complex.Gamma (1 - w) := by
    calc (Complex.Gamma w)⁻¹
        = Complex.Gamma (1 - w) * (Complex.Gamma w * Complex.Gamma (1 - w))⁻¹ := by
            field_simp [hg1w_ne]
      _ = Complex.Gamma (1 - w) * (Real.pi / Complex.sin (Real.pi * w))⁻¹ := by
            rw [Complex.Gamma_mul_Gamma_one_sub w]
      _ = Complex.sin (Real.pi * w) / Real.pi * Complex.Gamma (1 - w) := by
            field_simp [hsin_ne, hpi_ne]
  rw [hprod, mul_inv, hw_inv]
  ring

private lemma norm_inv_Gamma_linear_shift_quadratic_exp (b c : ℝ) (hc : 0 < c) :
    ∃ M B₀ : ℝ, 0 ≤ M ∧ 0 ≤ B₀ ∧ ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 1 / 2 →
      ‖(Complex.Gamma ((b : ℂ) + (c : ℂ) * s))⁻¹‖ ≤ M * Real.exp (B₀ * (1 + |s.im|) ^ 2) := by
  let K : Set ℂ := Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ℂ Set.Icc (-1 : ℝ) 1
  have hcont : Continuous fun s : ℂ => (Complex.Gamma ((b : ℂ) + (c : ℂ) * s))⁻¹ :=
    Complex.differentiable_one_div_Gamma.continuous.comp
      (continuous_const.add (continuous_const.mul continuous_id))
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_bound_of_continuousOn
    hcont.continuousOn
  let k := Nat.ceil (b + c / 2)
  let D : ℝ := max (1 + |1 + k - b| + |-c| / 2) |-c| + 1
  let M₁ : ℝ := (c⁻¹) ^ k * (2 / Real.pi) * (1 + Real.exp (-1) + 1)
  let B₀ : ℝ := Real.pi * c + D ^ 2
  refine ⟨max M₀ M₁ + 1, B₀, by positivity, by positivity, fun s hlo hhi => ?_⟩
  by_cases him : |s.im| ≤ 1
  · calc ‖(Complex.Gamma ((b : ℂ) + (c : ℂ) * s))⁻¹‖ ≤ M₀ :=
          hM₀ s ⟨⟨hlo, hhi⟩, abs_le.mp him⟩
      _ ≤ (max M₀ M₁ + 1) * Real.exp (B₀ * (1 + |s.im|) ^ 2) := by
          have h1 : M₀ ≤ max M₀ M₁ + 1 := by linarith [le_max_left M₀ M₁]
          exact h1.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))
  · push Not at him
    let w : ℂ := (b : ℂ) + (c : ℂ) * s - k
    have hrefl := gamma_inv_reflection_eq (b := b) hc hhi
      (fun h => by simp [h] at him; linarith)
    dsimp only at hrefl
    have hprod_bound : ‖(∏ j ∈ Finset.range k, (w + j))⁻¹‖ ≤ (c⁻¹) ^ k := by
      refine norm_inv_prod_range_le hc w k ?_ (fun j => by simp)
      have hwim : |w.im| = c * |s.im| := by simp [w, abs_mul, abs_of_pos hc]
      rwa [hwim, mul_div_cancel_left₀ _ hc.ne']
    have hsin_bound : ‖Complex.sin (Real.pi * w) / Real.pi‖ ≤
        (2 / Real.pi) * Real.exp (Real.pi * c * |s.im|) := by
      have hwim : |(Real.pi * w).im| = Real.pi * c * |s.im| := by
        simp [w, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hc, mul_assoc]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, div_eq_mul_inv]
      calc ‖Complex.sin (Real.pi * w)‖ * Real.pi⁻¹
          ≤ (2 * Real.exp |(Real.pi * w).im|) * Real.pi⁻¹ :=
              mul_le_mul_of_nonneg_right (norm_sin_le_two_exp _) (inv_nonneg.mpr Real.pi_pos.le)
        _ = (2 / Real.pi) * Real.exp (Real.pi * c * |s.im|) := by rw [hwim]; ring
    have hg_bound : ‖Complex.Gamma (1 - w)‖ ≤
        (1 + Real.exp (-1) + 1) * Real.exp (D ^ 2 * (1 + |s.im|) ^ 2) := by
      have harg : (1 - w) = ((1 + k - b : ℝ) : ℂ) + ((-c : ℝ) : ℂ) * s := by
        dsimp [w]; push_cast; ring
      have h1w_re : 1 ≤ (((1 + k - b : ℝ) : ℂ) + ((-c : ℝ) : ℂ) * s).re := by
        have hk : b + c / 2 ≤ k := Nat.le_ceil _
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
          sub_zero]
        linarith [mul_le_mul_of_nonneg_left hhi hc.le]
      simpa only [← harg, div_one] using
        norm_Gamma_affine_le_quadratic_exp (a₀ := 1 + k - b) (c₀ := -c) zero_lt_one hlo hhi h1w_re
    have hexp_im : Real.pi * c * |s.im| ≤ Real.pi * c * (1 + |s.im|) ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg s.im]) (by positivity)
    rw [hrefl, norm_mul, norm_mul]
    calc ‖(∏ j ∈ Finset.range k, (w + j))⁻¹‖ * ‖Complex.sin (Real.pi * w) / Real.pi‖ *
          ‖Complex.Gamma (1 - w)‖
        ≤ (c⁻¹) ^ k * ((2 / Real.pi) * Real.exp (Real.pi * c * |s.im|)) *
            ((1 + Real.exp (-1) + 1) * Real.exp (D ^ 2 * (1 + |s.im|) ^ 2)) := by gcongr
      _ = M₁ * Real.exp (Real.pi * c * |s.im| + D ^ 2 * (1 + |s.im|) ^ 2) := by
            dsimp [M₁]; rw [Real.exp_add]; ring
      _ ≤ (max M₀ M₁ + 1) * Real.exp (B₀ * (1 + |s.im|) ^ 2) :=
            mul_le_mul (by linarith [le_max_right M₀ M₁])
              (Real.exp_le_exp.mpr (by dsimp [B₀]; linarith)) (Real.exp_pos _).le (by positivity)

private lemma gamma_ratio_convex_bound
    {b₁ b₂ c Q' α A : ℝ} (hc : 0 < c) (hb₁ : 0 < b₁ - c / 2) (hbc : b₁ - b₂ = c)
    (hQ' : 0 < Q' - 1 / 2) (hα : 0 ≤ α) (hA : 0 ≤ A)
    (hleft : ∀ s : ℂ, s.re = -1 / 2 →
      ‖Complex.Gamma ((b₁ : ℂ) - (c : ℂ) * s) /
          Complex.Gamma ((b₂ : ℂ) + (c : ℂ) * s)‖ ≤ A * ‖(Q' : ℂ) + s‖ ^ α)
    {s : ℂ} (hlo : -1 / 2 ≤ s.re) (hhi : s.re ≤ 1 / 2) :
    ‖Complex.Gamma ((b₁ : ℂ) - (c : ℂ) * s) / Complex.Gamma ((b₂ : ℂ) + (c : ℂ) * s)‖ ≤
      A ^ (1 / 2 - s.re) * ‖(Q' : ℂ) + s‖ ^ (α * (1 / 2 - s.re)) := by
  let f : ℂ → ℂ := fun z =>
    Complex.Gamma ((b₁ : ℂ) - (c : ℂ) * z) / Complex.Gamma ((b₂ : ℂ) + (c : ℂ) * z)
  let U : Set ℂ := {z : ℂ | -1 / 2 < z.re ∧ z.re < 1 / 2}
  let V : Set ℂ := {z : ℂ | -1 / 2 ≤ z.re ∧ z.re ≤ 1 / 2}
  have hdiff_all : ∀ z : ℂ, z.re ≤ 1 / 2 → DifferentiableAt ℂ f z := fun z hz => by
    have hg1 : DifferentiableAt ℂ (fun w : ℂ => Complex.Gamma ((b₁ : ℂ) - (c : ℂ) * w)) z :=
      DifferentiableAt.comp z (Complex.differentiableAt_Gamma _ fun m hm => by
          have hmre := congr_arg Complex.re hm
          simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
            zero_mul, sub_zero, Complex.neg_re, Complex.natCast_re] at hmre
          linarith [mul_le_mul_of_nonneg_left hz hc.le, Nat.cast_nonneg (α := ℝ) m])
        (differentiableAt_const _ |>.sub (differentiableAt_const _ |>.mul differentiableAt_id))
    have hg2 : DifferentiableAt ℂ (fun w : ℂ => (Complex.Gamma ((b₂ : ℂ) + (c : ℂ) * w))⁻¹) z :=
      Complex.differentiable_one_div_Gamma.differentiableAt.comp z
        (differentiableAt_const _ |>.add (differentiableAt_const _ |>.mul differentiableAt_id))
    simpa only [f, div_eq_mul_inv] using hg1.fun_mul hg2
  have hhol : DiffContOnCl ℂ f U := by
    have hcl : closure U ⊆ V := ((isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_le Complex.continuous_re continuous_const)).closure_subset_iff.mpr
      fun z hz => ⟨hz.1.le, hz.2.le⟩
    have hcontV : ContinuousOn f V := fun z hz =>
      (hdiff_all z hz.2).continuousAt.continuousWithinAt
    exact ⟨fun z hz => (hdiff_all z hz.2.le).differentiableWithinAt, hcontV.mono hcl⟩
  have hgrowth : ∃ M B₀ : ℝ, ∀ z : ℂ, -1 / 2 < z.re ∧ z.re < 1 / 2 →
      ‖f z‖ ≤ M * Real.exp (B₀ * (1 + |z.im|) ^ 2) := by
    obtain ⟨M₂, B₂, hM₂, hB₂, hinv⟩ := norm_inv_Gamma_linear_shift_quadratic_exp b₂ c hc
    let D₁ : ℝ := max (1 + |b₁| + |-c| / 2) |-c| + 1
    let M₁ : ℝ := 1 / (b₁ - c / 2) + Real.exp (-1) + 1
    refine ⟨M₁ * M₂, D₁ ^ 2 + B₂, fun z hz => ?_⟩
    have harg : (b₁ : ℂ) - (c : ℂ) * z = (b₁ : ℂ) + ((-c : ℝ) : ℂ) * z := by push_cast; ring
    have hzre : b₁ - c / 2 ≤ ((b₁ : ℂ) + ((-c : ℝ) : ℂ) * z).re := by
      have : ((b₁ : ℂ) + ((-c : ℝ) : ℂ) * z).re = b₁ - c * z.re := by simp [sub_eq_add_neg]
      linarith [mul_le_mul_of_nonneg_left hz.2.le hc.le]
    calc ‖f z‖ = ‖Complex.Gamma ((b₁ : ℂ) - (c : ℂ) * z)‖ *
            ‖(Complex.Gamma ((b₂ : ℂ) + (c : ℂ) * z))⁻¹‖ := by simp [f, div_eq_mul_inv]
      _ ≤ (M₁ * Real.exp (D₁ ^ 2 * (1 + |z.im|) ^ 2)) * (M₂ * Real.exp (B₂ * (1 + |z.im|) ^ 2)) :=
          mul_le_mul (by simpa only [← harg] using
              norm_Gamma_affine_le_quadratic_exp hb₁ hz.1.le hz.2.le hzre)
            (hinv z hz.1.le hz.2.le) (norm_nonneg _) (by positivity)
      _ = M₁ * M₂ * Real.exp ((D₁ ^ 2 + B₂) * (1 + |z.im|) ^ 2) := by
          rw [mul_mul_mul_comm, ← Real.exp_add]; ring_nf
  have hright : ∀ z : ℂ, z.re = 1 / 2 → ‖f z‖ ≤ 1 * ‖(Q' : ℂ) + z‖ ^ (0 : ℝ) := fun z hz => by
    have hconj : starRingEnd ℂ ((b₁ : ℂ) - (c : ℂ) * z) = (b₂ : ℂ) + (c : ℂ) * z := by
      apply Complex.ext
      · simp [hz]; linarith
      · simp
    simp only [f, norm_div, Real.rpow_zero, mul_one]
    rw [← Complex.norm_conj, ← Complex.Gamma_conj, hconj]
    by_cases hzero : ‖Complex.Gamma ((b₂ : ℂ) + (c : ℂ) * z)‖ = 0
    · simp [hzero]
    · rw [div_self hzero]
  have hmain :=
    Cslib.ForMathlib.Complex.norm_le_on_closed_strip_of_convex_rpow_of_quadratic_exp_growth
      (by norm_num : (-1 / 2 : ℝ) < 1 / 2) (by linarith : 0 < Q' + (-1 / 2)) hα hA zero_le_one
      hhol hgrowth hleft hright s hlo hhi
  simpa only [f, show ((1 / 2 - s.re) / (1 / 2 - -1 / 2) : ℝ) = 1 / 2 - s.re by ring,
    Real.one_rpow, mul_one, zero_mul, add_zero] using hmain

private lemma norm_gamma_half_ratio_left_bound (Q : ℝ) {z : ℂ} (hz : z.re = -1 / 2) :
    ‖Complex.Gamma ((((Q + 1) / 2 : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) * z) /
        Complex.Gamma (((Q / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * z)‖ ≤
      (1 / 2 : ℝ) * ‖(Q : ℂ) + z‖ := by
  let w : ℂ := ((Q / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * z
  have hconj :
      starRingEnd ℂ ((((Q + 1) / 2 : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) * z) = w + 1 := by
    apply Complex.ext
    · simp [w, hz, map_ofNat]; ring
    · simp [w, map_ofNat]
  have hnorm : ‖Complex.Gamma (w + 1) / Complex.Gamma w‖ ≤ ‖w‖ := by
    by_cases hw : w = 0
    · simp [hw]
    · rw [Complex.Gamma_add_one w hw, norm_div, norm_mul]
      by_cases hgw : ‖Complex.Gamma w‖ = 0
      · simp [hgw]
      · rw [mul_div_cancel_right₀ _ hgw]
  have hnum : ‖Complex.Gamma ((((Q + 1) / 2 : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) * z)‖ =
      ‖Complex.Gamma (w + 1)‖ := by
    rw [← Complex.norm_conj, ← Complex.Gamma_conj, hconj]
  have hw_norm : ‖w‖ = (1 / 2 : ℝ) * ‖(Q : ℂ) + z‖ := by
    have hw_eq : w = ((1 / 2 : ℝ) : ℂ) * ((Q : ℂ) + z) := by dsimp [w]; push_cast; ring
    rw [hw_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc ‖Complex.Gamma ((((Q + 1) / 2 : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) * z) /
          Complex.Gamma (((Q / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * z)‖
      = ‖Complex.Gamma (w + 1) / Complex.Gamma w‖ := by rw [norm_div, norm_div, hnum]
    _ ≤ ‖w‖ := hnorm
    _ = (1 / 2 : ℝ) * ‖(Q : ℂ) + z‖ := hw_norm

/-- **Rademacher's Gamma-ratio bound (Lemma 1)** ([Rademacher1959], §5, Eq. (5.1)):
for real `Q ≥ 0` and `s : ℂ` in the closed strip `-1 / 2 ≤ s.re ≤ 1 / 2`,
`‖Γ((Q + 1 - s) / 2) / Γ((Q + s) / 2)‖ ≤ ((1 / 2) * ‖Q + 1 + s‖) ^ (1 / 2 - s.re)`. -/
theorem norm_gamma_one_sub_div_two_le {Q : ℝ} (hQ : 0 ≤ Q) {s : ℂ}
    (hlo : -1 / 2 ≤ s.re) (hhi : s.re ≤ 1 / 2) :
    ‖Complex.Gamma (((Q : ℂ) + 1 - s) / 2) / Complex.Gamma (((Q : ℂ) + s) / 2)‖ ≤
      ((1 / 2 : ℝ) * ‖(Q : ℂ) + 1 + s‖) ^ (1 / 2 - s.re) := by
  have hleft : ∀ z : ℂ, z.re = -1 / 2 →
      ‖Complex.Gamma ((((Q + 1) / 2 : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) * z) /
          Complex.Gamma (((Q / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * z)‖ ≤
        (1 / 2 : ℝ) * ‖((Q + 1 : ℝ) : ℂ) + z‖ ^ (1 : ℝ) := by
    intro z hz
    have hsq : ‖(Q : ℂ) + z‖ ≤ ‖((Q + 1 : ℝ) : ℂ) + z‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply]
      simp [hz]
      nlinarith [hQ]
    calc _ ≤ (1 / 2 : ℝ) * ‖(Q : ℂ) + z‖ := norm_gamma_half_ratio_left_bound Q hz
      _ ≤ (1 / 2 : ℝ) * ‖((Q + 1 : ℝ) : ℂ) + z‖ ^ (1 : ℝ) := by
          rw [Real.rpow_one]; gcongr
  have hmain := gamma_ratio_convex_bound (b₁ := (Q + 1) / 2) (b₂ := Q / 2) (c := 1 / 2)
    (Q' := Q + 1) (α := 1) (A := 1 / 2) (by norm_num) (by linarith) (by ring) (by linarith)
    zero_le_one (by norm_num) hleft hlo hhi
  have harg1 : (((Q : ℂ) + 1 - s) / 2) = (((Q + 1) / 2 : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) * s := by
    push_cast; ring
  have harg2 : (((Q : ℂ) + s) / 2) = ((Q / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * s := by
    push_cast; ring
  have hrhs : (1 / 2 : ℝ) ^ (1 / 2 - s.re) * ‖((Q + 1 : ℝ) : ℂ) + s‖ ^ (1 * (1 / 2 - s.re)) =
      ((1 / 2 : ℝ) * ‖(Q : ℂ) + 1 + s‖) ^ (1 / 2 - s.re) := by
    rw [one_mul, ← Real.mul_rpow (by norm_num) (norm_nonneg _)]
    push_cast; ring_nf
  rw [harg1, harg2]
  exact hmain.trans_eq hrhs

/-- **Rademacher's sharpened Gamma-ratio bound (Lemma 2)** ([Rademacher1959], §5, Eq. (5.3)):
for real `1 / 2 ≤ Q` and `s : ℂ` in the closed strip `-1 / 2 ≤ s.re ≤ 1 / 2`,
`‖Γ((Q + 1 - s) / 2) / Γ((Q + s) / 2)‖ ≤ ((1 / 2) * ‖Q + s‖) ^ (1 / 2 - s.re)`. -/
theorem norm_gamma_one_sub_div_two_le_of_half_le {Q : ℝ} (hQ : 1 / 2 ≤ Q) {s : ℂ}
    (hlo : -1 / 2 ≤ s.re) (hhi : s.re ≤ 1 / 2) :
    ‖Complex.Gamma (((Q : ℂ) + 1 - s) / 2) / Complex.Gamma (((Q : ℂ) + s) / 2)‖ ≤
      ((1 / 2 : ℝ) * ‖(Q : ℂ) + s‖) ^ (1 / 2 - s.re) := by
  have hstrict : ∀ Q₀ : ℝ, 1 / 2 < Q₀ →
      ‖Complex.Gamma (((Q₀ : ℂ) + 1 - s) / 2) / Complex.Gamma (((Q₀ : ℂ) + s) / 2)‖ ≤
        ((1 / 2 : ℝ) * ‖(Q₀ : ℂ) + s‖) ^ (1 / 2 - s.re) := by
    intro Q₀ hQ₀
    have hleft : ∀ z : ℂ, z.re = -1 / 2 →
        ‖Complex.Gamma ((((Q₀ + 1) / 2 : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) * z) /
            Complex.Gamma (((Q₀ / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * z)‖ ≤
          (1 / 2 : ℝ) * ‖(Q₀ : ℂ) + z‖ ^ (1 : ℝ) := fun z hz => by
      simpa only [Real.rpow_one] using norm_gamma_half_ratio_left_bound Q₀ hz
    have hmain := gamma_ratio_convex_bound (b₁ := (Q₀ + 1) / 2) (b₂ := Q₀ / 2) (c := 1 / 2)
      (Q' := Q₀) (α := 1) (A := 1 / 2) (by norm_num) (by linarith) (by ring) (by linarith)
      zero_le_one (by norm_num) hleft hlo hhi
    have harg1 : (((Q₀ : ℂ) + 1 - s) / 2) =
        (((Q₀ + 1) / 2 : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) * s := by push_cast; ring
    have harg2 : (((Q₀ : ℂ) + s) / 2) = ((Q₀ / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * s := by
      push_cast; ring
    have hrhs : (1 / 2 : ℝ) ^ (1 / 2 - s.re) * ‖(Q₀ : ℂ) + s‖ ^ (1 * (1 / 2 - s.re)) =
        ((1 / 2 : ℝ) * ‖(Q₀ : ℂ) + s‖) ^ (1 / 2 - s.re) := by
      rw [one_mul, ← Real.mul_rpow (by norm_num) (norm_nonneg _)]
    rw [harg1, harg2]
    exact hmain.trans_eq hrhs
  rcases eq_or_lt_of_le hQ with rfl | hQ_gt
  · let fL : ℝ → ℝ := fun ε =>
      ‖Complex.Gamma (((((1 / 2 + ε : ℝ) : ℂ) + 1 - s) / 2)) *
        (Complex.Gamma (((((1 / 2 + ε : ℝ) : ℂ) + s) / 2)))⁻¹‖
    let fR : ℝ → ℝ := fun ε => ((1 / 2 : ℝ) * ‖((1 / 2 + ε : ℝ) : ℂ) + s‖) ^ (1 / 2 - s.re)
    have htL : Filter.Tendsto fL (nhdsWithin 0 (Set.Ioi 0)) (nhds (fL 0)) := by
      refine (ContinuousAt.tendsto (ContinuousAt.norm ?_)).mono_left nhdsWithin_le_nhds
      refine ContinuousAt.mul ?_ ?_
      · refine (Complex.continuousAt_Gamma _ fun m hm => ?_).comp (by fun_prop)
        have hre : 0 < (((1 / 2 + (0 : ℝ) : ℝ) : ℂ) + 1 - s).re / 2 := by
          simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.sub_re]
          linarith
        have hmre := congr_arg Complex.re hm
        simp only [Complex.div_ofNat_re, Complex.neg_re, Complex.natCast_re] at hmre
        linarith [Nat.cast_nonneg (α := ℝ) m]
      · exact (Complex.differentiable_one_div_Gamma.continuous.continuousAt).comp (by fun_prop)
    have htR : Filter.Tendsto fR (nhdsWithin 0 (Set.Ioi 0)) (nhds (fR 0)) := by
      refine (ContinuousAt.tendsto ?_).mono_left nhdsWithin_le_nhds
      exact ((Real.continuousAt_rpow_const _ _ (Or.inr (by linarith))).comp (by fun_prop))
    have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), fL ε ≤ fR ε := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      simpa only [fL, fR, div_eq_mul_inv] using
        hstrict (1 / 2 + ε) (by linarith [Set.mem_Ioi.mp hε])
    simpa only [fL, fR, add_zero, div_eq_mul_inv] using le_of_tendsto_of_tendsto htL htR hev
  · exact hstrict Q hQ_gt

/-- **Rademacher's Gamma-ratio bound (Lemma 3)** ([Rademacher1959], §5, Eq. (5.4)):
for real `Q ≥ 0` and `s : ℂ` in the closed strip `-1 / 2 ≤ s.re ≤ 1 / 2`,
`‖Γ(Q + 1 - s) / Γ(Q + s)‖ ≤ ‖Q + 1 + s‖ ^ (1 - 2 * s.re)`. -/
theorem norm_gamma_one_sub_div_le {Q : ℝ} (hQ : 0 ≤ Q) {s : ℂ}
    (hlo : -1 / 2 ≤ s.re) (hhi : s.re ≤ 1 / 2) :
    ‖Complex.Gamma ((Q : ℂ) + 1 - s) / Complex.Gamma ((Q : ℂ) + s)‖ ≤
      ‖(Q : ℂ) + 1 + s‖ ^ (1 - 2 * s.re) := by
  have hleft : ∀ z : ℂ, z.re = -1 / 2 →
      ‖Complex.Gamma (((Q + 1 : ℝ) : ℂ) - ((1 : ℝ) : ℂ) * z) /
          Complex.Gamma ((Q : ℂ) + ((1 : ℝ) : ℂ) * z)‖ ≤
        1 * ‖((Q + 1 : ℝ) : ℂ) + z‖ ^ (2 : ℝ) := by
    intro z hz
    let w : ℂ := (Q : ℂ) + z
    have hconj : starRingEnd ℂ (((Q + 1 : ℝ) : ℂ) - ((1 : ℝ) : ℂ) * z) = w + 1 + 1 := by
      apply Complex.ext
      · simp [w, hz]; ring
      · simp [w]
    have hw1 : w + 1 ≠ 0 := fun h => by
      have := congr_arg Complex.re h
      simp [w, hz] at this
      linarith
    have hnum : ‖Complex.Gamma (((Q + 1 : ℝ) : ℂ) - ((1 : ℝ) : ℂ) * z)‖ =
        ‖Complex.Gamma (w + 1 + 1)‖ := by
      rw [← Complex.norm_conj, ← Complex.Gamma_conj, hconj]
    have hden : Complex.Gamma ((Q : ℂ) + ((1 : ℝ) : ℂ) * z) = Complex.Gamma w := by simp [w]
    have hnorm : ‖Complex.Gamma (w + 1 + 1) / Complex.Gamma w‖ ≤ ‖w + 1‖ * ‖w‖ := by
      by_cases hw : w = 0
      · simp [hw]
      · rw [Complex.Gamma_add_one (w + 1) hw1, Complex.Gamma_add_one w hw, norm_div, norm_mul,
          norm_mul, ← mul_assoc]
        have hgw : Complex.Gamma w ≠ 0 := fun h => by
          obtain ⟨m, hm⟩ := (Complex.Gamma_eq_zero_iff _).mp h
          cases m with
          | zero => exact hw (by simpa using hm)
          | succ k =>
            have hre : w.re = -((k : ℝ) + 1) := by simp [hm]
            have hw_re : -1 / 2 ≤ w.re := by simp [w, hz]; linarith
            linarith
        exact (mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hgw)).le
    have hw_le : ‖w‖ ≤ ‖((Q + 1 : ℝ) : ℂ) + z‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply]
      simp [w, hz]
      nlinarith [hQ]
    have hw1_eq : w + 1 = ((Q + 1 : ℝ) : ℂ) + z := by dsimp [w]; push_cast; ring
    calc ‖Complex.Gamma (((Q + 1 : ℝ) : ℂ) - ((1 : ℝ) : ℂ) * z) /
            Complex.Gamma ((Q : ℂ) + ((1 : ℝ) : ℂ) * z)‖
        = ‖Complex.Gamma (w + 1 + 1) / Complex.Gamma w‖ := by rw [norm_div, norm_div, hnum, hden]
      _ ≤ ‖w + 1‖ * ‖w‖ := hnorm
      _ ≤ ‖((Q + 1 : ℝ) : ℂ) + z‖ * ‖((Q + 1 : ℝ) : ℂ) + z‖ := by rw [hw1_eq]; gcongr
      _ = 1 * ‖((Q + 1 : ℝ) : ℂ) + z‖ ^ (2 : ℝ) := by
          rw [one_mul, ← sq, ← Real.rpow_natCast]; norm_num
  have hmain := gamma_ratio_convex_bound (b₁ := Q + 1) (b₂ := Q) (c := 1) (Q' := Q + 1)
    (α := 2) (A := 1) zero_lt_one (by linarith) (by ring) (by linarith) (by norm_num)
    zero_le_one hleft hlo hhi
  have harg1 : (Q : ℂ) + 1 - s = ((Q + 1 : ℝ) : ℂ) - ((1 : ℝ) : ℂ) * s := by push_cast; ring
  have harg2 : (Q : ℂ) + s = (Q : ℂ) + ((1 : ℝ) : ℂ) * s := by push_cast; ring
  have hexp : 2 * (1 / 2 - s.re) = 1 - 2 * s.re := by ring
  rw [harg1, harg2]
  simpa only [Real.one_rpow, one_mul, hexp, Complex.ofReal_add, Complex.ofReal_one] using hmain

private example :
    ‖Complex.Gamma (((0 : ℂ) + 1 - (-1 / 2 : ℂ)) / 2) /
        Complex.Gamma (((0 : ℂ) + (-1 / 2 : ℂ)) / 2)‖ ≤
      ((1 / 2 : ℝ) * ‖(0 : ℂ) + 1 + (-1 / 2 : ℂ)‖) ^ (1 / 2 - (-1 / 2 : ℂ).re) :=
  norm_gamma_one_sub_div_two_le (le_refl 0) (by norm_num) (by norm_num)

private example :
    ‖Complex.Gamma (((1 / 2 : ℝ) + 1 - (-1 / 2 : ℂ)) / 2) /
        Complex.Gamma (((1 / 2 : ℝ) + (-1 / 2 : ℂ)) / 2)‖ ≤
      ((1 / 2 : ℝ) * ‖((1 / 2 : ℝ) : ℂ) + (-1 / 2 : ℂ)‖) ^ (1 / 2 - (-1 / 2 : ℂ).re) :=
  norm_gamma_one_sub_div_two_le_of_half_le (le_refl _) (by norm_num) (by norm_num)

private example :
    ‖Complex.Gamma ((0 : ℂ) + 1 - (1 / 2 : ℂ)) / Complex.Gamma ((0 : ℂ) + (1 / 2 : ℂ))‖ ≤
      ‖(0 : ℂ) + 1 + (1 / 2 : ℂ)‖ ^ (1 - 2 * (1 / 2 : ℂ).re) :=
  norm_gamma_one_sub_div_le (le_refl 0) (by norm_num) (by norm_num)

end Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma
