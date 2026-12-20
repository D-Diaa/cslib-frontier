/-
Copyright (c) 2026 Preston Walker, PrimeNumberTheoremAnd contributors, Abdulrahman Diaa.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Preston Walker, PrimeNumberTheoremAnd contributors, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import CslibFrontier.Foundations.Analysis.Complex.PhragmenLindelofConvexity
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Gamma.RademacherBounds
import CslibFrontier.Foundations.NumberTheory.DeLaValleePoussinPNT.EulerMaclaurin
import CslibFrontier.Foundations.NumberTheory.ZetaFiniteOrder
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Rademacher convexity bounds for the Riemann zeta function

Phragmen-Lindelof convexity estimates for `riemannZeta` on the critical strip `0 ≤ Re s ≤ 1`
and surrounding strips `-η ≤ Re s ≤ 1 + η` (`0 < η ≤ 1 / 2`), derived from
`Cslib.ForMathlib.Complex.norm_le_on_closed_strip_of_convex_rpow_of_quadratic_exp_growth` and
Rademacher's Gamma-ratio bound
`Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.norm_gamma_one_sub_div_two_le`, together with the
Euler-Maclaurin bound `Cslib.ForMathlib.NumberTheory.norm_riemannZeta_le_of_re_pos` and a
generalized vertical-line Euler-product lower bound.

## Main results

* `Cslib.ForMathlib.NumberTheory.RiemannZetaConvexity.norm_sub_one_mul_riemannZeta_le_rademacher`
  and `Cslib.ForMathlib.NumberTheory.RiemannZetaConvexity.norm_riemannZeta_le_rademacher`:
  [Rademacher1959], §7, Theorem 4 (case `K = ℚ`) on `-η ≤ s.re ≤ 1 + η` (`0 < η ≤ 1 / 2`).
* `Cslib.ForMathlib.NumberTheory.RiemannZetaConvexity.norm_riemannZeta_le_convex_log`:
  `‖ζ s‖ ≤ 72 * Real.log |s.im| * |s.im| ^ ((1 - s.re) / 2)` on `0 ≤ s.re ≤ 1`, `3 ≤ |s.im|`.
* `Cslib.ForMathlib.NumberTheory.RiemannZetaConvexity.norm_riemannZeta_le_of_strip_eps`:
  `‖ζ s‖ ≤ (27 / ε) * |s.im| ^ ((1 - s.re) / 2 + ε)` on `0 ≤ s.re ≤ 1`, `1 ≤ |s.im|` for
  `0 < ε ≤ 1 / 2`.
* `Cslib.ForMathlib.NumberTheory.RiemannZetaConvexity.norm_riemannZeta_lt_linear_im_on_strip`:
  `‖ζ s‖ < |s.im|` on `0 ≤ s.re ≤ 1` for `2 ^ 28 ≤ |s.im|`.
* `Cslib.ForMathlib.NumberTheory.RiemannZetaConvexity.norm_riemannZeta_ratio_le_on_verticalLine`:
  `‖ζ (2 * σ) / ζ σ‖ ≤ ‖ζ (σ + I * t)‖` for `1 < σ`, `t : ℝ`.

## References

* [Rademacher1959], §7, Theorem 4 (`K = ℚ`).
* `Cslib.ForMathlib.NumberTheory.RiemannZetaConvexity.norm_riemannZeta_ratio_le_on_verticalLine` is
  adapted from `ZetaFixedLowerBound` in `StrongPNT.lean` from
  <https://github.com/AlexKontorovich/PrimeNumberTheoremAnd>
  (Apache-2.0, commit `471f10c8164d59ed782680c5cd5d884e632e43c9`).
-/

public section

open Complex Real

namespace Cslib.ForMathlib.NumberTheory.RiemannZetaConvexity

/-- On the half-plane `1 < s.re`, `riemannZeta` is bounded in modulus by its value at `s.re`. -/
theorem norm_riemannZeta_le_real_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    ‖riemannZeta s‖ ≤ ‖riemannZeta (s.re : ℂ)‖ := by
  rw [zeta_eq_tsum_one_div_nat_cpow hs, zeta_eq_tsum_one_div_nat_cpow (by simpa using hs)]
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs; linarith
  have hsre0 : s.re ≠ 0 := by linarith
  have hnorm : ∀ n : ℕ, ‖1 / (n : ℂ) ^ s‖ = 1 / (n : ℝ) ^ s.re := fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [Complex.zero_cpow hs0, Real.zero_rpow hsre0]
    · simp [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
  have hsum : Summable fun n : ℕ => ‖1 / (n : ℂ) ^ s‖ := by
    simpa only [hnorm] using Real.summable_one_div_nat_rpow.mpr hs
  have hofReal : ∑' n : ℕ, 1 / (n : ℂ) ^ (s.re : ℂ) = ↑(∑' n : ℕ, 1 / (n : ℝ) ^ s.re) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hsre0), Real.zero_rpow hsre0]
    · simp [Complex.ofReal_cpow (Nat.cast_nonneg n)]
  rw [hofReal, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (tsum_nonneg fun n => by positivity)]
  calc ‖∑' n : ℕ, 1 / (n : ℂ) ^ s‖ ≤ ∑' n : ℕ, ‖1 / (n : ℂ) ^ s‖ := norm_tsum_le_tsum_norm hsum
    _ = ∑' n : ℕ, 1 / (n : ℝ) ^ s.re := tsum_congr hnorm

/-- Norm form of the functional equation for `riemannZeta` in the half-plane `s.re < 1`
away from poles (`s ≠ 0`, `Complex.Gamma (s / 2) ≠ 0`). -/
theorem norm_riemannZeta_eq_mul_gamma_ratio {s : ℂ} (hs0 : s ≠ 0) (hs1 : s.re < 1)
    (hg0 : Complex.Gamma (s / 2) ≠ 0) :
    ‖riemannZeta s‖ =
      ‖riemannZeta (1 - s)‖ * Real.pi ^ (s.re - 1 / 2) *
        ‖Complex.Gamma ((1 - s) / 2) / Complex.Gamma (s / 2)‖ := by
  have h1s_re : 0 < (1 - s).re := by simp; linarith
  have h1s0 : 1 - s ≠ 0 := fun h => by simp [h] at h1s_re
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpi_cpow : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hpi_ne]
    exact Complex.exp_ne_zero _
  have hs_gr : s.Gammaℝ ≠ 0 := by rw [Complex.Gammaℝ_def]; exact mul_ne_zero hpi_cpow hg0
  have h1s_gr : (1 - s).Gammaℝ ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos h1s_re
  have hzeta : riemannZeta s = riemannZeta (1 - s) *
      ((Real.pi : ℂ) ^ (s - 1 / 2) * (Complex.Gamma ((1 - s) / 2) / Complex.Gamma (s / 2))) := by
    have h1 := riemannZeta_def_of_ne_zero h1s0
    rw [eq_div_iff h1s_gr] at h1
    rw [riemannZeta_def_of_ne_zero hs0, ← completedRiemannZeta_one_sub s, ← h1,
      Complex.Gammaℝ_def, Complex.Gammaℝ_def]
    have hpi : (Real.pi : ℂ) ^ (-(1 - s) / 2) / (Real.pi : ℂ) ^ (-s / 2) =
        (Real.pi : ℂ) ^ (s - 1 / 2) := by
      rw [← Complex.cpow_sub _ _ hpi_ne]; congr 1; ring
    calc riemannZeta (1 - s) * ((Real.pi : ℂ) ^ (-(1 - s) / 2) * Complex.Gamma ((1 - s) / 2)) /
          ((Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2))
        = riemannZeta (1 - s) * (((Real.pi : ℂ) ^ (-(1 - s) / 2) / (Real.pi : ℂ) ^ (-s / 2)) *
            (Complex.Gamma ((1 - s) / 2) / Complex.Gamma (s / 2))) := by
              field_simp [hs_gr, hg0]
      _ = _ := by rw [hpi]
  rw [hzeta, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  simp [mul_assoc]

private lemma gamma_half_ne_zero {s : ℂ} (hs0 : s ≠ 0) (hs : -2 < s.re) :
    Complex.Gamma (s / 2) ≠ 0 := fun h => by
  obtain ⟨m, hm⟩ := (Complex.Gamma_eq_zero_iff _).mp h
  cases m with
  | zero => exact hs0 (by simpa using hm)
  | succ k => have hre : s.re / 2 = -((k : ℝ) + 1) := by
                simpa using congr_arg Complex.re hm
              linarith

private lemma differentiable_update_sub_one_mul_riemannZeta :
    Differentiable ℂ (Function.update (fun z : ℂ => (z - 1) * riemannZeta z) 1 1) := by
  rw [← differentiableOn_univ,
    ← Complex.differentiableOn_compl_singleton_and_continuousAt_iff Filter.univ_mem]
  refine ⟨fun z hz => ?_, continuousAt_update_same.mpr riemannZeta_residue_one⟩
  have hz1 : z ≠ 1 := by simpa using hz
  have hdiff : DifferentiableAt ℂ (fun w : ℂ => (w - 1) * riemannZeta w) z :=
    (differentiableAt_id.sub (differentiableAt_const 1)).mul (differentiableAt_riemannZeta hz1)
  have hev : Function.update (fun w : ℂ => (w - 1) * riemannZeta w) 1 1 =ᶠ[nhds z]
      fun w => (w - 1) * riemannZeta w := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hz1] with w hw
    exact Function.update_of_ne hw _ _
  exact (hdiff.congr_of_eventuallyEq hev).differentiableWithinAt

private lemma norm_sub_one_mul_riemannZeta_le_of_re_lt_half {s : ℂ} (hlo : -1 / 2 ≤ s.re)
    (hhi : s.re < 1 / 2) (him : 1 < |s.im|) :
    ‖(s - 1) * riemannZeta s‖ ≤ 256 * (1 + |s.im|) ^ 3 := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at him; linarith
  have hs_norm : ‖s‖ ≤ 1 / 2 + |s.im| := by
    have : |s.re| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith [Complex.norm_le_abs_re_add_abs_im s]
  have hs1_norm : ‖s - 1‖ ≤ 3 / 2 + |s.im| := by
    calc ‖s - 1‖ ≤ ‖s‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 3 / 2 + |s.im| := by simp only [norm_one]; linarith
  have hz1s_le : ‖riemannZeta (1 - s)‖ ≤ 5 + 2 * |s.im| := by
    have h1s_sub : ‖(1 - s) - 1‖ = ‖s‖ := by rw [show (1 - s) - 1 = -s by ring, norm_neg]
    have h1s_im : 1 ≤ ‖s‖ := him.le.trans (Complex.abs_im_le_norm s)
    have h1s_norm : ‖1 - s‖ ≤ 3 / 2 + |s.im| := by
      calc ‖1 - s‖ ≤ ‖(1 : ℂ)‖ + ‖s‖ := norm_sub_le _ _
        _ ≤ 3 / 2 + |s.im| := by simp only [norm_one]; linarith
    have h1s_re : 1 / 2 < (1 - s).re := by simp; linarith
    calc ‖riemannZeta (1 - s)‖ ≤ 1 + ‖(1 - s) - 1‖⁻¹ + ‖1 - s‖ / (1 - s).re :=
          Cslib.ForMathlib.NumberTheory.norm_riemannZeta_le_of_re_pos (by linarith)
            (fun h => hs0 (by linear_combination -h))
      _ = 1 + 1 / ‖s‖ + ‖1 - s‖ / (1 - s).re := by rw [h1s_sub, inv_eq_one_div]
      _ ≤ 1 + 1 / 1 + (3 / 2 + |s.im|) / (1 / 2) := by gcongr
      _ = 5 + 2 * |s.im| := by ring
  have hgam_le : ‖Complex.Gamma ((1 - s) / 2) / Complex.Gamma (s / 2)‖ ≤ 5 / 2 + |s.im| := by
    have hgam := Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.norm_gamma_one_sub_div_two_le
      (Q := 0) (le_refl 0) hlo hhi.le
    have hbase : 1 / 2 * ‖(1 : ℂ) + s‖ ≤ 5 / 2 + |s.im| := by
      have : ‖(1 : ℂ) + s‖ ≤ ‖(1 : ℂ)‖ + ‖s‖ := norm_add_le _ _
      simp only [norm_one] at this; linarith
    calc _ ≤ ((1 / 2 : ℝ) * ‖(1 : ℂ) + s‖) ^ (1 / 2 - s.re) := by
            simpa only [zero_add, Complex.ofReal_zero] using hgam
      _ ≤ (5 / 2 + |s.im|) ^ (1 / 2 - s.re) :=
          Real.rpow_le_rpow (by positivity) hbase (by linarith)
      _ ≤ (5 / 2 + |s.im|) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg s.im]) (by linarith)
      _ = 5 / 2 + |s.im| := Real.rpow_one _
  have hpi_le : Real.pi ^ (s.re - 1 / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by linarith)
  rw [norm_mul, norm_riemannZeta_eq_mul_gamma_ratio hs0 (by linarith)
    (gamma_half_ne_zero hs0 (by linarith))]
  calc ‖s - 1‖ * (‖riemannZeta (1 - s)‖ * Real.pi ^ (s.re - 1 / 2) *
          ‖Complex.Gamma ((1 - s) / 2) / Complex.Gamma (s / 2)‖)
      ≤ (3 + 3 * |s.im|) * ((5 + 5 * |s.im|) * 1 * (3 + 3 * |s.im|)) := by
          gcongr <;> linarith [abs_nonneg s.im]
    _ = 45 * (1 + |s.im|) ^ 3 := by ring
    _ ≤ 256 * (1 + |s.im|) ^ 3 := by gcongr; norm_num

private lemma quadratic_exp_growth_update_sub_one_mul_riemannZeta {η : ℝ} (hη1 : η ≤ 1 / 2) :
    ∃ M B₀ : ℝ, ∀ s : ℂ, -η < s.re ∧ s.re < 1 + η →
      ‖Function.update (fun z : ℂ => (z - 1) * riemannZeta z) 1 1 s‖ ≤
        M * Real.exp (B₀ * (1 + |s.im|) ^ 2) := by
  let g : ℂ → ℂ := Function.update (fun z : ℂ => (z - 1) * riemannZeta z) 1 1
  let K : Set ℂ := Set.Icc (-1 / 2 : ℝ) (3 / 2) ×ℂ Set.Icc (-1 : ℝ) 1
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_Icc.reProdIm isCompact_Icc : IsCompact K).exists_bound_of_continuousOn
      differentiable_update_sub_one_mul_riemannZeta.continuous.continuousOn
  refine ⟨max M₀ 256, 2, fun s hs => ?_⟩
  have hs_lo : -1 / 2 ≤ s.re := by linarith [hs.1]
  have hs_hi : s.re ≤ 3 / 2 := by linarith [hs.2]
  by_cases him : |s.im| ≤ 1
  · calc ‖g s‖ ≤ M₀ := hM₀ s ⟨⟨hs_lo, hs_hi⟩, abs_le.mp him⟩
      _ ≤ max M₀ 256 * Real.exp (2 * (1 + |s.im|) ^ 2) :=
          (le_max_left M₀ 256).trans (le_mul_of_one_le_right
            (le_trans (by norm_num) (le_max_right M₀ 256)) (Real.one_le_exp (by positivity)))
  · push Not at him
    have hs1 : s ≠ 1 := fun h => by simp [h] at him; linarith
    have hg_eq : g s = (s - 1) * riemannZeta s := Function.update_of_ne hs1 _ _
    have hpoly : (1 + |s.im|) ^ 3 ≤ Real.exp (2 * (1 + |s.im|) ^ 2) := by
      have ht : 1 ≤ 1 + |s.im| := by linarith [abs_nonneg s.im]
      calc (1 + |s.im|) ^ 3 = (1 + |s.im|) * (1 + |s.im|) ^ 2 := by ring
        _ ≤ Real.exp (1 + |s.im|) * Real.exp ((1 + |s.im|) ^ 2) :=
            mul_le_mul (by linarith [Real.add_one_le_exp (1 + |s.im|)])
              (by linarith [Real.add_one_le_exp ((1 + |s.im|) ^ 2)]) (by positivity)
              (Real.exp_pos _).le
        _ = Real.exp (1 + |s.im| + (1 + |s.im|) ^ 2) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (2 * (1 + |s.im|) ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
    have hpoly_bound : ‖g s‖ ≤ 256 * (1 + |s.im|) ^ 3 := by
      by_cases hre : 1 / 2 ≤ s.re
      · have hsre : |s.re| ≤ 3 / 2 := abs_le.mpr ⟨by linarith, hs_hi⟩
        have hs_norm : ‖s‖ ≤ 3 / 2 + |s.im| := by linarith [Complex.norm_le_abs_re_add_abs_im s]
        have hs1_norm : ‖s - 1‖ ≤ 5 / 2 + |s.im| :=
          (norm_sub_le s 1).trans (by simp only [norm_one]; linarith)
        have him_ge : 1 ≤ ‖s - 1‖ := him.le.trans (by simpa using Complex.abs_im_le_norm (s - 1))
        have hmul : ‖g s‖ ≤ ‖s - 1‖ + 1 + 2 * ‖s - 1‖ * ‖s‖ := by
          rw [hg_eq, norm_mul]
          have hζ := Cslib.ForMathlib.NumberTheory.norm_riemannZeta_le_of_re_pos
            (by linarith : 0 < s.re) hs1
          calc ‖s - 1‖ * ‖riemannZeta s‖
              ≤ ‖s - 1‖ * (1 + ‖s - 1‖⁻¹ + ‖s‖ / s.re) :=
                  mul_le_mul_of_nonneg_left hζ (norm_nonneg _)
            _ = ‖s - 1‖ + 1 + ‖s - 1‖ * ‖s‖ / s.re := by
                  field_simp [(by linarith : ‖s - 1‖ ≠ 0)]
            _ ≤ ‖s - 1‖ + 1 + ‖s - 1‖ * ‖s‖ / (1 / 2) := by gcongr
            _ = _ := by ring
        calc ‖g s‖ ≤ ‖s - 1‖ + 1 + 2 * ‖s - 1‖ * ‖s‖ := hmul
          _ ≤ (3 + 3 * |s.im|) + 1 + 2 * (3 + 3 * |s.im|) * (2 + 2 * |s.im|) := by
              gcongr <;> linarith [abs_nonneg s.im]
          _ ≤ 256 * (1 + |s.im|) ^ 3 := by nlinarith [abs_nonneg s.im]
      · push Not at hre
        exact hg_eq ▸ norm_sub_one_mul_riemannZeta_le_of_re_lt_half hs_lo hre him
    calc ‖g s‖ ≤ 256 * (1 + |s.im|) ^ 3 := hpoly_bound
      _ ≤ 256 * Real.exp (2 * (1 + |s.im|) ^ 2) := by gcongr
      _ ≤ max M₀ 256 * Real.exp (2 * (1 + |s.im|) ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_right M₀ 256) (Real.exp_pos _).le

private lemma norm_sub_one_le_ratio_mul_norm_add_one {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1)
    {s : ℂ} (hs : s.re = -η) : ‖s - 1‖ ≤ ((1 + η) / (1 - η)) * ‖(1 : ℂ) + s‖ := by
  have hden : 0 < 1 - η := by linarith
  have hratio : 1 ≤ (1 + η) / (1 - η) := by rw [one_le_div hden]; linarith
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero,
    Complex.add_re, Complex.add_im, zero_add, hs]
  have h1 : (((1 + η) / (1 - η)) ^ 2) * ((1 + -η) * (1 + -η)) = (-η - 1) * (-η - 1) := by
    field_simp [hden.ne']; ring
  have h2 : s.im * s.im ≤ ((1 + η) / (1 - η)) ^ 2 * (s.im * s.im) :=
    le_mul_of_one_le_left (mul_self_nonneg s.im) (one_le_pow₀ hratio)
  linarith

private lemma rademacher_left_factor_eq {η : ℝ} (hη1 : η < 1) {z : ℂ} (hz : z.re = -η) :
    Real.pi ^ (z.re - 1 / 2) * ((1 / 2 : ℝ) * ‖(1 : ℂ) + z‖) ^ (1 / 2 - z.re) * ‖(1 : ℂ) + z‖ =
      (2 * Real.pi) ^ (-(1 / 2 + η)) * ‖(1 : ℂ) + z‖ ^ (3 / 2 + η) := by
  have hpow_pi : Real.pi ^ (z.re - 1 / 2) * (1 / 2 : ℝ) ^ (1 / 2 + η) =
      (2 * Real.pi) ^ (-(1 / 2 + η)) := by
    rw [hz, Real.rpow_neg (by positivity), Real.mul_rpow (by norm_num) Real.pi_pos.le, mul_inv,
      show (-η - 1 / 2 : ℝ) = -(1 / 2 + η) by ring, Real.rpow_neg Real.pi_pos.le,
      one_div, Real.inv_rpow (by norm_num), mul_comm]
  have hpow_norm : ‖(1 : ℂ) + z‖ ^ (1 / 2 + η) * ‖(1 : ℂ) + z‖ =
      ‖(1 : ℂ) + z‖ ^ (3 / 2 + η) := by
    have hpos : 0 < ‖(1 : ℂ) + z‖ := norm_pos_iff.mpr fun h => by
      have := congr_arg Complex.re h; simp [hz] at this; linarith
    nth_rw 2 [← Real.rpow_one ‖(1 : ℂ) + z‖]; rw [← Real.rpow_add hpos]; congr 1; ring
  rw [show 1 / 2 - z.re = 1 / 2 + η by linarith, Real.mul_rpow (by norm_num) (norm_nonneg _),
    show Real.pi ^ (z.re - 1 / 2) * ((1 / 2 : ℝ) ^ (1 / 2 + η) * ‖(1 : ℂ) + z‖ ^ (1 / 2 + η)) *
        ‖(1 : ℂ) + z‖ = (Real.pi ^ (z.re - 1 / 2) * (1 / 2 : ℝ) ^ (1 / 2 + η)) *
        (‖(1 : ℂ) + z‖ ^ (1 / 2 + η) * ‖(1 : ℂ) + z‖) by ring, hpow_pi, hpow_norm]

private lemma rademacher_convex_rhs_eq {η C Z X : ℝ} (hC : 0 ≤ C) (hZ : 0 ≤ Z) (hX : 0 < X)
    (u : ℝ) :
    (C * Z * (2 * Real.pi) ^ (-(1 / 2 + η))) ^ u * Z ^ (1 - u) *
        X ^ ((3 / 2 + η) * u + 1 * (1 - u)) =
      C ^ u * Z * X * (X / (2 * Real.pi)) ^ ((1 / 2 + η) * u) := by
  have hZ_pow : Z ^ u * Z ^ (1 - u) = Z := by
    rcases eq_or_lt_of_le hZ with rfl | hZpos
    · by_cases hu : u = 0 <;> simp [hu]
    · rw [← Real.rpow_add hZpos, add_sub_cancel, Real.rpow_one]
  have hpi_pow : ((2 * Real.pi) ^ (-(1 / 2 + η))) ^ u * X ^ ((1 / 2 + η) * u) =
      (X / (2 * Real.pi)) ^ ((1 / 2 + η) * u) := by
    rw [← Real.rpow_mul (by positivity), neg_mul, Real.rpow_neg (by positivity),
      ← Real.inv_rpow (by positivity), ← Real.mul_rpow (by positivity) hX.le, inv_mul_eq_div]
  have hX_pow : X ^ ((3 / 2 + η) * u + 1 * (1 - u)) = X * X ^ ((1 / 2 + η) * u) := by
    rw [show (3 / 2 + η) * u + 1 * (1 - u) = 1 + (1 / 2 + η) * u by ring,
      Real.rpow_add hX, Real.rpow_one]
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hC hZ, hX_pow]
  linear_combination C ^ u * X * (((2 * Real.pi) ^ (-(1 / 2 + η))) ^ u *
    X ^ ((1 / 2 + η) * u)) * hZ_pow + C ^ u * Z * X * hpi_pow

/-- **Rademacher's convexity bound for `(s - 1) * ζ s`** ([Rademacher1959], §7, Theorem 4,
case `K = ℚ`): for `0 < η ≤ 1 / 2` and `-η ≤ s.re ≤ 1 + η`,
`‖(s - 1) * ζ s‖ ≤ ((1 + η) / (1 - η)) ^ u * ‖ζ (1 + η)‖ * ‖1 + s‖ *
(‖1 + s‖ / (2 * π)) ^ ((1 + η - s.re) / 2)`, where `u = (1 + η - s.re) / (1 + 2 * η)`. -/
theorem norm_sub_one_mul_riemannZeta_le_rademacher {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    {s : ℂ} (hlo : -η ≤ s.re) (hhi : s.re ≤ 1 + η) :
    ‖(s - 1) * riemannZeta s‖ ≤
      ((1 + η) / (1 - η)) ^ ((1 + η - s.re) / (1 + 2 * η)) *
        ‖riemannZeta (1 + ↑η)‖ * ‖(1 : ℂ) + s‖ *
        (‖(1 : ℂ) + s‖ / (2 * Real.pi)) ^ ((1 + η - s.re) / 2) := by
  have h1η : 0 ≤ 1 - η := by linarith
  rcases eq_or_ne s 1 with rfl | hs1
  · simp only [sub_self, zero_mul, norm_zero]; positivity
  let g : ℂ → ℂ := Function.update (fun z : ℂ => (z - 1) * riemannZeta z) 1 1
  let A : ℝ := ((1 + η) / (1 - η)) * ‖riemannZeta (1 + ↑η)‖ * (2 * Real.pi) ^ (-(1 / 2 + η))
  have hhol : DiffContOnCl ℂ g {z : ℂ | -η < z.re ∧ z.re < 1 + η} :=
    ⟨differentiable_update_sub_one_mul_riemannZeta.differentiableOn,
      differentiable_update_sub_one_mul_riemannZeta.continuous.continuousOn⟩
  have hleft : ∀ z : ℂ, z.re = -η → ‖g z‖ ≤ A * ‖(1 : ℂ) + z‖ ^ (3 / 2 + η) := fun z hz => by
    have hz1 : z ≠ 1 := fun h => by simp [h] at hz; linarith
    have hz0 : z ≠ 0 := fun h => by simp [h] at hz; linarith
    have hz_zeta : ‖riemannZeta (1 - z)‖ ≤ ‖riemannZeta (1 + ↑η)‖ := by
      have hre : (1 - z).re = 1 + η := by simp [hz]
      have hζ := norm_riemannZeta_le_real_of_one_lt_re (by linarith : 1 < (1 - z).re)
      rw [hre] at hζ; push_cast at hζ; exact hζ
    have hgam := Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.norm_gamma_one_sub_div_two_le
      (Q := 0) (s := z) (le_refl 0) (by linarith) (by linarith)
    simp only [zero_add, Complex.ofReal_zero] at hgam
    have hsub := norm_sub_one_le_ratio_mul_norm_add_one hη0.le (by linarith) hz
    rw [show g z = (z - 1) * riemannZeta z from Function.update_of_ne hz1 _ _, norm_mul,
      norm_riemannZeta_eq_mul_gamma_ratio hz0 (by linarith) (gamma_half_ne_zero hz0 (by linarith))]
    calc ‖z - 1‖ * (‖riemannZeta (1 - z)‖ * Real.pi ^ (z.re - 1 / 2) *
            ‖Complex.Gamma ((1 - z) / 2) / Complex.Gamma (z / 2)‖)
        ≤ (((1 + η) / (1 - η)) * ‖(1 : ℂ) + z‖) * (‖riemannZeta (1 + ↑η)‖ *
            Real.pi ^ (z.re - 1 / 2) * ((1 / 2 : ℝ) * ‖(1 : ℂ) + z‖) ^ (1 / 2 - z.re)) := by
              gcongr
      _ = ((1 + η) / (1 - η)) * ‖riemannZeta (1 + ↑η)‖ * (Real.pi ^ (z.re - 1 / 2) *
            ((1 / 2 : ℝ) * ‖(1 : ℂ) + z‖) ^ (1 / 2 - z.re) * ‖(1 : ℂ) + z‖) := by ring
      _ = A * ‖(1 : ℂ) + z‖ ^ (3 / 2 + η) := by
            rw [rademacher_left_factor_eq (by linarith) hz]; ring
  have hright : ∀ z : ℂ, z.re = 1 + η →
      ‖g z‖ ≤ ‖riemannZeta (1 + ↑η)‖ * ‖(1 : ℂ) + z‖ ^ (1 : ℝ) := fun z hz => by
    have hz1 : z ≠ 1 := fun h => by simp [h] at hz; linarith
    have hsub : ‖z - 1‖ ≤ ‖(1 : ℂ) + z‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply]
      simp [hz]; nlinarith [hη0]
    have hzeta : ‖riemannZeta z‖ ≤ ‖riemannZeta (1 + ↑η)‖ := by
      have hζ := norm_riemannZeta_le_real_of_one_lt_re (by linarith : 1 < z.re)
      rw [hz] at hζ; push_cast at hζ; exact hζ
    rw [show g z = (z - 1) * riemannZeta z from Function.update_of_ne hz1 _ _, norm_mul,
      Real.rpow_one]
    exact (mul_le_mul hsub hzeta (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hmain :=
    Cslib.ForMathlib.Complex.norm_le_on_closed_strip_of_convex_rpow_of_quadratic_exp_growth
      (a := -η) (b := 1 + η) (Q := 1) (α := 3 / 2 + η) (β := 1) (A := A)
      (B := ‖riemannZeta (1 + ↑η)‖) (by linarith) (by linarith) (by linarith)
      (by positivity) (norm_nonneg _) hhol
      (quadratic_exp_growth_update_sub_one_mul_riemannZeta hη1) hleft hright s hlo hhi
  have h1s_pos : 0 < ‖(1 : ℂ) + s‖ := norm_pos_iff.mpr fun h => by
    have := congr_arg Complex.re h; simp at this; linarith
  rw [show g s = (s - 1) * riemannZeta s from Function.update_of_ne hs1 _ _,
    show (1 + η - s.re) / (1 + η - -η) = (1 + η - s.re) / (1 + 2 * η) by ring,
    show (s.re - -η) / (1 + η - -η) = 1 - (1 + η - s.re) / (1 + 2 * η) by
      rw [show (1 + η - -η : ℝ) = 1 + 2 * η by ring]
      field_simp [(by linarith : (1 + 2 * η : ℝ) ≠ 0)]; ring] at hmain
  exact hmain.trans_eq ((rademacher_convex_rhs_eq (div_nonneg (by linarith) (by linarith))
    (norm_nonneg _) h1s_pos ((1 + η - s.re) / (1 + 2 * η))).trans
    (by congr 2; field_simp [(by linarith : (1 + 2 * η : ℝ) ≠ 0)]))

/-- **Rademacher's convexity bound for `ζ s`** ([Rademacher1959], §7, Theorem 4, case `K = ℚ`):
for `0 < η ≤ 1 / 2`, `-η ≤ s.re ≤ 1 + η`, and `s ≠ 1`,
`‖ζ s‖ ≤ ((1 + η) / (1 - η)) ^ u * ‖ζ (1 + η)‖ * (‖1 + s‖ / ‖s - 1‖) *
(‖1 + s‖ / (2 * π)) ^ ((1 + η - s.re) / 2)`, where `u = (1 + η - s.re) / (1 + 2 * η)`. -/
theorem norm_riemannZeta_le_rademacher {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    {s : ℂ} (hlo : -η ≤ s.re) (hhi : s.re ≤ 1 + η) (hs1 : s ≠ 1) :
    ‖riemannZeta s‖ ≤
      ((1 + η) / (1 - η)) ^ ((1 + η - s.re) / (1 + 2 * η)) *
        ‖riemannZeta (1 + ↑η)‖ * (‖(1 : ℂ) + s‖ / ‖s - 1‖) *
        (‖(1 : ℂ) + s‖ / (2 * Real.pi)) ^ ((1 + η - s.re) / 2) := by
  have hpos : 0 < ‖s - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hs1)
  have hmul := norm_sub_one_mul_riemannZeta_le_rademacher hη0 hη1 hlo hhi
  rw [norm_mul, ← le_div_iff₀' hpos] at hmul
  exact hmul.trans_eq (by ring)

private lemma rademacher_strip_le_of_im_mul {η : ℝ} (c : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    (hc0 : 0 ≤ c) (hcpi : c ≤ 2 * Real.pi) {s : ℂ} (hlo : 0 ≤ s.re) (hhi : s.re ≤ 1)
    (ht : 1 ≤ |s.im|) (hc2 : 2 + |s.im| ≤ c * |s.im|) :
    ‖riemannZeta s‖ ≤ 3 * c * ‖riemannZeta (1 + ↑η)‖ * |s.im| ^ ((1 + η - s.re) / 2) := by
  have hs1 : s ≠ 1 := fun h => by simp [h] at ht; linarith
  have h1s : ‖(1 : ℂ) + s‖ ≤ c * |s.im| := by
    have hre : |1 + s.re| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc ‖(1 : ℂ) + s‖ ≤ |((1 : ℂ) + s).re| + |((1 : ℂ) + s).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ = |1 + s.re| + |s.im| := by simp
      _ ≤ c * |s.im| := by linarith
  have hrad := norm_riemannZeta_le_rademacher hη0 hη1 (by linarith) (by linarith) hs1
  let u : ℝ := (1 + η - s.re) / (1 + 2 * η)
  have h1 : ((1 + η) / (1 - η)) ^ u ≤ 3 :=
    (Real.rpow_le_rpow (div_nonneg (by linarith) (by linarith))
      ((div_le_iff₀ (by linarith)).mpr (by linarith))
      (div_nonneg (by linarith) (by linarith))).trans
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num)
        ((div_le_one (by linarith)).mpr (by linarith))).trans_eq (Real.rpow_one 3))
  have h3 : ‖(1 : ℂ) + s‖ / ‖s - 1‖ ≤ c := by
    have hden : |s.im| ≤ ‖s - 1‖ := by simpa using Complex.abs_im_le_norm (s - 1)
    rw [div_le_iff₀ (lt_of_lt_of_le (by linarith) hden)]
    exact h1s.trans (by gcongr)
  have h4 : (‖(1 : ℂ) + s‖ / (2 * Real.pi)) ^ ((1 + η - s.re) / 2) ≤
      |s.im| ^ ((1 + η - s.re) / 2) :=
    Real.rpow_le_rpow (by positivity) ((div_le_div_of_nonneg_right h1s (by positivity)).trans
      (by rw [div_le_iff₀ (by positivity)]; nlinarith)) (by linarith)
  calc ‖riemannZeta s‖
      ≤ ((1 + η) / (1 - η)) ^ u * ‖riemannZeta (1 + ↑η)‖ * (‖(1 : ℂ) + s‖ / ‖s - 1‖) *
          (‖(1 : ℂ) + s‖ / (2 * Real.pi)) ^ ((1 + η - s.re) / 2) := hrad
    _ ≤ 3 * ‖riemannZeta (1 + ↑η)‖ * c * |s.im| ^ ((1 + η - s.re) / 2) := by gcongr
    _ = _ := by ring

/-- Critical-strip logarithmic convexity bound for `riemannZeta` (choice `η = 1 / (2 * log |s.im|)`
in `norm_riemannZeta_le_rademacher`): for `0 ≤ s.re ≤ 1` and `3 ≤ |s.im|`,
`‖ζ s‖ ≤ 72 * Real.log |s.im| * |s.im| ^ ((1 - s.re) / 2)`. -/
theorem norm_riemannZeta_le_convex_log {s : ℂ} (hlo : 0 ≤ s.re) (hhi : s.re ≤ 1)
    (ht : 3 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ 72 * Real.log |s.im| * |s.im| ^ ((1 - s.re) / 2) := by
  let η : ℝ := 1 / (2 * Real.log |s.im|)
  have hlog1 : 1 < Real.log |s.im| := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 / 2 := by
    dsimp [η]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hstrip := rademacher_strip_le_of_im_mul 2 hη0 hη1 (by norm_num)
    (by linarith [Real.pi_gt_three]) hlo hhi (by linarith) (by linarith)
  have h2 : ‖riemannZeta (1 + ↑η)‖ ≤ 6 * Real.log |s.im| :=
    (Cslib.NumberTheory.DeLaValleePoussinPNT.norm_riemannZeta_one_add_le
      hη0 (by linarith : η ≤ 1)).trans_eq (by dsimp [η]; field_simp; ring)
  have hexp_exp : |s.im| ^ η ≤ 2 := by
    rw [Real.rpow_def_of_pos (by linarith),
      show Real.log |s.im| * η = 1 / 2 by dsimp [η]; field_simp]
    have hmul : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2), Real.exp_one_lt_d9]
  have hrpow : |s.im| ^ ((1 + η - s.re) / 2) ≤ 2 * |s.im| ^ ((1 - s.re) / 2) := by
    calc |s.im| ^ ((1 + η - s.re) / 2) ≤ |s.im| ^ ((1 - s.re) / 2 + η) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = |s.im| ^ ((1 - s.re) / 2) * |s.im| ^ η := Real.rpow_add (by linarith) _ _
      _ ≤ 2 * |s.im| ^ ((1 - s.re) / 2) := by
          nlinarith [Real.rpow_nonneg (abs_nonneg s.im) ((1 - s.re) / 2)]
  calc ‖riemannZeta s‖ ≤ 3 * 2 * ‖riemannZeta (1 + ↑η)‖ * |s.im| ^ ((1 + η - s.re) / 2) := hstrip
    _ ≤ 3 * 2 * (6 * Real.log |s.im|) * (2 * |s.im| ^ ((1 - s.re) / 2)) := by gcongr
    _ = 72 * Real.log |s.im| * |s.im| ^ ((1 - s.re) / 2) := by ring

/-- Fixed-`ε` critical-strip convexity bound for `riemannZeta`: for `0 < ε ≤ 1 / 2`,
`0 ≤ s.re ≤ 1`, and `1 ≤ |s.im|`,
`‖ζ s‖ ≤ (27 / ε) * |s.im| ^ ((1 - s.re) / 2 + ε)`. -/
theorem norm_riemannZeta_le_of_strip_eps {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    {s : ℂ} (hlo : 0 ≤ s.re) (hhi : s.re ≤ 1) (ht : 1 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ (27 / ε) * |s.im| ^ ((1 - s.re) / 2 + ε) := by
  have hstrip := rademacher_strip_le_of_im_mul 3 hε0 hε1 (by norm_num)
    (by linarith [Real.pi_gt_three]) hlo hhi ht (by linarith)
  have h2 : ‖riemannZeta (1 + ↑ε)‖ ≤ 3 / ε :=
    Cslib.NumberTheory.DeLaValleePoussinPNT.norm_riemannZeta_one_add_le hε0 (by linarith)
  have hexp : |s.im| ^ ((1 + ε - s.re) / 2) ≤ |s.im| ^ ((1 - s.re) / 2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le ht (by linarith)
  calc ‖riemannZeta s‖ ≤ 3 * 3 * ‖riemannZeta (1 + ↑ε)‖ * |s.im| ^ ((1 + ε - s.re) / 2) := hstrip
    _ ≤ 3 * 3 * (3 / ε) * |s.im| ^ ((1 - s.re) / 2 + ε) := by gcongr
    _ = (27 / ε) * |s.im| ^ ((1 - s.re) / 2 + ε) := by ring

/-- Sublinear critical-strip upper bound for `riemannZeta`: for `0 ≤ s.re ≤ 1` and
`2 ^ 28 ≤ |s.im|`, `‖ζ s‖ < |s.im|`. -/
theorem norm_riemannZeta_lt_linear_im_on_strip {s : ℂ} (hlo : 0 ≤ s.re) (hhi : s.re ≤ 1)
    (ht : (2 : ℝ) ^ 28 ≤ |s.im|) : ‖riemannZeta s‖ < |s.im| := by
  have ht1 : 1 ≤ |s.im| := le_trans (by norm_num) ht
  have hbound := norm_riemannZeta_le_of_strip_eps (ε := 1 / 4) (by norm_num) (by norm_num)
    hlo hhi ht1
  have hexp : (1 - s.re) / 2 + 1 / 4 ≤ (3 / 4 : ℝ) := by linarith
  have h108 : (27 / (1 / 4) : ℝ) < |s.im| ^ (1 / 4 : ℝ) := by
    have hpow : (2 : ℝ) ^ 7 ≤ |s.im| ^ (1 / 4 : ℝ) := by
      have h28 : ((2 : ℝ) ^ 7) ^ (4 : ℕ) ≤ |s.im| := by norm_num at ht ⊢; exact ht
      have hr : (2 : ℝ) ^ 7 = (((2 : ℝ) ^ 7) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ 7) 4, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [hr]
      exact Real.rpow_le_rpow (by positivity) h28 (by norm_num)
    linarith [show (27 / (1 / 4) : ℝ) < (2 : ℝ) ^ 7 by norm_num]
  have hmul : ‖riemannZeta s‖ ≤ 108 * |s.im| ^ (3 / 4 : ℝ) := by
    refine hbound.trans ?_
    have : (27 / (1 / 4) : ℝ) = 108 := by norm_num
    rw [this]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1 hexp) (by norm_num)
  have hlt : 108 * |s.im| ^ (3 / 4 : ℝ) < |s.im| ^ (1 / 4 : ℝ) * |s.im| ^ (3 / 4 : ℝ) :=
    mul_lt_mul_of_pos_right (by norm_num at h108; exact h108)
      (Real.rpow_pos_of_pos (by linarith) _)
  have hsum : |s.im| ^ (1 / 4 : ℝ) * |s.im| ^ (3 / 4 : ℝ) = |s.im| := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  exact hmul.trans_lt (hlt.trans_eq hsum)

private lemma hasProd_nnnorm {α R : Type*} [SeminormedCommRing R] [NormMulClass R] [NormOneClass R]
    {f : α → R} {x : R} (hfx : HasProd f x) : HasProd (‖f ·‖₊) ‖x‖₊ := by
  simp only [HasProd, ← nnNorm_prod, SummationFilter.unconditional_filter] at ⊢ hfx
  exact hfx.nnNorm

/-- Vertical-line Euler-product lower bound for `riemannZeta` (adapted from `ZetaFixedLowerBound`
in `StrongPNT.lean` from `AlexKontorovich/PrimeNumberTheoremAnd`, Apache-2.0): for all `σ > 1`
and `t : ℝ`, `‖ζ (2 * σ) / ζ σ‖ ≤ ‖ζ (σ + I * t)‖`. -/
theorem norm_riemannZeta_ratio_le_on_verticalLine {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖riemannZeta (2 * (σ : ℂ)) / riemannZeta (σ : ℂ)‖ ≤
      ‖riemannZeta ((σ : ℂ) + I * (t : ℂ))‖ := by
  let f : ℂ → Nat.Primes → ℂ := fun z p => (1 - (p : ℂ) ^ (-z))⁻¹
  have mpNorm : ∀ {z : ℂ}, 1 < z.re → Multipliable (fun p : Nat.Primes => ‖f z p‖₊) :=
    fun {z} hz => ⟨‖riemannZeta z‖₊, hasProd_nnnorm (riemannZeta_eulerProduct_hasProd hz)⟩
  have htprod : ∀ {z : ℂ}, 1 < z.re → ‖riemannZeta z‖₊ = ∏' p : Nat.Primes, ‖f z p‖₊ :=
    fun {z} hz => (hasProd_nnnorm (riemannZeta_eulerProduct_hasProd hz)).tprod_eq.symm
  have h1 : 1 < (σ : ℂ).re := by simp [hσ]
  have h2 : 1 < (2 * (σ : ℂ)).re := by simp; linarith
  have h3 : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [hσ]
  have hnn : ‖riemannZeta (2 * (σ : ℂ)) / riemannZeta (σ : ℂ)‖₊ ≤
      ‖riemannZeta ((σ : ℂ) + I * (t : ℂ))‖₊ := by
    have hne : ‖riemannZeta (σ : ℂ)‖₊ ≠ 0 :=
      nnNorm_ne_zero_iff.mpr (riemannZeta_ne_zero_of_one_lt_re h1)
    rw [nnNorm_div, div_le_iff₀ (pos_iff_ne_zero.mpr hne), htprod h2, htprod h3, htprod h1,
      ← (mpNorm h3).tprod_mul (mpNorm h1)]
    refine (mpNorm h2).tprod_le_tprod (fun p => ?_) ((mpNorm h3).mul (mpNorm h1))
    simp only [f, nnNorm_inv, ← mul_inv]
    have hfact : ‖1 - (p : ℂ) ^ (-(2 * (σ : ℂ)))‖₊ =
        ‖1 + (p : ℂ) ^ (-(σ : ℂ))‖₊ * ‖1 - (p : ℂ) ^ (-(σ : ℂ))‖₊ := by
      rw [← nnNorm_mul]
      congr 1
      have hsq : ((p : ℂ) ^ (-(σ : ℂ))) ^ 2 = (p : ℂ) ^ (-(2 * (σ : ℂ))) := by
        rw [← Complex.cpow_nat_mul]; congr 1; push_cast; ring
      rw [← hsq]; ring
    have hne_p : ∀ {z : ℂ}, 1 < z.re → 1 - (p : ℂ) ^ (-z) ≠ 0 :=
      fun hz => Complex.one_sub_prime_cpow_ne_zero p.property hz
    rw [inv_le_inv₀ (nnNorm_pos.mpr (hne_p h2))
      (mul_pos (nnNorm_pos.mpr (hne_p h3)) (nnNorm_pos.mpr (hne_p h1))), hfact]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm]
    have hsub : ‖1 - (p : ℂ) ^ (-((σ : ℂ) + I * (t : ℂ)))‖ ≤ 1 + (p : ℝ) ^ (-σ) := by
      calc ‖1 - (p : ℂ) ^ (-((σ : ℂ) + I * (t : ℂ)))‖
          ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ (-((σ : ℂ) + I * (t : ℂ)))‖ := norm_sub_le _ _
        _ = 1 + (p : ℝ) ^ (-σ) := by
            simp [Complex.norm_natCast_cpow_of_pos (Nat.Prime.pos p.property)]
    refine hsub.trans_eq ?_
    rw [← Real.norm_of_nonneg (by positivity : 0 ≤ 1 + (p : ℝ) ^ (-σ)), ← Complex.norm_real]
    congr 1
    push_cast
    rw [Complex.ofReal_cpow (Nat.cast_nonneg p.val)]
    simp
  exact NNReal.coe_le_coe.mpr hnn

private example : ‖((1 : ℂ) - 1) * riemannZeta 1‖ ≤
    ((1 + (1 / 2 : ℝ)) / (1 - 1 / 2)) ^ ((1 + 1 / 2 - (1 : ℂ).re) / (1 + 2 * (1 / 2))) *
      ‖riemannZeta (1 + ↑(1 / 2 : ℝ))‖ * ‖(1 : ℂ) + 1‖ *
      (‖(1 : ℂ) + 1‖ / (2 * Real.pi)) ^ ((1 + 1 / 2 - (1 : ℂ).re) / 2) :=
  norm_sub_one_mul_riemannZeta_le_rademacher (η := 1 / 2) (by norm_num) (le_refl _)
    (by norm_num) (by norm_num)

private example :
    ‖riemannZeta (1 / 2 + 3 * I)‖ ≤ 72 * Real.log |(1 / 2 + 3 * I).im| *
      |(1 / 2 + 3 * I).im| ^ ((1 - (1 / 2 + 3 * I).re) / 2) :=
  norm_riemannZeta_le_convex_log (by norm_num) (by norm_num) (by simp)

private example :
    ‖riemannZeta (2 * (3 / 2 : ℂ)) / riemannZeta (3 / 2 : ℂ)‖ ≤
      ‖riemannZeta ((3 / 2 : ℂ) + I * (4 : ℂ))‖ := by
  simpa using norm_riemannZeta_ratio_le_on_verticalLine (σ := 3 / 2) (by norm_num) 4

end Cslib.ForMathlib.NumberTheory.RiemannZetaConvexity
