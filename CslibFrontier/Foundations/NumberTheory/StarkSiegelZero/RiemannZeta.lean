/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.NumberTheory.StarkSiegelZero.Lemmas
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import CslibFrontier.Foundations.NumberTheory.DeLaValleePoussinPNT.EulerMaclaurin
import CslibFrontier.Foundations.NumberTheory.DeLaValleePoussinPNT.ZeroFreeRegion
import CslibFrontier.Foundations.NumberTheory.ZetaFiniteOrder
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Stark (1974) Lemmas 1 and 2 Specialized to Riemann's `s(s - 1)ζ(s)`

This module instantiates `Cslib.NumberTheory.StarkSiegelZero.CompletedLData`, `stark_lemma_one`,
and `stark_lemma_two` unconditionally on Riemann's entire function `s(s - 1)ζ(s)` (via
`completedRiemannZeta₀`), and verifies the exceptional-zero branch (`starkZeroFactor ≠ 1`) on an
explicit quadratic witness.

## Main definitions

* `Cslib.NumberTheory.StarkSiegelZero.riemannXiF`: `s * DirichletCharacter.LFunctionTrivChar₁ 1 s`.
* `Cslib.NumberTheory.StarkSiegelZero.riemannXiG`: `s * (s - 1) * completedRiemannZeta₀ s + 1`.
* `Cslib.NumberTheory.StarkSiegelZero.riemannCompletedLData`: unconditional `CompletedLData`
  witness with `α = π⁻¹`, `a = 1`, `b = c = 0`.

## Main results

* `Cslib.NumberTheory.StarkSiegelZero.stark_lemma_one_riemannXi`: Stark Lemma 1 for `riemannXiF`.
* `Cslib.NumberTheory.StarkSiegelZero.exists_stark_lemma_two_riemannXi`: Stark Lemma 2 for
  `riemannXiF` via `DeLaValleePoussinPNT.exists_zetaOneLogDerivBound`.
-/

public section

noncomputable section

namespace Cslib.NumberTheory.StarkSiegelZero

open Complex Filter Set Topology
open Cslib.ForMathlib.Complex
open scoped BigOperators Real

/-- The entire pole-cleared Riemann zeta factor `f(s) = s * (s - 1) * ζ(s)` (taking `f(1) = 1`
via Mathlib's `DirichletCharacter.LFunctionTrivChar₁ 1`). -/
@[expose] def riemannXiF (s : ℂ) : ℂ := s * DirichletCharacter.LFunctionTrivChar₁ 1 s

/-- The entire completed Riemann xi function `g(s) = s * (s - 1) * Λ₀(s) + 1`, matching
`π ^ (-s / 2) * Γ(s / 2) * riemannXiF s` away from `{0, -2, -4, ...}`. -/
@[expose] def riemannXiG (s : ℂ) : ℂ := s * (s - 1) * completedRiemannZeta₀ s + 1

private lemma LFunctionTrivChar₁_one_apply_one :
    DirichletCharacter.LFunctionTrivChar₁ 1 1 = 1 := by
  simp [DirichletCharacter.LFunctionTrivChar₁]

private lemma riemannXiG_eq_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    riemannXiG s = ((π⁻¹ : ℝ) : ℂ) ^ (s / 2) * Complex.Gamma (s / 2) ^ 1 *
      Complex.Gamma ((s + 1) / 2) ^ 0 * Complex.Gamma s ^ 0 * riemannXiF s := by
  have hpi_pow : ((π⁻¹ : ℝ) : ℂ) ^ (s / 2) = (π : ℂ) ^ (-s / 2) := by
    have h1 : ((π⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero Real.pi_ne_zero)
    have h2 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [Complex.cpow_def_of_ne_zero h1, Complex.cpow_def_of_ne_zero h2,
      ← Complex.ofReal_log (inv_pos.mpr Real.pi_pos).le,
      ← Complex.ofReal_log Real.pi_pos.le, Real.log_inv]
    congr 1
    push_cast
    ring
  simp only [pow_one, pow_zero, mul_one, hpi_pow]
  by_cases hs1 : s = 1
  · subst hs1
    rw [riemannXiG, riemannXiF, LFunctionTrivChar₁_one_apply_one, mul_one, mul_one, sub_self,
      mul_zero, zero_mul, zero_add]
    have hΓ : Complex.Gamma ((1 : ℂ) / 2) = (π : ℂ) ^ (1 / 2 : ℂ) := by
      rw [Complex.Gamma_one_half_eq]
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [hΓ, ← Complex.cpow_add _ _ hpi]
    ring_nf
    simp
  · have hs0 : s ≠ 0 := Complex.ne_zero_of_re_pos hs
    have hΓ_ne : Complex.Gamma (s / 2) ≠ 0 := Complex.Gamma_ne_zero (fun m h => by
      have := congrArg Complex.re h
      simp at this
      linarith [Nat.cast_nonneg (α := ℝ) m])
    have hpi_ne : (π : ℂ) ^ (-s / 2) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
      exact Complex.exp_ne_zero _
    rw [riemannXiF, Cslib.NumberTheory.DeLaValleePoussinPNT.LFunctionTrivChar₁_apply_of_ne_one hs1,
      riemannZeta_eq_completedRiemannZeta₀ hs0, riemannXiG]
    field_simp [hpi_ne, hΓ_ne, hs0, sub_ne_zero.mpr hs1]
    ring

private lemma riemannXiG_order_one : EntireOfOrderAtMost 1 riemannXiG := by
  have hdiff : Differentiable ℂ riemannXiG :=
    ((differentiable_id.mul (differentiable_id.sub_const 1)).mul
      differentiable_completedZeta₀).add (differentiable_const 1)
  refine (entireOfOrderAtMost_iff 1 riemannXiG).mpr ⟨hdiff, fun ε hε => ?_⟩
  obtain ⟨C₀, hC₀, hbound⟩ := Cslib.ForMathlib.NumberTheory.completedRiemannZeta₀_order_one ε hε
  refine ⟨C₀ + 3, by linarith, fun z => ?_⟩
  have hR1 : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
  have hpow : 1 + ‖z‖ ≤ (1 + ‖z‖) ^ (1 + ε) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hR1 (by linarith : 1 ≤ 1 + ε)
  have h1_le : 1 ≤ (1 + ‖z‖) ^ (1 + ε) := Real.one_le_rpow hR1 (by linarith)
  have hpoly : ‖z * (z - 1)‖ ≤ Real.exp (2 * (1 + ‖z‖) ^ (1 + ε)) := by
    have hz0 : ‖z‖ ≤ 1 + ‖z‖ := by linarith
    have hz1 : ‖z - 1‖ ≤ 1 + ‖z‖ := (norm_sub_le z 1).trans_eq (by rw [norm_one, add_comm])
    have hexp : 1 + ‖z‖ ≤ Real.exp (1 + ‖z‖) := by linarith [Real.add_one_le_exp (1 + ‖z‖)]
    calc ‖z * (z - 1)‖ = ‖z‖ * ‖z - 1‖ := norm_mul z (z - 1)
      _ ≤ (1 + ‖z‖) ^ (2 : ℕ) := by
        rw [sq]
        exact mul_le_mul hz0 hz1 (norm_nonneg _) (by positivity)
      _ ≤ (Real.exp (1 + ‖z‖)) ^ (2 : ℕ) := pow_le_pow_left₀ (by positivity) hexp 2
      _ = Real.exp (2 * (1 + ‖z‖)) := by rw [← Real.exp_natCast_mul]; simp
      _ ≤ Real.exp (2 * (1 + ‖z‖) ^ (1 + ε)) := Real.exp_le_exp.mpr (by linarith)
  have hprod : ‖z * (z - 1) * completedRiemannZeta₀ z‖ ≤
      Real.exp ((C₀ + 2) * (1 + ‖z‖) ^ (1 + ε)) := by
    rw [norm_mul]
    calc ‖z * (z - 1)‖ * ‖completedRiemannZeta₀ z‖
        ≤ Real.exp (2 * (1 + ‖z‖) ^ (1 + ε)) * Real.exp (C₀ * (1 + ‖z‖) ^ (1 + ε)) :=
          mul_le_mul hpoly (hbound z) (norm_nonneg _) (by positivity)
      _ = Real.exp ((C₀ + 2) * (1 + ‖z‖) ^ (1 + ε)) := by rw [← Real.exp_add]; ring_nf
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp ((C₀ + 2) * (1 + ‖z‖) ^ (1 + ε)) :=
    Real.one_le_exp (mul_nonneg (by positivity) (by positivity))
  have h2_le : (2 : ℝ) ≤ Real.exp (1 * (1 + ‖z‖) ^ (1 + ε)) := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact h2e.trans (Real.exp_le_exp.mpr (by linarith))
  calc ‖riemannXiG z‖ ≤ ‖z * (z - 1) * completedRiemannZeta₀ z‖ + 1 := by
        simpa [riemannXiG, norm_one] using norm_add_le (z * (z - 1) * completedRiemannZeta₀ z) 1
    _ ≤ 2 * Real.exp ((C₀ + 2) * (1 + ‖z‖) ^ (1 + ε)) := by linarith
    _ ≤ Real.exp (1 * (1 + ‖z‖) ^ (1 + ε)) * Real.exp ((C₀ + 2) * (1 + ‖z‖) ^ (1 + ε)) :=
        mul_le_mul_of_nonneg_right h2_le (by positivity)
    _ = Real.exp ((C₀ + 3) * (1 + ‖z‖) ^ (1 + ε)) := by rw [← Real.exp_add]; ring_nf

private theorem riemannXiF_pos_of_one_lt {σ : ℝ} (hσ : 1 < σ) :
    (riemannXiF (σ : ℂ)).im = 0 ∧ 0 < (riemannXiF (σ : ℂ)).re := by
  have hne1 : (σ : ℂ) ≠ 1 := fun h => by
    have : σ = 1 := by exact_mod_cast h
    linarith
  have hre1 : 1 < (σ : ℂ).re := by simpa using hσ
  have hζ_eq : riemannZeta (σ : ℂ) =
      ((∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ σ : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre1, Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (by positivity),
      Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one]
  have hsm : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ σ) := by
    refine ((summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hσ)).congr fun n => ?_
    simp [one_div]
  have hζ_pos : 1 ≤ ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ σ := by
    simpa using hsm.le_tsum 0 (fun n _ => by positivity)
  rw [riemannXiF, Cslib.NumberTheory.DeLaValleePoussinPNT.LFunctionTrivChar₁_apply_of_ne_one hne1,
    hζ_eq]
  have hprod : ((σ : ℂ) * (((σ : ℂ) - 1) *
      ((∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ σ : ℝ) : ℂ))) =
      ((σ * (σ - 1) * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ σ : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hprod, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)⟩

private theorem riemannXiG_zeros_strip {ρ : ℂ} (hρ : riemannXiG ρ = 0) :
    0 < ρ.re ∧ ρ.re < 1 := by
  have hne_ge1 : ∀ z : ℂ, 1 ≤ z.re → riemannXiG z ≠ 0 := fun z hz => by
    have hz_pos : 0 < z.re := by linarith
    rw [riemannXiG_eq_of_re_pos hz_pos]
    have hpi : ((π⁻¹ : ℝ) : ℂ) ^ (z / 2) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero Real.pi_ne_zero))]
      exact Complex.exp_ne_zero _
    have hΓ : Complex.Gamma (z / 2) ^ 1 ≠ 0 := by
      rw [pow_one]
      exact Complex.Gamma_ne_zero (fun m h => by
        have := congrArg Complex.re h
        simp at this
        linarith [Nat.cast_nonneg (α := ℝ) m])
    have hf : riemannXiF z ≠ 0 := by
      rw [riemannXiF]
      refine mul_ne_zero (Complex.ne_zero_of_re_pos hz_pos) ?_
      by_cases hz1 : z = 1
      · subst hz1
        rw [LFunctionTrivChar₁_one_apply_one]
        exact one_ne_zero
      · rw [Cslib.NumberTheory.DeLaValleePoussinPNT.LFunctionTrivChar₁_apply_of_ne_one hz1]
        exact mul_ne_zero (sub_ne_zero.mpr hz1) (riemannZeta_ne_zero_of_one_le_re hz)
    simpa only [pow_zero, mul_one] using mul_ne_zero (mul_ne_zero hpi hΓ) hf
  by_contra hnot
  rw [not_and_or] at hnot
  rcases hnot with hle0 | hge1
  · refine hne_ge1 (1 - ρ) (by simp; linarith) ?_
    rw [riemannXiG, completedRiemannZeta₀_one_sub,
      show (1 - ρ) * (1 - ρ - 1) = ρ * (ρ - 1) by ring]
    exact hρ
  · exact hne_ge1 ρ (le_of_not_gt hge1) hρ

/-- Concrete `CompletedLData` witness for Riemann's `s(s - 1)ζ(s)` with `α = π⁻¹`, `a = 1`,
`b = c = 0`, discharging non-vacuity of `CompletedLData` unconditionally. -/
def riemannCompletedLData : CompletedLData where
  f := riemannXiF
  g := riemannXiG
  α := π⁻¹
  a := 1
  b := 0
  c := 0
  α_pos := inv_pos.mpr Real.pi_pos
  f_entire := differentiable_id.mul (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1)
  f_pos_of_one_lt _ hσ := riemannXiF_pos_of_one_lt hσ
  g_eq_of_re_pos _ hs := riemannXiG_eq_of_re_pos hs
  g_order_one := riemannXiG_order_one
  g_one_sub s := by
    rw [riemannXiG, riemannXiG, completedRiemannZeta₀_one_sub]
    ring
  g_zeros_strip _ hρ := riemannXiG_zeros_strip hρ

/-- Specialization of Stark Lemma 1 ([Stark1974], Eq. (5)) to Riemann's `s(s - 1)ζ(s)` on
`{s | 1 ≤ s.re}`. -/
theorem stark_lemma_one_riemannXi {s : ℂ} (hs : 1 ≤ s.re) :
    (1 / 2 : ℂ) * ∑' p : DivisorZeroIndex₀ riemannXiG Set.univ,
        (1 / (s - p.val) + 1 / (s - starRingEnd ℂ p.val)) =
      (1 / 2 : ℂ) * (Real.log π⁻¹ : ℂ) +
        (1 / 2 : ℂ) * Complex.digamma (s / 2) +
        logDeriv riemannXiF s := by
  have h := stark_lemma_one riemannCompletedLData
    (riemannCompletedLData.g_ne_zero_of_one_le_re hs)
    (fun _ m hm => by
      have := congrArg Complex.re hm
      simp at this
      linarith [Nat.cast_nonneg (α := ℝ) m])
    (fun h => False.elim (h rfl))
    (fun h => False.elim (h rfl))
  simpa [riemannCompletedLData] using h

private lemma logDeriv_riemannXiF_re_le {σ : ℝ} (hσ1 : 1 < σ) :
    (logDeriv riemannXiF (σ : ℂ)).re ≤ 1 / σ + 1 / (σ - 1) := by
  have hne1 : (σ : ℂ) ≠ 1 := fun h => by
    have : σ = 1 := by exact_mod_cast h
    linarith
  have hre1 : 1 < (σ : ℂ).re := by simpa using hσ1
  have hnb : riemannXiF =ᶠ[𝓝 (σ : ℂ)] fun w : ℂ => w * (w - 1) * riemannZeta w := by
    refine Filter.eventually_of_mem (isOpen_ne.mem_nhds hne1) fun w hw => ?_
    rw [riemannXiF, Cslib.NumberTheory.DeLaValleePoussinPNT.LFunctionTrivChar₁_apply_of_ne_one hw]
    ring
  rw [(logDeriv_congr_nhds hnb).eq_of_nhds]
  have h0 : (σ : ℂ) ≠ 0 := by exact_mod_cast (by linarith : σ ≠ 0)
  have hs1' : (σ : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hne1
  have hld : logDeriv (fun w : ℂ => w * (w - 1) * riemannZeta w) (σ : ℂ) =
      1 / (σ : ℂ) + 1 / ((σ : ℂ) - 1) + logDeriv riemannZeta (σ : ℂ) := by
    rw [logDeriv_fun_mul (f := fun w : ℂ => w * (w - 1)) (g := riemannZeta) (σ : ℂ)
        (mul_ne_zero h0 hs1') (riemannZeta_ne_zero_of_one_le_re hre1.le)
        ((differentiableAt_id (𝕜 := ℂ)).mul ((differentiableAt_id (𝕜 := ℂ)).sub_const (1 : ℂ)))
        (differentiableAt_riemannZeta hne1),
      logDeriv_fun_mul (f := fun w : ℂ => w) (g := fun w : ℂ => w - 1) (σ : ℂ) h0 hs1'
        (differentiableAt_id (𝕜 := ℂ)) ((differentiableAt_id (𝕜 := ℂ)).sub_const (1 : ℂ))]
    have hl1 : logDeriv (fun w : ℂ => w) (σ : ℂ) = 1 / (σ : ℂ) := by simp [logDeriv_apply]
    have hl2 : logDeriv (fun w : ℂ => w - 1) (σ : ℂ) = 1 / ((σ : ℂ) - 1) := by
      simp [logDeriv_apply]
    rw [hl1, hl2]
  have hneg_re : (logDeriv riemannZeta (σ : ℂ)).re ≤ 0 := by
    have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre1
    have hld_eq : logDeriv riemannZeta (σ : ℂ) =
        -LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) := by
      rw [logDeriv_apply, hL]
      ring
    rw [hld_eq, Complex.neg_re, neg_nonpos, LSeries, ← Complex.reCLM_apply,
      ← (Complex.reCLM.hasSum (ArithmeticFunction.LSeriesSummable_vonMangoldt hre1).hasSum).tsum_eq]
    refine tsum_nonneg fun n => ?_
    by_cases hn : n = 0
    · simp [hn]
    · rw [Complex.reCLM_apply, LSeries.term_of_ne_zero hn,
        show ((ArithmeticFunction.vonMangoldt n : ℂ) / ((n : ℂ) ^ (σ : ℂ))) =
          ((ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ : ℝ) : ℂ) by
            rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n),
              ← Complex.ofReal_div],
        Complex.ofReal_re]
      exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  have hr1 : (1 / (σ : ℂ)).re = 1 / σ := by
    rw [show (1 / (σ : ℂ)) = ((1 / σ : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  have hr2 : (1 / ((σ : ℂ) - 1)).re = 1 / (σ - 1) := by
    rw [show (1 / ((σ : ℂ) - 1)) = ((1 / (σ - 1) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  rw [hld]
  simp only [Complex.add_re, hr1, hr2]
  linarith

/-- Specialization of Stark Lemma 2 ([Stark1974], Eq. (6)) to Riemann's `s(s - 1)ζ(s)`
(non-exceptional case `E = 1`, `c₁ = 0`, `c₂ = 1`) using the zero-free box from
`DeLaValleePoussinPNT.exists_zetaOneLogDerivBound`. -/
theorem exists_stark_lemma_two_riemannXi :
    ∃ d : ℝ, 3 ≤ d ∧
      (starkConst 0 1)⁻¹ * (riemannXiF ((1 + (4 * Real.log d)⁻¹ : ℝ) : ℂ)).re < 1 := by
  obtain ⟨η, C, hB⟩ := Cslib.NumberTheory.DeLaValleePoussinPNT.exists_zetaOneLogDerivBound
  let d : ℝ := max 3 (Real.exp ((Real.log 3) ^ 9 / (4 * η)))
  have hd3 : 3 ≤ d := le_max_left _ _
  have hlog : 1 < Real.log d := by
    have hexp3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log d := Real.log_lt_log (Real.exp_pos 1) (hexp3.trans_le hd3)
  have hlog_ge : (Real.log 3) ^ 9 / (4 * η) ≤ Real.log d := by
    calc (Real.log 3) ^ 9 / (4 * η) = Real.log (Real.exp ((Real.log 3) ^ 9 / (4 * η))) :=
          (Real.log_exp _).symm
      _ ≤ Real.log d := Real.log_le_log (Real.exp_pos _) (le_max_right _ _)
  have hinv_le : (4 * Real.log d)⁻¹ ≤ η / (Real.log 3) ^ 9 := by
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have h4 : 0 < 4 * η := mul_pos (by norm_num) hB.eta_pos
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    calc (1 : ℝ) = (4 * η / (Real.log 3) ^ 9) * ((Real.log 3) ^ 9 / (4 * η)) := by
          field_simp [hB.eta_pos.ne']
      _ ≤ (4 * η / (Real.log 3) ^ 9) * Real.log d := by gcongr
      _ = (η / (Real.log 3) ^ 9) * (4 * Real.log d) := by ring
  have hno_zero : ∀ s ∈ starkZeroRegion d, riemannXiF s ≠ 0 := by
    intro s hs hfs
    have hinv_lt : (4 * Real.log d)⁻¹ < 1 / 4 := by
      rw [inv_lt_comm₀ (by positivity) (by norm_num)]
      linarith
    have hs_pos : 0 < s.re := by linarith [hs.1]
    have hL0 : DirichletCharacter.LFunctionTrivChar₁ 1 s = 0 :=
      (mul_eq_zero.mp hfs).resolve_left (Complex.ne_zero_of_re_pos hs_pos)
    have hs_le1 : s.re < 1 := by
      by_contra hnot
      push Not at hnot
      by_cases hs1 : s = 1
      · subst hs1
        exact one_ne_zero (by rwa [LFunctionTrivChar₁_one_apply_one] at hL0)
      · rw [Cslib.NumberTheory.DeLaValleePoussinPNT.LFunctionTrivChar₁_apply_of_ne_one hs1] at hL0
        exact (mul_ne_zero (sub_ne_zero.mpr hs1) (riemannZeta_ne_zero_of_one_le_re hnot)) hL0
    have him3 : |s.im| ≤ 3 := by linarith [hs.2]
    have hlo : 1 - η / (Real.log (max 3 |s.im|)) ^ 9 ≤ s.re := by
      rw [max_eq_left him3]
      linarith [hs.1]
    exact hB.ne_zero s hlo (by linarith) hL0
  have hdα : π⁻¹ ≤ d := (inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])).trans (by linarith)
  have hL2 := stark_lemma_two riemannCompletedLData (c₁ := 0) (c₂ := 1) (d := d)
    le_rfl zero_lt_one hd3 hdα (by dsimp only [riemannCompletedLData]; norm_num; exact hlog.le)
    (fun σ hσ1 _ => by
      rw [zero_mul, add_zero]
      exact logDeriv_riemannXiF_re_le hσ1)
    (fun s₁ hs₁ s₂ _ => False.elim (hno_zero s₁ hs₁.1 hs₁.2))
    (fun s hs hfs => False.elim (hno_zero s hs hfs))
  dsimp only [riemannCompletedLData] at hL2
  have hE : starkZeroFactor riemannXiF d = 1 := starkZeroFactor_eq_one_of_ne_zero hno_zero
  have hf1 : (riemannXiF (1 : ℂ)).re = 1 := by
    simp [riemannXiF]
  rw [hE, mul_one, hf1] at hL2
  exact ⟨d, hd3, hL2⟩

private example :
    let f : ℂ → ℂ := fun s => (s - (9 / 10 : ℂ)) * (s - (1 / 10 : ℂ))
    (starkConst 0 1)⁻¹ * ((1 - (9 / 10 : ℝ)) / (1 + (4 * Real.log 3)⁻¹ - (9 / 10 : ℝ))) *
        (f ((1 + (4 * Real.log 3)⁻¹ : ℝ) : ℂ)).re <
      (f 1).re := by
  let f : ℂ → ℂ := fun s => (s - (9 / 10 : ℂ)) * (s - (1 / 10 : ℂ))
  have hf_diff : Differentiable ℂ f :=
    (differentiable_id.sub_const _).mul (differentiable_id.sub_const _)
  have hexp3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hlog3 : 1 < Real.log 3 := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) hexp3
  have hinv_lt : (4 * Real.log 3)⁻¹ < 1 / 4 := by
    rw [inv_lt_comm₀ (by positivity) (by norm_num)]
    linarith
  let D : CompletedLData :=
    { f := f
      g := f
      α := 1
      a := 0
      b := 0
      c := 0
      α_pos := one_pos
      f_entire := hf_diff
      f_pos_of_one_lt := fun σ hσ => by
        have hcast : f (σ : ℂ) = (((σ - 9 / 10) * (σ - 1 / 10) : ℝ) : ℂ) := by
          dsimp [f]
          push_cast
          rfl
        rw [hcast, Complex.ofReal_im, Complex.ofReal_re]
        exact ⟨rfl, mul_pos (by linarith) (by linarith)⟩
      g_eq_of_re_pos := fun s _ => by simp [pow_zero]
      g_order_one := by
        refine (entireOfOrderAtMost_iff 1 f).mpr
          ⟨hf_diff, fun ε hε => ⟨2, by norm_num, fun z => ?_⟩⟩
        have hR1 : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
        have h1 : ‖z - (9 / 10 : ℂ)‖ ≤ 1 + ‖z‖ := by
          refine (norm_sub_le z (9 / 10 : ℂ)).trans ?_
          rw [show ‖(9 / 10 : ℂ)‖ = 9 / 10 by norm_num]
          linarith
        have h2 : ‖z - (1 / 10 : ℂ)‖ ≤ 1 + ‖z‖ := by
          refine (norm_sub_le z (1 / 10 : ℂ)).trans ?_
          rw [show ‖(1 / 10 : ℂ)‖ = 1 / 10 by norm_num]
          linarith
        have hexp : 1 + ‖z‖ ≤ Real.exp (1 + ‖z‖) := by linarith [Real.add_one_le_exp (1 + ‖z‖)]
        have hpow : 1 + ‖z‖ ≤ (1 + ‖z‖) ^ (1 + ε) := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le hR1 (by linarith : 1 ≤ 1 + ε)
        calc ‖f z‖ = ‖z - 9 / 10‖ * ‖z - 1 / 10‖ := norm_mul _ _
          _ ≤ (1 + ‖z‖) ^ (2 : ℕ) := by
            rw [sq]
            exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ ≤ (Real.exp (1 + ‖z‖)) ^ (2 : ℕ) := pow_le_pow_left₀ (by positivity) hexp 2
          _ = Real.exp (2 * (1 + ‖z‖)) := by rw [← Real.exp_natCast_mul]; simp
          _ ≤ Real.exp (2 * (1 + ‖z‖) ^ (1 + ε)) := Real.exp_le_exp.mpr (by linarith)
      g_one_sub := fun s => by dsimp [f]; ring
      g_zeros_strip := fun ρ hρ => by
        rcases mul_eq_zero.mp hρ with h1 | h2
        · have h := sub_eq_zero.mp h1; rw [h]; norm_num
        · have h := sub_eq_zero.mp h2; rw [h]; norm_num }
  have hmem9 : ((9 / 10 : ℝ) : ℂ) ∈ starkZeroRegion 3 := by
    refine ⟨?_, ?_⟩
    · have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hexp2 : (3 : ℝ) < Real.exp 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith
      have hlog3_lt : Real.log 3 < 2 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp2
      have hlt : 1 / 10 < (4 * Real.log 3)⁻¹ := by
        rw [lt_inv_comm₀ (by norm_num) (mul_pos (by norm_num) (zero_lt_one.trans hlog3))]
        linarith
      have hre9 : 1 - ((9 / 10 : ℝ) : ℂ).re ≤ (4 * Real.log 3)⁻¹ := by
        rw [Complex.ofReal_re]
        linarith
      exact hre9
    · simp only [Complex.ofReal_im, abs_zero]
      positivity
  have hzero9 : D.f ((9 / 10 : ℝ) : ℂ) = 0 := by dsimp [D, f]; norm_num
  have hnot1 : ¬ ((1 / 10 : ℝ) : ℂ) ∈ starkZeroRegion 3 := fun h => by
    have := h.1
    simp only [Complex.ofReal_re] at this
    linarith
  have huniq : {s ∈ starkZeroRegion 3 | D.f s = 0}.Subsingleton := fun s₁ hs₁ s₂ hs₂ => by
    have h1 : s₁ = 9 / 10 := (mul_eq_zero.mp hs₁.2).elim sub_eq_zero.mp
      fun hb => False.elim (hnot1 (by simpa [sub_eq_zero.mp hb] using hs₁.1))
    have h2 : s₂ = 9 / 10 := (mul_eq_zero.mp hs₂.2).elim sub_eq_zero.mp
      fun hb => False.elim (hnot1 (by simpa [sub_eq_zero.mp hb] using hs₂.1))
    exact h1.trans h2.symm
  have hsimp : ∀ s ∈ starkZeroRegion 3, D.f s = 0 → deriv D.f s ≠ 0 := fun s hs hfs => by
    have hmem9C : (9 / 10 : ℂ) ∈ starkZeroRegion 3 := by simpa using hmem9
    have hzero9C : D.f (9 / 10 : ℂ) = 0 := by simpa using hzero9
    have hs9 : s = 9 / 10 := huniq ⟨hs, hfs⟩ ⟨hmem9C, hzero9C⟩
    subst hs9
    have hf_eq : f = (fun x : ℂ => x - 9 / 10) * (fun x : ℂ => x - 1 / 10) := rfl
    have hd : HasDerivAt ((fun x : ℂ => x - 9 / 10) * (fun x : ℂ => x - 1 / 10))
        (1 * (9 / 10 - 1 / 10) + (9 / 10 - 9 / 10) * 1) (9 / 10 : ℂ) :=
      ((hasDerivAt_id (9 / 10 : ℂ)).sub_const (9 / 10 : ℂ)).mul
        ((hasDerivAt_id (9 / 10 : ℂ)).sub_const (1 / 10 : ℂ))
    change deriv f (9 / 10 : ℂ) ≠ 0
    rw [hf_eq, hd.deriv]
    norm_num
  have hlogDeriv : ∀ σ : ℝ, 1 < σ → σ ≤ 5 / 4 →
      (logDeriv D.f (σ : ℂ)).re ≤ 1 / σ + 1 / (σ - 1) + 0 * Real.log 1 := fun σ hσ1 _ => by
    rw [Real.log_one, mul_zero, add_zero]
    have h1 : (σ : ℂ) - 9 / 10 ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    have h2 : (σ : ℂ) - 1 / 10 ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    have hld : logDeriv f (σ : ℂ) = 1 / ((σ : ℂ) - 9 / 10) + 1 / ((σ : ℂ) - 1 / 10) := by
      rw [logDeriv_fun_mul (f := fun x : ℂ => x - 9 / 10) (g := fun x : ℂ => x - 1 / 10) (σ : ℂ)
        h1 h2 ((differentiableAt_id (𝕜 := ℂ)).sub_const (9 / 10 : ℂ))
        ((differentiableAt_id (𝕜 := ℂ)).sub_const (1 / 10 : ℂ))]
      simp [logDeriv_apply]
    change (logDeriv f (σ : ℂ)).re ≤ 1 / σ + 1 / (σ - 1)
    rw [hld, Complex.add_re,
      show (1 / ((σ : ℂ) - 9 / 10)).re = 1 / (σ - 9 / 10) by
        rw [show 1 / ((σ : ℂ) - 9 / 10) = ((1 / (σ - 9 / 10) : ℝ) : ℂ) by push_cast; rfl,
          Complex.ofReal_re],
      show (1 / ((σ : ℂ) - 1 / 10)).re = 1 / (σ - 1 / 10) by
        rw [show 1 / ((σ : ℂ) - 1 / 10) = ((1 / (σ - 1 / 10) : ℝ) : ℂ) by push_cast; rfl,
          Complex.ofReal_re]]
    have hdif1 : 1 / (σ - 1 / 10) - 1 / σ = (1 / 10) / (σ * (σ - 1 / 10)) := by
      rw [div_sub_div _ _ (by linarith) (by linarith)]
      ring
    have hdif2 : 1 / (σ - 1) - 1 / (σ - 9 / 10) = (1 / 10) / ((σ - 1) * (σ - 9 / 10)) := by
      rw [div_sub_div _ _ (by linarith) (by linarith)]
      ring
    have hcomp : 1 / (σ - 1 / 10) - 1 / σ ≤ 1 / (σ - 1) - 1 / (σ - 9 / 10) := by
      rw [hdif1, hdif2]
      exact div_le_div_of_nonneg_left (by norm_num) (mul_pos (by linarith) (by linarith))
        (by nlinarith)
    linarith
  have hL2 := stark_lemma_two D (c₁ := 0) (c₂ := 1) (d := 3) le_rfl zero_lt_one le_rfl
    (by norm_num) (by dsimp [D]; norm_num; exact zero_le_one.trans hlog3.le)
    hlogDeriv huniq hsimp
  have hE : starkZeroFactor D.f 3 = (1 - (9 / 10 : ℝ)) / (1 + (4 * Real.log 3)⁻¹ - (9 / 10 : ℝ)) :=
    starkZeroFactor_eq_of_zero huniq hmem9 hzero9
  rwa [hE] at hL2

end Cslib.NumberTheory.StarkSiegelZero
