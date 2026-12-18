/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Fourier.BabenkoBeckner
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Białynicki-Birula–Mycielski Entropic Uncertainty Inequality

This module formalizes the 1D and `n`-dimensional continuous entropic uncertainty inequalities of
Białynicki-Birula and Mycielski ([BBM1975], eq. `(1)` and p. 130; see also
[BialynickiBirulaRudnicki2010], §§1.5, 2.1), derived by differentiating the sharp Babenko–Beckner
Hausdorff–Young inequality (`eLpNorm_fourier_le_beckner` / `eLpNorm_becknerFourierNDCLM_le`) at
`p = 2⁻` via dominated convergence.

Under Mathlib's unitary Fourier normalization `𝓕 f ξ = ∫ x, 𝐞 (-⟪x, ξ⟫) • f x` (versus the
`(2π)^{-n/2} ∫ exp (-i k·r) Ψ(r)` convention in [BBM1975]), the sharp uncertainty lower bound is
`n * Real.log (Real.exp 1 / 2)` instead of `n * (1 + Real.log Real.pi)`.

## Main definitions

* `Cslib.ForMathlib.Analysis.Fourier.diffEntropy`: differential (continuous Shannon) entropy
  `∫ x, Real.negMulLog (ρ x) ∂μ` in nats.

## Main results

* `Cslib.ForMathlib.Analysis.Fourier.hasDerivAt_becknerConst_two` and
  `hasDerivAt_becknerConst_pow_two`: derivative of the sharp Babenko–Beckner constant at `p = 2`.
* `Cslib.ForMathlib.Analysis.Fourier.hasDerivWithinAt_integral_norm_rpow_two_left`,
  `hasDerivWithinAt_integral_norm_rpow_two_right`, `hasDerivWithinAt_eLpNorm_toReal_two_left`, and
  `hasDerivWithinAt_eLpNorm_conj_toReal_two_left`: rigorous one-sided derivatives of `∫ ‖f‖^p` and
  `‖f‖_p` at `p = 2` under `L² ∩ L^{p₀}` / `L² ∩ L^{q₀}` and entropy integrability hypotheses.
* `Cslib.ForMathlib.Analysis.Fourier.diffEntropy_add_fourier_ge_of_memLp` and
  `diffEntropy_add_fourier_ge_of_memLp_fourier`: `n`-D Białynicki-Birula–Mycielski inequality on
  any finite-dimensional real inner product space `V` for `L²` functions belonging (either in
  position or in momentum/frequency) to `L^{p₀}` for some `1 < p₀ < 2`.
* `Cslib.ForMathlib.Analysis.Fourier.diffEntropy_add_fourier_euclidean_ge_of_memLp` and
  `diffEntropy_add_fourier_real_ge_of_memLp`: `EuclideanSpace ℝ (Fin n)` and 1D `ℝ`
  specializations.
* `Cslib.ForMathlib.Analysis.Fourier.diffEntropy_add_fourierIntegral_ge` and
  `diffEntropy_add_fourier_schwartz_ge`: specializations for `L¹ ∩ L²` Fourier integrals and
  Schwartz functions.
* `Cslib.ForMathlib.Analysis.Fourier.memLp_of_hasCompactSupport` and
  `exists_memLp_of_integrable_norm_rpow_mul_norm_sq`: `L^{p₀}` (`1 < p₀ < 2`) helpers from
  compact support or radial power moments.

## References

* Iwo Białynicki-Birula and Jerzy Mycielski, *Uncertainty Relations for Information Entropy in
  Wave Mechanics*, Comm. Math. Phys. 44, pp. 129–132, 1975 (`[BBM1975]`).
* Iwo Białynicki-Birula and Łukasz Rudnicki, *Entropic Uncertainty Relations in Quantum Physics*,
  arXiv:1001.4668v2, 2011 (`[BialynickiBirulaRudnicki2010]`).
-/

open MeasureTheory Filter Complex
open scoped Topology FourierTransform NNReal ENNReal SchwartzMap

namespace Cslib.ForMathlib.Analysis.Fourier

public section

section DifferentialEntropy

/-- Differential (continuous Shannon) entropy `h(ρ) = -∫ ρ(x) log ρ(x) dμ(x)` in nats,
defined via Mathlib's `Real.negMulLog`. -/
@[expose] noncomputable def diffEntropy {V : Type*} [MeasurableSpace V]
    (μ : Measure V := by volume_tac) (ρ : V → ℝ) : ℝ :=
  ∫ x, Real.negMulLog (ρ x) ∂μ

/-- Almost everywhere equal densities have the same differential entropy. -/
theorem diffEntropy_congr_ae {V : Type*} [MeasurableSpace V] {μ : Measure V} {ρ₁ ρ₂ : V → ℝ}
    (h : ρ₁ =ᵐ[μ] ρ₂) : diffEntropy μ ρ₁ = diffEntropy μ ρ₂ :=
  integral_congr_ae (h.mono fun _ hx => by simp only [hx])

/-- Differential entropy is invariant under measure-preserving measurable embeddings. -/
theorem diffEntropy_comp_measurePreserving {V W : Type*} [MeasurableSpace V] [MeasurableSpace W]
    {μ : Measure V} {ν : Measure W} {φ : V → W} (hφ : MeasurePreserving φ μ ν)
    (hφ_emb : MeasurableEmbedding φ) (ρ : W → ℝ) :
    diffEntropy μ (ρ ∘ φ) = diffEntropy ν ρ :=
  hφ.integral_comp hφ_emb (fun y => Real.negMulLog (ρ y))

/-- Scaling law for differential entropy: `h(c * ρ) = c * h(ρ) + negMulLog c * ∫ ρ`. -/
theorem diffEntropy_const_mul {V : Type*} [MeasurableSpace V] {μ : Measure V} {ρ : V → ℝ}
    (hρ : Integrable ρ μ) (h_ent : Integrable (fun x => Real.negMulLog (ρ x)) μ) (c : ℝ) :
    diffEntropy μ (fun x => c * ρ x) =
      c * diffEntropy μ ρ + Real.negMulLog c * ∫ x, ρ x ∂μ := by
  have h_eq : (fun x => Real.negMulLog (c * ρ x)) =
      fun x => c * Real.negMulLog (ρ x) + Real.negMulLog c * ρ x := by
    ext x
    rw [Real.negMulLog_mul, add_comm, mul_comm (ρ x)]
  rw [diffEntropy, h_eq, integral_add (h_ent.const_mul c) (hρ.const_mul (Real.negMulLog c)),
    integral_const_mul, integral_const_mul]
  rfl

end DifferentialEntropy

section BecknerConstDeriv

private lemma becknerConst_eq_exp_of_one_lt {p : ℝ} (hp1 : 1 < p) :
    becknerConst p =
      Real.exp (((2 - p) * Real.log p + (p - 1) * Real.log (p - 1)) / (2 * p)) := by
  have hp0 : 0 < p := by linarith
  have hp_sub : 0 < p - 1 := by linarith
  set q : ℝ := p / (p - 1)
  have hq0 : 0 < q := div_pos hp0 hp_sub
  have hpq : Real.HolderConjugate p q := (Real.holderConjugate_iff_eq_conjExponent hp1).2 rfl
  rw [becknerConst_eq hpq, Real.rpow_def_of_pos hp0, Real.rpow_def_of_pos hq0, ← Real.exp_sub,
    Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  congr 1
  have hlog_q : Real.log q = Real.log p - Real.log (p - 1) := Real.log_div hp0.ne' hp_sub.ne'
  rw [hlog_q]
  dsimp only [q]
  field_simp [hp0.ne', hp_sub.ne']
  ring

/-- Derivative of the 1D Babenko–Beckner constant `becknerConst` at `p = 2`:
`(d/dp)|_{p=2} becknerConst p = Real.log (Real.exp 1 / 2) / 4`. -/
theorem hasDerivAt_becknerConst_two :
    HasDerivAt becknerConst (Real.log (Real.exp 1 / 2) / 4) 2 := by
  let g : ℝ → ℝ := fun p => (2 - p) * Real.log p + (p - 1) * Real.log (p - 1)
  have hg_deriv : HasDerivAt g (1 - Real.log 2) 2 := by
    have h1 : HasDerivAt (fun p : ℝ => (2 - p) * Real.log p)
        ((-1) * Real.log 2 + (2 - 2) * (2 : ℝ)⁻¹) 2 := by
      simpa using ((hasDerivAt_id (2 : ℝ)).const_sub (2 : ℝ)).fun_mul
        (Real.hasDerivAt_log (by norm_num))
    have h2 : HasDerivAt (fun p : ℝ => (p - 1) * Real.log (p - 1))
        (1 * Real.log (2 - 1) + (2 - 1) * (((2 - 1 : ℝ)⁻¹) * 1)) 2 := by
      refine ((hasDerivAt_id (2 : ℝ)).sub_const (1 : ℝ)).fun_mul ?_
      exact (Real.hasDerivAt_log (by norm_num : (2 - 1 : ℝ) ≠ 0)).comp (2 : ℝ)
        ((hasDerivAt_id (2 : ℝ)).sub_const (1 : ℝ))
    convert h1.fun_add h2 using 1
    norm_num
    ring
  have hdiv : HasDerivAt (fun p : ℝ => g p / (2 * p))
      (((1 - Real.log 2) * (2 * 2) - g 2 * 2) / (2 * 2) ^ 2) 2 := by
    have hden : HasDerivAt (fun p : ℝ => 2 * p) 2 2 := by
      simpa using (hasDerivAt_id (2 : ℝ)).const_mul 2
    exact hg_deriv.fun_div hden (by norm_num)
  have hg2 : g 2 = 0 := by simp only [g]; norm_num
  have hexp : HasDerivAt (fun p : ℝ => Real.exp (g p / (2 * p)))
      (Real.log (Real.exp 1 / 2) / 4) 2 := by
    have hval : Real.exp (g 2 / (2 * 2)) = 1 := by simp [hg2]
    have hd : Real.exp (g 2 / (2 * 2)) *
        (((1 - Real.log 2) * (2 * 2) - g 2 * 2) / (2 * 2) ^ 2) =
        Real.log (Real.exp 1 / 2) / 4 := by
      rw [hval, hg2, Real.log_div (Real.exp_pos 1).ne' (by norm_num), Real.log_exp]
      ring
    exact hd ▸ hdiv.exp
  refine hexp.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2)] with p hp
  exact becknerConst_eq_exp_of_one_lt hp

/-- Derivative of `p ↦ (becknerConst p) ^ n` at `p = 2`:
`(d/dp)|_{p=2} (becknerConst p)^n = n * Real.log (Real.exp 1 / 2) / 4`. -/
theorem hasDerivAt_becknerConst_pow_two (n : ℕ) :
    HasDerivAt (fun p : ℝ => becknerConst p ^ n)
      ((n : ℝ) * Real.log (Real.exp 1 / 2) / 4) 2 := by
  convert hasDerivAt_becknerConst_two.pow n using 1
  rw [becknerConst_two, one_pow, mul_one]
  ring

end BecknerConstDeriv

section NormRpowDerivative

private lemma memLp_of_memLp_le_of_le {V F : Type*} [MeasurableSpace V] {μ : Measure V}
    [NormedAddCommGroup F] {f : V → F} {a b p : ℝ} (ha : 0 < a) (hap : a ≤ p) (hpb : p ≤ b)
    (hfa : MemLp f (ENNReal.ofReal a) μ) (hfb : MemLp f (ENNReal.ofReal b) μ) :
    MemLp f (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := lt_of_lt_of_le ha hap
  have hb0 : 0 < b := lt_of_lt_of_le hp0 hpb
  have ha_int : Integrable (fun x => ‖f x‖ ^ a) μ := by
    simpa [ENNReal.toReal_ofReal ha.le] using
      hfa.integrable_norm_rpow (ENNReal.ofReal_pos.2 ha).ne' ENNReal.ofReal_ne_top
  have hb_int : Integrable (fun x => ‖f x‖ ^ b) μ := by
    simpa [ENNReal.toReal_ofReal hb0.le] using
      hfb.integrable_norm_rpow (ENNReal.ofReal_pos.2 hb0).ne' ENNReal.ofReal_ne_top
  have hp_int : Integrable (fun x => ‖f x‖ ^ p) μ := by
    refine (ha_int.add hb_int).mono'
      ((Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable hfa.aestronglyMeasurable.norm)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    rcases le_or_gt ‖f x‖ 1 with hx | hx
    · exact le_add_of_le_of_nonneg
        (Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hx ha.le hap)
        (Real.rpow_nonneg (norm_nonneg _) _)
    · exact le_add_of_nonneg_of_le (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_le_rpow_of_exponent_le hx.le hpb)
  rw [← integrable_norm_rpow_iff hfa.aestronglyMeasurable (ENNReal.ofReal_pos.2 hp0).ne'
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le]
  exact hp_int

private lemma rpow_sub_sq_lower {r p : ℝ} (hr : 0 < r) :
    (p - 2) * (-(1 / 2) * Real.negMulLog (r ^ 2)) ≤ r ^ p - r ^ 2 := by
  have h1 := Real.add_one_le_exp ((p - 2) * Real.log r)
  have hexp : Real.exp ((p - 2) * Real.log r) = r ^ p / r ^ 2 := by
    rw [mul_comm, ← Real.rpow_def_of_pos hr, Real.rpow_sub hr, Real.rpow_two]
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hmul := mul_le_mul_of_nonneg_right (h1.trans_eq hexp) hr2.le
  rw [div_mul_cancel₀ _ hr2.ne'] at hmul
  have hlog : -(1 / 2) * Real.negMulLog (r ^ 2) = r ^ 2 * Real.log r := by
    rw [Real.negMulLog, Real.log_pow]
    push_cast
    ring
  rw [hlog]
  linarith

private lemma rpow_sub_sq_upper_secant {r c p : ℝ} (hr_pos : 0 < r) (hc2 : c ≠ 2)
    (hθ0 : 0 ≤ (p - 2) / (c - 2)) (hθ1 : (p - 2) / (c - 2) ≤ 1) :
    r ^ p - r ^ 2 ≤ (p - 2) / (c - 2) * (r ^ c + r ^ 2) := by
  set θ : ℝ := (p - 2) / (c - 2)
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.2 hθ1
  have h_amgm := Real.geom_mean_le_arith_mean2_weighted h1θ hθ0
    (Real.rpow_nonneg hr_pos.le 2) (Real.rpow_nonneg hr_pos.le c) (sub_add_cancel 1 θ)
  have hp_eq : (1 - θ) * 2 + θ * c = p := by
    dsimp only [θ]
    field_simp [sub_ne_zero.2 hc2]
    ring
  have hr_eq : (r ^ (2 : ℝ)) ^ (1 - θ) * (r ^ c) ^ θ = r ^ p := by
    rw [← Real.rpow_mul hr_pos.le, ← Real.rpow_mul hr_pos.le, ← Real.rpow_add hr_pos,
      show (2 : ℝ) * (1 - θ) + c * θ = p by linarith]
  rw [hr_eq, Real.rpow_two] at h_amgm
  have hle : r ^ c - r ^ 2 ≤ r ^ c + r ^ 2 := by linarith [sq_nonneg r]
  calc r ^ p - r ^ 2
    _ ≤ (1 - θ) * r ^ 2 + θ * r ^ c - r ^ 2 := sub_le_sub_right h_amgm _
    _ = θ * (r ^ c - r ^ 2) := by ring
    _ ≤ θ * (r ^ c + r ^ 2) := mul_le_mul_of_nonneg_left hle hθ0

private lemma abs_rpow_sub_sq_div_le_of_bounds {r c p : ℝ} (hr : 0 < r) (hc2 : c ≠ 2)
    (hp2 : p ≠ 2) (h_low : (p - 2) * (-(1 / 2) * Real.negMulLog (r ^ 2)) ≤ r ^ p - r ^ 2)
    (h_up : r ^ p - r ^ 2 ≤ (p - 2) / (c - 2) * (r ^ c + r ^ 2))
    (h_left : c < 2 → c ≤ p ∧ p < 2) (h_right : 2 < c → 2 < p ∧ p ≤ c) :
    |(r ^ p - r ^ 2) / (p - 2)| ≤
      (r ^ c + r ^ 2) / |c - 2| + (1 / 2) * |Real.negMulLog (r ^ 2)| := by
  have h1 : 0 ≤ (1 / 2) * |Real.negMulLog (r ^ 2)| := by positivity
  have h2 : 0 ≤ (r ^ c + r ^ 2) / |c - 2| := by positivity
  have hneg : -(1 / 2) * Real.negMulLog (r ^ 2) ≤ (1 / 2) * |Real.negMulLog (r ^ 2)| := by
    linarith [neg_le_abs (Real.negMulLog (r ^ 2))]
  have hpos : -(1 / 2) * |Real.negMulLog (r ^ 2)| ≤ -(1 / 2) * Real.negMulLog (r ^ 2) := by
    linarith [le_abs_self (Real.negMulLog (r ^ 2))]
  rw [abs_le]
  rcases hc2.lt_or_gt with hc_lt | hc_gt
  · have hpm : p - 2 < 0 := sub_neg.2 (h_left hc_lt).2
    have hup' : (r ^ p - r ^ 2) / (p - 2) ≤ -(1 / 2) * Real.negMulLog (r ^ 2) :=
      (div_le_iff_of_neg hpm).2 (by linarith)
    have hlo' : -((r ^ c + r ^ 2) / |c - 2|) ≤ (r ^ p - r ^ 2) / (p - 2) := by
      rw [abs_of_neg (sub_neg.2 hc_lt), le_div_iff_of_neg hpm]
      calc r ^ p - r ^ 2 ≤ (p - 2) / (c - 2) * (r ^ c + r ^ 2) := h_up
        _ = -((r ^ c + r ^ 2) / -(c - 2)) * (p - 2) := by field_simp [sub_ne_zero.2 hc2]
    exact ⟨by linarith, by linarith⟩
  · have hpm : 0 < p - 2 := sub_pos.2 (h_right hc_gt).1
    have hlo' : -(1 / 2) * Real.negMulLog (r ^ 2) ≤ (r ^ p - r ^ 2) / (p - 2) :=
      (le_div_iff₀ hpm).2 (by linarith)
    have hup' : (r ^ p - r ^ 2) / (p - 2) ≤ (r ^ c + r ^ 2) / |c - 2| := by
      rw [abs_of_pos (sub_pos.2 hc_gt), div_le_iff₀ hpm]
      calc r ^ p - r ^ 2 ≤ (p - 2) / (c - 2) * (r ^ c + r ^ 2) := h_up
        _ = (r ^ c + r ^ 2) / (c - 2) * (p - 2) := by field_simp [sub_ne_zero.2 hc2]
    exact ⟨by linarith, by linarith⟩

private lemma abs_rpow_sub_sq_div_le {r c p : ℝ} (hr : 0 ≤ r) (hc : 0 < c) (hc2 : c ≠ 2)
    (hp2 : p ≠ 2) (h_left : c < 2 → c ≤ p ∧ p < 2) (h_right : 2 < c → 2 < p ∧ p ≤ c) :
    |(r ^ p - r ^ 2) / (p - 2)| ≤
      (r ^ c + r ^ 2) / |c - 2| + (1 / 2) * |Real.negMulLog (r ^ 2)| := by
  have hp0 : 0 < p := by
    rcases hc2.lt_or_gt with hc_lt | hc_gt
    · exact lt_of_lt_of_le hc (h_left hc_lt).1
    · exact lt_trans (by norm_num) (h_right hc_gt).1
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.zero_rpow hp0.ne',
      sub_zero, zero_div, abs_zero, add_zero, one_div, Real.negMulLog_zero, mul_zero]
    positivity
  have hθ0 : 0 ≤ (p - 2) / (c - 2) := by
    rcases hc2.lt_or_gt with hc_lt | hc_gt
    · exact div_nonneg_of_nonpos (by linarith [(h_left hc_lt).2]) (by linarith)
    · exact div_nonneg (by linarith [(h_right hc_gt).1]) (by linarith)
  have hθ1 : (p - 2) / (c - 2) ≤ 1 := by
    rcases hc2.lt_or_gt with hc_lt | hc_gt
    · rw [div_le_one_of_neg (by linarith)]; linarith [(h_left hc_lt).1]
    · rw [div_le_one (by linarith)]; linarith [(h_right hc_gt).2]
  exact abs_rpow_sub_sq_div_le_of_bounds hr_pos hc2 hp2 (rpow_sub_sq_lower hr_pos)
    (rpow_sub_sq_upper_secant hr_pos hc2 hθ0 hθ1) h_left h_right

private lemma tendsto_rpow_sub_sq_div_two {r : ℝ} (hr : 0 ≤ r) {s I : Set ℝ}
    (hs2 : (2 : ℝ) ∉ s) (hI_mem : I ∈ 𝓝[s] 2) (hI_pos : ∀ p ∈ I, 0 < p) :
    Tendsto (fun p : ℝ => (p - 2)⁻¹ * (r ^ p - r ^ (2 : ℝ)))
      (𝓝[s] 2) (𝓝 (-(1 / 2) * Real.negMulLog (r ^ 2))) := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.negMulLog_zero,
      mul_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hI_mem] with p hp
    rw [Real.zero_rpow (hI_pos p hp).ne', Real.rpow_two]
    simp
  · have h_deriv : HasDerivAt (fun p : ℝ => r ^ p) (Real.log r * 1 * r ^ (2 : ℝ)) 2 :=
      (hasDerivAt_id (2 : ℝ)).const_rpow hr_pos
    have hval : Real.log r * 1 * r ^ (2 : ℝ) = -(1 / 2) * Real.negMulLog (r ^ 2) := by
      rw [Real.negMulLog, Real.rpow_two, Real.log_pow]
      push_cast
      ring
    have hd : HasDerivAt (fun p : ℝ => r ^ p) (-(1 / 2) * Real.negMulLog (r ^ 2)) 2 :=
      hval ▸ h_deriv
    have h_mono : 𝓝[s] (2 : ℝ) ≤ 𝓝[≠] 2 :=
      nhdsWithin_mono 2 fun _ hy h => hs2 (h ▸ hy)
    refine ((hasDerivAt_iff_tendsto_slope.1 hd).mono_left h_mono).congr' ?_
    filter_upwards [hI_mem] with p _
    simp [slope_def_field, div_eq_inv_mul]

private lemma memLp_of_mem_interval {V F : Type*} [MeasurableSpace V] {μ : Measure V}
    [NormedAddCommGroup F] {f : V → F} {c p : ℝ} (hc : 0 < c) (hf₂ : MemLp f 2 μ)
    (hfc : MemLp f (ENNReal.ofReal c) μ)
    (hp : p ∈ (if c < 2 then Set.Ico c 2 else Set.Ioc 2 c)) :
    MemLp f (ENNReal.ofReal p) μ := by
  split_ifs at hp with h
  · exact memLp_of_memLp_le_of_le hc hp.1 hp.2.le hfc
      (by simpa only [ENNReal.ofReal_ofNat] using hf₂)
  · exact memLp_of_memLp_le_of_le (by norm_num) hp.1.le hp.2
      (by simpa only [ENNReal.ofReal_ofNat] using hf₂) hfc

private lemma hasDerivWithinAt_integral_norm_rpow_two_aux {V F : Type*} [MeasurableSpace V]
    {μ : Measure V} [NormedAddCommGroup F] {f : V → F} {c : ℝ} (hc : 0 < c) (hc2 : c ≠ 2)
    (hf₂ : MemLp f 2 μ) (hfc : MemLp f (ENNReal.ofReal c) μ)
    (hf_ent : Integrable (fun x => Real.negMulLog (‖f x‖ ^ 2)) μ) :
    HasDerivWithinAt (fun p : ℝ => ∫ x, ‖f x‖ ^ p ∂μ)
      (-(1 / 2) * diffEntropy μ (fun x => ‖f x‖ ^ 2))
      (if c < 2 then Set.Iio 2 else Set.Ioi 2) 2 := by
  let s : Set ℝ := if c < 2 then Set.Iio 2 else Set.Ioi 2
  have hs2 : (2 : ℝ) ∉ s := by dsimp only [s]; split_ifs <;> simp
  rw [hasDerivWithinAt_iff_tendsto_slope' hs2]
  let I : Set ℝ := if c < 2 then Set.Ico c 2 else Set.Ioc 2 c
  have hI_mem : I ∈ 𝓝[s] 2 := by
    dsimp only [I, s]
    split_ifs with h
    · exact Ico_mem_nhdsLT h
    · exact Ioc_mem_nhdsGT (lt_of_le_of_ne (not_lt.1 h) hc2.symm)
  have hf2_int : Integrable (fun x => ‖f x‖ ^ (2 : ℝ)) μ := by
    simpa only [ENNReal.toReal_ofNat] using
      hf₂.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have h_slope_eq : ∀ᶠ p in 𝓝[s] 2,
      slope (fun p : ℝ => ∫ x, ‖f x‖ ^ p ∂μ) 2 p =
        ∫ x, (p - 2)⁻¹ * (‖f x‖ ^ p - ‖f x‖ ^ (2 : ℝ)) ∂μ := by
    filter_upwards [hI_mem] with p hp
    have hp0 : 0 < p := by
      dsimp only [I] at hp; split_ifs at hp with h <;> linarith [hp.1]
    have hfp_int : Integrable (fun x => ‖f x‖ ^ p) μ := by
      simpa only [ENNReal.toReal_ofReal hp0.le] using
        (memLp_of_mem_interval hc hf₂ hfc hp).integrable_norm_rpow
          (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
    rw [slope_def_field, div_eq_inv_mul, ← integral_sub hfp_int hf2_int, ← integral_const_mul]
  have h_bound_int : Integrable (fun x =>
      (‖f x‖ ^ c + ‖f x‖ ^ (2 : ℝ)) / |c - 2| + (1 / 2) * |Real.negMulLog (‖f x‖ ^ 2)|) μ := by
    have hfc_int : Integrable (fun x => ‖f x‖ ^ c) μ := by
      simpa only [ENNReal.toReal_ofReal hc.le] using
        hfc.integrable_norm_rpow (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top
    exact ((hfc_int.add hf2_int).div_const _).add (hf_ent.norm.const_mul _)
  have h_tendsto : Tendsto (fun p : ℝ => ∫ x, (p - 2)⁻¹ * (‖f x‖ ^ p - ‖f x‖ ^ (2 : ℝ)) ∂μ)
      (𝓝[s] 2) (𝓝 (∫ x, -(1 / 2) * Real.negMulLog (‖f x‖ ^ 2) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ h_bound_int
      (Eventually.of_forall fun x => tendsto_rpow_sub_sq_div_two (norm_nonneg _) hs2 hI_mem
        fun p hp => by dsimp only [I] at hp; split_ifs at hp with h <;> linarith [hp.1])
    · filter_upwards [hI_mem] with p hp
      have hp0 : 0 ≤ p := by dsimp only [I] at hp; split_ifs at hp <;> linarith [hp.1]
      exact (((Real.continuous_rpow_const hp0).comp_aestronglyMeasurable
        hf₂.aestronglyMeasurable.norm).sub (hf₂.aestronglyMeasurable.norm.pow 2 |>.congr
          (Eventually.of_forall fun x => (Real.rpow_two ‖f x‖).symm))).const_mul _
    · filter_upwards [hI_mem] with p hp
      refine Eventually.of_forall fun x => ?_
      have hp2 : p ≠ 2 := by dsimp only [I] at hp; split_ifs at hp <;> linarith [hp.1, hp.2]
      rw [Real.norm_eq_abs, ← div_eq_inv_mul, Real.rpow_two]
      refine abs_rpow_sub_sq_div_le (norm_nonneg _) hc hc2 hp2
        (fun h => by dsimp only [I] at hp; rw [ite_eq_left h] at hp; exact hp)
        (fun h => by dsimp only [I] at hp; rw [ite_eq_right (not_lt.2 h.le)] at hp; exact hp)
  rw [diffEntropy, ← integral_const_mul]
  exact h_tendsto.congr' (h_slope_eq.mono fun _ hp => hp.symm)

/-- Left derivative at `p = 2` of `p ↦ ∫ x, ‖f x‖ ^ p ∂μ` along `Set.Iio 2`. -/
theorem hasDerivWithinAt_integral_norm_rpow_two_left {V F : Type*} [MeasurableSpace V]
    {μ : Measure V} [NormedAddCommGroup F] {f : V → F} {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₀2 : p₀ < 2)
    (hf₂ : MemLp f 2 μ) (hfp₀ : MemLp f (ENNReal.ofReal p₀) μ)
    (hf_ent : Integrable (fun x => Real.negMulLog (‖f x‖ ^ 2)) μ) :
    HasDerivWithinAt (fun p : ℝ => ∫ x, ‖f x‖ ^ p ∂μ)
      (-(1 / 2) * diffEntropy μ (fun x => ‖f x‖ ^ 2)) (Set.Iio 2) 2 := by
  simpa only [ite_eq_left hp₀2] using
    hasDerivWithinAt_integral_norm_rpow_two_aux hp₀ hp₀2.ne hf₂ hfp₀ hf_ent

/-- Right derivative at `q = 2` of `q ↦ ∫ x, ‖g x‖ ^ q ∂μ` along `Set.Ioi 2`. -/
theorem hasDerivWithinAt_integral_norm_rpow_two_right {V F : Type*} [MeasurableSpace V]
    {μ : Measure V} [NormedAddCommGroup F] {g : V → F} {q₀ : ℝ} (hq₀ : 2 < q₀)
    (hg₂ : MemLp g 2 μ) (hgq₀ : MemLp g (ENNReal.ofReal q₀) μ)
    (hg_ent : Integrable (fun ξ => Real.negMulLog (‖g ξ‖ ^ 2)) μ) :
    HasDerivWithinAt (fun q : ℝ => ∫ ξ, ‖g ξ‖ ^ q ∂μ)
      (-(1 / 2) * diffEntropy μ (fun ξ => ‖g ξ‖ ^ 2)) (Set.Ioi 2) 2 := by
  simpa only [ite_eq_right (not_lt.2 hq₀.le)] using
    hasDerivWithinAt_integral_norm_rpow_two_aux (by linarith) hq₀.ne' hg₂ hgq₀ hg_ent

private lemma hasDerivWithinAt_eLpNorm_toReal_two_aux {V F : Type*} [MeasurableSpace V]
    {μ : Measure V} [NormedAddCommGroup F] {f : V → F} {c : ℝ} (hc : 0 < c) (hc2 : c ≠ 2)
    (hf_norm : eLpNorm f 2 μ = 1) (hfc : MemLp f (ENNReal.ofReal c) μ)
    (hf_ent : Integrable (fun x => Real.negMulLog (‖f x‖ ^ 2)) μ) :
    HasDerivWithinAt (fun p : ℝ => (eLpNorm f (ENNReal.ofReal p) μ).toReal)
      (-(1 / 4) * diffEntropy μ (fun x => ‖f x‖ ^ 2))
      (if c < 2 then Set.Iio 2 else Set.Ioi 2) 2 := by
  have hf₂ : MemLp f 2 μ :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (hf_norm ▸ ENNReal.one_lt_top)
  have hI2 : ∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ = 1 := by
    have h2 := hf₂.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
    rw [hf_norm, ENNReal.toReal_ofNat] at h2
    have h2r := congrArg ENNReal.toReal h2
    rw [ENNReal.toReal_one, ENNReal.toReal_ofReal (by positivity)] at h2r
    have h_sq := congrArg (fun t : ℝ => t ^ (2 : ℝ)) h2r.symm
    rw [Real.one_rpow, ← Real.rpow_mul (integral_nonneg fun _ => by positivity)] at h_sq
    norm_num at h_sq
    simpa only [Real.rpow_two] using h_sq
  have hI_deriv := hasDerivWithinAt_integral_norm_rpow_two_aux hc hc2 hf₂ hfc hf_ent
  have hinv_deriv : HasDerivWithinAt (fun p : ℝ => (1 : ℝ) / p) (-(1 / 4))
      (if c < 2 then Set.Iio 2 else Set.Ioi 2) 2 := by
    have h1 : HasDerivAt (fun p : ℝ => (1 : ℝ) / p) (-1 / (2 : ℝ) ^ 2) 2 := by
      simpa only [one_div, neg_div] using hasDerivAt_inv (by norm_num : (2 : ℝ) ≠ 0)
    convert h1.hasDerivWithinAt using 1
    ring
  have hrpow : HasDerivWithinAt (fun p : ℝ => (∫ x, ‖f x‖ ^ p ∂μ) ^ (1 / p))
      (-(1 / 4) * diffEntropy μ (fun x => ‖f x‖ ^ 2))
      (if c < 2 then Set.Iio 2 else Set.Ioi 2) 2 := by
    convert hI_deriv.rpow hinv_deriv (hI2 ▸ zero_lt_one) using 1
    rw [hI2, Real.log_one, mul_zero, add_zero, Real.one_rpow, mul_one]
    ring
  refine hrpow.congr_of_eventuallyEq ?_ ?_
  · let I : Set ℝ := if c < 2 then Set.Ico c 2 else Set.Ioc 2 c
    have hI_mem : I ∈ 𝓝[if c < 2 then Set.Iio 2 else Set.Ioi 2] 2 := by
      dsimp only [I]
      split_ifs with h
      · exact Ico_mem_nhdsLT h
      · exact Ioc_mem_nhdsGT (lt_of_le_of_ne (not_lt.1 h) hc2.symm)
    filter_upwards [hI_mem] with p hp
    have hp0 : 0 < p := by
      dsimp only [I] at hp
      split_ifs at hp with h
      · exact lt_of_lt_of_le hc hp.1
      · exact lt_trans (by norm_num) hp.1
    have hfp : MemLp f (ENNReal.ofReal p) μ := by
      dsimp only [I] at hp
      split_ifs at hp with h
      · exact memLp_of_memLp_le_of_le hc hp.1 hp.2.le hfc
          (by simpa only [ENNReal.ofReal_ofNat] using hf₂)
      · exact memLp_of_memLp_le_of_le (by norm_num) hp.1.le hp.2
          (by simpa only [ENNReal.ofReal_ofNat] using hf₂) hfc
    rw [hfp.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal (Real.rpow_nonneg
        (integral_nonneg fun _ => by positivity) _), one_div]
  · rw [ENNReal.ofReal_ofNat, hf_norm, ENNReal.toReal_one, hI2, Real.one_rpow]

/-- Left derivative at `p = 2` of `p ↦ (eLpNorm f (ENNReal.ofReal p) μ).toReal` along `Set.Iio 2`
for an `L²`-normalized function `f` in `L^{p₀}` (`0 < p₀ < 2`). -/
theorem hasDerivWithinAt_eLpNorm_toReal_two_left {V F : Type*} [MeasurableSpace V]
    {μ : Measure V} [NormedAddCommGroup F] {f : V → F} {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₀2 : p₀ < 2)
    (hf_norm : eLpNorm f 2 μ = 1) (hfp₀ : MemLp f (ENNReal.ofReal p₀) μ)
    (hf_ent : Integrable (fun x => Real.negMulLog (‖f x‖ ^ 2)) μ) :
    HasDerivWithinAt (fun p : ℝ => (eLpNorm f (ENNReal.ofReal p) μ).toReal)
      (-(1 / 4) * diffEntropy μ (fun x => ‖f x‖ ^ 2)) (Set.Iio 2) 2 := by
  simpa only [ite_eq_left hp₀2] using
    hasDerivWithinAt_eLpNorm_toReal_two_aux hp₀ hp₀2.ne hf_norm hfp₀ hf_ent

/-- Left derivative at `p = 2` of the conjugate `L^q` norm `p ↦ ‖g‖_{p / (p - 1)}` along
`Set.Iio 2` for an `L²`-normalized function `g` in `L^{q₀}` (`2 < q₀`). -/
theorem hasDerivWithinAt_eLpNorm_conj_toReal_two_left {V F : Type*} [MeasurableSpace V]
    {μ : Measure V} [NormedAddCommGroup F] {g : V → F} {q₀ : ℝ} (hq₀ : 2 < q₀)
    (hg_norm : eLpNorm g 2 μ = 1) (hgq₀ : MemLp g (ENNReal.ofReal q₀) μ)
    (hg_ent : Integrable (fun ξ => Real.negMulLog (‖g ξ‖ ^ 2)) μ) :
    HasDerivWithinAt (fun p : ℝ => (eLpNorm g (ENNReal.ofReal (p / (p - 1))) μ).toReal)
      ((1 / 4) * diffEntropy μ (fun ξ => ‖g ξ‖ ^ 2)) (Set.Iio 2) 2 := by
  have hg_right : HasDerivWithinAt (fun q : ℝ => (eLpNorm g (ENNReal.ofReal q) μ).toReal)
      (-(1 / 4) * diffEntropy μ (fun ξ => ‖g ξ‖ ^ 2)) (Set.Ioi 2) 2 := by
    simpa only [ite_eq_right (not_lt.2 hq₀.le)] using
      hasDerivWithinAt_eLpNorm_toReal_two_aux (by linarith) hq₀.ne' hg_norm hgq₀ hg_ent
  have hq_deriv : HasDerivAt (fun p : ℝ => p / (p - 1)) (-1) 2 := by
    have hq : HasDerivAt (fun p : ℝ => p / (p - 1))
        ((1 * (2 - 1) - 2 * 1) / (2 - 1) ^ 2) 2 :=
      (hasDerivAt_id (2 : ℝ)).fun_div ((hasDerivAt_id (2 : ℝ)).sub_const (1 : ℝ)) (by norm_num)
    convert hq using 1
    norm_num
  have h2_eq : (2 : ℝ) / (2 - 1) = 2 := by norm_num
  have hg_right' : HasDerivWithinAt (fun q : ℝ => (eLpNorm g (ENNReal.ofReal q) μ).toReal)
      (-(1 / 4) * diffEntropy μ (fun ξ => ‖g ξ‖ ^ 2)) (Set.Ioi 2) (2 / (2 - 1)) := by
    rwa [h2_eq]
  have h_comp : HasDerivWithinAt (fun p : ℝ => (eLpNorm g (ENNReal.ofReal (p / (p - 1))) μ).toReal)
      ((-(1 / 4) * diffEntropy μ (fun ξ => ‖g ξ‖ ^ 2)) * (-1)) (Set.Ioo 1 2) 2 := by
    refine HasDerivWithinAt.comp (2 : ℝ) hg_right'
      (hq_deriv.hasDerivWithinAt.mono (Set.subset_univ _)) ?_
    intro p hp
    rw [Set.mem_Ioi, lt_div_iff₀ (sub_pos.2 hp.1)]
    linarith [hp.2]
  have h_mul : (-(1 / 4) * diffEntropy μ (fun ξ => ‖g ξ‖ ^ 2)) * (-1) =
      (1 / 4) * diffEntropy μ (fun ξ => ‖g ξ‖ ^ 2) := by ring
  rw [h_mul] at h_comp
  exact h_comp.mono_of_mem_nhdsWithin (Ioo_mem_nhdsLT (by norm_num : (1 : ℝ) < 2))

end NormRpowDerivative

section EntropicUncertainty

private lemma abs_negMulLog_sq_le {r : ℝ} (hr : 0 ≤ r) :
    |Real.negMulLog (r ^ 2)| ≤ 2 * r + r ^ 4 := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp
  rcases le_or_gt r 1 with hr1 | hr1
  · have hr2_nn : 0 ≤ r ^ 2 := sq_nonneg r
    have hr2_le : r ^ 2 ≤ 1 := by nlinarith
    rw [abs_of_nonneg (Real.negMulLog_nonneg hr2_nn hr2_le), Real.negMulLog, Real.log_pow]
    push_cast
    have hlog : -Real.log r ≤ r⁻¹ := by
      rw [← Real.log_inv]
      exact (Real.log_le_sub_one_of_pos (inv_pos.2 hr_pos)).trans (by linarith)
    calc -(r ^ 2) * (2 * Real.log r) = 2 * r ^ 2 * (-Real.log r) := by ring
      _ ≤ 2 * r ^ 2 * r⁻¹ := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = 2 * r := by field_simp [hr_pos.ne']
      _ ≤ 2 * r + r ^ 4 := le_add_of_nonneg_right (by positivity)
  · have hr2_gt : 1 < r ^ 2 := by nlinarith
    have hlog_pos : 0 < Real.log (r ^ 2) := Real.log_pos hr2_gt
    have hneg : Real.negMulLog (r ^ 2) ≤ 0 := by
      rw [Real.negMulLog]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg r)) hlog_pos.le
    rw [abs_of_nonpos hneg, Real.negMulLog]
    have hlog : Real.log (r ^ 2) ≤ r ^ 2 :=
      (Real.log_le_sub_one_of_pos (sq_pos_of_pos hr_pos)).trans (by linarith)
    calc -(-r ^ 2 * Real.log (r ^ 2)) = r ^ 2 * Real.log (r ^ 2) := by ring
      _ ≤ r ^ 2 * r ^ 2 := mul_le_mul_of_nonneg_left hlog (sq_nonneg r)
      _ = r ^ 4 := by ring
      _ ≤ 2 * r + r ^ 4 := le_add_of_nonneg_left (by positivity)

private lemma integrable_negMulLog_norm_sq_of_memLp_one_four {V : Type*} [MeasurableSpace V]
    {μ : Measure V} {f : V → ℂ} (hf1 : Integrable f μ) (hf4 : MemLp f 4 μ) :
    Integrable (fun x => Real.negMulLog (‖f x‖ ^ 2)) μ := by
  have hf4_int : Integrable (fun x => ‖f x‖ ^ 4) μ := by
    simpa only [ENNReal.toReal_ofNat, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast] using hf4.integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
  refine ((hf1.norm.const_mul 2).add hf4_int).mono'
    (Real.continuous_negMulLog.comp_aestronglyMeasurable
      (hf1.aestronglyMeasurable.norm.pow 2))
    (Eventually.of_forall fun x => ?_)
  exact abs_negMulLog_sq_le (norm_nonneg _)

/-- A compactly supported function in `L^q` belongs to `L^p` for all `p ≤ q`. -/
theorem memLp_of_hasCompactSupport {V F : Type*} [TopologicalSpace V] [MeasurableSpace V]
    {μ : Measure V} [IsLocallyFiniteMeasure μ] [NormedAddCommGroup F] {f : V → F}
    {p q : ℝ≥0∞} (hf_supp : HasCompactSupport f) (hfq : MemLp f q μ) (hpq : p ≤ q) :
    MemLp f p μ :=
  hfq.mono_exponent_of_measure_support_ne_top (fun _ hx => image_eq_zero_of_notMem_tsupport hx)
    hf_supp.isCompact.measure_lt_top.ne hpq

private lemma integrable_one_add_norm_rpow_mul_sq {V F : Type*} [MeasurableSpace V]
    [NormedAddCommGroup V] [BorelSpace V] [NormedAddCommGroup F] {μ : Measure V} {g : V → F}
    {p : ℝ} (hp : 0 < p) (hg₂ : MemLp g 2 μ)
    (hmom : Integrable (fun x : V => ‖x‖ ^ p * ‖g x‖ ^ 2) μ) :
    Integrable (fun x : V => (1 + ‖x‖) ^ p * ‖g x‖ ^ 2) μ := by
  have hg2_int : Integrable (fun x => ‖g x‖ ^ 2) μ := by
    simpa only [ENNReal.toReal_ofNat, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast] using hg₂.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  refine ((hg2_int.add hmom).const_mul ((2 : ℝ) ^ p)).mono' ?_ (Eventually.of_forall fun x => ?_)
  · exact ((Real.continuous_rpow_const hp.le).comp_aestronglyMeasurable
      (continuous_const.add continuous_norm).aestronglyMeasurable).mul
      (hg₂.aestronglyMeasurable.norm.pow 2)
  · rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _))]
    have h_bd : (1 + ‖x‖) ^ p ≤ (2 : ℝ) ^ p * (1 + ‖x‖ ^ p) := by
      rcases le_or_gt ‖x‖ 1 with hx | hx
      · calc (1 + ‖x‖) ^ p ≤ (2 : ℝ) ^ p :=
              Real.rpow_le_rpow (by positivity) (by linarith) hp.le
          _ ≤ (2 : ℝ) ^ p * (1 + ‖x‖ ^ p) :=
              le_mul_of_one_le_right (by positivity)
                (by linarith [Real.rpow_nonneg (norm_nonneg x) p])
      · calc (1 + ‖x‖) ^ p ≤ (2 * ‖x‖) ^ p :=
              Real.rpow_le_rpow (by positivity) (by linarith) hp.le
          _ = (2 : ℝ) ^ p * ‖x‖ ^ p := Real.mul_rpow (by positivity) (norm_nonneg _)
          _ ≤ (2 : ℝ) ^ p * (1 + ‖x‖ ^ p) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc (1 + ‖x‖) ^ p * ‖g x‖ ^ 2
      _ ≤ (2 : ℝ) ^ p * (1 + ‖x‖ ^ p) * ‖g x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h_bd (sq_nonneg _)
      _ = (2 : ℝ) ^ p * (‖g x‖ ^ 2 + ‖x‖ ^ p * ‖g x‖ ^ 2) := by ring

/-- If `g ∈ L²(V)` has a finite radial power moment `∫ ‖x‖^p ‖g x‖^2 < ∞` for some `p > 0`,
then `g ∈ L^{p₀}(V)` for some `1 < p₀ < 2`. -/
theorem exists_memLp_of_integrable_norm_rpow_mul_norm_sq {V F : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup F]
    {g : V → F} {p : ℝ} (hp : 0 < p) (hg₂ : MemLp g 2 volume)
    (hmom : Integrable (fun x : V => ‖x‖ ^ p * ‖g x‖ ^ 2) volume) :
    ∃ p₀ : ℝ, 1 < p₀ ∧ p₀ < 2 ∧ MemLp g (ENNReal.ofReal p₀) volume := by
  let n : ℕ := Module.finrank ℝ V
  let p₀ : ℝ := 1 + (n + 1 : ℝ) / ((n + 1 : ℝ) + p)
  have hp₀1 : 1 < p₀ := by dsimp only [p₀]; rw [lt_add_iff_pos_right]; positivity
  have hp₀2 : p₀ < 2 := by
    dsimp only [p₀]
    have hdiv : (n + 1 : ℝ) / ((n + 1 : ℝ) + p) < 1 := (div_lt_one (by positivity)).2 (by linarith)
    linarith
  have hp₀0 : 0 < p₀ := by linarith
  refine ⟨p₀, hp₀1, hp₀2, ?_⟩
  have h_wt_int := integrable_one_add_norm_rpow_mul_sq hp hg₂ hmom
  let r : ℝ := 2 * (n + 1 : ℝ) + p
  have hr_dim : (n : ℝ) < r := by dsimp only [r]; linarith
  have h_jap : Integrable (fun x : V => (1 + ‖x‖) ^ (-r)) volume :=
    integrable_one_add_norm hr_dim
  let θ : ℝ := p₀ / 2
  have hθ0 : 0 ≤ θ := by positivity
  have h1θ0 : 0 ≤ 1 - θ := by dsimp only [θ]; linarith
  have hg_p₀_int : Integrable (fun x : V => ‖g x‖ ^ p₀) volume := by
    refine ((h_wt_int.const_mul θ).add (h_jap.const_mul (1 - θ))).mono'
      ((Real.continuous_rpow_const hp₀0.le).comp_aestronglyMeasurable
        hg₂.aestronglyMeasurable.norm) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have h_amgm := Real.geom_mean_le_arith_mean2_weighted hθ0 h1θ0
      (p₁ := (1 + ‖x‖) ^ p * ‖g x‖ ^ 2) (p₂ := (1 + ‖x‖) ^ (-r))
      (mul_nonneg (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖x‖) p) (sq_nonneg _))
      (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖x‖) (-r)) (add_sub_cancel θ 1)
    refine le_trans ?_ h_amgm
    have hw_pos : 0 < 1 + ‖x‖ := by positivity
    have h_exp_w : p * θ + (-r) * (1 - θ) = 0 := by
      dsimp only [r, θ, p₀]
      have hd : (n + 1 : ℝ) + p ≠ 0 := by positivity
      field_simp [hd]
      ring
    have h_prod_w : ((1 + ‖x‖) ^ p) ^ θ * ((1 + ‖x‖) ^ (-r)) ^ (1 - θ) = 1 := by
      rw [← Real.rpow_mul hw_pos.le, ← Real.rpow_mul hw_pos.le, ← Real.rpow_add hw_pos,
        h_exp_w, Real.rpow_zero]
    have h_alg : ((1 + ‖x‖) ^ p) ^ θ * (‖g x‖ ^ 2) ^ θ * ((1 + ‖x‖) ^ (-r)) ^ (1 - θ) =
        (((1 + ‖x‖) ^ p) ^ θ * ((1 + ‖x‖) ^ (-r)) ^ (1 - θ)) * (‖g x‖ ^ 2) ^ θ := by ring
    rw [Real.mul_rpow (Real.rpow_nonneg hw_pos.le _) (sq_nonneg _), h_alg,
      h_prod_w, one_mul, ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]
    have h2θ : (2 : ℝ) * θ = p₀ := by dsimp only [θ]; ring
    rw [h2θ]
  rw [← integrable_norm_rpow_iff hg₂.aestronglyMeasurable (ENNReal.ofReal_pos.2 hp₀0).ne'
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp₀0.le]
  exact hg_p₀_int

private lemma fourier_compMeasurePreserving_neg {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (h : Lp ℂ 2 (volume : Measure V)) :
    𝓕 (MeasureTheory.Lp.compMeasurePreserving ⇑(LinearIsometryEquiv.neg ℝ (E := V))
      (LinearIsometryEquiv.neg ℝ (E := V)).measurePreserving h) = 𝓕⁻ h := by
  let R : V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.neg ℝ
  let L₁ : Lp ℂ 2 (volume : Measure V) → Lp ℂ 2 (volume : Measure V) :=
    fun f => 𝓕 (MeasureTheory.Lp.compMeasurePreserving R R.measurePreserving f)
  let L₂ : Lp ℂ 2 (volume : Measure V) → Lp ℂ 2 (volume : Measure V) := fun f => 𝓕⁻ f
  have hL₁ : Continuous L₁ := by
    refine (Lp.fourierTransformₗᵢ V ℂ).continuous.comp ?_
    exact (Lp.isometry_compMeasurePreserving (E := ℂ) (p := 2) R.measurePreserving).continuous
  have hL₂ : Continuous L₂ := (Lp.fourierTransformₗᵢ V ℂ).symm.continuous
  have h_eq : L₁ = L₂ :=
    (SchwartzMap.denseRange_toLpCLM (p := 2) (E := V) (F := ℂ)
      ENNReal.ofNat_ne_top).equalizer hL₁ hL₂ (funext fun ψ => by
      dsimp only [L₁, L₂, Function.comp_apply]
      have h_toLp : (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure V)) ψ = ψ.toLp 2 volume := rfl
      let ψ' : 𝓢(V, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ R ψ
      have h_cmp : MeasureTheory.Lp.compMeasurePreserving R
          R.measurePreserving (ψ.toLp 2 volume) = ψ'.toLp 2 volume := by
        apply Lp.ext
        have hψ_ae : (ψ.toLp 2 volume : V → ℂ) =ᵐ[volume] ψ :=
          SchwartzMap.coeFn_toLp ψ two_ne_zero volume
        filter_upwards [Lp.coeFn_compMeasurePreserving (ψ.toLp 2 volume) R.measurePreserving,
          SchwartzMap.coeFn_toLp ψ' two_ne_zero volume,
          R.measurePreserving.quasiMeasurePreserving.ae_eq_comp hψ_ae] with x hx1 hx2 hx_neg
        rw [hx1, hx2]
        exact hx_neg
      rw [h_toLp, h_cmp, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourierInv_eq]
      congr 1
      ext ξ
      rw [SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe]
      change 𝓕 (ψ ∘ R) ξ = 𝓕⁻ (ψ : V → ℂ) ξ
      rw [Real.fourier_comp_linearIsometry R ψ ξ, Real.fourierInv_eq_fourier_neg]
      rfl)
  exact congrFun h_eq h

private lemma eLpNorm_eq_one_of_lp_norm_eq_one {V : Type*} [MeasurableSpace V] {μ : Measure V}
    {f : Lp ℂ 2 μ} (hf : ‖f‖ = 1) : eLpNorm (f : V → ℂ) 2 μ = 1 := by
  have h_ne : eLpNorm (f : V → ℂ) 2 μ ≠ ⊤ := (Lp.memLp f).eLpNorm_lt_top.ne
  rw [← ENNReal.ofReal_toReal h_ne, ← Lp.norm_def, hf, ENNReal.ofReal_one]

private lemma fourier_conj_memLp_and_bound {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (f : Lp ℂ 2 (volume : Measure V)) {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hfp : MemLp (f : V → ℂ) (ENNReal.ofReal p) volume) :
    MemLp ((𝓕 f : Lp ℂ 2 volume) : V → ℂ) (ENNReal.ofReal (p / (p - 1))) volume ∧
      (eLpNorm ((𝓕 f : Lp ℂ 2 volume) : V → ℂ) (ENNReal.ofReal (p / (p - 1))) volume).toReal ≤
        becknerConst p ^ Module.finrank ℝ V *
          (eLpNorm (f : V → ℂ) (ENNReal.ofReal p) volume).toReal := by
  set q : ℝ := p / (p - 1)
  have hpq : Real.HolderConjugate p q := (Real.holderConjugate_iff_eq_conjExponent hp1).2 rfl
  have hq1 : 1 < q := by dsimp only [q]; rw [one_lt_div (sub_pos.2 hp1)]; linarith
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp1.le⟩
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hq1.le⟩
  let fp : Lp ℂ (ENNReal.ofReal p) (volume : Measure V) := hfp.toLp (f : V → ℂ)
  have h_ae_in : (fp : V → ℂ) =ᵐ[volume] (f : V → ℂ) := hfp.coeFn_toLp
  have h_ae_out : (becknerFourierNDCLM V hp1 hp2.le hpq fp : V → ℂ) =ᵐ[volume]
      ((𝓕 f : Lp ℂ 2 volume) : V → ℂ) :=
    becknerFourierNDCLM_ae_eq_fourierTransform_of_memLp_two V hp1 hp2.le hpq f fp h_ae_in.symm
  refine ⟨(Lp.memLp (becknerFourierNDCLM V hp1 hp2.le hpq fp)).ae_eq h_ae_out, ?_⟩
  have h_ineq := eLpNorm_becknerFourierNDCLM_le V hp1 hp2.le hpq fp
  rw [eLpNorm_congr_ae h_ae_out, eLpNorm_congr_ae h_ae_in] at h_ineq
  have h_rhs_ne : ENNReal.ofReal (becknerConst p ^ Module.finrank ℝ V) *
      eLpNorm (f : V → ℂ) (ENNReal.ofReal p) volume ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfp.eLpNorm_lt_top.ne
  have h_real := ENNReal.toReal_mono h_rhs_ne h_ineq
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (becknerConst_nonneg p) _)] at h_real
  exact h_real

/-- **Continuous Białynicki-Birula–Mycielski entropic uncertainty inequality** on any
finite-dimensional real inner product space `V` for an `L²`-normalized wave function `f : Lp ℂ 2`
lying in `L^{p₀}(V)` for some `1 < p₀ < 2`, assuming integrable Shannon entropies.

With Mathlib's unitary Fourier transform `𝓕 f`, the lower bound is `n * log (e / 2)` where
`n = Module.finrank ℝ V`. -/
theorem diffEntropy_add_fourier_ge_of_memLp {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {f : Lp ℂ 2 (volume : Measure V)} (hf_norm : ‖f‖ = 1)
    {p₀ : ℝ} (hp₀1 : 1 < p₀) (hp₀2 : p₀ < 2)
    (hfp₀ : MemLp (f : V → ℂ) (ENNReal.ofReal p₀) volume)
    (hf_ent : Integrable (fun x => Real.negMulLog (‖(f : V → ℂ) x‖ ^ 2)) volume)
    (hFf_ent : Integrable (fun ξ => Real.negMulLog (‖((𝓕 f : Lp ℂ 2 volume) : V → ℂ) ξ‖ ^ 2))
      volume) :
    (Module.finrank ℝ V : ℝ) * Real.log (Real.exp 1 / 2) ≤
      diffEntropy volume (fun x => ‖(f : V → ℂ) x‖ ^ 2) +
        diffEntropy volume (fun ξ => ‖((𝓕 f : Lp ℂ 2 volume) : V → ℂ) ξ‖ ^ 2) := by
  let n : ℕ := Module.finrank ℝ V
  let g : V → ℂ := ((𝓕 f : Lp ℂ 2 volume) : V → ℂ)
  have hf_eLp : eLpNorm (f : V → ℂ) 2 volume = 1 := eLpNorm_eq_one_of_lp_norm_eq_one hf_norm
  have hg_norm : ‖(𝓕 f : Lp ℂ 2 volume)‖ = 1 := by rw [Lp.norm_fourier_eq, hf_norm]
  have hg_eLp : eLpNorm g 2 volume = 1 := eLpNorm_eq_one_of_lp_norm_eq_one hg_norm
  have hg_q₀ : MemLp g (ENNReal.ofReal (p₀ / (p₀ - 1))) volume :=
    (fourier_conj_memLp_and_bound f hp₀1 hp₀2 hfp₀).1
  have hq₀2 : 2 < p₀ / (p₀ - 1) := by
    rw [lt_div_iff₀ (sub_pos.2 hp₀1)]; linarith
  let W : ℝ → ℝ := fun p =>
    becknerConst p ^ n * (eLpNorm (f : V → ℂ) (ENNReal.ofReal p) volume).toReal -
      (eLpNorm g (ENNReal.ofReal (p / (p - 1))) volume).toReal
  have hW2 : W 2 = 0 := by
    dsimp only [W]
    rw [becknerConst_two, one_pow, one_mul, show (2 : ℝ) / (2 - 1) = 2 by norm_num,
      ENNReal.ofReal_ofNat, hf_eLp, hg_eLp, ENNReal.toReal_one, sub_self]
  have hW_nonneg : ∀ p ∈ Set.Ioo p₀ 2, 0 ≤ W p := by
    intro p hp
    have hfp : MemLp (f : V → ℂ) (ENNReal.ofReal p) volume :=
      memLp_of_memLp_le_of_le (by linarith) hp.1.le hp.2.le hfp₀
        (by simpa only [ENNReal.ofReal_ofNat] using Lp.memLp f)
    exact sub_nonneg.2 (fourier_conj_memLp_and_bound f (lt_trans hp₀1 hp.1) hp.2 hfp).2
  have hd_f := hasDerivWithinAt_eLpNorm_toReal_two_left (by linarith) hp₀2 hf_eLp hfp₀ hf_ent
  have hd_g := hasDerivWithinAt_eLpNorm_conj_toReal_two_left hq₀2 hg_eLp hg_q₀ hFf_ent
  have hd_k := (hasDerivAt_becknerConst_pow_two n).hasDerivWithinAt (s := Set.Iio 2)
  have hval_k : becknerConst 2 ^ n = 1 := by rw [becknerConst_two, one_pow]
  have hval_f : (eLpNorm (f : V → ℂ) (ENNReal.ofReal 2) volume).toReal = 1 := by
    rw [ENNReal.ofReal_ofNat, hf_eLp, ENNReal.toReal_one]
  have hd_prod : HasDerivWithinAt
      (fun p => becknerConst p ^ n * (eLpNorm (f : V → ℂ) (ENNReal.ofReal p) volume).toReal)
      ((n : ℝ) * Real.log (Real.exp 1 / 2) / 4 -
        (1 / 4) * diffEntropy volume (fun x => ‖(f : V → ℂ) x‖ ^ 2)) (Set.Iio 2) 2 := by
    convert hd_k.mul hd_f using 1
    rw [hval_k, hval_f]
    ring
  have hd_W : HasDerivWithinAt W
      ((n : ℝ) * Real.log (Real.exp 1 / 2) / 4 -
        (1 / 4) * (diffEntropy volume (fun x => ‖(f : V → ℂ) x‖ ^ 2) +
          diffEntropy volume (fun ξ => ‖g ξ‖ ^ 2))) (Set.Iio 2) 2 := by
    convert hd_prod.sub hd_g using 1
    ring
  have h_tendsto := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (2 : ℝ) ∉ Set.Iio 2)).1 hd_W
  have h_nonpos : ∀ᶠ p in 𝓝[Set.Iio 2] 2, slope W 2 p ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsLT hp₀2] with p hp
    rw [slope_def_field, hW2, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos (hW_nonneg p hp) (sub_nonpos.2 hp.2.le)
  have hd_le : (n : ℝ) * Real.log (Real.exp 1 / 2) / 4 -
      (1 / 4) * (diffEntropy volume (fun x => ‖(f : V → ℂ) x‖ ^ 2) +
        diffEntropy volume (fun ξ => ‖g ξ‖ ^ 2)) ≤ 0 :=
    le_of_tendsto h_tendsto h_nonpos
  linarith

private lemma lp_compNeg_compNeg {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (f : Lp ℂ 2 (volume : Measure V)) :
    MeasureTheory.Lp.compMeasurePreserving ⇑(LinearIsometryEquiv.neg ℝ (E := V))
      (LinearIsometryEquiv.neg ℝ (E := V)).measurePreserving
      (MeasureTheory.Lp.compMeasurePreserving ⇑(LinearIsometryEquiv.neg ℝ (E := V))
        (LinearIsometryEquiv.neg ℝ (E := V)).measurePreserving f) = f := by
  let R : V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.neg ℝ
  apply Lp.ext
  have h1 := Lp.coeFn_compMeasurePreserving
    (MeasureTheory.Lp.compMeasurePreserving R R.measurePreserving f) R.measurePreserving
  have h2 := R.measurePreserving.quasiMeasurePreserving.ae_eq_comp
    (Lp.coeFn_compMeasurePreserving f R.measurePreserving)
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hx1, hx2]
  simp [R]

private lemma fourier_fourier_eq_compNeg {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (f : Lp ℂ 2 (volume : Measure V)) :
    𝓕 (𝓕 f) = MeasureTheory.Lp.compMeasurePreserving ⇑(LinearIsometryEquiv.neg ℝ (E := V))
      (LinearIsometryEquiv.neg ℝ (E := V)).measurePreserving f := by
  let R : V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.neg ℝ
  let fneg := MeasureTheory.Lp.compMeasurePreserving R R.measurePreserving f
  have h_inv : 𝓕⁻ fneg = 𝓕 f := by
    rw [← fourier_compMeasurePreserving_neg fneg, lp_compNeg_compNeg f]
  calc 𝓕 (𝓕 f)
    _ = 𝓕 (𝓕⁻ fneg) := by rw [h_inv]
    _ = fneg := (Lp.fourierTransformₗᵢ V ℂ).apply_symm_apply fneg

/-- **Continuous Białynicki-Birula–Mycielski entropic uncertainty inequality** assuming the
`L^{p₀}` (`1 < p₀ < 2`) condition on the Fourier transform `𝓕 f` rather than `f`. -/
theorem diffEntropy_add_fourier_ge_of_memLp_fourier {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {f : Lp ℂ 2 (volume : Measure V)} (hf_norm : ‖f‖ = 1)
    {p₀ : ℝ} (hp₀1 : 1 < p₀) (hp₀2 : p₀ < 2)
    (hFf_p₀ : MemLp ((𝓕 f : Lp ℂ 2 volume) : V → ℂ) (ENNReal.ofReal p₀) volume)
    (hf_ent : Integrable (fun x => Real.negMulLog (‖(f : V → ℂ) x‖ ^ 2)) volume)
    (hFf_ent : Integrable (fun ξ => Real.negMulLog (‖((𝓕 f : Lp ℂ 2 volume) : V → ℂ) ξ‖ ^ 2))
      volume) :
    (Module.finrank ℝ V : ℝ) * Real.log (Real.exp 1 / 2) ≤
      diffEntropy volume (fun x => ‖(f : V → ℂ) x‖ ^ 2) +
        diffEntropy volume (fun ξ => ‖((𝓕 f : Lp ℂ 2 volume) : V → ℂ) ξ‖ ^ 2) := by
  let R : V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.neg ℝ
  have hFF_ae : ((𝓕 (𝓕 f) : Lp ℂ 2 volume) : V → ℂ) =ᵐ[volume] fun x => (f : V → ℂ) (R x) := by
    rw [fourier_fourier_eq_compNeg f]
    exact Lp.coeFn_compMeasurePreserving f R.measurePreserving
  have hFF_ent_eq : (fun x => Real.negMulLog (‖((𝓕 (𝓕 f) : Lp ℂ 2 volume) : V → ℂ) x‖ ^ 2))
      =ᵐ[volume] fun x => Real.negMulLog (‖(f : V → ℂ) (R x)‖ ^ 2) :=
    hFF_ae.mono fun _ hx => by simp only [hx]
  have hFF_ent : Integrable
      (fun x => Real.negMulLog (‖((𝓕 (𝓕 f) : Lp ℂ 2 volume) : V → ℂ) x‖ ^ 2)) volume :=
    (R.measurePreserving.integrable_comp_emb R.toHomeomorph.measurableEmbedding).2 hf_ent
      |>.congr hFF_ent_eq.symm
  have h_ineq := diffEntropy_add_fourier_ge_of_memLp (f := 𝓕 f)
    (by rw [Lp.norm_fourier_eq, hf_norm]) hp₀1 hp₀2 hFf_p₀ hFf_ent hFF_ent
  have h_ent_eq : diffEntropy volume (fun x => ‖((𝓕 (𝓕 f) : Lp ℂ 2 volume) : V → ℂ) x‖ ^ 2) =
      diffEntropy volume (fun x => ‖(f : V → ℂ) x‖ ^ 2) := by
    have h_d :
        diffEntropy volume (fun x => ‖((𝓕 (𝓕 f) : Lp ℂ 2 volume) : V → ℂ) x‖ ^ 2) =
          diffEntropy volume (fun x => ‖(f : V → ℂ) (R x)‖ ^ 2) :=
      diffEntropy_congr_ae (hFF_ae.mono fun _ hx => by simp only [hx])
    rw [h_d]
    exact diffEntropy_comp_measurePreserving R.measurePreserving R.toHomeomorph.measurableEmbedding
      (fun x => ‖(f : V → ℂ) x‖ ^ 2)
  linarith

/-- `n`-dimensional Białynicki-Birula–Mycielski inequality on `EuclideanSpace ℝ (Fin n)`. -/
theorem diffEntropy_add_fourier_euclidean_ge_of_memLp {n : ℕ}
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))} (hf_norm : ‖f‖ = 1)
    {p₀ : ℝ} (hp₀1 : 1 < p₀) (hp₀2 : p₀ < 2)
    (hfp₀ : MemLp (f : EuclideanSpace ℝ (Fin n) → ℂ) (ENNReal.ofReal p₀) volume)
    (hf_ent : Integrable (fun x => Real.negMulLog (‖(f : EuclideanSpace ℝ (Fin n) → ℂ) x‖ ^ 2))
      volume)
    (hFf_ent : Integrable
      (fun ξ => Real.negMulLog
        (‖((𝓕 f : Lp ℂ 2 volume) : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2))
      volume) :
    (n : ℝ) * Real.log (Real.exp 1 / 2) ≤
      diffEntropy volume (fun x => ‖(f : EuclideanSpace ℝ (Fin n) → ℂ) x‖ ^ 2) +
        diffEntropy volume
          (fun ξ => ‖((𝓕 f : Lp ℂ 2 volume) : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2) := by
  simpa only [finrank_euclideanSpace_fin] using
    diffEntropy_add_fourier_ge_of_memLp hf_norm hp₀1 hp₀2 hfp₀ hf_ent hFf_ent

/-- One-dimensional Białynicki-Birula–Mycielski entropic uncertainty inequality on `ℝ`. -/
theorem diffEntropy_add_fourier_real_ge_of_memLp
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf_norm : ‖f‖ = 1)
    {p₀ : ℝ} (hp₀1 : 1 < p₀) (hp₀2 : p₀ < 2)
    (hfp₀ : MemLp (f : ℝ → ℂ) (ENNReal.ofReal p₀) volume)
    (hf_ent : Integrable (fun x => Real.negMulLog (‖(f : ℝ → ℂ) x‖ ^ 2)) volume)
    (hFf_ent : Integrable (fun ξ => Real.negMulLog (‖((𝓕 f : Lp ℂ 2 volume) : ℝ → ℂ) ξ‖ ^ 2))
      volume) :
    Real.log (Real.exp 1 / 2) ≤
      diffEntropy volume (fun x => ‖(f : ℝ → ℂ) x‖ ^ 2) +
        diffEntropy volume (fun ξ => ‖((𝓕 f : Lp ℂ 2 volume) : ℝ → ℂ) ξ‖ ^ 2) := by
  simpa only [Module.finrank_self, Nat.cast_one, one_mul] using
    diffEntropy_add_fourier_ge_of_memLp hf_norm hp₀1 hp₀2 hfp₀ hf_ent hFf_ent

/-- Compatibility between the `L²` Fourier transform of an `L¹ ∩ L²` function and the pointwise
Bochner Fourier integral `𝓕 f`. -/
theorem fourier_toLp_ae_eq_fourierIntegral {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {f : V → ℂ} (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : V → ℂ) =ᵐ[volume] 𝓕 f := by
  have h1_mem : MemLp f (ENNReal.ofReal 1) volume := by
    rw [ENNReal.ofReal_one]
    exact memLp_one_iff_integrable.2 hf1
  have hp1 : (1 : ℝ) < 3 / 2 := by norm_num
  have hp2 : (3 / 2 : ℝ) < 2 := by norm_num
  have hpq : Real.HolderConjugate (3 / 2 : ℝ) 3 := by
    rw [Real.holderConjugate_iff_eq_conjExponent hp1]; norm_num
  have : Fact (1 ≤ ENNReal.ofReal (3 / 2 : ℝ)) :=
    ⟨by simpa using ENNReal.ofReal_le_ofReal hp1.le⟩
  have : Fact (1 ≤ ENNReal.ofReal (3 : ℝ)) := ⟨by norm_num⟩
  have hfp_mem : MemLp f (ENNReal.ofReal (3 / 2 : ℝ)) volume :=
    memLp_of_memLp_le_of_le (a := 1) (b := 2) (by norm_num) (by norm_num) (by norm_num) h1_mem
      (by simpa only [ENNReal.ofReal_ofNat] using hf2)
  let f1 : Lp ℂ 1 (volume : Measure V) := (memLp_one_iff_integrable.2 hf1).toLp f
  let f2 : Lp ℂ 2 (volume : Measure V) := hf2.toLp f
  let fp : Lp ℂ (ENNReal.ofReal (3 / 2 : ℝ)) (volume : Measure V) := hfp_mem.toLp f
  have h_ae1 : (f1 : V → ℂ) =ᵐ[volume] (fp : V → ℂ) :=
    (memLp_one_iff_integrable.2 hf1).coeFn_toLp.trans hfp_mem.coeFn_toLp.symm
  have h_ae2 : (f2 : V → ℂ) =ᵐ[volume] (fp : V → ℂ) :=
    hf2.coeFn_toLp.trans hfp_mem.coeFn_toLp.symm
  have hB1 := becknerFourierNDCLM_ae_eq_fourierTransform_of_memLp_one V hp1 hp2.le hpq f1 fp h_ae1
  have hB2 := becknerFourierNDCLM_ae_eq_fourierTransform_of_memLp_two V hp1 hp2.le hpq f2 fp h_ae2
  have h_coe : (Real.Lp.fourierTransform f1 : V → ℂ) =ᵐ[volume] 𝓕 f := by
    have h1_ae : (f1 : V → ℂ) =ᵐ[volume] f := (memLp_one_iff_integrable.2 hf1).coeFn_toLp
    exact Eventually.of_forall fun ξ =>
      (Real.Lp.fourierTransform_apply f1 ξ).trans (Real.fourier_congr_ae h1_ae ξ)
  exact (hB2.symm.trans hB1).trans h_coe

/-- Pointwise `L¹ ∩ L²` Białynicki-Birula–Mycielski inequality for the Fourier integral `𝓕 f`. -/
theorem diffEntropy_add_fourierIntegral_ge {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {f : V → ℂ} (hf1 : Integrable f volume) (hf_norm : eLpNorm f 2 volume = 1)
    (hf_ent : Integrable (fun x => Real.negMulLog (‖f x‖ ^ 2)) volume)
    (hFf_ent : Integrable (fun ξ => Real.negMulLog (‖𝓕 f ξ‖ ^ 2)) volume) :
    (Module.finrank ℝ V : ℝ) * Real.log (Real.exp 1 / 2) ≤
      diffEntropy volume (fun x => ‖f x‖ ^ 2) + diffEntropy volume (fun ξ => ‖𝓕 f ξ‖ ^ 2) := by
  have hf2 : MemLp f 2 volume :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (hf_norm ▸ ENNReal.one_lt_top)
  have h1_mem : MemLp f (ENNReal.ofReal 1) volume := by
    rw [ENNReal.ofReal_one]; exact memLp_one_iff_integrable.2 hf1
  have hfp₀ : MemLp ((hf2.toLp f : Lp ℂ 2 volume) : V → ℂ) (ENNReal.ofReal (3 / 2 : ℝ))
      volume := by
    refine (memLp_of_memLp_le_of_le (a := 1) (b := 2) (by norm_num) (by norm_num) (by norm_num)
      h1_mem (by simpa only [ENNReal.ofReal_ofNat] using hf2)).ae_eq hf2.coeFn_toLp.symm
  have hf2_norm : ‖hf2.toLp f‖ = 1 := by
    rw [Lp.norm_toLp f hf2, hf_norm, ENNReal.toReal_one]
  have h_ae_f := hf2.coeFn_toLp
  have h_ae_Ff := fourier_toLp_ae_eq_fourierIntegral hf1 hf2
  have hf_ent' : Integrable (fun x => Real.negMulLog (‖(hf2.toLp f : V → ℂ) x‖ ^ 2))
      volume := hf_ent.congr (h_ae_f.mono fun _ hx => by simp only [hx])
  have hFf_ent' : Integrable
      (fun ξ => Real.negMulLog (‖((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : V → ℂ) ξ‖ ^ 2))
      volume := hFf_ent.congr (h_ae_Ff.mono fun _ hx => by simp only [hx])
  have h_ineq := diffEntropy_add_fourier_ge_of_memLp hf2_norm (by norm_num) (by norm_num) hfp₀
    hf_ent' hFf_ent'
  have h_d1 : diffEntropy volume (fun x => ‖(hf2.toLp f : V → ℂ) x‖ ^ 2) =
      diffEntropy volume (fun x => ‖f x‖ ^ 2) :=
    diffEntropy_congr_ae (h_ae_f.mono fun _ hx => by simp only [hx])
  have h_d2 : diffEntropy volume (fun ξ => ‖((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : V → ℂ) ξ‖ ^ 2) =
      diffEntropy volume (fun ξ => ‖𝓕 f ξ‖ ^ 2) :=
    diffEntropy_congr_ae (h_ae_Ff.mono fun _ hx => by simp only [hx])
  rw [h_d1, h_d2] at h_ineq
  exact h_ineq

/-- Białynicki-Birula–Mycielski entropic uncertainty inequality for `L²`-normalized Schwartz
functions `ψ : 𝓢(V, ℂ)`. Shannon entropy integrability holds automatically. -/
theorem diffEntropy_add_fourier_schwartz_ge {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {ψ : 𝓢(V, ℂ)} (hψ_norm : eLpNorm (ψ : V → ℂ) 2 volume = 1) :
    (Module.finrank ℝ V : ℝ) * Real.log (Real.exp 1 / 2) ≤
      diffEntropy volume (fun x => ‖ψ x‖ ^ 2) + diffEntropy volume (fun ξ => ‖𝓕 ψ ξ‖ ^ 2) := by
  have hψ1 : Integrable (ψ : V → ℂ) volume := ψ.integrable
  have hψ4 : MemLp (ψ : V → ℂ) 4 volume := ψ.memLp 4 (by norm_num) volume
  have hFψ1 : Integrable (fun ξ => 𝓕 ψ ξ) volume := (𝓕 ψ).integrable
  have hFψ4 : MemLp (fun ξ => 𝓕 ψ ξ) 4 volume := (𝓕 ψ).memLp 4 (by norm_num) volume
  have hψ_ent := integrable_negMulLog_norm_sq_of_memLp_one_four hψ1 hψ4
  have hFψ_ent := integrable_negMulLog_norm_sq_of_memLp_one_four hFψ1 hFψ4
  have h_eq : (fun ξ => ‖𝓕 (ψ : V → ℂ) ξ‖ ^ 2) = fun ξ => ‖𝓕 ψ ξ‖ ^ 2 := by
    ext ξ; rw [SchwartzMap.fourier_coe]
  rw [← h_eq]
  exact diffEntropy_add_fourierIntegral_ge hψ1 hψ_norm hψ_ent
    (hFψ_ent.congr (Eventually.of_forall fun ξ => by simp only [SchwartzMap.fourier_coe]))

end EntropicUncertainty

section GaussianSaturation

private noncomputable def centeredGaussian (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (v : V) : ℂ :=
  Complex.ofReal ((2 : ℝ) ^ ((Module.finrank ℝ V : ℝ) / 4)) *
    Complex.exp (-↑Real.pi * ↑‖v‖ ^ 2)

private lemma norm_centeredGaussian (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (v : V) :
    ‖centeredGaussian V v‖ =
      (2 : ℝ) ^ ((Module.finrank ℝ V : ℝ) / 4) * Real.exp (-Real.pi * ‖v‖ ^ 2) := by
  rw [centeredGaussian, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  congr 1
  rw [show (-↑Real.pi * (↑‖v‖ : ℂ) ^ 2) = ↑(-Real.pi * ‖v‖ ^ 2) by push_cast; ring,
    Complex.norm_exp_ofReal]

private lemma integrable_centeredGaussian_rpow {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {p : ℝ} (hp : 0 < p) :
    Integrable (fun v : V => ‖centeredGaussian V v‖ ^ p) volume := by
  have h_eq : (fun v : V => ‖centeredGaussian V v‖ ^ p) =
      fun v : V => (2 : ℝ) ^ ((Module.finrank ℝ V : ℝ) * p / 4) *
        ‖Complex.exp (-((Real.pi * p : ℝ) : ℂ) * (‖v‖ : ℂ) ^ 2 +
          (0 : ℂ) * (inner ℝ (0 : V) v : ℂ))‖ := by
    ext v
    have h_arg : -((Real.pi * p : ℝ) : ℂ) * (‖v‖ : ℂ) ^ 2 +
        (0 : ℂ) * (inner ℝ (0 : V) v : ℂ) = ↑(-(Real.pi * p) * ‖v‖ ^ 2) := by
      push_cast
      ring
    rw [h_arg, Complex.norm_exp_ofReal, norm_centeredGaussian,
      Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le,
      ← Real.rpow_mul (by positivity), ← Real.exp_mul]
    congr 2 <;> ring
  rw [h_eq]
  have hb : 0 < ((Real.pi * p : ℝ) : ℂ).re := by
    simpa using mul_pos Real.pi_pos hp
  exact (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := V) hb 0 0).norm.const_mul _

private lemma integral_centeredGaussian_rpow {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {p : ℝ} (hp : 0 < p) :
    ∫ v : V, ‖centeredGaussian V v‖ ^ p =
      (2 : ℝ) ^ ((Module.finrank ℝ V : ℝ) * p / 4) *
        p ^ (-((Module.finrank ℝ V : ℝ) / 2)) := by
  have h_eq : (fun v : V => ‖centeredGaussian V v‖ ^ p) =
      fun v : V => (2 : ℝ) ^ ((Module.finrank ℝ V : ℝ) * p / 4) *
        Real.exp (-(Real.pi * p) * ‖v‖ ^ 2) := by
    ext v
    rw [norm_centeredGaussian,
      Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le,
      ← Real.rpow_mul (by positivity), ← Real.exp_mul]
    congr 2 <;> ring
  rw [h_eq, integral_const_mul,
    GaussianFourier.integral_rexp_neg_mul_sq_norm (V := V) (mul_pos Real.pi_pos hp)]
  congr 1
  rw [div_mul_cancel_left₀ Real.pi_pos.ne', Real.inv_rpow hp.le, ← Real.rpow_neg hp.le]

private lemma fourier_centeredGaussian {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (w : V) :
    𝓕 (centeredGaussian V) w = centeredGaussian V w := by
  let n : ℕ := Module.finrank ℝ V
  let c : ℂ := Complex.ofReal ((2 : ℝ) ^ ((n : ℝ) / 4))
  have h_mul : 𝓕 (centeredGaussian V) w =
      c * 𝓕 (fun v : V => Complex.exp (-↑Real.pi * ↑‖v‖ ^ 2)) w := by
    simp only [Real.fourier_eq]
    have h_fn : (fun v : V => 𝐞 (-inner ℝ v w) • centeredGaussian V v) =
        fun v : V => c • (𝐞 (-inner ℝ v w) • Complex.exp (-↑Real.pi * ↑‖v‖ ^ 2)) := by
      ext v
      dsimp only [centeredGaussian, c]
      rw [← smul_eq_mul (a := Complex.ofReal ((2 : ℝ) ^ ((n : ℝ) / 4))), smul_comm]
    rw [h_fn, integral_smul, smul_eq_mul]
  have hb : 0 < (Real.pi : ℂ).re := Real.pi_pos
  rw [h_mul, fourier_gaussian_innerProductSpace hb w,
    div_self (Complex.ofReal_ne_zero.2 Real.pi_pos.ne'), Complex.one_cpow, one_mul]
  congr 2
  field_simp [Real.pi_pos.ne']

private lemma hasDerivAt_centeredGaussian_norm_integral (n : ℕ) :
    HasDerivAt (fun p : ℝ => (2 : ℝ) ^ ((n : ℝ) * p / 4) * p ^ (-((n : ℝ) / 2)))
      (-(1 / 2) * (((n : ℝ) / 2) * Real.log (Real.exp 1 / 2))) 2 := by
  have hlin : HasDerivAt (fun p : ℝ => (n : ℝ) * p / 4) ((n : ℝ) / 4) 2 := by
    simpa using ((hasDerivAt_id (2 : ℝ)).const_mul (n : ℝ)).div_const 4
  have hA : HasDerivAt (fun p : ℝ => (2 : ℝ) ^ ((n : ℝ) * p / 4))
      (Real.log 2 * ((n : ℝ) / 4) * (2 : ℝ) ^ ((n : ℝ) * 2 / 4)) 2 :=
    hlin.const_rpow (by norm_num : (0 : ℝ) < 2)
  have hB : HasDerivAt (fun p : ℝ => p ^ (-((n : ℝ) / 2)))
      (1 * (-((n : ℝ) / 2)) * (2 : ℝ) ^ (-((n : ℝ) / 2) - 1)) 2 :=
    (hasDerivAt_id (2 : ℝ)).rpow_const (Or.inl (by norm_num))
  convert hA.fun_mul hB using 1
  have h2_mul : (2 : ℝ) ^ ((n : ℝ) * 2 / 4) * (2 : ℝ) ^ (-((n : ℝ) / 2)) = 1 := by
    rw [← Real.rpow_add (by norm_num)]
    have hexp : (n : ℝ) * 2 / 4 + -((n : ℝ) / 2) = 0 := by ring
    rw [hexp, Real.rpow_zero]
  have h2_mul' : (2 : ℝ) ^ ((n : ℝ) * 2 / 4) * (2 : ℝ) ^ (-((n : ℝ) / 2) - 1) = 1 / 2 := by
    rw [← Real.rpow_add (by norm_num)]
    have hexp : (n : ℝ) * 2 / 4 + (-((n : ℝ) / 2) - 1) = -1 := by ring
    rw [hexp, Real.rpow_neg_one, one_div]
  symm
  calc Real.log 2 * ((n : ℝ) / 4) * (2 : ℝ) ^ ((n : ℝ) * 2 / 4) *
          (2 : ℝ) ^ (-((n : ℝ) / 2)) +
        (2 : ℝ) ^ ((n : ℝ) * 2 / 4) *
          (1 * (-((n : ℝ) / 2)) * (2 : ℝ) ^ (-((n : ℝ) / 2) - 1))
    _ = Real.log 2 * ((n : ℝ) / 4) *
          ((2 : ℝ) ^ ((n : ℝ) * 2 / 4) * (2 : ℝ) ^ (-((n : ℝ) / 2))) -
        ((n : ℝ) / 2) * ((2 : ℝ) ^ ((n : ℝ) * 2 / 4) * (2 : ℝ) ^ (-((n : ℝ) / 2) - 1)) := by
          ring
    _ = Real.log 2 * ((n : ℝ) / 4) * 1 - ((n : ℝ) / 2) * (1 / 2) := by rw [h2_mul, h2_mul']
    _ = -(1 / 2) * (((n : ℝ) / 2) * Real.log (Real.exp 1 / 2)) := by
        rw [Real.log_div (Real.exp_pos 1).ne' (by norm_num), Real.log_exp]
        ring

private lemma diffEntropy_centeredGaussian (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
    diffEntropy volume (fun v => ‖centeredGaussian V v‖ ^ 2) =
      ((Module.finrank ℝ V : ℝ) / 2) * Real.log (Real.exp 1 / 2) := by
  let n : ℕ := Module.finrank ℝ V
  have h_meas : AEStronglyMeasurable (centeredGaussian V) volume := by
    refine Continuous.aestronglyMeasurable ?_
    exact continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul ((continuous_ofReal.comp continuous_norm).pow 2)))
  have h1 : Integrable (centeredGaussian V) volume :=
    (integrable_norm_iff h_meas).1
      (by simpa only [Real.rpow_one] using integrable_centeredGaussian_rpow (V := V) zero_lt_one)
  have h2 : MemLp (centeredGaussian V) 2 volume :=
    (integrable_norm_rpow_iff h_meas two_ne_zero ENNReal.ofNat_ne_top).1
      (by simpa only [ENNReal.toReal_ofNat, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast] using integrable_centeredGaussian_rpow (V := V) (p := 2) (by norm_num))
  have h4 : MemLp (centeredGaussian V) 4 volume :=
    (integrable_norm_rpow_iff h_meas (by norm_num) ENNReal.ofNat_ne_top).1
      (by simpa only [ENNReal.toReal_ofNat, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast] using integrable_centeredGaussian_rpow (V := V) (p := 4) (by norm_num))
  have hp0 : MemLp (centeredGaussian V) (ENNReal.ofReal (3 / 2 : ℝ)) volume :=
    (integrable_norm_rpow_iff h_meas (by simp) ENNReal.ofReal_ne_top).1
      (by simpa only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 2)] using
        integrable_centeredGaussian_rpow (V := V) (p := 3 / 2) (by norm_num))
  have h_ent := integrable_negMulLog_norm_sq_of_memLp_one_four h1 h4
  have hd_int := hasDerivWithinAt_integral_norm_rpow_two_left
    (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num) h2 hp0 h_ent
  have hd_F_within : HasDerivWithinAt (fun p : ℝ => ∫ v : V, ‖centeredGaussian V v‖ ^ p)
      (-(1 / 2) * (((n : ℝ) / 2) * Real.log (Real.exp 1 / 2))) (Set.Iio 2) 2 := by
    refine (hasDerivAt_centeredGaussian_norm_integral n).hasDerivWithinAt.congr_of_eventuallyEq
      ?_ ?_
    · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 2)] with p hp
      exact integral_centeredGaussian_rpow hp.1
    · exact integral_centeredGaussian_rpow (by norm_num)
  have h_eq_deriv :
      -(1 / 2) * diffEntropy volume (fun v => ‖centeredGaussian V v‖ ^ 2) =
        -(1 / 2) * (((n : ℝ) / 2) * Real.log (Real.exp 1 / 2)) :=
    (hd_int.derivWithin (uniqueDiffWithinAt_Iio 2)).symm.trans
      (hd_F_within.derivWithin (uniqueDiffWithinAt_Iio 2))
  linarith

/-- Sharpness witness (`n`-dimensional): the `L²`-normalized centered Gaussian
`centeredGaussian V` attains equality in the Białynicki-Birula–Mycielski inequality. -/
example (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] :
    diffEntropy volume (fun x : V => ‖centeredGaussian V x‖ ^ 2) +
        diffEntropy volume (fun ξ : V => ‖𝓕 (centeredGaussian V) ξ‖ ^ 2) =
      (Module.finrank ℝ V : ℝ) * Real.log (Real.exp 1 / 2) := by
  have hF : (fun ξ : V => ‖𝓕 (centeredGaussian V) ξ‖ ^ 2) =
      fun ξ => ‖centeredGaussian V ξ‖ ^ 2 := by
    ext ξ; rw [fourier_centeredGaussian]
  rw [hF, diffEntropy_centeredGaussian]
  ring

/-- Sharpness witness (1D): on `ℝ`, `centeredGaussian ℝ` achieves equality `log (exp 1 / 2)`
and satisfies `diffEntropy_add_fourierIntegral_ge`. -/
example :
    diffEntropy volume (fun x : ℝ => ‖centeredGaussian ℝ x‖ ^ 2) +
        diffEntropy volume (fun ξ : ℝ => ‖𝓕 (centeredGaussian ℝ) ξ‖ ^ 2) =
      Real.log (Real.exp 1 / 2) := by
  have hF : (fun ξ : ℝ => ‖𝓕 (centeredGaussian ℝ) ξ‖ ^ 2) =
      fun ξ => ‖centeredGaussian ℝ ξ‖ ^ 2 := by
    ext ξ; rw [fourier_centeredGaussian]
  rw [hF, diffEntropy_centeredGaussian]
  simp only [Module.finrank_self, Nat.cast_one]
  ring

end GaussianSaturation

end

end Cslib.ForMathlib.Analysis.Fourier
