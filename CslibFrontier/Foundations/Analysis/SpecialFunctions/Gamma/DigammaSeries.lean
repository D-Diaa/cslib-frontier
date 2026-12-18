/-
Copyright (c) 2026 Robby Sneiderman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robby Sneiderman
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import CslibFrontier.Foundations.Algebra.BigOperators.Intervals
import CslibFrontier.Foundations.NumberTheory.Harmonic
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Series representation and vertical-strip bounds for the digamma function

This module proves the classical partial-fraction series representation of the complex digamma
function `Complex.digamma = logDeriv Complex.Gamma` ([DLMF], §5.7(ii), eq. (5.7.6)): for
`z : ℂ` avoiding the poles of `Complex.Gamma` (`∀ n : ℕ, z ≠ -n`),
`Complex.digamma z = -γ + ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + z))`,
where `γ = Real.eulerMascheroniConstant`. It also establishes continuity and complex
differentiability of `Complex.digamma` on the open right half-plane, and a logarithmic
upper bound on vertical strips `a ≤ z.re ≤ b` with `0 < a` capturing the leading-order
growth of [DLMF], §5.11(i), eq. (5.11.2).

The series identity is proved via the complex logarithmic Gamma sequence `logGammaSeq`: on
bounded open substrips of `{z : ℂ | 0 < z.re}`, `logGammaSeq` converges pointwise to a
logarithm of `Complex.Gamma` (via `Complex.GammaSeq_tendsto_Gamma`), and its derivatives
converge uniformly to `-γ + ∑' n, (1 / (n + 1) - 1 / (n + z))`. Applying
`hasDerivAt_of_tendstoUniformlyOn` yields the identity on `{z | 0 < z.re}`, and the
recurrence `Complex.digamma_apply_add_one` propagates it to all `z ∉ -ℕ`.

Ported and adapted from `DigammaSeries.lean` in
[AlexKontorovich/PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd)
(Apache-2.0, commit `471f10c8164d59ed782680c5cd5d884e632e43c9`). Local adaptations move public
declarations under `Cslib.ForMathlib.Complex`, keep all auxiliary definitions and lemmas
`private`, drop the unnecessary `a ≤ 1` hypothesis in `continuousOn_digamma_of_re_ge_norm_le`
and `differentiableOn_digamma_of_re_gt_norm_lt` by proving holomorphicity on `{z | 0 < z.re}`
via `DifferentiableOn.deriv`, and reuse `cast_harmonic` and `Finset.sum_Ico_inv_sq_le`.

## Main results

* `Cslib.ForMathlib.Complex.hasSum_digamma`: for `∀ n : ℕ, z ≠ -n`,
  `HasSum (fun n : ℕ => 1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + z)) (Complex.digamma z + γ)`
  ([DLMF], §5.7(ii), eq. (5.7.6)).
* `Cslib.ForMathlib.Complex.digamma_eq_tsum`:
  `Complex.digamma z = -γ + ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + z))`
  ([DLMF], §5.7(ii), eq. (5.7.6)).
* `Cslib.ForMathlib.Complex.differentiableAt_digamma_of_re_pos`,
  `Cslib.ForMathlib.Complex.differentiableOn_digamma_of_re_gt_norm_lt`: complex
  differentiability of `Complex.digamma` on `{z : ℂ | 0 < z.re}` and bounded open substrips.
* `Cslib.ForMathlib.Complex.continuousAt_digamma_of_re_pos`,
  `Cslib.ForMathlib.Complex.continuousOn_digamma_of_re_ge_norm_le`: continuity of
  `Complex.digamma` on `{z : ℂ | 0 < z.re}` and bounded closed substrips.
* `Cslib.ForMathlib.Complex.exists_norm_digamma_le_log`,
  `Cslib.ForMathlib.Complex.exists_norm_digamma_div_two_le_log`: logarithmic upper bounds for
  `‖Complex.digamma z‖` and `‖Complex.digamma (w / 2)‖` on right-half-plane vertical strips
  (leading-order growth of [DLMF], §5.11(i), eq. (5.11.2)).

## References

* [DLMF], §5.7(ii), eq. (5.7.6), and §5.11(i), eq. (5.11.2).
-/

public section

open Complex Filter Topology
open scoped Nat

namespace Cslib.ForMathlib.Complex

/-! ## Elementary helper lemmas -/

private lemma ne_neg_natCast_of_re_pos {z : ℂ} (hz : 0 < z.re) (m : ℕ) : z ≠ -(m : ℂ) := by
  intro h
  have hre := congrArg Complex.re h
  simp only [neg_re, natCast_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma mul_le_norm_add_natCast {a : ℝ} (ha1 : a ≤ 1) {z : ℂ} (hza : a ≤ z.re) (m : ℕ) :
    a * ((m : ℝ) + 1) ≤ ‖z + m‖ := by
  have h1 : (z + m).re ≤ ‖z + m‖ := re_le_norm _
  rw [add_re, natCast_re] at h1
  nlinarith [Nat.cast_nonneg (α := ℝ) m]

private lemma norm_natCast_add_one (n : ℕ) : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
  rw [← Nat.cast_add_one, norm_natCast, Nat.cast_add_one]

private lemma inv_add_one_sub_inv_eq {z : ℂ} {m : ℕ} (hzm : z + m ≠ 0) :
    ((m : ℂ) + 1)⁻¹ - (z + m)⁻¹ = (z - 1) * (((m : ℂ) + 1) * (z + m))⁻¹ := by
  have hm : (m : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
  field_simp
  ring

private lemma norm_inv_add_one_sub_inv_le {a R : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {z : ℂ}
    (hza : a ≤ z.re) (hzR : ‖z‖ ≤ R) (m : ℕ) :
    ‖((m : ℂ) + 1)⁻¹ - (z + m)⁻¹‖ ≤ (R + 1) / (a * ((m : ℝ) + 1) ^ 2) := by
  have hR0 : 0 ≤ R := (norm_nonneg z).trans hzR
  have hnorm_zm : a * ((m : ℝ) + 1) ≤ ‖z + m‖ := mul_le_norm_add_natCast ha1 hza m
  have hzm : z + m ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hnorm_zm)
  have hz1 : ‖z - 1‖ ≤ R + 1 := le_trans (norm_sub_le z 1) (by rw [norm_one]; linarith)
  rw [inv_add_one_sub_inv_eq hzm, norm_mul, norm_inv, norm_mul, norm_natCast_add_one,
    ← div_eq_mul_inv]
  calc ‖z - 1‖ / (((m : ℝ) + 1) * ‖z + m‖)
      ≤ (R + 1) / (((m : ℝ) + 1) * (a * ((m : ℝ) + 1))) := by gcongr
    _ = (R + 1) / (a * ((m : ℝ) + 1) ^ 2) := by ring_nf

private lemma norm_inv_add_one_sub_inv_le' {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {z : ℂ}
    (hza : a ≤ z.re) (m : ℕ) :
    ‖((m : ℂ) + 1)⁻¹ - (z + m)⁻¹‖ ≤ 2 / (a * ((m : ℝ) + 1)) := by
  have hnorm_zm : a * ((m : ℝ) + 1) ≤ ‖z + m‖ := mul_le_norm_add_natCast ha1 hza m
  have hinv1 : ((m : ℝ) + 1)⁻¹ ≤ (a * ((m : ℝ) + 1))⁻¹ := by
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
  have hinv2 : ‖z + m‖⁻¹ ≤ (a * ((m : ℝ) + 1))⁻¹ := by
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) hnorm_zm
  calc ‖((m : ℂ) + 1)⁻¹ - (z + m)⁻¹‖
      ≤ ‖((m : ℂ) + 1)⁻¹‖ + ‖(z + m)⁻¹‖ := norm_sub_le _ _
    _ = ((m : ℝ) + 1)⁻¹ + ‖z + m‖⁻¹ := by rw [norm_inv, norm_inv, norm_natCast_add_one]
    _ ≤ 2 / (a * ((m : ℝ) + 1)) := by
        rw [div_eq_mul_inv]
        linarith

private lemma summable_one_div_natCast_add_one_sq :
    Summable (fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 2) :=
  ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).congr fun n => by
    push_cast
    ring

private lemma hasSum_sub_succ_of_tendsto_zero {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [T2Space E] {a : ℕ → E} (h0 : Tendsto a atTop (𝓝 0))
    (hs : Summable fun n => a n - a (n + 1)) :
    HasSum (fun n => a n - a (n + 1)) (a 0) := by
  have h1 : Tendsto (fun n => ∑ i ∈ Finset.range n, (a i - a (i + 1))) atTop (𝓝 (a 0)) := by
    simpa only [Finset.sum_range_sub', sub_zero] using tendsto_const_nhds.sub h0
  have h2 := hs.hasSum
  rwa [tendsto_nhds_unique h2.tendsto_sum_nat h1] at h2

private lemma tsum_one_div_natCast_add_add_one_sq_le {N : ℕ} (hN : 1 ≤ N) :
    ∑' i : ℕ, 1 / (((i + N : ℕ) : ℝ) + 1) ^ 2 ≤ (N : ℝ)⁻¹ := by
  refine ((summable_nat_add_iff N).mpr summable_one_div_natCast_add_one_sq).tsum_le_of_sum_le
    fun s => ?_
  have hsub : s.image (· + (N + 1)) ⊆ Finset.Ico (N + 1) (s.sup id + (N + 2)) := fun m hm => by
    rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
    exact Finset.mem_Ico.mpr ⟨by omega,
      Nat.lt_of_le_of_lt (Nat.add_le_add_right (Finset.le_sup (f := id) hk) (N + 1)) (by omega)⟩
  rw [show ∑ i ∈ s, 1 / (((i + N : ℕ) : ℝ) + 1) ^ 2 =
      ∑ m ∈ s.image (· + (N + 1)), (1 : ℝ) / (m : ℝ) ^ 2 by
    rw [Finset.sum_image (fun a _ b _ hab => by omega)]
    exact Finset.sum_congr rfl fun k _ => by simp only [Nat.cast_add, Nat.cast_one, add_assoc]]
  have hle := Finset.sum_Ico_inv_sq_le (a := N + 1) (b := s.sup id + (N + 2)) (by omega)
  simpa [one_div] using
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans hle

/-! ## The complex logarithmic Gamma sequence -/

private noncomputable def logGammaSeq (z : ℂ) (n : ℕ) : ℂ :=
  z * (Real.log n : ℂ) + (Real.log (n !) : ℂ) - ∑ m ∈ Finset.range (n + 1), log (z + m)

private lemma logGammaSeq_succ_sub {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    logGammaSeq z (n + 1) - logGammaSeq z n =
      z * ((Real.log ((n : ℝ) + 1) - Real.log n : ℝ) : ℂ) - log (1 + z / ((n : ℂ) + 1)) := by
  have hx : 1 + z / ((n : ℂ) + 1) ≠ 0 := fun h => ne_neg_natCast_of_re_pos hz (n + 1) <| by
    have hnC : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
    push_cast
    field_simp at h
    linear_combination h
  have hfac : (Real.log ((n + 1)!) : ℂ) =
      (Real.log ((n : ℝ) + 1) : ℂ) + (Real.log (n !) : ℂ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
      ofReal_add, Nat.cast_add_one]
  have hlog : log (z + ((n + 1 : ℕ) : ℂ)) =
      (Real.log ((n : ℝ) + 1) : ℂ) + log (1 + z / ((n : ℂ) + 1)) := by
    have hxx : (((n : ℝ) + 1 : ℝ) : ℂ) * (1 + z / ((n : ℂ) + 1)) = z + ((n + 1 : ℕ) : ℂ) := by
      have hnC : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
      push_cast
      field_simp
      ring
    rw [← hxx, log_ofReal_mul (by positivity) hx]
  unfold logGammaSeq
  rw [Finset.sum_range_succ, hfac, hlog]
  push_cast
  ring

private lemma cauchySeq_logGammaSeq {z : ℂ} (hz : 0 < z.re) : CauchySeq (logGammaSeq z) := by
  apply cauchySeq_of_summable_dist
  apply Summable.of_norm_bounded_eventually_nat
    (g := fun n => (2 * ‖z‖ + ‖z‖ ^ 2) * (1 / ((n : ℝ) + 1) ^ 2))
    (summable_one_div_natCast_add_one_sq.mul_left _)
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ⌈2 * ‖z‖⌉₊] with n hn1 hn2
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn2R : 2 * ‖z‖ ≤ n := le_trans (Nat.le_ceil _) (by exact_mod_cast hn2)
  have hw : ‖z / ((n : ℂ) + 1)‖ = ‖z‖ / ((n : ℝ) + 1) := by rw [norm_div, norm_natCast_add_one]
  have hw2 : ‖z / ((n : ℂ) + 1)‖ ≤ 1 / 2 := by
    rw [hw, div_le_iff₀ (by positivity)]
    linarith
  simp only [Nat.succ_eq_add_one]
  rw [Real.norm_of_nonneg dist_nonneg, dist_eq_norm, ← norm_neg, neg_sub, logGammaSeq_succ_sub hz n]
  rw [show z * ((Real.log ((n : ℝ) + 1) - Real.log n : ℝ) : ℂ) - log (1 + z / ((n : ℂ) + 1)) =
      z * ((Real.log ((n : ℝ) + 1) - Real.log n - ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) +
        (z / ((n : ℂ) + 1) - log (1 + z / ((n : ℂ) + 1))) by
    push_cast
    ring]
  have hlog_est : |Real.log ((n : ℝ) + 1) - Real.log n - ((n : ℝ) + 1)⁻¹| ≤
      2 * (1 / ((n : ℝ) + 1) ^ 2) := by
    have h1 : Real.log ((n : ℝ) + 1) - Real.log n ≤ 1 / n := by
      rw [← Real.log_div (by positivity) (by positivity)]
      exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by
        field_simp
        ring)
    have h2 : ((n : ℝ) + 1)⁻¹ ≤ Real.log ((n : ℝ) + 1) - Real.log n := by
      have h := Real.one_sub_inv_le_log_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1) / n)
      rw [Real.log_div (by positivity) (by positivity), inv_div] at h
      exact (by
        field_simp
        ring : ((n : ℝ) + 1)⁻¹ = 1 - n / ((n : ℝ) + 1)).symm ▸ h
    have hcomp : 1 / (n : ℝ) - ((n : ℝ) + 1)⁻¹ ≤ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by
      rw [show 1 / (n : ℝ) - ((n : ℝ) + 1)⁻¹ = 1 / ((n : ℝ) * ((n : ℝ) + 1)) by
        field_simp
        ring, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    rw [abs_of_nonneg (sub_nonneg.mpr h2)]
    linarith
  have hlog_complex : ‖z / ((n : ℂ) + 1) - log (1 + z / ((n : ℂ) + 1))‖ ≤
      ‖z‖ ^ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by
    have hb := norm_log_one_add_sub_self_le (lt_of_le_of_lt hw2 (by norm_num))
    have hinv : (1 - ‖z / ((n : ℂ) + 1)‖)⁻¹ ≤ 2 := by
      rw [← one_div]
      simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2)
        (by linarith : (1 : ℝ) / 2 ≤ 1 - ‖z / ((n : ℂ) + 1)‖)
    have hmul : ‖z / ((n : ℂ) + 1)‖ ^ 2 * (1 - ‖z / ((n : ℂ) + 1)‖)⁻¹ / 2 ≤
        ‖z / ((n : ℂ) + 1)‖ ^ 2 := by
      nlinarith [sq_nonneg ‖z / ((n : ℂ) + 1)‖]
    rw [← norm_neg, neg_sub]
    refine (hb.trans hmul).trans_eq ?_
    rw [hw, div_pow, div_eq_mul_inv, one_div]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_real, Real.norm_eq_abs,
    show (2 * ‖z‖ + ‖z‖ ^ 2) * (1 / ((n : ℝ) + 1) ^ 2) =
      ‖z‖ * (2 * (1 / ((n : ℝ) + 1) ^ 2)) + ‖z‖ ^ 2 * (1 / ((n : ℝ) + 1) ^ 2) by ring]
  exact _root_.add_le_add (mul_le_mul_of_nonneg_left hlog_est (norm_nonneg z)) hlog_complex

private lemma exp_logGammaSeq {z : ℂ} (hz : 0 < z.re) {n : ℕ} (hn : n ≠ 0) :
    exp (logGammaSeq z n) = GammaSeq z n := by
  have hne : ∀ m : ℕ, z + (m : ℂ) ≠ 0 := fun m h =>
    ne_neg_natCast_of_re_pos hz m (by linear_combination h)
  unfold logGammaSeq GammaSeq
  rw [exp_sub, exp_add, exp_sum]
  congr 1
  · congr 1
    · rw [natCast_log, cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn), mul_comm z (log (n : ℂ))]
    · rw [natCast_log, exp_log (by exact_mod_cast n.factorial_ne_zero)]
  · exact Finset.prod_congr rfl fun m _ => exp_log (hne m)

/-! ## The series on the right half-plane -/

private lemma hasDerivAt_logGammaSeq {x : ℂ} (hx : 0 < x.re) (n : ℕ) :
    HasDerivAt (fun w => logGammaSeq w n)
      ((Real.log n : ℂ) - ∑ m ∈ Finset.range (n + 1), (x + m)⁻¹) x := by
  have h1 : HasDerivAt (fun w : ℂ => w * (Real.log n : ℂ) + (Real.log (n !) : ℂ))
      (Real.log n : ℂ) x := (hasDerivAt_mul_const _).add_const _
  have h2 : HasDerivAt (fun w : ℂ => ∑ m ∈ Finset.range (n + 1), log (w + m))
      (∑ m ∈ Finset.range (n + 1), (x + m)⁻¹) x := by
    refine HasDerivAt.fun_sum
      (A := fun (m : ℕ) (w : ℂ) => log (w + m)) (A' := fun m : ℕ => (x + m)⁻¹) fun m _ => ?_
    have hmem : x + (m : ℂ) ∈ slitPlane := mem_slitPlane_iff.mpr <| Or.inl <| by
      rw [add_re, natCast_re]
      linarith [Nat.cast_nonneg (α := ℝ) m]
    simpa using! (hasDerivAt_log hmem).comp x ((hasDerivAt_id x).add_const _)
  simpa only [logGammaSeq] using! h1.sub h2

private lemma tendsto_log_sub_harmonic_sub_inv :
    Tendsto (fun n : ℕ => ((Real.log n - (harmonic n : ℝ) - ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ))
      atTop (𝓝 (-(Real.eulerMascheroniConstant : ℂ))) := by
  have hcR : Tendsto (fun n : ℕ => Real.log n - (harmonic n : ℝ) - ((n : ℝ) + 1)⁻¹) atTop
      (𝓝 (-Real.eulerMascheroniConstant)) := by
    have h1 : Tendsto (fun n : ℕ => Real.log n - (harmonic n : ℝ)) atTop
        (𝓝 (-Real.eulerMascheroniConstant)) :=
      Real.tendsto_harmonic_sub_log.neg.congr fun n => by ring
    have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      Filter.Tendsto.inv_tendsto_atTop
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    simpa using h1.sub h2
  have h := (continuous_ofReal.tendsto (-Real.eulerMascheroniConstant)).comp hcR
  rwa [ofReal_neg] at h

private lemma hasSum_digamma_of_re_pos {z₀ : ℂ} (hz₀ : 0 < z₀.re) :
    HasSum (fun m : ℕ => ((m : ℂ) + 1)⁻¹ - (z₀ + m)⁻¹)
      (digamma z₀ + Real.eulerMascheroniConstant) := by
  set a : ℝ := min (z₀.re / 2) 1
  set R : ℝ := ‖z₀‖ + 1
  have ha : 0 < a := lt_min (by linarith) one_pos
  have ha1 : a ≤ 1 := min_le_right _ _
  set s : Set ℂ := {w : ℂ | a < w.re} ∩ {w : ℂ | ‖w‖ < R}
  have hs_open : IsOpen s :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_norm continuous_const)
  have haz : a < z₀.re := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hz₀R : ‖z₀‖ < R := by linarith
  have hz₀s : z₀ ∈ s := ⟨haz, hz₀R⟩
  have hre_pos : ∀ w ∈ s, 0 < w.re := fun w hw => lt_trans ha hw.1
  have hu : Summable (fun m : ℕ => (R + 1) / (a * ((m : ℝ) + 1) ^ 2)) :=
    (summable_one_div_natCast_add_one_sq.mul_left ((R + 1) / a)).congr fun m => by
      rw [mul_one_div, div_div]
  have hM1 : TendstoUniformlyOn
      (fun (n : ℕ) (w : ℂ) => ∑ m ∈ Finset.range (n + 1), (((m : ℂ) + 1)⁻¹ - (w + m)⁻¹))
      (fun (w : ℂ) => ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (w + m)⁻¹)) atTop s :=
    fun u hu' => (tendsto_add_atTop_nat 1).eventually <|
      (tendstoUniformlyOn_tsum_nat hu fun m (w : ℂ) (hw : w ∈ s) =>
        norm_inv_add_one_sub_inv_le ha ha1 (le_of_lt hw.1) (le_of_lt hw.2) m) u hu'
  have hF' : TendstoUniformlyOn
      (fun (n : ℕ) (w : ℂ) => (Real.log n : ℂ) - ∑ m ∈ Finset.range (n + 1), (w + m)⁻¹)
      (fun (w : ℂ) => -(Real.eulerMascheroniConstant : ℂ) +
        ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (w + m)⁻¹)) atTop s := by
    refine ((tendsto_log_sub_harmonic_sub_inv.tendstoUniformlyOn_const s).add hM1).congr ?_
    filter_upwards with n w _
    simp only [Pi.add_apply]
    rw [Finset.sum_sub_distrib, ← cast_harmonic (K := ℂ) (n + 1)]
    push_cast [harmonic_succ]
    ring
  have hptw : ∀ x : ℂ, x ∈ s →
      Tendsto (fun n => logGammaSeq x n) atTop (𝓝 (limUnder atTop (logGammaSeq x))) :=
    fun x hx => (cauchySeq_logGammaSeq (hre_pos x hx)).tendsto_limUnder
  have hkey : HasDerivAt (fun w => limUnder atTop (logGammaSeq w))
      (-(Real.eulerMascheroniConstant : ℂ) + ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (z₀ + m)⁻¹)) z₀ :=
    hasDerivAt_of_tendstoUniformlyOn hs_open hF'
      (Filter.Eventually.of_forall fun n x hx => hasDerivAt_logGammaSeq (hre_pos x hx) n)
      hptw hz₀s
  have hEq : ∀ w ∈ s, exp (limUnder atTop (logGammaSeq w)) = Gamma w := fun w hw =>
    tendsto_nhds_unique (((continuous_exp.tendsto _).comp (hptw w hw)).congr' <| by
      filter_upwards [eventually_ne_atTop 0] with n hn
      exact exp_logGammaSeq (hre_pos w hw) hn) (GammaSeq_tendsto_Gamma w)
  have hGd : HasDerivAt Gamma (Gamma z₀ * (-(Real.eulerMascheroniConstant : ℂ) +
      ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (z₀ + m)⁻¹))) z₀ :=
    (hEq z₀ hz₀s ▸ hkey.cexp).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hs_open.mem_nhds hz₀s) fun w hw => (hEq w hw).symm)
  have hdig : digamma z₀ = -(Real.eulerMascheroniConstant : ℂ) +
      ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (z₀ + m)⁻¹) := by
    rw [digamma_def, logDeriv_apply, hGd.deriv,
      mul_div_cancel_left₀ _ (Gamma_ne_zero (ne_neg_natCast_of_re_pos hz₀))]
  have hsm : Summable (fun m : ℕ => ((m : ℂ) + 1)⁻¹ - (z₀ + m)⁻¹) :=
    Summable.of_norm_bounded hu fun m =>
      norm_inv_add_one_sub_inv_le ha ha1 haz.le hz₀R.le m
  exact (by rw [hdig]; ring : ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (z₀ + m)⁻¹) =
    digamma z₀ + Real.eulerMascheroniConstant) ▸ hsm.hasSum

/-! ## The main statements -/

/-- The series representation of the digamma function ([DLMF], §5.7(ii), eq. (5.7.6)): for `z`
away from the poles of `Complex.Gamma`, the series `∑ (1 / (n + 1) - 1 / (n + z))` sums to
`Complex.digamma z + Real.eulerMascheroniConstant`. -/
theorem hasSum_digamma {z : ℂ} (hz : ∀ n : ℕ, z ≠ -n) :
    HasSum (fun n : ℕ => 1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + z))
      (digamma z + Real.eulerMascheroniConstant) := by
  suffices h : HasSum (fun m : ℕ => ((m : ℂ) + 1)⁻¹ - (z + m)⁻¹)
      (digamma z + Real.eulerMascheroniConstant) by
    convert h using 1
    funext m
    rw [one_div, one_div, add_comm (m : ℂ) z]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, -(N : ℝ) < z.re :=
    ⟨⌈-z.re⌉₊ + 1, by
      have := Nat.le_ceil (-z.re)
      rw [Nat.cast_add_one]
      linarith⟩
  induction N generalizing z with
  | zero => exact hasSum_digamma_of_re_pos (by simpa using hN)
  | succ N ih =>
    by_cases hcase : -(N : ℝ) < z.re
    · exact ih hz hcase
    · have hz1 : ∀ n : ℕ, z + 1 ≠ -(n : ℂ) := fun n hcon =>
        hz (n + 1) (by
          push_cast
          linear_combination hcon)
      have hre1 : -(N : ℝ) < (z + 1).re := by
        rw [add_re, one_re]
        rw [Nat.cast_add_one] at hN
        linarith
      have hih := ih hz1 hre1
      rw [digamma_apply_add_one z hz] at hih
      have hnorm_lb : ∀ n : ℕ, (n : ℝ) - ‖z‖ ≤ ‖z + n‖ := fun n => by
        simpa [sub_neg_eq_add, add_comm (n : ℂ) z] using norm_sub_norm_le (n : ℂ) (-z)
      have ha0 : Tendsto (fun n : ℕ => (z + (n : ℂ))⁻¹) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        simp only [norm_inv]
        exact Filter.Tendsto.inv_tendsto_atTop <| tendsto_atTop_mono hnorm_lb <|
          (tendsto_atTop_add_const_right atTop (-‖z‖) tendsto_natCast_atTop_atTop).congr
            fun n => by ring
      have hts : Summable (fun n : ℕ => (z + (n : ℂ))⁻¹ - (z + ((n + 1 : ℕ) : ℂ))⁻¹) := by
        refine Summable.of_norm_bounded_eventually_nat
          (summable_one_div_natCast_add_one_sq.mul_left 4) ?_
        filter_upwards [eventually_ge_atTop ⌈2 * ‖z‖ + 1⌉₊] with n hn
        have hnR : 2 * ‖z‖ + 1 ≤ n := le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
        have hb1 : ((n : ℝ) + 1) / 2 ≤ ‖z + n‖ := le_trans (by linarith) (hnorm_lb n)
        have hb2 : ((n : ℝ) + 1) / 2 ≤ ‖z + ((n + 1 : ℕ) : ℂ)‖ :=
          le_trans (by rw [Nat.cast_add_one]; linarith) (hnorm_lb (n + 1))
        have hid : (z + (n : ℂ))⁻¹ - (z + ((n + 1 : ℕ) : ℂ))⁻¹ =
            ((z + n) * (z + ((n + 1 : ℕ) : ℂ)))⁻¹ := by
          rw [inv_sub_inv (fun h => hz n (by linear_combination h))
            (fun h => hz (n + 1) (by linear_combination h))]
          simp [Nat.cast_add_one]
        rw [hid, norm_inv, norm_mul, show (4 : ℝ) * (1 / ((n : ℝ) + 1) ^ 2) =
          ((((n : ℝ) + 1) / 2) * (((n : ℝ) + 1) / 2))⁻¹ by field_simp; ring]
        gcongr
      have htel := hasSum_sub_succ_of_tendsto_zero ha0 hts
      simp only [Nat.cast_zero, add_zero] at htel
      convert hih.sub htel using 1
      · funext n
        push_cast
        ring
      · ring

/-- The series representation of the digamma function ([DLMF], §5.7(ii), eq. (5.7.6)),
written as an equality:
`Complex.digamma z = -Real.eulerMascheroniConstant + ∑' n, (1 / (n + 1) - 1 / (n + z))`
for `z` avoiding the non-positive integers. -/
theorem digamma_eq_tsum {z : ℂ} (hz : ∀ n : ℕ, z ≠ -n) :
    digamma z = -(Real.eulerMascheroniConstant : ℂ) +
      ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + z)) := by
  rw [(hasSum_digamma hz).tsum_eq]
  ring

/-- The digamma function is complex-differentiable at every point of the open right half-plane. -/
theorem differentiableAt_digamma_of_re_pos {z₀ : ℂ} (hz₀ : 0 < z₀.re) :
    DifferentiableAt ℂ digamma z₀ := by
  let s : Set ℂ := {z : ℂ | 0 < z.re}
  have hs_open : IsOpen s := isOpen_lt continuous_const continuous_re
  have hdiffG : DifferentiableOn ℂ Gamma s := fun z hz =>
    (differentiableAt_Gamma z (ne_neg_natCast_of_re_pos hz)).differentiableWithinAt
  have hdiffD : DifferentiableAt ℂ (deriv Gamma) z₀ :=
    (hdiffG.deriv hs_open).differentiableAt (hs_open.mem_nhds hz₀)
  have heq : digamma = fun z => deriv Gamma z / Gamma z := by
    funext z
    rw [digamma_def, logDeriv_apply]
  rw [heq]
  exact hdiffD.div (differentiableAt_Gamma z₀ (ne_neg_natCast_of_re_pos hz₀))
    (Gamma_ne_zero (ne_neg_natCast_of_re_pos hz₀))

/-- The digamma function is continuous at every point of the open right half-plane. -/
theorem continuousAt_digamma_of_re_pos {z₀ : ℂ} (hz₀ : 0 < z₀.re) :
    ContinuousAt digamma z₀ :=
  (differentiableAt_digamma_of_re_pos hz₀).continuousAt

/-- The digamma function is differentiable on bounded open substrips of the right half-plane. -/
theorem differentiableOn_digamma_of_re_gt_norm_lt {a R : ℝ} (ha : 0 < a) :
    DifferentiableOn ℂ digamma ({z : ℂ | a < z.re} ∩ {z : ℂ | ‖z‖ < R}) :=
  fun _ hz => (differentiableAt_digamma_of_re_pos (ha.trans hz.1)).differentiableWithinAt

/-- The digamma function is continuous on bounded closed substrips of the right half-plane. -/
theorem continuousOn_digamma_of_re_ge_norm_le {a R : ℝ} (ha : 0 < a) :
    ContinuousOn digamma ({z : ℂ | a ≤ z.re} ∩ {z : ℂ | ‖z‖ ≤ R}) :=
  fun _ hz => (continuousAt_digamma_of_re_pos (ha.trans_le hz.1)).continuousWithinAt

/-! ## The growth bound on vertical strips -/

private lemma norm_digammaSeries_head_le {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {z : ℂ}
    (hzc : c ≤ z.re) (N : ℕ) (hNpos : (0 : ℝ) < N) (hNle : (N : ℝ) ≤ |z.im| + 2) :
    ∑ n ∈ Finset.range N, ‖((n : ℂ) + 1)⁻¹ - (z + n)⁻¹‖ ≤
      2 / c + 2 / c * Real.log (|z.im| + 2) := by
  calc ∑ n ∈ Finset.range N, ‖((n : ℂ) + 1)⁻¹ - (z + n)⁻¹‖
      ≤ ∑ n ∈ Finset.range N, 2 / (c * ((n : ℝ) + 1)) :=
        Finset.sum_le_sum fun n _ => norm_inv_add_one_sub_inv_le' hc hc1 hzc n
    _ = 2 / c * ∑ n ∈ Finset.range N, ((n : ℝ) + 1)⁻¹ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ => by rw [← div_div, div_eq_mul_inv]
    _ = 2 / c * ((harmonic N : ℚ) : ℝ) := by rw [← cast_harmonic (K := ℝ) N]
    _ ≤ 2 / c * (1 + Real.log N) :=
        mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) (by positivity)
    _ ≤ 2 / c * (1 + Real.log (|z.im| + 2)) :=
        mul_le_mul_of_nonneg_left (by gcongr) (by positivity)
    _ = 2 / c + 2 / c * Real.log (|z.im| + 2) := by ring

private lemma norm_digammaSeries_tail_le {c b : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {z : ℂ}
    (hzc : c ≤ z.re) (hzb : z.re ≤ b)
    (hnormsum : Summable fun n : ℕ => ‖((n : ℂ) + 1)⁻¹ - (z + n)⁻¹‖)
    (hmaj : Summable fun m : ℕ => (‖z‖ + 1) / (c * ((m : ℝ) + 1) ^ 2))
    {N : ℕ} (hN1 : 1 ≤ N) (hNim : |z.im| ≤ N) :
    ‖∑' i : ℕ, ((((i + N : ℕ) : ℂ) + 1)⁻¹ - (z + (i + N : ℕ))⁻¹)‖ ≤ (b + 2) / c := by
  have hN_key : ‖z‖ + 1 ≤ (b + 2) * N := by
    nlinarith [norm_le_abs_re_add_abs_im z, abs_of_pos (lt_of_lt_of_le hc hzc),
      show (1 : ℝ) ≤ N by exact_mod_cast hN1]
  have hs := (summable_nat_add_iff N).mpr hnormsum
  calc ‖∑' i : ℕ, ((((i + N : ℕ) : ℂ) + 1)⁻¹ - (z + (i + N : ℕ))⁻¹)‖
      ≤ ∑' i : ℕ, (‖z‖ + 1) / (c * (((i + N : ℕ) : ℝ) + 1) ^ 2) :=
        (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum
          (fun i => norm_inv_add_one_sub_inv_le hc hc1 hzc le_rfl (i + N))
          ((summable_nat_add_iff N).mpr hmaj))
    _ = (‖z‖ + 1) / c * ∑' i : ℕ, 1 / (((i + N : ℕ) : ℝ) + 1) ^ 2 :=
        (tsum_congr fun i => (div_div _ _ _).symm.trans (mul_one_div _ _).symm).trans tsum_mul_left
    _ ≤ (‖z‖ + 1) / c * (N : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left (tsum_one_div_natCast_add_add_one_sq_le hN1) (by positivity)
    _ ≤ (b + 2) / c := (mul_div_right_comm _ _ _).symm.trans_le <|
        div_le_div_of_nonneg_right ((mul_inv_le_iff₀ (by positivity)).mpr hN_key) hc.le

/-- The digamma function grows at most logarithmically on vertical strips inside the right
half-plane (capturing the leading-order growth of [DLMF], §5.11(i), eq. (5.11.2)): for any
`a b : ℝ` with `0 < a`, there exists `C > 0` such that
`‖Complex.digamma z‖ ≤ C * Real.log (|z.im| + 2)` whenever `a ≤ z.re ≤ b`. -/
theorem exists_norm_digamma_le_log {a b : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
      ‖digamma z‖ ≤ C * Real.log (|z.im| + 2) := by
  set c : ℝ := min a 1
  have hc : 0 < c := lt_min ha one_pos
  have hc1 : c ≤ 1 := min_le_right _ _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set D : ℝ := |Real.eulerMascheroniConstant| + 2 / c + (|b| + 2) / c
  refine ⟨D / Real.log 2 + 2 / c, by positivity, fun z hza hzb => ?_⟩
  have hre : 0 < z.re := lt_of_lt_of_le ha hza
  have hzc : c ≤ z.re := le_trans (min_le_left _ _) hza
  have hsum := hasSum_digamma_of_re_pos hre
  set N : ℕ := ⌈|z.im|⌉₊ + 1
  have hN1 : 1 ≤ N := Nat.le_add_left 1 _
  have hNim : |z.im| ≤ N := by
    rw [Nat.cast_add_one]
    linarith [Nat.le_ceil |z.im|]
  have hNle : (N : ℝ) ≤ |z.im| + 2 := by
    rw [Nat.cast_add_one]
    linarith [Nat.ceil_lt_add_one (abs_nonneg z.im)]
  set L : ℝ := Real.log (|z.im| + 2)
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith [abs_nonneg z.im])
  have hmaj : Summable (fun m : ℕ => (‖z‖ + 1) / (c * ((m : ℝ) + 1) ^ 2)) :=
    (summable_one_div_natCast_add_one_sq.mul_left ((‖z‖ + 1) / c)).congr fun m => by
      rw [mul_one_div, div_div]
  have hnormsum : Summable (fun n : ℕ => ‖((n : ℂ) + 1)⁻¹ - (z + n)⁻¹‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _)
      (fun n => norm_inv_add_one_sub_inv_le hc hc1 hzc le_rfl n) hmaj
  have hhead := norm_digammaSeries_head_le hc hc1 hzc N (by positivity) hNle
  have htail := norm_digammaSeries_tail_le hc hc1 hzc hzb hnormsum hmaj hN1 hNim
  have h5 : ‖∑' n : ℕ, (((n : ℂ) + 1)⁻¹ - (z + n)⁻¹)‖ ≤ (2 / c + 2 / c * L) + (b + 2) / c := by
    rw [← hsum.summable.sum_add_tsum_nat_add N]
    exact (norm_add_le _ _).trans (_root_.add_le_add ((norm_sum_le _ _).trans hhead) htail)
  have h7 : ‖digamma z‖ ≤ |Real.eulerMascheroniConstant| + ((2 / c + 2 / c * L) + (b + 2) / c) := by
    rw [show digamma z = (∑' n : ℕ, (((n : ℂ) + 1)⁻¹ - (z + n)⁻¹)) -
      (Real.eulerMascheroniConstant : ℂ) by
      rw [hsum.tsum_eq]
      ring]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_real, Real.norm_eq_abs]
    linarith
  have habs : D ≤ D / Real.log 2 * L :=
    (by field_simp : D = D / Real.log 2 * Real.log 2).trans_le
      (mul_le_mul_of_nonneg_left hL2 (div_nonneg (by positivity) hlog2.le))
  have hb_abs : (b + 2) / c ≤ (|b| + 2) / c :=
    div_le_div_of_nonneg_right (add_le_add (le_abs_self b) le_rfl) hc.le
  rw [show (D / Real.log 2 + 2 / c) * L = D / Real.log 2 * L + 2 / c * L by ring]
  linarith

/-- The logarithmic growth bound on vertical strips specialized to `digamma (w / 2)`
([DLMF], §5.11(i), eq. (5.11.2)). -/
theorem exists_norm_digamma_div_two_le_log {a b : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, a ≤ w.re → w.re ≤ b →
      ‖digamma (w / 2)‖ ≤ C * Real.log (|w.im| + 2) := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_digamma_le_log (a := a / 2) (b := b / 2) (by linarith)
  refine ⟨C, hC, fun w hwa hwb => ?_⟩
  have hre2 : (w / 2).re = w.re / 2 := by simp
  have him2 : (w / 2).im = w.im / 2 := by simp
  refine (hbound (w / 2) (by rw [hre2]; linarith) (by rw [hre2]; linarith)).trans ?_
  have him_le : |(w / 2).im| + 2 ≤ |w.im| + 2 := by
    rw [him2, abs_div, show |(2 : ℝ)| = 2 by norm_num]
    linarith [abs_nonneg w.im]
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) him_le) hC.le

end Cslib.ForMathlib.Complex
