/-
Copyright (c) 2026 Matteo Cipollina, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/SpecialFunctions/Gamma/`)

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Gamma bounds in strips and right half-planes

Euler-integral, vertical-strip, Stirling-type right-half-plane, and finite-order bounds for
`Real.Gamma`, `Complex.Gamma`, and Deligne's archimedean factor `Complex.Gammaℝ`.

## Main results

* `Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.le_one_of_mem_Icc`:
  `Real.Gamma x ≤ 1` for `1 ≤ x ≤ 2`.
* `Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.norm_le_Gamma_re`:
  `‖Complex.Gamma z‖ ≤ Real.Gamma z.re` for `0 < z.re` ([DLMF], §5.2.1, §5.6.6).
* `Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.norm_le_one`,
  `Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.norm_sq_le_Gamma_re_sq`,
  `Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.norm_sq_le_norm_sq_Gamma_re`:
  unit-strip and squared comparison bounds for `Complex.Gamma`.
* `Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.norm_le_strip`:
  `‖Complex.Gamma w‖ ≤ 1 / a + √π` for `0 < a ≤ w.re ≤ 1`.
* `Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.norm_bound_re_ge_one`:
  `‖Complex.Gamma s‖ ≤ C * (1 + ‖s‖) ^ (‖s‖ + 1)` for `1 ≤ s.re`.
* `Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.stirling_bound_re_ge_zero`,
  `Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.half_bound_re_ge_zero`,
  `Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.gammaReal_bound_re_ge_zero`:
  Stirling-type bounds `≤ exp (C * ‖s‖ * log (1 + ‖s‖))` for `0 ≤ s.re` and `1 ≤ ‖s‖`.
* `Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.gammaReal_finite_order`:
  `‖Complex.Gammaℝ s‖ ≤ exp (A * ‖s‖ ^ B)` for `0 ≤ s.re` and `1 ≤ ‖s‖` (proved with `B = 2`).

## References

* [DLMF], §5.2(i) Eq. 5.2.1, §5.4(i) Eq. 5.4.6, §5.5(i) Eq. 5.5.1, §5.6(ii) Eq. 5.6.6, and
  §5.11(i)–(ii) for Stirling bounds in the right half-plane.
* Ported, consolidated, and adapted from `GammaBounds.lean` and the `Gamma` submodule
  (`IntegralBounds.lean`, `GammaStirlingAux.lean`, `StripBounds.lean`) in
  [`AlexKontorovich/PrimeNumberTheoremAnd`](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/471f10c8164d59ed782680c5cd5d884e632e43c9)
  (Apache-2.0, commit `471f10c8164d59ed782680c5cd5d884e632e43c9`).
-/

public section

namespace Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma

open Complex Real Set MeasureTheory
open scoped Real BigOperators

/-! ## Euler-integral and convexity bounds on `[1, 2]` and `(0, 1]` -/

private lemma realGamma_le_max_of_mem_Icc {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a < b)
    (hlo : a ≤ x) (hhi : x ≤ b) : Real.Gamma x ≤ max (Real.Gamma a) (Real.Gamma b) := by
  let t : ℝ := (b - x) / (b - a)
  have hba : 0 < b - a := sub_pos.mpr hab
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hhi) hba.le
  have ht1 : t ≤ 1 := (div_le_one hba).mpr (sub_le_sub_left hlo b)
  have hx : x = t * a + (1 - t) * b := by
    dsimp [t]
    field_simp
    ring
  have hconv := Real.convexOn_Gamma.2 ha hb ht0 (sub_nonneg.mpr ht1) (by ring)
  rw [smul_eq_mul, smul_eq_mul, ← hx] at hconv
  calc
    Real.Gamma x ≤ t * Real.Gamma a + (1 - t) * Real.Gamma b := hconv
    _ ≤ t * max (Real.Gamma a) (Real.Gamma b) + (1 - t) * max (Real.Gamma a) (Real.Gamma b) := by
      gcongr
      · exact le_max_left _ _
      · exact le_max_right _ _
    _ = max (Real.Gamma a) (Real.Gamma b) := by ring

/-- For `x ∈ [1, 2]`, `Real.Gamma x ≤ 1` since `Γ(1) = Γ(2) = 1` and `Γ` is convex on `(0, ∞)`. -/
theorem le_one_of_mem_Icc {x : ℝ} (hlo : 1 ≤ x) (hhi : x ≤ 2) : Real.Gamma x ≤ 1 := by
  have h := realGamma_le_max_of_mem_Icc zero_lt_one zero_lt_two one_lt_two hlo hhi
  simpa [Real.Gamma_one, Real.Gamma_two] using h

private lemma le_Gamma_one_half {a : ℝ} (ha_low : 1 / 2 ≤ a) (ha_high : a ≤ 1) :
    Real.Gamma a ≤ Real.Gamma (1 / 2) := by
  have hhalf : 1 ≤ Real.Gamma (1 / 2) := by
    rw [Real.Gamma_one_half_eq, ← Real.sqrt_one, Real.sqrt_le_sqrt_iff Real.pi_pos.le]
    linarith [Real.pi_gt_three]
  have h := realGamma_le_max_of_mem_Icc (by norm_num) zero_lt_one (by norm_num) ha_low ha_high
  rw [Real.Gamma_one, max_eq_left hhalf] at h
  exact h

/-- The Euler integral gives `‖Γ z‖ ≤ Γ (re z)` for `0 < re z` ([DLMF], §5.2.1, §5.6.6). -/
theorem norm_le_Gamma_re {z : ℂ} (hz : 0 < z.re) : ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz, Real.Gamma_eq_integral hz]
  have h_norm_eq : ∀ t ∈ Set.Ioi (0 : ℝ),
      ‖((-t).exp : ℂ) * (t : ℂ) ^ (z - 1)‖ = Real.exp (-t) * t ^ (z.re - 1) := by
    intro t ht
    have hcpow : ‖(t : ℂ) ^ (z - 1)‖ = t ^ (z.re - 1) := by
      simpa using Complex.norm_cpow_eq_rpow_re_of_pos ht (z - 1)
    simp [Complex.norm_exp, hcpow]
  calc
    ‖Complex.GammaIntegral z‖
        ≤ ∫ t in Set.Ioi (0 : ℝ), ‖((-t).exp : ℂ) * (t : ℂ) ^ (z - 1)‖ := by
          unfold Complex.GammaIntegral
          exact norm_integral_le_integral_norm _
    _ = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ (z.re - 1) :=
          setIntegral_congr_fun measurableSet_Ioi h_norm_eq

/-- For `1 ≤ re z ≤ 2`, `‖Γ z‖ ≤ 1`. -/
theorem norm_le_one {z : ℂ} (hlo : 1 ≤ z.re) (hhi : z.re ≤ 2) : ‖Complex.Gamma z‖ ≤ 1 :=
  (norm_le_Gamma_re (by linarith)).trans (le_one_of_mem_Icc hlo hhi)

/-- Squared form of `norm_le_Gamma_re`. -/
theorem norm_sq_le_Gamma_re_sq {z : ℂ} (hz : 0 < z.re) :
    ‖Complex.Gamma z‖ ^ 2 ≤ (Real.Gamma z.re) ^ 2 := by
  have h := norm_le_Gamma_re hz
  have hΓ : 0 ≤ Real.Gamma z.re := (Real.Gamma_pos_of_pos hz).le
  simpa [pow_two] using mul_le_mul h h (norm_nonneg _) hΓ

/-- Squared comparison against the real-axis value at `re z` for `0 < re z`. -/
theorem norm_sq_le_norm_sq_Gamma_re {z : ℂ} (hz : 0 < z.re) :
    ‖Complex.Gamma z‖ ^ 2 ≤ ‖Complex.Gamma z.re‖ ^ 2 := by
  have h := norm_sq_le_Gamma_re_sq hz
  have habs : ‖Complex.Gamma (z.re : ℂ)‖ = Real.Gamma z.re := by
    rw [Complex.Gamma_ofReal z.re, norm_real]
    exact abs_of_pos (Real.Gamma_pos_of_pos hz)
  rwa [habs]

private lemma integrableOn_GammaIntegrand_Ioc_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (a - 1)) (Ioc 0 1) ∧
      IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (a - 1)) (Ioi 1) := by
  refine ⟨(Real.GammaIntegral_convergent ha).mono_set Ioc_subset_Ioi_self,
    (Real.GammaIntegral_convergent ha).mono_set fun x hx => ?_⟩
  exact mem_Ioi.mpr (lt_trans zero_lt_one (mem_Ioi.mp hx))

private lemma integral_GammaIntegrand_eq_Ioc_add_Ioi {a : ℝ} (ha : 0 < a) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (a - 1)) =
      (∫ t in Ioc (0 : ℝ) 1, Real.exp (-t) * t ^ (a - 1)) +
        (∫ t in Ioi (1 : ℝ), Real.exp (-t) * t ^ (a - 1)) := by
  obtain ⟨hIoc, hIoi⟩ := integrableOn_GammaIntegrand_Ioc_Ioi ha
  simpa [Ioc_union_Ioi_eq_Ioi zero_le_one] using
    MeasureTheory.setIntegral_union (Ioc_disjoint_Ioi_same (a := 0) (b := 1))
      measurableSet_Ioi hIoc hIoi

private lemma integral_exp_neg_rpow_Ioi_one_le {a : ℝ} (ha_low : 1 / 2 ≤ a) (ha_high : a ≤ 1) :
    ∫ t in Ioi (1 : ℝ), Real.exp (-t) * t ^ (a - 1) ≤ Real.sqrt Real.pi := by
  have ha_pos : 0 < a := by linarith
  have h_nonneg : (0 : ℝ) ≤ ∫ t in Ioc (0 : ℝ) 1, Real.exp (-t) * t ^ (a - 1) := by
    refine MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun t ht => ?_
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht.1.le _)
  have h_le_Gamma : ∫ t in Ioi (1 : ℝ), Real.exp (-t) * t ^ (a - 1) ≤ Real.Gamma a := by
    rw [Real.Gamma_eq_integral ha_pos, integral_GammaIntegrand_eq_Ioc_add_Ioi ha_pos]
    linarith
  calc
    ∫ t in Ioi (1 : ℝ), Real.exp (-t) * t ^ (a - 1) ≤ Real.Gamma a := h_le_Gamma
    _ ≤ Real.Gamma (1 / 2) := le_Gamma_one_half ha_low ha_high
    _ = Real.sqrt Real.pi := Real.Gamma_one_half_eq

private lemma integral_exp_neg_rpow_Ioi_one_le_of_pos {a : ℝ} (ha_pos : 0 < a) (ha_hi : a ≤ 1) :
    ∫ t in Ioi (1 : ℝ), Real.exp (-t) * t ^ (a - 1) ≤ Real.sqrt Real.pi := by
  by_cases hhalf : (1 / 2 : ℝ) ≤ a
  · exact integral_exp_neg_rpow_Ioi_one_le hhalf ha_hi
  · have h_ae : (fun t : ℝ => Real.exp (-t) * t ^ (a - 1)) ≤ᵐ[volume.restrict (Ioi 1)]
        (fun t : ℝ => Real.exp (-t) * t ^ ((1 / 2 : ℝ) - 1)) := by
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
      have hpow : t ^ (a - 1) ≤ t ^ ((1 / 2 : ℝ) - 1) :=
        Real.rpow_le_rpow_of_exponent_le (le_of_lt ht) (by linarith)
      exact mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
    have hIntL := (integrableOn_GammaIntegrand_Ioc_Ioi ha_pos).2
    have hIntR := (integrableOn_GammaIntegrand_Ioc_Ioi (by norm_num : (0 : ℝ) < 1 / 2)).2
    have hle := MeasureTheory.setIntegral_mono_ae_restrict hIntL hIntR h_ae
    exact hle.trans (integral_exp_neg_rpow_Ioi_one_le le_rfl (by norm_num))

private lemma integral_rpow_Ioc_zero_one {s : ℝ} (hs : 0 < s) :
    ∫ t in Ioc (0 : ℝ) 1, t ^ (s - 1) = 1 / s := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  have h := integral_rpow (a := (0 : ℝ)) (b := (1 : ℝ)) (Or.inl (by linarith : -1 < s - 1))
  simpa [one_rpow, zero_rpow hs.ne', one_div] using h

private lemma integral_GammaIntegrand_Ioc_le {a : ℝ} (ha : 0 < a) :
    ∫ t in Ioc (0 : ℝ) 1, Real.exp (-t) * t ^ (a - 1) ≤ 1 / a := by
  have h_ae : (fun t : ℝ => Real.exp (-t) * t ^ (a - 1)) ≤ᵐ[volume.restrict (Ioc 0 1)]
      (fun t : ℝ => t ^ (a - 1)) := by
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun t ht => ?_)
    have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
    exact mul_le_of_le_one_left (Real.rpow_nonneg ht.1.le _) hexp
  have hIoc1 := (integrableOn_GammaIntegrand_Ioc_Ioi ha).1
  have hIoc2 : IntegrableOn (fun t : ℝ => t ^ (a - 1)) (Ioc 0 1) := by
    have hInt : IntervalIntegrable (fun t : ℝ => t ^ (a - 1)) volume 0 1 := by
      simpa using intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < a - 1)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hInt
  exact (MeasureTheory.setIntegral_mono_ae_restrict hIoc1 hIoc2 h_ae).trans_eq
    (integral_rpow_Ioc_zero_one ha)

/-- Vertical-strip bound: when `0 < a ≤ w.re ≤ 1`, we have `‖Γ(w)‖ ≤ 1 / a + √π`. -/
theorem norm_le_strip {w : ℂ} {a : ℝ} (ha : 0 < a) (hw_lo : a ≤ w.re) (hw_hi : w.re ≤ 1) :
    ‖Complex.Gamma w‖ ≤ 1 / a + Real.sqrt Real.pi := by
  have hw_pos : 0 < w.re := ha.trans_le hw_lo
  have h_main : ‖Complex.Gamma w‖ ≤ 1 / w.re + Real.sqrt Real.pi := by
    calc
      ‖Complex.Gamma w‖ ≤ Real.Gamma w.re := norm_le_Gamma_re hw_pos
      _ = (∫ t in Ioc (0 : ℝ) 1, Real.exp (-t) * t ^ (w.re - 1)) +
            (∫ t in Ioi (1 : ℝ), Real.exp (-t) * t ^ (w.re - 1)) := by
          rw [Real.Gamma_eq_integral hw_pos, integral_GammaIntegrand_eq_Ioc_add_Ioi hw_pos]
      _ ≤ 1 / w.re + Real.sqrt Real.pi :=
          add_le_add (integral_GammaIntegrand_Ioc_le hw_pos)
            (integral_exp_neg_rpow_Ioi_one_le_of_pos hw_pos hw_hi)
  exact h_main.trans (add_le_add_left (one_div_le_one_div_of_le ha hw_lo) _)

/-! ## Right-half-plane shifting and Stirling-type bounds -/

private lemma norm_sub_real_le {s : ℂ} {a : ℝ} (ha_pos : 0 < a) (ha_lt : a < s.re) :
    ‖s - a‖ ≤ ‖s‖ := by
  have h1 : Complex.normSq (s - a) ≤ Complex.normSq s := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
      Complex.ofReal_im, sub_zero]
    nlinarith [sq_nonneg s.im]
  rw [← Complex.norm_mul_self_eq_normSq] at h1
  simpa [Complex.normSq_eq_norm_sq, sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)] using
    Real.sqrt_le_sqrt h1

private lemma prod_norm_le_pow {s : ℂ} {m : ℕ} (h : ∀ k < m, (k : ℝ) + 1 < s.re) :
    ‖∏ k ∈ Finset.range m, (s - 1 - k)‖ ≤ ‖s‖ ^ m := by
  calc
    ‖∏ k ∈ Finset.range m, (s - 1 - k)‖
        = ∏ k ∈ Finset.range m, ‖s - 1 - k‖ := norm_prod _ _
    _ ≤ ∏ _k ∈ Finset.range m, ‖s‖ := by
        refine Finset.prod_le_prod₀ (fun k _ => norm_nonneg _) fun k hk => ?_
        have hk' := h k (Finset.mem_range.mp hk)
        rw [show s - 1 - (k : ℂ) = s - ((1 + k : ℝ) : ℂ) by push_cast; ring]
        exact norm_sub_real_le (s := s) (a := (1 + k : ℝ)) (by positivity) (by linarith)
    _ = ‖s‖ ^ m := by rw [Finset.prod_const, Finset.card_range]

private lemma Gamma_iterate {s : ℂ} {n : ℕ} (hs : ∀ k < n, s - 1 - k ≠ 0) :
    Complex.Gamma s = Complex.Gamma (s - n) * ∏ k ∈ Finset.range n, (s - 1 - k) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have h_prev : ∀ k < m, s - 1 - k ≠ 0 := fun k hk => hs k (Nat.lt_succ_of_lt hk)
    have h_curr : s - 1 - m ≠ 0 := hs m (Nat.lt_succ_self m)
    have h_ne : s - m - 1 ≠ 0 := by convert h_curr using 1; ring
    have h_func : Complex.Gamma (s - m) = (s - m - 1) * Complex.Gamma (s - m - 1) := by
      simpa only [sub_add_cancel] using Complex.Gamma_add_one (s - m - 1) h_ne
    have h_cast : s - ↑(m + 1) = s - m - 1 := by
      simp only [Nat.cast_add, Nat.cast_one]
      ring
    rw [ih h_prev, h_func, Finset.prod_range_succ, h_cast]
    ring

/-- For `re s ≥ 1`, `‖Γ(s)‖` is bounded by `(1 + ‖s‖) ^ (‖s‖ + 1)` (stated with `C > 0`). -/
theorem norm_bound_re_ge_one :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 ≤ s.re → ‖Complex.Gamma s‖ ≤ C * (1 + ‖s‖) ^ (‖s‖ + 1) := by
  refine ⟨1, zero_lt_one, fun s hs_re => ?_⟩
  let m : ℕ := ⌊s.re⌋₊ - 1
  have h_floor_ge1 : 1 ≤ ⌊s.re⌋₊ := Nat.le_floor (by exact_mod_cast hs_re)
  have h_floor_le : (⌊s.re⌋₊ : ℝ) ≤ s.re := Nat.floor_le (by linarith)
  have h_floor_gt : s.re < (⌊s.re⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one s.re
  have hm_eq : (m : ℝ) = (⌊s.re⌋₊ : ℝ) - 1 := by
    simp [m, Nat.cast_sub h_floor_ge1, Nat.cast_one]
  have h_k_bound : ∀ k < m, (k : ℝ) + 1 < s.re := fun k hk => by
    have hk' : (k : ℝ) + 1 ≤ (m : ℝ) := by
      have hnat : ((k + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.lt_iff_add_one_le.mp hk)
      simpa [Nat.cast_add, Nat.cast_one] using hnat
    linarith
  have hs_nonzero : ∀ k < m, s - 1 - (k : ℂ) ≠ 0 := fun k hk hk0 => by
    have hre : (s - 1 - (k : ℂ)).re = 0 := by simp [hk0]
    simp only [Complex.sub_re, Complex.one_re, Complex.natCast_re] at hre
    linarith [h_k_bound k hk]
  have h_gamma_base : ‖Complex.Gamma (s - (m : ℂ))‖ ≤ 1 := by
    refine norm_le_one ?_ ?_ <;> simp only [Complex.sub_re, Complex.natCast_re, hm_eq] <;> linarith
  have hΓ_le_pow : ‖Complex.Gamma s‖ ≤ ‖s‖ ^ m := by
    rw [Gamma_iterate hs_nonzero, norm_mul]
    calc
      ‖Complex.Gamma (s - m)‖ * ‖∏ k ∈ Finset.range m, (s - 1 - k)‖
          ≤ 1 * ‖s‖ ^ m :=
            mul_le_mul h_gamma_base (prod_norm_le_pow h_k_bound) (norm_nonneg _) zero_le_one
      _ = ‖s‖ ^ m := one_mul _
  have hm_le : (m : ℝ) ≤ ‖s‖ + 1 := by
    have : (m : ℝ) ≤ s.re := by linarith
    exact this.trans ((Complex.re_le_norm s).trans (by linarith))
  have hpow_le : ‖s‖ ^ m ≤ (1 + ‖s‖) ^ (‖s‖ + 1) := by
    rw [← Real.rpow_natCast]
    calc
      ‖s‖ ^ (m : ℝ) ≤ (1 + ‖s‖) ^ (m : ℝ) :=
        Real.rpow_le_rpow (norm_nonneg _) (by linarith) (Nat.cast_nonneg m)
      _ ≤ (1 + ‖s‖) ^ (‖s‖ + 1) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg s]) hm_le
  simpa [one_mul] using hΓ_le_pow.trans hpow_le

private lemma log_one_add_ge_log_two {x : ℝ} (hx : 1 ≤ x) : Real.log 2 ≤ Real.log (1 + x) :=
  Real.log_le_log zero_lt_two (by linarith)

private lemma log_two_le_mul_log_one_add {x : ℝ} (hx : 1 ≤ x) :
    Real.log 2 ≤ x * Real.log (1 + x) := by
  have hlog2_pos : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  calc
    Real.log 2 = 1 * Real.log 2 := (one_mul _).symm
    _ ≤ x * Real.log 2 := mul_le_mul_of_nonneg_right hx hlog2_pos
    _ ≤ x * Real.log (1 + x) := mul_le_mul_of_nonneg_left (log_one_add_ge_log_two hx) (by linarith)

private lemma log_one_add_le_log_mul_add_log {x y c : ℝ} (hc : 0 < c)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 1 + x ≤ c * (1 + y)) :
    Real.log (1 + x) ≤ Real.log c + Real.log (1 + y) := by
  have hlog := Real.log_le_log (by linarith) hxy
  rwa [Real.log_mul hc.ne' (by linarith)] at hlog

private lemma norm_mul_log_shift_add_one_bound {s : ℂ} (hs : 1 ≤ ‖s‖) :
    ‖s + 1‖ * Real.log (1 + ‖s + 1‖) ≤ 4 * (‖s‖ * Real.log (1 + ‖s‖)) := by
  have h1 : ‖s + 1‖ ≤ 2 * ‖s‖ := by
    have hadd : ‖s + 1‖ ≤ ‖s‖ + 1 := by simpa using norm_add_le s (1 : ℂ)
    linarith
  have hlog : Real.log (1 + ‖s + 1‖) ≤ 2 * Real.log (1 + ‖s‖) := by
    have h := log_one_add_le_log_mul_add_log zero_lt_two (norm_nonneg (s + 1)) (norm_nonneg s)
      (by linarith)
    linarith [log_one_add_ge_log_two hs]
  have hlog_nn : 0 ≤ Real.log (1 + ‖s + 1‖) := Real.log_nonneg (by linarith [norm_nonneg (s + 1)])
  calc
    ‖s + 1‖ * Real.log (1 + ‖s + 1‖) ≤ (2 * ‖s‖) * Real.log (1 + ‖s + 1‖) :=
      mul_le_mul_of_nonneg_right h1 hlog_nn
    _ ≤ (2 * ‖s‖) * (2 * Real.log (1 + ‖s‖)) := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = 4 * (‖s‖ * Real.log (1 + ‖s‖)) := by ring

private noncomputable def halfShiftLogConst : ℝ := (3 / 2 : ℝ) * (Real.log 3 / Real.log 2 + 1)

private lemma halfShiftLogConst_pos : 0 < halfShiftLogConst := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  dsimp [halfShiftLogConst]
  positivity

private lemma norm_mul_log_shift_half_bound {s : ℂ} (hs : 1 ≤ ‖s‖) :
    ‖s / 2 + 1‖ * Real.log (1 + ‖s / 2 + 1‖) ≤
      halfShiftLogConst * (‖s‖ * Real.log (1 + ‖s‖)) := by
  have h1 : ‖s / 2 + 1‖ ≤ (3 / 2 : ℝ) * ‖s‖ := by
    have hadd : ‖s / 2 + 1‖ ≤ ‖s‖ / 2 + 1 := by
      simpa using norm_add_le (s / 2) (1 : ℂ)
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_nn : 0 ≤ Real.log 3 := (Real.log_pos (by norm_num : (1 : ℝ) < 3)).le
  have hlog3_le : Real.log 3 ≤ (Real.log 3 / Real.log 2) * Real.log (1 + ‖s‖) := by
    have h := mul_le_mul_of_nonneg_left (log_one_add_ge_log_two hs)
      (div_nonneg hlog3_nn hlog2_pos.le)
    rwa [div_mul_cancel₀ _ hlog2_pos.ne'] at h
  have hlog : Real.log (1 + ‖s / 2 + 1‖) ≤ (Real.log 3 / Real.log 2 + 1) * Real.log (1 + ‖s‖) := by
    have h := log_one_add_le_log_mul_add_log (by norm_num : (0 : ℝ) < 3)
      (norm_nonneg (s / 2 + 1)) (norm_nonneg s) (by linarith)
    linarith
  have hlog_nn : 0 ≤ Real.log (1 + ‖s / 2 + 1‖) :=
    Real.log_nonneg (by linarith [norm_nonneg (s / 2 + 1)])
  calc
    ‖s / 2 + 1‖ * Real.log (1 + ‖s / 2 + 1‖)
        ≤ ((3 / 2 : ℝ) * ‖s‖) * Real.log (1 + ‖s / 2 + 1‖) :=
          mul_le_mul_of_nonneg_right h1 hlog_nn
    _ ≤ ((3 / 2 : ℝ) * ‖s‖) * ((Real.log 3 / Real.log 2 + 1) * Real.log (1 + ‖s‖)) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = halfShiftLogConst * (‖s‖ * Real.log (1 + ‖s‖)) := by
          dsimp [halfShiftLogConst]
          ring

private lemma norm_Gamma_le_two_mul_norm_Gamma_add_one {z : ℂ} (hz : z ≠ 0)
    (hz_lb : (1 / 2 : ℝ) ≤ ‖z‖) : ‖Complex.Gamma z‖ ≤ 2 * ‖Complex.Gamma (z + 1)‖ := by
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (by norm_num) hz_lb
  have hinv : (‖z‖)⁻¹ ≤ (2 : ℝ) := by
    simpa [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hz_lb
  have hnorm_eq : ‖Complex.Gamma z‖ = ‖Complex.Gamma (z + 1)‖ * ‖z‖⁻¹ := by
    rw [Complex.Gamma_add_one z hz, norm_mul, mul_comm ‖z‖ _, mul_inv_cancel_right₀ hz_pos.ne']
  rw [hnorm_eq, mul_comm 2 _]
  exact mul_le_mul_of_nonneg_left hinv (norm_nonneg _)

private theorem stirling_bound_re_ge_one :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 1 ≤ z.re →
      ‖Complex.Gamma z‖ ≤ Real.exp (C * ‖z‖ * Real.log (1 + ‖z‖)) := by
  rcases norm_bound_re_ge_one with ⟨C₁, hC₁_pos, hC₁⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K : ℝ := |Real.log C₁| + 1
  have hK_pos : 0 < K := by positivity
  let Cbase : ℝ := K / Real.log 2 + 2
  refine ⟨Cbase, by positivity, fun z hz_re => ?_⟩
  have hz_norm : (1 : ℝ) ≤ ‖z‖ := hz_re.trans (Complex.re_le_norm z)
  have hL_nn : 0 ≤ Real.log (1 + ‖z‖) := Real.log_nonneg (by linarith [norm_nonneg z])
  have hC₁_exp : C₁ ≤ Real.exp K := by
    have hlog : Real.log C₁ ≤ K := (le_abs_self _).trans (by dsimp [K]; linarith)
    simpa [Real.exp_log hC₁_pos] using Real.exp_le_exp.mpr hlog
  have hK_le : K ≤ (K / Real.log 2) * (‖z‖ * Real.log (1 + ‖z‖)) := by
    have h := mul_le_mul_of_nonneg_left (log_two_le_mul_log_one_add hz_norm)
      (div_nonneg hK_pos.le hlog2_pos.le)
    rwa [div_mul_cancel₀ _ hlog2_pos.ne'] at h
  have hlin : Real.log (1 + ‖z‖) * (‖z‖ + 1) ≤ 2 * (‖z‖ * Real.log (1 + ‖z‖)) := by
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : ‖z‖ + 1 ≤ 2 * ‖z‖) hL_nn]
  calc
    ‖Complex.Gamma z‖ ≤ C₁ * (1 + ‖z‖) ^ (‖z‖ + 1) := hC₁ z hz_re
    _ ≤ Real.exp K * Real.exp (Real.log (1 + ‖z‖) * (‖z‖ + 1)) := by
        rw [Real.rpow_def_of_pos (by linarith [norm_nonneg z])]
        exact mul_le_mul_of_nonneg_right hC₁_exp (Real.exp_pos _).le
    _ = Real.exp (K + Real.log (1 + ‖z‖) * (‖z‖ + 1)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (Cbase * ‖z‖ * Real.log (1 + ‖z‖)) := by
        refine Real.exp_le_exp.mpr ?_
        have hCbase : K + Real.log (1 + ‖z‖) * (‖z‖ + 1) ≤
            (K / Real.log 2 + 2) * (‖z‖ * Real.log (1 + ‖z‖)) := by linarith
        simpa [Cbase, mul_assoc] using hCbase

/-- **Stirling-type upper bound for `Re(s) ≥ 0` and `‖s‖ ≥ 1`** ([DLMF], §5.11):
there exists `C > 0` such that `‖Γ(s)‖ ≤ exp (C · ‖s‖ · log (1 + ‖s‖))`. -/
theorem stirling_bound_re_ge_zero :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 0 ≤ s.re → 1 ≤ ‖s‖ →
      ‖Complex.Gamma s‖ ≤ Real.exp (C * ‖s‖ * Real.log (1 + ‖s‖)) := by
  rcases stirling_bound_re_ge_one with ⟨Cbase, hCbase_pos, h_re_ge_one⟩
  refine ⟨4 * Cbase, by positivity, fun s hs_re hs_norm => ?_⟩
  by_cases hs_ge_one : 1 ≤ s.re
  · refine (h_re_ge_one s hs_ge_one).trans (Real.exp_le_exp.mpr ?_)
    have hmul_nn : 0 ≤ ‖s‖ * Real.log (1 + ‖s‖) :=
      mul_nonneg (norm_nonneg _) (Real.log_nonneg (by linarith [norm_nonneg s]))
    have h := mul_le_mul_of_nonneg_right (by linarith : Cbase ≤ 4 * Cbase) hmul_nn
    simpa [mul_assoc] using h
  · have hdiv : ‖Complex.Gamma s‖ ≤ ‖Complex.Gamma (s + 1)‖ :=
      Complex.norm_Gamma_le_norm_Gamma_add_one hs_norm
    have hG1 := h_re_ge_one (s + 1) (by simp only [Complex.add_re, Complex.one_re]; linarith)
    refine (hdiv.trans hG1).trans (Real.exp_le_exp.mpr ?_)
    have hCshift := mul_le_mul_of_nonneg_left (norm_mul_log_shift_add_one_bound hs_norm)
      hCbase_pos.le
    simpa [mul_assoc, mul_left_comm, mul_comm] using hCshift

/-- Stirling-type bound specialized to `Γ(s / 2)` for `re s ≥ 0` and `1 ≤ ‖s‖`. -/
theorem half_bound_re_ge_zero :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 0 ≤ s.re → 1 ≤ ‖s‖ →
      ‖Complex.Gamma (s / 2)‖ ≤ Real.exp (C * ‖s‖ * Real.log (1 + ‖s‖)) := by
  rcases stirling_bound_re_ge_zero with ⟨C₀, hC₀_pos, hC₀⟩
  let A : ℝ := halfShiftLogConst
  have hA_pos : 0 < A := halfShiftLogConst_pos
  refine ⟨1 + C₀ * A, by positivity, fun s hs_re hs_norm => ?_⟩
  have hs0 : s ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le one_pos hs_norm)
  have hs2_lb : (1 / 2 : ℝ) ≤ ‖s / 2‖ := by
    simpa [norm_div, Complex.norm_ofNat] using (by linarith : (1 / 2 : ℝ) ≤ ‖s‖ / 2)
  have hdiv := norm_Gamma_le_two_mul_norm_Gamma_add_one (div_ne_zero hs0 two_ne_zero) hs2_lb
  have hz_re : 1 ≤ (s / 2 + 1).re := by
    simpa using add_le_add_right (div_nonneg hs_re zero_le_two) 1
  have hΓz := hC₀ (s / 2 + 1) (by linarith) (hz_re.trans (Complex.re_le_norm _))
  have hprod_w : ‖s / 2 + 1‖ * Real.log (1 + ‖s / 2 + 1‖) ≤ A * (‖s‖ * Real.log (1 + ‖s‖)) :=
    norm_mul_log_shift_half_bound hs_norm
  have hexp_le : Real.log 2 + C₀ * ‖s / 2 + 1‖ * Real.log (1 + ‖s / 2 + 1‖) ≤
      (1 + C₀ * A) * ‖s‖ * Real.log (1 + ‖s‖) := by
    have hA_term := mul_le_mul_of_nonneg_left hprod_w hC₀_pos.le
    have hlog2 := log_two_le_mul_log_one_add hs_norm
    nlinarith
  calc
    ‖Complex.Gamma (s / 2)‖
        ≤ 2 * Real.exp (C₀ * ‖s / 2 + 1‖ * Real.log (1 + ‖s / 2 + 1‖)) :=
          hdiv.trans (mul_le_mul_of_nonneg_left hΓz zero_le_two)
    _ = Real.exp (Real.log 2 + C₀ * ‖s / 2 + 1‖ * Real.log (1 + ‖s / 2 + 1‖)) := by
      rw [Real.exp_add, Real.exp_log zero_lt_two]
    _ ≤ Real.exp ((1 + C₀ * A) * ‖s‖ * Real.log (1 + ‖s‖)) := Real.exp_le_exp.mpr hexp_le

private lemma norm_cpow_pi_neg_half_le_one {s : ℂ} (hs : 0 ≤ s.re) :
    ‖(Real.pi : ℂ) ^ (-s / 2)‖ ≤ 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  have hpi_ge : (1 : ℝ) ≤ Real.pi := le_of_lt (by linarith [Real.pi_gt_three])
  have h_re : (-s / 2).re ≤ 0 := by simp; linarith
  exact Real.rpow_le_one_of_one_le_of_nonpos hpi_ge h_re

/-- Stirling-type bound for Deligne's archimedean factor `Complex.Gammaℝ s = π^{-s/2} Γ(s/2)`
on `0 ≤ s.re` and `1 ≤ ‖s‖`. -/
theorem gammaReal_bound_re_ge_zero :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 0 ≤ s.re → 1 ≤ ‖s‖ →
      ‖Complex.Gammaℝ s‖ ≤ Real.exp (C * ‖s‖ * Real.log (1 + ‖s‖)) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := half_bound_re_ge_zero
  refine ⟨C₁, hC₁_pos, fun s hs_re hs_norm => ?_⟩
  rw [Complex.Gammaℝ_def]
  calc
    ‖(Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2)‖
        ≤ ‖(Real.pi : ℂ) ^ (-s / 2)‖ * ‖Complex.Gamma (s / 2)‖ := norm_mul_le _ _
    _ ≤ 1 * Real.exp (C₁ * ‖s‖ * Real.log (1 + ‖s‖)) :=
        mul_le_mul (norm_cpow_pi_neg_half_le_one hs_re) (hC₁ s hs_re hs_norm)
          (norm_nonneg _) zero_le_one
    _ = Real.exp (C₁ * ‖s‖ * Real.log (1 + ‖s‖)) := one_mul _

/-- Finite-order bound for `Complex.Gammaℝ` in the right half-plane `0 ≤ s.re`, `1 ≤ ‖s‖`
(established here with `B = 2` from `gammaReal_bound_re_ge_zero` and `log (1 + ‖s‖) ≤ ‖s‖`). -/
theorem gammaReal_finite_order :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ s : ℂ, 0 ≤ s.re → 1 ≤ ‖s‖ →
      ‖Complex.Gammaℝ s‖ ≤ Real.exp (A * ‖s‖ ^ B) := by
  obtain ⟨C, hC_pos, hC⟩ := gammaReal_bound_re_ge_zero
  refine ⟨C, 2, hC_pos, two_pos, fun s hs_re hs_norm => ?_⟩
  refine (hC s hs_re hs_norm).trans (Real.exp_le_exp.mpr ?_)
  have h_log : Real.log (1 + ‖s‖) ≤ ‖s‖ :=
    (Real.log_le_iff_le_exp (by linarith [norm_nonneg s])).mpr
      (by linarith [Real.add_one_le_exp ‖s‖])
  have hstep : C * ‖s‖ * Real.log (1 + ‖s‖) ≤ C * ‖s‖ * ‖s‖ :=
    mul_le_mul_of_nonneg_left h_log (mul_nonneg hC_pos.le (norm_nonneg s))
  simpa [sq, mul_assoc, Real.rpow_two] using hstep

end Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma
