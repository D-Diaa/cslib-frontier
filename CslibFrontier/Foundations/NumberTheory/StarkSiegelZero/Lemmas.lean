/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogDivLogLog
public import CslibFrontier.Foundations.Analysis.Complex.HadamardFactorization
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma

import CslibFrontier.Foundations.Analysis.SpecialFunctions.Gamma.DigammaSeries
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Stark (1974) Lemmas 1 and 2: General Completed L-Function Bounds

This module formalizes Lemmas 1 and 2 of H. M. Stark's *Some Effective Cases of the Brauer–Siegel
Theorem* ([Stark1974], Section 2, pp. 136–139, Eqs. (5)–(7)) for general completed entire
`L`-functions of order at most one satisfying the functional equation `g(1 - s) = g(s)`.

## Main definitions

* `Cslib.NumberTheory.StarkSiegelZero.CompletedLData`: bundled hypotheses of [Stark1974] Lemma 1
  for `g(s) = α^(s/2) Γ(s/2)^a Γ((s+1)/2)^b Γ(s)^c f(s)`.
* `Cslib.NumberTheory.StarkSiegelZero.starkZeroRegion`: the exceptional-zero box
  `S = {s = σ + i t | 1 - σ ≤ (4 log d)⁻¹, |t| ≤ (4 log d)⁻¹}`.
* `Cslib.NumberTheory.StarkSiegelZero.starkConst`: Stark's explicit computable constant
  `c₃(c₁, c₂) = exp (21 / 8 + c₁ / 2 - (c₂ / 8) * (Γ'(1/2) / Γ(1/2)))` ([Stark1974], Eq. (7)).
* `Cslib.NumberTheory.StarkSiegelZero.starkZeroFactor`: the damping factor
  `E = (1 - β₀) / (σ₀ - β₀)` if `f` vanishes in `starkZeroRegion d`, and `1` otherwise.

## Main results

* `Cslib.NumberTheory.StarkSiegelZero.stark_lemma_one`: [Stark1974], Section 2, Lemma 1, Eq. (5)
  (pp. 136–137).
* `Cslib.NumberTheory.StarkSiegelZero.stark_exceptional_zero_is_real`: any zero of `D.f` in
  `starkZeroRegion d` when unique there is real and lies in `(0, 1)`.
* `Cslib.NumberTheory.StarkSiegelZero.stark_lemma_two`: [Stark1974], Section 2, Lemma 2,
  Eqs. (6)–(7) (pp. 137–139).

## References

* [H. M. Stark, *Some Effective Cases of the Brauer–Siegel Theorem*, Invent. Math. 23 (1974),
  135–152][Stark1974]
-/

public section

noncomputable section

namespace Cslib.NumberTheory.StarkSiegelZero

open Complex Filter Set Topology
open Cslib.ForMathlib.Complex
open scoped BigOperators Real

/-! ## Real-axis digamma monotonicity and negativity on `(0, 5/4]` -/

private lemma ne_neg_natCast_of_re_pos {z : ℂ} (hz : 0 < z.re) (m : ℕ) : z ≠ -(m : ℂ) := by
  intro h
  have hre : z.re = -(m : ℝ) := by simpa using congrArg Complex.re h
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma ne_neg_natCast_of_pos {x : ℝ} (hx : 0 < x) (m : ℕ) : (x : ℂ) ≠ -(m : ℂ) :=
  ne_neg_natCast_of_re_pos (by simpa using hx) m

private lemma re_digamma_of_pos {x : ℝ} (hx : 0 < x) :
    Complex.digamma (x : ℂ) = ((deriv Real.Gamma x / Real.Gamma x : ℝ) : ℂ) := by
  have hne : ∀ m : ℕ, (x : ℂ) ≠ -(m : ℂ) := ne_neg_natCast_of_pos hx
  have hC : HasDerivAt (fun t : ℝ => Complex.Gamma (t : ℂ)) (deriv Complex.Gamma (x : ℂ)) x :=
    (Complex.differentiableAt_Gamma (x : ℂ) hne).hasDerivAt.comp_ofReal
  have hR : HasDerivAt (fun t : ℝ => ((Real.Gamma t : ℝ) : ℂ))
      ((deriv Real.Gamma x : ℝ) : ℂ) x :=
    (Real.differentiableAt_Gamma fun m h => hne m (by exact_mod_cast h)).hasDerivAt.ofReal_comp
  have hfun : (fun t : ℝ => Complex.Gamma (t : ℂ)) = (fun t : ℝ => ((Real.Gamma t : ℝ) : ℂ)) :=
    funext Complex.Gamma_ofReal
  have hd : deriv Complex.Gamma (x : ℂ) = ((deriv Real.Gamma x : ℝ) : ℂ) :=
    hC.unique (hfun ▸ hR)
  rw [Complex.digamma_def, logDeriv_apply, hd, Complex.Gamma_ofReal]
  push_cast
  rfl

private lemma hasSum_real_digamma_of_pos {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + x))
      (deriv Real.Gamma x / Real.Gamma x + Real.eulerMascheroniConstant) := by
  have hC := Complex.reCLM.hasSum (hasSum_digamma (ne_neg_natCast_of_pos hx))
  convert hC using 1
  · ext n
    simp only [Complex.reCLM_apply, Complex.sub_re, one_div]
    rw [show ((n : ℂ) + 1)⁻¹ = (((n : ℝ) + 1)⁻¹ : ℝ) by push_cast; rfl,
      show ((n : ℂ) + (x : ℂ))⁻¹ = (((n : ℝ) + x)⁻¹ : ℝ) by push_cast; rfl,
      Complex.ofReal_re, Complex.ofReal_re]
  · simp [re_digamma_of_pos hx]

private lemma monotoneOn_logDeriv_realGamma :
    MonotoneOn (fun x : ℝ => deriv Real.Gamma x / Real.Gamma x) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hsx := hasSum_real_digamma_of_pos hx
  have hsy := hasSum_real_digamma_of_pos hy
  have hle : ∑' n : ℕ, (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + x)) ≤
      ∑' n : ℕ, (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + y)) := by
    refine hsx.summable.tsum_le_tsum (fun n => ?_) hsy.summable
    have hnx : 0 < (n : ℝ) + x := by linarith [Nat.cast_nonneg (α := ℝ) n, mem_Ioi.mp hx]
    gcongr
  linarith [hsx.tsum_eq, hsy.tsum_eq]

private lemma logDeriv_realGamma_neg_of_le_five_fourths {x : ℝ} (hx : 0 < x) (hx5 : x ≤ 5 / 4) :
    deriv Real.Gamma x / Real.Gamma x < 0 := by
  have hmono : deriv Real.Gamma x / Real.Gamma x ≤
      deriv Real.Gamma (5 / 4) / Real.Gamma (5 / 4) :=
    monotoneOn_logDeriv_realGamma hx (by norm_num) hx5
  suffices h54 : deriv Real.Gamma (5 / 4) / Real.Gamma (5 / 4) < 0 from hmono.trans_lt h54
  have hs := hasSum_real_digamma_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
  have htel : HasSum (fun k : ℕ => 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) 1 := by
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun k => sub_nonneg.mpr ?_) 1).mpr ?_
    · exact one_div_le_one_div_of_le (by positivity) (by linarith)
    · have hpart : ∀ m : ℕ, ∑ k ∈ Finset.range m, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) =
          1 - 1 / ((m : ℝ) + 1) := fun m => by
        simpa [add_assoc, one_add_one_eq_two] using
          Finset.sum_range_sub' (fun k : ℕ => 1 / ((k : ℝ) + 1)) m
      simp_rw [hpart]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop))
  have htail_le : ∑' k : ℕ, (1 / (((k + 1 : ℕ) : ℝ) + 1) - 1 / (((k + 1 : ℕ) : ℝ) + 5 / 4)) ≤
      1 / 4 := by
    have hsm := ((hasSum_nat_add_iff' 1).mpr hs).summable
    have hterm : ∀ k : ℕ,
        1 / (((k + 1 : ℕ) : ℝ) + 1) - 1 / (((k + 1 : ℕ) : ℝ) + 5 / 4) ≤
          (1 / 4 : ℝ) * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) := by
      intro k
      have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      have hL : 1 / (((k + 1 : ℕ) : ℝ) + 1) - 1 / (((k + 1 : ℕ) : ℝ) + 5 / 4) =
          (1 / 4 : ℝ) / (((k : ℝ) + 2) * ((k : ℝ) + 9 / 4)) := by
        push_cast
        have hd1 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
        have hd2 : (k : ℝ) + 1 + 5 / 4 ≠ 0 := by positivity
        rw [div_sub_div _ _ hd1 hd2]
        ring
      have hR : (1 / 4 : ℝ) * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) =
          (1 / 4 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
        have hd1 : (k : ℝ) + 1 ≠ 0 := by positivity
        have hd2 : (k : ℝ) + 2 ≠ 0 := by positivity
        rw [div_sub_div _ _ hd1 hd2]
        ring
      rw [hL, hR]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    have hle := hsm.tsum_le_tsum hterm (htel.summable.mul_left (1 / 4))
    rwa [tsum_mul_left, htel.tsum_eq, mul_one] at hle
  have hsplit := hs.summable.sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one, Nat.cast_zero, zero_add, hs.tsum_eq] at hsplit
  have hgamma := Real.one_half_lt_eulerMascheroniConstant
  linarith

private lemma logDeriv_realGamma_one_half_eq :
    deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2) =
      -2 * Real.log 2 - Real.eulerMascheroniConstant := by
  have h := re_digamma_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by norm_num, Complex.digamma_one_half] at h
  have hlog2 : (Complex.log (2 : ℂ)).re = Real.log 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log (by norm_num),
      Complex.ofReal_re]
  have hre := congrArg Complex.re h
  simpa [hlog2] using hre.symm

/-! ## Completed `L`-function data and symmetries -/

/-- Completed entire `L`-function hypotheses of [Stark1974], Section 2, Lemma 1 (pp. 136–137):
`g(s) = α ^ (s / 2) * Γ(s / 2) ^ a * Γ((s + 1) / 2) ^ b * Γ(s) ^ c * f(s)` on `{s | 0 < s.re}`,
where `f` is entire and positive on `(1, ∞)`, `g` is entire of order at most `1`, `g(1 - s) = g(s)`,
and every zero of `g` lies in `0 < Re ρ < 1`. -/
structure CompletedLData where
  /-- The uncompleted entire function `f`. -/
  f : ℂ → ℂ
  /-- The completed entire function `g`. -/
  g : ℂ → ℂ
  /-- The conductor-like exponential base `α > 0`. -/
  α : ℝ
  /-- Multiplicity `a` of `Γ(s / 2)`. -/
  a : ℕ
  /-- Multiplicity `b` of `Γ((s + 1) / 2)`. -/
  b : ℕ
  /-- Multiplicity `c` of `Γ(s)`. -/
  c : ℕ
  /-- Positivity of `α`. -/
  α_pos : 0 < α
  /-- `f` is entire on `ℂ`. -/
  f_entire : Differentiable ℂ f
  /-- `f(σ)` is real and strictly positive for real `σ > 1`. -/
  f_pos_of_one_lt : ∀ σ : ℝ, 1 < σ → (f σ).im = 0 ∧ 0 < (f σ).re
  /-- Factorization of `g` in terms of `f` and Gamma factors on `{s | 0 < s.re}`. -/
  g_eq_of_re_pos : ∀ s : ℂ, 0 < s.re →
    g s = (α : ℂ) ^ (s / 2) * Complex.Gamma (s / 2) ^ a *
      Complex.Gamma ((s + 1) / 2) ^ b * Complex.Gamma s ^ c * f s
  /-- `g` is entire of order at most `1`. -/
  g_order_one : EntireOfOrderAtMost 1 g
  /-- Functional equation `g(1 - s) = g(s)`. -/
  g_one_sub : ∀ s : ℂ, g (1 - s) = g s
  /-- All zeros of `g` lie in the open critical strip `0 < Re ρ < 1`. -/
  g_zeros_strip : ∀ ρ : ℂ, g ρ = 0 → 0 < ρ.re ∧ ρ.re < 1

namespace CompletedLData

private lemma tendsto_ofReal_add_inv_nat_succ (c : ℝ) :
    Tendsto (fun n : ℕ => ((c + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 (c : ℂ)) := by
  have hR : Tendsto (fun n : ℕ => c + 1 / ((n : ℝ) + 1)) atTop (𝓝 c) := by
    simpa using (tendsto_const_nhds (x := c)).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop))
  exact (Complex.continuous_ofReal.tendsto c).comp hR

private lemma eq_conj_of_real_on_Ioi {h : ℂ → ℂ} (hh : Differentiable ℂ h)
    (hreal : ∀ σ : ℝ, 1 < σ → (h σ).im = 0) (z : ℂ) :
    h (starRingEnd ℂ z) = starRingEnd ℂ (h z) := by
  let hstar : ℂ → ℂ := starRingEnd ℂ ∘ h ∘ starRingEnd ℂ
  have hhstar : Differentiable ℂ hstar := fun w =>
    differentiableAt_conj_conj_iff.mpr (hh (starRingEnd ℂ w))
  have heq : ∀ σ : ℝ, 1 < σ → h (σ : ℂ) = hstar (σ : ℂ) := fun σ hσ => by
    have hconj : starRingEnd ℂ (h (σ : ℂ)) = h (σ : ℂ) :=
      Complex.conj_eq_iff_im.mpr (hreal σ hσ)
    simp [hstar, Function.comp_apply, Complex.conj_ofReal, hconj]
  have heq_fn : h = hstar := by
    have hseq : Tendsto (fun n : ℕ => ((2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ))
        atTop (𝓝[≠] (2 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall fun n => ?_⟩
      · exact tendsto_ofReal_add_inv_nat_succ 2
      · intro h2
        have h2' := congrArg Complex.re h2
        rw [Complex.ofReal_re, show (2 : ℂ).re = 2 from rfl] at h2'
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    have hev : ∀ n : ℕ, h ((2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) =
        hstar ((2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) := fun n =>
      heq (2 + 1 / ((n : ℝ) + 1)) (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
    have hfreq : ∃ᶠ w in 𝓝[≠] (2 : ℂ), h w = hstar w :=
      hseq.frequently (Filter.Eventually.of_forall hev).frequently
    exact AnalyticOnNhd.eq_of_frequently_eq
      (hh.differentiableOn.analyticOnNhd isOpen_univ)
      (hhstar.differentiableOn.analyticOnNhd isOpen_univ) hfreq
  have hzz := congrFun heq_fn (starRingEnd ℂ z)
  simpa [hstar, Function.comp_apply] using hzz

/-- Conjugation symmetry `f (conj z) = conj (f z)` of the uncompleted function `D.f`. -/
theorem f_conj (D : CompletedLData) (z : ℂ) :
    D.f (starRingEnd ℂ z) = starRingEnd ℂ (D.f z) :=
  eq_conj_of_real_on_Ioi D.f_entire (fun σ hσ => (D.f_pos_of_one_lt σ hσ).1) z

/-- Conjugation symmetry `g (conj z) = conj (g z)` of the completed function `D.g`. -/
theorem g_conj (D : CompletedLData) (z : ℂ) :
    D.g (starRingEnd ℂ z) = starRingEnd ℂ (D.g z) := by
  refine eq_conj_of_real_on_Ioi D.g_order_one.differentiable (fun σ hσ => ?_) z
  have hs0 : 0 < ((σ : ℂ)).re := by simpa using zero_lt_one.trans hσ
  rw [D.g_eq_of_re_pos (σ : ℂ) hs0]
  have hα : ((D.α : ℂ) ^ ((σ : ℂ) / 2)).im = 0 := by
    rw [show (σ : ℂ) / 2 = ((σ / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow D.α_pos.le]
    exact Complex.ofReal_im _
  have hΓ1 : (Complex.Gamma ((σ : ℂ) / 2)).im = 0 := by
    rw [show (σ : ℂ) / 2 = ((σ / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal]
    exact Complex.ofReal_im _
  have hΓ2 : (Complex.Gamma (((σ : ℂ) + 1) / 2)).im = 0 := by
    rw [show ((σ : ℂ) + 1) / 2 = (((σ + 1) / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal]
    exact Complex.ofReal_im _
  have hΓ3 : (Complex.Gamma (σ : ℂ)).im = 0 := by
    rw [Complex.Gamma_ofReal]
    exact Complex.ofReal_im _
  have hmul : ∀ u v : ℂ, u.im = 0 → v.im = 0 → (u * v).im = 0 := fun u v hu hv => by
    simp [Complex.mul_im, hu, hv]
  have hpow : ∀ u : ℂ, u.im = 0 → ∀ k : ℕ, (u ^ k).im = 0 := fun u hu k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ]; exact hmul _ _ ih hu
  exact hmul _ _ (hmul _ _ (hmul _ _ (hmul _ _ hα (hpow _ hΓ1 D.a)) (hpow _ hΓ2 D.b))
    (hpow _ hΓ3 D.c)) (D.f_pos_of_one_lt σ hσ).1

private def gammaPrefix (D : CompletedLData) (s : ℂ) : ℂ :=
  (D.α : ℂ) ^ (s / 2) * Complex.Gamma (s / 2) ^ D.a *
    Complex.Gamma ((s + 1) / 2) ^ D.b * Complex.Gamma s ^ D.c

private def gammaProductFactor (D : CompletedLData) (s : ℂ) : ℂ :=
  gammaPrefix D s * D.f s

private def poleFreeSet (D : CompletedLData) : Set ℂ :=
  {s : ℂ | (D.a ≠ 0 → ∀ m : ℕ, s / 2 ≠ -(m : ℂ)) ∧
    (D.b ≠ 0 → ∀ m : ℕ, (s + 1) / 2 ≠ -(m : ℂ)) ∧
    (D.c ≠ 0 → ∀ m : ℕ, s ≠ -(m : ℂ))}

private lemma re_pos_mem_poleFreeSet (D : CompletedLData) {s : ℂ} (hs : 0 < s.re) :
    s ∈ poleFreeSet D :=
  ⟨fun _ => ne_neg_natCast_of_re_pos (by simpa using div_pos hs two_pos),
    fun _ => ne_neg_natCast_of_re_pos (by simp; linarith),
    fun _ => ne_neg_natCast_of_re_pos hs⟩

private lemma poleFreeSet_compl_subset (D : CompletedLData) :
    (poleFreeSet D)ᶜ ⊆ Set.range (fun k : ℕ => -(k : ℂ)) := by
  intro s hs
  simp only [poleFreeSet, mem_compl_iff, mem_ofPred_eq, not_and, not_forall, not_not] at hs
  by_cases ha : D.a ≠ 0 ∧ ∃ m : ℕ, s / 2 = -(m : ℂ)
  · rcases ha with ⟨_, m, hm⟩
    refine ⟨2 * m, ?_⟩
    calc -((2 * m : ℕ) : ℂ) = 2 * -(m : ℂ) := by push_cast; ring
      _ = s := by linear_combination -2 * hm
  · by_cases hb : D.b ≠ 0 ∧ ∃ m : ℕ, (s + 1) / 2 = -(m : ℂ)
    · rcases hb with ⟨_, m, hm⟩
      refine ⟨2 * m + 1, ?_⟩
      calc -((2 * m + 1 : ℕ) : ℂ) = 2 * -(m : ℂ) - 1 := by push_cast; ring
        _ = s := by linear_combination -2 * hm
    · rcases hs (fun ha0 m hm => ha ⟨ha0, m, hm⟩) (fun hb0 m hm => hb ⟨hb0, m, hm⟩) with
        ⟨_, m, hm⟩
      exact ⟨m, hm.symm⟩

private lemma isOpen_poleFreeSet (D : CompletedLData) : IsOpen (poleFreeSet D) := by
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  let K : Set ℂ := (poleFreeSet D)ᶜ ∩ Metric.closedBall z 1
  have hfin : K.Finite := by
    let N : ℕ := Nat.floor (‖z‖ + 1) + 1
    have hmap : K ⊆ (fun k : ℕ => -(k : ℂ)) '' (Finset.range N : Set ℕ) := by
      intro s ⟨hs, hsb⟩
      obtain ⟨k, rfl⟩ := poleFreeSet_compl_subset D hs
      refine ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr ?_), rfl⟩
      have hnorm : (k : ℝ) ≤ ‖z‖ + 1 := by
        have h1 : ‖-(k : ℂ) - z‖ ≤ 1 := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hsb
        have h2 : (k : ℝ) = ‖-(k : ℂ)‖ := by simp
        have h3 := norm_sub_norm_le (-(k : ℂ)) z
        linarith
      exact Nat.lt_of_le_of_lt (Nat.le_floor hnorm) (Nat.lt_succ_self _)
    exact ((Finset.finite_toSet _).image _).subset hmap
  refine Filter.mem_of_superset
    (IsOpen.mem_nhds (s := Metric.ball z 1 \ K) (Metric.isOpen_ball.sdiff hfin.isClosed) ?_) ?_
  · exact ⟨Metric.mem_ball_self zero_lt_one, fun h => h.1 hz⟩
  · rintro w ⟨hwb, hwK⟩
    by_contra hwc
    exact hwK ⟨hwc, Metric.ball_subset_closedBall hwb⟩

private lemma gammaPow_ne_zero (k : ℕ) {z : ℂ} (hz : k ≠ 0 → ∀ m : ℕ, z ≠ -(m : ℂ)) :
    Complex.Gamma z ^ k ≠ 0 := by
  by_cases hk : k = 0
  · simp [hk]
  · exact pow_ne_zero k (Complex.Gamma_ne_zero (hz hk))

private lemma gammaPow_differentiableAt_comp {φ : ℂ → ℂ} {s : ℂ} (k : ℕ)
    (hφ : DifferentiableAt ℂ φ s) (hz : k ≠ 0 → ∀ m : ℕ, φ s ≠ -(m : ℂ)) :
    DifferentiableAt ℂ (fun w : ℂ => Complex.Gamma (φ w) ^ k) s := by
  by_cases hk : k = 0
  · simp [hk]
  · exact ((Complex.differentiableAt_Gamma _ (hz hk)).comp s hφ).pow k

private lemma gammaPrefix_ne_zero (D : CompletedLData) {s : ℂ} (hs : s ∈ poleFreeSet D) :
    gammaPrefix D s ≠ 0 := by
  have hα : (D.α : ℂ) ^ (s / 2) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr D.α_pos.ne')]
    exact Complex.exp_ne_zero _
  exact mul_ne_zero
    (mul_ne_zero (mul_ne_zero hα (gammaPow_ne_zero D.a hs.1)) (gammaPow_ne_zero D.b hs.2.1))
    (gammaPow_ne_zero D.c hs.2.2)

private lemma gammaPrefix_differentiableAt (D : CompletedLData) {s : ℂ}
    (hs : s ∈ poleFreeSet D) : DifferentiableAt ℂ (gammaPrefix D) s := by
  have hα : DifferentiableAt ℂ (fun w : ℂ => (D.α : ℂ) ^ (w / 2)) s :=
    DifferentiableAt.const_cpow (differentiableAt_id.div_const 2)
      (Or.inl (Complex.ofReal_ne_zero.mpr D.α_pos.ne'))
  have hΓ1 := gammaPow_differentiableAt_comp (φ := fun w : ℂ => w / 2) D.a
    ((differentiableAt_id (𝕜 := ℂ)).div_const 2) hs.1
  have hΓ2 := gammaPow_differentiableAt_comp (φ := fun w : ℂ => (w + 1) / 2) D.b
    (((differentiableAt_id (𝕜 := ℂ)).add_const (1 : ℂ)).div_const 2) hs.2.1
  have hΓ3 := gammaPow_differentiableAt_comp (φ := fun w : ℂ => w) D.c
    (differentiableAt_id (𝕜 := ℂ)) hs.2.2
  exact ((hα.mul hΓ1).mul hΓ2).mul hΓ3

private lemma differentiableOn_gammaProductFactor (D : CompletedLData) :
    DifferentiableOn ℂ (gammaProductFactor D) (poleFreeSet D) := fun s hs =>
  ((gammaPrefix_differentiableAt D hs).mul (D.f_entire s)).differentiableWithinAt

/-- Factorization `g(s) = α^(s/2) Γ(s/2)^a Γ((s+1)/2)^b Γ(s)^c f(s)` extended by analytic
continuation to all points avoiding the poles of active Gamma factors. -/
theorem g_eq (D : CompletedLData) {s : ℂ}
    (ha : D.a ≠ 0 → ∀ m : ℕ, s / 2 ≠ -(m : ℂ))
    (hb : D.b ≠ 0 → ∀ m : ℕ, (s + 1) / 2 ≠ -(m : ℂ))
    (hc : D.c ≠ 0 → ∀ m : ℕ, s ≠ -(m : ℂ)) :
    D.g s = (D.α : ℂ) ^ (s / 2) * Complex.Gamma (s / 2) ^ D.a *
      Complex.Gamma ((s + 1) / 2) ^ D.b * Complex.Gamma s ^ D.c * D.f s := by
  have hcount : (poleFreeSet D)ᶜ.Countable :=
    (Set.countable_range (fun k : ℕ => -(k : ℂ))).mono (poleFreeSet_compl_subset D)
  have hrank : (1 : Cardinal) < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    norm_num
  have hconn : IsPreconnected (poleFreeSet D) := by
    simpa only [compl_compl] using
      (hcount.isConnected_compl_of_one_lt_rank hrank).isPreconnected
  have han1 : AnalyticOnNhd ℂ D.g (poleFreeSet D) :=
    (D.g_order_one.differentiable.differentiableOn.analyticOnNhd isOpen_univ).mono
      (Set.subset_univ _)
  have han2 : AnalyticOnNhd ℂ (gammaProductFactor D) (poleFreeSet D) :=
    (differentiableOn_gammaProductFactor D).analyticOnNhd (isOpen_poleFreeSet D)
  have h2U : (2 : ℂ) ∈ poleFreeSet D := re_pos_mem_poleFreeSet D (by norm_num)
  have hev : D.g =ᶠ[𝓝 (2 : ℂ)] gammaProductFactor D := by
    refine Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_re).mem_nhds
      (by norm_num : (0 : ℝ) < (2 : ℂ).re)) fun w hw => ?_
    exact D.g_eq_of_re_pos w hw
  exact han1.eqOn_of_preconnected_of_eventuallyEq han2 hconn h2U hev ⟨ha, hb, hc⟩

/-- For every real `σ ≥ 1`, `D.f σ` is real and strictly positive (in particular `D.f 1 > 0`). -/
theorem f_pos_of_one_le (D : CompletedLData) {σ : ℝ} (hσ : 1 ≤ σ) :
    (D.f (σ : ℂ)).im = 0 ∧ 0 < (D.f (σ : ℂ)).re := by
  rcases hσ.eq_or_lt with rfl | hgt
  · have him : (D.f (1 : ℂ)).im = 0 := by
      have hc := D.f_conj (1 : ℂ)
      rw [map_one] at hc
      exact Complex.conj_eq_iff_im.mp hc.symm
    have hre_nn : 0 ≤ (D.f (1 : ℂ)).re := by
      have hseq : Tendsto (fun n : ℕ => (D.f (((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ))).re)
          atTop (𝓝 (D.f (1 : ℂ)).re) :=
        (Complex.continuous_re.tendsto _).comp
          ((D.f_entire.continuous.tendsto _).comp (tendsto_ofReal_add_inv_nat_succ 1))
      exact ge_of_tendsto hseq (Filter.Eventually.of_forall fun n =>
        (D.f_pos_of_one_lt (1 + 1 / ((n : ℝ) + 1))
          (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])).2.le)
    have hgne : D.g (1 : ℂ) ≠ 0 := fun hg0 => by
      have hstrip := (D.g_zeros_strip 1 hg0).2
      simp at hstrip
    have hfne : D.f (1 : ℂ) ≠ 0 := fun hf0 => hgne <| by
      rw [D.g_eq_of_re_pos 1 (by simp), hf0, mul_zero]
    have hre_ne : (D.f (1 : ℂ)).re ≠ 0 := fun hre0 => hfne (Complex.ext hre0 him)
    exact ⟨him, lt_of_le_of_ne hre_nn hre_ne.symm⟩
  · exact D.f_pos_of_one_lt σ hgt

/-- `D.g s ≠ 0` whenever `1 ≤ s.re`. -/
theorem g_ne_zero_of_one_le_re (D : CompletedLData) {s : ℂ} (hs : 1 ≤ s.re) : D.g s ≠ 0 :=
  fun hg0 => (D.g_zeros_strip s hg0).2.not_ge hs

private lemma f_eq_zero_of_g_eq_zero (D : CompletedLData) {s : ℂ} (hs : 0 < s.re)
    (hgs : D.g s = 0) : D.f s = 0 := by
  have hmem := re_pos_mem_poleFreeSet D hs
  rw [D.g_eq hmem.1 hmem.2.1 hmem.2.2] at hgs
  exact (mul_eq_zero.mp hgs).resolve_left (gammaPrefix_ne_zero D hmem)

private lemma g_not_identically_zero (D : CompletedLData) : ∃ z : ℂ, D.g z ≠ 0 :=
  ⟨2, D.g_ne_zero_of_one_le_re (by norm_num)⟩

private lemma analyticOrderAt_g_conj (D : CompletedLData) (z₀ : ℂ) :
    analyticOrderAt D.g (starRingEnd ℂ z₀) = analyticOrderAt D.g z₀ := by
  have han : AnalyticAt ℂ D.g z₀ := D.g_order_one.differentiable.analyticAt z₀
  have han' : AnalyticAt ℂ D.g (starRingEnd ℂ z₀) :=
    D.g_order_one.differentiable.analyticAt (starRingEnd ℂ z₀)
  have hderiv : ∀ i : ℕ, ∀ w : ℂ,
      iteratedDeriv i D.g (starRingEnd ℂ w) = starRingEnd ℂ (iteratedDeriv i D.g w) := by
    intro i
    induction i with
    | zero => intro w; simp [D.g_conj]
    | succ i ih =>
      intro w
      rw [iteratedDeriv_succ]
      have heq : iteratedDeriv i D.g = starRingEnd ℂ ∘ iteratedDeriv i D.g ∘ starRingEnd ℂ := by
        ext u
        simp [Function.comp_apply, ih u]
      conv_lhs => rw [heq, deriv_conj_conj]
      simp [Function.comp_apply]
  refine ENat.eq_of_forall_natCast_le_iff fun n => ?_
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero han',
    natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero han]
  simp [hderiv]

private lemma analyticOrderAt_g_one_sub (D : CompletedLData) (z₀ : ℂ) :
    analyticOrderAt D.g (1 - z₀) = analyticOrderAt D.g z₀ := by
  have han : AnalyticAt ℂ D.g z₀ := D.g_order_one.differentiable.analyticAt z₀
  have han' : AnalyticAt ℂ D.g (1 - z₀) := D.g_order_one.differentiable.analyticAt (1 - z₀)
  have hderiv : ∀ i : ℕ, ∀ w : ℂ,
      iteratedDeriv i D.g (1 - w) = (-1 : ℂ) ^ i * iteratedDeriv i D.g w := by
    intro i
    induction i with
    | zero => intro w; simp [D.g_one_sub]
    | succ i ih =>
      intro w
      rw [iteratedDeriv_succ]
      have hg_diff : Differentiable ℂ (iteratedDeriv i D.g) :=
        (D.g_order_one.differentiable.contDiff (n := ⊤)).differentiable_iteratedDeriv i (by simp)
      have hsub : HasDerivAt (fun u : ℂ => iteratedDeriv i D.g (1 - u))
          ((-1 : ℂ) * deriv (iteratedDeriv i D.g) (1 - w)) w := by
        have hd := (hg_diff (1 - w)).hasDerivAt.comp w ((hasDerivAt_id w).const_sub 1)
        exact hd.congr_deriv (by ring)
      have hmul : HasDerivAt (fun u : ℂ => (-1 : ℂ) ^ i * iteratedDeriv i D.g u)
          ((-1 : ℂ) ^ i * deriv (iteratedDeriv i D.g) w) w :=
        ((hg_diff w).hasDerivAt).const_mul ((-1 : ℂ) ^ i)
      have heq : (fun u : ℂ => iteratedDeriv i D.g (1 - u)) =
          (fun u : ℂ => (-1 : ℂ) ^ i * iteratedDeriv i D.g u) := funext ih
      have hres := hsub.unique (heq ▸ hmul)
      linear_combination (norm := ring) (-1 : ℂ) * hres
  refine ENat.eq_of_forall_natCast_le_iff fun n => ?_
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero han',
    natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero han]
  simp [hderiv]

private def divisorEquivConj (D : CompletedLData) :
    DivisorZeroIndex₀ D.g Set.univ ≃ DivisorZeroIndex₀ D.g Set.univ :=
  let han := D.g_order_one.differentiable.differentiableOn.analyticOnNhd isOpen_univ
  { toFun := fun p =>
      ⟨starRingEnd ℂ p.val, (map_ne_zero (starRingEnd ℂ)).mpr p.ne_zero, p.idx, by
        rw [divisor_eq_analyticOrderNatAt han (mem_univ _), analyticOrderNatAt,
          D.analyticOrderAt_g_conj]
        have h := p.idx_lt
        rwa [divisor_eq_analyticOrderNatAt han (mem_univ _), analyticOrderNatAt] at h⟩
    invFun := fun p =>
      ⟨starRingEnd ℂ p.val, (map_ne_zero (starRingEnd ℂ)).mpr p.ne_zero, p.idx, by
        rw [divisor_eq_analyticOrderNatAt han (mem_univ _), analyticOrderNatAt,
          D.analyticOrderAt_g_conj]
        have h := p.idx_lt
        rwa [divisor_eq_analyticOrderNatAt han (mem_univ _), analyticOrderNatAt] at h⟩
    left_inv := fun p => DivisorZeroIndex₀.ext (by simp) rfl
    right_inv := fun p => DivisorZeroIndex₀.ext (by simp) rfl }

private def divisorEquivOneSub (D : CompletedLData) :
    DivisorZeroIndex₀ D.g Set.univ ≃ DivisorZeroIndex₀ D.g Set.univ :=
  let han := D.g_order_one.differentiable.differentiableOn.analyticOnNhd isOpen_univ
  { toFun := fun p =>
      have hp0 : D.g p.val = 0 := by
        have h := p.divisor_pos
        rw [divisor_eq_analyticOrderNatAt han (mem_univ _)] at h
        exact apply_eq_zero_of_analyticOrderNatAt_ne_zero (by omega)
      have hne1 : 1 - p.val ≠ 0 := fun h => by
        have hre := (D.g_zeros_strip p.val hp0).2
        have hp1 : p.val = 1 := (sub_eq_zero.mp h).symm
        rw [hp1] at hre
        simp at hre
      ⟨1 - p.val, hne1, p.idx, by
        rw [divisor_eq_analyticOrderNatAt han (mem_univ _), analyticOrderNatAt,
          D.analyticOrderAt_g_one_sub]
        have h := p.idx_lt
        rwa [divisor_eq_analyticOrderNatAt han (mem_univ _), analyticOrderNatAt] at h⟩
    invFun := fun p =>
      have hp0 : D.g p.val = 0 := by
        have h := p.divisor_pos
        rw [divisor_eq_analyticOrderNatAt han (mem_univ _)] at h
        exact apply_eq_zero_of_analyticOrderNatAt_ne_zero (by omega)
      have hne1 : 1 - p.val ≠ 0 := fun h => by
        have hre := (D.g_zeros_strip p.val hp0).2
        have hp1 : p.val = 1 := (sub_eq_zero.mp h).symm
        rw [hp1] at hre
        simp at hre
      ⟨1 - p.val, hne1, p.idx, by
        rw [divisor_eq_analyticOrderNatAt han (mem_univ _), analyticOrderNatAt,
          D.analyticOrderAt_g_one_sub]
        have h := p.idx_lt
        rwa [divisor_eq_analyticOrderNatAt han (mem_univ _), analyticOrderNatAt] at h⟩
    left_inv := fun p => DivisorZeroIndex₀.ext (by ring) rfl
    right_inv := fun p => DivisorZeroIndex₀.ext (by ring) rfl }

private lemma divisorEquivConj_val (D : CompletedLData) (p : DivisorZeroIndex₀ D.g Set.univ) :
    (D.divisorEquivConj p).val = starRingEnd ℂ p.val := rfl

private lemma divisorEquivOneSub_val (D : CompletedLData) (p : DivisorZeroIndex₀ D.g Set.univ) :
    (D.divisorEquivOneSub p).val = 1 - p.val := rfl

end CompletedLData

/-! ## Stark (1974) Lemma 1: Hadamard logarithmic-derivative formula -/

private lemma summable_inv_sq_divisor (D : CompletedLData) :
    Summable (fun p : DivisorZeroIndex₀ D.g Set.univ => ‖p.val‖⁻¹ ^ (2 : ℕ)) := by
  simpa using D.g_order_one.summable_norm_inv_pow_divisorZeroIndex₀

private lemma divisor_val_eq_zero (D : CompletedLData) (p : DivisorZeroIndex₀ D.g Set.univ) :
    D.g p.val = 0 := by
  have han := D.g_order_one.differentiable.differentiableOn.analyticOnNhd isOpen_univ
  have h := p.divisor_pos
  rw [divisor_eq_analyticOrderNatAt han (mem_univ _)] at h
  exact apply_eq_zero_of_analyticOrderNatAt_ne_zero (by omega)

private lemma summable_inv_add_inv_conj (D : CompletedLData) :
    Summable (fun p : DivisorZeroIndex₀ D.g Set.univ =>
      1 / p.val + 1 / starRingEnd ℂ p.val) := by
  refine ((summable_inv_sq_divisor D).mul_left 2).of_norm_bounded fun p => ?_
  have hstrip := D.g_zeros_strip p.val (divisor_val_eq_zero D p)
  have hconj : starRingEnd ℂ p.val ≠ 0 := by simpa using p.ne_zero
  have heq : 1 / p.val + 1 / starRingEnd ℂ p.val =
      (2 * (p.val.re : ℂ)) / (p.val * starRingEnd ℂ p.val) := by
    field_simp [p.ne_zero, hconj]
    have hc : p.val + starRingEnd ℂ p.val = 2 * (p.val.re : ℂ) := by
      rw [Complex.add_conj]
      push_cast
      ring
    linear_combination hc
  rw [heq, norm_div, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hstrip.1, ← sq]
  have hnorm_pos : 0 < ‖p.val‖ := norm_pos_iff.mpr p.ne_zero
  calc 2 * p.val.re / ‖p.val‖ ^ 2
      ≤ 2 * 1 / ‖p.val‖ ^ 2 := by gcongr; exact hstrip.2.le
    _ = 2 * ‖p.val‖⁻¹ ^ (2 : ℕ) := by rw [inv_pow]; ring

private lemma summable_inv_conj_sub_one_sub (D : CompletedLData) :
    Summable (fun p : DivisorZeroIndex₀ D.g Set.univ =>
      1 / starRingEnd ℂ p.val - 1 / (1 - p.val)) := by
  have hbig := (Filter.tendsto_atTop.1
    (tendsto_norm_cofinite_of_summable_inv_pow (summable_inv_sq_divisor D)
      (fun p => p.ne_zero))) 2
  refine ((summable_inv_sq_divisor D).mul_left 2).of_norm_bounded_eventually ?_
  filter_upwards [hbig] with p hp
  have hstrip := D.g_zeros_strip p.val (divisor_val_eq_zero D p)
  have hconj : starRingEnd ℂ p.val ≠ 0 := by simpa using p.ne_zero
  have h1sub : 1 - p.val ≠ 0 := fun h => by
    have hp1 : p.val = 1 := (sub_eq_zero.mp h).symm
    linarith [hstrip.2, show p.val.re = 1 by simp [hp1]]
  have heq : 1 / starRingEnd ℂ p.val - 1 / (1 - p.val) =
      (1 - 2 * (p.val.re : ℂ)) / (starRingEnd ℂ p.val * (1 - p.val)) := by
    field_simp [hconj, h1sub]
    have hc : p.val + starRingEnd ℂ p.val = 2 * (p.val.re : ℂ) := by
      rw [Complex.add_conj]
      push_cast
      ring
    linear_combination -hc
  have hnum : ‖(1 : ℂ) - 2 * (p.val.re : ℂ)‖ ≤ 1 := by
    rw [show (1 : ℂ) - 2 * (p.val.re : ℂ) = ((1 - 2 * p.val.re : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hstrip.1, hstrip.2]
  have hden : ‖p.val‖ / 2 ≤ ‖1 - p.val‖ := by
    have h := norm_sub_norm_le p.val 1
    rw [norm_sub_rev, norm_one] at h
    linarith
  have hpos : 0 < ‖p.val‖ := norm_pos_iff.mpr p.ne_zero
  rw [heq, norm_div, norm_mul, Complex.norm_conj]
  calc ‖(1 : ℂ) - 2 * (p.val.re : ℂ)‖ / (‖p.val‖ * ‖1 - p.val‖)
      ≤ 1 / (‖p.val‖ * (‖p.val‖ / 2)) := by gcongr
    _ = 2 * ‖p.val‖⁻¹ ^ (2 : ℕ) := by rw [inv_pow]; field_simp [hpos.ne']

private lemma summable_logDeriv_one_term (D : CompletedLData) {s : ℂ} (hs : D.g s ≠ 0) :
    Summable (fun p : DivisorZeroIndex₀ D.g Set.univ => 1 / (s - p.val) + 1 / p.val) := by
  have hz : ∀ p : DivisorZeroIndex₀ D.g Set.univ, s ≠ p.val := fun p h =>
    hs (h ▸ divisor_val_eq_zero D p)
  simpa only [Finset.range_one, Finset.sum_singleton, pow_zero, zero_add, pow_one, one_div] using
    summable_logDerivTerms_divisorZeroIndex₀ (m := 1) (summable_inv_sq_divisor D) hz

private lemma summable_pair_sub (D : CompletedLData) {s : ℂ} (hs : D.g s ≠ 0) :
    Summable (fun p : DivisorZeroIndex₀ D.g Set.univ =>
      1 / (s - p.val) + 1 / (s - starRingEnd ℂ p.val)) := by
  have hsm1 := summable_logDeriv_one_term D hs
  have hsm2 : Summable (fun p : DivisorZeroIndex₀ D.g Set.univ =>
      1 / (s - starRingEnd ℂ p.val) + 1 / starRingEnd ℂ p.val) :=
    (D.divisorEquivConj.summable_iff.mpr hsm1).congr fun p => by
      change 1 / (s - (D.divisorEquivConj p).val) + 1 / (D.divisorEquivConj p).val = _
      rw [CompletedLData.divisorEquivConj_val]
  have hsum : Summable (fun p : DivisorZeroIndex₀ D.g Set.univ =>
      ((1 / (s - p.val) + 1 / p.val) +
        (1 / (s - starRingEnd ℂ p.val) + 1 / starRingEnd ℂ p.val)) -
      (1 / p.val + 1 / starRingEnd ℂ p.val)) :=
    (hsm1.add hsm2).sub (summable_inv_add_inv_conj D)
  refine hsum.congr fun p => ?_
  ring

private lemma logDeriv_g_one_sub (D : CompletedLData) (s : ℂ) :
    logDeriv D.g (1 - s) = -logDeriv D.g s := by
  have heq : D.g = fun w : ℂ => D.g (1 - w) := funext fun w => (D.g_one_sub w).symm
  have hd : HasDerivAt (fun w : ℂ => D.g (1 - w)) (-deriv D.g (1 - s)) s := by
    have h := (D.g_order_one.differentiable (1 - s)).hasDerivAt.comp s
      ((hasDerivAt_id s).const_sub 1)
    exact h.congr_deriv (by ring)
  have hderiv_eq : deriv D.g s = -deriv D.g (1 - s) := by
    conv_lhs => rw [heq, hd.deriv]
  rw [logDeriv_apply, logDeriv_apply, hderiv_eq, D.g_one_sub]
  ring

private lemma tsum_inv_conj_sub_one_sub_eq_zero (D : CompletedLData) :
    ∑' p : DivisorZeroIndex₀ D.g Set.univ, (1 / starRingEnd ℂ p.val - 1 / (1 - p.val)) = 0 := by
  let e := D.divisorEquivOneSub.trans D.divisorEquivConj
  have hneg :
      ∑' p : DivisorZeroIndex₀ D.g Set.univ, (1 / starRingEnd ℂ p.val - 1 / (1 - p.val)) =
        -∑' p : DivisorZeroIndex₀ D.g Set.univ, (1 / starRingEnd ℂ p.val - 1 / (1 - p.val)) := by
    calc ∑' p : DivisorZeroIndex₀ D.g Set.univ, (1 / starRingEnd ℂ p.val - 1 / (1 - p.val))
        = ∑' p : DivisorZeroIndex₀ D.g Set.univ,
            (1 / starRingEnd ℂ (e p).val - 1 / (1 - (e p).val)) := (e.tsum_eq _).symm
      _ = ∑' p : DivisorZeroIndex₀ D.g Set.univ,
            -(1 / starRingEnd ℂ p.val - 1 / (1 - p.val)) := by
          refine tsum_congr fun p => ?_
          have heval : (e p).val = 1 - starRingEnd ℂ p.val := by
            dsimp only [e, Equiv.trans_apply]
            rw [CompletedLData.divisorEquivConj_val, CompletedLData.divisorEquivOneSub_val,
              map_sub, map_one]
          rw [heval, map_sub, map_one, Complex.conj_conj]
          ring
      _ = -∑' p : DivisorZeroIndex₀ D.g Set.univ,
            (1 / starRingEnd ℂ p.val - 1 / (1 - p.val)) := tsum_neg
  linear_combination hneg / 2

private lemma logDeriv_g_eq_hadamard (D : CompletedLData) {s : ℂ} (hs : D.g s ≠ 0) :
    (1 / 2 : ℂ) * ∑' p : DivisorZeroIndex₀ D.g Set.univ,
        (1 / (s - p.val) + 1 / (s - starRingEnd ℂ p.val)) =
      logDeriv D.g s := by
  have h0 : D.g 0 ≠ 0 := fun h => by simpa using (D.g_zeros_strip 0 h).1
  have hord0 : analyticOrderNatAt D.g 0 = 0 := by
    rw [analyticOrderNatAt,
      (D.g_order_one.differentiable.analyticAt 0).analyticOrderAt_eq_zero.mpr h0]
    simp
  obtain ⟨P, hPdeg, hPeq⟩ := hadamard_factorization_of_order (ρ := (1 : ℝ)) zero_le_one
    D.g_not_identically_zero D.g_order_one
  rw [Nat.floor_one] at hPdeg hPeq
  have hPlin : P = Polynomial.C (P.coeff 1) * Polynomial.X + Polynomial.C (P.coeff 0) :=
    Polynomial.eq_X_add_C_of_degree_le_one hPdeg
  let B : ℂ := P.coeff 1
  have hlog_at : ∀ {w : ℂ}, D.g w ≠ 0 → logDeriv D.g w =
      B + ∑' p : DivisorZeroIndex₀ D.g Set.univ, (1 / (w - p.val) + 1 / p.val) := by
    intro w hw
    have hw_ne : ∀ p : DivisorZeroIndex₀ D.g Set.univ, w ≠ p.val := fun p h =>
      hw (h ▸ divisor_val_eq_zero D p)
    have hfun : D.g = fun z : ℂ =>
        Complex.exp (P.eval z) * divisorCanonicalProduct 1 D.g Set.univ z := by
      ext z
      simpa [hord0] using hPeq z
    have hev_P : (fun z : ℂ => P.eval z) = fun z : ℂ => B * z + P.coeff 0 := by
      ext z; rw [hPlin]; simp [B]
    have hPd : HasDerivAt (fun z : ℂ => P.eval z) B w := by
      rw [hev_P]
      simpa using ((hasDerivAt_id w).const_mul B).add_const (P.coeff 0)
    have hd_exp : HasDerivAt (fun z : ℂ => Complex.exp (P.eval z))
        (Complex.exp (P.eval w) * B) w := by
      simpa [mul_comm] using hPd.cexp
    have hdiff_exp : DifferentiableAt ℂ (fun z : ℂ => Complex.exp (P.eval z)) w :=
      hd_exp.differentiableAt
    have hdiff_prod : DifferentiableAt ℂ (divisorCanonicalProduct 1 D.g Set.univ) w :=
      differentiable_divisorCanonicalProduct (summable_inv_sq_divisor D) w
    have hne_prod : divisorCanonicalProduct 1 D.g Set.univ w ≠ 0 := by
      intro h0
      rw [divisorCanonicalProduct_eq_zero_iff (summable_inv_sq_divisor D)] at h0
      rcases h0 with ⟨p, hp⟩
      exact hw_ne p hp.symm
    have hld_exp : logDeriv (fun z : ℂ => Complex.exp (P.eval z)) w = B := by
      rw [logDeriv_apply, hd_exp.deriv, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
    have hlog_eq : logDeriv D.g w =
        logDeriv (fun z : ℂ => Complex.exp (P.eval z) * divisorCanonicalProduct 1 D.g Set.univ z)
          w := congrArg (fun fn => logDeriv fn w) hfun
    rw [hlog_eq, logDeriv_fun_mul (f := fun z : ℂ => Complex.exp (P.eval z))
        (g := divisorCanonicalProduct 1 D.g Set.univ) w (Complex.exp_ne_zero _) hne_prod
        hdiff_exp hdiff_prod,
      hld_exp, logDeriv_divisorCanonicalProduct_one_eq_tsum (summable_inv_sq_divisor D) hw_ne]
  have hs1 : D.g (1 - s) ≠ 0 := by rwa [D.g_one_sub]
  have hsm_s := summable_logDeriv_one_term D hs
  have hsm_1s := summable_logDeriv_one_term D hs1
  have hsm_conj : Summable (fun p : DivisorZeroIndex₀ D.g Set.univ =>
      1 / (s - starRingEnd ℂ p.val) + 1 / starRingEnd ℂ p.val) :=
    (D.divisorEquivConj.summable_iff.mpr hsm_s).congr fun p => by
      change 1 / (s - (D.divisorEquivConj p).val) + 1 / (D.divisorEquivConj p).val = _
      rw [CompletedLData.divisorEquivConj_val]
  have h1s_term : ∀ p : DivisorZeroIndex₀ D.g Set.univ,
      1 / (1 - s - (1 - p.val)) + 1 / (1 - p.val) = -1 / (s - p.val) + 1 / (1 - p.val) := by
    intro p
    rw [show 1 - s - (1 - p.val) = -(s - p.val) by ring, div_neg, neg_div]
  have hsm_1s' : Summable (fun p : DivisorZeroIndex₀ D.g Set.univ =>
      -1 / (s - p.val) + 1 / (1 - p.val)) := by
    refine (D.divisorEquivOneSub.summable_iff.mpr hsm_1s).congr fun p => ?_
    change 1 / (1 - s - (D.divisorEquivOneSub p).val) + 1 / (D.divisorEquivOneSub p).val = _
    rw [CompletedLData.divisorEquivOneSub_val]
    exact h1s_term p
  have hs_conj : logDeriv D.g s = B + ∑' p : DivisorZeroIndex₀ D.g Set.univ,
      (1 / (s - starRingEnd ℂ p.val) + 1 / starRingEnd ℂ p.val) := by
    rw [hlog_at hs, ← D.divisorEquivConj.tsum_eq
      (fun p : DivisorZeroIndex₀ D.g Set.univ => 1 / (s - p.val) + 1 / p.val)]
    exact congrArg (B + ·) (tsum_congr fun p => by
      rw [CompletedLData.divisorEquivConj_val])
  have h1s_eq : logDeriv D.g (1 - s) = B + ∑' p : DivisorZeroIndex₀ D.g Set.univ,
      (-1 / (s - p.val) + 1 / (1 - p.val)) := by
    rw [hlog_at hs1, ← D.divisorEquivOneSub.tsum_eq
      (fun p : DivisorZeroIndex₀ D.g Set.univ => 1 / (1 - s - p.val) + 1 / p.val)]
    exact congrArg (B + ·) (tsum_congr fun p => by
      rw [CompletedLData.divisorEquivOneSub_val]
      exact h1s_term p)
  have h2log : 2 * logDeriv D.g s =
      ∑' p : DivisorZeroIndex₀ D.g Set.univ, (1 / (s - p.val) + 1 / (s - starRingEnd ℂ p.val)) := by
    calc 2 * logDeriv D.g s
        = logDeriv D.g s - logDeriv D.g (1 - s) -
            ∑' p : DivisorZeroIndex₀ D.g Set.univ, (1 / starRingEnd ℂ p.val - 1 / (1 - p.val)) := by
          rw [logDeriv_g_one_sub D s, tsum_inv_conj_sub_one_sub_eq_zero D]
          ring
      _ = (∑' p : DivisorZeroIndex₀ D.g Set.univ,
              ((1 / (s - starRingEnd ℂ p.val) + 1 / starRingEnd ℂ p.val) -
                (-1 / (s - p.val) + 1 / (1 - p.val)))) -
            ∑' p : DivisorZeroIndex₀ D.g Set.univ, (1 / starRingEnd ℂ p.val - 1 / (1 - p.val)) := by
          rw [hs_conj, h1s_eq, show ∀ b a c : ℂ, b + a - (b + c) = a - c by intros; ring,
            ← hsm_conj.tsum_sub hsm_1s']
      _ = ∑' p : DivisorZeroIndex₀ D.g Set.univ,
            (1 / (s - p.val) + 1 / (s - starRingEnd ℂ p.val)) := by
          rw [← (hsm_conj.sub hsm_1s').tsum_sub (summable_inv_conj_sub_one_sub D)]
          refine tsum_congr fun p => ?_
          ring
  rw [← h2log]
  ring

private lemma logDeriv_gamma_linear_pow (c₀ d₀ : ℂ) (k : ℕ) {s : ℂ}
    (hk : k ≠ 0 → ∀ m : ℕ, c₀ * s + d₀ ≠ -(m : ℂ)) :
    logDeriv (fun w : ℂ => Complex.Gamma (c₀ * w + d₀) ^ k) s =
      (k : ℂ) * c₀ * Complex.digamma (c₀ * s + d₀) := by
  by_cases hk0 : k = 0
  · subst hk0
    simp
  · have hd : HasDerivAt (fun w : ℂ => c₀ * w + d₀) c₀ s := by
      simpa using ((hasDerivAt_id s).const_mul c₀).add_const d₀
    have hdiff : DifferentiableAt ℂ (fun w : ℂ => Complex.Gamma (c₀ * w + d₀)) s :=
      (Complex.differentiableAt_Gamma _ (hk hk0)).comp s hd.differentiableAt
    rw [logDeriv_fun_pow hdiff, hd.logDeriv_Gamma (hk hk0)]
    ring

private lemma logDeriv_gammaPrefix (D : CompletedLData) {s : ℂ}
    (hs : s ∈ CompletedLData.poleFreeSet D) :
    logDeriv (CompletedLData.gammaPrefix D) s =
      (1 / 2 : ℂ) * (Real.log D.α : ℂ) +
        ((D.a : ℂ) / 2) * Complex.digamma (s / 2) +
        ((D.b : ℂ) / 2) * Complex.digamma ((s + 1) / 2) +
        (D.c : ℂ) * Complex.digamma s := by
  have hα_ne : (D.α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr D.α_pos.ne'
  have hα_pow_ne : (D.α : ℂ) ^ (s / 2) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hα_ne]
    exact Complex.exp_ne_zero _
  have hα_diff : DifferentiableAt ℂ (fun w : ℂ => (D.α : ℂ) ^ (w / 2)) s :=
    DifferentiableAt.const_cpow (differentiableAt_id.div_const 2) (Or.inl hα_ne)
  have hΓ1_ne := CompletedLData.gammaPow_ne_zero D.a hs.1
  have hΓ2_ne := CompletedLData.gammaPow_ne_zero D.b hs.2.1
  have hΓ3_ne := CompletedLData.gammaPow_ne_zero D.c hs.2.2
  have hΓ1_diff := CompletedLData.gammaPow_differentiableAt_comp (φ := fun w : ℂ => w / 2) D.a
    ((differentiableAt_id (𝕜 := ℂ)).div_const 2) hs.1
  have hΓ2_diff := CompletedLData.gammaPow_differentiableAt_comp (φ := fun w : ℂ => (w + 1) / 2)
    D.b (((differentiableAt_id (𝕜 := ℂ)).add_const (1 : ℂ)).div_const 2) hs.2.1
  have hΓ3_diff := CompletedLData.gammaPow_differentiableAt_comp (φ := fun w : ℂ => w) D.c
    (differentiableAt_id (𝕜 := ℂ)) hs.2.2
  have hld_α : logDeriv (fun w : ℂ => (D.α : ℂ) ^ (w / 2)) s =
      (1 / 2 : ℂ) * (Real.log D.α : ℂ) := by
    have hd : HasDerivAt (fun w : ℂ => (D.α : ℂ) ^ (w / 2))
        ((D.α : ℂ) ^ (s / 2) * (Complex.log (D.α : ℂ) * (1 / 2 : ℂ))) s := by
      have h := ((hasDerivAt_id s).div_const 2).const_cpow (Or.inl hα_ne)
      simpa [mul_assoc] using h
    rw [logDeriv_apply, hd.deriv, mul_div_cancel_left₀ _ hα_pow_ne,
      ← Complex.ofReal_log D.α_pos.le, mul_comm]
  have hld_Γ1 : logDeriv (fun w : ℂ => Complex.Gamma (w / 2) ^ D.a) s =
      ((D.a : ℂ) / 2) * Complex.digamma (s / 2) := by
    have hfun : (fun w : ℂ => Complex.Gamma (w / 2) ^ D.a) =
        fun w : ℂ => Complex.Gamma ((1 / 2 : ℂ) * w + 0) ^ D.a := by
      ext w; ring_nf
    rw [hfun, logDeriv_gamma_linear_pow (1 / 2) 0 D.a
      (fun ha0 m => by convert hs.1 ha0 m using 1; ring)]
    ring_nf
  have hld_Γ2 : logDeriv (fun w : ℂ => Complex.Gamma ((w + 1) / 2) ^ D.b) s =
      ((D.b : ℂ) / 2) * Complex.digamma ((s + 1) / 2) := by
    have hfun : (fun w : ℂ => Complex.Gamma ((w + 1) / 2) ^ D.b) =
        fun w : ℂ => Complex.Gamma ((1 / 2 : ℂ) * w + 1 / 2) ^ D.b := by
      ext w; ring_nf
    rw [hfun, logDeriv_gamma_linear_pow (1 / 2) (1 / 2) D.b
      (fun hb0 m => by convert hs.2.1 hb0 m using 1; ring)]
    ring_nf
  have hld_Γ3 : logDeriv (fun w : ℂ => Complex.Gamma w ^ D.c) s =
      (D.c : ℂ) * Complex.digamma s := by
    have hfun : (fun w : ℂ => Complex.Gamma w ^ D.c) =
        fun w : ℂ => Complex.Gamma ((1 : ℂ) * w + 0) ^ D.c := by
      ext w; ring_nf
    rw [hfun, logDeriv_gamma_linear_pow 1 0 D.c
      (fun hc0 m => by convert hs.2.2 hc0 m using 1; ring)]
    ring_nf
  unfold CompletedLData.gammaPrefix
  rw [logDeriv_fun_mul (f := fun w : ℂ =>
        (D.α : ℂ) ^ (w / 2) * Complex.Gamma (w / 2) ^ D.a * Complex.Gamma ((w + 1) / 2) ^ D.b)
        (g := fun w : ℂ => Complex.Gamma w ^ D.c) s
        (mul_ne_zero (mul_ne_zero hα_pow_ne hΓ1_ne) hΓ2_ne) hΓ3_ne
        ((hα_diff.mul hΓ1_diff).mul hΓ2_diff) hΓ3_diff,
    logDeriv_fun_mul (f := fun w : ℂ => (D.α : ℂ) ^ (w / 2) * Complex.Gamma (w / 2) ^ D.a)
        (g := fun w : ℂ => Complex.Gamma ((w + 1) / 2) ^ D.b) s
        (mul_ne_zero hα_pow_ne hΓ1_ne) hΓ2_ne (hα_diff.mul hΓ1_diff) hΓ2_diff,
    logDeriv_fun_mul (f := fun w : ℂ => (D.α : ℂ) ^ (w / 2))
        (g := fun w : ℂ => Complex.Gamma (w / 2) ^ D.a) s
        hα_pow_ne hΓ1_ne hα_diff hΓ1_diff,
    hld_α, hld_Γ1, hld_Γ2, hld_Γ3]

/-- **Stark (1974), Section 2, Lemma 1, Eq. (5) (pp. 136–137)**:
for `D : CompletedLData` and any `s : ℂ` with `D.g s ≠ 0` avoiding the poles of the active Gamma
factors (`Γ(s/2)` if `D.a ≠ 0`, `Γ((s+1)/2)` if `D.b ≠ 0`, `Γ(s)` if `D.c ≠ 0`),
`(1/2) * ∑' p : DivisorZeroIndex₀ D.g Set.univ, (1 / (s - p.val) + 1 / (s - conj p.val))`
equals `(1/2) * log α + (a/2) * ψ(s/2) + (b/2) * ψ((s+1)/2) + c * ψ(s) + (f'/f)(s)`, where
`ψ = Complex.digamma`. Grouping `p.val` with `conj p.val` and halving pairs non-real conjugate
roots (counting real roots once) according to divisor multiplicity, while eliminating the linear
Hadamard exponential term via `g(1 - s) = g(s)` and real-axis symmetry. -/
theorem stark_lemma_one (D : CompletedLData) {s : ℂ} (hs_ne : D.g s ≠ 0)
    (ha : D.a ≠ 0 → ∀ m : ℕ, s / 2 ≠ -(m : ℂ))
    (hb : D.b ≠ 0 → ∀ m : ℕ, (s + 1) / 2 ≠ -(m : ℂ))
    (hc : D.c ≠ 0 → ∀ m : ℕ, s ≠ -(m : ℂ)) :
    (1 / 2 : ℂ) * ∑' p : DivisorZeroIndex₀ D.g Set.univ,
        (1 / (s - p.val) + 1 / (s - starRingEnd ℂ p.val)) =
      (1 / 2 : ℂ) * (Real.log D.α : ℂ) +
        ((D.a : ℂ) / 2) * Complex.digamma (s / 2) +
        ((D.b : ℂ) / 2) * Complex.digamma ((s + 1) / 2) +
        (D.c : ℂ) * Complex.digamma s +
        logDeriv D.f s := by
  have hs : s ∈ CompletedLData.poleFreeSet D := ⟨ha, hb, hc⟩
  have hnb : D.g =ᶠ[𝓝 s] CompletedLData.gammaProductFactor D :=
    Filter.eventually_of_mem ((CompletedLData.isOpen_poleFreeSet D).mem_nhds hs)
      fun w hw => D.g_eq hw.1 hw.2.1 hw.2.2
  have hf_ne : D.f s ≠ 0 := fun hf0 => hs_ne <| by
    rw [D.g_eq ha hb hc, hf0, mul_zero]
  have hgp : CompletedLData.gammaProductFactor D =
      fun w : ℂ => CompletedLData.gammaPrefix D w * D.f w := rfl
  rw [logDeriv_g_eq_hadamard D hs_ne, (logDeriv_congr_nhds hnb).eq_of_nhds,
    hgp, logDeriv_fun_mul (f := CompletedLData.gammaPrefix D)
      (g := D.f) s (CompletedLData.gammaPrefix_ne_zero D hs) hf_ne
      (CompletedLData.gammaPrefix_differentiableAt D hs) (D.f_entire s),
    logDeriv_gammaPrefix D hs]

/-! ## Stark (1974) Lemma 2: Effective Siegel-zero / residue lower bound -/

/-- The exceptional-zero region
`S = {s = σ + i t | 1 - σ ≤ (4 log d)⁻¹, |t| ≤ (4 log d)⁻¹}`
from [Stark1974], Section 2, Lemma 2 (p. 138). -/
@[expose] def starkZeroRegion (d : ℝ) : Set ℂ :=
  {s : ℂ | 1 - s.re ≤ (4 * Real.log d)⁻¹ ∧ |s.im| ≤ (4 * Real.log d)⁻¹}

/-- Stark's explicit computable constant `c₃(c₁, c₂) > 0` from [Stark1974], Section 2, Lemma 2,
Eq. (7) (p. 139): `exp (21 / 8 + c₁ / 2 - (c₂ / 8) * (Γ'(1/2) / Γ(1/2)))`. -/
@[expose] def starkConst (c₁ c₂ : ℝ) : ℝ :=
  Real.exp (21 / 8 + c₁ / 2 - c₂ / 8 * (deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2)))

/-- `starkConst c₁ c₂` is strictly positive. -/
theorem starkConst_pos (c₁ c₂ : ℝ) : 0 < starkConst c₁ c₂ :=
  Real.exp_pos _

/-- Explicit evaluation of `starkConst c₁ c₂` via `Γ'(1/2)/Γ(1/2) = -2 log 2 - γ`. -/
theorem starkConst_eq (c₁ c₂ : ℝ) :
    starkConst c₁ c₂ =
      Real.exp (21 / 8 + c₁ / 2 + c₂ / 8 * (2 * Real.log 2 + Real.eulerMascheroniConstant)) := by
  rw [starkConst, logDeriv_realGamma_one_half_eq]
  ring_nf

open Classical in
/-- The exceptional-zero damping factor `E` in [Stark1974], Section 2, Lemma 2 (p. 138):
`E = (1 - β₀) / (σ₀ - β₀)` if `f` has a zero `β₀` in `starkZeroRegion d` (with
`σ₀ = 1 + (4 log d)⁻¹`), and `E = 1` otherwise. -/
def starkZeroFactor (f : ℂ → ℂ) (d : ℝ) : ℝ :=
  if h : ∃ s ∈ starkZeroRegion d, f s = 0 then
    (1 - h.choose.re) / (1 + (4 * Real.log d)⁻¹ - h.choose.re)
  else 1

/-- When `f` has no zeros in `starkZeroRegion d`, `starkZeroFactor f d = 1`. -/
theorem starkZeroFactor_eq_one_of_ne_zero {f : ℂ → ℂ} {d : ℝ}
    (h : ∀ s ∈ starkZeroRegion d, f s ≠ 0) :
    starkZeroFactor f d = 1 := by
  classical
  unfold starkZeroFactor
  split_ifs with hex
  · rcases hex with ⟨s, hs, hfs⟩
    exact False.elim (h s hs hfs)
  · rfl

/-- When `f` has a unique zero `β₀ : ℝ` in `starkZeroRegion d`, `starkZeroFactor f d` evaluates to
`(1 - β₀) / (σ₀ - β₀)` with `σ₀ = 1 + (4 log d)⁻¹`. -/
theorem starkZeroFactor_eq_of_zero {f : ℂ → ℂ} {d β₀ : ℝ}
    (hS : {s ∈ starkZeroRegion d | f s = 0}.Subsingleton)
    (hmem : (β₀ : ℂ) ∈ starkZeroRegion d) (hzero : f (β₀ : ℂ) = 0) :
    starkZeroFactor f d = (1 - β₀) / (1 + (4 * Real.log d)⁻¹ - β₀) := by
  classical
  unfold starkZeroFactor
  have hex : ∃ s ∈ starkZeroRegion d, f s = 0 := ⟨(β₀ : ℂ), hmem, hzero⟩
  rw [dite_eq_left hex]
  have heq : hex.choose = (β₀ : ℂ) := hS hex.choose_spec ⟨hmem, hzero⟩
  rw [heq, Complex.ofReal_re]

/-- Any zero of `D.f` in `starkZeroRegion d` (`d ≥ 3`) when unique there is real and lies in
`(0, 1)` ([Stark1974], Section 2, Lemma 2 (iii), p. 138). -/
theorem stark_exceptional_zero_is_real (D : CompletedLData) {d : ℝ} (hd3 : 3 ≤ d)
    (hS_unique : {s ∈ starkZeroRegion d | D.f s = 0}.Subsingleton)
    {s : ℂ} (hs : s ∈ starkZeroRegion d) (hfs : D.f s = 0) :
    s.im = 0 ∧ 0 < s.re ∧ s.re < 1 := by
  have hlog : 1 < Real.log d := Cslib.ForMathlib.Real.one_lt_log_of_three_le hd3
  have hinv_lt : (4 * Real.log d)⁻¹ < 1 / 4 := by
    rw [inv_lt_comm₀ (by positivity) (by norm_num)]
    linarith
  have hs_re_pos : 0 < s.re := by linarith [hs.1]
  have hconj_mem : starRingEnd ℂ s ∈ starkZeroRegion d := by
    refine ⟨?_, ?_⟩
    · simpa using hs.1
    · simpa [abs_neg] using hs.2
  have hconj_zero : D.f (starRingEnd ℂ s) = 0 := by
    rw [D.f_conj, hfs, map_zero]
  have heq : starRingEnd ℂ s = s := hS_unique ⟨hconj_mem, hconj_zero⟩ ⟨hs, hfs⟩
  have him : s.im = 0 := Complex.conj_eq_iff_im.mp heq
  have hg0 : D.g s = 0 := by
    rw [D.g_eq_of_re_pos s hs_re_pos, hfs, mul_zero]
  exact ⟨him, D.g_zeros_strip s hg0⟩

private lemma h_div_sq_add_sq_le_two {x x₁ y : ℝ} (hx : 0 ≤ x) (hxx₁ : x ≤ x₁) (hy : 0 ≤ y)
    (hcond : x₁ < 2 * y ∨ (1 / 2) * x₁ ≤ x) :
    x / (x ^ 2 + y ^ 2) ≤ 2 * (x₁ / (x₁ ^ 2 + y ^ 2)) := by
  rcases hcond with hy_big | hx_big
  · have hy_pos : 0 < y := by linarith
    by_cases hle : x₁ ≤ y
    · have hnum : x * (x₁ ^ 2 + y ^ 2) ≤ x₁ * (x ^ 2 + y ^ 2) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hxx₁) (show 0 ≤ y ^ 2 - x * x₁ by nlinarith)]
      have h1 : x / (x ^ 2 + y ^ 2) ≤ x₁ / (x₁ ^ 2 + y ^ 2) :=
        (div_le_div_iff₀ (by positivity) (by positivity)).mpr hnum
      exact h1.trans (le_mul_of_one_le_left (div_nonneg (hx.trans hxx₁) (by positivity)) one_le_two)
    · push Not at hle
      have hxy : x / (x ^ 2 + y ^ 2) ≤ 1 / (2 * y) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg (x - y)]
      have hyx₁ : 1 / (2 * y) ≤ 2 * (x₁ / (x₁ ^ 2 + y ^ 2)) := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        have hsq : x₁ ^ 2 + y ^ 2 ≤ 4 * x₁ * y := by
          nlinarith [mul_pos (sub_pos.mpr hle) (sub_pos.mpr hy_big),
            mul_pos hy_pos (show 0 < 2 * x₁ - y by linarith)]
        linarith
      exact hxy.trans hyx₁
  · have hx₁_pos : 0 ≤ x₁ := hx.trans hxx₁
    rcases hx₁_pos.eq_or_lt with rfl | hx₁
    · have : x = 0 := le_antisymm hxx₁ hx
      subst this
      simp
    · by_cases hx0 : x = 0
      · subst hx0
        have : 0 ≤ 2 * (x₁ / (x₁ ^ 2 + y ^ 2)) := by positivity
        simpa using this
      · rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : 0 ≤ x * x₁ * (2 * x - x₁) := mul_nonneg (mul_nonneg hx hx₁.le) (by linarith)
        have h2 : 0 ≤ y ^ 2 * (2 * x₁ - x) := mul_nonneg (sq_nonneg y) (by linarith)
        linarith

private lemma re_one_div_sub_add_conj (r : ℝ) {ρ : ℂ} (hρ : ρ.re < r) :
    (1 / ((r : ℂ) - ρ) + 1 / ((r : ℂ) - starRingEnd ℂ ρ)).re =
      2 * ((r - ρ.re) / ((r - ρ.re) ^ 2 + ρ.im ^ 2)) := by
  have h1 : (r : ℂ) - ρ = ((r - ρ.re : ℝ) : ℂ) - (ρ.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have h2 : (r : ℂ) - starRingEnd ℂ ρ = ((r - ρ.re : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have ha : (r : ℂ) - ρ ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  have hb : (r : ℂ) - starRingEnd ℂ ρ ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  have hprod : ((r : ℂ) - ρ) * ((r : ℂ) - starRingEnd ℂ ρ) =
      (((r - ρ.re) ^ 2 + ρ.im ^ 2 : ℝ) : ℂ) := by
    rw [h1, h2]
    ring_nf
    rw [Complex.I_sq]
    push_cast
    ring
  rw [div_add_div _ _ ha hb, hprod, one_mul, mul_one]
  have hnum : ((r : ℂ) - starRingEnd ℂ ρ) + ((r : ℂ) - ρ) = ((2 * (r - ρ.re) : ℝ) : ℂ) := by
    rw [h1, h2]
    push_cast
    ring
  rw [hnum, show ((2 * (r - ρ.re) : ℝ) : ℂ) / (((r - ρ.re) ^ 2 + ρ.im ^ 2 : ℝ) : ℂ) =
      (((2 * (r - ρ.re)) / ((r - ρ.re) ^ 2 + ρ.im ^ 2) : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_re]
  ring

private lemma summable_re_zero_term (D : CompletedLData) {r : ℝ} (hr : 1 ≤ r) :
    Summable (fun p : DivisorZeroIndex₀ D.g Set.univ =>
      (r - p.val.re) / ((r - p.val.re) ^ 2 + p.val.im ^ 2)) := by
  have hrC : (1 : ℝ) ≤ (r : ℂ).re := by simpa using hr
  have hsm := (Complex.reCLM.hasSum
    (summable_pair_sub D (D.g_ne_zero_of_one_le_re hrC)).hasSum).summable
  refine (hsm.mul_left (1 / 2 : ℝ)).congr fun p => ?_
  have hstrip := D.g_zeros_strip p.val (divisor_val_eq_zero D p)
  rw [Complex.reCLM_apply, re_one_div_sub_add_conj r (by linarith)]
  ring

private lemma tsum_re_zero_pair_eq (D : CompletedLData) {r : ℝ} (hr : 1 ≤ r) :
    ((1 / 2 : ℂ) * ∑' p : DivisorZeroIndex₀ D.g Set.univ,
        (1 / ((r : ℂ) - p.val) + 1 / ((r : ℂ) - starRingEnd ℂ p.val))).re =
      ∑' p : DivisorZeroIndex₀ D.g Set.univ,
        (r - p.val.re) / ((r - p.val.re) ^ 2 + p.val.im ^ 2) := by
  have hrC : (1 : ℝ) ≤ (r : ℂ).re := by simpa using hr
  have hsm := summable_pair_sub D (D.g_ne_zero_of_one_le_re hrC)
  have hre : (∑' p : DivisorZeroIndex₀ D.g Set.univ,
      (1 / ((r : ℂ) - p.val) + 1 / ((r : ℂ) - starRingEnd ℂ p.val))).re =
      ∑' p : DivisorZeroIndex₀ D.g Set.univ,
        (1 / ((r : ℂ) - p.val) + 1 / ((r : ℂ) - starRingEnd ℂ p.val)).re :=
    (Complex.reCLM.hasSum hsm.hasSum).tsum_eq.symm
  rw [show ((1 / 2 : ℂ) * ∑' p : DivisorZeroIndex₀ D.g Set.univ,
      (1 / ((r : ℂ) - p.val) + 1 / ((r : ℂ) - starRingEnd ℂ p.val))).re =
      (1 / 2 : ℝ) * (∑' p : DivisorZeroIndex₀ D.g Set.univ,
        (1 / ((r : ℂ) - p.val) + 1 / ((r : ℂ) - starRingEnd ℂ p.val))).re by
    simp, hre, ← tsum_mul_left]
  refine tsum_congr fun p => ?_
  have hstrip := D.g_zeros_strip p.val (divisor_val_eq_zero D p)
  rw [re_one_div_sub_add_conj r (by linarith)]
  ring

private lemma divisor_g_simple_in_region (D : CompletedLData) {d : ℝ} (hd3 : 3 ≤ d)
    (hS_unique : {s ∈ starkZeroRegion d | D.f s = 0}.Subsingleton)
    (hS_simple : ∀ s ∈ starkZeroRegion d, D.f s = 0 → deriv D.f s ≠ 0) :
    {p : DivisorZeroIndex₀ D.g Set.univ | p.val ∈ starkZeroRegion d}.Subsingleton := by
  intro p hp q hq
  have hlog : 1 < Real.log d := Cslib.ForMathlib.Real.one_lt_log_of_three_le hd3
  have hinv_lt : (4 * Real.log d)⁻¹ < 1 / 4 := by
    rw [inv_lt_comm₀ (by positivity) (by norm_num)]
    linarith
  have hp_pos : 0 < p.val.re := by linarith [hp.1]
  have hq_pos : 0 < q.val.re := by linarith [hq.1]
  have hfp : D.f p.val = 0 := D.f_eq_zero_of_g_eq_zero hp_pos (divisor_val_eq_zero D p)
  have hfq : D.f q.val = 0 := D.f_eq_zero_of_g_eq_zero hq_pos (divisor_val_eq_zero D q)
  have hpq_val : p.val = q.val := hS_unique ⟨hp, hfp⟩ ⟨hq, hfq⟩
  have hmem := D.re_pos_mem_poleFreeSet hp_pos
  have hev : D.g =ᶠ[𝓝 p.val] fun w => CompletedLData.gammaPrefix D w * D.f w :=
    Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_re).mem_nhds hp_pos)
      fun w hw => D.g_eq_of_re_pos w hw
  have hd_eq : deriv D.g p.val =
      deriv (CompletedLData.gammaPrefix D) p.val * D.f p.val +
        CompletedLData.gammaPrefix D p.val * deriv D.f p.val := by
    rw [hev.deriv_eq, deriv_fun_mul (D.gammaPrefix_differentiableAt hmem) (D.f_entire p.val)]
  rw [hfp, mul_zero, zero_add] at hd_eq
  have hdg_ne : deriv D.g p.val ≠ 0 :=
    hd_eq ▸ mul_ne_zero (D.gammaPrefix_ne_zero hmem) (hS_simple p.val hp hfp)
  have hord1 : analyticOrderAt D.g p.val = 1 :=
    (D.g_order_one.differentiable.analyticAt p.val).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
      (divisor_val_eq_zero D p) hdg_ne
  have han := D.g_order_one.differentiable.differentiableOn.analyticOnNhd isOpen_univ
  have hp_idx : p.idx < 1 := by
    have h := p.idx_lt
    rwa [divisor_eq_analyticOrderNatAt han (mem_univ _), analyticOrderNatAt, hord1] at h
  have hq_idx : q.idx < 1 := by
    have h := q.idx_lt
    rwa [← hpq_val, divisor_eq_analyticOrderNatAt han (mem_univ _), analyticOrderNatAt, hord1] at h
  exact DivisorZeroIndex₀.ext hpq_val (by omega)

open Classical in
private lemma zero_sum_le (D : CompletedLData) {d : ℝ} (hd3 : 3 ≤ d)
    (hS_unique : {s ∈ starkZeroRegion d | D.f s = 0}.Subsingleton)
    (hS_simple : ∀ s ∈ starkZeroRegion d, D.f s = 0 → deriv D.f s ≠ 0)
    {σ : ℝ} (hσ1 : 1 ≤ σ) (hσ0 : σ ≤ 1 + (4 * Real.log d)⁻¹) :
    ∑' p : DivisorZeroIndex₀ D.g Set.univ,
        (σ - p.val.re) / ((σ - p.val.re) ^ 2 + p.val.im ^ 2) ≤
      (if h : ∃ s ∈ starkZeroRegion d, D.f s = 0 then 1 / (σ - h.choose.re) else 0) +
        2 * ∑' p : DivisorZeroIndex₀ D.g Set.univ,
          (1 + (4 * Real.log d)⁻¹ - p.val.re) /
            ((1 + (4 * Real.log d)⁻¹ - p.val.re) ^ 2 + p.val.im ^ 2) := by
  set σ₀ : ℝ := 1 + (4 * Real.log d)⁻¹
  set B : ℝ := if h : ∃ s ∈ starkZeroRegion d, D.f s = 0 then 1 / (σ - h.choose.re) else 0
  have hlog : 1 < Real.log d := Cslib.ForMathlib.Real.one_lt_log_of_three_le hd3
  have hinv_lt : (4 * Real.log d)⁻¹ < 1 / 4 := by
    rw [inv_lt_comm₀ (by positivity) (by norm_num)]
    linarith
  have hσ0_ge : 1 ≤ σ₀ := by
    dsimp only [σ₀]
    linarith [show (0 : ℝ) < (4 * Real.log d)⁻¹ by positivity]
  have hsub := divisor_g_simple_in_region D hd3 hS_unique hS_simple
  let bterm : DivisorZeroIndex₀ D.g Set.univ → ℝ := fun p =>
    if p.val ∈ starkZeroRegion d then 1 / (σ - p.val.re) else 0
  have h_bterm_le : ∑' p : DivisorZeroIndex₀ D.g Set.univ, bterm p ≤ B := by
    by_cases hmem : ∃ p : DivisorZeroIndex₀ D.g Set.univ, p.val ∈ starkZeroRegion d
    · obtain ⟨p₀, hp₀⟩ := hmem
      have hts : ∑' p : DivisorZeroIndex₀ D.g Set.univ, bterm p = 1 / (σ - p₀.val.re) := by
        rw [tsum_eq_single p₀]
        · simp [bterm, hp₀]
        · intro p hp
          by_cases hps : p.val ∈ starkZeroRegion d
          · exact False.elim (hp (hsub hps hp₀))
          · simp [bterm, hps]
      have hfp₀ : D.f p₀.val = 0 :=
        D.f_eq_zero_of_g_eq_zero (by linarith [hp₀.1]) (divisor_val_eq_zero D p₀)
      have hex : ∃ s ∈ starkZeroRegion d, D.f s = 0 := ⟨p₀.val, hp₀, hfp₀⟩
      have heq_ch : hex.choose = p₀.val := hS_unique hex.choose_spec ⟨hp₀, hfp₀⟩
      simp only [B, dite_eq_left hex, heq_ch, hts]
      exact le_rfl
    · push Not at hmem
      have hts : ∑' p : DivisorZeroIndex₀ D.g Set.univ, bterm p = 0 := by
        simp [bterm, hmem]
      rw [hts]
      dsimp only [B]
      split_ifs with hex
      · have hre := (stark_exceptional_zero_is_real D hd3 hS_unique hex.choose_spec.1
          hex.choose_spec.2).2.2
        exact one_div_nonneg.mpr (by linarith)
      · exact le_rfl
  have hsumm_b : Summable bterm :=
    summable_of_hasFiniteSupport <| hsub.finite.subset fun p hp => by
      by_contra hnot
      simp only [Set.mem_ofPred_eq] at hnot
      exact hp (by simp [bterm, hnot])
  have hsumm_σ := summable_re_zero_term D hσ1
  have hsumm_σ0 := (summable_re_zero_term D hσ0_ge).mul_left 2
  have hpt : ∀ p : DivisorZeroIndex₀ D.g Set.univ,
      (σ - p.val.re) / ((σ - p.val.re) ^ 2 + p.val.im ^ 2) ≤
        bterm p + 2 * ((σ₀ - p.val.re) / ((σ₀ - p.val.re) ^ 2 + p.val.im ^ 2)) := by
    intro p
    have hstrip := D.g_zeros_strip p.val (divisor_val_eq_zero D p)
    by_cases hp : p.val ∈ starkZeroRegion d
    · have hfp : D.f p.val = 0 :=
        D.f_eq_zero_of_g_eq_zero (by linarith [hp.1]) (divisor_val_eq_zero D p)
      have him : p.val.im = 0 :=
        (stark_exceptional_zero_is_real D hd3 hS_unique hp hfp).1
      have hnn : 0 ≤ 2 * ((σ₀ - p.val.re) / ((σ₀ - p.val.re) ^ 2 + p.val.im ^ 2)) :=
        mul_nonneg two_pos.le (div_nonneg (by linarith) (by positivity))
      have hEq : (σ - p.val.re) / ((σ - p.val.re) ^ 2 + p.val.im ^ 2) = 1 / (σ - p.val.re) := by
        have hne : σ - p.val.re ≠ 0 := by linarith
        rw [him]
        field_simp [hne]
        ring
      simp only [bterm, ite_eq_left hp]
      linarith
    · simp only [bterm, ite_eq_right hp, zero_add]
      have hcond : σ₀ - p.val.re < 2 * |p.val.im| ∨ (1 / 2) * (σ₀ - p.val.re) ≤ σ - p.val.re := by
        by_contra hnot
        push Not at hnot
        have hre_le : 1 - p.val.re ≤ (4 * Real.log d)⁻¹ := by
          dsimp only [σ₀] at hnot
          linarith [hnot.2, hσ1]
        have him_le : |p.val.im| ≤ (4 * Real.log d)⁻¹ := by
          dsimp only [σ₀] at hnot
          linarith [hnot.1, hre_le]
        exact hp ⟨hre_le, him_le⟩
      have hle := h_div_sq_add_sq_le_two (x := σ - p.val.re) (x₁ := σ₀ - p.val.re)
        (y := |p.val.im|) (by linarith) (by linarith) (abs_nonneg _) hcond
      simpa only [sq_abs] using hle
  calc ∑' p : DivisorZeroIndex₀ D.g Set.univ,
        (σ - p.val.re) / ((σ - p.val.re) ^ 2 + p.val.im ^ 2)
      ≤ ∑' p : DivisorZeroIndex₀ D.g Set.univ,
          (bterm p + 2 * ((σ₀ - p.val.re) / ((σ₀ - p.val.re) ^ 2 + p.val.im ^ 2))) :=
        hsumm_σ.tsum_le_tsum hpt (hsumm_b.add hsumm_σ0)
    _ = (∑' p : DivisorZeroIndex₀ D.g Set.univ, bterm p) +
          2 * ∑' p : DivisorZeroIndex₀ D.g Set.univ,
            (σ₀ - p.val.re) / ((σ₀ - p.val.re) ^ 2 + p.val.im ^ 2) := by
        rw [hsumm_b.tsum_add hsumm_σ0, tsum_mul_left]
    _ ≤ B + 2 * ∑' p : DivisorZeroIndex₀ D.g Set.univ,
          (σ₀ - p.val.re) / ((σ₀ - p.val.re) ^ 2 + p.val.im ^ 2) := by
        linarith

private lemma monotone_gamma_comb {k x x₀ : ℝ} (hk : 0 ≤ k) (hx : 1 / 2 ≤ x)
    (hx0 : 0 < x₀) (hx0_5 : x₀ ≤ 5 / 4) :
    -(k * (deriv Real.Gamma x / Real.Gamma x)) +
        2 * (k * (deriv Real.Gamma x₀ / Real.Gamma x₀)) ≤
      -(k * (deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2))) := by
  have hmono : -(deriv Real.Gamma x / Real.Gamma x) ≤
      -(deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2)) :=
    neg_le_neg (monotoneOn_logDeriv_realGamma (by norm_num) (show 0 < x by linarith) hx)
  have h1 := mul_le_mul_of_nonneg_left hmono hk
  have h2 : 2 * (k * (deriv Real.Gamma x₀ / Real.Gamma x₀)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos zero_le_two
      (mul_nonpos_of_nonneg_of_nonpos hk
        (logDeriv_realGamma_neg_of_le_five_fourths hx0 hx0_5).le)
  linarith

open Classical in
private lemma stark_logDeriv_f_le_of_mem_Icc (D : CompletedLData) {c₁ d : ℝ}
    (hd3 : 3 ≤ d)
    (hlogDeriv : ∀ σ : ℝ, 1 < σ → σ ≤ 5 / 4 →
      (logDeriv D.f σ).re ≤ 1 / σ + 1 / (σ - 1) + c₁ * Real.log D.α)
    (hS_unique : {s ∈ starkZeroRegion d | D.f s = 0}.Subsingleton)
    (hS_simple : ∀ s ∈ starkZeroRegion d, D.f s = 0 → deriv D.f s ≠ 0)
    {σ : ℝ} (hσ1 : 1 ≤ σ) (hσ0 : σ ≤ 1 + (4 * Real.log d)⁻¹) :
    (logDeriv D.f (σ : ℂ)).re ≤
      (if h : ∃ s ∈ starkZeroRegion d, D.f s = 0 then 1 / (σ - h.choose.re) else 0) +
        (2 / (1 + (4 * Real.log d)⁻¹) + 2 / ((1 + (4 * Real.log d)⁻¹) - 1) +
          (2 * c₁ + 1 / 2) * Real.log D.α -
          (((D.a + D.b + 2 * D.c : ℕ) : ℝ) / 2) *
            (deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2))) := by
  set σ₀ : ℝ := 1 + (4 * Real.log d)⁻¹
  set n : ℝ := ((D.a + D.b + 2 * D.c : ℕ) : ℝ)
  have hlog : 1 < Real.log d := Cslib.ForMathlib.Real.one_lt_log_of_three_le hd3
  have hinv_lt : (4 * Real.log d)⁻¹ < 1 / 4 := by
    rw [inv_lt_comm₀ (by positivity) (by norm_num)]
    linarith
  have hσ0_gt1 : 1 < σ₀ := by
    dsimp only [σ₀]
    linarith [show (0 : ℝ) < (4 * Real.log d)⁻¹ by positivity]
  have hσ0_lt : σ₀ < 5 / 4 := by dsimp only [σ₀]; linarith
  have hlemma1_real : ∀ r : ℝ, 1 ≤ r →
      ∑' p : DivisorZeroIndex₀ D.g Set.univ,
          (r - p.val.re) / ((r - p.val.re) ^ 2 + p.val.im ^ 2) =
        (1 / 2 : ℝ) * Real.log D.α +
          ((D.a : ℝ) / 2) * (deriv Real.Gamma (r / 2) / Real.Gamma (r / 2)) +
          ((D.b : ℝ) / 2) * (deriv Real.Gamma ((r + 1) / 2) / Real.Gamma ((r + 1) / 2)) +
          (D.c : ℝ) * (deriv Real.Gamma r / Real.Gamma r) +
          (logDeriv D.f (r : ℂ)).re := by
    intro r hr
    have hrC : (1 : ℝ) ≤ (r : ℂ).re := by simpa using hr
    have ha' : D.a ≠ 0 → ∀ m : ℕ, (r : ℂ) / 2 ≠ -(m : ℂ) := fun _ m => by
      rw [show (r : ℂ) / 2 = ((r / 2 : ℝ) : ℂ) by push_cast; rfl]
      exact ne_neg_natCast_of_pos (by linarith) m
    have hb' : D.b ≠ 0 → ∀ m : ℕ, ((r : ℂ) + 1) / 2 ≠ -(m : ℂ) := fun _ m => by
      rw [show ((r : ℂ) + 1) / 2 = (((r + 1) / 2 : ℝ) : ℂ) by push_cast; rfl]
      exact ne_neg_natCast_of_pos (by linarith) m
    have hc' : D.c ≠ 0 → ∀ m : ℕ, (r : ℂ) ≠ -(m : ℂ) := fun _ m =>
      ne_neg_natCast_of_pos (by linarith) m
    have h1 := congrArg Complex.re (stark_lemma_one D (D.g_ne_zero_of_one_le_re hrC) ha' hb' hc')
    rw [tsum_re_zero_pair_eq D hr] at h1
    have hdig1 : ((D.a : ℂ) / 2 * Complex.digamma ((r : ℂ) / 2)).re =
        ((D.a : ℝ) / 2) * (deriv Real.Gamma (r / 2) / Real.Gamma (r / 2)) := by
      rw [show (r : ℂ) / 2 = ((r / 2 : ℝ) : ℂ) by push_cast; rfl,
        re_digamma_of_pos (by linarith)]
      push_cast
      simp
    have hdig2 : ((D.b : ℂ) / 2 * Complex.digamma (((r : ℂ) + 1) / 2)).re =
        ((D.b : ℝ) / 2) * (deriv Real.Gamma ((r + 1) / 2) / Real.Gamma ((r + 1) / 2)) := by
      rw [show ((r : ℂ) + 1) / 2 = (((r + 1) / 2 : ℝ) : ℂ) by push_cast; rfl,
        re_digamma_of_pos (by linarith)]
      push_cast
      simp
    have hdig3 : ((D.c : ℂ) * Complex.digamma (r : ℂ)).re =
        (D.c : ℝ) * (deriv Real.Gamma r / Real.Gamma r) := by
      rw [re_digamma_of_pos (by linarith)]
      push_cast
      simp
    simpa only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, Complex.one_re, Complex.div_ofNat_re, Complex.one_im, zero_div, zero_mul,
      hdig1, hdig2, hdig3] using h1
  have hsum_le := zero_sum_le D hd3 hS_unique hS_simple hσ1 hσ0
  rw [hlemma1_real σ hσ1, hlemma1_real σ₀ hσ0_gt1.le] at hsum_le
  have ha_bd := monotone_gamma_comb (k := (D.a : ℝ) / 2) (x := σ / 2) (x₀ := σ₀ / 2)
    (by positivity) (by linarith) (by linarith) (by linarith)
  have hb_bd := monotone_gamma_comb (k := (D.b : ℝ) / 2) (x := (σ + 1) / 2) (x₀ := (σ₀ + 1) / 2)
    (by positivity) (by linarith) (by linarith) (by linarith)
  have hc_bd := monotone_gamma_comb (k := (D.c : ℝ)) (x := σ) (x₀ := σ₀)
    (Nat.cast_nonneg D.c) (by linarith) (by linarith) hσ0_lt.le
  have hi := hlogDeriv σ₀ hσ0_gt1 hσ0_lt.le
  have h2 : ∀ a₁ a₂ a₃ a₄ a₅ : ℝ,
      2 * (a₁ + a₂ + a₃ + a₄ + a₅) = 2 * a₁ + 2 * a₂ + 2 * a₃ + 2 * a₄ + 2 * a₅ := by
    intro _ _ _ _ _; ring
  rw [h2] at hsum_le
  have hneg : -(n / 2 * (deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2))) =
      -((D.a : ℝ) / 2 * (deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2))) -
        ((D.b : ℝ) / 2 * (deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2))) -
        (D.c : ℝ) * (deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2)) := by
    dsimp only [n]
    push_cast
    ring
  have hc_expand : (2 * c₁ + 1 / 2) * Real.log D.α =
      2 * (c₁ * Real.log D.α) + (1 / 2 : ℝ) * Real.log D.α := by
    ring
  have hdiv1 : 2 * (1 / σ₀) = 2 / σ₀ := by ring
  have hdiv2 : 2 * (1 / (σ₀ - 1)) = 2 / (σ₀ - 1) := by ring
  linarith

private lemma bracket_mul_lt_log_const {α c₁ c₂ d : ℝ} {n : ℕ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 < c₂) (hd3 : 3 ≤ d) (hdα : α ≤ d) (hα : 0 < α)
    (hlogd : c₂⁻¹ * (n : ℝ) ≤ Real.log d) :
    (2 / (1 + (4 * Real.log d)⁻¹) + 2 / ((1 + (4 * Real.log d)⁻¹) - 1) +
        (2 * c₁ + 1 / 2) * Real.log α -
        ((n : ℝ) / 2) * (deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2))) *
        ((1 + (4 * Real.log d)⁻¹) - 1) <
      Real.log (starkConst c₁ c₂) := by
  set σ₀ : ℝ := 1 + (4 * Real.log d)⁻¹
  have hlog : 1 < Real.log d := Cslib.ForMathlib.Real.one_lt_log_of_three_le hd3
  have hσ₀_gt1 : 1 < σ₀ := by
    dsimp only [σ₀]
    linarith [show (0 : ℝ) < (4 * Real.log d)⁻¹ by positivity]
  have hsub : σ₀ - 1 = (4 * Real.log d)⁻¹ := by dsimp only [σ₀]; ring
  have hsub_pos : 0 < σ₀ - 1 := by linarith
  have hsub_lt : σ₀ - 1 < 1 / 4 := by
    rw [hsub, inv_lt_comm₀ (by positivity) (by norm_num)]
    linarith
  have ht1 : (2 / σ₀) * (σ₀ - 1) < 2 * (1 / 4 : ℝ) := by
    have h2σ : 2 / σ₀ < 2 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
    nlinarith
  have ht2 : (2 / (σ₀ - 1)) * (σ₀ - 1) = 2 := by field_simp [hsub_pos.ne']
  have ht3 : ((2 * c₁ + 1 / 2) * Real.log α) * (σ₀ - 1) ≤ (1 / 4 : ℝ) * (2 * c₁ + 1 / 2) := by
    have hlog_le : Real.log α ≤ Real.log d := Real.log_le_log hα hdα
    have hdiv_le : Real.log α * (σ₀ - 1) ≤ 1 / 4 := by
      rw [hsub, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith
    have hcoef : 0 ≤ 2 * c₁ + 1 / 2 := by linarith
    nlinarith
  have ht4 : (-((n : ℝ) / 2) * (deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2))) * (σ₀ - 1) ≤
      -(c₂ / 8) * (deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2)) := by
    have hneg_gamma : 0 < -(deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2)) :=
      neg_pos.mpr (logDeriv_realGamma_neg_of_le_five_fourths (by norm_num) (by norm_num))
    have hn_le : (n : ℝ) ≤ c₂ * Real.log d := (inv_mul_le_iff₀ hc₂).mp hlogd
    have hn_sub : (n : ℝ) * (σ₀ - 1) ≤ c₂ / 4 := by
      rw [hsub, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith
    nlinarith
  have hlogc : Real.log (starkConst c₁ c₂) =
      21 / 8 + c₁ / 2 - c₂ / 8 * (deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2)) := by
    rw [starkConst, Real.log_exp]
  rw [hlogc]
  linarith

private lemma hasDerivAt_log_re_f (D : CompletedLData) {x : ℝ} (hx : 1 ≤ x) :
    HasDerivAt (fun t : ℝ => Real.log ((D.f (t : ℂ)).re)) (logDeriv D.f (x : ℂ)).re x := by
  have hfre := D.f_pos_of_one_le hx
  have hC : HasDerivAt (fun t : ℝ => D.f (t : ℂ)) (deriv D.f (x : ℂ)) x :=
    (D.f_entire (x : ℂ)).hasDerivAt.comp_ofReal
  have hR : HasDerivAt (fun t : ℝ => (D.f (t : ℂ)).re) (deriv D.f (x : ℂ)).re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hC
  have him_eq : (fun t : ℝ => (D.f (t : ℂ)).im) = fun _ => (0 : ℝ) := by
    ext t
    have hc := D.f_conj (t : ℂ)
    rw [Complex.conj_ofReal] at hc
    exact Complex.conj_eq_iff_im.mp hc.symm
  have hderiv_im : (deriv D.f (x : ℂ)).im = 0 := by
    have hIm : HasDerivAt (fun t : ℝ => (D.f (t : ℂ)).im) (deriv D.f (x : ℂ)).im x :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hC
    rw [him_eq] at hIm
    exact hIm.unique (hasDerivAt_const x (0 : ℝ))
  have hld_re : (logDeriv D.f (x : ℂ)).re = (deriv D.f (x : ℂ)).re / (D.f (x : ℂ)).re := by
    rw [logDeriv_apply]
    have h1 : deriv D.f (x : ℂ) = ((deriv D.f (x : ℂ)).re : ℂ) := Complex.ext rfl hderiv_im
    have h2 : D.f (x : ℂ) = ((D.f (x : ℂ)).re : ℂ) := Complex.ext rfl hfre.1
    conv_lhs => rw [h1, h2, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [hld_re]
  simpa [div_eq_mul_inv] using hR.log hfre.2.ne'

/-- **Stark (1974), Section 2, Lemma 2, Eqs. (6)–(7) (pp. 137–139)**:
under `D : CompletedLData` (with `n = D.a + D.b + 2 * D.c`), `0 ≤ c₁`, `0 < c₂`, `3 ≤ d`,
`D.α ≤ d`, `c₂⁻¹ * n ≤ log d`, the logarithmic-derivative bound
`(logDeriv D.f σ).re ≤ 1 / σ + 1 / (σ - 1) + c₁ * log D.α` for `1 < σ ≤ 5 / 4`, and at most
one zero (counted with multiplicity: `hS_unique`, `hS_simple`) of `D.f` in
`starkZeroRegion d`, we have
`(starkConst c₁ c₂)⁻¹ * starkZeroFactor D.f d * (D.f σ₀).re < (D.f 1).re`
where `σ₀ = 1 + (4 * log d)⁻¹`.

Notes on source correspondence:
- Eq. (6) of [Stark1974] (p. 138) states the non-strict inequality `f(1) ≥ c₃⁻¹ E f(σ₀)`;
  Stark's derivation on p. 139 proves `<` since `d ≥ 3 > e` gives `σ₀ > 1` and
  `σ₀ - 1 = (4 log d)⁻¹ < 1/4` (so `(2 / σ₀) * (σ₀ - 1) < 2 * (1/4)`), and `≥` follows by `.le`.
- [Stark1974] (p. 137) writes "positive numbers `c₁, c₂` and `d`" and then uses `c₁ = 0` in
  Lemma 4 (p. 140); the proof only requires `0 ≤ c₁`.
- Hypothesis (i) on p. 138 is printed `1 ≤ σ ≤ 5/4`, intended as `1 < σ ≤ 5/4` since
  `1 / (σ - 1)` has a pole at `σ = 1` and is only evaluated at `σ = σ₀ ∈ (1, 5/4)`. -/
theorem stark_lemma_two (D : CompletedLData) {c₁ c₂ d : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 < c₂) (hd3 : 3 ≤ d) (hdα : D.α ≤ d)
    (hlogd : c₂⁻¹ * ((D.a + D.b + 2 * D.c : ℕ) : ℝ) ≤ Real.log d)
    (hlogDeriv : ∀ σ : ℝ, 1 < σ → σ ≤ 5 / 4 →
      (logDeriv D.f σ).re ≤ 1 / σ + 1 / (σ - 1) + c₁ * Real.log D.α)
    (hS_unique : {s ∈ starkZeroRegion d | D.f s = 0}.Subsingleton)
    (hS_simple : ∀ s ∈ starkZeroRegion d, D.f s = 0 → deriv D.f s ≠ 0) :
    (starkConst c₁ c₂)⁻¹ * starkZeroFactor D.f d *
        (D.f ((1 + (4 * Real.log d)⁻¹ : ℝ) : ℂ)).re <
      (D.f 1).re := by
  classical
  let σ₀ : ℝ := 1 + (4 * Real.log d)⁻¹
  have hlog : 1 < Real.log d := Cslib.ForMathlib.Real.one_lt_log_of_three_le hd3
  have hσ₀_gt1 : 1 < σ₀ := by
    dsimp only [σ₀]
    linarith [show (0 : ℝ) < (4 * Real.log d)⁻¹ by positivity]
  let K : ℝ := 2 / σ₀ + 2 / (σ₀ - 1) + (2 * c₁ + 1 / 2) * Real.log D.α -
    (((D.a + D.b + 2 * D.c : ℕ) : ℝ) / 2) * (deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2))
  let B : ℝ → ℝ := fun σ =>
    if h : ∃ s ∈ starkZeroRegion d, D.f s = 0 then 1 / (σ - h.choose.re) else 0
  have hB_props : ContinuousOn B (Set.uIcc 1 σ₀) ∧
      ∫ σ in (1 : ℝ)..σ₀, B σ = -Real.log (starkZeroFactor D.f d) ∧
      0 < starkZeroFactor D.f d := by
    by_cases hex : ∃ s ∈ starkZeroRegion d, D.f s = 0
    · have hreal := stark_exceptional_zero_is_real D hd3 hS_unique hex.choose_spec.1
        hex.choose_spec.2
      let β₀ : ℝ := hex.choose.re
      have hβ1 : β₀ < 1 := hreal.2.2
      have hE : starkZeroFactor D.f d = (1 - β₀) / (σ₀ - β₀) := by
        unfold starkZeroFactor
        rw [dite_eq_left hex]
      have hB_eq : B = fun σ => 1 / (σ - β₀) := by
        ext σ
        simp only [B, dite_eq_left hex, β₀]
      have hd_log : ∀ x ∈ Set.uIcc (1 : ℝ) σ₀,
          HasDerivAt (fun t : ℝ => Real.log (t - β₀)) (1 / (x - β₀)) x := fun x hx => by
        rw [Set.uIcc_of_le hσ₀_gt1.le] at hx
        have hpos : x - β₀ ≠ 0 := by linarith [hx.1]
        simpa [one_div] using ((hasDerivAt_id x).sub_const β₀).log hpos
      have hcont : ContinuousOn (fun t : ℝ => 1 / (t - β₀)) (Set.uIcc 1 σ₀) :=
        continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun x hx => by
          rw [Set.uIcc_of_le hσ₀_gt1.le] at hx; linarith [hx.1]
      refine ⟨hB_eq ▸ hcont, ?_, ?_⟩
      · rw [hB_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt hd_log hcont.intervalIntegrable,
          hE, Real.log_div (by linarith) (by linarith)]
        ring
      · rw [hE]
        exact div_pos (by linarith) (by linarith)
    · have hB_eq : B = fun _ => (0 : ℝ) := by
        ext σ
        simp only [B, dite_eq_right hex]
      have hE : starkZeroFactor D.f d = 1 := by
        unfold starkZeroFactor
        rw [dite_eq_right hex]
      refine ⟨hB_eq ▸ continuousOn_const, ?_, hE.symm ▸ zero_lt_one⟩
      simp [hB_eq, hE]
  rcases hB_props with ⟨hB_cont, hB_int, hE_pos⟩
  have hcont_f : ContinuousOn (fun t : ℝ => (logDeriv D.f (t : ℂ)).re) (Set.uIcc 1 σ₀) := by
    refine Complex.continuous_re.comp_continuousOn ?_
    have hdf_cont : Continuous (fun t : ℝ => deriv D.f (t : ℂ)) :=
      ((D.f_entire.contDiff (n := 1)).continuous_deriv le_rfl).comp Complex.continuous_ofReal
    refine hdf_cont.continuousOn.div
      (D.f_entire.continuous.comp Complex.continuous_ofReal).continuousOn fun t ht => ?_
    rw [Set.uIcc_of_le hσ₀_gt1.le] at ht
    have hp := (D.f_pos_of_one_le ht.1).2
    intro h0
    rw [h0] at hp
    simp at hp
  have hf_int : ∫ σ in (1 : ℝ)..σ₀, (logDeriv D.f (σ : ℂ)).re =
      Real.log (D.f (σ₀ : ℂ)).re - Real.log (D.f (1 : ℂ)).re :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hasDerivAt_log_re_f D ((Set.uIcc_of_le hσ₀_gt1.le ▸ hx).1))
      hcont_f.intervalIntegrable
  have hint_le : ∫ σ in (1 : ℝ)..σ₀, (logDeriv D.f (σ : ℂ)).re ≤
      ∫ σ in (1 : ℝ)..σ₀, (B σ + K) :=
    intervalIntegral.integral_mono_on hσ₀_gt1.le hcont_f.intervalIntegrable
      (hB_cont.add continuousOn_const).intervalIntegrable fun σ hσ =>
        stark_logDeriv_f_le_of_mem_Icc D hd3 hlogDeriv hS_unique hS_simple hσ.1 hσ.2
  rw [intervalIntegral.integral_add hB_cont.intervalIntegrable intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, mul_comm (σ₀ - 1) K, hB_int, hf_int] at hint_le
  have hlt : K * (σ₀ - 1) < Real.log (starkConst c₁ c₂) :=
    bracket_mul_lt_log_const hc₁ hc₂ hd3 hdα D.α_pos hlogd
  have hc3_pos : 0 < starkConst c₁ c₂ := starkConst_pos c₁ c₂
  have hfσ₀_pos : 0 < (D.f (σ₀ : ℂ)).re := (D.f_pos_of_one_le hσ₀_gt1.le).2
  have hf1_pos : 0 < (D.f (1 : ℂ)).re := (D.f_pos_of_one_le le_rfl).2
  have hlog_ineq : Real.log ((starkConst c₁ c₂)⁻¹ * starkZeroFactor D.f d * (D.f (σ₀ : ℂ)).re) <
      Real.log (D.f (1 : ℂ)).re := by
    rw [Real.log_mul (mul_pos (inv_pos.mpr hc3_pos) hE_pos).ne' hfσ₀_pos.ne',
      Real.log_mul (inv_pos.mpr hc3_pos).ne' hE_pos.ne', Real.log_inv]
    linarith
  exact (Real.log_lt_log_iff (mul_pos (mul_pos (inv_pos.mpr hc3_pos) hE_pos) hfσ₀_pos)
    hf1_pos).mp hlog_ineq

end Cslib.NumberTheory.StarkSiegelZero
