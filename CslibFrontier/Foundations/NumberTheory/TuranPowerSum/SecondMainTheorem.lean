/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.NumberTheory.TuranPowerSum.PowerSumIdentity

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turán's Second Main Theorem

This module proves Turán's Second Main Theorem on generalized power sums with the Uchiyama–
Montgomery constant `8 * Real.exp 1` ([Turan1984], Theorem 8.1; [Montgomery1994], Ch. 5;
[SosTuran1955]; [Uchiyama1958]):

* `Cslib.NumberTheory.TuranPowerSum.exists_mem_Icc_prod_abs_sub_ge`: Chebyshev's minimal-deviation
  lower bound on `[a, b]`: for any `x : Fin n → ℝ` (`1 ≤ n`, `a < b`), there exists
  `r ∈ Set.Icc a b` with `2 * ((b - a) / 4) ^ n ≤ ∏ j, |r - x j|`.
* `Cslib.NumberTheory.TuranPowerSum.secondMainTheorem_of_antitone_pos`: scaling-invariant
  Second Main Theorem assuming only `0 < ‖z 0‖`.
* `Cslib.NumberTheory.TuranPowerSum.secondMainTheorem`: for `1 ≤ n`, `b z : Fin n → ℂ` with
  `Antitone (fun j => ‖z j‖)` and `1 ≤ ‖z 0‖`,
  `(n / (8 * Real.exp 1 * (m + n))) ^ n * min_{k} ‖∑ j ≤ k, b j‖ ≤`
  `max_{ν ∈ [m+1, m+n]} ‖∑ j, b j * z j ^ ν‖`.
* `Cslib.NumberTheory.TuranPowerSum.secondMainTheorem_one`: unordered unweighted Second Main
  Theorem (`b = 1`) assuming `∃ j₀, 1 ≤ ‖z j₀‖`.
* `Cslib.NumberTheory.TuranPowerSum.secondMainTheorem_of_antitone_pos`: scaling version for
  `0 < ‖z 0‖` without requiring `1 ≤ ‖z 0‖`.

## References

* [H. L. Montgomery, *Ten Lectures on the Interface Between Analytic Number Theory and Harmonic
  Analysis*][Montgomery1994]
* [V. T. Sós and P. Turán, *On some new theorems in the theory of Diophantine
  approximations*][SosTuran1955]
* [P. Turán, *On a New Method of Analysis and Its Applications*][Turan1984]
* [S. Uchiyama, *Sur un problème posé par M. Paul Turán*][Uchiyama1958]
-/

public section

namespace Cslib.NumberTheory.TuranPowerSum

open scoped BigOperators Polynomial
open Finset Polynomial

/-! ### Chebyshev minimal-deviation bound on `[a, b]` -/

private lemma monic_prod_X_sub_pos_on_Icc {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (hab : a < b)
    (x : Fin n → ℝ) :
    ∃ r ∈ Set.Icc a b, 0 < |((∏ j : Fin n, (X - C (x j))).eval r)| := by
  let M : ℝ[X] := ∏ j : Fin n, (X - C (x j))
  have hMmon : M.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (x j)
  have hMdeg : M.natDegree = n := by
    dsimp only [M]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (x j)]
    simp
  by_contra! hzero
  have hle0 : ∀ r ∈ Set.Icc a b, M.eval r = 0 := fun r hr =>
    abs_nonpos_iff.mp (hzero r hr)
  let pts : Finset ℝ := (Finset.range (n + 1)).image (fun k : ℕ => a + (k : ℝ) / n * (b - a))
  have hinj : Set.InjOn (fun k : ℕ => a + (k : ℝ) / n * (b - a)) (Finset.range (n + 1)) := by
    intro k₁ _ k₂ _ heq
    dsimp only at heq
    have hsub : ((k₁ : ℝ) - k₂) / n * (b - a) = 0 := by linear_combination heq
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    have hk : (k₁ : ℝ) = k₂ := by
      rcases mul_eq_zero.mp hsub with h | h
      · exact sub_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right hn0)
      · exact absurd h hba
    exact_mod_cast hk
  have hcard : pts.card = n + 1 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hsub_roots : pts.val ⊆ M.roots := by
    intro r hr
    rw [Finset.mem_val, Finset.mem_image] at hr
    obtain ⟨k, hk, rfl⟩ := hr
    have hk_le : (k : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hmem : a + (k : ℝ) / n * (b - a) ∈ Set.Icc a b := by
      refine ⟨by nlinarith [div_nonneg (Nat.cast_nonneg k) hn_pos.le], ?_⟩
      have hdiv : (k : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr hk_le
      nlinarith
    exact (Polynomial.mem_roots hMmon.ne_zero).mpr (hle0 _ hmem)
  have hnodup : pts.val.Nodup := pts.nodup
  have hle_roots := Multiset.card_le_card (Multiset.le_iff_subset hnodup |>.mpr hsub_roots)
  have hroots_card := Polynomial.card_roots' M
  rw [Finset.card_def] at hcard
  omega

/-- **Chebyshev's minimal-deviation bound** on `[a, b]`: for any `1 ≤ n`, `a < b`, and
`x : Fin n → ℝ`, there exists `r ∈ Set.Icc a b` such that
`2 * ((b - a) / 4) ^ n ≤ ∏ j : Fin n, |r - x j|`. -/
theorem exists_mem_Icc_prod_abs_sub_ge {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (hab : a < b)
    (x : Fin n → ℝ) :
    ∃ r ∈ Set.Icc a b, 2 * ((b - a) / 4) ^ n ≤ ∏ j : Fin n, |r - x j| := by
  let M : ℝ[X] := ∏ j : Fin n, (X - C (x j))
  have hMmon : M.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (x j)
  have hMdeg : M.natDegree = n := by
    dsimp only [M]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (x j)]
    simp
  have hcont : Continuous (fun r : ℝ => |M.eval r|) := by
    simp_rw [Polynomial.eval_eq_sum_range]
    fun_prop
  obtain ⟨r, hr_mem, hr_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab.le) hcont.continuousOn
  obtain ⟨r₁, hr₁_mem, hr₁_pos⟩ := monic_prod_X_sub_pos_on_Icc hn hab x
  have hr_pos : 0 < |M.eval r| := lt_of_lt_of_le hr₁_pos (hr_max hr₁_mem)
  let C₀ := |M.eval r|
  have hC0 : 0 < C₀ := hr_pos
  let L : ℝ[X] := C ((a + b) / 2) + C ((b - a) / 2) * X
  let P : ℝ[X] := C C₀⁻¹ * M.comp L
  have hLdeg : L.natDegree = 1 := by
    dsimp only [L]
    rw [add_comm, Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X _ (by linarith)]
  have hLlead : L.leadingCoeff = (b - a) / 2 := by
    simp [L, Polynomial.leadingCoeff, hLdeg, Polynomial.coeff_C_succ]
  have hPdeg : P.degree ≤ n := by
    have hP_nat : P.natDegree ≤ n := (Polynomial.natDegree_C_mul_le _ _).trans
      (Polynomial.natDegree_comp_le.trans (by rw [hMdeg, hLdeg, mul_one]))
    exact Polynomial.degree_le_natDegree.trans (by exact_mod_cast hP_nat)
  have hPbnd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |P.eval u| ≤ 1 := fun u ⟨hu1, hu2⟩ => by
    have hle : |M.eval ((a + b) / 2 + (b - a) / 2 * u)| ≤ C₀ :=
      hr_max ⟨by nlinarith, by nlinarith⟩
    simp only [P, L, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X, abs_mul, abs_inv, abs_of_pos hC0]
    rwa [inv_mul_eq_div, div_le_one hC0]
  have hcoeff_P : P.coeff n = C₀⁻¹ * ((b - a) / 2) ^ n := by
    have hcomp_deg : (M.comp L).natDegree = n := by
      rw [Polynomial.natDegree_comp, hMdeg, hLdeg, mul_one]
    rw [Polynomial.coeff_C_mul, show (M.comp L).coeff n = (M.comp L).leadingCoeff by
      rw [Polynomial.leadingCoeff, hcomp_deg], Polynomial.leadingCoeff_comp (by omega),
      hMmon.leadingCoeff, one_mul, hLlead, hMdeg]
  have hcheb := Polynomial.Chebyshev.coeff_le_of_forall_abs_le_one hPdeg hPbnd
  rw [hcoeff_P, inv_mul_le_iff₀ hr_pos] at hcheb
  have h2pow : (2 : ℝ) * ((b - a) / 4) ^ n ≤ C₀ := by
    have hn1 : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
    have hid : (2 : ℝ) * ((b - a) / 4) ^ n = ((b - a) / 2) ^ n / (2 : ℝ) ^ (n - 1) := by
      rw [show (b - a) / 4 = ((b - a) / 2) / 2 by ring, div_pow, hn1]; field_simp
    rw [hid, div_le_iff₀ (by positivity)]
    linarith [hcheb]
  refine ⟨r, hr_mem, h2pow.trans_eq ?_⟩
  simp [C₀, M, Polynomial.eval_prod, abs_prod]

/-! ### Outer Fourier series and radial-circle integral evaluations -/

private def IsOuterFourier (f : ℝ → ℂ) : Prop :=
  ∃ a : ℕ → ℂ, Summable (fun k => ‖a k‖) ∧
    ∀ θ : ℝ, f θ = ∑' k : ℕ, a k * Complex.exp (-((k + 1 : ℕ) : ℂ) * θ * Complex.I)

private lemma isOuterFourier_mul {f g : ℝ → ℂ} (hf : IsOuterFourier f) (hg : IsOuterFourier g) :
    IsOuterFourier (fun θ => f θ * g θ) := by
  rcases hf with ⟨a, ha_sum, ha_eq⟩
  rcases hg with ⟨b, hb_sum, hb_eq⟩
  let c : ℕ → ℂ := fun k => match k with
    | 0 => 0
    | n + 1 => ∑ kl ∈ Finset.antidiagonal n, a kl.1 * b kl.2
  have hc_sum : Summable (fun k => ‖c k‖) := by
    rw [← summable_nat_add_iff 1]
    exact summable_norm_sum_mul_antidiagonal_of_summable_norm ha_sum hb_sum
  refine ⟨c, hc_sum, fun θ => ?_⟩
  let u : ℕ → ℂ := fun k => a k * Complex.exp (-((k + 1 : ℕ) : ℂ) * θ * Complex.I)
  let v : ℕ → ℂ := fun k => b k * Complex.exp (-((k + 1 : ℕ) : ℂ) * θ * Complex.I)
  have hexp_norm : ∀ k : ℕ, ‖Complex.exp (-((k + 1 : ℕ) : ℂ) * θ * Complex.I)‖ = 1 := fun k => by
    rw [show -((k + 1 : ℕ) : ℂ) * θ * Complex.I =
      (((-((k + 1 : ℕ) : ℝ) * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hu : Summable (fun k => ‖u k‖) := by
    have h_eq : (fun k => ‖u k‖) = fun k => ‖a k‖ := funext fun k => by
      dsimp only [u]; rw [norm_mul, hexp_norm, mul_one]
    exact h_eq ▸ ha_sum
  have hv : Summable (fun k => ‖v k‖) := by
    have h_eq : (fun k => ‖v k‖) = fun k => ‖b k‖ := funext fun k => by
      dsimp only [v]; rw [norm_mul, hexp_norm, mul_one]
    exact h_eq ▸ hb_sum
  have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hu hv
  have hterm : ∀ n : ℕ, ∑ kl ∈ Finset.antidiagonal n, u kl.1 * v kl.2 =
      c (n + 1) * Complex.exp (-((n + 1 + 1 : ℕ) : ℂ) * θ * Complex.I) := fun n => by
    simp only [c, u, v, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    have hkl_eq : kl.1 + kl.2 = n := Finset.mem_antidiagonal.mp hkl
    have hexp : Complex.exp (-((kl.1 + 1 : ℕ) : ℂ) * θ * Complex.I) *
        Complex.exp (-((kl.2 + 1 : ℕ) : ℂ) * θ * Complex.I) =
        Complex.exp (-((n + 1 + 1 : ℕ) : ℂ) * θ * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      have hcast : ((kl.1 + 1 : ℕ) : ℂ) + ((kl.2 + 1 : ℕ) : ℂ) = ((n + 1 + 1 : ℕ) : ℂ) := by
        exact_mod_cast (by omega : kl.1 + 1 + (kl.2 + 1) = n + 1 + 1)
      linear_combination -(hcast * (θ : ℂ) * Complex.I)
    calc (a kl.1 * Complex.exp (-((kl.1 + 1 : ℕ) : ℂ) * θ * Complex.I)) *
          (b kl.2 * Complex.exp (-((kl.2 + 1 : ℕ) : ℂ) * θ * Complex.I))
        = (a kl.1 * b kl.2) * (Complex.exp (-((kl.1 + 1 : ℕ) : ℂ) * θ * Complex.I) *
            Complex.exp (-((kl.2 + 1 : ℕ) : ℂ) * θ * Complex.I)) := by ring
      _ = (a kl.1 * b kl.2) * Complex.exp (-((n + 1 + 1 : ℕ) : ℂ) * θ * Complex.I) := by rw [hexp]
  have hsum_c : Summable (fun k => c k * Complex.exp (-((k + 1 : ℕ) : ℂ) * θ * Complex.I)) := by
    refine Summable.of_norm ?_
    have h_eq : (fun k => ‖c k * Complex.exp (-((k + 1 : ℕ) : ℂ) * θ * Complex.I)‖) =
        fun k => ‖c k‖ := funext fun k => by rw [norm_mul, hexp_norm, mul_one]
    exact h_eq ▸ hc_sum
  dsimp only
  rw [ha_eq θ, hb_eq θ]
  change (∑' k, u k) * (∑' k, v k) = _
  rw [hprod]
  simp_rw [hterm]
  rw [hsum_c.tsum_eq_zero_add]
  simp [c]

private lemma isOuterFourier_inv_sub {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : ‖z‖ < r) :
    IsOuterFourier (fun θ => ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - z)⁻¹) := by
  let a : ℕ → ℂ := fun k => z ^ k / (r : ℂ) ^ (k + 1)
  have ha_sum : Summable (fun k => ‖a k‖) := by
    have hnorm : ∀ k, ‖a k‖ = r⁻¹ * (‖z‖ / r) ^ k := fun k => by
      simp only [a, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le]
      rw [pow_succ, div_pow]
      field_simp [hr.ne']
    simp_rw [hnorm]
    exact (summable_geometric_of_lt_one (div_nonneg (norm_nonneg _) hr.le)
      ((div_lt_one hr).mpr hz)).mul_left r⁻¹
  refine ⟨a, ha_sum, fun θ => ?_⟩
  let q : ℂ := z * (r : ℂ)⁻¹ * Complex.exp (-(θ : ℂ) * Complex.I)
  have hq_norm : ‖q‖ < 1 := by
    have hexp : ‖Complex.exp (-(θ : ℂ) * Complex.I)‖ = 1 := by
      simpa [neg_mul] using Complex.norm_exp_ofReal_mul_I (-θ)
    simp only [q, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le, hexp, mul_one]
    rw [← div_eq_mul_inv]
    exact (div_lt_one hr).mpr hz
  have hgeom := tsum_geometric_of_norm_lt_one hq_norm
  have hfac : ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - z)⁻¹ =
      (r : ℂ)⁻¹ * Complex.exp (-(θ : ℂ) * Complex.I) * (1 - q)⁻¹ := by
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hexp0 : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have hexp_inv : Complex.exp (-(θ : ℂ) * Complex.I) = (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ := by
      rw [← Complex.exp_neg]
      congr 1
      ring
    have hsub0 : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - z ≠ 0 := fun h0 => by
      have hn : r = ‖z‖ := by
        simpa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
          Complex.norm_exp_ofReal_mul_I] using congrArg norm (sub_eq_zero.mp h0)
      linarith
    have hq_eq : 1 - q =
        ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - z) *
          ((r : ℂ)⁻¹ * Complex.exp (-(θ : ℂ) * Complex.I)) := by
      simp only [q, hexp_inv]
      field_simp
    rw [hq_eq]
    field_simp [hr0, hexp0, hexp_inv, hsub0]
  dsimp only
  rw [hfac, ← hgeom, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have hexp_pow : Complex.exp (-(θ : ℂ) * Complex.I) * q ^ k =
      z ^ k / (r : ℂ) ^ k * Complex.exp (-((k + 1 : ℕ) : ℂ) * θ * Complex.I) := by
    simp only [q, mul_pow, inv_pow, ← Complex.exp_natCast_mul]
    rw [mul_left_comm, ← Complex.exp_add]
    have harg : Complex.exp (-(θ : ℂ) * Complex.I + (k : ℕ) * (-θ * Complex.I)) =
        Complex.exp (-((k + 1 : ℕ) : ℂ) * θ * Complex.I) := by
      congr 1
      push_cast
      ring
    rw [harg, div_eq_mul_inv]
  calc (r : ℂ)⁻¹ * Complex.exp (-(θ : ℂ) * Complex.I) * q ^ k
      = (r : ℂ)⁻¹ * (Complex.exp (-(θ : ℂ) * Complex.I) * q ^ k) := by ring
    _ = a k * Complex.exp (-((k + 1 : ℕ) : ℂ) * θ * Complex.I) := by
        rw [hexp_pow]
        simp only [a, pow_succ]
        ring

private lemma isOuterFourier_finset_prod_inv_sub {n : ℕ} {r : ℝ} (hr : 0 < r) (z : Fin n → ℂ)
    {S : Finset (Fin n)} (hS_ne : S.Nonempty) (hS : ∀ j ∈ S, ‖z j‖ < r) :
    IsOuterFourier (fun θ =>
      ∏ j ∈ S, ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - z j)⁻¹) := by
  classical
  induction S using Finset.induction with
  | empty => exact absurd hS_ne Finset.not_nonempty_empty
  | insert a s ha ih =>
      have ha_lt : ‖z a‖ < r := hS a (Finset.mem_insert_self a s)
      have ha_outer := isOuterFourier_inv_sub hr ha_lt
      by_cases hs : s.Nonempty
      · have hs_outer := ih hs fun j hj => hS j (Finset.mem_insert_of_mem hj)
        simpa [Finset.prod_insert ha] using isOuterFourier_mul ha_outer hs_outer
      · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
        simpa using ha_outer

private lemma integral_cexp_int_mul_I {k : ℤ} :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp ((k : ℂ) * θ * Complex.I) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp
  · have hc : (k : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    have heq : (fun θ : ℝ => Complex.exp ((k : ℂ) * θ * Complex.I)) =
        (fun θ : ℝ => Complex.exp (((k : ℂ) * Complex.I) * θ)) := by
      ext θ; congr 1; ring
    rw [heq, integral_exp_mul_complex hc]
    have h2pi : Complex.exp ((k : ℂ) * Complex.I * (2 * Real.pi : ℝ)) = 1 := by
      rw [show (k : ℂ) * Complex.I * (2 * Real.pi : ℝ) = k * (2 * Real.pi * Complex.I) by
        push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.ofReal_mul,
      Complex.ofReal_ofNat] at h2pi ⊢
    rw [h2pi, sub_self, zero_div]

private lemma integral_cexp_neg_mul_isOuterFourier (m : ℕ) {f : ℝ → ℂ} (hf : IsOuterFourier f) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-(m : ℂ) * θ * Complex.I) * f θ = 0 := by
  rcases hf with ⟨a, ha_sum, ha_eq⟩
  let F : ℕ → ℝ → ℂ := fun k θ =>
    a k * Complex.exp (-((m + k + 1 : ℕ) : ℂ) * θ * Complex.I)
  have hexp_norm : ∀ (n : ℕ) (θ : ℝ), ‖Complex.exp (-((n : ℕ) : ℂ) * θ * Complex.I)‖ = 1 :=
    fun n θ => by
      rw [show -((n : ℕ) : ℂ) * θ * Complex.I =
        (((-((n : ℕ) : ℝ) * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
  have hF_lim : ∀ θ : ℝ, HasSum (fun k => F k θ)
      (Complex.exp (-(m : ℂ) * θ * Complex.I) * f θ) := fun θ => by
    have hs : Summable (fun k => a k * Complex.exp (-((k + 1 : ℕ) : ℂ) * θ * Complex.I)) := by
      refine Summable.of_norm ?_
      have h_eq : (fun k => ‖a k * Complex.exp (-((k + 1 : ℕ) : ℂ) * θ * Complex.I)‖) =
          fun k => ‖a k‖ := funext fun k => by rw [norm_mul, hexp_norm, mul_one]
      exact h_eq ▸ ha_sum
    have hs2 := hs.hasSum.mul_left (Complex.exp (-(m : ℂ) * θ * Complex.I))
    rw [← ha_eq θ] at hs2
    refine hs2.congr_fun fun k => ?_
    simp only [F]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := 2 * Real.pi)
    (fun k _ => ‖a k‖)
    (fun k => (by fun_prop : Continuous (F k)).aestronglyMeasurable)
    (fun k => MeasureTheory.ae_of_all _ fun θ _ => by
      dsimp only [F]
      rw [norm_mul, hexp_norm, mul_one])
    (MeasureTheory.ae_of_all _ fun _ _ => ha_sum)
    intervalIntegrable_const
    (MeasureTheory.ae_of_all _ fun θ _ => hF_lim θ)
  have hterm : ∀ k : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi), F k θ = 0 := fun k => by
    simp only [F, intervalIntegral.integral_const_mul]
    have hki : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-((m + k + 1 : ℕ) : ℂ) * θ * Complex.I) = 0 := by
      have hid := integral_cexp_int_mul_I (k := -((m + k + 1 : ℕ) : ℤ))
      have hne : -((m + k + 1 : ℕ) : ℤ) ≠ 0 := by omega
      simp only [hne, ↓reduceIte, Int.cast_neg, Int.cast_natCast] at hid
      simpa [neg_mul] using hid
    rw [hki, mul_zero]
  simp_rw [hterm] at hdom
  exact hdom.tsum_eq.symm.trans tsum_zero

private lemma sub_ne_zero_of_norm_ne {a b : ℂ} (h : ‖a‖ ≠ ‖b‖) : a - b ≠ 0 :=
  fun h0 => h (congrArg norm (sub_eq_zero.mp h0))

private lemma circle_pow_inv (m : ℕ) {r : ℝ} (hr : r ≠ 0) (θ : ℝ) :
    (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ m)⁻¹ =
      (r : ℂ) ^ (-(m : ℤ)) * Complex.exp (-(m : ℂ) * θ * Complex.I) := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  rw [mul_pow, ← Complex.exp_natCast_mul, mul_inv, ← Complex.exp_neg, zpow_neg, zpow_natCast]
  congr 1; congr 1; ring

private lemma hasSum_inner_base (m : ℕ) {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : r < ‖z‖) (θ : ℝ) :
    HasSum (fun p : ℕ => z ^ (m - (p : ℤ)) * (r : ℂ) ^ ((p : ℤ) - m) *
        Complex.exp (((p : ℤ) - m : ℤ) * θ * Complex.I))
      (z ^ (m + 1) / (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ m *
        (z - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) := by
  have hz0 : z ≠ 0 := fun h0 => by rw [h0, norm_zero] at hz; linarith
  let q : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) / z
  have hq_n : ‖q‖ < 1 := by
    simpa [q, Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I] using
      (div_lt_one (hr.trans hz)).mpr hz
  have hgeom := (hasSum_geometric_of_norm_lt_one hq_n).mul_left
    (z ^ m / ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ m)
  have hfac : z ^ m / ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ m * (1 - q)⁻¹ =
      z ^ (m + 1) / (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ m *
        (z - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
    rw [show 1 - q = (z - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) / z by simp [q]; field_simp,
      inv_div, pow_succ']
    have hexp0 : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    field_simp
  rw [hfac] at hgeom
  refine hgeom.congr_fun fun p => ?_
  symm
  simp only [q, div_pow, mul_pow, ← Complex.exp_natCast_mul]
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  simp_rw [zpow_sub₀ hz0, zpow_sub₀ hr0, zpow_natCast, div_eq_mul_inv]
  have hexp_eq : (Complex.exp ((m : ℕ) * ((θ : ℂ) * Complex.I)))⁻¹ *
      Complex.exp ((p : ℕ) * ((θ : ℂ) * Complex.I)) =
      Complex.exp (((p : ℤ) - m : ℤ) * θ * Complex.I) := by
    rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [← hexp_eq]
  ring

private lemma integral_inner_base (m : ℕ) {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : r < ‖z‖) :
    (2 * Real.pi : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        z ^ (m + 1) / (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ m *
          (z - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) = 1 := by
  have hz0 : z ≠ 0 := fun h0 => by rw [h0, norm_zero] at hz; linarith
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let F : ℕ → ℝ → ℂ := fun p θ =>
    z ^ (m - (p : ℤ)) * (r : ℂ) ^ ((p : ℤ) - m) * Complex.exp (((p : ℤ) - m : ℤ) * θ * Complex.I)
  let B : ℕ → ℝ := fun p => ‖z‖ ^ m * r ^ (-(m : ℤ)) * (r / ‖z‖) ^ p
  have hB_sum : Summable B := (summable_geometric_of_lt_one (div_nonneg hr.le (hr.trans hz).le)
    ((div_lt_one (hr.trans hz)).mpr hz)).mul_left _
  have hF_bound : ∀ p (θ : ℝ), ‖F p θ‖ ≤ B p := fun p θ => by
    have hexp : ‖Complex.exp (((p : ℤ) - m : ℤ) * θ * Complex.I)‖ = 1 := by
      rw [show (((p : ℤ) - m : ℤ) : ℂ) * θ * Complex.I =
        ((((p : ℤ) - m : ℤ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    simp only [F, B, norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hr.le, hexp,
      mul_one, zpow_sub₀ (norm_pos_iff.mpr hz0).ne', zpow_sub₀ hr.ne', zpow_natCast]
    rw [div_pow, div_eq_mul_inv, div_eq_mul_inv, zpow_neg, zpow_natCast]
    exact le_of_eq (by ring)
  have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := 2 * Real.pi) (fun p _ => B p)
    (fun p => (by fun_prop : Continuous (F p)).aestronglyMeasurable)
    (fun p => MeasureTheory.ae_of_all _ fun θ _ => hF_bound p θ)
    (MeasureTheory.ae_of_all _ fun _ _ => hB_sum) intervalIntegrable_const
    (MeasureTheory.ae_of_all _ fun θ _ => hasSum_inner_base m hr hz θ)
  have hterm : ∀ p : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi), F p θ =
      if p = m then (2 * Real.pi : ℂ) else 0 := fun p => by
    simp only [F, intervalIntegral.integral_const_mul, integral_cexp_int_mul_I,
      show ((p : ℤ) - m = 0) ↔ p = m by omega]
    split_ifs with h <;> [subst h; skip] <;> simp
  rw [← hdom.tsum_eq, show ∑' p : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi), F p θ =
    (2 * Real.pi : ℂ) by simp_rw [hterm]; exact tsum_ite_eq m (fun _ => (2 * Real.pi : ℂ)),
    inv_mul_cancel₀ (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))]

private lemma integral_turan_eval_eq_one {n : ℕ} (m : ℕ) {r : ℝ} (hr : 0 < r)
    (z : Fin n → ℂ) {z₀ : ℂ} (hz₀ : r < ‖z₀‖)
    (S : Finset (Fin n)) (hS : ∀ j ∈ S, ‖z j‖ < r) :
    (2 * Real.pi : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (z₀ ^ (m + 1) / (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ m *
          (z₀ - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) *
          ∏ j ∈ S, ((z₀ - z j) / ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - z j)) = 1 := by
  classical
  induction S using Finset.induction with
  | empty => simpa using integral_inner_base m hr hz₀
  | insert a s ha ih =>
      have ha_lt : ‖z a‖ < r := hS a (Finset.mem_insert_self a s)
      have hs_lt : ∀ j ∈ s, ‖z j‖ < r := fun j hj => hS j (Finset.mem_insert_of_mem hj)
      let w : ℝ → ℂ := fun θ => (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      have hw_norm : ∀ θ : ℝ, ‖w θ‖ = r := fun θ => by
        simp [w, Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I]
      have hzw_ne (θ : ℝ) : z₀ - w θ ≠ 0 := sub_ne_zero_of_norm_ne (by linarith [hw_norm θ])
      have hwa_ne (θ : ℝ) : w θ - z a ≠ 0 := sub_ne_zero_of_norm_ne (by linarith [hw_norm θ])
      have hwj_ne : ∀ j ∈ s, ∀ θ : ℝ, w θ - z j ≠ 0 := fun j hj θ =>
        sub_ne_zero_of_norm_ne (by linarith [hw_norm θ, hs_lt j hj])
      have hw_ne0 (θ : ℝ) : w θ ≠ 0 := fun h0 => hr.ne' (by rw [← hw_norm θ, h0, norm_zero])
      let f₁ : ℝ → ℂ := fun θ =>
        (z₀ ^ (m + 1) / (w θ ^ m * (z₀ - w θ))) * ∏ j ∈ s, ((z₀ - z j) / (w θ - z j))
      let f₂ : ℝ → ℂ := fun θ =>
        (z₀ ^ (m + 1) * (∏ j ∈ s, (z₀ - z j)) * (r : ℂ) ^ (-(m : ℤ))) *
          Complex.exp (-(m : ℂ) * θ * Complex.I) * ∏ j ∈ insert a s, (w θ - z j)⁻¹
      have hsplit : ∀ θ : ℝ, (z₀ ^ (m + 1) / (w θ ^ m * (z₀ - w θ))) *
            ∏ j ∈ insert a s, ((z₀ - z j) / (w θ - z j)) = f₁ θ + f₂ θ := fun θ => by
        have hw0 : w θ ^ m ≠ 0 := pow_ne_zero _ (hw_ne0 θ)
        have hpf : (z₀ - z a) / ((z₀ - w θ) * (w θ - z a)) = (z₀ - w θ)⁻¹ + (w θ - z a)⁻¹ := by
          field_simp [hzw_ne θ, hwa_ne θ]
          ring
        have h1 : z₀ ^ (m + 1) / (w θ ^ m * (z₀ - w θ)) * ((z₀ - z a) / (w θ - z a)) =
            z₀ ^ (m + 1) / (w θ ^ m * (z₀ - w θ)) +
            z₀ ^ (m + 1) * (r : ℂ) ^ (-(m : ℤ)) * Complex.exp (-(m : ℂ) * θ * Complex.I) *
              (w θ - z a)⁻¹ := by
          rw [show z₀ ^ (m + 1) / (w θ ^ m * (z₀ - w θ)) * ((z₀ - z a) / (w θ - z a)) =
            (z₀ ^ (m + 1) / w θ ^ m) * ((z₀ - z a) / ((z₀ - w θ) * (w θ - z a))) by
              field_simp [hw0, hzw_ne θ, hwa_ne θ],
            hpf, mul_assoc (z₀ ^ (m + 1)), ← circle_pow_inv m hr.ne' θ]
          dsimp only [w] at hw0 ⊢
          field_simp [hw0, hzw_ne θ, hwa_ne θ]
        simp only [f₁, f₂, Finset.prod_insert ha, div_eq_mul_inv, Finset.prod_mul_distrib]
        linear_combination ((∏ j ∈ s, (z₀ - z j)) * ∏ j ∈ s, (w θ - z j)⁻¹) * h1
      have hf₁_cont : Continuous f₁ := Continuous.mul
        (continuous_const.div (Continuous.mul (by fun_prop) (by fun_prop))
          fun θ => mul_ne_zero (pow_ne_zero _ (hw_ne0 θ)) (hzw_ne θ))
        (continuous_finsetProd _ fun j hj => continuous_const.div (by fun_prop) (hwj_ne j hj))
      have hf₂_outer := isOuterFourier_finset_prod_inv_sub hr z (Finset.insert_nonempty a s)
        fun j hj => (Finset.mem_insert.mp hj).elim (fun h => h ▸ ha_lt) (hs_lt j)
      have hf₂_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), f₂ θ = 0 := by
        rw [show f₂ = fun θ : ℝ => (z₀ ^ (m + 1) * (∏ j ∈ s, (z₀ - z j)) * (r : ℂ) ^ (-(m : ℤ))) *
          (Complex.exp (-(m : ℂ) * θ * Complex.I) * ∏ j ∈ insert a s, (w θ - z j)⁻¹) by
            ext θ
            ring,
          intervalIntegral.integral_const_mul, integral_cexp_neg_mul_isOuterFourier m hf₂_outer,
          mul_zero]
      have hf₂_cont : Continuous f₂ :=
        Continuous.mul (Continuous.mul continuous_const (by fun_prop))
          (continuous_finsetProd _ fun j hj => Continuous.inv₀ (by fun_prop) fun θ =>
            (Finset.mem_insert.mp hj).elim (fun h => h ▸ hwa_ne θ) (fun h => hwj_ne j h θ))
      rw [intervalIntegral.integral_congr fun θ _ => hsplit θ,
        intervalIntegral.integral_add (hf₁_cont.intervalIntegrable 0 (2 * Real.pi))
          (hf₂_cont.intervalIntegrable 0 (2 * Real.pi)), hf₂_int, add_zero]
      exact ih hs_lt

/-! ### Turán–Uchiyama telescoping identity and witness polynomial -/

private lemma turan_rational_telescoping {n : ℕ} (z : Fin n → ℂ) (w z₀ : ℂ) (k : ℕ)
    (hk : k ≤ n) (hw_ne : ∀ j < k, ∀ hj : j < n, w - z ⟨j, hj⟩ ≠ 0) (hz₀_ne : w - z₀ ≠ 0) :
    ∑ s ∈ range k,
        (∏ j ∈ Finset.Ico (s + 1) k, (if hj : j < n then z₀ - z ⟨j, hj⟩ else 1)) /
          (∏ j ∈ Finset.Ico s k, (if hj : j < n then w - z ⟨j, hj⟩ else 1)) =
      (1 - (∏ j ∈ range k, (if hj : j < n then z₀ - z ⟨j, hj⟩ else 1)) /
        (∏ j ∈ range k, (if hj : j < n then w - z ⟨j, hj⟩ else 1))) / (w - z₀) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hk' : k ≤ n := Nat.le_of_succ_le hk
      have ih' := ih hk' (fun j hj => hw_ne j (Nat.lt_succ_of_lt hj))
      let num : ℕ → ℂ := fun j => if hj : j < n then z₀ - z ⟨j, hj⟩ else 1
      let den : ℕ → ℂ := fun j => if hj : j < n then w - z ⟨j, hj⟩ else 1
      have hden_ne : ∀ j < k + 1, den j ≠ 0 := fun j hj => by
        have hjn : j < n := lt_of_lt_of_le hj hk
        simp only [den, hjn, ↓reduceDIte]
        exact hw_ne j hj hjn
      have hdiff : den k - num k = w - z₀ := by
        have hkn : k < n := Nat.lt_of_succ_le hk
        simp only [den, num, hkn, ↓reduceDIte]
        ring
      have hstep : ∀ s ∈ range k,
          (∏ j ∈ Finset.Ico (s + 1) (k + 1), num j) / (∏ j ∈ Finset.Ico s (k + 1), den j) =
            (num k / den k) *
              ((∏ j ∈ Finset.Ico (s + 1) k, num j) / (∏ j ∈ Finset.Ico s k, den j)) :=
          fun s hs => by
        have hsk : s + 1 ≤ k := Finset.mem_range.mp hs
        rw [Finset.prod_Ico_succ_top hsk,
          Finset.prod_Ico_succ_top (Nat.le_of_lt (Finset.mem_range.mp hs))]
        ring
      rw [Finset.sum_range_succ, Finset.sum_congr rfl hstep, ← Finset.mul_sum, ih']
      have hlast : (∏ j ∈ Finset.Ico (k + 1) (k + 1), num j) /
          (∏ j ∈ Finset.Ico k (k + 1), den j) = 1 / den k := by
        simp
      rw [hlast]
      have hprod_k : ∏ j ∈ range k, den j ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j hj =>
          hden_ne j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))
      have hden_k : den k ≠ 0 := hden_ne k (Nat.lt_succ_self k)
      have hk_lt : k < n := Nat.lt_of_succ_le hk
      have hnum_k : num k = z₀ - z ⟨k, hk_lt⟩ := by simp [num, hk_lt]
      have hden_k' : den k = w - z ⟨k, hk_lt⟩ := by simp [den, hk_lt]
      rw [Finset.prod_range_succ num k, Finset.prod_range_succ den k, hnum_k, hden_k']
      rw [hden_k'] at hden_k
      generalize hPn : (∏ j ∈ range k, num j) = Pnum
      generalize hPd : (∏ j ∈ range k, den j) = Pden
      rw [hPd] at hprod_k
      field_simp [hprod_k, hden_k, hz₀_ne]
      ring

private noncomputable def secondMainIntegrand {n : ℕ} (m : ℕ) (r : ℝ)
    (z : Fin n → ℂ) (s : ℕ) (θ : ℝ) : ℂ :=
  (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ m *
    ∏ j ∈ Finset.Ico s n, ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) -
      if hj : j < n then z ⟨j, hj⟩ else 0))⁻¹

private noncomputable def secondMainCoeff {n : ℕ} (m : ℕ) (r : ℝ) (z : Fin n → ℂ) (s : ℕ) : ℂ :=
  -(2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), secondMainIntegrand m r z s θ

private noncomputable def secondMainWitnessPoly {n : ℕ} (m : ℕ) (r : ℝ) (z : Fin n → ℂ)
    (k : ℕ) : ℂ[X] :=
  ∑ s ∈ range k,
    C (secondMainCoeff m r z s) * X ^ (m + 1) *
      ∏ j ∈ Finset.Ico (s + 1) n, (X - C (if hj : j < n then z ⟨j, hj⟩ else 0))

private lemma secondMainWitnessPoly_support {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (r : ℝ)
    (z : Fin n → ℂ) (k : ℕ) :
    ∀ ν ∈ (secondMainWitnessPoly m r z k).support, ν ∈ Finset.Icc (m + 1) (m + n) := by
  let Q : ℂ[X] := ∑ s ∈ range k,
    C (secondMainCoeff m r z s) *
      ∏ j ∈ Finset.Ico (s + 1) n, (X - C (if hj : j < n then z ⟨j, hj⟩ else 0))
  have hP : secondMainWitnessPoly m r z k = X ^ (m + 1) * Q := by
    simp only [secondMainWitnessPoly, Q, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => by ring
  have hQdeg : Q.natDegree ≤ n - 1 := by
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun s _ => ?_)
    refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
    have hdeg1 : ∀ j ∈ Finset.Ico (s + 1) n,
        (X - C (if hj : j < n then z ⟨j, hj⟩ else 0)).natDegree ≤ 1 := fun j _ =>
      (Polynomial.natDegree_X_sub_C _).le
    refine (Finset.sum_le_sum hdeg1).trans ?_
    simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
    omega
  rw [hP]
  exact support_X_pow_mul_subset_Icc hn Q hQdeg

private lemma continuous_secondMainIntegrand {n : ℕ} (m : ℕ) {r : ℝ} (hr : 0 < r)
    (z : Fin n → ℂ) (hsep : ∀ j : Fin n, r ≠ ‖z j‖) (s : ℕ) :
    Continuous (secondMainIntegrand m r z s) := by
  refine Continuous.inv₀ (Continuous.mul (by fun_prop)
    (continuous_finsetProd _ fun _ _ => by fun_prop)) fun θ => ?_
  have hw : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r := by
    simp [Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I]
  refine mul_ne_zero (pow_ne_zero _ (fun h0 => by
    have : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = 0 := by rw [h0, norm_zero]
    linarith)) (Finset.prod_ne_zero_iff.mpr fun j hj => ?_)
  have hjn : j < n := (Finset.mem_Ico.mp hj).2
  simp only [hjn, ↓reduceDIte]
  exact sub_ne_zero_of_norm_ne (by rw [hw]; exact hsep ⟨j, hjn⟩)

private lemma prod_Ico_sub_split {n : ℕ} (z : Fin n → ℂ) (c : ℂ) {a k : ℕ}
    (hak : a ≤ k) (hkn : k ≤ n) :
    ∏ j ∈ Finset.Ico a n, (c - if hj : j < n then z ⟨j, hj⟩ else 0) =
      (∏ j ∈ Finset.Ico a k, if hj : j < n then c - z ⟨j, hj⟩ else 1) *
        (∏ j ∈ Finset.Ico k n, if hj : j < n then c - z ⟨j, hj⟩ else 1) := by
  have hpre : ∏ j ∈ Finset.Ico a n, (c - if hj : j < n then z ⟨j, hj⟩ else 0) =
      ∏ j ∈ Finset.Ico a n, if hj : j < n then c - z ⟨j, hj⟩ else 1 :=
    Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_Ico.mp hj).2]
  exact hpre.trans (Finset.prod_Ico_consecutive _ hak hkn).symm

private lemma prod_Ico_div_eq_finset_filter {n k : ℕ} (z : Fin n → ℂ) (w z₀ : ℂ) :
    ∏ j ∈ Finset.Ico k n, ((z₀ - if hj : j < n then z ⟨j, hj⟩ else 0) /
        (w - if hj : j < n then z ⟨j, hj⟩ else 0)) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin n => k ≤ j.val), ((z₀ - z j) / (w - z j)) :=
  Finset.prod_bij (fun j hj => ⟨j, (Finset.mem_Ico.mp hj).2⟩)
    (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hj).1⟩)
    (fun _ _ _ _ h => Fin.mk.inj h)
    (fun j hj => ⟨j.val, Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩, rfl⟩)
    (fun j hj => by simp [(Finset.mem_Ico.mp hj).2])

private lemma secondMainWitnessPoly_eval_sum_eq {n : ℕ} (m : ℕ) {r : ℝ} (hr : 0 < r)
    (z : Fin n → ℂ) (k : ℕ) (hsep : ∀ j : Fin n, r ≠ ‖z j‖) (z₀ : ℂ) :
    (secondMainWitnessPoly m r z k).eval z₀ = -(2 * Real.pi : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ s ∈ range k, (z₀ ^ (m + 1) *
        ∏ j ∈ Finset.Ico (s + 1) n, (z₀ - if hj : j < n then z ⟨j, hj⟩ else 0)) *
        secondMainIntegrand m r z s θ := by
  simp only [secondMainWitnessPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_prod,
    Polynomial.eval_sub, secondMainCoeff]
  rw [Finset.sum_congr rfl fun s _ => show (-(2 * Real.pi : ℂ)⁻¹ *
      (∫ θ in (0 : ℝ)..(2 * Real.pi), secondMainIntegrand m r z s θ)) * z₀ ^ (m + 1) *
      ∏ j ∈ Finset.Ico (s + 1) n, (z₀ - if hj : j < n then z ⟨j, hj⟩ else 0) =
      -(2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (z₀ ^ (m + 1) *
        ∏ j ∈ Finset.Ico (s + 1) n, (z₀ - if hj : j < n then z ⟨j, hj⟩ else 0)) *
        secondMainIntegrand m r z s θ by rw [intervalIntegral.integral_const_mul]; ring,
    ← Finset.mul_sum]
  congr 1
  exact (intervalIntegral.integral_finsetSum fun s _ => (continuous_const.mul
    (continuous_secondMainIntegrand m hr z hsep s)).intervalIntegrable 0 (2 * Real.pi)).symm

private lemma secondMainWitnessPoly_eval_large {n : ℕ} (m : ℕ) {r : ℝ} (hr : 0 < r)
    (z : Fin n → ℂ) {k : ℕ} (hk : k ≤ n) (hL : ∀ i : Fin n, i.val < k → r < ‖z i‖)
    (hS : ∀ j : Fin n, k ≤ j.val → ‖z j‖ < r) {i : Fin n} (hi : i.val < k) :
    (secondMainWitnessPoly m r z k).eval (z i) = 1 := by
  let w : ℝ → ℂ := fun θ => (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hw_norm : ∀ θ : ℝ, ‖w θ‖ = r := fun θ => by
    simp [w, Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I]
  have hsep : ∀ j : Fin n, r ≠ ‖z j‖ := fun j =>
    if hj : j.val < k then (hL j hj).ne else (hS j (Nat.le_of_not_lt hj)).ne'
  have hid_integrand : ∀ θ : ℝ, (∑ s ∈ range k, (z i ^ (m + 1) *
        ∏ j ∈ Finset.Ico (s + 1) n, (z i - if hj : j < n then z ⟨j, hj⟩ else 0)) *
        secondMainIntegrand m r z s θ) = -((z i ^ (m + 1) / (w θ ^ m * (z i - w θ))) *
        ∏ j ∈ Finset.Ico k n, ((z i - if hj : j < n then z ⟨j, hj⟩ else 0) /
          (w θ - if hj : j < n then z ⟨j, hj⟩ else 0))) := fun θ => by
    let num : ℕ → ℂ := fun j => if hj : j < n then z i - z ⟨j, hj⟩ else 1
    let den : ℕ → ℂ := fun j => if hj : j < n then w θ - z ⟨j, hj⟩ else 1
    have hsplit_term : ∀ s ∈ range k, (z i ^ (m + 1) * ∏ j ∈ Finset.Ico (s + 1) n,
          (z i - if hj : j < n then z ⟨j, hj⟩ else 0)) * secondMainIntegrand m r z s θ =
        (z i ^ (m + 1) / w θ ^ m) * ((∏ j ∈ Finset.Ico k n, num j) /
          (∏ j ∈ Finset.Ico k n, den j)) *
          ((∏ j ∈ Finset.Ico (s + 1) k, num j) / (∏ j ∈ Finset.Ico s k, den j)) := fun s hs => by
      have hs_lt : s < k := Finset.mem_range.mp hs
      simp only [secondMainIntegrand, w]
      rw [prod_Ico_sub_split z (z i) hs_lt hk, prod_Ico_sub_split z (w θ) hs_lt.le hk]
      change _ = (z i ^ (m + 1) / w θ ^ m) * ((∏ j ∈ Finset.Ico k n, num j) /
        (∏ j ∈ Finset.Ico k n, den j)) * ((∏ j ∈ Finset.Ico (s + 1) k, num j) /
        (∏ j ∈ Finset.Ico s k, den j))
      ring
    have hw0 : w θ ≠ 0 := fun h0 => hr.ne' (by rw [← hw_norm θ, h0, norm_zero])
    have hzw_ne : z i - w θ ≠ 0 := sub_ne_zero_of_norm_ne (by rw [hw_norm θ]; exact (hL i hi).ne')
    have hwz_ne : w θ - z i ≠ 0 := fun h0 => hzw_ne (by linear_combination -h0)
    have hprod_div : ∏ j ∈ Finset.Ico k n, ((z i - if hj : j < n then z ⟨j, hj⟩ else 0) /
        (w θ - if hj : j < n then z ⟨j, hj⟩ else 0)) =
        (∏ j ∈ Finset.Ico k n, num j) / (∏ j ∈ Finset.Ico k n, den j) := by
      rw [Finset.prod_div_distrib]
      congr 1 <;> exact Finset.prod_congr rfl fun j hj => by
        simp [num, den, (Finset.mem_Ico.mp hj).2]
    rw [Finset.sum_congr rfl hsplit_term, ← Finset.mul_sum,
      turan_rational_telescoping z (w θ) (z i) k hk
        (fun j hj hjn => sub_ne_zero_of_norm_ne (by rw [hw_norm θ]; exact (hL ⟨j, hjn⟩ hj).ne))
        hwz_ne, Finset.prod_eq_zero (Finset.mem_range.mpr hi) (by simp [i.isLt]),
      zero_div, sub_zero, one_div, hprod_div]
    field_simp [pow_ne_zero m hw0, hzw_ne, hwz_ne]; ring
  rw [secondMainWitnessPoly_eval_sum_eq m hr z k hsep (z i),
    intervalIntegral.integral_congr fun θ _ => hid_integrand θ,
    intervalIntegral.integral_neg, mul_neg, neg_mul, neg_neg,
    intervalIntegral.integral_congr fun θ _ =>
      congrArg _ (prod_Ico_div_eq_finset_filter z (w θ) (z i))]
  exact integral_turan_eval_eq_one m hr z (hL i hi) _ fun j hj => hS j (Finset.mem_filter.mp hj).2

private lemma secondMainWitnessPoly_eval_small {n : ℕ} (m : ℕ) (r : ℝ)
    (z : Fin n → ℂ) {k : ℕ} {j : Fin n} (hj : k ≤ j.val) :
    (secondMainWitnessPoly m r z k).eval (z j) = 0 := by
  simp only [secondMainWitnessPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  refine Finset.sum_eq_zero fun s hs => ?_
  have hmem : j.val ∈ Finset.Ico (s + 1) n :=
    Finset.mem_Ico.mpr ⟨Nat.le_trans (Finset.mem_range.mp hs) hj, j.isLt⟩
  have hprod : ∏ i ∈ Finset.Ico (s + 1) n, (z j - if hi : i < n then z ⟨i, hi⟩ else 0) = 0 :=
    Finset.prod_eq_zero hmem (by simp [j.isLt])
  rw [hprod, mul_zero]

private lemma norm_secondMainCoeff_le {n : ℕ} (m : ℕ) {r : ℝ} (hr : 0 < r)
    (z : Fin n → ℂ) (s : ℕ)
    (hsep : ∀ j : Fin n, r ≠ ‖z j‖) :
    ‖secondMainCoeff m r z s‖ ≤
      r ^ (-(m : ℤ)) * (∏ j ∈ Finset.Ico s n,
        if hj : j < n then |r - ‖z ⟨j, hj⟩‖| else 1)⁻¹ := by
  let w : ℝ → ℂ := fun θ => (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  let denom : ℝ := ∏ j ∈ Finset.Ico s n, if hj : j < n then |r - ‖z ⟨j, hj⟩‖| else 1
  have hdenom_pos : 0 < denom := by
    refine Finset.prod_pos fun j hj => ?_
    split_ifs with hjn
    · exact abs_pos.mpr (sub_ne_zero.mpr (hsep ⟨j, hjn⟩))
    · exact zero_lt_one
  have hbound : ∀ θ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi),
      ‖secondMainIntegrand m r z s θ‖ ≤ r ^ (-(m : ℤ)) * denom⁻¹ := fun θ _ => by
    have hlow : r ^ (m : ℤ) * denom ≤
        ‖w θ ^ m * ∏ j ∈ Finset.Ico s n,
          (w θ - if hj : j < n then z ⟨j, hj⟩ else 0)‖ := by
      rw [norm_mul, norm_pow, Complex.norm_prod]
      have hw : ‖w θ‖ = r := by
        simp [w, Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I]
      rw [hw, zpow_natCast]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr.le m)
      refine Finset.prod_le_prod₀ (fun _ _ => by split_ifs <;> positivity) fun j hj => ?_
      have hjn : j < n := (Finset.mem_Ico.mp hj).2
      simp only [hjn, ↓reduceDIte]
      rw [← hw]
      exact abs_norm_sub_norm_le _ _
    have hpos_lhs : 0 < r ^ (m : ℤ) * denom := mul_pos (zpow_pos hr m) hdenom_pos
    simp only [secondMainIntegrand, norm_inv]
    rw [inv_le_iff_one_le_mul₀ (lt_of_lt_of_le hpos_lhs hlow)]
    calc (1 : ℝ) = (r ^ (-(m : ℤ)) * denom⁻¹) * (r ^ (m : ℤ) * denom) := by
          rw [zpow_neg]
          field_simp [hr.ne', hdenom_pos.ne']
      _ ≤ (r ^ (-(m : ℤ)) * denom⁻¹) *
            ‖w θ ^ m * ∏ j ∈ Finset.Ico s n,
              (w θ - if hj : j < n then z ⟨j, hj⟩ else 0)‖ :=
          mul_le_mul_of_nonneg_left hlow (by positivity)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have hpi : ‖-(2 * Real.pi : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_neg, norm_inv, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [secondMainCoeff, norm_mul, hpi]
  have hpi0 : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  calc (2 * Real.pi)⁻¹ * ‖∫ θ in (0 : ℝ)..(2 * Real.pi), secondMainIntegrand m r z s θ‖
      ≤ (2 * Real.pi)⁻¹ * ((r ^ (-(m : ℤ)) * denom⁻¹) * |2 * Real.pi - 0|) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
    _ = r ^ (-(m : ℤ)) * denom⁻¹ := by
        rw [sub_zero, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        field_simp [hpi0]

private lemma prod_Ico_abs_sub_eq_prod {n : ℕ} (r : ℝ) (z : Fin n → ℂ) :
    (∏ j ∈ Finset.Ico 0 n, if hj : j < n then |r - ‖z ⟨j, hj⟩‖| else 1) =
      ∏ j : Fin n, |r - ‖z j‖| := by
  refine Finset.prod_bij (fun j hj => ⟨j, (Finset.mem_Ico.mp hj).2⟩)
    (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.mk.inj h)
    (fun j _ => ⟨j.val, Finset.mem_Ico.mpr ⟨Nat.zero_le _, j.isLt⟩, Fin.eta _ _⟩)
    (fun j hj => by simp [(Finset.mem_Ico.mp hj).2])

private lemma prod_range_abs_sub_le_pow {n s k : ℕ} (hk : k ≤ n) (hsk : s < k) {r δ : ℝ}
    (z : Fin n → ℂ) (hL : ∀ i : Fin n, i.val < k → r < ‖z i‖ ∧ ‖z i‖ - r ≤ δ) :
    (∏ j ∈ range s, if hj : j < n then |r - ‖z ⟨j, hj⟩‖| else 1) ≤ δ ^ s := by
  have hfac : ∀ j ∈ range s, (if hj : j < n then |r - ‖z ⟨j, hj⟩‖| else 1) ≤ δ := fun j hj => by
    have hjk : j < k := lt_trans (Finset.mem_range.mp hj) hsk
    have hjn : j < n := lt_of_lt_of_le hjk hk
    simp only [hjn, ↓reduceDIte]
    have ⟨hlt, hle⟩ := hL ⟨j, hjn⟩ hjk
    rwa [abs_of_neg (sub_neg.mpr hlt), neg_sub]
  refine (Finset.prod_le_prod₀ (fun _ _ => by split_ifs <;> positivity) hfac).trans (le_of_eq ?_)
  simp

private lemma geom_sum_quarter_half_le (k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∑ s ∈ range k, δ ^ s / (2 : ℝ) ^ (s + 2) ≤ 1 := by
  have hgeom : ∀ s ∈ range k, δ ^ s / (2 : ℝ) ^ (s + 2) ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ s :=
    fun s _ => by
      have hpow : δ ^ s ≤ 1 := pow_le_one₀ hδ hδ1
      rw [pow_add]
      calc δ ^ s / ((2 : ℝ) ^ s * 2 ^ 2) ≤ 1 / ((2 : ℝ) ^ s * 2 ^ 2) := by gcongr
        _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ s := by rw [one_div_pow]; ring
  refine (Finset.sum_le_sum hgeom).trans ?_
  rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) k]
  have hgs : (1 / 4 : ℝ) * (((1 / 2 : ℝ) ^ k - 1) / (1 / 2 - 1)) =
      (1 / 2 : ℝ) * (1 - (1 / 2) ^ k) := by ring
  rw [hgs]
  have hnn : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
  linarith

private lemma coeffL1Norm_secondMainWitnessPoly_le {n : ℕ} (m : ℕ)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (z : Fin n → ℂ) (hz_le : ∀ j : Fin n, ‖z j‖ ≤ 1)
    (hcheb : 2 * (δ / 4) ^ n ≤ ∏ j : Fin n, |r - ‖z j‖|) {k : ℕ} (hk : k ≤ n)
    (hL : ∀ i : Fin n, i.val < k → r < ‖z i‖ ∧ ‖z i‖ - r ≤ δ) :
    coeffL1Norm (secondMainWitnessPoly m r z k) ≤ r ^ (-(m : ℤ)) * (8 / δ) ^ n := by
  have hsep : ∀ j : Fin n, r ≠ ‖z j‖ := fun j h0 => by
    have h0' : ∏ i : Fin n, |r - ‖z i‖| = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [h0])
    linarith [show (0 : ℝ) < 2 * (δ / 4) ^ n by positivity]
  have hprod_all : 2 * (δ / 4) ^ n ≤
      ∏ j ∈ Finset.Ico 0 n, if hj : j < n then |r - ‖z ⟨j, hj⟩‖| else 1 :=
    hcheb.trans_eq (prod_Ico_abs_sub_eq_prod r z).symm
  have hsum_le : coeffL1Norm (secondMainWitnessPoly m r z k) ≤
      ∑ s ∈ range k, ‖secondMainCoeff m r z s‖ * (2 : ℝ) ^ (n - (s + 1)) := by
    refine (coeffL1Norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    refine (coeffL1Norm_mul_le _ _).trans
      (mul_le_mul ((coeffL1Norm_mul_le _ _).trans ?_) ?_ (coeffL1Norm_nonneg _) (by positivity))
    · rw [coeffL1Norm_C, coeffL1Norm_X_pow, mul_one]
    · refine (coeffL1Norm_prod_le _ _).trans ((Finset.prod_le_prod₀ (g := fun _ => (2 : ℝ))
        (fun _ _ => coeffL1Norm_nonneg _) fun j hj => (coeffL1Norm_X_sub_C_le _).trans ?_).trans_eq
          (by simp only [Finset.prod_const, Nat.card_Ico]))
      have hjn : j < n := (Finset.mem_Ico.mp hj).2
      simp only [hjn, ↓reduceDIte]
      linarith [hz_le ⟨j, hjn⟩]
  have hterm_le : ∀ s ∈ range k,
      ‖secondMainCoeff m r z s‖ * (2 : ℝ) ^ (n - (s + 1)) ≤
        r ^ (-(m : ℤ)) * (8 / δ) ^ n * (δ ^ s / (2 : ℝ) ^ (s + 2)) := fun s hs => by
    have hsk : s < k := Finset.mem_range.mp hs
    have hsn : s < n := lt_of_lt_of_le hsk hk
    let P : ℕ → ℝ := fun s₀ => ∏ j ∈ Finset.Ico s₀ n, if hj : j < n then |r - ‖z ⟨j, hj⟩‖| else 1
    have hP0 : P 0 = (∏ j ∈ range s, if hj : j < n then |r - ‖z ⟨j, hj⟩‖| else 1) * P s := by
      simp only [P, ← Finset.prod_Ico_consecutive _ (Nat.zero_le s) hsn.le, Nat.Ico_zero_eq_range]
    have hPs_pos : 0 < P s := Finset.prod_pos fun j _ => by
      split_ifs with hjn
      · exact abs_pos.mpr (sub_ne_zero.mpr (hsep ⟨j, hjn⟩))
      · exact zero_lt_one
    have hPs_low : 2 * (δ / 4) ^ n ≤ δ ^ s * P s :=
      hprod_all.trans (hP0.le.trans (mul_le_mul_of_nonneg_right
        (prod_range_abs_sub_le_pow hk hsk z hL) hPs_pos.le))
    have hPs_inv : (P s)⁻¹ ≤ δ ^ s / (2 * (δ / 4) ^ n) := by
      rw [le_div_iff₀ (by positivity : 0 < 2 * (δ / 4) ^ n), inv_mul_le_iff₀ hPs_pos]
      exact hPs_low.trans_eq (mul_comm _ _)
    have hcoeff := (norm_secondMainCoeff_le m hr z s hsep).trans
      (mul_le_mul_of_nonneg_left hPs_inv (by positivity))
    refine (mul_le_mul_of_nonneg_right hcoeff (by positivity)).trans (le_of_eq ?_)
    have hpow2 : (2 : ℝ) ^ (n - (s + 1)) * (2 : ℝ) ^ (s + 1) = (2 : ℝ) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel (by omega : s + 1 ≤ n)]
    have h8 : (8 / δ) ^ n = (2 : ℝ) ^ n / (δ / 4) ^ n := by
      rw [← div_pow]
      congr 1
      rw [div_div_eq_mul_div]
      norm_num
    rw [h8, show (2 : ℝ) ^ (s + 2) = (2 : ℝ) * (2 : ℝ) ^ (s + 1) by rw [pow_succ]; ring]
    calc r ^ (-(m : ℤ)) * (δ ^ s / (2 * (δ / 4) ^ n)) * (2 : ℝ) ^ (n - (s + 1))
        = r ^ (-(m : ℤ)) * (δ ^ s / (2 * (δ / 4) ^ n)) * ((2 : ℝ) ^ n / (2 : ℝ) ^ (s + 1)) := by
          rw [← hpow2]
          field_simp
      _ = r ^ (-(m : ℤ)) * ((2 : ℝ) ^ n / (δ / 4) ^ n) * (δ ^ s / (2 * (2 : ℝ) ^ (s + 1))) := by
          ring
  refine hsum_le.trans ((Finset.sum_le_sum hterm_le).trans ?_)
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (geom_sum_quarter_half_le k hδ.le hδ1)
    (by positivity)).trans_eq (mul_one _)

private lemma turan_secondMain_const_le {n m : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (hr : (if m = 0 then (1 : ℝ) / (n + 1) else (m : ℝ) / (m + n)) ≤ r) :
    r ^ (-(m : ℤ)) *
      (8 / (1 - if m = 0 then (1 : ℝ) / (n + 1) else (m : ℝ) / (m + n))) ^ n ≤
      (8 * Real.exp 1 * (m + n : ℝ) / n) ^ n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmn_pos : (0 : ℝ) < m + n := by positivity
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hmn0 : (m + n : ℝ) ≠ 0 := hmn_pos.ne'
  by_cases hm : m = 0
  · subst hm
    have h1 : (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp 1 := one_add_div_pow_le_exp hn (by positivity)
    have h2 : Real.exp 1 ≤ (Real.exp 1) ^ n :=
      le_self_pow₀ (Real.one_le_exp (by norm_num)) (by omega : n ≠ 0)
    have hden : 1 - 1 / (n + 1 : ℝ) = (n : ℝ) / (n + 1) := by
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    have h3 : (8 : ℝ) / (1 - 1 / (n + 1 : ℝ)) = 8 * (1 + 1 / n) := by
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      rw [hden]
      field_simp
    simp only [↓reduceIte, Nat.cast_zero, neg_zero, zpow_zero, one_mul, zero_add]
    rw [h3, mul_pow]
    refine (mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)).trans_eq ?_
    rw [← mul_pow]
    congr 1
    rw [mul_div_cancel_right₀ _ hn0]
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hr_pos : 0 < r := lt_of_lt_of_le (by simp only [hm, ↓reduceIte]; positivity) hr
    have hr_inv : r⁻¹ ≤ 1 + (n : ℝ) / m := by
      have hmn_div : 0 < (m : ℝ) / (m + n) := by positivity
      calc r⁻¹ ≤ ((m : ℝ) / (m + n))⁻¹ := inv_anti₀ hmn_div (by simpa [hm] using hr)
        _ = 1 + (n : ℝ) / m := by field_simp
    have h1 : r ^ (-(m : ℤ)) ≤ (Real.exp 1) ^ n := by
      rw [zpow_neg, zpow_natCast, ← inv_pow]
      exact (pow_le_pow_left₀ (inv_nonneg.mpr hr_pos.le) hr_inv m).trans
        ((one_add_div_pow_le_exp hm_pos (by positivity)).trans_eq
          (by rw [← Real.exp_natCast_mul, mul_one]))
    have hden : 1 - (m : ℝ) / (m + n) = (n : ℝ) / (m + n) := by
      field_simp
      ring
    have h2 : (8 / (1 - (m : ℝ) / (m + n))) ^ n = (8 * (m + n : ℝ) / n) ^ n := by
      rw [hden]
      congr 1
      field_simp
    simp only [hm, ↓reduceIte, h2]
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
    rw [← mul_pow]
    congr 1
    ring

private lemma card_filter_val_lt {n : ℕ} (i : Fin n) :
    (Finset.univ.filter (fun j : Fin n => j.val < i.val)).card ≤ i.val := by
  have himg : Finset.univ.filter (fun j : Fin n => j.val < i.val) ⊆
      (range i.val).attach.map ⟨fun x => ⟨x.val, lt_trans (Finset.mem_range.mp x.property) i.isLt⟩,
        fun _ _ h => Subtype.ext (Fin.mk.inj h)⟩ := fun j hj =>
    Finset.mem_map.mpr ⟨⟨j.val, Finset.mem_range.mpr (Finset.mem_filter.mp hj).2⟩,
      Finset.mem_attach _ _, Fin.ext rfl⟩
  exact (Finset.card_le_card himg).trans (by simp)

private lemma card_filter_val_le {n k : ℕ} (j : Fin n) (hj : k ≤ j.val) :
    k + 1 ≤ (Finset.univ.filter (fun x : Fin n => x.val ≤ j.val)).card := by
  have himg : (range (k + 1)).attach.map
      ⟨fun x => ⟨x.val, lt_of_le_of_lt (Nat.le_trans (Nat.le_of_lt_succ
        (Finset.mem_range.mp x.property)) hj) j.isLt⟩,
        fun _ _ h => Subtype.ext (Fin.mk.inj h)⟩ ⊆
      Finset.univ.filter (fun x : Fin n => x.val ≤ j.val) := fun x hx => by
    rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Nat.le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp a.property)) hj⟩
  simpa using Finset.card_le_card himg

private lemma antitone_filter_gt_lt {n : ℕ} {f : Fin n → ℝ} (hf : Antitone f) {r : ℝ} {i : Fin n}
    (hi : i.val < (Finset.univ.filter (fun j : Fin n => r < f j)).card) : r < f i := by
  by_contra! hle
  have hsub : Finset.univ.filter (fun j : Fin n => r < f j) ⊆
      Finset.univ.filter (fun j : Fin n => j.val < i.val) := fun j hj =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      by_contra! hij
      exact absurd (hf (Fin.le_def.mpr hij))
        (not_le_of_gt (lt_of_le_of_lt hle (Finset.mem_filter.mp hj).2))⟩
  have := (Finset.card_le_card hsub).trans (card_filter_val_lt i)
  omega

private lemma antitone_filter_gt_ge {n : ℕ} {f : Fin n → ℝ} (hf : Antitone f) {r : ℝ}
    (hsep : ∀ j : Fin n, r ≠ f j) {j : Fin n}
    (hj : (Finset.univ.filter (fun j : Fin n => r < f j)).card ≤ j.val) : f j < r := by
  refine lt_of_le_of_ne ?_ (hsep j).symm
  by_contra! hgt
  have hsub : Finset.univ.filter (fun x : Fin n => x.val ≤ j.val) ⊆
      Finset.univ.filter (fun x : Fin n => r < f x) := fun x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_of_lt_of_le hgt (hf (Finset.mem_filter.mp hx).2)⟩
  have := (card_filter_val_le j hj).trans (Finset.card_le_card hsub)
  omega

private lemma secondMainTheorem_norm_one {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (b z : Fin n → ℂ)
    (hz_anti : Antitone (fun j => ‖z j‖)) (hz0 : ‖z ⟨0, hn⟩‖ = 1) :
    (n / (8 * Real.exp 1 * (m + n : ℝ))) ^ n *
      (Finset.univ : Finset (Fin n)).inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun k : Fin n => ‖∑ j ∈ Finset.Iic k, b j‖) ≤
      (Finset.Icc (m + 1) (m + n)).sup' ⟨m + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun ν => ‖∑ j, b j * z j ^ ν‖) := by
  have : NeZero n := ⟨by omega⟩
  have hz0' : ‖z 0‖ = 1 := hz0
  let a : ℝ := if m = 0 then (1 : ℝ) / (n + 1) else (m : ℝ) / (m + n)
  let δ : ℝ := 1 - a
  have ha_pos : 0 < a := by by_cases hm : m = 0 <;> simp only [a, hm, ↓reduceIte] <;> positivity
  have ha_lt : a < 1 := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    by_cases hm : m = 0
    · simp only [a, hm, ↓reduceIte]; rw [div_lt_one (by positivity)]; linarith
    · have : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      simp only [a, hm, ↓reduceIte]; rw [div_lt_one (by positivity)]; linarith
  obtain ⟨r, hr_mem, hcheb⟩ := exists_mem_Icc_prod_abs_sub_ge hn ha_lt (fun j => ‖z j‖)
  have hr_pos : 0 < r := lt_of_lt_of_le ha_pos hr_mem.1
  have hsep : ∀ j : Fin n, r ≠ ‖z j‖ := fun j h0 => by
    have h0' : ∏ i : Fin n, |r - ‖z i‖| = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [h0])
    have hpos : 0 < 2 * (δ / 4) ^ n := by positivity
    linarith [hcheb]
  let S_large : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => r < ‖z j‖)
  let k : ℕ := S_large.card
  have hk_pos : 1 ≤ k := Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    lt_of_le_of_ne (hz0'.symm ▸ hr_mem.2) (fun hr1 => hsep 0 hr1)⟩⟩
  have hk_le : k ≤ n := by simpa [k] using S_large.card_le_univ
  have hL : ∀ i : Fin n, i.val < k → r < ‖z i‖ := fun i hi => antitone_filter_gt_lt hz_anti hi
  have hS : ∀ j : Fin n, k ≤ j.val → ‖z j‖ < r := fun j hj =>
    antitone_filter_gt_ge hz_anti hsep hj
  let P := secondMainWitnessPoly m r z k
  let k₀ : Fin n := ⟨k - 1, by omega⟩
  have hsum_eval : ∑ j : Fin n, b j * P.eval (z j) = ∑ j ∈ Finset.Iic k₀, b j := by
    rw [← Finset.univ_inter (Finset.Iic k₀), ← Finset.sum_ite_mem]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j.val < k
    · have hmem : j ∈ Finset.Iic k₀ := Finset.mem_Iic.mpr (Fin.le_def.mpr (Nat.le_pred_of_lt hj))
      simp only [hmem, ↓reduceIte, P, secondMainWitnessPoly_eval_large m hr_pos z hk_le hL hS hj,
        mul_one]
    · have hjk : j ∉ Finset.Iic k₀ := fun h => by
        have hle := Fin.le_def.mp (Finset.mem_Iic.mp h); change j.val ≤ k - 1 at hle; omega
      simp [P, secondMainWitnessPoly_eval_small m r z (by omega : k ≤ j.val), hjk]
  have hC := (coeffL1Norm_secondMainWitnessPoly_le m hr_pos (sub_pos.mpr ha_lt) (by linarith) z
    (fun j => hz0' ▸ hz_anti (Fin.zero_le j)) (by simpa [δ] using hcheb) hk_le
    (fun i hi => ⟨hL i hi, by linarith [hz_anti (Fin.zero_le i), hz0', hr_mem.1]⟩)).trans
    (turan_secondMain_const_le hn hr_mem.1)
  have hmul := ((Finset.inf'_le (fun t : Fin n => ‖∑ j ∈ Finset.Iic t, b j‖)
    (Finset.mem_univ k₀)).trans <| hsum_eval ▸ norm_sum_eval_le_coeffL1Norm_mul_sup hn m b z P
    (secondMainWitnessPoly_support hn m r z k)).trans (mul_le_mul_of_nonneg_right hC
    ((norm_nonneg _).trans (Finset.le_sup' (fun ν => ‖∑ j, b j * z j ^ ν‖)
      (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))))
  refine (mul_le_mul_of_nonneg_left hmul (by positivity)).trans_eq ?_
  rw [← mul_assoc, ← mul_pow, show (n : ℝ) / (8 * Real.exp 1 * (m + n : ℝ)) *
    (8 * Real.exp 1 * (m + n : ℝ) / n) = 1 by
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      have hmn0 : (m + n : ℝ) ≠ 0 := by positivity
      field_simp, one_pow, one_mul]

/-- Turán's Second Main Theorem in scaling-invariant form (`0 < ‖z ⟨0, hn⟩‖`): for `1 ≤ n`, `m : ℕ`,
and `b z : Fin n → ℂ` with `Antitone (fun j => ‖z j‖)` and `0 < ‖z ⟨0, hn⟩‖`,
`(n / (8 * Real.exp 1 * (m + n))) ^ n * min_{k} ‖∑ j ≤ k, b j‖ ≤`
`max_{m + 1 ≤ ν ≤ m + n} ‖z ⟨0, hn⟩‖ ^ (-(ν : ℤ)) * ‖∑ j, b j * z j ^ ν‖`. -/
theorem secondMainTheorem_of_antitone_pos {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (b z : Fin n → ℂ)
    (hz_anti : Antitone (fun j => ‖z j‖)) (hz0 : 0 < ‖z ⟨0, hn⟩‖) :
    (n / (8 * Real.exp 1 * (m + n : ℝ))) ^ n *
      (Finset.univ : Finset (Fin n)).inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun k : Fin n => ‖∑ j ∈ Finset.Iic k, b j‖) ≤
      (Finset.Icc (m + 1) (m + n)).sup' ⟨m + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun ν => ‖z ⟨0, hn⟩‖ ^ (-(ν : ℤ)) * ‖∑ j, b j * z j ^ ν‖) := by
  let R : ℝ := ‖z ⟨0, hn⟩‖
  have hR : 0 ≤ R := hz0.le
  let z' : Fin n → ℂ := fun j => z j / (R : ℂ)
  have hz'_anti : Antitone (fun j => ‖z' j‖) := fun i j hij => by
    simp only [z', norm_div, Complex.norm_real, Real.norm_of_nonneg hR]
    exact div_le_div_of_nonneg_right (hz_anti hij) hR
  have hz'0 : ‖z' ⟨0, hn⟩‖ = 1 := by
    simp [z', R, Complex.norm_real, hz0.ne']
  refine (secondMainTheorem_norm_one hn m b z' hz'_anti hz'0).trans_eq ?_
  refine Finset.sup'_congr ⟨m + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ rfl fun ν _ => ?_
  have hpow : ∀ j : Fin n, b j * z' j ^ ν = (R : ℂ) ^ (-(ν : ℤ)) * (b j * z j ^ ν) := fun j => by
    simp only [z', div_pow, zpow_neg, zpow_natCast]; ring
  simp_rw [hpow, ← Finset.mul_sum, norm_mul, norm_zpow, Complex.norm_real,
    Real.norm_of_nonneg hR]
  dsimp only [R]

/-- Turán's Second Main Theorem ([Turan1984], Theorem 8.1; [Montgomery1994], Ch. 5;
Uchiyama–Montgomery constant `8e`): for `1 ≤ n`, `m : ℕ`, and `b z : Fin n → ℂ` with
`‖z 0‖ ≥ ‖z 1‖ ≥ ⋯ ≥ ‖z (n - 1)‖` and `1 ≤ ‖z ⟨0, hn⟩‖`,
`(n / (8 * Real.exp 1 * (m + n))) ^ n * min_{k} ‖∑ j ≤ k, b j‖ ≤`
`max_{m + 1 ≤ ν ≤ m + n} ‖∑ j, b j * z j ^ ν‖`. -/
theorem secondMainTheorem {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (b z : Fin n → ℂ)
    (hz_anti : Antitone (fun j => ‖z j‖)) (hz0 : 1 ≤ ‖z ⟨0, hn⟩‖) :
    (n / (8 * Real.exp 1 * (m + n : ℝ))) ^ n *
      (Finset.univ : Finset (Fin n)).inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun k : Fin n => ‖∑ j ∈ Finset.Iic k, b j‖) ≤
      (Finset.Icc (m + 1) (m + n)).sup' ⟨m + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun ν => ‖∑ j, b j * z j ^ ν‖) := by
  refine (secondMainTheorem_of_antitone_pos hn m b z hz_anti (by positivity)).trans ?_
  refine Finset.sup'_le _ _ fun ν hν => ?_
  have hzpow : ‖z ⟨0, hn⟩‖ ^ (-(ν : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ hz0 (by omega)
  exact (mul_le_of_le_one_left (norm_nonneg _) hzpow).trans
    (Finset.le_sup' (fun ν => ‖∑ j, b j * z j ^ ν‖) hν)

/-- Unordered Turán Second Main Theorem for unweighted power sums (`b = 1`): for `1 ≤ n`, `m : ℕ`,
and `z : Fin n → ℂ` with `∃ j₀, 1 ≤ ‖z j₀‖`,
`(n / (8 * Real.exp 1 * (m + n))) ^ n ≤ max_{m + 1 ≤ ν ≤ m + n} ‖∑ j, z j ^ ν‖`. -/
theorem secondMainTheorem_one {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (z : Fin n → ℂ)
    (hz : ∃ j₀ : Fin n, 1 ≤ ‖z j₀‖) :
    (n / (8 * Real.exp 1 * (m + n : ℝ))) ^ n ≤
      (Finset.Icc (m + 1) (m + n)).sup' ⟨m + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun ν => ‖∑ j, z j ^ ν‖) := by
  have : NeZero n := ⟨by omega⟩
  rcases hz with ⟨j₀, hj₀⟩
  let σ : Equiv.Perm (Fin n) := Tuple.sortDesc (fun j => ‖z j‖)
  have hz'_anti : Antitone (fun j => ‖z (σ j)‖) := Tuple.antitone_sortDesc (fun j => ‖z j‖)
  have hz'0 : 1 ≤ ‖z (σ ⟨0, hn⟩)‖ :=
    hj₀.trans (by simpa [σ] using hz'_anti (Fin.zero_le (σ.symm j₀)))
  have hinf : 1 ≤ (Finset.univ : Finset (Fin n)).inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      (fun k : Fin n => ‖∑ _j ∈ Finset.Iic k, (1 : ℂ)‖) := by
    refine Finset.le_inf' _ _ fun k _ => ?_
    have hk_pos : 1 ≤ (Finset.Iic k).card :=
      Finset.card_pos.mpr ⟨⟨0, hn⟩, Finset.mem_Iic.mpr (Nat.zero_le k.val)⟩
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Complex.norm_natCast]
    exact_mod_cast hk_pos
  have hmain := secondMainTheorem hn m (fun _ => (1 : ℂ)) (fun j => z (σ j)) hz'_anti hz'0
  refine (le_mul_of_one_le_right (by positivity) hinf).trans (hmain.trans_eq ?_)
  refine Finset.sup'_congr ⟨m + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ rfl fun ν _ => ?_
  simp only [one_mul]
  rw [Equiv.sum_comp σ (fun j => z j ^ ν)]

end Cslib.NumberTheory.TuranPowerSum
