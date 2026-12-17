/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.NumberTheory.LargeSieve.HilbertInequality
public import Mathlib.Data.Int.Interval

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Additive Large Sieve Inequality

This module establishes Montgomery and Vaughan's additive large sieve inequality and its Farey
fraction specialization ([MontgomeryVaughan1974]; [MontgomeryVaughan2007]; [IwaniecKowalski2004]):

* `Cslib.NumberTheory.LargeSieve.dual_norm_sq_le` / `dual_norm_sq_iff`: general finite-sum
  Hilbert-space duality relating operator bounds for a matrix kernel and its transpose.
* `Cslib.NumberTheory.LargeSieve.dual_additive_largeSieve`: the dual exponential-sum bound
  `∑ n ∈ Finset.Ioc M (M + N), ‖∑ r ∈ s, b r * expPhase (α r * n)‖ ^ 2 ≤
    (N + δ⁻¹) * ∑ r ∈ s, ‖b r‖ ^ 2`.
* `Cslib.NumberTheory.LargeSieve.additive_largeSieve`: the primal additive large sieve
  `∑ r ∈ s, ‖∑ n ∈ Finset.Ioc M (M + N), a n * expPhase (α r * n)‖ ^ 2 ≤
    (N + δ⁻¹) * ∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2`.
* `Cslib.NumberTheory.LargeSieve.farey_circleDist_ge` and `farey_largeSieve`: the `1 / Q^2` circle
  separation of Farey fractions `a / q` (`1 ≤ q ≤ Q`, `Nat.Coprime a q`) and the resulting
  `(N + Q^2) * ∑ ‖c n‖ ^ 2` bound.

## References

* [H. Iwaniec and E. Kowalski, *Analytic Number Theory*][IwaniecKowalski2004]
* [H. L. Montgomery and R. C. Vaughan, *Hilbert's Inequality*][MontgomeryVaughan1974]
* [H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I*][MontgomeryVaughan2007]
-/

public section

namespace Cslib.NumberTheory.LargeSieve

open scoped BigOperators
open Finset

/-! ### Complex additive character `e(x) = exp(2πix)` -/

/-- The standard additive phase `e(x) = Complex.exp (2 * Real.pi * Complex.I * x)`. -/
noncomputable def expPhase (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * x)

/-- Unfolding lemma for `expPhase`. -/
theorem expPhase_def (x : ℝ) :
    expPhase x = Complex.exp (2 * Real.pi * Complex.I * x) := by
  unfold expPhase
  rfl

@[simp]
theorem expPhase_zero : expPhase 0 = 1 := by
  simp [expPhase]

theorem expPhase_add (x y : ℝ) : expPhase (x + y) = expPhase x * expPhase y := by
  simp only [expPhase_def, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem expPhase_neg (x : ℝ) : expPhase (-x) = (expPhase x)⁻¹ := by
  simp only [expPhase_def, ← Complex.exp_neg]
  congr 1
  push_cast
  ring

theorem expPhase_sub (x y : ℝ) : expPhase (x - y) = expPhase x * expPhase (-y) := by
  rw [sub_eq_add_neg, expPhase_add]

@[simp]
theorem norm_expPhase (x : ℝ) : ‖expPhase x‖ = 1 := by
  rw [expPhase_def, show (2 * Real.pi * Complex.I * x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) *
    Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

@[simp]
theorem star_expPhase (x : ℝ) : star (expPhase x) = expPhase (-x) := by
  rw [expPhase_def, Complex.star_def, ← Complex.exp_conj, expPhase_def]
  simp [map_ofNat, Complex.conj_ofReal, Complex.conj_I, mul_neg]

theorem expPhase_mul_star_expPhase (x y t : ℝ) :
    expPhase (x * t) * star (expPhase (y * t)) = expPhase ((x - y) * t) := by
  rw [star_expPhase, ← expPhase_add]
  congr 1
  ring

private lemma sin_pi_sub_ne_zero_of_circleDist_pos {x y δ : ℝ} (hδ : 0 < δ)
    (hsep : δ ≤ circleDist x y) : Real.sin (Real.pi * (x - y)) ≠ 0 := by
  intro hsin
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
  have hxy : x - y = k := by
    rw [mul_comm] at hk
    exact mul_left_cancel₀ Real.pi_ne_zero hk.symm
  have hk_ge := (le_circleDist_iff x y δ).mp hsep k
  rw [hxy, sub_self, abs_zero] at hk_ge
  linarith

private lemma expPhase_half_sub_neg_half (θ : ℝ) :
    expPhase (θ / 2) - expPhase (-(θ / 2)) = 2 * Complex.I * (Real.sin (Real.pi * θ) : ℂ) := by
  have h1 : expPhase (θ / 2) =
      Real.cos (Real.pi * θ) + (Real.sin (Real.pi * θ) : ℂ) * Complex.I := by
    rw [expPhase_def, show (2 * Real.pi * Complex.I * ((θ / 2 : ℝ) : ℂ)) =
      ((Real.pi * θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.exp_ofReal_mul_I (Real.pi * θ)
  have h2 : expPhase (-(θ / 2)) =
      Real.cos (Real.pi * θ) - (Real.sin (Real.pi * θ) : ℂ) * Complex.I := by
    rw [expPhase_def, show (2 * Real.pi * Complex.I * ((-(θ / 2) : ℝ) : ℂ)) =
      ((-(Real.pi * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I]
    simp [Real.cos_neg, Real.sin_neg, sub_eq_add_neg]
  rw [h1, h2]
  ring

private lemma sum_Ioc_expPhase_mul_eq (M : ℤ) (N : ℕ) {θ : ℝ}
    (hsin : Real.sin (Real.pi * θ) ≠ 0) :
    ∑ n ∈ Finset.Ioc M (M + N), expPhase (θ * n) =
      (expPhase (θ * ((M : ℝ) + N + 1 / 2)) - expPhase (θ * ((M : ℝ) + 1 / 2))) /
        (2 * Complex.I * (Real.sin (Real.pi * θ) : ℂ)) := by
  have hden : (2 * Complex.I * (Real.sin (Real.pi * θ) : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hsin)
  rw [eq_div_iff hden, mul_comm, Finset.mul_sum, ← expPhase_half_sub_neg_half θ]
  rw [Int.Ioc_eq_finset_map M (M + (N : ℤ)), show (M + (N : ℤ) - M).toNat = N by omega,
    Finset.sum_map]
  have hterm : ∀ k : ℕ, (expPhase (θ / 2) - expPhase (-(θ / 2))) *
        expPhase (θ * (((k : ℤ) + (M + 1) : ℤ) : ℝ)) =
      expPhase (θ * ((M : ℝ) + (k + 1 : ℕ) + 1 / 2)) -
        expPhase (θ * ((M : ℝ) + (k : ℕ) + 1 / 2)) := by
    intro k
    rw [sub_mul, ← expPhase_add, ← expPhase_add]
    congr 2 <;> push_cast <;> ring
  rw [Finset.sum_congr rfl fun k _ => by
    simpa only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply,
      add_comm (M + 1 : ℤ) (k : ℤ)] using hterm k]
  rw [Finset.sum_range_sub (fun k : ℕ => expPhase (θ * ((M : ℝ) + k + 1 / 2))) N]
  simp only [Nat.cast_zero, add_zero]

/-! ### Hilbert-space duality for finite sums -/

/-- **Duality principle** for finite-sum matrix operators: if a matrix kernel `K` satisfies a
mean-square bound over `t`, then its adjoint satisfies the same bound over `s`. -/
theorem dual_norm_sq_le {ι κ : Type*} (s : Finset ι) (t : Finset κ) (K : ι → κ → ℂ)
    {C : ℝ} (hC : 0 ≤ C)
    (hdual : ∀ b : ι → ℂ,
      ∑ n ∈ t, ‖∑ r ∈ s, b r * K r n‖ ^ 2 ≤ C * ∑ r ∈ s, ‖b r‖ ^ 2)
    (a : κ → ℂ) :
    ∑ r ∈ s, ‖∑ n ∈ t, a n * K r n‖ ^ 2 ≤ C * ∑ n ∈ t, ‖a n‖ ^ 2 := by
  let S : ι → ℂ := fun r => ∑ n ∈ t, a n * K r n
  let b : ι → ℂ := fun r => star (S r)
  let L : ℝ := ∑ r ∈ s, ‖S r‖ ^ 2
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun r _ => sq_nonneg ‖S r‖) with h0 | hpos
  · change 0 = L at h0
    change L ≤ C * ∑ n ∈ t, ‖a n‖ ^ 2
    rw [← h0]
    positivity
  have hL_eq : L = (∑ n ∈ t, a n * ∑ r ∈ s, b r * K r n).re := by
    have hre : (∑ r ∈ s, S r * b r).re = L := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [show S r * b r = ((‖S r‖ ^ 2 : ℝ) : ℂ) by
        simp only [b, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_pow], Complex.ofReal_re]
    rw [← hre]
    congr 1
    simp only [S, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  have hL_bound : L ≤ ∑ n ∈ t, ‖a n‖ * ‖∑ r ∈ s, b r * K r n‖ := by
    calc L = (∑ n ∈ t, a n * ∑ r ∈ s, b r * K r n).re := hL_eq
      _ ≤ ‖∑ n ∈ t, a n * ∑ r ∈ s, b r * K r n‖ := Complex.re_le_norm _
      _ ≤ ∑ n ∈ t, ‖a n * ∑ r ∈ s, b r * K r n‖ := norm_sum_le _ _
      _ = ∑ n ∈ t, ‖a n‖ * ‖∑ r ∈ s, b r * K r n‖ :=
          Finset.sum_congr rfl fun n _ => norm_mul _ _
  have hsq : L ^ 2 ≤ (C * ∑ n ∈ t, ‖a n‖ ^ 2) * L := by
    calc L ^ 2 ≤ (∑ n ∈ t, ‖a n‖ * ‖∑ r ∈ s, b r * K r n‖) ^ 2 :=
          pow_le_pow_left₀ hpos.le hL_bound 2
      _ ≤ (∑ n ∈ t, ‖a n‖ ^ 2) * ∑ n ∈ t, ‖∑ r ∈ s, b r * K r n‖ ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq t _ _
      _ ≤ (∑ n ∈ t, ‖a n‖ ^ 2) * (C * ∑ r ∈ s, ‖b r‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hdual b) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = (C * ∑ n ∈ t, ‖a n‖ ^ 2) * L := by
          have hb : ∑ r ∈ s, ‖b r‖ ^ 2 = L :=
            Finset.sum_congr rfl fun r _ => by simp [b]
          rw [hb]
          ring
  rw [sq] at hsq
  exact le_of_mul_le_mul_right hsq hpos

/-- Equivalence between the primal and dual mean-square operator bounds for a finite kernel `K`. -/
theorem dual_norm_sq_iff {ι κ : Type*} (s : Finset ι) (t : Finset κ) (K : ι → κ → ℂ)
    {C : ℝ} (hC : 0 ≤ C) :
    (∀ a : κ → ℂ, ∑ r ∈ s, ‖∑ n ∈ t, a n * K r n‖ ^ 2 ≤ C * ∑ n ∈ t, ‖a n‖ ^ 2) ↔
      (∀ b : ι → ℂ, ∑ n ∈ t, ‖∑ r ∈ s, b r * K r n‖ ^ 2 ≤ C * ∑ r ∈ s, ‖b r‖ ^ 2) :=
  ⟨fun h => dual_norm_sq_le t s (fun n r => K r n) hC h, fun h => dual_norm_sq_le s t K hC h⟩

/-! ### Dual and primal additive large sieve inequalities -/

/-- **Dual additive large sieve inequality** ([MontgomeryVaughan1974]; [MontgomeryVaughan2007];
[IwaniecKowalski2004]): for `δ`-well-spaced frequencies modulo `1` and any finite interval
`Ioc M (M + N)` (`M : ℤ`, `N : ℕ`),
`∑ n ∈ Ioc M (M + N), ‖∑ r ∈ s, b r * e(α r * n)‖ ^ 2 ≤ (N + δ⁻¹) * ∑ r ∈ s, ‖b r‖ ^ 2`. -/
theorem dual_additive_largeSieve {ι : Type*} (s : Finset ι) (α : ι → ℝ)
    (b : ι → ℂ) (M : ℤ) (N : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r ∈ s, ∀ t ∈ s, r ≠ t → δ ≤ circleDist (α r) (α t)) :
    ∑ n ∈ Finset.Ioc M (M + N), ‖∑ r ∈ s, b r * expPhase (α r * n)‖ ^ 2 ≤
      ((N : ℝ) + δ⁻¹) * ∑ r ∈ s, ‖b r‖ ^ 2 := by
  classical
  let u₁ : ι → ℂ := fun r => b r * expPhase (α r * ((M : ℝ) + N + 1 / 2))
  let u₂ : ι → ℂ := fun r => b r * expPhase (α r * ((M : ℝ) + 1 / 2))
  let H : (ι → ℂ) → ℂ := fun u => ∑ r ∈ s, ∑ t ∈ s.erase r,
    u r * star (u t) / (Real.sin (Real.pi * (α r - α t)) : ℂ)
  have hnorm_sq : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * star z := fun z => by
    rw [← Complex.ofReal_pow, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hid : ((∑ n ∈ Finset.Ioc M (M + N), ‖∑ r ∈ s, b r * expPhase (α r * n)‖ ^ 2 : ℝ) : ℂ) =
      (((N : ℝ) * ∑ r ∈ s, ‖b r‖ ^ 2 : ℝ) : ℂ) + (H u₁ - H u₂) / (2 * Complex.I) := by
    push_cast
    simp_rw [hnorm_sq, Finset.sum_mul, star_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap : ∑ r ∈ s, ∑ n ∈ Finset.Ioc M (M + N), ∑ t ∈ s,
          b r * expPhase (α r * n) * star (b t * expPhase (α t * n)) =
        ∑ r ∈ s, ∑ t ∈ s, (b r * star (b t)) *
          ∑ n ∈ Finset.Ioc M (M + N), expPhase ((α r - α t) * n) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [star_mul, ← expPhase_mul_star_expPhase]; ring
    rw [hswap]
    have hsplit : ∀ r ∈ s, ∑ t ∈ s, (b r * star (b t)) *
          ∑ n ∈ Finset.Ioc M (M + N), expPhase ((α r - α t) * n) =
        ((‖b r‖ ^ 2 * (N : ℝ) : ℝ) : ℂ) +
          (∑ t ∈ s.erase r, u₁ r * star (u₁ t) / (Real.sin (Real.pi * (α r - α t)) : ℂ) -
            ∑ t ∈ s.erase r, u₂ r * star (u₂ t) / (Real.sin (Real.pi * (α r - α t)) : ℂ)) /
              (2 * Complex.I) := by
      intro r hr
      rw [← Finset.add_sum_erase s _ hr]
      congr 1
      · simp only [sub_self, zero_mul, expPhase_zero, Finset.sum_const, Int.card_Ioc,
          add_sub_cancel_left, Int.toNat_natCast, nsmul_eq_mul, mul_one, ← hnorm_sq]
        push_cast; ring
      · rw [← Finset.sum_sub_distrib, div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t ht => ?_
        have hsin := sin_pi_sub_ne_zero_of_circleDist_pos hδ
          (hsep r hr t (Finset.erase_subset r s ht) (Finset.mem_erase.mp ht).1.symm)
        rw [sum_Ioc_expPhase_mul_eq M N hsin]
        simp only [u₁, u₂, star_mul, ← expPhase_mul_star_expPhase, div_eq_mul_inv]; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    congr 1
    · simp only [← hnorm_sq]
      push_cast; refine Finset.sum_congr rfl fun r _ => mul_comm _ _
    · simp only [H, div_eq_mul_inv]
      rw [← Finset.sum_mul, Finset.sum_sub_distrib]
  have hre := congrArg Complex.re hid
  rw [Complex.ofReal_re, Complex.add_re, Complex.ofReal_re] at hre
  have hHu₁ : ‖H u₁‖ ≤ δ⁻¹ * ∑ r ∈ s, ‖b r‖ ^ 2 := by
    simpa only [H, u₁, norm_mul, norm_expPhase, mul_one] using
      periodic_hilbert_inequality s α u₁ hδ hsep
  have hHu₂ : ‖H u₂‖ ≤ δ⁻¹ * ∑ r ∈ s, ‖b r‖ ^ 2 := by
    simpa only [H, u₂, norm_mul, norm_expPhase, mul_one] using
      periodic_hilbert_inequality s α u₂ hδ hsep
  have htail : ((H u₁ - H u₂) / (2 * Complex.I)).re ≤ δ⁻¹ * ∑ r ∈ s, ‖b r‖ ^ 2 := by
    have hre_le := Complex.re_le_norm ((H u₁ - H u₂) / (2 * Complex.I))
    rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one] at hre_le
    linarith [norm_sub_le (H u₁) (H u₂)]
  linarith

/-- **Additive large sieve inequality** ([MontgomeryVaughan1974]; [MontgomeryVaughan2007];
[IwaniecKowalski2004]): for `δ`-well-spaced frequencies modulo `1` and any finite interval
`Ioc M (M + N)` (`M : ℤ`, `N : ℕ`),
`∑ r ∈ s, ‖∑ n ∈ Ioc M (M + N), a n * e(α r * n)‖ ^ 2 ≤
  (N + δ⁻¹) * ∑ n ∈ Ioc M (M + N), ‖a n‖ ^ 2`. -/
theorem additive_largeSieve {ι : Type*} (s : Finset ι) (α : ι → ℝ)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r ∈ s, ∀ t ∈ s, r ≠ t → δ ≤ circleDist (α r) (α t)) :
    ∑ r ∈ s, ‖∑ n ∈ Finset.Ioc M (M + N), a n * expPhase (α r * n)‖ ^ 2 ≤
      ((N : ℝ) + δ⁻¹) * ∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2 :=
  dual_norm_sq_le s (Finset.Ioc M (M + N)) (fun r n => expPhase (α r * n)) (by positivity)
    (fun b => dual_additive_largeSieve s α b M N hδ hsep) a

/-! ### Farey fraction specialization -/

/-- Distinct reduced Farey fractions `a₁ / q₁` and `a₂ / q₂` with `1 ≤ q₁, q₂ ≤ Q` are at least
`1 / Q ^ 2` apart modulo `1`. -/
theorem farey_circleDist_ge {q₁ a₁ q₂ a₂ Q : ℕ}
    (hq₁ : 1 ≤ q₁) (hq₁Q : q₁ ≤ Q) (ha₁ : a₁ < q₁) (hcop₁ : Nat.Coprime a₁ q₁)
    (hq₂ : 1 ≤ q₂) (hq₂Q : q₂ ≤ Q) (ha₂ : a₂ < q₂) (hcop₂ : Nat.Coprime a₂ q₂)
    (hne : q₁ ≠ q₂ ∨ a₁ ≠ a₂) :
    ((Q : ℝ) ^ 2)⁻¹ ≤ circleDist ((a₁ : ℝ) / q₁) ((a₂ : ℝ) / q₂) := by
  rw [le_circleDist_iff]
  intro k
  let m : ℤ := (a₁ : ℤ) * q₂ - (a₂ : ℤ) * q₁ - k * q₁ * q₂
  have hm_ne : m ≠ 0 := by
    intro hm0
    have hmod1 : (q₁ : ℤ) ∣ (a₁ : ℤ) * q₂ := ⟨(a₂ : ℤ) + k * q₂, by linarith⟩
    have hmod2 : (q₂ : ℤ) ∣ (a₂ : ℤ) * q₁ := ⟨(a₁ : ℤ) - k * q₁, by linarith⟩
    have h12 : q₁ ∣ q₂ := by
      have hcop1z : IsCoprime (q₁ : ℤ) (a₁ : ℤ) := (Nat.coprime_comm.mp hcop₁).isCoprime
      exact Int.natCast_dvd.mp (hcop1z.dvd_of_dvd_mul_left hmod1)
    have h21 : q₂ ∣ q₁ := by
      have hcop2z : IsCoprime (q₂ : ℤ) (a₂ : ℤ) := (Nat.coprime_comm.mp hcop₂).isCoprime
      exact Int.natCast_dvd.mp (hcop2z.dvd_of_dvd_mul_left hmod2)
    have hqq : q₁ = q₂ := Nat.dvd_antisymm h12 h21
    subst hqq
    have hdiff : (a₁ : ℤ) - a₂ = k * q₁ := by nlinarith [show 0 < (q₁ : ℤ) by omega]
    have hlt : -(q₁ : ℤ) < (a₁ : ℤ) - a₂ ∧ (a₁ : ℤ) - a₂ < q₁ := by omega
    have hk0 : k = 0 := by
      rcases le_or_gt k (-1) with hk | hk
      · exfalso; nlinarith [hlt.1, show (1 : ℤ) ≤ q₁ by omega]
      · rcases le_or_gt 1 k with hk2 | hk2
        · exfalso; nlinarith [hlt.2, show (1 : ℤ) ≤ q₁ by omega]
        · omega
    have haa : a₁ = a₂ := by
      subst hk0
      omega
    exact hne.elim (fun h => h rfl) (fun h => h haa)
  have hm_abs : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm_ne
  have hq₁_pos : (0 : ℝ) < q₁ := by exact_mod_cast hq₁
  have hq₂_pos : (0 : ℝ) < q₂ := by exact_mod_cast hq₂
  have hdiv : |(a₁ : ℝ) / q₁ - (a₂ : ℝ) / q₂ - k| = |(m : ℝ)| / ((q₁ : ℝ) * q₂) := by
    have heq : (a₁ : ℝ) / q₁ - (a₂ : ℝ) / q₂ - k = (m : ℝ) / ((q₁ : ℝ) * q₂) := by
      simp only [m]
      push_cast
      field_simp [hq₁_pos.ne', hq₂_pos.ne']
    rw [heq, abs_div, abs_of_pos (mul_pos hq₁_pos hq₂_pos)]
  have hQ_sq : (q₁ : ℝ) * q₂ ≤ (Q : ℝ) ^ 2 := by
    have h1 : (q₁ : ℝ) ≤ Q := by exact_mod_cast hq₁Q
    have h2 : (q₂ : ℝ) ≤ Q := by exact_mod_cast hq₂Q
    nlinarith
  rw [hdiv]
  calc ((Q : ℝ) ^ 2)⁻¹ ≤ ((q₁ : ℝ) * q₂)⁻¹ := by
        exact inv_anti₀ (mul_pos hq₁_pos hq₂_pos) hQ_sq
    _ = 1 / ((q₁ : ℝ) * q₂) := (one_div _).symm
    _ ≤ |(m : ℝ)| / ((q₁ : ℝ) * q₂) := by
        gcongr

/-- **Farey fraction large sieve inequality** ([MontgomeryVaughan1974]; [MontgomeryVaughan2007];
[IwaniecKowalski2004]): summing over reduced fractions `a / q` with `1 ≤ q ≤ Q`,
`∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (Nat.Coprime · q),
  ‖∑ n ∈ Ioc M (M + N), c n * e(a * n / q)‖ ^ 2 ≤
  (N + Q ^ 2) * ∑ n ∈ Ioc M (M + N), ‖c n‖ ^ 2`. -/
theorem farey_largeSieve (Q : ℕ) (c : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        ‖∑ n ∈ Finset.Ioc M (M + N), c n * expPhase ((a : ℝ) / q * n)‖ ^ 2 ≤
      ((N : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Ioc M (M + N), ‖c n‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · have hpos : 0 ≤ ((N : ℝ) + ((0 : ℕ) : ℝ) ^ 2) * ∑ n ∈ Finset.Ioc M (M + N), ‖c n‖ ^ 2 := by
      positivity
    simpa only [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty] using hpos
  let s : Finset (Σ _ : ℕ, ℕ) :=
    (Finset.Icc 1 Q).sigma (fun q => (Finset.range q).filter (fun a => Nat.Coprime a q))
  let α : (Σ _ : ℕ, ℕ) → ℝ := fun p => (p.2 : ℝ) / p.1
  have hQ_sq_pos : (0 : ℝ) < (Q : ℝ) ^ 2 := by positivity
  have hls := additive_largeSieve s α c M N (inv_pos.mpr hQ_sq_pos) (fun p₁ hp₁ p₂ hp₂ hne => by
    simp only [s, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at hp₁ hp₂
    have hneq : p₁.1 ≠ p₂.1 ∨ p₁.2 ≠ p₂.2 := by
      by_contra h
      push Not at h
      exact hne (Sigma.ext h.1 (heq_of_eq h.2))
    exact farey_circleDist_ge hp₁.1.1 hp₁.1.2 hp₁.2.1 hp₁.2.2
      hp₂.1.1 hp₂.1.2 hp₂.2.1 hp₂.2.2 hneq)
  rw [Finset.sum_sigma, inv_inv] at hls
  exact hls

/-- Dual form of the Farey fraction large sieve inequality. -/
theorem dual_farey_largeSieve (Q : ℕ) (b : ℕ → ℕ → ℂ) (M : ℤ) (N : ℕ) :
    ∑ n ∈ Finset.Ioc M (M + N),
        ‖∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          b q a * expPhase ((a : ℝ) / q * n)‖ ^ 2 ≤
      ((N : ℝ) + (Q : ℝ) ^ 2) *
        ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖b q a‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · simp only [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero, le_rfl]
  let s : Finset (Σ _ : ℕ, ℕ) :=
    (Finset.Icc 1 Q).sigma (fun q => (Finset.range q).filter (fun a => Nat.Coprime a q))
  have hQ_sq_pos : (0 : ℝ) < (Q : ℝ) ^ 2 := by positivity
  have hls := dual_additive_largeSieve s (fun p => (p.2 : ℝ) / p.1) (fun p => b p.1 p.2)
    M N (inv_pos.mpr hQ_sq_pos) (fun p₁ hp₁ p₂ hp₂ hne => by
      simp only [s, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter,
        Finset.mem_range] at hp₁ hp₂
      have hneq : p₁.1 ≠ p₂.1 ∨ p₁.2 ≠ p₂.2 := by
        by_contra h
        push Not at h
        exact hne (Sigma.ext h.1 (heq_of_eq h.2))
      exact farey_circleDist_ge hp₁.1.1 hp₁.1.2 hp₁.2.1 hp₁.2.2
        hp₂.1.1 hp₂.1.2 hp₂.2.1 hp₂.2.2 hneq)
  simpa only [s, Finset.sum_sigma, inv_inv] using hls

end Cslib.NumberTheory.LargeSieve
