/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.NumberTheory.LargeSieve.HilbertInequality
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Data.Int.Interval

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Additive Large Sieve Inequality

This module provides foundational step infrastructure (toward downstream consumers and
`CslibFrontierResults/` registration tracked in `#17923`) for Montgomery and Vaughan's additive
large sieve inequality and its Farey fraction specialization (after [MontgomeryVaughan1974];
[MontgomeryVaughan2007]; [IwaniecKowalski2004]):

* `Cslib.NumberTheory.LargeSieve.dual_norm_sq_le`: finite-sum Hilbert-space duality relating
  operator bounds for a matrix kernel `K r n` and its transpose `fun n r => K r n`.
* `Cslib.NumberTheory.LargeSieve.dual_additive_largeSieve`: foundational step toward `#17923` for
  the dual exponential-sum bound over `Real.fourierChar` with constant `N + δ⁻¹`.
* `Cslib.NumberTheory.LargeSieve.additive_largeSieve`: foundational step toward `#17923` for the
  primal additive large sieve with constant `N + δ⁻¹`.
* `Cslib.NumberTheory.LargeSieve.farey_largeSieve` and
  `Cslib.NumberTheory.LargeSieve.dual_farey_largeSieve`: foundational steps toward `#17923` for
  the `N + Q ^ 2` Farey fraction large sieve over reduced fractions `a / q` (`1 ≤ q ≤ Q`).

## References

* [H. Iwaniec and E. Kowalski, *Analytic Number Theory*][IwaniecKowalski2004]
* [H. L. Montgomery and R. C. Vaughan, *Hilbert's Inequality*][MontgomeryVaughan1974]
* [H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I*][MontgomeryVaughan2007]
-/

public section

namespace Cslib.NumberTheory.LargeSieve

open scoped BigOperators
open Finset

/-! ### Telescoping geometric sums for `Real.fourierChar` -/

private lemma fourierChar_half_sub_neg_half (θ : ℝ) :
    (Real.fourierChar (θ / 2) : ℂ) - (Real.fourierChar (-(θ / 2)) : ℂ) =
      2 * Complex.I * (Real.sin (Real.pi * θ) : ℂ) := by
  have h1 : (Real.fourierChar (θ / 2) : ℂ) =
      Real.cos (Real.pi * θ) + (Real.sin (Real.pi * θ) : ℂ) * Complex.I := by
    rw [Real.fourierChar_apply, show 2 * Real.pi * (θ / 2) = Real.pi * θ by ring]
    exact Complex.exp_ofReal_mul_I (Real.pi * θ)
  have h2 : (Real.fourierChar (-(θ / 2)) : ℂ) =
      Real.cos (Real.pi * θ) - (Real.sin (Real.pi * θ) : ℂ) * Complex.I := by
    rw [Real.fourierChar_apply, show 2 * Real.pi * (-(θ / 2)) = -(Real.pi * θ) by ring,
      Complex.exp_ofReal_mul_I]
    simp [Real.cos_neg, Real.sin_neg, sub_eq_add_neg]
  rw [h1, h2]
  ring

private lemma sum_Ioc_fourierChar_mul_eq (M : ℤ) (N : ℕ) {θ : ℝ}
    (hsin : Real.sin (Real.pi * θ) ≠ 0) :
    ∑ n ∈ Finset.Ioc M (M + N), (Real.fourierChar (θ * n) : ℂ) =
      ((Real.fourierChar (θ * ((M : ℝ) + N + 1 / 2)) : ℂ) -
        (Real.fourierChar (θ * ((M : ℝ) + 1 / 2)) : ℂ)) /
        (2 * Complex.I * (Real.sin (Real.pi * θ) : ℂ)) := by
  have hden : (2 * Complex.I * (Real.sin (Real.pi * θ) : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hsin)
  rw [eq_div_iff hden, mul_comm, Finset.mul_sum, ← fourierChar_half_sub_neg_half θ]
  rw [Int.Ioc_eq_finset_map M (M + (N : ℤ)), show (M + (N : ℤ) - M).toNat = N by omega,
    Finset.sum_map]
  have hterm : ∀ k : ℕ, ((Real.fourierChar (θ / 2) : ℂ) - (Real.fourierChar (-(θ / 2)) : ℂ)) *
        (Real.fourierChar (θ * (((k : ℤ) + (M + 1) : ℤ) : ℝ)) : ℂ) =
      (Real.fourierChar (θ * ((M : ℝ) + (k + 1 : ℕ) + 1 / 2)) : ℂ) -
        (Real.fourierChar (θ * ((M : ℝ) + (k : ℕ) + 1 / 2)) : ℂ) := by
    intro k
    rw [sub_mul, ← Circle.coe_mul, ← Circle.coe_mul, ← Real.fourierChar.map_add_eq_mul,
      ← Real.fourierChar.map_add_eq_mul]
    congr 3 <;> push_cast <;> ring
  rw [Finset.sum_congr rfl fun k _ => by
    simpa only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply,
      add_comm (M + 1 : ℤ) (k : ℤ)] using hterm k]
  rw [Finset.sum_range_sub
    (fun k : ℕ => (Real.fourierChar (θ * ((M : ℝ) + k + 1 / 2)) : ℂ)) N]
  simp only [Nat.cast_zero, add_zero]

/-! ### Hilbert-space duality for finite sums -/

/-- **Duality principle** for finite-sum matrix operators: if a matrix kernel `K` satisfies a
mean-square bound over `t`, then its transpose `fun n r => K r n` satisfies the same bound
over `s`. -/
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
      rw [← complex_norm_sq_eq_mul_star (S r), Complex.ofReal_re]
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
          have hb : ∑ r ∈ s, ‖b r‖ ^ 2 = L := Finset.sum_congr rfl fun r _ => by simp [b]
          rw [hb]
          ring
  rw [sq] at hsq
  exact le_of_mul_le_mul_right hsq hpos

/-! ### Dual and primal additive large sieve inequalities -/

/-- Foundational step toward `#17923` (after [MontgomeryVaughan1974]; [MontgomeryVaughan2007];
[IwaniecKowalski2004]; primary-source check and `CslibFrontierResults/` registration tracked in
`#17923`): dual additive large sieve inequality for `δ`-well-spaced frequencies on
`UnitAddCircle = ℝ ⧸ ℤ` and any finite interval `Ioc M (M + N)` (`M : ℤ`, `N : ℕ`). -/
theorem dual_additive_largeSieve {ι : Type*} (s : Finset ι) (α : ι → ℝ)
    (b : ι → ℂ) (M : ℤ) (N : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r ∈ s, ∀ t ∈ s, r ≠ t → δ ≤ dist (α r : UnitAddCircle) (α t : UnitAddCircle)) :
    ∑ n ∈ Finset.Ioc M (M + N), ‖∑ r ∈ s, b r * (Real.fourierChar (α r * n) : ℂ)‖ ^ 2 ≤
      ((N : ℝ) + δ⁻¹) * ∑ r ∈ s, ‖b r‖ ^ 2 := by
  classical
  let u₁ : ι → ℂ := fun r => b r * (Real.fourierChar (α r * ((M : ℝ) + N + 1 / 2)) : ℂ)
  let u₂ : ι → ℂ := fun r => b r * (Real.fourierChar (α r * ((M : ℝ) + 1 / 2)) : ℂ)
  let H : (ι → ℂ) → ℂ := fun u => ∑ r ∈ s, ∑ t ∈ s.erase r,
    u r * star (u t) / (Real.sin (Real.pi * (α r - α t)) : ℂ)
  have hid : ((∑ n ∈ Finset.Ioc M (M + N),
        ‖∑ r ∈ s, b r * (Real.fourierChar (α r * n) : ℂ)‖ ^ 2 : ℝ) : ℂ) =
      (((N : ℝ) * ∑ r ∈ s, ‖b r‖ ^ 2 : ℝ) : ℂ) + (H u₁ - H u₂) / (2 * Complex.I) := by
    rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum]
    simp_rw [complex_norm_sq_sum, Finset.sum_add_distrib]
    have hdiag : ∑ n ∈ Finset.Ioc M (M + N), ∑ r ∈ s,
          ((‖b r * (Real.fourierChar (α r * n) : ℂ)‖ ^ 2 : ℝ) : ℂ) =
        ((N : ℝ) : ℂ) * ∑ r ∈ s, ((‖b r‖ ^ 2 : ℝ) : ℂ) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [Circle.norm_coe, Int.card_Ioc]
    have hoff : ∑ n ∈ Finset.Ioc M (M + N), ∑ r ∈ s, ∑ t ∈ s.erase r,
          (b r * (Real.fourierChar (α r * n) : ℂ)) *
            star (b t * (Real.fourierChar (α t * n) : ℂ)) =
        (H u₁ - H u₂) / (2 * Complex.I) := by
      rw [Finset.sum_comm]
      have hswap : ∀ r ∈ s, ∑ n ∈ Finset.Ioc M (M + N), ∑ t ∈ s.erase r,
            (b r * (Real.fourierChar (α r * n) : ℂ)) *
              star (b t * (Real.fourierChar (α t * n) : ℂ)) =
          ∑ t ∈ s.erase r, (b r * star (b t)) *
            ∑ n ∈ Finset.Ioc M (M + N), (Real.fourierChar ((α r - α t) * n) : ℂ) := by
        intro r _
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [star_mul, Circle.star_addChar, show b r * (Real.fourierChar (α r * n) : ℂ) *
            ((Real.fourierChar (-(α t * n)) : ℂ) * star (b t)) =
          (b r * star (b t)) * ((Real.fourierChar (α r * n) : ℂ) *
            (Real.fourierChar (-(α t * n)) : ℂ)) by ring,
          ← Circle.coe_mul, ← Real.fourierChar.map_add_eq_mul]
        congr 3
        ring
      rw [Finset.sum_congr rfl hswap]
      have hdiv : (H u₁ - H u₂) / (2 * Complex.I) =
          ∑ r ∈ s, ∑ t ∈ s.erase r,
            (u₁ r * star (u₁ t) - u₂ r * star (u₂ t)) /
              (2 * Complex.I * (Real.sin (Real.pi * (α r - α t)) : ℂ)) := by
        simp only [H, div_eq_mul_inv, ← Finset.sum_sub_distrib, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => ?_
        rw [mul_inv]
        ring
      rw [hdiv]
      refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun t ht => ?_
      have hsin := sin_pi_mul_sub_ne_zero hδ
        (hsep r hr t (Finset.erase_subset r s ht) (Finset.mem_erase.mp ht).1.symm)
      rw [sum_Ioc_fourierChar_mul_eq M N hsin, mul_div_assoc', mul_sub]
      congr 1
      simp only [u₁, u₂, star_mul, Circle.star_addChar]
      congr 1 <;>
        · rw [show ∀ a b c d : ℂ, a * b * (c * d) = (a * d) * (b * c) by intros; ring,
            ← Circle.coe_mul, ← Real.fourierChar.map_add_eq_mul]
          congr 3
          ring
    rw [hdiag, hoff]
  have hre := congrArg Complex.re hid
  rw [Complex.ofReal_re, Complex.add_re, Complex.ofReal_re] at hre
  have hHu : ∀ c : ℝ, ‖H (fun r => b r * (Real.fourierChar (α r * c) : ℂ))‖ ≤
      δ⁻¹ * ∑ r ∈ s, ‖b r‖ ^ 2 := fun c => by
    simpa only [H, norm_mul, Circle.norm_coe, mul_one] using
      periodic_hilbert_inequality s α (fun r => b r * (Real.fourierChar (α r * c) : ℂ)) hδ hsep
  have htail : ((H u₁ - H u₂) / (2 * Complex.I)).re ≤ δ⁻¹ * ∑ r ∈ s, ‖b r‖ ^ 2 := by
    have hre_le := Complex.re_le_norm ((H u₁ - H u₂) / (2 * Complex.I))
    rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one] at hre_le
    linarith [norm_sub_le (H u₁) (H u₂), hHu ((M : ℝ) + N + 1 / 2), hHu ((M : ℝ) + 1 / 2)]
  linarith

/-- Foundational step toward `#17923` (after [MontgomeryVaughan1974]; [MontgomeryVaughan2007];
[IwaniecKowalski2004]; primary-source check and `CslibFrontierResults/` registration tracked in
`#17923`): additive large sieve inequality for `δ`-well-spaced frequencies on
`UnitAddCircle = ℝ ⧸ ℤ` and any finite interval `Ioc M (M + N)` (`M : ℤ`, `N : ℕ`). -/
theorem additive_largeSieve {ι : Type*} (s : Finset ι) (α : ι → ℝ)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r ∈ s, ∀ t ∈ s, r ≠ t → δ ≤ dist (α r : UnitAddCircle) (α t : UnitAddCircle)) :
    ∑ r ∈ s, ‖∑ n ∈ Finset.Ioc M (M + N), a n * (Real.fourierChar (α r * n) : ℂ)‖ ^ 2 ≤
      ((N : ℝ) + δ⁻¹) * ∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2 :=
  dual_norm_sq_le s (Finset.Ioc M (M + N)) (fun r n => (Real.fourierChar (α r * n) : ℂ))
    (by positivity) (fun b => dual_additive_largeSieve s α b M N hδ hsep) a

/-! ### Farey fraction specialization -/

private lemma farey_dist_unitAddCircle_ge {q₁ a₁ q₂ a₂ Q : ℕ}
    (hq₁Q : q₁ ≤ Q) (ha₁ : a₁ < q₁) (hcop₁ : Nat.Coprime a₁ q₁)
    (hq₂Q : q₂ ≤ Q) (ha₂ : a₂ < q₂) (hcop₂ : Nat.Coprime a₂ q₂)
    (hne : q₁ ≠ q₂ ∨ a₁ ≠ a₂) :
    ((Q : ℝ) ^ 2)⁻¹ ≤
      dist (((a₁ : ℝ) / q₁ : ℝ) : UnitAddCircle) (((a₂ : ℝ) / q₂ : ℝ) : UnitAddCircle) := by
  have hq₁ : 1 ≤ q₁ := Nat.pos_of_ne_zero (by omega)
  have hq₂ : 1 ≤ q₂ := Nat.pos_of_ne_zero (by omega)
  rw [le_dist_unitAddCircle_iff]
  intro k
  let m : ℤ := (a₁ : ℤ) * q₂ - (a₂ : ℤ) * q₁ - k * q₁ * q₂
  have hm_ne : m ≠ 0 := by
    intro hm0
    have hmod1 : (q₁ : ℤ) ∣ (a₁ : ℤ) * q₂ := ⟨(a₂ : ℤ) + k * q₂, by linarith⟩
    have hmod2 : (q₂ : ℤ) ∣ (a₂ : ℤ) * q₁ := ⟨(a₁ : ℤ) - k * q₁, by linarith⟩
    have h12 : q₁ ∣ q₂ :=
      Int.natCast_dvd.mp ((Nat.coprime_comm.mp hcop₁).isCoprime.dvd_of_dvd_mul_left hmod1)
    have h21 : q₂ ∣ q₁ :=
      Int.natCast_dvd.mp ((Nat.coprime_comm.mp hcop₂).isCoprime.dvd_of_dvd_mul_left hmod2)
    have hqq : q₁ = q₂ := Nat.dvd_antisymm h12 h21
    subst hqq
    have hdiff : (a₁ : ℤ) - a₂ = k * q₁ := by nlinarith [show 0 < (q₁ : ℤ) by omega]
    have hlt : -(q₁ : ℤ) < (a₁ : ℤ) - a₂ ∧ (a₁ : ℤ) - a₂ < q₁ := by omega
    have hk0 : k = 0 := by
      rcases le_or_gt k (-1) with hk | hk
      · exfalso
        nlinarith [hlt.1, show (1 : ℤ) ≤ q₁ by omega]
      · rcases le_or_gt 1 k with hk2 | hk2
        · exfalso
          nlinarith [hlt.2, show (1 : ℤ) ≤ q₁ by omega]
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
    rw [sq]
    exact_mod_cast Nat.mul_le_mul hq₁Q hq₂Q
  rw [hdiv]
  calc ((Q : ℝ) ^ 2)⁻¹ ≤ ((q₁ : ℝ) * q₂)⁻¹ := inv_anti₀ (mul_pos hq₁_pos hq₂_pos) hQ_sq
    _ = 1 / ((q₁ : ℝ) * q₂) := (one_div _).symm
    _ ≤ |(m : ℝ)| / ((q₁ : ℝ) * q₂) := by gcongr

private lemma farey_sigma_separated (Q : ℕ) :
    let s : Finset (Σ _ : ℕ, ℕ) :=
      (Finset.Icc 1 Q).sigma (fun q => (Finset.range q).filter (fun a => Nat.Coprime a q))
    ∀ p₁ ∈ s, ∀ p₂ ∈ s, p₁ ≠ p₂ →
      ((Q : ℝ) ^ 2)⁻¹ ≤
        dist (((p₁.2 : ℝ) / p₁.1 : ℝ) : UnitAddCircle)
          (((p₂.2 : ℝ) / p₂.1 : ℝ) : UnitAddCircle) := by
  intro s p₁ hp₁ p₂ hp₂ hne
  simp only [s, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at hp₁ hp₂
  have hneq : p₁.1 ≠ p₂.1 ∨ p₁.2 ≠ p₂.2 := by
    by_contra h
    push Not at h
    exact hne (Sigma.ext h.1 (heq_of_eq h.2))
  exact farey_dist_unitAddCircle_ge hp₁.1.2 hp₁.2.1 hp₁.2.2 hp₂.1.2 hp₂.2.1 hp₂.2.2 hneq

/-- Foundational step toward `#17923` (after [MontgomeryVaughan1974]; [MontgomeryVaughan2007];
[IwaniecKowalski2004]; primary-source check and `CslibFrontierResults/` registration tracked in
`#17923`): Farey fraction large sieve inequality summing over reduced fractions `a / q` with
`1 ≤ q ≤ Q`, giving constant `(N : ℝ) + (Q : ℝ) ^ 2`. -/
theorem farey_largeSieve (Q : ℕ) (c : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        ‖∑ n ∈ Finset.Ioc M (M + N), c n * (Real.fourierChar ((a : ℝ) / q * n) : ℂ)‖ ^ 2 ≤
      ((N : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Ioc M (M + N), ‖c n‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · have hpos : 0 ≤ ((N : ℝ) + ((0 : ℕ) : ℝ) ^ 2) * ∑ n ∈ Finset.Ioc M (M + N), ‖c n‖ ^ 2 := by
      positivity
    simpa only [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty] using hpos
  let s : Finset (Σ _ : ℕ, ℕ) :=
    (Finset.Icc 1 Q).sigma (fun q => (Finset.range q).filter (fun a => Nat.Coprime a q))
  have hQ_sq_pos : (0 : ℝ) < (Q : ℝ) ^ 2 := by positivity
  have hls := additive_largeSieve s (fun p => (p.2 : ℝ) / p.1) c M N (inv_pos.mpr hQ_sq_pos)
    (farey_sigma_separated Q)
  rw [Finset.sum_sigma, inv_inv] at hls
  exact hls

/-- Foundational step toward `#17923` (after [MontgomeryVaughan1974]; [MontgomeryVaughan2007];
[IwaniecKowalski2004]; primary-source check and `CslibFrontierResults/` registration tracked in
`#17923`): dual Farey fraction large sieve inequality with constant `(N : ℝ) + (Q : ℝ) ^ 2`. -/
theorem dual_farey_largeSieve (Q : ℕ) (b : ℕ → ℕ → ℂ) (M : ℤ) (N : ℕ) :
    ∑ n ∈ Finset.Ioc M (M + N),
        ‖∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          b q a * (Real.fourierChar ((a : ℝ) / q * n) : ℂ)‖ ^ 2 ≤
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
    M N (inv_pos.mpr hQ_sq_pos) (farey_sigma_separated Q)
  simpa only [s, Finset.sum_sigma, inv_inv] using hls

/-! ### Inline boundary and non-vacuity checks -/

private example (M : ℤ) (c : ℤ → ℂ) :
    ∑ q ∈ Finset.Icc 1 0, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        ‖∑ n ∈ Finset.Ioc M (M + (0 : ℕ)), c n * (Real.fourierChar ((a : ℝ) / q * n) : ℂ)‖ ^ 2 ≤
      (((0 : ℕ) : ℝ) + ((0 : ℕ) : ℝ) ^ 2) * ∑ n ∈ Finset.Ioc M (M + (0 : ℕ)), ‖c n‖ ^ 2 :=
  farey_largeSieve 0 c M 0

private example (c : ℤ → ℂ) :
    ∑ q ∈ Finset.Icc 1 2, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        ‖∑ n ∈ Finset.Ioc (0 : ℤ) (0 + (2 : ℕ)),
          c n * (Real.fourierChar ((a : ℝ) / q * n) : ℂ)‖ ^ 2 ≤
      6 * ∑ n ∈ Finset.Ioc (0 : ℤ) (0 + (2 : ℕ)), ‖c n‖ ^ 2 := by
  have h := farey_largeSieve 2 c 0 2
  rw [show ((2 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) ^ 2 = 6 by norm_num] at h
  exact h

private example (b : ℕ → ℕ → ℂ) :
    ∑ n ∈ Finset.Ioc (0 : ℤ) (0 + (1 : ℕ)),
        ‖∑ q ∈ Finset.Icc 1 1, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          b q a * (Real.fourierChar ((a : ℝ) / q * n) : ℂ)‖ ^ 2 ≤
      2 * ∑ q ∈ Finset.Icc 1 1, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖b q a‖ ^ 2 := by
  have h := dual_farey_largeSieve 1 b 0 1
  rw [show ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) ^ 2 = 2 by norm_num] at h
  exact h

end Cslib.NumberTheory.LargeSieve
