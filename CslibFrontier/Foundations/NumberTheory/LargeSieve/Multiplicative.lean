/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.NumberTheory.LargeSieve.Additive
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.GaussSum

import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiplicative Large Sieve and Dirichlet Polynomial Mean-Value Theorem

This module proves the multiplicative large sieve inequality over primitive Dirichlet characters
and Montgomery and Vaughan's mean-value theorem for Dirichlet polynomials ([MontgomeryVaughan1974];
[MontgomeryVaughan2007]; [IwaniecKowalski2004]; [Davenport2000]):

* `Cslib.NumberTheory.LargeSieve.primitive_char_sum_mul_gaussSum`: Gauss-sum Fourier expansion of a
  primitive Dirichlet character sum in terms of reduced additive exponential sums.
* `Cslib.NumberTheory.LargeSieve.sum_primitive_dirichletCharacter_norm_sq_le`: per-modulus
  orthogonality reduction
  `(q / q.totient) * ∑^* |∑ a_n χ(n)|^2 ≤ ∑_{r coprime q} |∑ a_n e(r n / q)|^2`.
* `Cslib.NumberTheory.LargeSieve.multiplicative_largeSieve` and `dual_multiplicative_largeSieve`:
  the primal and dual multiplicative large sieve inequalities with constant `N + Q ^ 2`.
* `Cslib.NumberTheory.LargeSieve.integral_norm_sq_dirichletPoly_sub_le` and
  `integral_norm_sq_dirichletPoly_le`: mean-value bounds for
  `∫ t in 0..T, ‖∑ n ∈ Icc 1 N, a n * n ^ (-t * I)‖^2`.

## References

* [H. Davenport, *Multiplicative Number Theory*][Davenport2000]
* [H. Iwaniec and E. Kowalski, *Analytic Number Theory*][IwaniecKowalski2004]
* [H. L. Montgomery and R. C. Vaughan, *Hilbert's Inequality*][MontgomeryVaughan1974]
* [H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I*][MontgomeryVaughan2007]
-/

public section

namespace Cslib.NumberTheory.LargeSieve

open scoped BigOperators
open Finset

/-! ### Multiplicative large sieve via Gauss sums -/

/-- Expresses a character sum for a primitive Dirichlet character `χ` mod `q` (multiplied by the
Gauss sum of `χ⁻¹`) as a combination of additive exponential sums over units modulo `q`. -/
theorem primitive_char_sum_mul_gaussSum {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    (∑ n ∈ Finset.Ioc M (M + N), a n * χ n) * gaussSum χ⁻¹ ZMod.stdAddChar =
      ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        χ⁻¹ r * ∑ n ∈ Finset.Ioc M (M + N), a n * expPhase ((r : ℝ) / q * n) := by
  have hchar : ∀ n : ℤ, χ n * gaussSum χ⁻¹ ZMod.stdAddChar =
      ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        χ⁻¹ r * expPhase ((r : ℝ) / q * n) := by
    intro n
    have hdft := hχ.inv.fourierTransform_eq_inv_mul_gaussSum (-(n : ZMod q))
    rw [inv_inv, neg_neg] at hdft
    rw [← hdft, ZMod.dft_apply]
    have hsum_range : ∑ j : ZMod q, ZMod.stdAddChar (-(j * -(n : ZMod q))) • χ⁻¹ j =
        ∑ r ∈ Finset.range q, χ⁻¹ r * expPhase ((r : ℝ) / q * n) := by
      refine Finset.sum_bij (fun (j : ZMod q) _ => j.val)
        (fun j _ => Finset.mem_range.mpr (ZMod.val_lt j))
        (fun _ _ _ _ h => ZMod.val_injective q h)
        (fun r hr => ⟨(r : ZMod q), Finset.mem_univ _,
          ZMod.val_natCast_of_lt (Finset.mem_range.mp hr)⟩)
        (fun j _ => ?_)
      rw [smul_eq_mul, mul_comm, mul_neg, neg_neg]
      conv_lhs => rw [← ZMod.natCast_zmod_val j]
      congr 1
      have hcoe := ZMod.stdAddChar_coe (N := q) ((j.val : ℤ) * n)
      push_cast at hcoe
      rw [hcoe, expPhase_def]
      congr 1
      have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
      push_cast
      field_simp [hq_ne]
    rw [hsum_range, Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs with hcop
    · rfl
    · have hnu : ¬IsUnit (r : ZMod q) := by rwa [ZMod.isUnit_iff_coprime]
      rw [MulChar.map_nonunit _ hnu, zero_mul]
  rw [Finset.sum_mul]
  calc ∑ n ∈ Finset.Ioc M (M + N), a n * χ n * gaussSum χ⁻¹ ZMod.stdAddChar
      = ∑ n ∈ Finset.Ioc M (M + N), ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          a n * (χ⁻¹ r * expPhase ((r : ℝ) / q * n)) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [mul_assoc, hchar n, Finset.mul_sum]
    _ = ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          χ⁻¹ r * ∑ n ∈ Finset.Ioc M (M + N), a n * expPhase ((r : ℝ) / q * n) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => by ring

/-- Orthogonality identity for Dirichlet characters modulo `q`:
`∑ χ : DirichletCharacter ℂ q, ‖∑ r ∈ (range q).filter (Nat.Coprime · q), χ⁻¹ r * F r‖^2 =
  q.totient * ∑ r ∈ (range q).filter (Nat.Coprime · q), ‖F r‖^2`. -/
theorem sum_dirichletCharacter_norm_sq_eq {q : ℕ} (hq : 1 ≤ q) (F : ℕ → ℂ) :
    ∑ χ : DirichletCharacter ℂ q,
        ‖∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q), χ⁻¹ r * F r‖ ^ 2 =
      (q.totient : ℝ) *
        ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q), ‖F r‖ ^ 2 := by
  classical
  have : NeZero q := ⟨by omega⟩
  let S := (Finset.range q).filter (fun r => Nat.Coprime r q)
  have hnorm_sq : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * star z := fun z => by
    rw [← Complex.ofReal_pow, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have horthog_c : ((∑ χ : DirichletCharacter ℂ q, ‖∑ r ∈ S, χ⁻¹ r * F r‖ ^ 2 : ℝ) : ℂ) =
      (((q.totient : ℝ) * ∑ r ∈ S, ‖F r‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    simp_rw [hnorm_sq, Finset.sum_mul, star_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap : ∑ r ∈ S, ∑ χ : DirichletCharacter ℂ q, ∑ t ∈ S,
          χ⁻¹ r * F r * star (χ⁻¹ t * F t) =
        ∑ r ∈ S, ∑ t ∈ S, (F r * star (F t)) *
          ∑ χ : DirichletCharacter ℂ q, χ⁻¹ r * χ t := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [star_mul, MulChar.star_apply', inv_inv]; ring
    rw [hswap]
    have hcollapse : ∀ r ∈ S, ∑ t ∈ S, (F r * star (F t)) *
          ∑ χ : DirichletCharacter ℂ q, χ⁻¹ r * χ t =
        (q.totient : ℂ) * (F r * star (F r)) := by
      intro r hr
      have hr' := Finset.mem_filter.mp hr
      have hunit : IsUnit (r : ZMod q) := (ZMod.isUnit_iff_coprime r q).mpr hr'.2
      have hinner : ∀ t : ℕ, ∑ χ : DirichletCharacter ℂ q, χ⁻¹ (r : ZMod q) * χ t =
          if (r : ZMod q) = (t : ZMod q) then (q.totient : ℂ) else 0 := fun t => by
        have hinv : ∀ χ : DirichletCharacter ℂ q, χ⁻¹ (r : ZMod q) = χ (r : ZMod q)⁻¹ := fun χ => by
          rw [MulChar.inv_apply_eq_inv']
          exact inv_eq_of_mul_eq_one_left (by
            rw [← map_mul, (ZMod.inv_mul_eq_one_of_isUnit hunit (r : ZMod q)).mpr rfl, map_one])
        simp_rw [hinv]
        exact DirichletCharacter.sum_char_inv_mul_char_eq ℂ hunit (t : ZMod q)
      simp_rw [hinner]
      rw [← Finset.add_sum_erase S _ hr, ite_eq_left_iff.mpr (fun h => (h rfl).elim)]
      have hzero : ∑ t ∈ S.erase r, F r * star (F t) *
          (if (r : ZMod q) = (t : ZMod q) then (q.totient : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        have ht' := Finset.mem_filter.mp (Finset.erase_subset r S ht)
        have hne_mod : (r : ZMod q) ≠ (t : ZMod q) := by
          intro hmod
          have hval := congrArg ZMod.val hmod
          rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hr'.1),
            ZMod.val_natCast_of_lt (Finset.mem_range.mp ht'.1)] at hval
          exact (Finset.mem_erase.mp ht).1 hval.symm
        rw [ite_eq_right_iff.mpr (fun h => (hne_mod h).elim), mul_zero]
      rw [hzero, add_zero, mul_comm]
    rw [Finset.sum_congr rfl hcollapse, ← Finset.mul_sum]
  simpa only [Complex.ofReal_re] using congrArg Complex.re horthog_c

open scoped Classical in
/-- Per-modulus orthogonality reduction from primitive Dirichlet character sums modulo `q` to
additive exponential sums at reduced fractions modulo `q`. -/
theorem sum_primitive_dirichletCharacter_norm_sq_le {q : ℕ} (hq : 1 ≤ q)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    (q : ℝ) / q.totient *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          ‖∑ n ∈ Finset.Ioc M (M + N), a n * χ n‖ ^ 2 ≤
      ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        ‖∑ n ∈ Finset.Ioc M (M + N), a n * expPhase ((r : ℝ) / q * n)‖ ^ 2 := by
  have : NeZero q := ⟨by omega⟩
  let S := (Finset.range q).filter (fun r => Nat.Coprime r q)
  let F : ℕ → ℂ := fun r => ∑ n ∈ Finset.Ioc M (M + N), a n * expPhase ((r : ℝ) / q * n)
  have hprim : ∀ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
      (q : ℝ) * ‖∑ n ∈ Finset.Ioc M (M + N), a n * χ n‖ ^ 2 = ‖∑ r ∈ S, χ⁻¹ r * F r‖ ^ 2 := by
    intro χ hχ
    have hχ' := (Finset.mem_filter.mp hχ).2
    have hgs := DirichletCharacter.norm_gaussSum_stdAddChar hχ'.inv
    rw [← primitive_char_sum_mul_gaussSum hχ' a M N, norm_mul, mul_pow, hgs,
      Real.sq_sqrt (Nat.cast_nonneg q), mul_comm]
  have htot_pos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  rw [div_mul_eq_mul_div, div_le_iff₀ htot_pos]
  calc (q : ℝ) * ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          ‖∑ n ∈ Finset.Ioc M (M + N), a n * χ n‖ ^ 2
      = ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          ‖∑ r ∈ S, χ⁻¹ r * F r‖ ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl hprim
    _ ≤ ∑ χ : DirichletCharacter ℂ q, ‖∑ r ∈ S, χ⁻¹ r * F r‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
    _ = (q.totient : ℝ) * ∑ r ∈ S, ‖F r‖ ^ 2 := sum_dirichletCharacter_norm_sq_eq hq F
    _ = (∑ r ∈ S, ‖F r‖ ^ 2) * q.totient := mul_comm _ _

open scoped Classical in
/-- **Multiplicative large sieve inequality** ([MontgomeryVaughan1974]; [MontgomeryVaughan2007];
[IwaniecKowalski2004]; [Davenport2000]): for any `Q : ℕ`, any `a : ℤ → ℂ`, and any interval
`Ioc M (M + N)` (`M : ℤ`, `N : ℕ`),
`∑ q ∈ Icc 1 Q, (q / q.totient) * ∑^*_{\chi \bmod q} ‖∑ n ∈ Ioc M (M + N), a n * χ n‖ ^ 2 ≤
  (N + Q ^ 2) * ∑ n ∈ Ioc M (M + N), ‖a n‖ ^ 2`. -/
theorem multiplicative_largeSieve (Q : ℕ) (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q,
        (q : ℝ) / q.totient *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
            ‖∑ n ∈ Finset.Ioc M (M + N), a n * χ n‖ ^ 2 ≤
      ((N : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2 := by
  calc ∑ q ∈ Finset.Icc 1 Q,
          (q : ℝ) / q.totient *
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
              ‖∑ n ∈ Finset.Ioc M (M + N), a n * χ n‖ ^ 2
      ≤ ∑ q ∈ Finset.Icc 1 Q,
          ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
            ‖∑ n ∈ Finset.Ioc M (M + N), a n * expPhase ((r : ℝ) / q * n)‖ ^ 2 :=
        Finset.sum_le_sum fun q hq =>
          sum_primitive_dirichletCharacter_norm_sq_le (Finset.mem_Icc.mp hq).1 a M N
    _ ≤ ((N : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2 :=
        farey_largeSieve Q a M N

open scoped Classical in
/-- **Dual multiplicative large sieve inequality** ([MontgomeryVaughan2007]; [IwaniecKowalski2004]):
dual form obtained via `dual_norm_sq_le` from `multiplicative_largeSieve`. -/
theorem dual_multiplicative_largeSieve (Q : ℕ)
    (b : ∀ q : ℕ, DirichletCharacter ℂ q → ℂ) (M : ℤ) (N : ℕ) :
    ∑ n ∈ Finset.Ioc M (M + N),
        ‖∑ q ∈ Finset.Icc 1 Q,
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
            (((q : ℝ) / q.totient).sqrt : ℂ) * b q χ * χ n‖ ^ 2 ≤
      ((N : ℝ) + (Q : ℝ) ^ 2) *
        ∑ q ∈ Finset.Icc 1 Q,
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
            ‖b q χ‖ ^ 2 := by
  let s : Finset (Σ q : ℕ, DirichletCharacter ℂ q) :=
    (Finset.Icc 1 Q).sigma
      (fun q => Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive))
  let K : (Σ q : ℕ, DirichletCharacter ℂ q) → ℤ → ℂ := fun p n =>
    (((p.1 : ℝ) / p.1.totient).sqrt : ℂ) * p.2 n
  have hprimal : ∀ a : ℤ → ℂ,
      ∑ p ∈ s, ‖∑ n ∈ Finset.Ioc M (M + N), a n * K p n‖ ^ 2 ≤
        ((N : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2 := by
    intro a
    have heq : ∑ p ∈ s, ‖∑ n ∈ Finset.Ioc M (M + N), a n * K p n‖ ^ 2 =
        ∑ q ∈ Finset.Icc 1 Q, (q : ℝ) / q.totient *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
            ‖∑ n ∈ Finset.Ioc M (M + N), a n * χ n‖ ^ 2 := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ _ => ?_
      have hfactor : ∑ n ∈ Finset.Ioc M (M + N), a n * K ⟨q, χ⟩ n =
          (((q : ℝ) / q.totient).sqrt : ℂ) * ∑ n ∈ Finset.Ioc M (M + N), a n * χ n := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => by simp only [K]; ring
      rw [hfactor, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (by positivity)]
    exact heq ▸ multiplicative_largeSieve Q a M N
  have hdual := dual_norm_sq_le (Finset.Ioc M (M + N)) s (fun n p => K p n) (by positivity)
    hprimal (fun p => b p.1 p.2)
  have hL : ∑ n ∈ Finset.Ioc M (M + N), ‖∑ p ∈ s, b p.1 p.2 * K p n‖ ^ 2 =
      ∑ n ∈ Finset.Ioc M (M + N), ‖∑ q ∈ Finset.Icc 1 Q,
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          (((q : ℝ) / q.totient).sqrt : ℂ) * b q χ * χ n‖ ^ 2 := by
    refine Finset.sum_congr rfl fun n _ => ?_
    congr 2
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun χ _ => ?_
    dsimp only; simp only [K]; ring
  have hR : ∑ p ∈ s, ‖b p.1 p.2‖ ^ 2 = ∑ q ∈ Finset.Icc 1 Q,
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive), ‖b q χ‖ ^ 2 := by
    rw [Finset.sum_sigma]
  simpa only [hL, hR] using hdual

/-! ### Dirichlet polynomial mean-value theorem -/

private lemma cpow_neg_mul_I_eq_exp {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (n : ℂ) ^ (-(t : ℂ) * Complex.I) =
      Complex.exp (-(Complex.I * (Real.log n : ℂ)) * (t : ℂ)) := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Complex.cpow_def_of_ne_zero hn_ne, ← Complex.natCast_log]
  congr 1
  ring

private lemma norm_cpow_neg_mul_I {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    ‖(n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ = 1 := by
  rw [cpow_neg_mul_I_eq_exp hn, show -(Complex.I * (Real.log n : ℂ)) * (t : ℂ) =
    ((- (Real.log n * t) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma star_cpow_neg_mul_I {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    star ((n : ℂ) ^ (-(t : ℂ) * Complex.I)) =
      Complex.exp ((Complex.I * (Real.log n : ℂ)) * (t : ℂ)) := by
  rw [cpow_neg_mul_I_eq_exp hn, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

private lemma cpow_mul_star_cpow {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (t : ℝ) :
    (m : ℂ) ^ (-(t : ℂ) * Complex.I) * star ((n : ℂ) ^ (-(t : ℂ) * Complex.I)) =
      Complex.exp (Complex.I * ((Real.log n - Real.log m : ℝ) : ℂ) * (t : ℂ)) := by
  rw [cpow_neg_mul_I_eq_exp hm, star_cpow_neg_mul_I hn, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma log_sub_log_ge_of_mem_Icc {m n N : ℕ}
    (hm1 : 1 ≤ m) (hmN : m ≤ N) (hn1 : 1 ≤ n) (hnN : n ≤ N) (hne : m ≠ n) :
    (N : ℝ)⁻¹ ≤ |Real.log m - Real.log n| := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hstep : ∀ a b : ℕ, 1 ≤ a → a < b → b ≤ N → (N : ℝ)⁻¹ ≤ Real.log b - Real.log a := by
    intro a b ha1 hab hbN
    have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha1
    have hb_pos : (0 : ℝ) < b := by exact_mod_cast ha1.trans hab.le
    have hlog := Real.log_le_sub_one_of_pos (div_pos ha_pos hb_pos)
    rw [Real.log_div ha_pos.ne' hb_pos.ne'] at hlog
    have h1 : (1 : ℝ) ≤ (b : ℝ) - a := by linarith [show (a : ℝ) + 1 ≤ b by exact_mod_cast hab]
    have h2 : ((b : ℝ) - a) / b ≥ (N : ℝ)⁻¹ := by
      have hb_le : (b : ℝ) ≤ N := by exact_mod_cast hbN
      calc (N : ℝ)⁻¹ = 1 / N := (one_div _).symm
        _ ≤ 1 / b := one_div_le_one_div_of_le hb_pos hb_le
        _ ≤ ((b : ℝ) - a) / b := by gcongr
    have hdiff : 1 - (a : ℝ) / b = ((b : ℝ) - a) / b := by field_simp [hb_pos.ne']
    linarith
  rcases lt_trichotomy m n with hlt | heq | hgt
  · rw [abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hm_pos (by exact_mod_cast hlt.le)))]
    exact hstep m n hm1 hlt hnN
  · exact absurd heq hne
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hn_pos (by exact_mod_cast hgt.le)))]
    exact hstep n m hn1 hgt hmN

/-- Exact formula separating the diagonal mean-square term from the logarithmic Hilbert
quadratic forms in `∫ t in 0..T, ‖∑ n ∈ Icc 1 N, a n * n ^ (-t * I)‖^2`. -/
theorem integral_norm_sq_dirichletPoly_eq (N : ℕ) (a : ℕ → ℂ) (T : ℝ) :
    (((∫ t in (0 : ℝ)..T,
          ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2) -
        T * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 : ℝ) : ℂ) =
      ((∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).erase m,
          a m * star (a n) / ((Real.log m - Real.log n : ℝ) : ℂ)) -
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).erase m,
          (a m * (m : ℂ) ^ (-(T : ℂ) * Complex.I)) *
            star (a n * (n : ℂ) ^ (-(T : ℂ) * Complex.I)) /
            ((Real.log m - Real.log n : ℝ) : ℂ)) / Complex.I := by
  classical
  let s : Finset ℕ := Finset.Icc 1 N
  let uT : ℕ → ℂ := fun m => a m * (m : ℂ) ^ (-(T : ℂ) * Complex.I)
  have hnorm_sq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hpt : ∀ t : ℝ, ((‖∑ m ∈ s, a m * (m : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ s, ∑ n ∈ s, (a m * star (a n)) *
        Complex.exp (Complex.I * ((Real.log n - Real.log m : ℝ) : ℂ) * (t : ℂ)) := by
    intro t
    rw [hnorm_sq, Finset.sum_mul]; simp_rw [star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => ?_
    rw [star_mul, ← cpow_mul_star_cpow (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hn).1 t]
    ring
  have hint_eq : (∫ t in (0 : ℝ)..T,
        ((‖∑ m ∈ s, a m * (m : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ)) =
      ∑ m ∈ s, ∑ n ∈ s, ∫ t in (0 : ℝ)..T, (a m * star (a n)) *
        Complex.exp (Complex.I * ((Real.log n - Real.log m : ℝ) : ℂ) * (t : ℂ)) := by
    simp_rw [hpt]
    rw [intervalIntegral.integral_finsetSum (fun m _ =>
      Continuous.intervalIntegrable (by fun_prop) _ _)]
    exact Finset.sum_congr rfl fun m _ => intervalIntegral.integral_finsetSum (fun n _ =>
      Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [Complex.ofReal_sub, ← intervalIntegral.integral_ofReal, hint_eq]
  have hsplit : ∀ m ∈ s, ∑ n ∈ s, ∫ t in (0 : ℝ)..T, (a m * star (a n)) *
        Complex.exp (Complex.I * ((Real.log n - Real.log m : ℝ) : ℂ) * (t : ℂ)) =
      ((T * ‖a m‖ ^ 2 : ℝ) : ℂ) +
        (∑ n ∈ s.erase m, a m * star (a n) / ((Real.log m - Real.log n : ℝ) : ℂ) -
          ∑ n ∈ s.erase m, uT m * star (uT n) / ((Real.log m - Real.log n : ℝ) : ℂ)) /
            Complex.I := by
    intro m hm
    rw [← Finset.add_sum_erase s _ hm]
    congr 1
    · simp only [sub_self, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
        intervalIntegral.integral_const, Complex.real_smul, sub_zero]
      rw [Complex.ofReal_mul, ← hnorm_sq]
    · rw [← Finset.sum_sub_distrib, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hm1 := (Finset.mem_Icc.mp hm).1
      have hmN := (Finset.mem_Icc.mp hm).2
      have hn' := Finset.mem_Icc.mp (Finset.erase_subset m s hn)
      have hlog_ne : Real.log n - Real.log m ≠ 0 := fun h0 => by
        have hlt := log_sub_log_ge_of_mem_Icc hm1 hmN hn'.1 hn'.2 (Finset.mem_erase.mp hn).1.symm
        rw [abs_sub_comm, h0, abs_zero] at hlt
        linarith [inv_pos.mpr (show (0 : ℝ) < N by exact_mod_cast hm1.trans hmN)]
      have hc : Complex.I * ((Real.log n - Real.log m : ℝ) : ℂ) ≠ 0 :=
        mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hlog_ne)
      rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex hc]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      rw [show uT m * star (uT n) = (a m * star (a n)) *
          Complex.exp (Complex.I * ((Real.log n - Real.log m : ℝ) : ℂ) * (T : ℂ)) by
        simp only [uT, star_mul, ← cpow_mul_star_cpow hm1 hn'.1 T]; ring]
      have hdiff_ne : ((Real.log m - Real.log n : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (fun h0 => hlog_ne (by linarith))
      rw [show Complex.I * ((Real.log n - Real.log m : ℝ) : ℂ) =
        -(Complex.I * ((Real.log m - Real.log n : ℝ) : ℂ)) by push_cast; ring]
      field_simp [Complex.I_ne_zero, hdiff_ne]; ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  simp only [Finset.sum_sub_distrib, div_eq_mul_inv, ← Finset.sum_mul, uT]
  push_cast; rw [← Finset.mul_sum]; ring

/-- **Montgomery–Vaughan Dirichlet polynomial mean-value theorem** ([MontgomeryVaughan1974];
[MontgomeryVaughan2007]): for any `N : ℕ`, `a : ℕ → ℂ`, and `T : ℝ`,
`|∫ t in 0..T, ‖∑ n ∈ Icc 1 N, a n * n ^ (-t * I)‖^2 - T * ∑ n ∈ Icc 1 N, ‖a n‖^2| ≤
  2 * π * N * ∑ n ∈ Icc 1 N, ‖a n‖^2`. -/
theorem integral_norm_sq_dirichletPoly_sub_le (N : ℕ) (a : ℕ → ℂ) (T : ℝ) :
    |(∫ t in (0 : ℝ)..T, ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2) -
        T * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2| ≤
      2 * Real.pi * N * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.cast_zero, mul_zero, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one,
      Finset.sum_empty, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      intervalIntegral.integral_zero, sub_self, abs_zero, le_rfl]
  let s : Finset ℕ := Finset.Icc 1 N
  let uT : ℕ → ℂ := fun m => a m * (m : ℂ) ^ (-(T : ℂ) * Complex.I)
  let H : (ℕ → ℂ) → ℂ := fun u => ∑ m ∈ s, ∑ n ∈ s.erase m,
    u m * star (u n) / ((Real.log m - Real.log n : ℝ) : ℂ)
  have hsep : ∀ m ∈ s, ∀ n ∈ s, m ≠ n → (N : ℝ)⁻¹ ≤ |Real.log m - Real.log n| :=
    fun m hm n hn hne => log_sub_log_ge_of_mem_Icc (Finset.mem_Icc.mp hm).1
      (Finset.mem_Icc.mp hm).2 (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2 hne
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hHa : ‖H a‖ ≤ Real.pi * N * ∑ m ∈ s, ‖a m‖ ^ 2 := by
    have h := hilbert_inequality s (fun m => Real.log m) a (inv_pos.mpr hN_pos) hsep
    rwa [inv_inv] at h
  have hHuT : ‖H uT‖ ≤ Real.pi * N * ∑ m ∈ s, ‖a m‖ ^ 2 := by
    have h := hilbert_inequality s (fun m => Real.log m) uT (inv_pos.mpr hN_pos) hsep
    rw [inv_inv] at h
    refine h.trans_eq ?_
    congr 1
    exact Finset.sum_congr rfl fun m hm => by
      simp only [uT, norm_mul, norm_cpow_neg_mul_I (Finset.mem_Icc.mp hm).1, mul_one]
  have hHa' : ‖H a‖ ≤ Real.pi * N * ∑ m ∈ s, ‖a m‖ ^ 2 := hHa
  calc |(∫ t in (0 : ℝ)..T, ‖∑ m ∈ s, a m * (m : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2) -
          T * ∑ m ∈ s, ‖a m‖ ^ 2|
      = ‖(((∫ t in (0 : ℝ)..T, ‖∑ m ∈ s, a m * (m : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2) -
          T * ∑ m ∈ s, ‖a m‖ ^ 2 : ℝ) : ℂ)‖ := (Complex.norm_real _).symm
    _ = ‖(H a - H uT) / Complex.I‖ := by rw [integral_norm_sq_dirichletPoly_eq]
    _ = ‖H a - H uT‖ := by simp [Complex.norm_I]
    _ ≤ ‖H a‖ + ‖H uT‖ := norm_sub_le _ _
    _ ≤ Real.pi * N * ∑ m ∈ s, ‖a m‖ ^ 2 + Real.pi * N * ∑ m ∈ s, ‖a m‖ ^ 2 :=
        add_le_add hHa' hHuT
    _ = 2 * Real.pi * N * ∑ m ∈ s, ‖a m‖ ^ 2 := by ring

/-- Upper bound form of the Montgomery–Vaughan Dirichlet polynomial mean-value theorem:
`∫ t in 0..T, ‖∑ n ∈ Icc 1 N, a n * n ^ (-t * I)‖^2 ≤ (T + 2 * π * N) * ∑ n ∈ Icc 1 N, ‖a n‖^2`. -/
theorem integral_norm_sq_dirichletPoly_le (N : ℕ) (a : ℕ → ℂ) (T : ℝ) :
    (∫ t in (0 : ℝ)..T, ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2) ≤
      (T + 2 * Real.pi * N) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  have h := (abs_le.mp (integral_norm_sq_dirichletPoly_sub_le N a T)).2
  linarith

end Cslib.NumberTheory.LargeSieve
