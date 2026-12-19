/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Complex.DivisorCanonicalProduct
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Foundations.Analysis.Complex.EntireZeroCounting

/-!
# Divisor-index summability from finite-order exponential growth

This file bridges the weighted nonzero-divisor summability theorem in
`CslibFrontier.Foundations.Analysis.Complex.EntireZeroCounting` (`{z : ℂ // z ≠ 0}` weighted by
`(MeromorphicOn.divisor f Set.univ z : ℝ)`) to the multiplicity-indexed type
`DivisorZeroIndex₀ f Set.univ` required by `divisorCanonicalProduct`.

This is an intermediate building block supporting Hadamard factorization ([Hadamard1893],
Part II, §§26–28, pp. 198–204 and §32, pp. 208–209), supplying the canonical-product convergence
input from finite-order exponential growth without re-proving Jensen's formula or dyadic-shell
bounds. Full finite-order Hadamard factorization remains in a follow-up module.

Adapted from `AlexKontorovich/PrimeNumberTheoremAnd` (commit
`471f10c8164d59ed782680c5cd5d884e632e43c9`, Apache-2.0; source module
`PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.HadamardFactorization.Summability`), delegating
all Jensen and dyadic-shell estimates to `EntireZeroCounting`, adopting `EntireZeroCounting`'s
exponential-growth hypothesis `‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ)` (and dropping the
unnecessary `∃ z, f z ≠ 0` guard since `DivisorZeroIndex₀ 0 Set.univ` is empty).

## Main results

* `Cslib.ForMathlib.Complex.summable_divisorZeroIndex₀_iff`: equivalence between summability of
  a nonnegative function over `DivisorZeroIndex₀ f U` and `.toNat`-weighted summability over
  `{z : ℂ // z ≠ 0}`.
* `Cslib.ForMathlib.Complex.summable_norm_inv_rpow_divisorZeroIndex₀_of_exp_growth`:
  `Summable (fun p : DivisorZeroIndex₀ f Set.univ => ‖p.val‖⁻¹ ^ τ)` for `0 ≤ ρ < τ` under
  `‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ)` ([Hadamard1893], Part II, §§26–28, pp. 198–204).
* `Cslib.ForMathlib.Complex.summable_norm_inv_pow_divisorZeroIndex₀_of_exp_growth`: natural
  exponent form for any `n : ℕ` with `ρ < (n : ℝ)` ([Hadamard1893], Part II, §28, pp. 202–204).

## References

* [J. Hadamard, *Étude sur les propriétés des fonctions entières et en particulier d'une fonction
  considérée par Riemann*, J. Math. Pures Appl. (4) 9 (1893), 171–215][Hadamard1893]
-/

public section

noncomputable section

open Complex Filter Set

namespace Cslib.ForMathlib.Complex

/-- Summability of a nonnegative function `g` over `DivisorZeroIndex₀ f U` is equivalent to
`.toNat`-weighted summability of `g` over `{z : ℂ // z ≠ 0}`. -/
theorem summable_divisorZeroIndex₀_iff {f : ℂ → ℂ} {U : Set ℂ} {g : ℂ → ℝ}
    (hg : ∀ z, 0 ≤ g z) :
    Summable (fun p : DivisorZeroIndex₀ f U => g p.val) ↔
      Summable (fun a : {z : ℂ // z ≠ 0} =>
        ((MeromorphicOn.divisor f U a.val).toNat : ℝ) * g a.val) := by
  let e : DivisorZeroIndex₀ f U ≃
      Σ a : {z : ℂ // z ≠ 0}, Fin (MeromorphicOn.divisor f U a.val).toNat :=
    { toFun := fun p => ⟨⟨p.val, p.ne_zero⟩, ⟨p.idx, p.idx_lt⟩⟩
      invFun := fun q => ⟨q.1.val, q.1.property, q.2.val, q.2.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsig := summable_sigma_of_nonneg
    (f := fun q : Σ a : {z : ℂ // z ≠ 0}, Fin (MeromorphicOn.divisor f U a.val).toNat =>
      g q.1.val)
    fun q => hg q.1.val
  refine e.symm.summable_iff.symm.trans (hsig.trans ?_)
  refine ⟨fun ⟨_, hsum⟩ => ?_, fun hsum => ⟨fun _ => Summable.of_finite, ?_⟩⟩ <;>
    simpa [tsum_fintype, Finset.sum_const, nsmul_eq_mul] using hsum

/-- Under finite-order exponential growth `‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ)` (`0 ≤ ρ`) and
any real exponent `τ > ρ`, `∑ p : DivisorZeroIndex₀ f Set.univ, ‖p.val‖⁻¹ ^ τ` converges
([Hadamard1893], Part II, §§26–28, pp. 198–204). -/
theorem summable_norm_inv_rpow_divisorZeroIndex₀_of_exp_growth
    {f : ℂ → ℂ} {ρ τ C : ℝ} (hρ : 0 ≤ ρ) (hτ : ρ < τ) (hf : Differentiable ℂ f)
    (hC : ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ)) :
    Summable (fun p : DivisorZeroIndex₀ f Set.univ => ‖p.val‖⁻¹ ^ τ) := by
  by_cases hf0 : f = 0
  · subst hf0
    have : IsEmpty (DivisorZeroIndex₀ (0 : ℂ → ℂ) Set.univ) :=
      ⟨fun p => p.divisor_ne_zero (by simp)⟩
    exact Summable.of_finite
  · have hD : 0 ≤ MeromorphicOn.divisor f Set.univ :=
      MeromorphicOn.AnalyticOnNhd.divisor_nonneg (hf.differentiableOn.analyticOnNhd isOpen_univ)
    rw [summable_divisorZeroIndex₀_iff fun z => Real.rpow_nonneg (inv_nonneg.2 (norm_nonneg z)) τ]
    have hsum := summable_norm_inv_rpow_of_exp_growth hρ hτ hf hf0 hC
    refine hsum.congr fun a => ?_
    have htoNat : ((MeromorphicOn.divisor f Set.univ a.val).toNat : ℝ) =
        ((MeromorphicOn.divisor f Set.univ a.val : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (hD a.val)
    rw [htoNat, Real.rpow_neg_eq_inv_rpow]

/-- Natural-exponent form of `summable_norm_inv_rpow_divisorZeroIndex₀_of_exp_growth`
([Hadamard1893], Part II, §28, pp. 202–204): for every `n : ℕ` with `ρ < (n : ℝ)`,
`∑ p : DivisorZeroIndex₀ f Set.univ, ‖p.val‖⁻¹ ^ n` converges. -/
theorem summable_norm_inv_pow_divisorZeroIndex₀_of_exp_growth
    {f : ℂ → ℂ} {ρ C : ℝ} {n : ℕ} (hρ : 0 ≤ ρ) (hn : ρ < (n : ℝ))
    (hf : Differentiable ℂ f) (hC : ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ)) :
    Summable (fun p : DivisorZeroIndex₀ f Set.univ => ‖p.val‖⁻¹ ^ n) :=
  (summable_norm_inv_rpow_divisorZeroIndex₀_of_exp_growth hρ hn hf hC).congr fun p =>
    Real.rpow_natCast ‖p.val‖⁻¹ n

private example :
    Summable (fun p : DivisorZeroIndex₀ (fun w : ℂ => w * (w - 1)) Set.univ => ‖p.val‖⁻¹ ^ 2) ∧
    Summable (fun p : DivisorZeroIndex₀ (0 : ℂ → ℂ) Set.univ => ‖p.val‖⁻¹ ^ 2) := by
  refine ⟨summable_norm_inv_pow_divisorZeroIndex₀_of_exp_growth (ρ := 1) (C := 2)
    (by norm_num) (by norm_num) (differentiable_id.mul (differentiable_id.sub_const 1))
    fun z => ?_,
    summable_norm_inv_pow_divisorZeroIndex₀_of_exp_growth (ρ := 1) (C := 0)
      (by norm_num) (by norm_num) (differentiable_const 0) fun _ => by simp⟩
  have hz0 : ‖z‖ ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
  have hz1 : ‖z - 1‖ ≤ 1 + ‖z‖ := (norm_sub_le z 1).trans_eq (by rw [norm_one, add_comm])
  have hmul : ‖z * (z - 1)‖ ≤ (1 + ‖z‖) ^ 2 := by
    rw [norm_mul, sq]
    exact mul_le_mul hz0 hz1 (norm_nonneg _) (by positivity)
  have hexp : 1 + ‖z‖ ≤ Real.exp (1 + ‖z‖) := by linarith [Real.add_one_le_exp (1 + ‖z‖)]
  calc ‖z * (z - 1)‖ ≤ (1 + ‖z‖) ^ 2 := hmul
    _ ≤ (Real.exp (1 + ‖z‖)) ^ 2 := pow_le_pow_left₀ (by positivity) hexp 2
    _ = Real.exp (2 * (1 + ‖z‖) ^ (1 : ℝ)) := by
        rw [← Real.exp_natCast_mul]
        simp

end Cslib.ForMathlib.Complex
