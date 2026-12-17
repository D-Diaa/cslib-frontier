/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.NumberTheory.SelbergSieve.TwinPrimes
import Mathlib.Tactic.NormNum

/-!
# Selberg Sieve, Brun–Titchmarsh, and Twin-Prime Boundary Tests

1. Concrete non-vacuous `SelbergSieve` instance on `Ioc 1 12` sifted by `{2, 3}` (`level = 9`),
   verifying `selbergSum`, `selbergWeights_one`, `abs_selbergWeights_le_one`,
   `mainSum_lambdaSquared_selbergWeights`, and `siftedSum_le_selberg`.
2. Degenerate `N = 0` and minimal `level = 1` boundary witnesses.
3. Concrete prime-in-AP, short-interval, and twin-prime upper-bound witnesses on `(0, 30]`.
4. Signature checks for asymptotic Brun–Titchmarsh and Brun's twin-prime reciprocal convergence.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.NumberTheory.SelbergSieve

open Cslib.NumberTheory.SelbergSieve Finset

private noncomputable def toyNu : ArithmeticFunction ℝ :=
  ⟨fun d => if d = 0 then 0 else (d : ℝ)⁻¹, rfl⟩

private lemma toyNu_mult : toyNu.IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [toyNu], fun {n m} hn hm _ => ?_⟩
  simp only [toyNu, ArithmeticFunction.coe_mk, mul_eq_zero, hn, hm, or_self, ↓reduceIte,
    Nat.cast_mul, mul_inv]

private noncomputable def toySieve : SelbergSieve where
  support := Ioc 1 12
  prodPrimes := ∏ p ∈ ({2, 3} : Finset ℕ), p
  prodPrimes_squarefree := squarefree_prod_primes fun p hp => by
    rcases mem_insert.mp hp with rfl | h
    · exact Nat.prime_two
    · rw [mem_singleton.mp h]; exact Nat.prime_three
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := 12
  nu := toyNu
  nu_mult := toyNu_mult
  nu_pos_of_prime := fun p hp _ => by
    simp only [toyNu, ArithmeticFunction.coe_mk, hp.ne_zero, ↓reduceIte]
    exact inv_pos.mpr (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime := fun p hp _ => by
    simp only [toyNu, ArithmeticFunction.coe_mk, hp.ne_zero, ↓reduceIte]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  level := 9
  one_le_level := by norm_num

example : selbergWeights toySieve 1 = 1 ∧ |selbergWeights toySieve 2| ≤ 1 ∧
    toySieve.mainSum (BoundingSieve.lambdaSquared (selbergWeights toySieve)) =
      (selbergSum toySieve)⁻¹ ∧
    toySieve.siftedSum ≤ toySieve.totalMass / selbergSum toySieve +
      ∑ d ∈ toySieve.prodPrimes.divisors.filter (fun (d : ℕ) => (d : ℝ) ≤ toySieve.level),
        (3 : ℝ) ^ d.primeFactors.card * |toySieve.rem d| := by
  refine ⟨selbergWeights_one toySieve, abs_selbergWeights_le_one toySieve 2,
    mainSum_lambdaSquared_selbergWeights toySieve, siftedSum_le_selberg toySieve⟩

example : 1 ≤ selbergSum toySieve ∧ toySieve.siftedSum = 3 := by
  refine ⟨one_le_selbergSum toySieve, ?_⟩
  dsimp only [BoundingSieve.siftedSum, toySieve]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  norm_cast

example (M : ℕ) {y : ℝ} (hy : 1 < y) :
    (((Ioc M (M + 0)).filter (fun p => p.Prime ∧ p % 4 = 1 % 4)).card : ℝ) ≤
      (2 : ℝ) * (0 : ℕ) / ((4 : ℕ).totient * Real.log y) + y + √y + 1 :=
  card_primes_Ioc_mod_le_of_level (q := 4) (by norm_num) 1 M 0 hy

example : (((Ioc 0 30).filter (fun p => p.Prime ∧ (p + 2).Prime)).card : ℝ) ≤
    (1056 : ℝ) * (30 : ℕ) / (Real.log (30 : ℕ)) ^ 2 :=
  card_twinPrimes_Ioc_le_const_div_log_sq 0 (N := 30) (by decide)

example : (∀ {ε : ℝ}, 0 < ε → ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ {q : ℕ}, 1 ≤ q → ∀ (a M N : ℕ),
      X₀ ≤ (N : ℝ) / q →
        (((Ioc M (M + N)).filter (fun p => p.Prime ∧ p % q = a % q)).card : ℝ) ≤
          (2 + ε) * N / (q.totient * Real.log ((N : ℝ) / q))) ∧
    Summable (fun p : {p : ℕ // p.Prime ∧ (p + 2).Prime} => (p.val : ℝ)⁻¹) :=
  ⟨card_primes_Ioc_mod_le_brunTitchmarsh, summable_inv_twinPrimes⟩

end CslibFrontierTests.Foundations.NumberTheory.SelbergSieve
