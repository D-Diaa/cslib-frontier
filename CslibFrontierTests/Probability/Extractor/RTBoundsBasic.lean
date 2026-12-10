/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.BooleanAnalysis.KhintchineKahane
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.Extractor.RTBounds.Basic
import CslibFrontier.Probability.Product.Estimator
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for Layer-1 RT lower-bound helpers

Concrete sanity and boundary witnesses exercising the shared probability helpers
(`Cslib.Probability.PMF.sum_pi_mul_sum_sq_of_mean_zero`,
`Cslib.Probability.PMF.kl_change_of_measure_lower`,
`Cslib.BitString.sum_sq_le_two_mul_expect_abs_sum_mul_signVal_sq`) and all public lemmas in
`Cslib.Probability.RTBounds`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Probability.Extractor.RTBoundsBasic

open Cslib.BitString Cslib.Probability Cslib.Probability.PMF Cslib.Probability.RTBounds
open scoped BigOperators

/-- `choose_div_choose_le_exp` holds at the `t = 0` boundary even with `M = 0`, as well as for
positive `t`. -/
example :
    (Nat.choose 0 0 : ℝ) / (Nat.choose (0 - 0) 0 : ℝ) ≤
      Real.exp (16 * (0 : ℕ) * (0 : ℕ) / (0 : ℕ)) ∧
    (4 : ℝ) / 3 ≤ Real.exp 4 := by
  have h1 := choose_div_choose_le_exp (M := 4) (D := 1) (t := 1) (by norm_num) (by norm_num)
  norm_num at h1
  exact ⟨choose_div_choose_le_exp (M := 0) (D := 0) (t := 0) (by norm_num) (by norm_num), h1⟩

/-- Concrete `c = 1 / 3` change-of-measure lower bound via `kl_change_of_measure_lower`. -/
example :
    let q : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
    let p : unitInterval := ⟨1 / 6, by norm_num, by norm_num⟩
    Real.exp (-((∑ a : Bool, (PMF.coin q a).toReal *
      Real.log ((PMF.coin q a).toReal / (PMF.coin p a).toReal)) + Real.log 2) / (1 / 3)) ≤
      (PMF.coin p true).toReal := by
  intro q p
  have hsupp : (PMF.coin q).support ⊆ (PMF.coin p).support := fun b _ => by
    rw [PMF.mem_support_iff]
    cases b
    · simp [PMF.coin_apply, p]
      norm_num
    · simp [PMF.coin_apply, p]
  have hQE : (1 / 3 : ℝ) ≤ ∑ a ∈ ({true} : Finset Bool), (PMF.coin q a).toReal := by
    simp [PMF.coin_apply_toReal, q]
  simpa using kl_change_of_measure_lower (PMF.coin q) (PMF.coin p) hsupp {true}
    (c := 1 / 3) (by norm_num) hQE

/-- Concrete evaluation of product-Bernoulli mean, variance, KL, symmetrized Khintchine,
heavy/light square root, zero-mean second moment, and scalar Khintchine–Kahane. -/
example :
    let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    (∑ x : Fin 2 → Bool, ((PMF.pi fun _ : Fin 2 => PMF.coin q) x).toReal *
      (∑ i : Fin 2, bitVal ℝ (x i)) = 1) ∧
    (∑ x : Fin 2 → Bool, ((PMF.pi fun _ : Fin 2 => PMF.coin q) x).toReal *
      (∑ i : Fin 2, (bitVal ℝ (x i) - 1 / 2)) ^ 2 = 1 / 2) ∧
    (∑ x : Fin 2 → Bool, ((PMF.pi fun _ : Fin 2 => PMF.coin q) x).toReal *
      (∑ i : Fin 2, (bitVal ℝ (x i) - 1 / 2)) ^ 2 =
      ∑ i : Fin 2, ∑ b : Bool, (PMF.coin q b).toReal * (bitVal ℝ b - 1 / 2) ^ 2) ∧
    (5 : ℝ) ≤
      2 * (𝔼 x : Fin 2 → Bool, |∑ i : Fin 2, (![1, 2] : Fin 2 → ℝ) i * signVal (x i)|) ^ 2 := by
  intro q
  have hmean : ∑ x : Fin 2 → Bool, ((PMF.pi fun _ : Fin 2 => PMF.coin q) x).toReal *
      (∑ i : Fin 2, bitVal ℝ (x i)) = 1 := by
    simpa [q] using sum_pi_coin_bitVal_mean q (fun _ : Fin 2 => (1 : ℝ))
  have hvar : ∑ x : Fin 2 → Bool, ((PMF.pi fun _ : Fin 2 => PMF.coin q) x).toReal *
      (∑ i : Fin 2, (bitVal ℝ (x i) - 1 / 2)) ^ 2 = 1 / 2 := by
    simpa [q] using (sum_pi_coin_bitVal_var q (fun _ : Fin 2 => (1 : ℝ))).trans (by norm_num [q])
  have hf (i : Fin 2) : ∑ b : Bool, (PMF.coin q b).toReal * (bitVal ℝ b - 1 / 2) = 0 := by
    rw [Fintype.sum_bool]
    simp [PMF.coin_apply_toReal, q]
    ring
  have hprod : ∑ x : Fin 2 → Bool, ((PMF.pi fun _ : Fin 2 => PMF.coin q) x).toReal *
      (∑ i : Fin 2, (bitVal ℝ (x i) - 1 / 2)) ^ 2 =
      ∑ i : Fin 2, ∑ b : Bool, (PMF.coin q b).toReal * (bitVal ℝ b - 1 / 2) ^ 2 :=
    sum_pi_mul_sum_sq_of_mean_zero (fun _ : Fin 2 => PMF.coin q)
      (fun _ b => bitVal ℝ b - 1 / 2) hf
  have hkk : (5 : ℝ) ≤
      2 * (𝔼 x : Fin 2 → Bool, |∑ i : Fin 2, (![1, 2] : Fin 2 → ℝ) i * signVal (x i)|) ^ 2 := by
    refine le_trans ?_ (sum_sq_le_two_mul_expect_abs_sum_mul_signVal_sq (![1, 2] : Fin 2 → ℝ))
    norm_num [Fin.sum_univ_two]
  exact ⟨hmean, hvar, hprod, hkk⟩

/-- Non-trivial checks for `kl_pi_coin_uniform`, `symmetrize_bernoulli_khintchine`, and
`heavy_light_sqrt_lower` on `Fin 2 → Bool`. -/
example :
    let q : Fin 2 → unitInterval := fun i =>
      ⟨if i ∈ ({0} : Finset (Fin 2)) then 1 / 2 - (1 / 4 : ℝ) else 1 / 2, by
        split_ifs
        · exact ⟨by norm_num, by norm_num⟩
        · exact ⟨by norm_num, by norm_num⟩⟩
    (∑ r : Fin 2 → Bool, ((PMF.pi fun i => PMF.coin (q i)) r).toReal *
        Real.log (((PMF.pi fun i => PMF.coin (q i)) r).toReal /
          ((PMF.uniformOfFintype (Fin 2 → Bool)) r).toReal) ≤ 1 / 4) ∧
    (∃ r : unitInterval,
      let r2 : unitInterval := ⟨2 * (r : ℝ) * (1 - (r : ℝ)), by
        have h0 := r.property.1
        have h1 := r.property.2
        exact ⟨by nlinarith, by nlinarith⟩⟩
      (1 / (2 * Real.sqrt 2)) *
          ∑ z : Fin 2 → Bool, ((PMF.pi fun _ : Fin 2 => PMF.coin r2) z).toReal *
            Real.sqrt (∑ i, (2 : ℝ) ^ 2 * bitVal ℝ (z i)) ≤
        ∑ x : Fin 2 → Bool, ((PMF.pi fun _ : Fin 2 => PMF.coin r) x).toReal *
          |∑ i : Fin 2, (2 : ℝ) * bitVal ℝ (x i)| ∧
      (1 / 4 : ℝ) * min (∑ _ : Fin 2, (r : ℝ) * (2 : ℝ)) (Real.sqrt (∑ _ : Fin 2, (r : ℝ) * 2)) ≤
        ∑ z : Fin 2 → Bool, ((PMF.pi fun _ : Fin 2 => PMF.coin r) z).toReal *
          Real.sqrt (∑ i : Fin 2, (2 : ℝ) ^ 2 * bitVal ℝ (z i))) := by
  intro q
  have hkl : ∑ r : Fin 2 → Bool, ((PMF.pi fun i => PMF.coin (q i)) r).toReal *
        Real.log (((PMF.pi fun i => PMF.coin (q i)) r).toReal /
          ((PMF.uniformOfFintype (Fin 2 → Bool)) r).toReal) ≤ 1 / 4 :=
    le_trans (kl_pi_coin_uniform ({0} : Finset (Fin 2)) (δ := (1 / 4 : ℝ))
      (by norm_num) (by norm_num)) (by norm_num [Finset.card_singleton])
  let r : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  exact ⟨hkl, r, symmetrize_bernoulli_khintchine r (fun _ => 2),
    heavy_light_sqrt_lower r (fun _ => 2)⟩

end CslibFrontierTests.Probability.Extractor.RTBoundsBasic
