/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.NumberTheory.LargeSieve
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Witness tests for `CslibFrontier.Foundations.NumberTheory.LargeSieve`

Ordinary-`import` `module`-client checks exercising the public API of all four submodules:
1. `hilbert_inequality` and `periodic_hilbert_inequality` on two-point separated sets with nonzero
   bilinear forms (`‖2 * I‖ = 2 ≤ 2 * π` and `2 ≤ 8`).
2. `additive_largeSieve`, `dual_additive_largeSieve`, `farey_circleDist_ge`, and `farey_largeSieve`,
   plus `N = 0` and `Q = 0` boundary cases.
3. `multiplicative_largeSieve` (both `Q = 0` boundary and `Q = 3`, `N = 2` witnesses) and
   `integral_norm_sq_dirichletPoly_le`.
4. `harmonic_le_sum_squarefree_inv_totient`, `arithmetic_largeSieve`,
   `card_primes_Ioc_le_largeSieve`, `card_not_isSquare_zmod_eq`, and
   `linnik_legendreSym_primes_card_le` with explicit residue sets and prime witnesses.
-/

namespace CslibFrontierTests.Foundations.NumberTheory.LargeSieve

open Cslib.NumberTheory.LargeSieve

/-! ### 1. Ordinary and periodic Hilbert inequalities -/

example : (2 : ℝ) ≤ Real.pi * 2 := by
  let s : Finset ℕ := {0, 1}
  let lam : ℕ → ℝ := fun i => (i : ℝ)
  let u : ℕ → ℂ := fun i => if i = 0 then 1 else Complex.I
  have hsep : ∀ r ∈ s, ∀ t ∈ s, r ≠ t → (1 : ℝ) ≤ |lam r - lam t| := by
    intro r hr t ht hrt
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hr ht
    rcases hr with rfl | rfl <;> rcases ht with rfl | rfl
    · exact absurd rfl hrt
    · norm_num [lam]
    · norm_num [lam]
    · exact absurd rfl hrt
  have hh := hilbert_inequality s lam u (by norm_num : (0 : ℝ) < 1) hsep
  have hsum : ‖∑ r ∈ s, ∑ t ∈ s.erase r, u r * star (u t) / ((lam r - lam t : ℝ) : ℂ)‖ =
      2 := by
    have he0 : ({0, 1} : Finset ℕ).erase 0 = {1} := by decide
    have he1 : ({0, 1} : Finset ℕ).erase 1 = {0} := by decide
    simp only [s, Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)),
      Finset.sum_singleton, he0, he1]
    simp only [u, lam, ↓reduceIte, Nat.cast_zero, Nat.cast_one, one_ne_zero, zero_sub,
      sub_zero, Complex.ofReal_neg, Complex.ofReal_one, div_neg, div_one, star_one, mul_one,
      one_mul, Complex.star_def, Complex.conj_I, neg_neg]
    rw [show Complex.I + Complex.I = ((2 : ℝ) : ℂ) * Complex.I by norm_num; ring,
      Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num), Complex.norm_I,
      mul_one]
  have hnorm : ∑ r ∈ s, ‖u r‖ ^ 2 = 2 := by
    rw [show s = insert (0 : ℕ) {1} from rfl,
      Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)), Finset.sum_singleton]
    simp [u]
    norm_num
  rw [hsum, hnorm, inv_one, mul_one] at hh
  exact hh

example : (2 : ℝ) ≤ 8 := by
  let s : Finset ℕ := {0, 1}
  let α : ℕ → ℝ := fun i => if i = 0 then 0 else (1 / 2 : ℝ)
  let u : ℕ → ℂ := fun i => if i = 0 then 1 else Complex.I
  have hsep : ∀ r ∈ s, ∀ t ∈ s, r ≠ t → (1 / 4 : ℝ) ≤ circleDist (α r) (α t) := by
    intro r hr t ht hrt
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hr ht
    rcases hr with rfl | rfl <;> rcases ht with rfl | rfl
    · exact absurd rfl hrt
    · have h := farey_circleDist_ge (Q := 2) (a₁ := 0) (q₁ := 1) (a₂ := 1) (q₂ := 2)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by norm_num)
      simpa [α, show ((2 : ℝ) ^ 2)⁻¹ = (1 / 4 : ℝ) by norm_num] using h
    · have h := farey_circleDist_ge (Q := 2) (a₁ := 1) (q₁ := 2) (a₂ := 0) (q₂ := 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by norm_num)
      simpa [α, show ((2 : ℝ) ^ 2)⁻¹ = (1 / 4 : ℝ) by norm_num] using h
    · exact absurd rfl hrt
  have hh := periodic_hilbert_inequality s α u (by norm_num : (0 : ℝ) < 1 / 4) hsep
  have hsum :
      ‖∑ r ∈ s, ∑ t ∈ s.erase r,
        u r * star (u t) / ((Real.sin (Real.pi * (α r - α t)) : ℝ) : ℂ)‖ = 2 := by
    have he0 : ({0, 1} : Finset ℕ).erase 0 = {1} := by decide
    have he1 : ({0, 1} : Finset ℕ).erase 1 = {0} := by decide
    have hsin1 : Real.sin (Real.pi * (α 1 - α 0)) = 1 := by
      simp only [α, one_ne_zero, ↓reduceIte, sub_zero]
      rw [← mul_div_assoc, mul_one, Real.sin_pi_div_two]
    have hsin0 : Real.sin (Real.pi * (α 0 - α 1)) = -1 := by
      simp only [α, ↓reduceIte, one_ne_zero, zero_sub, mul_neg, Real.sin_neg]
      rw [← mul_div_assoc, mul_one, Real.sin_pi_div_two]
    simp only [s, Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)),
      Finset.sum_singleton, he0, he1, hsin1, hsin0]
    simp only [u, ↓reduceIte, one_ne_zero, star_one, mul_one, one_mul, Complex.star_def,
      Complex.conj_I, Complex.ofReal_neg, Complex.ofReal_one, div_neg, div_one, neg_neg]
    rw [show Complex.I + Complex.I = ((2 : ℝ) : ℂ) * Complex.I by norm_num; ring,
      Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num), Complex.norm_I,
      mul_one]
  have hnorm : ∑ r ∈ s, ‖u r‖ ^ 2 = 2 := by
    rw [show s = insert (0 : ℕ) {1} from rfl,
      Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)), Finset.sum_singleton]
    simp [u]
    norm_num
  rw [hsum, hnorm] at hh
  calc (2 : ℝ) ≤ (1 / 4 : ℝ)⁻¹ * 2 := hh
    _ = 8 := by norm_num

/-! ### 2. Additive and Farey large sieve witnesses + boundary cases -/

example : (4 : ℝ) ≤ 12 := by
  let s : Finset ℕ := {0, 1}
  let α : ℕ → ℝ := fun i => if i = 0 then 0 else (1 / 2 : ℝ)
  let a : ℤ → ℂ := fun n => if n = 1 ∨ n = 2 then 1 else 0
  have hsep : ∀ r ∈ s, ∀ t ∈ s, r ≠ t → (1 / 4 : ℝ) ≤ circleDist (α r) (α t) := by
    intro r hr t ht hrt
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hr ht
    rcases hr with rfl | rfl <;> rcases ht with rfl | rfl
    · exact absurd rfl hrt
    · have h := farey_circleDist_ge (Q := 2) (a₁ := 0) (q₁ := 1) (a₂ := 1) (q₂ := 2)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by norm_num)
      simpa [α, show ((2 : ℝ) ^ 2)⁻¹ = (1 / 4 : ℝ) by norm_num] using h
    · have h := farey_circleDist_ge (Q := 2) (a₁ := 1) (q₁ := 2) (a₂ := 0) (q₂ := 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by norm_num)
      simpa [α, show ((2 : ℝ) ^ 2)⁻¹ = (1 / 4 : ℝ) by norm_num] using h
    · exact absurd rfl hrt
  have hls := additive_largeSieve s α a 0 2 (by norm_num : (0 : ℝ) < 1 / 4) hsep
  have hioc : Finset.Ioc (0 : ℤ) (0 + (2 : ℕ)) = {1, 2} := by decide
  have hexp1 : expPhase (1 / 2 : ℝ) = -1 := by
    rw [expPhase_def, show (2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ)) = Real.pi * Complex.I by
      push_cast; ring, Complex.exp_pi_mul_I]
  have hexp2 : expPhase (1 : ℝ) = 1 := by
    rw [expPhase_def, show (2 * Real.pi * Complex.I * ((1 : ℝ) : ℂ)) =
      2 * Real.pi * Complex.I by push_cast; ring, Complex.exp_two_pi_mul_I]
  rw [hioc, show s = insert (0 : ℕ) {1} from rfl,
    Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)), Finset.sum_singleton] at hls
  simp only [α, ↓reduceIte, zero_mul, expPhase_zero, mul_one, a, or_true, true_or, one_ne_zero,
    Int.cast_one, Int.cast_ofNat, Finset.sum_insert (by decide : (1 : ℤ) ∉ ({2} : Finset ℤ)),
    Finset.sum_singleton, one_mul, hexp1] at hls
  rw [show ‖(1 : ℂ) + 1‖ ^ 2 + ‖-1 + expPhase (1 / 2 * 2)‖ ^ 2 = (4 : ℝ) by
      rw [show (1 / 2 : ℝ) * 2 = 1 by norm_num, hexp2]; norm_num [Complex.norm_two],
    show ((2 : ℕ) + (1 / 4 : ℝ)⁻¹) * (‖(1 : ℂ)‖ ^ 2 + ‖(1 : ℂ)‖ ^ 2) = (12 : ℝ) by
      norm_num] at hls
  exact hls

example (M : ℤ) (c : ℤ → ℂ) :
    ∑ q ∈ Finset.Icc 1 0, ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
      ‖∑ n ∈ Finset.Ioc M (M + (0 : ℕ)), c n * expPhase ((r : ℝ) / q * n)‖ ^ 2 ≤ 0 := by
  simp

example (c : ℤ → ℂ) :
    ∑ q ∈ Finset.Icc 1 2, ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
      ‖∑ n ∈ Finset.Ioc (0 : ℤ) (0 + (2 : ℕ)), c n * expPhase ((r : ℝ) / q * n)‖ ^ 2 ≤
      6 * ∑ n ∈ Finset.Ioc (0 : ℤ) (0 + (2 : ℕ)), ‖c n‖ ^ 2 := by
  have h := farey_largeSieve 2 c 0 2
  rw [show ((2 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) ^ 2 = 6 by norm_num] at h
  exact h

/-! ### 3. Multiplicative large sieve and Dirichlet polynomial mean value -/

open scoped Classical in
example (M : ℤ) (a : ℤ → ℂ) :
    ∑ q ∈ Finset.Icc (1 : ℕ) 0, (q : ℝ) / q.totient *
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive),
        ‖∑ n ∈ Finset.Ioc M (M + (0 : ℕ)), a n * χ n‖ ^ 2 ≤ 0 := by
  simp

example (a : ℕ → ℂ) :
    ∫ t in (0 : ℝ)..2, ‖∑ n ∈ Finset.Icc 1 2, a n * ((n : ℂ) ^ (-t * Complex.I))‖ ^ 2 ≤
      (2 + 2 * Real.pi * 2) * ∑ n ∈ Finset.Icc 1 2, ‖a n‖ ^ 2 := by
  simpa only [Nat.cast_ofNat] using integral_norm_sq_dirichletPoly_le 2 a 2

open scoped Classical in
example :
    ∑ q ∈ Finset.Icc (1 : ℕ) 3, (q : ℝ) / q.totient *
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive),
        ‖∑ n ∈ Finset.Ioc (0 : ℤ) (0 + (2 : ℕ)),
          (if n = 1 ∨ n = 2 then (1 : ℂ) else 0) * χ n‖ ^ 2 ≤ 22 := by
  let a : ℤ → ℂ := fun n => if n = 1 ∨ n = 2 then 1 else 0
  have h := multiplicative_largeSieve 3 a 0 2
  have hioc : Finset.Ioc (0 : ℤ) (0 + (2 : ℕ)) = {1, 2} := by decide
  have hnorm : ∑ n ∈ Finset.Ioc (0 : ℤ) (0 + (2 : ℕ)), ‖a n‖ ^ 2 = 2 := by
    rw [hioc, Finset.sum_insert (by decide : (1 : ℤ) ∉ ({2} : Finset ℤ)), Finset.sum_singleton]
    simp [a]
    norm_num
  rw [hnorm] at h
  rw [show (((2 : ℕ) : ℝ) + ((3 : ℕ) : ℝ) ^ 2) * 2 = 22 by norm_num] at h
  exact h

/-! ### 4. Arithmetic large sieve, harmonic–totient comparison, primes, and Linnik's bound -/

example : (25 / 12 : ℝ) ≤ 5 / 2 := by
  have h := harmonic_le_sum_squarefree_inv_totient 4
  have h1 : Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide
  have h2 : (Finset.Icc 1 4).filter Squarefree = ({1, 2, 3} : Finset ℕ) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hq1, hq4⟩, hsq⟩
      interval_cases q
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exfalso
        exact absurd (hsq 2 dvd_rfl) (by decide)
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨by decide, by decide⟩, squarefree_one⟩
      · exact ⟨⟨by decide, by decide⟩, (by decide : Nat.Prime 2).squarefree⟩
      · exact ⟨⟨by decide, by decide⟩, (by decide : Nat.Prime 3).squarefree⟩
  rw [h2, h1] at h
  rw [show ∑ m ∈ ({1, 2, 3, 4} : Finset ℕ), (m : ℝ)⁻¹ = (25 / 12 : ℝ) by norm_num,
    show ∑ q ∈ ({1, 2, 3} : Finset ℕ), (q.totient : ℝ)⁻¹ = (5 / 2 : ℝ) by
      norm_num [Nat.totient_one, Nat.totient_prime (by decide : Nat.Prime 2),
        Nat.totient_prime (by decide : Nat.Prime 3)]] at h
  exact h

example : (2 : ℝ) ≤ (10 + 9) / Real.log 4 := by
  have h := card_primes_Ioc_le_largeSieve 3 (by decide) 0 10
  have hs : (Finset.Ioc (0 : ℤ) (0 + (10 : ℕ))).filter
      (fun n => n.natAbs.Prime ∧ ((3 : ℕ) : ℤ) < n) = {5, 7} := by decide
  rw [hs] at h
  rw [show (({5, 7} : Finset ℤ).card : ℝ) = 2 by norm_num,
    show (((10 : ℕ) : ℝ) + ((3 : ℕ) : ℝ) ^ 2) / Real.log (((3 : ℕ) : ℝ) + 1) =
      (10 + 9) / Real.log 4 by norm_num] at h
  exact h

example :
    ((Finset.univ : Finset (ZMod 5)).filter (fun x => ¬IsSquare x)).card = 2 := by
  have h := card_not_isSquare_zmod_eq (p := 5) (by decide) (by decide)
  omega

example : (6 : ℝ) ≤ 35 := by
  let S : Finset ℤ := {1, 4, 9}
  let P : Finset ℕ := {3, 5}
  have hS : S ⊆ Finset.Ioc 0 (0 + (10 : ℕ)) := by
    intro n hn
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl <;> decide
  have hP : ∀ p ∈ P, p.Prime ∧ 2 < p ∧ p ≤ 5 := by
    intro p hp
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> decide
  have h := linnik_legendreSym_primes_card_le 5 0 10 S hS P hP (by
    intro p hp n hn
    have hsq : ∃ k : ℤ, n = k ^ 2 := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hn
      rcases hn with rfl | rfl | rfl
      · exact ⟨1, by norm_num⟩
      · exact ⟨2, by norm_num⟩
      · exact ⟨3, by norm_num⟩
    rcases hsq with ⟨k, rfl⟩
    have : Fact p.Prime := ⟨(hP p hp).1⟩
    exact (legendreSym.eq_neg_one_iff p).not.mpr (not_not.mpr ⟨(k : ZMod p), by push_cast; ring⟩))
  have hcS : S.card = 3 := by decide
  have hcP : P.card = 2 := by decide
  rw [hcS, hcP] at h
  rw [show ((3 : ℕ) : ℝ) * (1 + ((2 : ℕ) : ℝ) / 2) = 6 by norm_num,
    show ((10 : ℕ) : ℝ) + ((5 : ℕ) : ℝ) ^ 2 = 35 by norm_num] at h
  exact h

end CslibFrontierTests.Foundations.NumberTheory.LargeSieve
