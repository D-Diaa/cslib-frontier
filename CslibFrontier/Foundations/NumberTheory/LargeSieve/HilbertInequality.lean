/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hilbert's Inequality (Non-Periodic and Periodic Forms)

This module formalizes Montgomery and Vaughan's finite-set Hilbert inequalities
([MontgomeryVaughan1974]; [MontgomeryVaughan2007]; [IwaniecKowalski2004]):

* For `δ`-separated real points `λ : ι → ℝ` (`|λ r - λ t| ≥ δ > 0` for `r ≠ t`),
  `‖∑ r ∈ s, ∑ t ∈ s.erase r, u r * star (u t) / (λ r - λ t : ℂ)‖`
  is at most `π * δ⁻¹ * ∑ r ∈ s, ‖u r‖ ^ 2`.
* For `δ`-well-spaced points modulo `1` (`circleDist (α r) (α t) ≥ δ > 0` for `r ≠ t`),
  `‖∑ r ∈ s, ∑ t ∈ s.erase r, u r * star (u t) / (Real.sin (π * (α r - α t)) : ℂ)‖`
  is at most `δ⁻¹ * ∑ r ∈ s, ‖u r‖ ^ 2`.

Both inequalities are proved through a single shared Hermitian-eigenvector partial-fraction identity
combined with a `Finset` separation comparison against `∑_{k ≥ 1} k⁻² = π² / 6`.

## Main definitions

* `Cslib.NumberTheory.LargeSieve.circleDist`: the distance on `ℝ / ℤ`,
  `min (Int.fract (x - y)) (1 - Int.fract (x - y))`.

## Main results

* `Cslib.NumberTheory.LargeSieve.hilbert_inequality`: non-periodic Hilbert inequality with
  constant `π * δ⁻¹`.
* `Cslib.NumberTheory.LargeSieve.periodic_hilbert_inequality`: periodic Hilbert inequality with
  constant `δ⁻¹`.

## References

* [H. Iwaniec and E. Kowalski, *Analytic Number Theory*][IwaniecKowalski2004]
* [H. L. Montgomery and R. C. Vaughan, *Hilbert's Inequality*][MontgomeryVaughan1974]
* [H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I*][MontgomeryVaughan2007]
-/

public section

namespace Cslib.NumberTheory.LargeSieve

open scoped BigOperators InnerProductSpace
open Finset Matrix

/-! ### Circle distance on `ℝ / ℤ` -/

/-- Distance modulo `1` between two real numbers:
`min (Int.fract (x - y)) (1 - Int.fract (x - y))`. -/
noncomputable def circleDist (x y : ℝ) : ℝ :=
  min (Int.fract (x - y)) (1 - Int.fract (x - y))

/-- Unfolding lemma for `circleDist`. -/
theorem circleDist_def (x y : ℝ) :
    circleDist x y = min (Int.fract (x - y)) (1 - Int.fract (x - y)) := by
  unfold circleDist
  rfl

/-- `circleDist x y` is nonnegative. -/
theorem circleDist_nonneg (x y : ℝ) : 0 ≤ circleDist x y := by
  rw [circleDist_def]
  exact le_min (Int.fract_nonneg _) (sub_nonneg.mpr (Int.fract_lt_one _).le)

/-- `circleDist x y` is at most `1 / 2`. -/
theorem circleDist_le_half (x y : ℝ) : circleDist x y ≤ 1 / 2 := by
  rw [circleDist_def]
  rcases le_total (Int.fract (x - y)) (1 / 2) with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

/-- `δ ≤ circleDist x y` holds if and only if every integer shift `|x - y - k|` is at least `δ`. -/
theorem le_circleDist_iff (x y δ : ℝ) :
    δ ≤ circleDist x y ↔ ∀ k : ℤ, δ ≤ |x - y - k| := by
  rw [circleDist_def, le_min_iff]
  constructor
  · rintro ⟨h1, h2⟩ k
    have hfrac : Int.fract (x - y) = (x - y) - ⌊x - y⌋ := rfl
    rcases le_or_gt k ⌊x - y⌋ with hk | hk
    · have hk' : (k : ℝ) ≤ ⌊x - y⌋ := by exact_mod_cast hk
      have hpos : Int.fract (x - y) ≤ x - y - k := by linarith
      exact (h1.trans hpos).trans (le_abs_self _)
    · have hk' : (⌊x - y⌋ : ℝ) + 1 ≤ k := by exact_mod_cast hk
      have hneg : 1 - Int.fract (x - y) ≤ (k : ℝ) - (x - y) := by linarith
      calc δ ≤ 1 - Int.fract (x - y) := h2
        _ ≤ (k : ℝ) - (x - y) := hneg
        _ ≤ |(k : ℝ) - (x - y)| := le_abs_self _
        _ = |x - y - k| := abs_sub_comm _ _
  · intro h
    refine ⟨?_, ?_⟩
    · have h0 := h ⌊x - y⌋
      rwa [show x - y - (⌊x - y⌋ : ℝ) = Int.fract (x - y) from rfl,
        abs_of_nonneg (Int.fract_nonneg _)] at h0
    · have h1 := h (⌊x - y⌋ + 1)
      have hlt : x - y - ((⌊x - y⌋ + 1 : ℤ) : ℝ) < 0 := by
        have hf := Int.fract_lt_one (x - y)
        rw [Int.fract] at hf
        push_cast
        linarith
      have habs : |x - y - ((⌊x - y⌋ + 1 : ℤ) : ℝ)| = 1 - Int.fract (x - y) := by
        rw [abs_of_neg hlt, Int.fract]
        push_cast
        ring
      rwa [habs] at h1

private lemma circleDist_le_symm (x y : ℝ) : circleDist x y ≤ circleDist y x := by
  rw [le_circleDist_iff]
  intro k
  have hk := (le_circleDist_iff x y (circleDist x y)).mp le_rfl (-k)
  have heq : |x - y - ((-k : ℤ) : ℝ)| = |y - x - (k : ℝ)| := by
    rw [abs_sub_comm]
    congr 1
    push_cast
    ring
  exact heq ▸ hk

/-- `circleDist` is symmetric. -/
theorem circleDist_comm (x y : ℝ) : circleDist x y = circleDist y x :=
  le_antisymm (circleDist_le_symm x y) (circleDist_le_symm y x)

/-- `circleDist x x = 0`. -/
@[simp] theorem circleDist_self (x : ℝ) : circleDist x x = 0 := by
  rw [circleDist_def, sub_self, Int.fract_zero]
  norm_num

/-! ### Trigonometric and separation summation bounds -/

private lemma sin_pi_mul_sub_ne_zero {x y δ : ℝ} (hδ : 0 < δ) (hxy : δ ≤ circleDist x y) :
    Real.sin (Real.pi * (x - y)) ≠ 0 := by
  intro hsin
  rw [Real.sin_eq_zero_iff] at hsin
  obtain ⟨k, hk⟩ := hsin
  have hxy_eq : x - y = k := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
  have hk_abs := (le_circleDist_iff x y δ).mp hxy k
  rw [hxy_eq, sub_self, abs_zero] at hk_abs
  linarith

private lemma sq_mul_one_add_two_cos_le_three_sin_sq {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ Real.pi / 2) :
    t ^ 2 * (1 + 2 * Real.cos t) ≤ 3 * Real.sin t ^ 2 := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp
  set u : ℝ := t / 2
  have hu_pos : 0 < u := by positivity
  have hu_le : u ≤ Real.pi / 4 := by dsimp only [u]; linarith
  have hu_lt_one : u < 1 := by linarith [Real.pi_lt_four]
  set s : ℝ := Real.sin u
  set s₀ : ℝ := u - u ^ 3 / 6
  have hs_gt : s₀ < s := Real.sin_gt_sub_cube hu_pos
  have hs₀_pos : 0 < s₀ := by
    have hfac : s₀ = u * (1 - u ^ 2 / 6) := by simp only [s₀]; ring
    rw [hfac]
    exact mul_pos hu_pos (by nlinarith)
  have hs_nn : 0 ≤ s := hs₀_pos.le.trans hs_gt.le
  have hs_le : s ≤ √2 / 2 := by
    have hpi4 : Real.pi / 4 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
    simpa [s, Real.sin_pi_div_four] using
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hpi4 hu_le
  have hs_sq_le : s ^ 2 ≤ 1 / 2 := by
    have h := pow_le_pow_left₀ hs_nn hs_le 2
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hs₀_sq_le : s₀ ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hs₀_pos.le hs_gt.le 2
  have hmono : s₀ ^ 2 * (3 + 4 * u ^ 2) - 3 * s₀ ^ 4 ≤ s ^ 2 * (3 + 4 * u ^ 2) - 3 * s ^ 4 := by
    have hfac : (s ^ 2 * (3 + 4 * u ^ 2) - 3 * s ^ 4) -
        (s₀ ^ 2 * (3 + 4 * u ^ 2) - 3 * s₀ ^ 4) =
        (s ^ 2 - s₀ ^ 2) * (3 + 4 * u ^ 2 - 3 * (s ^ 2 + s₀ ^ 2)) := by ring
    nlinarith
  have hpoly : 3 * u ^ 2 ≤ s₀ ^ 2 * (3 + 4 * u ^ 2) - 3 * s₀ ^ 4 := by
    have hdiff : s₀ ^ 2 * (3 + 4 * u ^ 2) - 3 * s₀ ^ 4 - 3 * u ^ 2 =
        u ^ 6 * (3 / 4 - 7 / 18 * u ^ 2 + 1 / 18 * u ^ 4 - 1 / 432 * u ^ 6) := by
      simp only [s₀]
      ring
    have hpos1 : 0 ≤ 3 / 4 - 7 / 18 * u ^ 2 := by nlinarith
    have hpos2 : 0 ≤ 1 / 18 * u ^ 4 - 1 / 432 * u ^ 6 := by
      have : 1 / 18 * u ^ 4 - 1 / 432 * u ^ 6 = u ^ 4 * (1 / 18 - 1 / 432 * u ^ 2) := by ring
      rw [this]
      exact mul_nonneg (by positivity) (by nlinarith)
    nlinarith [show (0 : ℝ) ≤ u ^ 6 by positivity]
  have htrig : 3 * Real.sin t ^ 2 - t ^ 2 * (1 + 2 * Real.cos t) =
      4 * (s ^ 2 * (3 + 4 * u ^ 2) - 3 * s ^ 4 - 3 * u ^ 2) := by
    have ht2 : t = 2 * u := by ring
    rw [ht2, Real.sin_two_mul, Real.cos_two_mul]
    have hcs := Real.cos_sq' u
    rw [mul_pow, mul_pow, hcs]
    ring
  linarith

private lemma sum_le_sum_nat_mul_of_separated {ι : Type*} (A : Finset ι) (g : ι → ℝ)
    (f : ℝ → ℝ) {δ : ℝ} (hδ : 0 < δ) (hg_lb : ∀ r ∈ A, δ ≤ g r)
    (hg_sep : ∀ r₁ ∈ A, ∀ r₂ ∈ A, r₁ ≠ r₂ → δ ≤ |g r₁ - g r₂|)
    (hf_anti : ∀ ⦃x y⦄, δ ≤ x → x ≤ y → f y ≤ f x) :
    ∑ r ∈ A, f (g r) ≤ ∑ j ∈ Finset.range A.card, f (((j : ℝ) + 1) * δ) := by
  classical
  induction hcard : A.card generalizing A g f with
  | zero =>
    rw [Finset.card_eq_zero.mp hcard]
    simp
  | succ m ih =>
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨r₀, hr₀, hr₀_min⟩ := A.exists_min_image g hAne
    let A' := A.erase r₀
    have hA'_card : A'.card = m := by
      rw [Finset.card_erase_of_mem hr₀, hcard]
      omega
    have hih := ih A' (fun r => g r - δ) (fun x => f (x + δ))
      (fun r hr => by
        have hrA := (Finset.mem_erase.mp hr).2
        have hne := (Finset.mem_erase.mp hr).1
        have hle : g r₀ ≤ g r := hr₀_min r hrA
        have hsep := hg_sep r hrA r₀ hr₀ hne
        rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hsep
        linarith [hg_lb r₀ hr₀])
      (fun r₁ hr₁ r₂ hr₂ hne => by
        simpa [sub_sub_sub_cancel_right] using
          hg_sep r₁ (Finset.mem_erase.mp hr₁).2 r₂ (Finset.mem_erase.mp hr₂).2 hne)
      (fun x y hx hxy => hf_anti (by linarith) (by linarith)) hA'_card
    have hr₀_term : f (g r₀) ≤ f (1 * δ) := by
      rw [one_mul]
      exact hf_anti le_rfl (hg_lb r₀ hr₀)
    have hsplit : ∑ r ∈ A, f (g r) = f (g r₀) + ∑ r ∈ A', f (g r) := by
      rw [← Finset.add_sum_erase A (fun r => f (g r)) hr₀]
    rw [hsplit, Finset.sum_range_succ']
    have hshift : ∑ j ∈ Finset.range m, f (((j : ℝ) + 1) * δ + δ) =
        ∑ j ∈ Finset.range m, f (((((j + 1 : ℕ) : ℝ) + 1) * δ)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring_nf
    have hih' : ∑ r ∈ A', f (g r) ≤
        ∑ j ∈ Finset.range m, f (((((j + 1 : ℕ) : ℝ) + 1) * δ)) := by
      simpa [sub_add_cancel, hshift] using hih
    have h0 : f (1 * δ) = f (((0 : ℕ) : ℝ) * δ + δ) := by ring_nf
    have h0' : f (((0 : ℕ) : ℝ) * δ + δ) = f ((((0 : ℕ) : ℝ) + 1) * δ) := by ring_nf
    rw [add_comm]
    refine add_le_add hih' ?_
    simpa [h0, h0'] using hr₀_term

private lemma sum_inv_sq_nat_le_pi_sq_div_six (m : ℕ) :
    ∑ j ∈ Finset.range m, (((j : ℝ) + 1) ^ 2)⁻¹ ≤ Real.pi ^ 2 / 6 := by
  have hsum := hasSum_zeta_two
  have hle : ∑ j ∈ Finset.range m, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 ≤
      ∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ 2 := by
    have hinj : ∀ a ∈ Finset.range m, ∀ b ∈ Finset.range m, a + 1 = b + 1 → a = b := by
      intro a _ b _ h; omega
    rw [← Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) hinj]
    exact hsum.summable.sum_le_tsum _ (fun k _ => by positivity)
  rw [hsum.tsum_eq] at hle
  refine (le_of_eq ?_).trans hle
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  rw [one_div]

private lemma sum_inv_sq_le_pi_sq_div_six_of_separated {ι : Type*} (A : Finset ι) (g : ι → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hg_lb : ∀ r ∈ A, δ ≤ g r)
    (hg_sep : ∀ r₁ ∈ A, ∀ r₂ ∈ A, r₁ ≠ r₂ → δ ≤ |g r₁ - g r₂|) :
    ∑ r ∈ A, (g r ^ 2)⁻¹ ≤ Real.pi ^ 2 / (6 * δ ^ 2) := by
  have h1 := sum_le_sum_nat_mul_of_separated A g (fun x => (x ^ 2)⁻¹) hδ hg_lb hg_sep
    (fun x y hx hxy => inv_anti₀ (pow_pos (hδ.trans_le hx) 2)
      (pow_le_pow_left₀ (hδ.le.trans hx) hxy 2))
  have h2 : ∑ j ∈ Finset.range A.card, ((((j : ℝ) + 1) * δ) ^ 2)⁻¹ =
      (δ ^ 2)⁻¹ * ∑ j ∈ Finset.range A.card, (((j : ℝ) + 1) ^ 2)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, mul_inv, mul_comm]
  calc ∑ r ∈ A, (g r ^ 2)⁻¹
      ≤ (δ ^ 2)⁻¹ * ∑ j ∈ Finset.range A.card, (((j : ℝ) + 1) ^ 2)⁻¹ := h2 ▸ h1
    _ ≤ (δ ^ 2)⁻¹ * (Real.pi ^ 2 / 6) :=
        mul_le_mul_of_nonneg_left (sum_inv_sq_nat_le_pi_sq_div_six A.card) (by positivity)
    _ = Real.pi ^ 2 / (6 * δ ^ 2) := by ring

private lemma sum_inv_sq_le_of_separated {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (lam : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r ∈ s, ∀ t ∈ s, r ≠ t → δ ≤ |lam r - lam t|) {t : ι} (ht : t ∈ s) :
    ∑ r ∈ s.erase t, ((lam r - lam t) ^ 2)⁻¹ ≤ Real.pi ^ 2 / (3 * δ ^ 2) := by
  let s₁ := (s.erase t).filter (fun r => lam t < lam r)
  let s₂ := (s.erase t).filter (fun r => lam r < lam t)
  have hpart : s.erase t = s₁ ∪ s₂ := by
    ext r
    simp only [s₁, s₂, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hne, hrs⟩
      have hne_lam : lam r ≠ lam t := fun heq => by
        have := hsep r hrs t ht hne
        rw [heq, sub_self, abs_zero] at this
        linarith
      rcases lt_or_gt_of_ne hne_lam with hlt | hgt
      · exact Or.inr ⟨⟨hne, hrs⟩, hlt⟩
      · exact Or.inl ⟨⟨hne, hrs⟩, hgt⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun r h1 h2 => by
    linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
  have hs1 : ∑ r ∈ s₁, ((lam r - lam t) ^ 2)⁻¹ ≤ Real.pi ^ 2 / (6 * δ ^ 2) :=
    sum_inv_sq_le_pi_sq_div_six_of_separated s₁ (fun r => lam r - lam t) hδ
      (fun r hr => by
        have h := Finset.mem_erase.mp (Finset.mem_filter.mp hr).1
        rw [← abs_of_pos (sub_pos.mpr (Finset.mem_filter.mp hr).2)]
        exact hsep r h.2 t ht h.1)
      (fun r₁ hr₁ r₂ hr₂ hne => by
        have h1 := (Finset.mem_erase.mp (Finset.mem_filter.mp hr₁).1).2
        have h2 := (Finset.mem_erase.mp (Finset.mem_filter.mp hr₂).1).2
        simpa [sub_sub_sub_cancel_right] using hsep r₁ h1 r₂ h2 hne)
  have hs2 : ∑ r ∈ s₂, ((lam r - lam t) ^ 2)⁻¹ ≤ Real.pi ^ 2 / (6 * δ ^ 2) := by
    have heq : ∑ r ∈ s₂, ((lam r - lam t) ^ 2)⁻¹ = ∑ r ∈ s₂, ((lam t - lam r) ^ 2)⁻¹ :=
      Finset.sum_congr rfl fun r _ => by rw [show (lam r - lam t) ^ 2 = (lam t - lam r) ^ 2 by ring]
    rw [heq]
    refine sum_inv_sq_le_pi_sq_div_six_of_separated s₂ (fun r => lam t - lam r) hδ
      (fun r hr => by
        have h := Finset.mem_erase.mp (Finset.mem_filter.mp hr).1
        rw [← abs_of_pos (sub_pos.mpr (Finset.mem_filter.mp hr).2), abs_sub_comm]
        exact hsep r h.2 t ht h.1)
      (fun r₁ hr₁ r₂ hr₂ hne => by
        have h1 := (Finset.mem_erase.mp (Finset.mem_filter.mp hr₁).1).2
        have h2 := (Finset.mem_erase.mp (Finset.mem_filter.mp hr₂).1).2
        simpa [abs_sub_comm] using hsep r₁ h1 r₂ h2 hne)
  rw [hpart, Finset.sum_union hdisj]
  calc ∑ r ∈ s₁, ((lam r - lam t) ^ 2)⁻¹ + ∑ r ∈ s₂, ((lam r - lam t) ^ 2)⁻¹
      ≤ Real.pi ^ 2 / (6 * δ ^ 2) + Real.pi ^ 2 / (6 * δ ^ 2) := add_le_add hs1 hs2
    _ = Real.pi ^ 2 / (3 * δ ^ 2) := by ring

private lemma trig_kernel_le_inv_circleDist_sq {x y δ : ℝ} (hδ : 0 < δ)
    (hy_lb : δ ≤ circleDist x y) :
    (1 + 2 * |Real.cos (Real.pi * (x - y))|) / Real.sin (Real.pi * (x - y)) ^ 2 ≤
      3 / (Real.pi ^ 2 * circleDist x y ^ 2) := by
  set z : ℝ := circleDist x y
  have hz_pos : 0 < z := hδ.trans_le hy_lb
  have hz_half : z ≤ 1 / 2 := circleDist_le_half x y
  have hcos_nn : 0 ≤ Real.cos (Real.pi * z) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have htrig_eq : Real.sin (Real.pi * (x - y)) ^ 2 = Real.sin (Real.pi * z) ^ 2 ∧
      |Real.cos (Real.pi * (x - y))| = Real.cos (Real.pi * z) := by
    rcases le_or_gt (Int.fract (x - y)) (1 / 2) with hfr | hfr
    · have hz_fr : z = Int.fract (x - y) := by
        rw [show z = circleDist x y from rfl, circleDist_def, min_eq_left (by linarith)]
      have hdiff : Real.pi * (x - y) = Real.pi * z + (⌊x - y⌋ : ℤ) * Real.pi := by
        rw [hz_fr, Int.fract]
        ring
      rw [hdiff, Real.sin_add_int_mul_pi, Real.cos_add_int_mul_pi, mul_pow, abs_mul, sq,
        ← mul_zpow, neg_one_mul, neg_neg, _root_.one_zpow, one_mul, abs_zpow, abs_neg, abs_one,
        _root_.one_zpow, one_mul, abs_of_nonneg hcos_nn]
      exact ⟨rfl, rfl⟩
    · have hz_fr : z = 1 - Int.fract (x - y) := by
        rw [show z = circleDist x y from rfl, circleDist_def, min_eq_right (by linarith)]
      have hdiff : Real.pi * (x - y) = -(Real.pi * z) + ((⌊x - y⌋ + 1 : ℤ) * Real.pi) := by
        rw [hz_fr, Int.fract]
        push_cast
        ring
      rw [hdiff, Real.sin_add_int_mul_pi, Real.cos_add_int_mul_pi, mul_pow, abs_mul, sq,
        ← mul_zpow, neg_one_mul, neg_neg, _root_.one_zpow, one_mul, abs_zpow, abs_neg, abs_one,
        _root_.one_zpow, one_mul, Real.sin_neg, Real.cos_neg, neg_sq, abs_of_nonneg hcos_nn]
      exact ⟨rfl, rfl⟩
  have hsin_pos : 0 < Real.sin (Real.pi * z) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hkey := sq_mul_one_add_two_cos_le_three_sin_sq (by positivity : 0 ≤ Real.pi * z)
    (by nlinarith [Real.pi_pos])
  rw [htrig_eq.1, htrig_eq.2, div_le_div_iff₀ (pow_pos hsin_pos 2) (by positivity)]
  nlinarith

private lemma sum_trig_kernel_le_of_circleSeparated {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (α : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r ∈ s, ∀ t ∈ s, r ≠ t → δ ≤ circleDist (α r) (α t)) {t : ι} (ht : t ∈ s) :
    ∑ r ∈ s.erase t, (1 + 2 * |Real.cos (Real.pi * (α r - α t))|) /
        Real.sin (Real.pi * (α r - α t)) ^ 2 ≤
      δ⁻¹ ^ 2 := by
  let s₁ := (s.erase t).filter (fun r => Int.fract (α r - α t) ≤ 1 / 2)
  let s₂ := (s.erase t).filter (fun r => 1 / 2 < Int.fract (α r - α t))
  have hpart : s.erase t = s₁ ∪ s₂ := by
    ext r
    simp only [s₁, s₂, Finset.mem_union, Finset.mem_filter, ← and_or_left]
    exact ⟨fun hr => ⟨hr, le_or_gt _ _⟩, fun h => h.1⟩
  have hdisj : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun r h1 h2 => by
    linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
  have hhalf_sum : ∀ (A : Finset ι) (g : ι → ℝ),
      (∀ r ∈ A, r ∈ s.erase t) →
      (∀ r ∈ A, g r = circleDist (α r) (α t)) →
      (∀ r₁ ∈ A, ∀ r₂ ∈ A, r₁ ≠ r₂ → ∃ k : ℤ, g r₁ - g r₂ = (α r₁ - α r₂) - k ∨
        g r₁ - g r₂ = (α r₂ - α r₁) - k) →
      ∑ r ∈ A, (1 + 2 * |Real.cos (Real.pi * (α r - α t))|) /
          Real.sin (Real.pi * (α r - α t)) ^ 2 ≤ (2 * δ ^ 2)⁻¹ := by
    intro A g hA hg hdiff
    have h1 : ∑ r ∈ A, (1 + 2 * |Real.cos (Real.pi * (α r - α t))|) /
          Real.sin (Real.pi * (α r - α t)) ^ 2 ≤ (3 / Real.pi ^ 2) * ∑ r ∈ A, (g r ^ 2)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r hr => ?_
      have hr' := Finset.mem_erase.mp (hA r hr)
      rw [hg r hr, show 3 / Real.pi ^ 2 * (circleDist (α r) (α t) ^ 2)⁻¹ =
        3 / (Real.pi ^ 2 * circleDist (α r) (α t) ^ 2) by ring]
      exact trig_kernel_le_inv_circleDist_sq hδ (hsep r hr'.2 t ht hr'.1)
    have h2 := sum_inv_sq_le_pi_sq_div_six_of_separated A g hδ
      (fun r hr => hg r hr ▸
        hsep r (Finset.mem_erase.mp (hA r hr)).2 t ht (Finset.mem_erase.mp (hA r hr)).1)
      (fun r₁ hr₁ r₂ hr₂ hne => by
        obtain ⟨k, hk | hk⟩ := hdiff r₁ hr₁ r₂ hr₂ hne <;> rw [hk]
        · exact (le_circleDist_iff (α r₁) (α r₂) δ).mp (hsep r₁
            (Finset.mem_erase.mp (hA r₁ hr₁)).2 r₂ (Finset.mem_erase.mp (hA r₂ hr₂)).2 hne) k
        · exact (le_circleDist_iff (α r₂) (α r₁) δ).mp (hsep r₂
            (Finset.mem_erase.mp (hA r₂ hr₂)).2 r₁ (Finset.mem_erase.mp (hA r₁ hr₁)).2
              hne.symm) k)
    calc _ ≤ (3 / Real.pi ^ 2) * ∑ r ∈ A, (g r ^ 2)⁻¹ := h1
      _ ≤ (3 / Real.pi ^ 2) * (Real.pi ^ 2 / (6 * δ ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (2 * δ ^ 2)⁻¹ := by field_simp [Real.pi_ne_zero, hδ.ne']; ring
  have hs1 := hhalf_sum s₁ (fun r => Int.fract (α r - α t))
    (fun r hr => (Finset.mem_filter.mp hr).1)
    (fun r hr => by rw [circleDist_def, min_eq_left (by linarith [(Finset.mem_filter.mp hr).2])])
    (fun r₁ _ r₂ _ _ =>
      ⟨⌊α r₁ - α t⌋ - ⌊α r₂ - α t⌋, Or.inl (by simp only [Int.fract, Int.cast_sub]; ring)⟩)
  have hs2 := hhalf_sum s₂ (fun r => 1 - Int.fract (α r - α t))
    (fun r hr => (Finset.mem_filter.mp hr).1)
    (fun r hr => by rw [circleDist_def, min_eq_right (by linarith [(Finset.mem_filter.mp hr).2])])
    (fun r₁ _ r₂ _ _ =>
      ⟨⌊α r₂ - α t⌋ - ⌊α r₁ - α t⌋, Or.inr (by simp only [Int.fract, Int.cast_sub]; ring)⟩)
  rw [hpart, Finset.sum_union hdisj]
  calc _ ≤ (2 * δ ^ 2)⁻¹ + (2 * δ ^ 2)⁻¹ := add_le_add hs1 hs2
    _ = δ⁻¹ ^ 2 := by field_simp [hδ.ne']; ring

/-! ### Shared Hermitian spectral bound via partial fractions -/

private lemma sum_erase_sum_comm {n α : Type*} [DecidableEq n] [AddCommGroup α]
    (S : Finset n) (g : n → n → α) :
    ∑ x ∈ S, ∑ y ∈ S.erase x, g x y = ∑ y ∈ S, ∑ x ∈ S.erase y, g x y := by
  have h1 : ∀ x ∈ S, ∑ y ∈ S.erase x, g x y = ∑ y ∈ S, g x y - g x x :=
    fun x hx => Finset.sum_erase_eq_sub hx
  have h2 : ∀ y ∈ S, ∑ x ∈ S.erase y, g x y = ∑ x ∈ S, g x y - g y y :=
    fun y hy => Finset.sum_erase_eq_sub hy
  calc ∑ x ∈ S, ∑ y ∈ S.erase x, g x y
      = (∑ x ∈ S, ∑ y ∈ S, g x y) - ∑ x ∈ S, g x x := by
        rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
    _ = (∑ y ∈ S, ∑ x ∈ S, g x y) - ∑ y ∈ S, g y y := by rw [Finset.sum_comm]
    _ = ∑ y ∈ S, ∑ x ∈ S.erase y, g x y := by
        rw [Finset.sum_congr rfl h2, Finset.sum_sub_distrib]

private lemma hermitian_quadForm_le_of_eig_sq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {B : ℝ} (hB : 0 ≤ B)
    (heig : ∀ k : n, (hA.eigenvalues k) ^ 2 ≤ B ^ 2) (v : n → ℂ) :
    ‖star v ⬝ᵥ (A *ᵥ v)‖ ≤ B * ∑ r : n, ‖v r‖ ^ 2 := by
  let x : EuclideanSpace ℂ n := WithLp.toLp 2 v
  let y : EuclideanSpace ℂ n := WithLp.toLp 2 (A *ᵥ v)
  let b := hA.eigenvectorBasis
  have hxy : star v ⬝ᵥ (A *ᵥ v) = ⟪x, y⟫_ℂ := by
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  have hinner_k : ∀ k : n, ⟪b k, y⟫_ℂ = (hA.eigenvalues k : ℂ) * ⟪b k, x⟫_ℂ := by
    intro k
    have hconj : ⟪b k, y⟫_ℂ = star ⟪y, b k⟫_ℂ := (inner_conj_symm (b k) y).symm
    have hmul : ⟪y, b k⟫_ℂ = (hA.eigenvalues k : ℂ) * ⟪x, b k⟫_ℂ := by
      calc ⟪y, b k⟫_ℂ
          = (b k).ofLp ⬝ᵥ star (A *ᵥ v) := by rw [EuclideanSpace.inner_eq_star_dotProduct]
        _ = star v ⬝ᵥ (Aᴴ *ᵥ (b k).ofLp) := by
            simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
              star_sum, star_mul, RCLike.star_def, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ => by ring
        _ = star v ⬝ᵥ (A *ᵥ (b k).ofLp) := by rw [hA.eq]
        _ = (hA.eigenvalues k : ℂ) * (star v ⬝ᵥ (b k).ofLp) := by
            rw [hA.mulVec_eigenvectorBasis k, dotProduct_smul, Complex.real_smul]
        _ = (hA.eigenvalues k : ℂ) * ⟪x, b k⟫_ℂ := by
            rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
    rw [hconj, hmul, star_mul, RCLike.star_def, Complex.conj_ofReal, inner_conj_symm]
    ring
  have hsum : star v ⬝ᵥ (A *ᵥ v) =
      ∑ k : n, (hA.eigenvalues k : ℂ) * (‖⟪b k, x⟫_ℂ‖ ^ 2 : ℝ) := by
    rw [hxy, ← b.sum_inner_mul_inner x y]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hinner_k k]
    have hprod : ⟪x, b k⟫_ℂ * ⟪b k, x⟫_ℂ = (‖⟪b k, x⟫_ℂ‖ ^ 2 : ℝ) := by
      rw [← inner_conj_symm x (b k), RCLike.conj_mul]
      norm_cast
    rw [← mul_assoc, mul_comm ⟪x, b k⟫_ℂ, mul_assoc, hprod]
  have hparseval : ∑ k : n, ‖⟪b k, x⟫_ℂ‖ ^ 2 = ∑ r : n, ‖v r‖ ^ 2 := by
    rw [b.sum_sq_norm_inner_right x, EuclideanSpace.norm_sq_eq]
  rw [hsum]
  calc ‖∑ k : n, (hA.eigenvalues k : ℂ) * (‖⟪b k, x⟫_ℂ‖ ^ 2 : ℝ)‖
      ≤ ∑ k : n, ‖(hA.eigenvalues k : ℂ) * (‖⟪b k, x⟫_ℂ‖ ^ 2 : ℝ)‖ := norm_sum_le _ _
    _ = ∑ k : n, |hA.eigenvalues k| * ‖⟪b k, x⟫_ℂ‖ ^ 2 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_of_nonneg (sq_nonneg _)]
    _ ≤ ∑ k : n, B * ‖⟪b k, x⟫_ℂ‖ ^ 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        exact mul_le_mul_of_nonneg_right
          (abs_le.mpr (abs_le_of_sq_le_sq' (heig k) hB)) (sq_nonneg _)
    _ = B * ∑ r : n, ‖v r‖ ^ 2 := by rw [← Finset.mul_sum, hparseval]

private lemma triple_sum_partialFraction_re {n : Type*} [Fintype n] [DecidableEq n]
    (K C : n → n → ℝ) (hK_skew : ∀ r t, K r t = -K t r)
    (hpf : ∀ r t₁ t₂, r ≠ t₁ → r ≠ t₂ → t₁ ≠ t₂ →
      (K r t₁ * K r t₂)⁻¹ = (K t₁ t₂)⁻¹ * (C r t₁ / K r t₁ - C r t₂ / K r t₂))
    (w : n → ℂ) (μ : ℝ)
    (hw : ∀ r : n, (μ : ℂ) * Complex.I * w r = ∑ t ∈ Finset.univ.erase r, w t / (K r t : ℂ)) :
    (∑ r : n, ∑ t₁ ∈ Finset.univ.erase r, ∑ t₂ ∈ (Finset.univ.erase r).erase t₁,
        (w t₁ * star (w t₂)) / ((K r t₁ : ℂ) * (K r t₂ : ℂ))).re =
      2 * ∑ r : n, ∑ t ∈ Finset.univ.erase r,
        (w t * star (w r)).re * C r t / (K r t) ^ 2 := by
  let P : ℂ := ∑ r : n, ∑ t₁ ∈ Finset.univ.erase r, ∑ t₂ ∈ (Finset.univ.erase r).erase t₁,
    (w t₁ * star (w t₂)) * ((C r t₁ : ℂ) / (K r t₁ : ℂ)) / (K t₁ t₂ : ℂ)
  let Q : ℂ := ∑ r : n, ∑ t₁ ∈ Finset.univ.erase r, ∑ t₂ ∈ (Finset.univ.erase r).erase t₁,
    (w t₁ * star (w t₂)) * ((C r t₂ : ℂ) / (K r t₂ : ℂ)) / (K t₁ t₂ : ℂ)
  have hPQ : ∑ r : n, ∑ t₁ ∈ Finset.univ.erase r, ∑ t₂ ∈ (Finset.univ.erase r).erase t₁,
      (w t₁ * star (w t₂)) / ((K r t₁ : ℂ) * (K r t₂ : ℂ)) = P - Q := by
    simp only [P, Q, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t₁ ht₁ =>
      Finset.sum_congr rfl fun t₂ ht₂ => ?_
    have hpf_c : ((K r t₁ : ℂ) * (K r t₂ : ℂ))⁻¹ =
        (K t₁ t₂ : ℂ)⁻¹ * ((C r t₁ : ℂ) / (K r t₁ : ℂ) - (C r t₂ : ℂ) / (K r t₂ : ℂ)) := by
      exact_mod_cast hpf r t₁ t₂ (Finset.mem_erase.mp ht₁).1.symm
        (Finset.mem_erase.mp (Finset.mem_erase.mp ht₂).2).1.symm (Finset.mem_erase.mp ht₂).1.symm
    rw [div_eq_mul_inv, hpf_c]; ring
  have hQ_star : Q = -star P := by
    simp only [Q, P]
    rw [Finset.sum_congr rfl (fun r _ => sum_erase_sum_comm (Finset.univ.erase r)
      (fun x y => (w x * star (w y)) * ((C r y : ℂ) / (K r y : ℂ)) / (K x y : ℂ)))]
    simp only [star_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t₂ _ =>
      Finset.sum_congr rfl fun t₁ _ => ?_
    have hskew : (K t₁ t₂ : ℂ) = -(K t₂ t₁ : ℂ) := by exact_mod_cast hK_skew t₁ t₂
    simp only [star_div₀, star_mul, Complex.star_def, Complex.conj_ofReal, hskew,
      RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
  have hPre : P.re = ∑ r : n, ∑ t ∈ Finset.univ.erase r,
      (w t * star (w r)).re * C r t / (K r t) ^ 2 := by
    have hP_eval : P = ∑ r : n, ∑ t₁ ∈ Finset.univ.erase r,
        (w t₁ * ((C r t₁ : ℂ) / (K r t₁ : ℂ))) *
          (-(μ : ℂ) * Complex.I * star (w t₁) + star (w r) / (K r t₁ : ℂ)) := by
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t₁ ht₁ => ?_
      have hconj := congrArg star (hw t₁)
      simp only [map_mul, map_sum, map_div₀, Complex.star_def, Complex.conj_ofReal,
        Complex.conj_I] at hconj
      have hsplit := Finset.sum_erase_eq_sub (Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp ht₁).1.symm, Finset.mem_univ _⟩)
        (f := fun t₂ => star (w t₂) / (K t₁ t₂ : ℂ))
      rw [show ∑ t₂ ∈ (Finset.univ.erase r).erase t₁,
          (w t₁ * star (w t₂)) * ((C r t₁ : ℂ) / (K r t₁ : ℂ)) / (K t₁ t₂ : ℂ) =
          (w t₁ * ((C r t₁ : ℂ) / (K r t₁ : ℂ))) *
            ∑ t₂ ∈ (Finset.univ.erase t₁).erase r, star (w t₂) / (K t₁ t₂ : ℂ) by
        rw [Finset.erase_right_comm, Finset.mul_sum]; congr! 1 with t₂; ring]
      simp only [Complex.star_def] at hsplit ⊢
      rw [hsplit, ← hconj, show (K t₁ r : ℂ) = -(K r t₁ : ℂ) by exact_mod_cast hK_skew t₁ r]
      ring
    rw [hP_eval]; simp only [Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t₁ _ => ?_
    have hww : w t₁ * star (w t₁) = ((‖w t₁‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [mul_add, Complex.add_re,
      show w t₁ * ((C r t₁ : ℂ) / (K r t₁ : ℂ)) * (-(μ : ℂ) * Complex.I * star (w t₁)) =
        (w t₁ * star (w t₁)) * (-(C r t₁ : ℂ) / (K r t₁ : ℂ) * (μ : ℂ)) * Complex.I by ring,
      hww, show ((‖w t₁‖ ^ 2 : ℝ) : ℂ) * (-(C r t₁ : ℂ) / (K r t₁ : ℂ) * (μ : ℂ)) * Complex.I =
        ((-(‖w t₁‖ ^ 2 * (C r t₁ / K r t₁) * μ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.mul_I_re, Complex.ofReal_im, neg_zero, zero_add,
      show w t₁ * ((C r t₁ : ℂ) / (K r t₁ : ℂ)) * (star (w r) / (K r t₁ : ℂ)) =
        (w t₁ * star (w r)) * ((C r t₁ / (K r t₁) ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    ring
  rw [hPQ, hQ_star, sub_neg_eq_add, Complex.add_re, Complex.star_def, Complex.conj_re, hPre,
    ← two_mul]; rfl

private lemma eig_sq_le_of_partialFraction {n : Type*} [Fintype n] [DecidableEq n]
    (K C : n → n → ℝ) (hK_skew : ∀ r t, K r t = -K t r)
    (hC_symm : ∀ r t, C r t = C t r)
    (hpf : ∀ r t₁ t₂, r ≠ t₁ → r ≠ t₂ → t₁ ≠ t₂ →
      (K r t₁ * K r t₂)⁻¹ = (K t₁ t₂)⁻¹ * (C r t₁ / K r t₁ - C r t₂ / K r t₂))
    {B : ℝ} (hrow : ∀ r : n, ∑ t ∈ Finset.univ.erase r, (1 + 2 * |C r t|) / (K r t) ^ 2 ≤ B ^ 2)
    {w : n → ℂ} {μ : ℝ} (hw_ne : 0 < ∑ r : n, ‖w r‖ ^ 2)
    (hw : ∀ r : n, (μ : ℂ) * Complex.I * w r = ∑ t ∈ Finset.univ.erase r, w t / (K r t : ℂ)) :
    μ ^ 2 ≤ B ^ 2 := by
  have hdiag : μ ^ 2 * ∑ r : n, ‖w r‖ ^ 2 =
      ∑ r : n, ∑ t ∈ Finset.univ.erase r, ‖w t‖ ^ 2 / (K r t) ^ 2 +
        2 * ∑ r : n, ∑ t ∈ Finset.univ.erase r, (w t * star (w r)).re * C r t / (K r t) ^ 2 := by
    have hdecomp : ∑ r : n, (∑ t₁ ∈ Finset.univ.erase r, w t₁ / (K r t₁ : ℂ)) *
          star (∑ t₂ ∈ Finset.univ.erase r, w t₂ / (K r t₂ : ℂ)) =
        ∑ r : n, ∑ t ∈ Finset.univ.erase r, ((‖w t‖ ^ 2 / (K r t) ^ 2 : ℝ) : ℂ) +
          ∑ r : n, ∑ t₁ ∈ Finset.univ.erase r, ∑ t₂ ∈ (Finset.univ.erase r).erase t₁,
            (w t₁ * star (w t₂)) / ((K r t₁ : ℂ) * (K r t₂ : ℂ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_mul]; simp_rw [star_sum, Finset.mul_sum]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t₁ ht₁ => ?_
      rw [← Finset.add_sum_erase (Finset.univ.erase r) _ ht₁]
      congr 1
      · simp only [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm]
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]; push_cast; ring
      · exact Finset.sum_congr rfl fun t₂ _ => by
          simp only [star_div₀, Complex.star_def, Complex.conj_ofReal]; ring
    calc μ ^ 2 * ∑ r : n, ‖w r‖ ^ 2
        = (∑ r : n, (∑ t₁ ∈ Finset.univ.erase r, w t₁ / (K r t₁ : ℂ)) *
            star (∑ t₂ ∈ Finset.univ.erase r, w t₂ / (K r t₂ : ℂ))).re := by
          rw [Complex.re_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
          rw [← hw r, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            Complex.ofReal_re, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
            Real.norm_eq_abs, mul_pow, sq_abs]
      _ = _ := by
          rw [hdecomp, Complex.add_re, triple_sum_partialFraction_re K C hK_skew hpf w μ hw]
          simp only [Complex.re_sum, Complex.ofReal_re]
  have hswap : ∀ F : n → n → ℝ, (∀ r t, F r t = F t r) →
      ∑ r : n, ∑ t ∈ Finset.univ.erase r, ‖w t‖ ^ 2 * F r t / (K r t) ^ 2 =
      ∑ r : n, ∑ t ∈ Finset.univ.erase r, ‖w r‖ ^ 2 * F r t / (K r t) ^ 2 := fun F hF => by
    rw [sum_erase_sum_comm Finset.univ (fun r t => ‖w t‖ ^ 2 * F r t / (K r t) ^ 2)]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => ?_
    rw [hK_skew t r, neg_sq, hF t r]
  have hcross_le := calc
    2 * ∑ r : n, ∑ t ∈ Finset.univ.erase r, (w t * star (w r)).re * C r t / (K r t) ^ 2
      ≤ ∑ r : n, ∑ t ∈ Finset.univ.erase r, (‖w t‖ ^ 2 + ‖w r‖ ^ 2) * |C r t| / (K r t) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t _ => ?_
        have hre : |(w t * star (w r)).re| ≤ ‖w t‖ * ‖w r‖ := by
          simpa [norm_mul, Complex.norm_conj] using Complex.abs_re_le_norm (w t * star (w r))
        rw [← mul_div_assoc]; refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
        nlinarith [abs_le.mp hre, le_abs_self (C r t), neg_abs_le (C r t),
          sq_nonneg (‖w t‖ - ‖w r‖)]
    _ = 2 * ∑ r : n, ∑ t ∈ Finset.univ.erase r, ‖w r‖ ^ 2 * |C r t| / (K r t) ^ 2 := by
        simp only [add_mul, add_div, Finset.sum_add_distrib]
        rw [hswap (fun r t => |C r t|) (fun r t => by rw [hC_symm r t]), two_mul]
  refine le_of_mul_le_mul_right ?_ hw_ne
  calc μ ^ 2 * ∑ r : n, ‖w r‖ ^ 2
      ≤ ∑ r : n, ∑ t ∈ Finset.univ.erase r, ‖w r‖ ^ 2 / (K r t) ^ 2 +
          2 * ∑ r : n, ∑ t ∈ Finset.univ.erase r, ‖w r‖ ^ 2 * |C r t| / (K r t) ^ 2 :=
        hdiag ▸ add_le_add (le_of_eq (by simpa using hswap (fun _ _ => 1) fun _ _ => rfl))
          hcross_le
    _ = ∑ r : n, ‖w r‖ ^ 2 * ∑ t ∈ Finset.univ.erase r, (1 + 2 * |C r t|) / (K r t) ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by ring
    _ ≤ ∑ r : n, ‖w r‖ ^ 2 * B ^ 2 :=
        Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hrow r) (sq_nonneg _)
    _ = B ^ 2 * ∑ r : n, ‖w r‖ ^ 2 := by rw [← Finset.sum_mul, mul_comm]

private lemma hermitian_quadForm_le_of_partialFraction {n : Type*} [Fintype n] [DecidableEq n]
    (K C : n → n → ℝ) (hK_skew : ∀ r t, K r t = -K t r)
    (hC_symm : ∀ r t, C r t = C t r)
    (hpf : ∀ r t₁ t₂, r ≠ t₁ → r ≠ t₂ → t₁ ≠ t₂ →
      (K r t₁ * K r t₂)⁻¹ = (K t₁ t₂)⁻¹ * (C r t₁ / K r t₁ - C r t₂ / K r t₂))
    {B : ℝ} (hB : 0 ≤ B)
    (hrow : ∀ r : n, ∑ t ∈ Finset.univ.erase r, (1 + 2 * |C r t|) / (K r t) ^ 2 ≤ B ^ 2)
    (u : n → ℂ) :
    ‖∑ r : n, ∑ t ∈ Finset.univ.erase r, u r * star (u t) / (K r t : ℂ)‖ ≤
      B * ∑ r : n, ‖u r‖ ^ 2 := by
  let A : Matrix n n ℂ := Matrix.of fun r t => if r = t then 0 else (Complex.I * (K r t : ℂ))⁻¹
  have hA : A.IsHermitian := by
    ext r t
    rw [Matrix.conjTranspose_apply]
    dsimp only [A, Matrix.of_apply]
    by_cases hrt : t = r
    · subst hrt; simp
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hrt),
        ite_eq_right_iff.mpr (fun h => absurd h.symm hrt)]
      have hskew : (K t r : ℂ) = -(K r t : ℂ) := by exact_mod_cast hK_skew t r
      simp only [star_inv₀, star_mul, RCLike.star_def, Complex.conj_I, hskew, map_neg,
        Complex.conj_ofReal]
      ring_nf
  have heig : ∀ k : n, (hA.eigenvalues k) ^ 2 ≤ B ^ 2 := by
    intro k
    let μ : ℝ := hA.eigenvalues k
    let w : n → ℂ := ⇑(hA.eigenvectorBasis k)
    have hw_ne : 0 < ∑ r : n, ‖w r‖ ^ 2 := by
      have hnorm : ∑ r : n, ‖w r‖ ^ 2 = ‖hA.eigenvectorBasis k‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
      rw [hnorm, hA.eigenvectorBasis.orthonormal.1 k, one_pow]
      exact zero_lt_one
    have hw : ∀ r : n, (μ : ℂ) * Complex.I * w r =
        ∑ t ∈ Finset.univ.erase r, w t / (K r t : ℂ) := by
      intro r
      have hmul := congrFun (hA.mulVec_eigenvectorBasis k) r
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Complex.real_smul, A,
        Matrix.of_apply] at hmul
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r),
        ite_eq_left_iff.mpr (by simp), zero_mul, zero_add] at hmul
      have hsum : ∑ t ∈ Finset.univ.erase r,
          (if r = t then 0 else (Complex.I * (K r t : ℂ))⁻¹) * w t =
          (Complex.I)⁻¹ * ∑ t ∈ Finset.univ.erase r, w t / (K r t : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [ite_eq_right_iff.mpr fun h => absurd h.symm (Finset.mem_erase.mp ht).1]
        ring
      rw [hsum] at hmul
      have hI : Complex.I * (Complex.I)⁻¹ = 1 := mul_inv_cancel₀ Complex.I_ne_zero
      rw [show (μ : ℂ) * Complex.I * w r = Complex.I * ((μ : ℂ) * w r) by ring, ← hmul,
        ← mul_assoc, hI, one_mul]
    exact eig_sq_le_of_partialFraction K C hK_skew hC_symm hpf hrow hw_ne hw
  have hquad := hermitian_quadForm_le_of_eig_sq hA hB heig (fun r => star (u r))
  have hEq : star (fun r => star (u r)) ⬝ᵥ (A *ᵥ (fun r => star (u r))) =
      (Complex.I)⁻¹ * ∑ r : n, ∑ t ∈ Finset.univ.erase r, u r * star (u t) / (K r t : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_star, A, Matrix.of_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r),
      ite_eq_left_iff.mpr (by simp), zero_mul, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [ite_eq_right_iff.mpr fun h => absurd h.symm (Finset.mem_erase.mp ht).1]
    ring
  rw [show ‖∑ r : n, ∑ t ∈ Finset.univ.erase r, u r * star (u t) / (K r t : ℂ)‖ =
      ‖star (fun r => star (u r)) ⬝ᵥ (A *ᵥ (fun r => star (u r)))‖ by
    rw [hEq, norm_mul, norm_inv, Complex.norm_I, inv_one, one_mul]]
  simpa only [norm_star] using hquad

private lemma sum_univ_erase_coe {ι α : Type*} [DecidableEq ι] [AddCommMonoid α]
    (s : Finset ι) (r : s) (f : ι → α) :
    ∑ t ∈ Finset.univ.erase r, f t.val = ∑ t ∈ s.erase r.val, f t := by
  have h1 : Finset.univ.erase r = Finset.univ.filter (fun t : s => t ≠ r) := by
    ext t; simp [Finset.mem_erase, Finset.mem_filter]
  have h2 : s.erase r.val = s.filter (fun t : ι => t ≠ r.val) := by
    ext t; simp [Finset.mem_erase, Finset.mem_filter, and_comm]
  rw [h1, h2, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_coe_sort s]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [ne_eq, Subtype.coe_inj]

/-! ### Main theorems -/

/-- **Hilbert's inequality (non-periodic form)** ([MontgomeryVaughan1974];
[MontgomeryVaughan2007]; [IwaniecKowalski2004]): if points `λ r` for `r ∈ s` satisfy
`|λ r - λ t| ≥ δ > 0` whenever `r ≠ t`, then
`‖∑ r ∈ s, ∑ t ∈ s.erase r, u r * star (u t) / (λ r - λ t : ℂ)‖ ≤ π * δ⁻¹ * ∑ r ∈ s, ‖u r‖ ^ 2`. -/
theorem hilbert_inequality {ι : Type*} [DecidableEq ι] (s : Finset ι) (lam : ι → ℝ)
    (u : ι → ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r ∈ s, ∀ t ∈ s, r ≠ t → δ ≤ |lam r - lam t|) :
    ‖∑ r ∈ s, ∑ t ∈ s.erase r, u r * star (u t) / ((lam r - lam t : ℝ) : ℂ)‖ ≤
      Real.pi * δ⁻¹ * ∑ r ∈ s, ‖u r‖ ^ 2 := by
  let K : s → s → ℝ := fun r t => lam r.val - lam t.val
  let C : s → s → ℝ := fun _ _ => 1
  have hK_ne : ∀ r t : s, r ≠ t → K r t ≠ 0 := by
    intro r t hne heq
    have := hsep r.val r.property t.val t.property (Subtype.coe_ne_coe.mpr hne)
    change lam r.val - lam t.val = 0 at heq
    rw [heq, abs_zero] at this
    linarith
  have hpf : ∀ r t₁ t₂ : s, r ≠ t₁ → r ≠ t₂ → t₁ ≠ t₂ →
      (K r t₁ * K r t₂)⁻¹ = (K t₁ t₂)⁻¹ * (C r t₁ / K r t₁ - C r t₂ / K r t₂) := by
    intro r t₁ t₂ h1 h2 h3
    have a : K r t₁ ≠ 0 := hK_ne r t₁ h1
    have b : K r t₂ ≠ 0 := hK_ne r t₂ h2
    have c : K t₁ t₂ ≠ 0 := hK_ne t₁ t₂ h3
    have hdiff : K t₁ t₂ = K r t₂ - K r t₁ := by simp only [K]; ring
    simp only [C]
    field_simp [a, b, c]
    rw [hdiff]
  have hrow : ∀ r : s, ∑ t ∈ Finset.univ.erase r, (1 + 2 * |C r t|) / (K r t) ^ 2 ≤
      (Real.pi * δ⁻¹) ^ 2 := by
    intro r
    have hsub : ∑ t ∈ Finset.univ.erase r, (1 + 2 * |C r t|) / (K r t) ^ 2 =
        3 * ∑ t ∈ s.erase r.val, ((lam t - lam r.val) ^ 2)⁻¹ := by
      have heq := sum_univ_erase_coe s r (fun t => (1 + 2 * |1|) / (lam r.val - lam t) ^ 2)
      simp only [C, K]
      rw [heq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [abs_one, show (lam r.val - lam t) ^ 2 = (lam t - lam r.val) ^ 2 by ring, div_eq_mul_inv]
      ring
    rw [hsub]
    calc 3 * ∑ t ∈ s.erase r.val, ((lam t - lam r.val) ^ 2)⁻¹
        ≤ 3 * (Real.pi ^ 2 / (3 * δ ^ 2)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_le_of_separated s lam hδ hsep r.property)
            (by norm_num)
      _ = (Real.pi * δ⁻¹) ^ 2 := by field_simp [hδ.ne']
  have hbound := hermitian_quadForm_le_of_partialFraction K C
    (fun r t => by simp [K]) (fun _ _ => rfl) hpf (by positivity) hrow (fun r => u r.val)
  have hlhs : ∑ r ∈ s, ∑ t ∈ s.erase r, u r * star (u t) / ((lam r - lam t : ℝ) : ℂ) =
      ∑ r : s, ∑ t ∈ Finset.univ.erase r, u r.val * star (u t.val) / (K r t : ℂ) := by
    rw [← Finset.sum_coe_sort s]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact (sum_univ_erase_coe s r
      (fun t => u r.val * star (u t) / ((lam r.val - lam t : ℝ) : ℂ))).symm
  rw [hlhs, ← Finset.sum_coe_sort s]
  exact hbound

/-- **Hilbert's inequality (periodic form)** ([MontgomeryVaughan1974];
[MontgomeryVaughan2007]; [IwaniecKowalski2004]): if points `α r` for `r ∈ s` satisfy
`circleDist (α r) (α t) ≥ δ > 0` whenever `r ≠ t`, then
`‖∑ r ∈ s, ∑ t ∈ s.erase r, u r * star (u t) / (Real.sin (π * (α r - α t)) : ℂ)‖`
is at most `δ⁻¹ * ∑ r ∈ s, ‖u r‖ ^ 2`. -/
theorem periodic_hilbert_inequality {ι : Type*} [DecidableEq ι] (s : Finset ι) (α : ι → ℝ)
    (u : ι → ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r ∈ s, ∀ t ∈ s, r ≠ t → δ ≤ circleDist (α r) (α t)) :
    ‖∑ r ∈ s, ∑ t ∈ s.erase r,
        u r * star (u t) / (Real.sin (Real.pi * (α r - α t)) : ℂ)‖ ≤
      δ⁻¹ * ∑ r ∈ s, ‖u r‖ ^ 2 := by
  let K : s → s → ℝ := fun r t => Real.sin (Real.pi * (α r.val - α t.val))
  let C : s → s → ℝ := fun r t => Real.cos (Real.pi * (α r.val - α t.val))
  have hK_skew : ∀ r t : s, K r t = - K t r := by
    intro r t
    dsimp only [K]
    rw [← Real.sin_neg]
    congr 1; ring
  have hC_symm : ∀ r t : s, C r t = C t r := by
    intro r t
    dsimp only [C]
    rw [← Real.cos_neg]
    congr 1; ring
  have hK_ne : ∀ r t : s, r ≠ t → K r t ≠ 0 := fun r t hne =>
    sin_pi_mul_sub_ne_zero hδ (hsep r.val r.property t.val t.property (Subtype.coe_ne_coe.mpr hne))
  have hpf : ∀ r t₁ t₂ : s, r ≠ t₁ → r ≠ t₂ → t₁ ≠ t₂ →
      (K r t₁ * K r t₂)⁻¹ = (K t₁ t₂)⁻¹ * (C r t₁ / K r t₁ - C r t₂ / K r t₂) := by
    intro r t₁ t₂ h1 h2 h3
    have a : K r t₁ ≠ 0 := hK_ne r t₁ h1
    have b : K r t₂ ≠ 0 := hK_ne r t₂ h2
    have c : K t₁ t₂ ≠ 0 := hK_ne t₁ t₂ h3
    have hsin : K t₁ t₂ = K r t₂ * C r t₁ - K r t₁ * C r t₂ := by
      dsimp only [K, C]
      rw [show Real.pi * (α t₁.val - α t₂.val) =
        Real.pi * (α r.val - α t₂.val) - Real.pi * (α r.val - α t₁.val) by ring, Real.sin_sub]
      ring
    field_simp [a, b, c]
    exact hsin
  have hrow : ∀ r : s, ∑ t ∈ Finset.univ.erase r, (1 + 2 * |C r t|) / (K r t) ^ 2 ≤
      δ⁻¹ ^ 2 := by
    intro r
    have hsub : ∑ t ∈ Finset.univ.erase r, (1 + 2 * |C r t|) / (K r t) ^ 2 =
        ∑ t ∈ s.erase r.val, (1 + 2 * |Real.cos (Real.pi * (α t - α r.val))|) /
          Real.sin (Real.pi * (α t - α r.val)) ^ 2 := by
      have heq := sum_univ_erase_coe s r (fun t =>
        (1 + 2 * |Real.cos (Real.pi * (α r.val - α t))|) / Real.sin (Real.pi * (α r.val - α t)) ^ 2)
      simp only [C, K]
      rw [heq]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [show Real.pi * (α r.val - α t) = -(Real.pi * (α t - α r.val)) by ring,
        Real.cos_neg, Real.sin_neg, neg_sq]
    rw [hsub]
    exact sum_trig_kernel_le_of_circleSeparated s α hδ hsep r.property
  have hbound := hermitian_quadForm_le_of_partialFraction K C hK_skew hC_symm hpf
    (by positivity) hrow (fun r => u r.val)
  have hlhs : ∑ r ∈ s, ∑ t ∈ s.erase r,
        u r * star (u t) / (Real.sin (Real.pi * (α r - α t)) : ℂ) =
      ∑ r : s, ∑ t ∈ Finset.univ.erase r, u r.val * star (u t.val) / (K r t : ℂ) := by
    rw [← Finset.sum_coe_sort s]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact (sum_univ_erase_coe s r (fun t =>
      u r.val * star (u t) / (Real.sin (Real.pi * (α r.val - α t)) : ℂ))).symm
  rw [hlhs, ← Finset.sum_coe_sort s]
  exact hbound

end Cslib.NumberTheory.LargeSieve
