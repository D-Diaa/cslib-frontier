/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Complex.DivisorCanonicalProduct
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Foundations.Analysis.Complex.HadamardGrowth
import CslibFrontier.Foundations.Analysis.Complex.HadamardSummability
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Log.ExpGrowth
import Mathlib.Analysis.Analytic.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hadamard factorization for finite-order entire functions

This file defines `Cslib.ForMathlib.Complex.EntireOfOrderAtMost` (the `ε`-family finite-order
growth condition for entire functions) and upgrades
`Cslib.ForMathlib.Complex.hadamard_factorization_of_growth` to the classical finite-order Hadamard
factorization theorem in divisor-indexed, equivalence-reindexed, `ℕ`-sequence-indexed, and
arbitrary-center forms ([Hadamard1893], §1 eq. (1) p. 171, §14 eq. (18) pp. 187–188, and Part II
§§28–32 pp. 202–209).

Routing an `EntireOfOrderAtMost ρ f` hypothesis through a midpoint exponent `τ > ρ` with
`Nat.floor τ = Nat.floor ρ` (`Real.exists_between_self_and_floor_add_one_same_floor`) matches
Hadamard's genus `E = ⌊ρ⌋` (`E + 1 > ρ` in §28 pp. 202–204 and `deg G ≤ E` in §32 pp. 208–209).
Note that `hadamard_factorization_of_order` and `_reindex` work for arbitrary finite or countably
infinite zero sets, whereas the `_sequence` variants take `e : ℕ ≃ DivisorZeroIndex₀ ...` and
therefore assume countably infinitely many nonzero zeros (counted with multiplicity).

Adapted from `AlexKontorovich/PrimeNumberTheoremAnd` (commit
`471f10c8164d59ed782680c5cd5d884e632e43c9`, Apache-2.0; source module
`PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.HadamardFactorization.Order`), dropping the
redundant `exp → log → exp` round-trip (`exists_log_growth`) in favor of `HadamardGrowth`'s direct
exponential-growth hypothesis, omitting unused `centeredHadamardDenom` and `comp_sub_const`
wrappers, generalizing `of_norm_le_exp` to arbitrary `{C : ℝ}`, dropping `0 ≤ ρ` from
`comp_add_const` and `summable_norm_inv_pow_divisorZeroIndex₀`, and supplying
`entireOfOrderAtMost_iff` for `module` clients.

## Main definitions

* `Cslib.ForMathlib.Complex.EntireOfOrderAtMost`: an entire function satisfying the `ε`-family
  exponential bound `‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ (ρ + ε))` for all `ε > 0`.

## Main results

* `Cslib.ForMathlib.Complex.hadamard_factorization_of_order`: origin-centered finite-order
  Hadamard factorization with genus `Nat.floor ρ` over `DivisorZeroIndex₀ f Set.univ`.
* `Cslib.ForMathlib.Complex.hadamard_factorization_of_order_reindex`: arbitrary equivalence
  reindexing `ι ≃ DivisorZeroIndex₀ f Set.univ`.
* `Cslib.ForMathlib.Complex.hadamard_factorization_of_order_sequence`: `canonicalProduct` form
  for countably infinitely many nonzero zeros `ℕ ≃ DivisorZeroIndex₀ f Set.univ`.
* `Cslib.ForMathlib.Complex.hadamard_factorization_of_order_centered`,
  `Cslib.ForMathlib.Complex.hadamard_factorization_of_order_centered_reindex`, and
  `Cslib.ForMathlib.Complex.hadamard_factorization_of_order_centered_sequence`: arbitrary-center
  (`z - c`) variants derived by translating `f` by `c`.

## References

* [J. Hadamard, *Étude sur les propriétés des fonctions entières et en particulier d'une fonction
  considérée par Riemann*, J. Math. Pures Appl. (4) 9 (1893), 171–215][Hadamard1893]
-/

public section

noncomputable section

open Complex Filter
open scoped BigOperators

namespace Cslib.ForMathlib.Complex

private lemma analyticOrderNatAt_comp_add_const (f : ℂ → ℂ) (c : ℂ) :
    analyticOrderNatAt (fun w : ℂ => f (w + c)) 0 = analyticOrderNatAt f c := by
  let g : ℂ → ℂ := fun w => w + c
  have hg : AnalyticAt ℂ g 0 := by fun_prop
  have hg' : deriv g 0 ≠ 0 := by simp [g]
  have h := analyticOrderAt_comp_of_deriv_ne_zero (f := f) (g := g) (z₀ := (0 : ℂ)) hg hg'
  have h' : analyticOrderAt (fun w : ℂ => f (w + c)) 0 = analyticOrderAt f c := by
    simpa only [g, Function.comp_def, zero_add] using h
  simpa only [analyticOrderNatAt] using congrArg ENat.toNat h'

/-- An entire function `f : ℂ → ℂ` has order at most `ρ` if it is complex-differentiable on `ℂ`
and for every `ε > 0` there exists `C > 0` such that
`‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ (ρ + ε))` for all `z : ℂ`. -/
def EntireOfOrderAtMost (ρ : ℝ) (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ ∀ ε : ℝ, 0 < ε →
    ∃ C > 0, ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ (ρ + ε))

/-- Characterization of `EntireOfOrderAtMost` for `module` clients. -/
theorem entireOfOrderAtMost_iff (ρ : ℝ) (f : ℂ → ℂ) :
    EntireOfOrderAtMost ρ f ↔ Differentiable ℂ f ∧ ∀ ε : ℝ, 0 < ε →
      ∃ C > 0, ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ (ρ + ε)) :=
  Iff.rfl

namespace EntireOfOrderAtMost

/-- An entire function of order at most `ρ` is complex-differentiable on `ℂ`. -/
theorem differentiable {ρ : ℝ} {f : ℂ → ℂ} (h : EntireOfOrderAtMost ρ f) :
    Differentiable ℂ f :=
  h.1

/-- Extract the exponential bound of exponent `ρ + ε` from `EntireOfOrderAtMost ρ f`. -/
theorem exists_bound {ρ ε : ℝ} {f : ℂ → ℂ} (h : EntireOfOrderAtMost ρ f) (hε : 0 < ε) :
    ∃ C > 0, ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ (ρ + ε)) :=
  h.2 ε hε

/-- A single exponential radial-power bound of exponent `ρ` implies `EntireOfOrderAtMost ρ f`. -/
theorem of_norm_le_exp {ρ C : ℝ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hbound : ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ)) :
    EntireOfOrderAtMost ρ f := by
  refine ⟨hf, fun ε hε => ⟨max C 1, by positivity, fun z => ?_⟩⟩
  refine Real.norm_le_exp_mul_rpow_of_exponent_le (by positivity) (by linarith [norm_nonneg z])
    (by linarith) ?_
  exact (hbound z).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity)))

/-- Finite order is invariant under translation `z ↦ f (z + c)`. -/
theorem comp_add_const {ρ : ℝ} {f : ℂ → ℂ} (h : EntireOfOrderAtMost ρ f) (c : ℂ) :
    EntireOfOrderAtMost ρ (fun z : ℂ => f (z + c)) := by
  refine ⟨h.differentiable.comp (differentiable_id.add_const c), fun ε hε => ?_⟩
  obtain ⟨C, hC, hCbound⟩ := h.exists_bound hε
  let A : ℝ := 1 + ‖c‖
  have hA : 0 < A := by positivity
  by_cases hre : 0 ≤ ρ + ε
  · refine ⟨C * A ^ (ρ + ε), mul_pos hC (Real.rpow_pos_of_pos hA _), fun z => ?_⟩
    have hbase : 1 + ‖z + c‖ ≤ A * (1 + ‖z‖) := by
      dsimp only [A]
      nlinarith [norm_add_le z c, norm_nonneg z, norm_nonneg c]
    exact (hCbound (z + c)).trans (Real.exp_mul_rpow_le_exp_mul_rpow_of_le_mul hC.le hA.le
      (by positivity) (by positivity) hre hbase)
  · have hle : ρ + ε ≤ 0 := (not_le.mp hre).le
    refine ⟨C * A ^ (-(ρ + ε)), mul_pos hC (Real.rpow_pos_of_pos hA _), fun z => ?_⟩
    have h1 : 1 + ‖z‖ ≤ A * (1 + ‖z + c‖) := by
      have hz : ‖z‖ ≤ ‖z + c‖ + ‖c‖ := by simpa using norm_sub_le (z + c) c
      dsimp only [A]
      nlinarith [norm_nonneg (z + c), norm_nonneg c]
    have hpow : (1 + ‖z + c‖) ^ (ρ + ε) ≤ A ^ (-(ρ + ε)) * (1 + ‖z‖) ^ (ρ + ε) := by
      have h1' : (A⁻¹ * (1 + ‖z‖)) ^ (ρ + ε) ≤ A⁻¹ ^ (ρ + ε) * (1 + ‖z‖) ^ (ρ + ε) :=
        le_of_eq (Real.mul_rpow (inv_nonneg.mpr hA.le) (by positivity))
      have hdiv : (1 + ‖z + c‖) ^ (ρ + ε) ≤ (A⁻¹ * (1 + ‖z‖)) ^ (ρ + ε) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) ((inv_mul_le_iff₀ hA).mpr h1) hle
      rw [Real.inv_rpow hA.le, ← Real.rpow_neg hA.le] at h1'
      exact hdiv.trans h1'
    exact (hCbound (z + c)).trans (Real.exp_le_exp.mpr
      ((mul_le_mul_of_nonneg_left hpow hC.le).trans_eq (by ring)))

/-- An entire function of finite order `ρ` satisfies the genus-`⌊ρ⌋` divisor inverse-power
summability condition ([Hadamard1893], Part II, §28, pp. 202–204). -/
theorem summable_norm_inv_pow_divisorZeroIndex₀ {ρ : ℝ} {f : ℂ → ℂ}
    (h : EntireOfOrderAtMost ρ f) :
    Summable (fun p : DivisorZeroIndex₀ f Set.univ => ‖p.val‖⁻¹ ^ (Nat.floor ρ + 1)) := by
  by_cases hρ : 0 ≤ ρ
  · obtain ⟨τ, hτ, hfloorτ⟩ := Real.exists_between_self_and_floor_add_one_same_floor hρ
    obtain ⟨C, _, hC⟩ := h.exists_bound (sub_pos.mpr hτ)
    have hC' : ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ τ) := by
      simpa only [add_sub_cancel] using hC
    have hτ_lt : τ < ((Nat.floor ρ + 1 : ℕ) : ℝ) := by
      have : τ < ((Nat.floor τ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one τ
      rw [hfloorτ] at this
      exact_mod_cast this
    exact summable_norm_inv_pow_divisorZeroIndex₀_of_exp_growth hτ_lt h.differentiable hC'
  · obtain ⟨C, _, hC⟩ := h.exists_bound (by norm_num : (0 : ℝ) < 1 / 2)
    have hlt : ρ + 1 / 2 < ((Nat.floor ρ + 1 : ℕ) : ℝ) := by
      rw [Nat.floor_of_nonpos (not_le.mp hρ).le]
      linarith [not_le.mp hρ]
    exact summable_norm_inv_pow_divisorZeroIndex₀_of_exp_growth hlt h.differentiable hC

end EntireOfOrderAtMost

/-- **Hadamard factorization theorem for finite-order entire functions** ([Hadamard1893], §1 eq. (1)
p. 171, §14 eq. (18) pp. 187–188, and Part II §§28–32 pp. 202–209): every nontrivial entire function
`f : ℂ → ℂ` of order at most `ρ` (`0 ≤ ρ`) factors as
`Complex.exp (P.eval z) * z ^ analyticOrderNatAt f 0 * divisorCanonicalProduct ⌊ρ⌋₊ f Set.univ z`
for a polynomial `P : Polynomial ℂ` with `P.degree ≤ Nat.floor ρ`. Works for finite or countably
infinite zero sets. -/
theorem hadamard_factorization_of_order {f : ℂ → ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hnot : ∃ z : ℂ, f z ≠ 0) (horder : EntireOfOrderAtMost ρ f) :
    ∃ P : Polynomial ℂ, P.degree ≤ Nat.floor ρ ∧ ∀ z : ℂ,
      f z = Complex.exp (Polynomial.eval z P) * z ^ analyticOrderNatAt f 0 *
        divisorCanonicalProduct (Nat.floor ρ) f Set.univ z := by
  obtain ⟨τ, hτ, hfloorτ⟩ := Real.exists_between_self_and_floor_add_one_same_floor hρ
  obtain ⟨C, _, hC⟩ := horder.exists_bound (sub_pos.mpr hτ)
  have hC' : ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ τ) := by
    simpa only [add_sub_cancel] using hC
  simpa only [hfloorτ] using
    hadamard_factorization_of_growth (hρ.trans hτ.le) horder.differentiable hnot hC'

/-- Reindexed form of `hadamard_factorization_of_order` along an equivalence
`e : ι ≃ DivisorZeroIndex₀ f Set.univ` (supporting arbitrary finite or countably infinite zero
sets). -/
theorem hadamard_factorization_of_order_reindex {ι : Type*} {f : ℂ → ℂ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hnot : ∃ z : ℂ, f z ≠ 0) (horder : EntireOfOrderAtMost ρ f)
    (e : ι ≃ DivisorZeroIndex₀ f Set.univ) :
    ∃ P : Polynomial ℂ, P.degree ≤ Nat.floor ρ ∧ ∀ z : ℂ,
      f z = Complex.exp (Polynomial.eval z P) * z ^ analyticOrderNatAt f 0 *
        ∏' i : ι, weierstrassFactor (Nat.floor ρ) (z / (e i).val) := by
  obtain ⟨P, hdeg, hfac⟩ := hadamard_factorization_of_order hρ hnot horder
  refine ⟨P, hdeg, fun z => ?_⟩
  simpa only [divisorCanonicalProduct_eq_tprod_of_equiv (Nat.floor ρ) f Set.univ e z] using hfac z

/-- Sequence-indexed form of `hadamard_factorization_of_order` in terms of
`Cslib.ForMathlib.Complex.canonicalProduct`. Because `e : ℕ ≃ DivisorZeroIndex₀ f Set.univ`
enumerates the nonzero zeros (counted with multiplicity) by `ℕ`, this corollary applies when `f`
has countably infinitely many nonzero zeros; for finite zero sets use
`hadamard_factorization_of_order` or `hadamard_factorization_of_order_reindex`. -/
theorem hadamard_factorization_of_order_sequence {f : ℂ → ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hnot : ∃ z : ℂ, f z ≠ 0) (horder : EntireOfOrderAtMost ρ f)
    (e : ℕ ≃ DivisorZeroIndex₀ f Set.univ) :
    ∃ P : Polynomial ℂ, P.degree ≤ Nat.floor ρ ∧ ∀ z : ℂ,
      f z = Complex.exp (Polynomial.eval z P) * z ^ analyticOrderNatAt f 0 *
        canonicalProduct (Nat.floor ρ) (fun n : ℕ => (e n).val) z := by
  obtain ⟨P, hdeg, hfac⟩ := hadamard_factorization_of_order_reindex hρ hnot horder e
  refine ⟨P, hdeg, fun z => ?_⟩
  simpa only [canonicalProduct_def] using hfac z

/-- Centered finite-order Hadamard factorization around an arbitrary point `c : ℂ`, derived by
applying `hadamard_factorization_of_order` to `w ↦ f (w + c)`. -/
theorem hadamard_factorization_of_order_centered {f : ℂ → ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (c : ℂ) (hnot : ∃ z : ℂ, f z ≠ 0) (horder : EntireOfOrderAtMost ρ f) :
    ∃ P : Polynomial ℂ, P.degree ≤ Nat.floor ρ ∧ ∀ z : ℂ,
      f z = Complex.exp (Polynomial.eval (z - c) P) * (z - c) ^ analyticOrderNatAt f c *
        divisorCanonicalProduct (Nat.floor ρ) (fun w : ℂ => f (w + c)) Set.univ (z - c) := by
  let g : ℂ → ℂ := fun w => f (w + c)
  have hnot_g : ∃ w : ℂ, g w ≠ 0 :=
    let ⟨z, hz⟩ := hnot
    ⟨z - c, by simpa only [g, sub_add_cancel] using hz⟩
  obtain ⟨P, hdeg, hfac⟩ := hadamard_factorization_of_order hρ hnot_g (horder.comp_add_const c)
  refine ⟨P, hdeg, fun z => ?_⟩
  have h := hfac (z - c)
  rw [analyticOrderNatAt_comp_add_const f c] at h
  simpa only [g, sub_add_cancel] using h

/-- Reindexed centered finite-order Hadamard factorization along
`e : ι ≃ DivisorZeroIndex₀ (fun w => f (w + c)) Set.univ` (for finite or countably infinite
centered zero sets). -/
theorem hadamard_factorization_of_order_centered_reindex {ι : Type*} {f : ℂ → ℂ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (c : ℂ) (hnot : ∃ z : ℂ, f z ≠ 0) (horder : EntireOfOrderAtMost ρ f)
    (e : ι ≃ DivisorZeroIndex₀ (fun w : ℂ => f (w + c)) Set.univ) :
    ∃ P : Polynomial ℂ, P.degree ≤ Nat.floor ρ ∧ ∀ z : ℂ,
      f z = Complex.exp (Polynomial.eval (z - c) P) * (z - c) ^ analyticOrderNatAt f c *
        ∏' i : ι, weierstrassFactor (Nat.floor ρ) ((z - c) / (e i).val) := by
  obtain ⟨P, hdeg, hfac⟩ := hadamard_factorization_of_order_centered hρ c hnot horder
  refine ⟨P, hdeg, fun z => ?_⟩
  simpa only [divisorCanonicalProduct_eq_tprod_of_equiv (Nat.floor ρ)
    (fun w : ℂ => f (w + c)) Set.univ e (z - c)] using hfac z

/-- Sequence-indexed centered finite-order Hadamard factorization around `c : ℂ`. Assumes countably
infinitely many nonzero zeros away from `c` (`e : ℕ ≃ DivisorZeroIndex₀ ...`); for finite zero
sets use `hadamard_factorization_of_order_centered` or `_centered_reindex`. -/
theorem hadamard_factorization_of_order_centered_sequence {f : ℂ → ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (c : ℂ) (hnot : ∃ z : ℂ, f z ≠ 0) (horder : EntireOfOrderAtMost ρ f)
    (e : ℕ ≃ DivisorZeroIndex₀ (fun w : ℂ => f (w + c)) Set.univ) :
    ∃ P : Polynomial ℂ, P.degree ≤ Nat.floor ρ ∧ ∀ z : ℂ,
      f z = Complex.exp (Polynomial.eval (z - c) P) * (z - c) ^ analyticOrderNatAt f c *
        canonicalProduct (Nat.floor ρ) (fun n : ℕ => (e n).val) (z - c) := by
  obtain ⟨P, hdeg, hfac⟩ := hadamard_factorization_of_order_centered_reindex hρ c hnot horder e
  refine ⟨P, hdeg, fun z => ?_⟩
  simpa only [canonicalProduct_def] using hfac z

private example :
    EntireOfOrderAtMost 1 Complex.exp ∧
    EntireOfOrderAtMost 1 (fun z : ℂ => z * Complex.exp z) ∧
    ¬ EntireOfOrderAtMost 0 (fun z : ℂ => z * Complex.exp z) := by
  refine ⟨EntireOfOrderAtMost.of_norm_le_exp (ρ := 1) (C := 1) Complex.differentiable_exp
      fun z => ?_, ?_, fun h0 => ?_⟩
  · rw [Complex.norm_exp, Real.exp_le_exp, one_mul, Real.rpow_one]
    exact (Complex.re_le_norm z).trans (by linarith)
  · refine EntireOfOrderAtMost.of_norm_le_exp (ρ := 1) (C := 2)
      (differentiable_id.mul Complex.differentiable_exp) fun z => ?_
    have hnorm : ‖z‖ ≤ Real.exp ‖z‖ := by linarith [Real.add_one_le_exp ‖z‖]
    calc ‖z * Complex.exp z‖ = ‖z‖ * Real.exp z.re := by rw [norm_mul, Complex.norm_exp]
      _ ≤ Real.exp ‖z‖ * Real.exp ‖z‖ :=
          mul_le_mul hnorm (Real.exp_le_exp.mpr (Complex.re_le_norm z)) (Real.exp_pos _).le
            (Real.exp_pos _).le
      _ ≤ Real.exp (2 * (1 + ‖z‖) ^ (1 : ℝ)) := by
          rw [← Real.exp_add, Real.exp_le_exp, Real.rpow_one]
          linarith
  · obtain ⟨C, hC, hbound⟩ := ((entireOfOrderAtMost_iff 0 _).mp h0).2 (1 / 2) (by norm_num)
    have htend : Filter.Tendsto (fun R : ℝ => R - C * (1 + R) ^ (1 / 2 : ℝ)) Filter.atTop
        Filter.atTop := by
      have : ∀ᶠ R : ℝ in Filter.atTop, (1 : ℝ) ≤ R := Filter.eventually_ge_atTop 1
      have hr : Filter.Tendsto (fun R : ℝ => R ^ (1 / 2 : ℝ) * (R ^ (1 / 2 : ℝ) - C * 2))
          Filter.atTop Filter.atTop :=
        (tendsto_rpow_atTop (by norm_num)).atTop_mul_atTop₀ <| by
          simpa only [sub_eq_add_neg] using
            Filter.tendsto_atTop_add_const_right Filter.atTop (-(C * 2))
              (tendsto_rpow_atTop (by norm_num))
      refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hr
      filter_upwards [this] with R hR
      have h1R : 1 + R ≤ 2 * R := by linarith
      have hsqrt : (1 + R) ^ (1 / 2 : ℝ) ≤ 2 * R ^ (1 / 2 : ℝ) := by
        calc (1 + R) ^ (1 / 2 : ℝ) ≤ (2 * R) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (by linarith) h1R (by norm_num)
          _ = (2 : ℝ) ^ (1 / 2 : ℝ) * R ^ (1 / 2 : ℝ) :=
              Real.mul_rpow (by norm_num) (by linarith)
          _ ≤ 2 * R ^ (1 / 2 : ℝ) := by
              gcongr
              exact Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
      have hsq : R ^ (1 / 2 : ℝ) * R ^ (1 / 2 : ℝ) = R := by
        rw [← Real.rpow_add (by linarith)]; norm_num
      nlinarith [hsq]
    obtain ⟨R, hR1, hRpos⟩ := ((Filter.eventually_ge_atTop (1 : ℝ)).and
      (htend.eventually_gt_atTop 0)).exists
    have hle := hbound (R : ℂ)
    have hnormR : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hleft : Real.exp R ≤ ‖(R : ℂ) * Complex.exp (R : ℂ)‖ := by
      rw [norm_mul, Complex.norm_exp, hnormR, Complex.ofReal_re]
      exact le_mul_of_one_le_left (Real.exp_pos _).le hR1
    have hright : Real.exp R ≤ Real.exp (C * (1 + R) ^ (1 / 2 : ℝ)) := by
      simpa only [zero_add, hnormR] using hleft.trans hle
    rw [Real.exp_le_exp] at hright
    linarith

private example :
    ∃ P : Polynomial ℂ, P.degree ≤ Nat.floor (0 : ℝ) ∧ ∀ z : ℂ,
      (z - 1) ^ 2 = Complex.exp (Polynomial.eval (z - 1) P) *
        (z - 1) ^ analyticOrderNatAt (fun w : ℂ => (w - 1) ^ 2) 1 *
        divisorCanonicalProduct (Nat.floor (0 : ℝ)) (fun w : ℂ => ((w + 1) - 1) ^ 2) Set.univ
          (z - 1) := by
  have horder : EntireOfOrderAtMost 0 (fun w : ℂ => (w - 1) ^ 2) := by
    refine (entireOfOrderAtMost_iff 0 _).mpr
      ⟨(differentiable_id.sub_const 1).pow 2, fun ε hε => ?_⟩
    obtain ⟨C, hC, hCbound⟩ : ∃ C > 0, ∀ r : ℝ, 0 ≤ r → r ^ 2 ≤ Real.exp (C * r ^ ε) :=
      ⟨2 / ε, div_pos two_pos hε, fun r hr => Real.sq_le_exp_const_mul_rpow hε hr⟩
    refine ⟨C, hC, fun z => ?_⟩
    have hz : ‖(z - 1) ^ 2‖ ≤ (1 + ‖z‖) ^ 2 := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le z 1).trans_eq (by rw [norm_one, add_comm])) 2
    simpa only [zero_add] using hz.trans (hCbound (1 + ‖z‖) (by positivity))
  exact hadamard_factorization_of_order_centered le_rfl 1 ⟨0, by norm_num⟩ horder

end Cslib.ForMathlib.Complex
