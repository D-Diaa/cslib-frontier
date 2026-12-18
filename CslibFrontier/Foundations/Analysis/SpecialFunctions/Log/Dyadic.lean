/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dyadic estimates from logarithms

Elementary estimates for dyadic radii selected by `⌊Real.logb 2 x⌋₊`, used to decompose radial
growth bounds into summable geometric shells.

Adapted from `AlexKontorovich/PrimeNumberTheoremAnd` (commit
`471f10c8164d59ed782680c5cd5d884e632e43c9`, Apache-2.0; source module
`PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Log.Dyadic`). Compared with upstream,
`lt_two_pow_floor_logb_add_one` weakens `1 ≤ x` to `0 < x`, `dyadicShell_upper_bound` gives the
strict inequality `x < r0 * 2 ^ (k + 1)` for `0 < x`, `one_add_abs_two_mul_dyadicRadius_rpow_le`
allows `r0 = 0`, `tsum_inv_rpow_le_card_mul_of_lower_bound` weakens `0 < τ` to `0 ≤ τ` and drops
the derivable `ha_nonneg`, `dyadic_growth_mass_mul_inv_le_geometric` removes the redundant `+ 1`
padding on the trailing coefficient, and four single-use intermediate algebra lemmas are inlined.

## Main results

* `Cslib.ForMathlib.Real.two_pow_floor_logb_le`,
  `Cslib.ForMathlib.Real.lt_two_pow_floor_logb_add_one`: bracket `x` between consecutive powers of
  two using `⌊Real.logb 2 x⌋₊`.
* `Cslib.ForMathlib.Real.dyadicShell_lower_bound`,
  `Cslib.ForMathlib.Real.dyadicShell_upper_bound`: scaled dyadic shell bounds for `x` at index
  `k = ⌊Real.logb 2 (x / r0)⌋₊`.
* `Cslib.ForMathlib.Real.exists_nat_le_two_pow`,
  `Cslib.ForMathlib.Real.one_le_dyadicRadius_succ_of_inv_le_two_pow`: eventually passing any real
  threshold with dyadic scales.
* `Cslib.ForMathlib.Real.one_add_abs_two_mul_dyadicRadius_rpow_le`: bounds `(1 + |2 * R_k|) ^ ρ`
  by `(1 + 4 * r0) ^ ρ * (2 ^ ρ) ^ k`.
* `Cslib.ForMathlib.Real.tsum_inv_rpow_le_card_mul_of_lower_bound`: bounds a finite shell sum of
  `a x⁻¹ ^ τ` by `card * R⁻¹ ^ τ`.
* `Cslib.ForMathlib.Real.inv_dyadicRadius_rpow_eq`,
  `Cslib.ForMathlib.Real.dyadic_growth_mass_mul_inv_le_geometric`,
  `Cslib.ForMathlib.Real.two_geometric_shift_add`: geometric factorization and index shifting for
  dyadic shell majorants.
-/

public section

open Filter Real
open scoped BigOperators

namespace Cslib.ForMathlib.Real

/-- The dyadic lower endpoint `(2 : ℝ) ^ ⌊Real.logb 2 x⌋₊` is at most `x` for `1 ≤ x`. -/
theorem two_pow_floor_logb_le {x : ℝ} (hx : 1 ≤ x) :
    (2 : ℝ) ^ (⌊logb 2 x⌋₊ : ℝ) ≤ x :=
  (le_logb_iff_rpow_le one_lt_two (by linarith)).1 <| Nat.floor_le (logb_nonneg one_lt_two hx)

/-- Every `0 < x` lies strictly below `(2 : ℝ) ^ (⌊Real.logb 2 x⌋₊ + 1)`. -/
theorem lt_two_pow_floor_logb_add_one {x : ℝ} (hx : 0 < x) :
    x < (2 : ℝ) ^ ((⌊logb 2 x⌋₊ : ℝ) + 1) :=
  (logb_lt_iff_lt_rpow one_lt_two hx).1 <| Nat.lt_floor_add_one (logb 2 x)

/-- If `0 < r0`, `r0 ≤ x`, and `⌊Real.logb 2 (x / r0)⌋₊ = k`, then `r0 * 2 ^ k ≤ x`. -/
theorem dyadicShell_lower_bound {r0 x : ℝ} {k : ℕ} (hr0 : 0 < r0) (hx : r0 ≤ x)
    (hk : ⌊logb 2 (x / r0)⌋₊ = k) : r0 * (2 : ℝ) ^ (k : ℝ) ≤ x := by
  have hle : (2 : ℝ) ^ (k : ℝ) ≤ x / r0 := hk ▸ two_pow_floor_logb_le ((one_le_div hr0).2 hx)
  exact (le_div_iff₀' hr0).1 hle

/-- If `0 < r0`, `0 < x`, and `⌊Real.logb 2 (x / r0)⌋₊ = k`, then `x < r0 * 2 ^ (k + 1)`. -/
theorem dyadicShell_upper_bound {r0 x : ℝ} {k : ℕ} (hr0 : 0 < r0) (hx : 0 < x)
    (hk : ⌊logb 2 (x / r0)⌋₊ = k) : x < r0 * (2 : ℝ) ^ ((k : ℝ) + 1) := by
  have hlt : x / r0 < (2 : ℝ) ^ ((k : ℝ) + 1) :=
    hk ▸ lt_two_pow_floor_logb_add_one (div_pos hx hr0)
  exact (div_lt_iff₀' hr0).1 hlt

/-- Some dyadic scale lies above any prescribed real bound. -/
theorem exists_nat_le_two_pow (A : ℝ) : ∃ k0 : ℕ, ∀ n ≥ k0, A ≤ (2 : ℝ) ^ n :=
  eventually_atTop.1 <| (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop A

/-- Once `(2 : ℝ) ^ (kk + 1) ≥ 1 / r0`, the upper dyadic endpoint `r0 * 2 ^ (kk + 1)` is at least
`1`. -/
theorem one_le_dyadicRadius_succ_of_inv_le_two_pow {r0 : ℝ} {k0 kk : ℕ} (hr0 : 0 < r0)
    (hk0 : ∀ n ≥ k0, (1 / r0 : ℝ) ≤ (2 : ℝ) ^ n) (hkk : k0 ≤ kk + 1) :
    (1 : ℝ) ≤ r0 * (2 : ℝ) ^ ((kk : ℝ) + 1) := by
  have hpow : (1 / r0 : ℝ) ≤ (2 : ℝ) ^ ((kk : ℝ) + 1) := by
    rw [show (kk : ℝ) + 1 = ((kk + 1 : ℕ) : ℝ) from (Nat.cast_succ kk).symm, rpow_natCast]
    exact hk0 (kk + 1) hkk
  rw [one_div] at hpow
  exact (inv_le_iff_one_le_mul₀' hr0).1 hpow

/-- A dyadic radius `r0 * 2 ^ (k + 1)` obeys `(1 + |2 * R_k|) ^ ρ ≤ (1 + 4 * r0) ^ ρ * (2 ^ ρ) ^ k`
for `0 ≤ r0` and `0 ≤ ρ`. -/
theorem one_add_abs_two_mul_dyadicRadius_rpow_le {r0 ρ : ℝ} (k : ℕ)
    (hr0 : 0 ≤ r0) (hρ : 0 ≤ ρ) :
    (1 + |2 * (r0 * (2 : ℝ) ^ ((k : ℝ) + 1))|) ^ ρ ≤
      (1 + 4 * r0) ^ ρ * ((2 : ℝ) ^ ρ) ^ k := by
  have hbase : 1 + |2 * (r0 * (2 : ℝ) ^ ((k : ℝ) + 1))| ≤ (1 + 4 * r0) * (2 : ℝ) ^ (k : ℝ) := by
    rw [abs_of_nonneg (by positivity), rpow_add two_pos, rpow_one]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k : ℝ) := by
      rw [rpow_natCast]
      exact one_le_pow₀ one_le_two
    linarith
  calc (1 + |2 * (r0 * (2 : ℝ) ^ ((k : ℝ) + 1))|) ^ ρ
      ≤ ((1 + 4 * r0) * (2 : ℝ) ^ (k : ℝ)) ^ ρ := rpow_le_rpow (by positivity) hbase hρ
    _ = (1 + 4 * r0) ^ ρ * ((2 : ℝ) ^ (k : ℝ)) ^ ρ := mul_rpow (by positivity) (by positivity)
    _ = (1 + 4 * r0) ^ ρ * ((2 : ℝ) ^ ρ) ^ k := by
        rw [rpow_natCast, ← rpow_natCast ((2 : ℝ) ^ ρ), ← rpow_mul two_pos.le, mul_comm ρ,
          rpow_mul two_pos.le, rpow_natCast]

/-- A finite shell whose radii satisfy `R ≤ a x` (`0 < R`) contributes at most
`Fintype.card α * R⁻¹ ^ τ` to the inverse-power sum for `0 ≤ τ`. -/
theorem tsum_inv_rpow_le_card_mul_of_lower_bound {α : Type*} [Fintype α] {a : α → ℝ}
    {R τ : ℝ} (hR : 0 < R) (hτ : 0 ≤ τ) (ha_lower : ∀ x, R ≤ a x) :
    (∑' x : α, (a x)⁻¹ ^ τ) ≤ (Fintype.card α : ℝ) * (R⁻¹ ^ τ) := by
  rw [tsum_fintype]
  have hsum : ∑ x : α, (a x)⁻¹ ^ τ ≤ ∑ _x : α, R⁻¹ ^ τ :=
    Finset.sum_le_sum fun x _ =>
      rpow_le_rpow (inv_nonneg.2 (hR.le.trans (ha_lower x))) (inv_anti₀ hR (ha_lower x)) hτ
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hsum

/-- Inverse powers of dyadic radii split into the initial radius factor and a geometric term. -/
theorem inv_dyadicRadius_rpow_eq (r0 τ : ℝ) (k : ℕ) (hr0 : 0 ≤ r0) :
    (r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ = (r0⁻¹ : ℝ) ^ τ * ((2 : ℝ) ^ (-τ)) ^ k := by
  rw [← rpow_neg_eq_inv_rpow, mul_rpow hr0 (by positivity), rpow_neg_eq_inv_rpow,
    ← rpow_mul two_pos.le, mul_comm (k : ℝ), rpow_mul two_pos.le, rpow_natCast]

/-- Turn a dyadic shell mass bound into a sum of two geometric terms with ratios `2 ^ (ρ - τ)` and
`2 ^ (-τ)`. -/
theorem dyadic_growth_mass_mul_inv_le_geometric {C L M X T Ctrail r0 ρ τ : ℝ} {k : ℕ}
    (hL : 0 < L) (hC : 0 ≤ C) (hr0 : 0 ≤ r0)
    (hX : X ≤ M * ((2 : ℝ) ^ ρ) ^ k)
    (hT : T ≤ ((C * X + Ctrail) / L) * ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ)) :
    T ≤ (((C / L) * M) * (r0⁻¹ : ℝ) ^ τ) * ((2 : ℝ) ^ (ρ - τ)) ^ k +
        ((Ctrail / L) * (r0⁻¹ : ℝ) ^ τ) * ((2 : ℝ) ^ (-τ)) ^ k := by
  have hstep : T ≤ ((C * (M * ((2 : ℝ) ^ ρ) ^ k) + Ctrail) / L) *
      ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ) :=
    hT.trans <| mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (add_le_add_left (mul_le_mul_of_nonneg_left hX hC) Ctrail) hL.le)
      (by positivity)
  have hsub : ((2 : ℝ) ^ (ρ - τ)) ^ k = ((2 : ℝ) ^ ρ) ^ k * ((2 : ℝ) ^ (-τ)) ^ k := by
    rw [rpow_sub two_pos, div_eq_mul_inv, ← rpow_neg two_pos.le, mul_pow]
  rw [inv_dyadicRadius_rpow_eq r0 τ k hr0] at hstep
  rw [hsub]
  exact hstep.trans_eq (by ring)

/-- Shift a sum of two geometric terms by an index offset `k0`. -/
theorem two_geometric_shift_add (A B q qσ : ℝ) (k k0 : ℕ) :
    A * q ^ (k + k0) + B * qσ ^ (k + k0) =
      (A * q ^ k0) * q ^ k + (B * qσ ^ k0) * qσ ^ k := by
  rw [pow_add, pow_add]
  ring

private example : (1 / 2 : ℝ) < (2 : ℝ) ^ ((⌊logb 2 (1 / 2 : ℝ)⌋₊ : ℝ) + 1) :=
  lt_two_pow_floor_logb_add_one (by norm_num)

private example : (1 + |2 * ((0 : ℝ) * (2 : ℝ) ^ (((3 : ℕ) : ℝ) + 1))|) ^ (2 : ℝ) ≤
    (1 + 4 * 0) ^ (2 : ℝ) * ((2 : ℝ) ^ (2 : ℝ)) ^ 3 :=
  one_add_abs_two_mul_dyadicRadius_rpow_le (r0 := 0) (ρ := 2) 3 le_rfl (by norm_num)

end Cslib.ForMathlib.Real
