/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Structural barriers for binary row-subset correlation and Hadamard row powers

This module proves two unconditional matrix theorems accompanying the Krawtchouk fiber-collision
rigidity bounds:

* **Welch correlation floor** ([Welch1974], p. 398): for every binary matrix
  `M : Matrix ι ι (ZMod 2)` with `N = |ι| ≥ 4` and every `2 ≤ w ≤ N / 2`, there exists a row
  subset `U ⊆ univ` with `2 ≤ #U ≤ 2 * w` whose normalized `±1` correlation satisfies
  `rowCorr M U ^ 2 ≥ (C(N, w) - N) / (N * (C(N, w) - 1)) ≥ (N - 3) / (N * (N + 1))`.
* **`d`-fold row Hadamard power scaling** (original formalization): for `hadamardRowPower L d`,
  proves the exact binary rank bound
  `rank (hadamardRowPower L d) ≤ ∑_{j=1}^{min(r, d)} C(r, j) ≤ C(r + d - 1, d)` and the Hamming
  error union bound
  `diffCount (hadamardRowPower M d) (hadamardRowPower L d) ≤ d * N^{d - 1} * diffCount M L`.

Note on [DvirEdelman2019]: every matrix of the form `M[x, y] = f(x + y)` over `𝔽_q^n` (including
the Cauchy-trace family `Matrix.cauchyTraceMatrix p F`) admits rank `≤ N^{1 - ε}` after modifying
at most `N^δ` entries **per row** (`≤ N^{1 + δ}` total entries), so such matrices are not
Valiant-rigid. Valiant linear-rank rigidity `R_M(ε N) > N^{1+δ}`, `PH^{cc}` separation, and
`P ≠ NP` remain open.

## Main definitions

* `Cslib.KrawtchoukRigidity.rowCorr`: normalized binary row-subset correlation
  `(1 / N) * ∑ y, (-1) ^ (∑ x ∈ U, (M x y).val)`.
* `Cslib.KrawtchoukRigidity.hadamardRowPower`: `d`-fold entrywise row Hadamard power
  `M^{(d)}[(x₁, ..., x_d), y] = ∏ j, M (x j) y`.

## Main results

* `Cslib.KrawtchoukRigidity.welch_rowCorr_floor`: unconditional correlation floor ([Welch1974]).
* `Cslib.KrawtchoukRigidity.rank_hadamardRowPower_le`: binary symmetric-power rank bound.
* `Cslib.KrawtchoukRigidity.rank_hadamardRowPower_le_choose`: combined `C(r + d - 1, d)` bound.
* `Cslib.KrawtchoukRigidity.diffCount_hadamardRowPower_le`: Hamming error union bound.

## References

* [Z. Dvir and B. L. Edelman, *Matrix rigidity and the Croot--Lev--Pach lemma*][DvirEdelman2019]
* [L. R. Welch, *Lower bounds on the maximum cross correlation of signals*][Welch1974]
-/

public section

namespace Cslib.KrawtchoukRigidity

open Finset Matrix

/-! ### Unconditional Welch (1974) correlation floor -/

/-- Normalized `±1` correlation of a binary row subset `U`:
`(1 / |ι|) * ∑ y, (-1) ^ (∑ x ∈ U, (M x y).val)`. -/
@[expose] noncomputable def rowCorr {ι : Type*} [Fintype ι]
    (M : Matrix ι ι (ZMod 2)) (U : Finset ι) : ℝ :=
  (∑ y : ι, (-1 : ℝ) ^ (∑ x ∈ U, (M x y).val)) / (Fintype.card ι : ℝ)

private theorem neg_one_pow_sum_val_mul {ι : Type*} [DecidableEq ι]
    (f : ι → ZMod 2) (W₁ W₂ : Finset ι) :
    (-1 : ℝ) ^ (∑ x ∈ W₁, (f x).val) * (-1 : ℝ) ^ (∑ x ∈ W₂, (f x).val) =
      (-1 : ℝ) ^ (∑ x ∈ symmDiff W₁ W₂, (f x).val) := by
  rw [← pow_add]
  have h1 : ∑ x ∈ W₁, (f x).val =
      ∑ x ∈ W₁ \ W₂, (f x).val + ∑ x ∈ W₁ ∩ W₂, (f x).val := by
    rw [← sum_union (disjoint_sdiff_inter W₁ W₂), sdiff_union_inter]
  have h2 : ∑ x ∈ W₂, (f x).val =
      ∑ x ∈ W₂ \ W₁, (f x).val + ∑ x ∈ W₁ ∩ W₂, (f x).val := by
    rw [inter_comm W₁ W₂, ← sum_union (disjoint_sdiff_inter W₂ W₁), sdiff_union_inter]
  have hsd : ∑ x ∈ symmDiff W₁ W₂, (f x).val =
      ∑ x ∈ W₁ \ W₂, (f x).val + ∑ x ∈ W₂ \ W₁, (f x).val := by
    rw [Finset.symmDiff_def, sum_union (disjoint_sdiff_sdiff)]
  rw [h1, h2, hsd]
  have hadd :
      (∑ x ∈ W₁ \ W₂, (f x).val + ∑ x ∈ W₁ ∩ W₂, (f x).val) +
        (∑ x ∈ W₂ \ W₁, (f x).val + ∑ x ∈ W₁ ∩ W₂, (f x).val) =
      (∑ x ∈ W₁ \ W₂, (f x).val + ∑ x ∈ W₂ \ W₁, (f x).val) +
        2 * ∑ x ∈ W₁ ∩ W₂, (f x).val := by ring
  rw [hadd, pow_add, pow_mul]
  norm_num

private theorem card_symmDiff_bounds_of_powersetCard {ι : Type*} [DecidableEq ι]
    {W₁ W₂ : Finset ι} {w : ℕ} (h1 : #W₁ = w) (h2 : #W₂ = w) (hne : W₁ ≠ W₂) :
    2 ≤ #(symmDiff W₁ W₂) ∧ #(symmDiff W₁ W₂) ≤ 2 * w := by
  have hcard : #(symmDiff W₁ W₂) = #(W₁ \ W₂) + #(W₂ \ W₁) := by
    rw [Finset.symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff]
  have ha := card_sdiff_add_card_inter W₁ W₂
  have hb := card_sdiff_add_card_inter W₂ W₁
  rw [inter_comm] at hb
  have hdiff_eq : #(W₁ \ W₂) = #(W₂ \ W₁) := by omega
  have hpos : 1 ≤ #(W₁ \ W₂) := by
    by_contra h0
    have hz : #(W₁ \ W₂) = 0 := by omega
    have hsub : W₁ ⊆ W₂ := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hz)
    exact hne (eq_of_subset_of_card_le hsub (by omega))
  omega

/-- Monotonicity of binomial coefficients up to the midpoint: `N.choose 2 ≤ N.choose w` for
`2 ≤ w` and `2 * w ≤ N`. -/
private theorem choose_two_le_choose {N w : ℕ} (hw2 : 2 ≤ w) (hwN : 2 * w ≤ N) :
    N.choose 2 ≤ N.choose w := by
  induction w with
  | zero => omega
  | succ k ih =>
      rcases eq_or_lt_of_le hw2 with heq | hlt
      · cases heq; exact le_refl _
      · have hk2 : 2 ≤ k := by omega
        have hstep : N.choose k ≤ N.choose (k + 1) := by
          have hid := Nat.choose_succ_right_eq N k
          have hle : k + 1 ≤ N - k := by omega
          have hmul : (k + 1) * N.choose k ≤ (k + 1) * N.choose (k + 1) := by
            calc (k + 1) * N.choose k
                ≤ (N - k) * N.choose k := Nat.mul_le_mul_right _ hle
              _ = N.choose k * (N - k) := Nat.mul_comm _ _
              _ = N.choose (k + 1) * (k + 1) := hid.symm
              _ = (k + 1) * N.choose (k + 1) := Nat.mul_comm _ _
          exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos k)
        exact (ih hk2 (by omega)).trans hstep

/-- Algebraic monotonicity step for Welch's floor: for `N ≥ 4` and `2 ≤ w ≤ N / 2`,
`(N - 3) / (N * (N + 1)) ≤ (C(N, w) - N) / (N * (C(N, w) - 1))`. -/
theorem welch_ratio_ge_floor {N w : ℕ} (hN : 4 ≤ N) (hw2 : 2 ≤ w) (hwN : 2 * w ≤ N) :
    ((N : ℝ) - 3) / ((N : ℝ) * ((N : ℝ) + 1)) ≤
      ((N.choose w : ℝ) - (N : ℝ)) / ((N : ℝ) * ((N.choose w : ℝ) - 1)) := by
  have hch_ge : N.choose 2 ≤ N.choose w := choose_two_le_choose hw2 hwN
  have hch2 : 2 * N.choose 2 = N * (N - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self N).two_dvd
  have hch_gt_N : N < N.choose w := by
    have h3 : N * 3 ≤ N * (N - 1) := Nat.mul_le_mul_left N (by omega)
    omega
  have hchR_ge : (N : ℝ) * ((N : ℝ) - 1) / 2 ≤ (N.choose w : ℝ) := by
    have h1 : (N.choose 2 : ℝ) ≤ (N.choose w : ℝ) := Nat.cast_le.mpr hch_ge
    have h2 : (2 : ℝ) * (N.choose 2 : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
      have hc : ((2 * N.choose 2 : ℕ) : ℝ) = ((N * (N - 1) : ℕ) : ℝ) := congrArg Nat.cast hch2
      push_cast at hc
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at hc
      exact hc
    linarith
  have hNpos : (0 : ℝ) < N := by positivity
  have hm1_pos : (0 : ℝ) < (N.choose w : ℝ) - 1 := by
    have h1 : (N : ℝ) < (N.choose w : ℝ) := Nat.cast_lt.mpr hch_gt_N
    have h2 : (4 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
    linarith
  set m : ℝ := (N.choose w : ℝ)
  set m₂ : ℝ := (N : ℝ) * ((N : ℝ) - 1) / 2
  have hm₂_gt : (N : ℝ) < m₂ := by
    have hNR : (4 : ℝ) ≤ N := Nat.cast_le.mpr hN
    simp only [m₂]; nlinarith
  have hm₂_1_pos : (0 : ℝ) < m₂ - 1 := by
    have hNR : (4 : ℝ) ≤ N := Nat.cast_le.mpr hN
    linarith
  have hmono : (m₂ - (N : ℝ)) / ((N : ℝ) * (m₂ - 1)) ≤ (m - (N : ℝ)) / ((N : ℝ) * (m - 1)) := by
    rw [div_le_div_iff₀ (mul_pos hNpos hm₂_1_pos) (mul_pos hNpos hm1_pos)]
    have hNR : (4 : ℝ) ≤ N := Nat.cast_le.mpr hN
    have hdiff : (m - (N : ℝ)) * ((N : ℝ) * (m₂ - 1)) -
        (m₂ - (N : ℝ)) * ((N : ℝ) * (m - 1)) =
        (N : ℝ) * ((N : ℝ) - 1) * (m - m₂) := by ring
    have hnn : (0 : ℝ) ≤ (N : ℝ) * ((N : ℝ) - 1) * (m - m₂) :=
      mul_nonneg (by nlinarith) (sub_nonneg.mpr hchR_ge)
    linarith
  refine le_trans ?_ hmono
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by
    have hNR : (4 : ℝ) ≤ N := Nat.cast_le.mpr hN
    linarith
  rw [div_le_div_iff₀ (mul_pos hNpos hN1_pos) (mul_pos hNpos hm₂_1_pos)]
  have hNR : (4 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hdiff : (m₂ - (N : ℝ)) * ((N : ℝ) * ((N : ℝ) + 1)) -
      ((N : ℝ) - 3) * ((N : ℝ) * (m₂ - 1)) =
      (N : ℝ) * ((N : ℝ) - 3) * ((N : ℝ) + 1) := by
    simp only [m₂]; ring
  have hnn : (0 : ℝ) ≤ (N : ℝ) * ((N : ℝ) - 3) * ((N : ℝ) + 1) := by
    have h1 : (0 : ℝ) ≤ (N : ℝ) * ((N : ℝ) - 3) := by nlinarith
    exact mul_nonneg h1 hN1_pos.le
  linarith

/-- **Unconditional correlation floor** ([Welch1974], p. 398, specialized to `±1` vectors induced
by `w`-row subsets). For every binary matrix `M : Matrix ι ι (ZMod 2)` with `N = |ι| ≥ 4` and every
integer `2 ≤ w ≤ N / 2`, there exists a subset `U ⊆ univ` with `2 ≤ #U ≤ 2 * w` such that
`rowCorr M U ^ 2 ≥ (C(N, w) - N) / (N * (C(N, w) - 1)) ≥ (N - 3) / (N * (N + 1))`. -/
theorem welch_rowCorr_floor {ι : Type*} [Fintype ι]
    (M : Matrix ι ι (ZMod 2)) {w : ℕ}
    (hN : 4 ≤ Fintype.card ι) (hw2 : 2 ≤ w) (hwN : 2 * w ≤ Fintype.card ι) :
    ∃ U : Finset ι, 2 ≤ #U ∧ #U ≤ 2 * w ∧
      ((Fintype.card ι).choose w - (Fintype.card ι : ℝ)) /
          ((Fintype.card ι : ℝ) * ((Fintype.card ι).choose w - 1)) ≤
        rowCorr M U ^ 2 ∧
      ((Fintype.card ι : ℝ) - 3) / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1)) ≤
        rowCorr M U ^ 2 := by
  classical
  set N : ℕ := Fintype.card ι
  let 𝒲 : Finset (Finset ι) := univ.powersetCard w
  have h𝒲_card : #𝒲 = N.choose w := by rw [card_powersetCard, card_univ]
  have hch_ge : N.choose 2 ≤ N.choose w := choose_two_le_choose hw2 hwN
  have hch2 : 2 * N.choose 2 = N * (N - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self N).two_dvd
  have hch_gt_N : N < N.choose w := by
    have h3 : N * 3 ≤ N * (N - 1) := Nat.mul_le_mul_left N (by omega)
    omega
  have hm_ge2 : 2 ≤ #𝒲 := by omega
  let H : Finset ι → ι → ℝ := fun W y => (-1 : ℝ) ^ (∑ x ∈ W, (M x y).val)
  have hH_sq (W : Finset ι) (y : ι) : H W y * H W y = 1 := by
    simp only [H, ← pow_add, ← two_mul, pow_mul]; norm_num
  -- Trace identity: `∑_{W, W'} ⟨H W, H W'⟩² = ∑_{y, y'} (∑_W H W y * H W y')²`.
  have hswap :
      ∑ W₁ ∈ 𝒲, ∑ W₂ ∈ 𝒲, (∑ y : ι, H W₁ y * H W₂ y) ^ 2 =
        ∑ y₁ : ι, ∑ y₂ : ι, (∑ W ∈ 𝒲, H W y₁ * H W y₂) ^ 2 := by
    have hlhs :
        ∑ W₁ ∈ 𝒲, ∑ W₂ ∈ 𝒲, (∑ y : ι, H W₁ y * H W₂ y) ^ 2 =
          ∑ W₁ ∈ 𝒲, ∑ W₂ ∈ 𝒲, ∑ y₁ : ι, ∑ y₂ : ι,
            H W₁ y₁ * H W₂ y₁ * (H W₁ y₂ * H W₂ y₂) := by
      refine sum_congr rfl fun W₁ _ => sum_congr rfl fun W₂ _ => ?_
      rw [sq, sum_mul]
      exact sum_congr rfl fun y₁ _ => mul_sum _ _ _
    have hrhs :
        ∑ y₁ : ι, ∑ y₂ : ι, (∑ W ∈ 𝒲, H W y₁ * H W y₂) ^ 2 =
          ∑ y₁ : ι, ∑ y₂ : ι, ∑ W₁ ∈ 𝒲, ∑ W₂ ∈ 𝒲,
            H W₁ y₁ * H W₁ y₂ * (H W₂ y₁ * H W₂ y₂) := by
      refine sum_congr rfl fun y₁ _ => sum_congr rfl fun y₂ _ => ?_
      rw [sq, sum_mul]
      exact sum_congr rfl fun W₁ _ => mul_sum _ _ _
    rw [hlhs, hrhs]
    calc ∑ W₁ ∈ 𝒲, ∑ W₂ ∈ 𝒲, ∑ y₁ : ι, ∑ y₂ : ι, H W₁ y₁ * H W₂ y₁ * (H W₁ y₂ * H W₂ y₂)
        = ∑ W₁ ∈ 𝒲, ∑ y₁ : ι, ∑ W₂ ∈ 𝒲, ∑ y₂ : ι, H W₁ y₁ * H W₂ y₁ * (H W₁ y₂ * H W₂ y₂) :=
          sum_congr rfl fun _ _ => sum_comm
      _ = ∑ y₁ : ι, ∑ W₁ ∈ 𝒲, ∑ W₂ ∈ 𝒲, ∑ y₂ : ι, H W₁ y₁ * H W₂ y₁ * (H W₁ y₂ * H W₂ y₂) :=
          sum_comm
      _ = ∑ y₁ : ι, ∑ W₁ ∈ 𝒲, ∑ y₂ : ι, ∑ W₂ ∈ 𝒲, H W₁ y₁ * H W₂ y₁ * (H W₁ y₂ * H W₂ y₂) :=
          sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
      _ = ∑ y₁ : ι, ∑ y₂ : ι, ∑ W₁ ∈ 𝒲, ∑ W₂ ∈ 𝒲, H W₁ y₁ * H W₂ y₁ * (H W₁ y₂ * H W₂ y₂) :=
          sum_congr rfl fun _ _ => sum_comm
      _ = ∑ y₁ : ι, ∑ y₂ : ι, ∑ W₁ ∈ 𝒲, ∑ W₂ ∈ 𝒲, H W₁ y₁ * H W₁ y₂ * (H W₂ y₁ * H W₂ y₂) :=
          sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
            sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  -- Drop off-diagonal `(y₁, y₂)` terms and apply Cauchy–Schwarz on the diagonal `y₁ = y₂`.
  have hdiag_lb :
      ((#𝒲 : ℝ) ^ 2 * (N : ℝ)) ≤
        ∑ W₁ ∈ 𝒲, ∑ W₂ ∈ 𝒲, (∑ y : ι, H W₁ y * H W₂ y) ^ 2 := by
    rw [hswap]
    have hdrop : ∑ y : ι, (∑ W ∈ 𝒲, H W y * H W y) ^ 2 ≤
        ∑ y₁ : ι, ∑ y₂ : ι, (∑ W ∈ 𝒲, H W y₁ * H W y₂) ^ 2 :=
      sum_le_sum fun y₁ _ =>
        single_le_sum (f := fun y₂ => (∑ W ∈ 𝒲, H W y₁ * H W y₂) ^ 2)
          (fun y₂ _ => sq_nonneg _) (mem_univ y₁)
    refine le_trans ?_ hdrop
    simp_rw [hH_sq, sum_const, nsmul_eq_mul, mul_one]
    rw [card_univ, mul_comm]
  -- Subtract the `#𝒲` diagonal terms `W₁ = W₂` (each equal to `N²`).
  let offDiag : Finset (Finset ι × Finset ι) := (𝒲 ×ˢ 𝒲).filter fun p => p.1 ≠ p.2
  have hoff_card : #offDiag = #𝒲 * (#𝒲 - 1) := by
    have ht := card_filter_add_card_filter_not (s := 𝒲 ×ˢ 𝒲) (fun p => p.1 = p.2)
    have hdiag_card : #((𝒲 ×ˢ 𝒲).filter fun p => p.1 = p.2) = #𝒲 := by
      refine Finset.card_bij (fun p _ => p.1)
        (fun p hp => (mem_product.mp (mem_filter.mp hp).1).1)
        (fun p₁ hp₁ p₂ hp₂ h => Prod.ext h ((mem_filter.mp hp₁).2.symm.trans
          (h.trans (mem_filter.mp hp₂).2)))
        (fun W hW => ⟨(W, W), mem_filter.mpr ⟨mem_product.mpr ⟨hW, hW⟩, rfl⟩, rfl⟩)
    have hoff_eq : offDiag = (𝒲 ×ˢ 𝒲).filter fun p => ¬ p.1 = p.2 := rfl
    rw [← hoff_eq, hdiag_card, card_product] at ht
    have hmul : #𝒲 * #𝒲 = #𝒲 + #𝒲 * (#𝒲 - 1) := by
      calc #𝒲 * #𝒲 = #𝒲 * (1 + (#𝒲 - 1)) := by congr 1; omega
        _ = #𝒲 + #𝒲 * (#𝒲 - 1) := by ring
    omega
  have hoff_nonempty : offDiag.Nonempty :=
    card_pos.mp (by rw [hoff_card]; exact Nat.mul_pos (by omega) (by omega))
  have hsum_split :
      ∑ W₁ ∈ 𝒲, ∑ W₂ ∈ 𝒲, (∑ y : ι, H W₁ y * H W₂ y) ^ 2 =
        (#𝒲 : ℝ) * (N : ℝ) ^ 2 +
          ∑ p ∈ offDiag, (∑ y : ι, H p.1 y * H p.2 y) ^ 2 := by
    rw [← sum_product']
    have hsp := (sum_filter_add_sum_filter_not (s := 𝒲 ×ˢ 𝒲) (p := fun q => q.1 = q.2)
      (f := fun q => (∑ y : ι, H q.1 y * H q.2 y) ^ 2)).symm
    rw [hsp]
    congr 1
    have hval : ∀ q ∈ (𝒲 ×ˢ 𝒲).filter (fun q => q.1 = q.2),
        (∑ y : ι, H q.1 y * H q.2 y) ^ 2 = (N : ℝ) ^ 2 := by
      intro q hq
      rw [(mem_filter.mp hq).2]
      simp_rw [hH_sq, sum_const, card_univ, nsmul_eq_mul, mul_one]
      rfl
    rw [sum_congr rfl hval, sum_const, nsmul_eq_mul]
    congr 1
    exact_mod_cast (show #((𝒲 ×ˢ 𝒲).filter fun q => q.1 = q.2) = #𝒲 by
      refine Finset.card_bij (fun p _ => p.1)
        (fun p hp => (mem_product.mp (mem_filter.mp hp).1).1)
        (fun p₁ hp₁ p₂ hp₂ h => Prod.ext h ((mem_filter.mp hp₁).2.symm.trans
          (h.trans (mem_filter.mp hp₂).2)))
        (fun W hW => ⟨(W, W), mem_filter.mpr ⟨mem_product.mpr ⟨hW, hW⟩, rfl⟩, rfl⟩))
  -- Pigeonhole over `offDiag`.
  set thresh : ℝ := ((N.choose w : ℝ) - (N : ℝ)) / ((N : ℝ) * ((N.choose w : ℝ) - 1))
  have hex : ∃ p ∈ offDiag, thresh * (N : ℝ) ^ 2 ≤ (∑ y : ι, H p.1 y * H p.2 y) ^ 2 := by
    by_contra hall
    push Not at hall
    have hsum_lt :
        ∑ p ∈ offDiag, (∑ y : ι, H p.1 y * H p.2 y) ^ 2 <
          (#offDiag : ℝ) * (thresh * (N : ℝ) ^ 2) := by
      calc ∑ p ∈ offDiag, (∑ y : ι, H p.1 y * H p.2 y) ^ 2
          < ∑ _p ∈ offDiag, (thresh * (N : ℝ) ^ 2) := sum_lt_sum_of_nonempty hoff_nonempty hall
        _ = (#offDiag : ℝ) * (thresh * (N : ℝ) ^ 2) := by rw [sum_const, nsmul_eq_mul]
    have hNpos : (0 : ℝ) < N := by positivity
    have hm1_pos : (0 : ℝ) < (N.choose w : ℝ) - 1 := by
      have h1 : (N : ℝ) < (N.choose w : ℝ) := Nat.cast_lt.mpr hch_gt_N
      have h2 : (4 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
      linarith
    have hrhs_eq :
        (#offDiag : ℝ) * (thresh * (N : ℝ) ^ 2) =
          (#𝒲 : ℝ) ^ 2 * (N : ℝ) - (#𝒲 : ℝ) * (N : ℝ) ^ 2 := by
      rw [hoff_card, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ #𝒲), Nat.cast_one, h𝒲_card]
      simp only [thresh]
      field_simp [hNpos.ne', hm1_pos.ne']
    linarith [hdiag_lb, hsum_split, hsum_lt, hrhs_eq]
  obtain ⟨⟨W₁, W₂⟩, hp, hbound⟩ := hex
  dsimp only at hbound
  have hW₁ : #W₁ = w := (mem_powersetCard.mp (mem_product.mp (mem_filter.mp hp).1).1).2
  have hW₂ : #W₂ = w := (mem_powersetCard.mp (mem_product.mp (mem_filter.mp hp).1).2).2
  have hne : W₁ ≠ W₂ := (mem_filter.mp hp).2
  have ⟨hU2, hU2w⟩ := card_symmDiff_bounds_of_powersetCard hW₁ hW₂ hne
  have hcorr_bound : thresh ≤ rowCorr M (symmDiff W₁ W₂) ^ 2 := by
    have hNpos : (0 : ℝ) < N := by positivity
    have hsum : ∑ y : ι, H W₁ y * H W₂ y =
        ∑ y : ι, (-1 : ℝ) ^ (∑ x ∈ symmDiff W₁ W₂, (M x y).val) :=
      sum_congr rfl fun y _ => neg_one_pow_sum_val_mul (fun x => M x y) W₁ W₂
    have hcorr_eq :
        (∑ y : ι, H W₁ y * H W₂ y) ^ 2 = rowCorr M (symmDiff W₁ W₂) ^ 2 * (N : ℝ) ^ 2 := by
      rw [hsum, rowCorr, div_pow]
      change _ = _ / (N : ℝ) ^ 2 * (N : ℝ) ^ 2
      field_simp [hNpos.ne']
    rw [hcorr_eq] at hbound
    exact le_of_mul_le_mul_right hbound (sq_pos_of_pos hNpos)
  exact ⟨symmDiff W₁ W₂, hU2, hU2w, hcorr_bound,
    (welch_ratio_ge_floor hN hw2 hwN).trans hcorr_bound⟩

/-! ### `d`-fold row Hadamard power rank bound and error union bound -/

/-- The `d`-fold entrywise (Hadamard) row power `M^{(d)}[(x₁, ..., x_d), y] = ∏ j, M (x j) y`. -/
@[expose] def hadamardRowPower {ι : Type*} (M : Matrix ι ι (ZMod 2)) (d : ℕ) :
    Matrix (Fin d → ι) ι (ZMod 2) :=
  Matrix.of fun x y => ∏ j : Fin d, M (x j) y

/-- Over `ZMod 2`, every element is idempotent (`a ^ 2 = a`), so a product of a family
`∏ j : Fin d, v (f j)` depends only on the image `Finset.univ.image f`. -/
private theorem prod_eq_prod_image_zmod2 {α β : Type*} [Fintype α] [DecidableEq β]
    (f : α → β) (v : β → ZMod 2) :
    ∏ j : α, v (f j) = ∏ b ∈ univ.image f, v b := by
  classical
  have hfiber :
      ∏ j : α, v (f j) = ∏ b ∈ univ.image f, ∏ j ∈ univ.filter (fun j => f j = b), v b := by
    rw [← prod_fiberwise_of_maps_to (g := f) (fun j _ => mem_image_of_mem f (mem_univ j))]
    exact prod_congr rfl fun b _ => prod_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]
  rw [hfiber]
  refine prod_congr rfl fun b hb => ?_
  obtain ⟨j₀, _, rfl⟩ := mem_image.mp hb
  have hpos : 0 < #(univ.filter fun j : α => f j = f j₀) :=
    card_pos.mpr ⟨j₀, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  rw [prod_const]
  have hidem (a : ZMod 2) (k : ℕ) (hk : 0 < k) : a ^ k = a := by
    fin_cases a
    · exact zero_pow hk.ne'
    · exact one_pow k
  exact hidem (v (f j₀)) _ hpos

/-- **Binary symmetric-power rank bound for `d`-fold Hadamard row powers** (original result).
For `d ≥ 1` and any matrix `L : Matrix ι ι (ZMod 2)` of rank `r = L.rank`,
`(hadamardRowPower L d).rank ≤ ∑ j ∈ Icc 1 (min r d), r.choose j ≤ (r + d - 1).choose d`. -/
theorem rank_hadamardRowPower_le {ι : Type*} [Finite ι]
    (L : Matrix ι ι (ZMod 2)) {d : ℕ} (hd : 1 ≤ d) :
    (hadamardRowPower L d).rank ≤ ∑ j ∈ Icc 1 (min L.rank d), L.rank.choose j := by
  classical
  set r : ℕ := L.rank
  obtain ⟨C, D, hCD⟩ := L.exists_eq_mul_rank
  -- Every row of `hadamardRowPower L d` lies in the span of `∏ t ∈ S, D.row t`
  -- indexed by nonempty `S : Finset (Fin r)` with `1 ≤ #S ≤ min r d`.
  let 𝒮 : Finset (Finset (Fin r)) :=
    univ.filter fun S : Finset (Fin r) => 1 ≤ #S ∧ #S ≤ min r d
  let basisVec : Finset (Fin r) → (ι → ZMod 2) := fun S y => ∏ t ∈ S, D t y
  have hrow_mem (x : Fin d → ι) :
      (hadamardRowPower L d).row x ∈ Submodule.span (ZMod 2) (basisVec '' (𝒮 : Set _)) := by
    have hrew : (hadamardRowPower L d).row x =
        ∑ f : Fin d → Fin r,
          (∏ j : Fin d, C (x j) (f j)) • basisVec (univ.image f) := by
      ext y
      simp only [Matrix.row, hadamardRowPower, of_apply, hCD, Matrix.mul_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisVec]
      rw [Fintype.prod_sum]
      refine sum_congr rfl fun f _ => ?_
      rw [prod_mul_distrib, prod_eq_prod_image_zmod2 f (fun t => D t y)]
    rw [hrew]
    refine Submodule.sum_mem _ fun f _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine ⟨univ.image f, ?_, rfl⟩
    simp only [mem_coe, 𝒮, mem_filter, mem_univ, true_and]
    have hne : (univ : Finset (Fin d)).Nonempty :=
      card_pos.mp (by rw [card_univ, Fintype.card_fin]; omega)
    refine ⟨card_pos.mpr (hne.image f), le_min ?_ ?_⟩
    · exact (card_le_univ _).trans_eq (Fintype.card_fin r)
    · exact card_image_le.trans_eq (by rw [card_univ, Fintype.card_fin])
  have hspan_le :
      Submodule.span (ZMod 2) (Set.range (hadamardRowPower L d).row) ≤
        Submodule.span (ZMod 2) (basisVec '' (𝒮 : Set _)) :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hrow_mem)
  have hcard_𝒮 : #𝒮 = ∑ j ∈ Icc 1 (min r d), r.choose j := by
    have hmap : ∀ S ∈ 𝒮, #S ∈ Icc 1 (min r d) := fun S hS =>
      mem_Icc.mpr (mem_filter.mp hS).2
    have hfib := Finset.sum_card_fiberwise_eq_card_filter
      (s := 𝒮) (t := Icc 1 (min r d)) (g := card)
    rw [filter_true_of_mem hmap] at hfib
    rw [← hfib]
    refine sum_congr rfl fun j hj => ?_
    have hfilt : 𝒮.filter (fun S => #S = j) = (univ : Finset (Fin r)).powersetCard j := by
      ext S
      simp only [𝒮, mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
      constructor
      · exact fun h => h.2
      · intro hcard
        exact ⟨hcard ▸ mem_Icc.mp hj, hcard⟩
    rw [hfilt, card_powersetCard, card_univ, Fintype.card_fin]
  have hfin : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (basisVec '' (𝒮 : Set _))) ≤ #𝒮 := by
    have heq_img : (basisVec '' (𝒮 : Set _)) = ((𝒮.image basisVec : Finset _) : Set _) := by
      ext v; simp
    rw [heq_img]
    exact (finrank_span_finset_le_card (𝒮.image basisVec)).trans card_image_le
  rw [← Matrix.finrank_span_range_row]
  exact (Submodule.finrank_mono hspan_le).trans (hfin.trans_eq hcard_𝒮)

/-- Elementary binomial inequality: `∑ j ∈ Icc 1 (min r d), r.choose j ≤ (r + d - 1).choose d`
for `d ≥ 1`. -/
theorem sum_choose_le_choose_add_sub (r : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    ∑ j ∈ Icc 1 (min r d), r.choose j ≤ (r + d - 1).choose d := by
  induction d with
  | zero => omega
  | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rcases Nat.eq_zero_or_pos r with rfl | hr
        · simp
        · simp [Nat.min_eq_right hr]
      · have hsplit :
            ∑ j ∈ Icc 1 (min r (k + 1)), r.choose j ≤
              (∑ j ∈ Icc 1 (min r k), r.choose j) + r.choose (k + 1) := by
          by_cases hle : r ≤ k
          · rw [Nat.min_eq_left (by omega : r ≤ k + 1), Nat.min_eq_left hle]
            exact Nat.le_add_right _ _
          · have h1 : min r (k + 1) = k + 1 := by omega
            have h2 : min r k = k := by omega
            rw [h1, h2, show Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) by
              ext j; simp only [mem_Icc, mem_insert]; omega,
              sum_insert (by simp)]
            omega
        have hrec : (r + (k + 1) - 1).choose (k + 1) =
            (r + k - 1).choose k + (r + k - 1).choose (k + 1) := by
          have heq : r + (k + 1) - 1 = (r + k - 1) + 1 := by omega
          rw [heq, Nat.choose_succ_succ]
        have hmono : r.choose (k + 1) ≤ (r + k - 1).choose (k + 1) :=
          Nat.choose_le_choose (k + 1) (by omega)
        rw [hrec]
        exact hsplit.trans (Nat.add_le_add (ih hk) hmono)

/-- Combined symmetric-power rank bound `(hadamardRowPower L d).rank ≤ (L.rank + d - 1).choose d`
for `d ≥ 1`. -/
theorem rank_hadamardRowPower_le_choose {ι : Type*} [Finite ι]
    (L : Matrix ι ι (ZMod 2)) {d : ℕ} (hd : 1 ≤ d) :
    (hadamardRowPower L d).rank ≤ (L.rank + d - 1).choose d :=
  (rank_hadamardRowPower_le L hd).trans (sum_choose_le_choose_add_sub L.rank hd)

/-- **Hamming error union bound for `d`-fold Hadamard row powers** (original result).
`diffCount (hadamardRowPower M d) (hadamardRowPower L d) ≤ d * |ι| ^ (d - 1) * diffCount M L`. -/
theorem diffCount_hadamardRowPower_le {ι : Type*} [Fintype ι]
    (M L : Matrix ι ι (ZMod 2)) (d : ℕ) :
    diffCount (hadamardRowPower M d) (hadamardRowPower L d) ≤
      d * Fintype.card ι ^ (d - 1) * diffCount M L := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [hadamardRowPower, diffCount_eq_card_filter]
  rw [diffCount_eq_card_filter, diffCount_eq_card_filter]
  set N := Fintype.card ι
  let bad : Finset ((Fin d → ι) × ι) :=
    univ.filter fun p => hadamardRowPower M d p.1 p.2 ≠ hadamardRowPower L d p.1 p.2
  let slice (j : Fin d) : Finset ((Fin d → ι) × ι) :=
    univ.filter fun p => M (p.1 j) p.2 ≠ L (p.1 j) p.2
  have hsub : bad ⊆ univ.biUnion slice := by
    intro ⟨x, y⟩ hp
    have hne : ∏ j : Fin d, M (x j) y ≠ ∏ j : Fin d, L (x j) y := (mem_filter.mp hp).2
    by_contra hnot
    apply hne
    refine prod_congr rfl fun j _ => ?_
    by_contra hxy
    exact hnot (mem_biUnion.mpr ⟨j, mem_univ j, mem_filter.mpr ⟨mem_univ _, hxy⟩⟩)
  have hslice_card (j : Fin d) :
      #(slice j) = N ^ (d - 1) * #(univ.filter fun q : ι × ι => M q.1 q.2 ≠ L q.1 q.2) := by
    let e : (Fin d → ι) ≃ ι × ({k : Fin d // k ≠ j} → ι) :=
      { toFun := fun x => (x j, fun k => x k.val)
        invFun := fun p k => if hk : k = j then p.1 else p.2 ⟨k, hk⟩
        left_inv := fun x => by ext k; by_cases hk : k = j <;> simp [hk]
        right_inv := fun ⟨a, g⟩ => by
          ext
          · simp
          · rename_i k; simp [k.property] }
    have hbij :
        #(slice j) =
          #((univ : Finset ({k : Fin d // k ≠ j} → ι)) ×ˢ
            (univ.filter fun q : ι × ι => M q.1 q.2 ≠ L q.1 q.2)) := by
      refine Finset.card_bij (fun p _ => ((e p.1).2, (p.1 j, p.2))) ?_ ?_ ?_
      · intro p hp
        exact mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩⟩
      · intro p₁ _ p₂ _ h
        rcases Prod.ext_iff.mp h with ⟨hg, hq⟩
        rcases Prod.ext_iff.mp hq with ⟨h1, h2⟩
        refine Prod.ext (e.injective (Prod.ext h1 hg)) h2
      · intro ⟨g, ⟨a, y⟩⟩ h
        refine ⟨(e.symm (a, g), y), ?_, ?_⟩
        · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          dsimp only
          have : e.symm (a, g) j = a := by simp [e]
          rw [this]
          exact (mem_filter.mp (mem_product.mp h).2).2
        · ext
          · rename_i k; simp [e, k.property]
          · simp [e]
          · rfl
    rw [hbij, card_product, card_univ, Fintype.card_fun, Fintype.card_subtype_compl,
      Fintype.card_fin, Fintype.card_subtype_eq]
  calc #bad ≤ #(univ.biUnion slice) := card_le_card hsub
    _ ≤ ∑ j : Fin d, #(slice j) := card_biUnion_le
    _ = ∑ _j : Fin d, (N ^ (d - 1) * #(univ.filter fun q : ι × ι => M q.1 q.2 ≠ L q.1 q.2)) :=
        sum_congr rfl fun j _ => hslice_card j
    _ = d * N ^ (d - 1) * #(univ.filter fun q : ι × ι => M q.1 q.2 ≠ L q.1 q.2) := by
        rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]

end Cslib.KrawtchoukRigidity
