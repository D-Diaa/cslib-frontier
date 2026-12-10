/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.LTCodes.Basic

import CslibFrontier.Foundations.Algebra.BigOperators.OneSubProd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# LT Codes: Robust Soliton Release-Rate and Coverage Bounds

This module proves the three non-asymptotic analytic estimates on the Robust Soliton distribution
(`robustSoliton`) powering LT peeling recovery [Luby2002]:

* `robustSoliton_release_ge_phase1A`: for `R ≤ L ≤ K - 1`, `K * β * q(L) ≥ 1 + R / (L + 1)`.
* `robustSoliton_release_ge_phase1B`: for `R / (8 * log (R / δ)) ≤ L ≤ R`,
  `K * β * q(L) ≥ 1 + 1 / 18`.
* `robustSoliton_cov_sum_ge`: for `1 ≤ L ≤ R / (4 * log (R / δ))`,
  `K * β * ltCoverageProb K (robustSoliton K R δ) L ≥ log (K / L) + log (R / δ) - 3 / 4`.

## References

* M. Luby, *LT Codes*, Proceedings of the 43rd Annual IEEE Symposium on Foundations of Computer
  Science (FOCS 2002), pp. 271–280, doi:10.1109/SFCS.2002.1181950 [Luby2002].
-/

public section

namespace Cslib.Code.LTCodes

open scoped BigOperators

/-! ### Analytic and Binomial Helpers -/

/-- Reciprocal lower bound `log ((m + 1) / m) ≤ 1 / m` for `1 ≤ m`. -/
private theorem log_succ_sub_log_le_inv {m : ℕ} (hm : 1 ≤ m) :
    Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) ≤ (1 : ℝ) / (m : ℝ) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hdiv : ((m + 1 : ℕ) : ℝ) / (m : ℝ) = 1 + (1 : ℝ) / (m : ℝ) := by
    push_cast; field_simp
  have h := Real.log_le_sub_one_of_pos (div_pos hm1 hm0)
  rw [Real.log_div hm1.ne' hm0.ne', hdiv] at h
  linarith

/-- Lower bound on a tail harmonic sum: `log (K / L) ≤ ∑_{m = L}^K 1 / m` for `1 ≤ L ≤ K`. -/
private theorem log_div_le_sum_inv {L K : ℕ} (hL : 1 ≤ L) (hLK : L ≤ K) :
    Real.log ((K : ℝ) / (L : ℝ)) ≤ ∑ m ∈ Finset.Icc L K, (1 : ℝ) / (m : ℝ) := by
  have htele : Real.log ((K + 1 : ℕ) : ℝ) - Real.log (L : ℝ) ≤
      ∑ m ∈ Finset.Icc L K, (1 : ℝ) / (m : ℝ) := by
    induction K, hLK using Nat.le_induction with
    | base => simpa using log_succ_sub_log_le_inv hL
    | succ m hm ih =>
      have hsplit : Finset.Icc L (m + 1) = insert (m + 1) (Finset.Icc L m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : m + 1 ∉ Finset.Icc L m := by simp only [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hnotmem]
      linarith [log_succ_sub_log_le_inv (m := m + 1) (by omega)]
  have hL0 : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK0 : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmono : Real.log (K : ℝ) ≤ Real.log ((K + 1 : ℕ) : ℝ) :=
    Real.log_le_log hK0 (by exact_mod_cast Nat.le_succ K)
  rw [Real.log_div hK0.ne' hL0.ne']
  linarith

/-- `exp (-x / (1 - x)) ≤ 1 - x` for `x < 1`. -/
private theorem exp_neg_div_le_one_sub {x : ℝ} (hx1 : x < 1) :
    Real.exp (-(x / (1 - x))) ≤ 1 - x := by
  have h1x : 0 < 1 - x := by linarith
  have hinv : (1 - x)⁻¹ = 1 + x / (1 - x) := by
    field_simp [h1x.ne']; ring
  have hexp : (1 - x)⁻¹ ≤ Real.exp (x / (1 - x)) := by
    rw [hinv]; linarith [Real.add_one_le_exp (x / (1 - x))]
  rw [Real.exp_neg]
  exact (inv_anti₀ (inv_pos.mpr h1x) hexp).trans_eq (inv_inv (1 - x))

/-- Double Hockey-Stick identity: `∑_{j=k}^m (m - j) * C(j, k) = C(m + 1, k + 2)`. -/
private theorem sum_Icc_sub_mul_choose (m k : ℕ) :
    ∑ j ∈ Finset.Icc k m, (m - j) * j.choose k = (m + 1).choose (k + 2) := by
  induction m with
  | zero =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, Nat.choose_eq_zero_of_lt (by omega)]
  | succ m ih =>
    rcases lt_or_ge (m + 1) k with hlt | hge
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, Nat.choose_eq_zero_of_lt (by omega)]
    · have hsplit : Finset.Icc k (m + 1) = insert (m + 1) (Finset.Icc k m) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnm : m + 1 ∉ Finset.Icc k m := by simp only [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hnm, Nat.sub_self, zero_mul, zero_add]
      have hterm : ∑ j ∈ Finset.Icc k m, (m + 1 - j) * j.choose k =
          ∑ j ∈ Finset.Icc k m, (m - j) * j.choose k + ∑ j ∈ Finset.Icc k m, j.choose k := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
        rw [show m + 1 - j = (m - j) + 1 by omega, add_mul, one_mul]
      rw [hterm, ih, Nat.sum_Icc_choose m k, add_comm ((m + 1).choose (k + 2)),
        ← Nat.choose_succ_succ (m + 1) (k + 1)]

/-! ### Phase 1A Release-Rate Lower Bound -/

/-- Decomposition of `K * β * ltReleaseProb K (robustSoliton K R δ) L` into `1` plus the `τ`
release boost. -/
private theorem robustSoliton_release_decomp {K L : ℕ} {R δ : ℝ}
    (hL : 1 ≤ L) (hLK : L ≤ K - 1) (hδ : 0 < δ) (hδR : δ < R) :
    (K : ℝ) * robustSolitonNorm K R δ * ltReleaseProb K (robustSoliton K R δ) L =
      1 + (K : ℝ) * ltReleaseProb K (robustSolitonTau K R δ) L := by
  have hβ0 : robustSolitonNorm K R δ ≠ 0 := by
    linarith [one_le_robustSolitonNorm (K := K) hδ hδR]
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlin : robustSolitonNorm K R δ * ltReleaseProb K (robustSoliton K R δ) L =
      ltReleaseProb K (idealSoliton K) L + ltReleaseProb K (robustSolitonTau K R δ) L := by
    unfold ltReleaseProb robustSoliton
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => by field_simp [hβ0]
  rw [mul_assoc, hlin, mul_add, idealSoliton_release_prob_eq hL hLK]
  field_simp [hK0]

/-- Tail identity for the weighted hockey-stick sum
`∑_{d=M}^{K-L+1} (d - 1) * C(K - d, L - 1)`. -/
private theorem sum_Icc_tail_mul_choose {K L M : ℕ} (hL : 1 ≤ L) (hM : 2 ≤ M)
    (hML : M ≤ K - L + 1) :
    ∑ d ∈ Finset.Icc M (K - L + 1), (d - 1) * (K - d).choose (L - 1) =
      (M - 1) * (K - M + 1).choose L + (K - M + 1).choose (L + 1) := by
  have hbij : ∑ d ∈ Finset.Icc M (K - L + 1), (d - 1) * (K - d).choose (L - 1) =
      ∑ j ∈ Finset.Icc (L - 1) (K - M), (K - 1 - j) * j.choose (L - 1) := by
    refine Finset.sum_bij (fun d _ => K - d) ?_ ?_ ?_ ?_
    · intro d hd
      have := Finset.mem_Icc.mp hd
      simp only [Finset.mem_Icc]
      omega
    · intro a ha b hb hab
      have := Finset.mem_Icc.mp ha
      have := Finset.mem_Icc.mp hb
      omega
    · intro j hj
      have := Finset.mem_Icc.mp hj
      exact ⟨K - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro d hd
      have := Finset.mem_Icc.mp hd
      congr 1
      omega
  rw [hbij]
  have hsplit : ∑ j ∈ Finset.Icc (L - 1) (K - M), (K - 1 - j) * j.choose (L - 1) =
      (M - 1) * ∑ j ∈ Finset.Icc (L - 1) (K - M), j.choose (L - 1) +
      ∑ j ∈ Finset.Icc (L - 1) (K - M), (K - M - j) * j.choose (L - 1) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_Icc.mp hj
    rw [← add_mul]
    congr 1
    omega
  rw [hsplit, Nat.sum_Icc_choose (K - M) (L - 1), sum_Icc_sub_mul_choose (K - M) (L - 1),
    show L - 1 + 1 = L by omega, show L - 1 + 2 = L + 1 by omega]

/-- Full weighted hockey-stick identity over `d ∈ Icc 2 (K - L + 1)`. -/
private theorem sum_Icc_full_mul_choose {K L : ℕ} (hL : 1 ≤ L) (hLK : L ≤ K - 1) :
    ∑ d ∈ Finset.Icc 2 (K - L + 1),
      ((d - 1 : ℕ) : ℝ) * (((K - d).choose (L - 1) : ℕ) : ℝ) =
        ((K.choose (L + 1) : ℕ) : ℝ) := by
  have h := sum_Icc_tail_mul_choose (K := K) (L := L) (M := 2) hL le_rfl (by omega)
  have hsimp : (K - 2 + 1).choose L + (K - 2 + 1).choose (L + 1) = K.choose (L + 1) := by
    rw [show K - 2 + 1 = K - 1 by omega]
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    exact (Nat.choose_succ_succ K' L).symm
  have hnat : ∑ d ∈ Finset.Icc 2 (K - L + 1), (d - 1) * (K - d).choose (L - 1) =
      K.choose (L + 1) := by simpa [one_mul, hsimp] using h
  exact_mod_cast hnat

/-- Normalization ratio `(R / (K * C(K - 1, L))) * C(K, L + 1) = R / (L + 1)`. -/
private theorem full_choose_ratio_eq {K L : ℕ} {R : ℝ} (hL : 1 ≤ L) (hLK : L ≤ K - 1) :
    (R / ((K : ℝ) * ((K - 1).choose L : ℝ))) * ((K.choose (L + 1) : ℕ) : ℝ) =
      R / ((L : ℝ) + 1) := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcL : ((K - 1).choose L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hL1 : ((L : ℝ) + 1) ≠ 0 := by positivity
  have hch : (L + 1) * K.choose (L + 1) = K * (K - 1).choose L := by
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq K' L).symm
  have hchR : ((L : ℝ) + 1) * (K.choose (L + 1) : ℝ) = (K : ℝ) * ((K - 1).choose L : ℝ) := by
    exact_mod_cast hch
  field_simp [hK0, hcL, hL1]
  linear_combination R * hchR

/-- Spike-dominates-tail inequality for Phase 1A (`L ≥ R`, `M = ⌊K / R⌋₊ ≥ 2`,
`log (R / δ) ≥ 8`). -/
private theorem phase1A_spike_dominates_tail {K L M : ℕ} {R δ : ℝ}
    (hL : 1 ≤ L) (hM2 : 2 ≤ M) (hML : M ≤ K - L + 1) (hR0 : 0 < R)
    (hRL : R ≤ (L : ℝ)) (hKR_lt : (K : ℝ) / R ≤ (M : ℝ) + 1) (hlog : 8 ≤ Real.log (R / δ)) :
    ((M - 1 : ℕ) : ℝ) * (((K - M + 1).choose L : ℕ) : ℝ) +
      (((K - M + 1).choose (L + 1) : ℕ) : ℝ) ≤
      (M : ℝ) * ((M - 1 : ℕ) : ℝ) * Real.log (R / δ) *
        (((K - M).choose (L - 1) : ℕ) : ℝ) := by
  have hK0 : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL0 : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL10 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have hch1 : (((K - M + 1).choose L : ℕ) : ℝ) =
      (((K - M + 1 : ℕ) : ℝ) / (L : ℝ)) * (((K - M).choose (L - 1) : ℕ) : ℝ) := by
    have hn : (L : ℝ) * (((K - M + 1).choose L : ℕ) : ℝ) =
        ((K - M + 1 : ℕ) : ℝ) * (((K - M).choose (L - 1) : ℕ) : ℝ) := by
      obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
      exact_mod_cast (by simpa [Nat.mul_comm] using
        (Nat.add_one_mul_choose_eq (K - M) L').symm :
          (L' + 1) * (K - M + 1).choose (L' + 1) = (K - M + 1) * (K - M).choose L')
    field_simp [hL0.ne']; linarith
  have hch2 : (((K - M + 1).choose (L + 1) : ℕ) : ℝ) =
      (((K - M + 1 - L : ℕ) : ℝ) / ((L : ℝ) + 1)) * (((K - M + 1).choose L : ℕ) : ℝ) := by
    have hn : ((L : ℝ) + 1) * (((K - M + 1).choose (L + 1) : ℕ) : ℝ) =
        ((K - M + 1 - L : ℕ) : ℝ) * (((K - M + 1).choose L : ℕ) : ℝ) := by
      exact_mod_cast (by simpa [Nat.mul_comm] using
        Nat.choose_succ_right_eq (K - M + 1) L :
          (L + 1) * (K - M + 1).choose (L + 1) = (K - M + 1 - L) * (K - M + 1).choose L)
    field_simp [hL10.ne']; linarith
  have hKM_le : ((K - M + 1 : ℕ) : ℝ) / (L : ℝ) ≤ (M : ℝ) + 1 :=
    ((div_le_div_of_nonneg_right (by exact_mod_cast (by omega : K - M + 1 ≤ K)) hL0.le).trans
      (div_le_div_of_nonneg_left hK0.le hR0 hRL)).trans hKR_lt
  have hKML_le : ((K - M + 1 - L : ℕ) : ℝ) / ((L : ℝ) + 1) ≤ (M : ℝ) + 1 :=
    ((div_le_div_of_nonneg_right (by exact_mod_cast (by omega : K - M + 1 - L ≤ K))
      hL10.le).trans (div_le_div_of_nonneg_left hK0.le hR0 (by linarith))).trans hKR_lt
  have hM_real : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
  have hM1_real : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
  have hcoef : ((M - 1 : ℕ) : ℝ) * (((K - M + 1 : ℕ) : ℝ) / (L : ℝ)) +
      (((K - M + 1 - L : ℕ) : ℝ) / ((L : ℝ) + 1)) * (((K - M + 1 : ℕ) : ℝ) / (L : ℝ)) ≤
      (M : ℝ) * ((M - 1 : ℕ) : ℝ) * Real.log (R / δ) := by
    have ha0 : 0 ≤ ((K - M + 1 - L : ℕ) : ℝ) / ((L : ℝ) + 1) := by positivity
    have hb0 : 0 ≤ ((K - M + 1 : ℕ) : ℝ) / (L : ℝ) := by positivity
    have hprod : (((K - M + 1 - L : ℕ) : ℝ) / ((L : ℝ) + 1)) *
        (((K - M + 1 : ℕ) : ℝ) / (L : ℝ)) ≤ ((M : ℝ) + 1) ^ 2 :=
      mul_le_mul hKML_le hKM_le hb0 (by positivity) |>.trans_eq (sq _).symm
    rw [hM1_real]
    have hMprod : 0 ≤ (M : ℝ) * ((M : ℝ) - 1) := by nlinarith
    nlinarith [hKM_le, hprod, hM_real, hlog]
  rw [hch2, hch1]
  have hc0 : (0 : ℝ) ≤ (((K - M).choose (L - 1) : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right hcoef hc0]

/-- Single-term rewrite for `K * τ(d) * releaseKernel` when `2 ≤ d < M`. -/
private theorem tau_body_term_eq {K L d : ℕ} {R δ : ℝ} (hL : 1 ≤ L) (hd : 2 ≤ d)
    (hdL : d + L ≤ K + 1) (hdM : d < ⌊(K : ℝ) / R⌋₊) :
    (K : ℝ) * (robustSolitonTau K R δ d *
      (((L : ℝ) * ((K - L - 1).choose (d - 2) : ℝ)) / (K.choose d : ℝ))) =
      (R / ((K : ℝ) * ((K - 1).choose L : ℝ))) *
        (((d - 1 : ℕ) : ℝ) * (((K - d).choose (L - 1) : ℕ) : ℝ)) := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hKne : K ≠ 0 := by omega
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcL : ((K - 1).choose L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [release_kernel_eq hL hd hdL]
  simp only [robustSolitonTau, hKne, ↓reduceIte, show 1 ≤ d by omega, hdM, and_self]
  rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  field_simp [hK0, hd0, hcL]

/-- Exact evaluation of the spike term `K * τ(M) * releaseKernel` in Phase 1A/1B. -/
private theorem tau_spike_term_eq {K L M : ℕ} {R δ : ℝ} (hL : 1 ≤ L) (hM2 : 2 ≤ M)
    (hML : M + L ≤ K + 1) (hM_eq : M = ⌊(K : ℝ) / R⌋₊) :
    (K : ℝ) * (robustSolitonTau K R δ M *
      (((L : ℝ) * ((K - L - 1).choose (M - 2) : ℝ)) / (K.choose M : ℝ))) =
      (R * Real.log (R / δ) / (K : ℝ)) * ((M : ℝ) * ((M : ℝ) - 1)) *
        ((((K - M).choose (L - 1) : ℕ) : ℝ) / (((K - 1).choose L : ℕ) : ℝ)) := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hKne : K ≠ 0 := by omega
  rw [release_kernel_eq hL hM2 hML]
  simp only [robustSolitonTau, hKne, ↓reduceIte, ← hM_eq, lt_irrefl, and_false,
    show 1 ≤ M by omega, and_self]
  field_simp [hK0]

/-- Tail-sum identity splitting `∑_{d=2}^{K-L+1} (d-1) C(K-d, L-1)` at `M`. -/
private theorem sum_Icc_body_plus_tail {K L M : ℕ} (hL : 1 ≤ L) (hLK : L ≤ K - 1)
    (hM2 : 2 ≤ M) (hML : M ≤ K - L + 1) :
    ∑ d ∈ Finset.Icc 2 (M - 1), ((d - 1 : ℕ) : ℝ) * (((K - d).choose (L - 1) : ℕ) : ℝ) +
      (((M - 1 : ℕ) : ℝ) * (((K - M + 1).choose L : ℕ) : ℝ) +
        (((K - M + 1).choose (L + 1) : ℕ) : ℝ)) = ((K.choose (L + 1) : ℕ) : ℝ) := by
  have hunion : Finset.Icc 2 (K - L + 1) = Finset.Icc 2 (M - 1) ∪ Finset.Icc M (K - L + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 2 (M - 1)) (Finset.Icc M (K - L + 1)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
  have htail : ∑ d ∈ Finset.Icc M (K - L + 1),
      ((d - 1 : ℕ) : ℝ) * (((K - d).choose (L - 1) : ℕ) : ℝ) =
      ((M - 1 : ℕ) : ℝ) * (((K - M + 1).choose L : ℕ) : ℝ) +
        (((K - M + 1).choose (L + 1) : ℕ) : ℝ) := by
    exact_mod_cast sum_Icc_tail_mul_choose hL hM2 hML
  rw [← sum_Icc_full_mul_choose hL hLK, hunion, Finset.sum_union hdisj, htail]

/-- **Phase 1A release lower bound**: when `L ≥ R`, `2 * R ≤ K`, and `8 ≤ log (R / δ)`, the
Robust Soliton release rate satisfies `K * β * q(L) ≥ 1 + R / (L + 1)`. -/
theorem robustSoliton_release_ge_phase1A {K L : ℕ} {R δ : ℝ}
    (hL : 1 ≤ L) (hLK : L ≤ K - 1) (hδ : 0 < δ) (hδR : δ < R)
    (hRL : R ≤ (L : ℝ)) (h2RK : 2 * R ≤ (K : ℝ)) (hlog : 8 ≤ Real.log (R / δ)) :
    1 + R / ((L : ℝ) + 1) ≤
      (K : ℝ) * robustSolitonNorm K R δ * ltReleaseProb K (robustSoliton K R δ) L := by
  rw [robustSoliton_release_decomp hL hLK hδ hδR]
  suffices hgoal : R / ((L : ℝ) + 1) ≤ (K : ℝ) * ltReleaseProb K (robustSolitonTau K R δ) L by
    linarith
  set M := ⌊(K : ℝ) / R⌋₊
  have hR0 : 0 < R := hδ.trans hδR
  have hK0 : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM2 : 2 ≤ M := Nat.le_floor (by exact_mod_cast ((le_div_iff₀ hR0).mpr h2RK))
  have hcL : (0 : ℝ) < ((K - 1).choose L : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  by_cases hML : M ≤ K - L + 1
  · have hsum_ge : (∑ d ∈ Finset.Icc 2 (M - 1),
        (K : ℝ) * (robustSolitonTau K R δ d *
          (((L : ℝ) * ((K - L - 1).choose (d - 2) : ℝ)) / (K.choose d : ℝ)))) +
        (K : ℝ) * (robustSolitonTau K R δ M *
          (((L : ℝ) * ((K - L - 1).choose (M - 2) : ℝ)) / (K.choose M : ℝ))) ≤
        (K : ℝ) * ltReleaseProb K (robustSolitonTau K R δ) L := by
      rw [ltReleaseProb, Finset.mul_sum]
      have hsub : insert M (Finset.Icc 2 (M - 1)) ⊆ Finset.Icc 2 (K - L + 1) := fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_Icc] at hx ⊢; omega
      have hnm : M ∉ Finset.Icc 2 (M - 1) := by simp only [Finset.mem_Icc]; omega
      rw [add_comm, ← Finset.sum_insert (f := fun d => (K : ℝ) * (robustSolitonTau K R δ d *
        (((L : ℝ) * ((K - L - 1).choose (d - 2) : ℝ)) / (K.choose d : ℝ)))) hnm]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ =>
        mul_nonneg hK0.le (mul_nonneg (robustSolitonTau_nonneg hδ hδR d) (by positivity))
    have hbody : ∑ d ∈ Finset.Icc 2 (M - 1),
        (K : ℝ) * (robustSolitonTau K R δ d *
          (((L : ℝ) * ((K - L - 1).choose (d - 2) : ℝ)) / (K.choose d : ℝ))) =
        (R / ((K : ℝ) * ((K - 1).choose L : ℝ))) *
          ∑ d ∈ Finset.Icc 2 (M - 1), ((d - 1 : ℕ) : ℝ) * (((K - d).choose (L - 1) : ℕ) : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun d hd =>
        tau_body_term_eq hL (Finset.mem_Icc.mp hd).1 (by have := (Finset.mem_Icc.mp hd).2; omega)
          (by have := (Finset.mem_Icc.mp hd).2; omega)
    have hspike := tau_spike_term_eq (R := R) (δ := δ) hL hM2 (by omega) rfl
    have hspike' : (R * Real.log (R / δ) / (K : ℝ)) * ((M : ℝ) * ((M : ℝ) - 1)) *
        ((((K - M).choose (L - 1) : ℕ) : ℝ) / (((K - 1).choose L : ℕ) : ℝ)) =
        (R / ((K : ℝ) * ((K - 1).choose L : ℝ))) *
          ((M : ℝ) * ((M - 1 : ℕ) : ℝ) * Real.log (R / δ) *
            (((K - M).choose (L - 1) : ℕ) : ℝ)) := by
      rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]; ring
    have hdiff := sum_Icc_body_plus_tail hL hLK hM2 hML
    have hdom := phase1A_spike_dominates_tail hL hM2 hML hR0 hRL
      (Nat.lt_floor_add_one ((K : ℝ) / R)).le hlog
    rw [← full_choose_ratio_eq hL hLK (R := R)]
    refine le_trans ?_ hsum_ge
    rw [hbody, hspike, hspike', ← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · have hsum_eq : (K : ℝ) * ltReleaseProb K (robustSolitonTau K R δ) L =
        (R / ((K : ℝ) * ((K - 1).choose L : ℝ))) *
          ∑ d ∈ Finset.Icc 2 (K - L + 1),
            ((d - 1 : ℕ) : ℝ) * (((K - d).choose (L - 1) : ℕ) : ℝ) := by
      rw [ltReleaseProb, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d hd =>
        tau_body_term_eq hL (Finset.mem_Icc.mp hd).1 (by have := (Finset.mem_Icc.mp hd).2; omega)
          (by have := (Finset.mem_Icc.mp hd).2; omega)
    rw [hsum_eq, sum_Icc_full_mul_choose hL hLK, full_choose_ratio_eq hL hLK]

/-! ### Phase 1B Release-Rate Lower Bound -/

/-- Falling-factorial product formula for `C(n - t, k) / C(n, k)`. -/
private theorem choose_sub_div_choose_eq_prod {n k t : ℕ} (ht : t + k ≤ n) :
    ((n - t).choose k : ℝ) / (n.choose k : ℝ) =
      ∏ a ∈ Finset.range t, (1 - (k : ℝ) / ((n - a : ℕ) : ℝ)) := by
  induction t with
  | zero =>
    have hc : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    simp [div_self hc]
  | succ t ih =>
    rw [Finset.prod_range_succ, ← ih (by omega)]
    have hstep : (n - t - 1).choose k * (n - t) = (n - t).choose k * (n - t - k) := by
      have h := Nat.choose_mul_succ_eq (n - t - 1) k
      rwa [show n - t - 1 + 1 = n - t by omega] at h
    have hstepR : (((n - t - 1).choose k : ℕ) : ℝ) * ((n - t : ℕ) : ℝ) =
        (((n - t).choose k : ℕ) : ℝ) * (((n - t : ℕ) : ℝ) - (k : ℝ)) := by
      have h : (((n - t - 1).choose k * (n - t) : ℕ) : ℝ) =
          (((n - t).choose k * (n - t - k) : ℕ) : ℝ) := by exact_mod_cast hstep
      push_cast [Nat.cast_sub (by omega : k ≤ n - t)] at h
      exact h
    have hnt0 : ((n - t : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcn0 : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    rw [show n - (t + 1) = n - t - 1 by omega]
    field_simp [hnt0, hcn0]
    linarith

/-- Elementary identity `k * C(n, k) = n * C(n - 1, k - 1)` in `ℝ` for `1 ≤ n, k`. -/
private theorem mul_choose_eq_choose_pred {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (k : ℝ) * (n.choose k : ℝ) = (n : ℝ) * (((n - 1).choose (k - 1) : ℕ) : ℝ) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact_mod_cast (by simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq n' k').symm :
    (k' + 1) * (n' + 1).choose (k' + 1) = (n' + 1) * n'.choose k')

/-- Lower bound on `C(K - M, L - 1) / C(K - 1, L)` using the falling-factorial product. -/
private theorem choose_spike_ratio_ge {K L M : ℕ} (hL : 1 ≤ L) (hM : 2 ≤ M)
    (hML : M + L ≤ K + 1) :
    ((L : ℝ) / ((K - 1 : ℕ) : ℝ)) *
      ∏ a ∈ Finset.range (M - 2), (1 - ((L - 1 : ℕ) : ℝ) / ((K - 2 - a : ℕ) : ℝ)) ≤
      (((K - M).choose (L - 1) : ℕ) : ℝ) / (((K - 1).choose L : ℕ) : ℝ) := by
  have h1 : (L : ℝ) * (((K - 1).choose L : ℕ) : ℝ) =
      ((K - 1 : ℕ) : ℝ) * (((K - 2).choose (L - 1) : ℕ) : ℝ) := by
    simpa [Nat.sub_sub] using mul_choose_eq_choose_pred (n := K - 1) (k := L) (by omega) hL
  have h2 := choose_sub_div_choose_eq_prod (n := K - 2) (k := L - 1) (t := M - 2) (by omega)
  rw [show K - 2 - (M - 2) = K - M by omega] at h2
  have hc1 : (((K - 1).choose L : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hc2 : (((K - 2).choose (L - 1) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hK1 : ((K - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heq : (((K - M).choose (L - 1) : ℕ) : ℝ) / (((K - 1).choose L : ℕ) : ℝ) =
      ((L : ℝ) / ((K - 1 : ℕ) : ℝ)) *
        ((((K - M).choose (L - 1) : ℕ) : ℝ) / (((K - 2).choose (L - 1) : ℕ) : ℝ)) := by
    field_simp [hc1, hc2, hK1]
    linear_combination -((((K - M).choose (L - 1) : ℕ) : ℝ) * h1)
  rw [heq, h2]

/-- Elementary bound `(16 / 81) ≤ exp (-4 / 3)`. -/
private theorem sixteen_div_81_le_exp_neg_four_thirds :
    (16 / 81 : ℝ) ≤ Real.exp (-(4 / 3 : ℝ)) := by
  have h3 : (2 / 3 : ℝ) ≤ Real.exp (-(1 / 3 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 3 : ℝ))]
  have hpow : (2 / 3 : ℝ) ^ 4 ≤ (Real.exp (-(1 / 3 : ℝ))) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) h3 4
  rw [← Real.exp_natCast_mul] at hpow
  norm_num at hpow
  exact hpow

/-- Falling-product lower bound in Phase 1B (`L ≤ R`, `8 ≤ R`, `8 * R ≤ K`). -/
private theorem phase1B_falling_prod_bound {K L M : ℕ} {R δ : ℝ}
    (hR0 : 0 < R) (h8RK : 8 * R ≤ (K : ℝ)) (hlog : 8 ≤ Real.log (R / δ))
    (hM_le : (M : ℝ) ≤ (K : ℝ) / R) (hL_lo : R / (8 * Real.log (R / δ)) ≤ (L : ℝ))
    (hL_hi : (L : ℝ) ≤ R) :
    (1 / 18 : ℝ) ≤ (2 / 3 : ℝ) * ((L : ℝ) / R) * Real.log (R / δ) *
      (1 - (L : ℝ) / ((7 / 8 : ℝ) * (K : ℝ))) ^ (M - 2) := by
  have hK0 : (0 : ℝ) < (K : ℝ) := by linarith
  have hM2_le : ((M - 2 : ℕ) : ℝ) ≤ (K : ℝ) / R :=
    (by exact_mod_cast Nat.sub_le M 2 : ((M - 2 : ℕ) : ℝ) ≤ (M : ℝ)).trans hM_le
  set x := (L : ℝ) / ((7 / 8 : ℝ) * (K : ℝ))
  have hx_le : x ≤ 1 / 7 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  by_cases hL4 : (L : ℝ) ≤ R / 4
  · have hbern : (2 / 3 : ℝ) ≤ (1 - x) ^ (M - 2) := by
      have hb := (Finset.range (M - 2)).one_sub_prod_le_sum_one_sub (b := fun _ => 1 - x)
        (fun _ _ => by linarith) (fun _ _ => sub_le_self _ (by positivity))
      simp only [Finset.prod_const, Finset.card_range, sub_sub_cancel, Finset.sum_const,
        nsmul_eq_mul] at hb
      have hmul : ((M - 2 : ℕ) : ℝ) * x ≤
          ((K : ℝ) / R) * ((R / 4) / ((7 / 8 : ℝ) * (K : ℝ))) :=
        mul_le_mul hM2_le (div_le_div_of_nonneg_right hL4 (by positivity))
          (by positivity) (by positivity)
      have hval : ((K : ℝ) / R) * ((R / 4) / ((7 / 8 : ℝ) * (K : ℝ))) = 2 / 7 := by
        field_simp [hR0.ne', hK0.ne']; ring
      linarith
    have hLR : (1 / 8 : ℝ) ≤ ((L : ℝ) / R) * Real.log (R / δ) := by
      have h := (div_le_iff₀ (by positivity : 0 < 8 * Real.log (R / δ))).mp hL_lo
      rw [div_mul_eq_mul_div, le_div_iff₀ hR0]; linarith
    nlinarith
  · push Not at hL4
    have hexp_pow : Real.exp (-(((M - 2 : ℕ) : ℝ) * (x / (1 - x)))) ≤ (1 - x) ^ (M - 2) := by
      calc
        Real.exp (-(((M - 2 : ℕ) : ℝ) * (x / (1 - x))))
            = (Real.exp (-(x / (1 - x)))) ^ (M - 2) := by rw [← Real.exp_natCast_mul]; congr 1; ring
        _ ≤ (1 - x) ^ (M - 2) :=
          pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_div_le_one_sub (by linarith)) _
    have harg : ((M - 2 : ℕ) : ℝ) * (x / (1 - x)) ≤ 4 / 3 := by
      have h1x : 0 < 1 - x := by linarith
      have hdiv : x / (1 - x) ≤ (R / ((7 / 8 : ℝ) * (K : ℝ))) / (6 / 7 : ℝ) :=
        div_le_div₀ (by positivity) (div_le_div_of_nonneg_right hL_hi (by positivity))
          (by norm_num) (by linarith)
      have hmul := mul_le_mul hM2_le hdiv (div_nonneg (by positivity) h1x.le) (by positivity)
      have hval : ((K : ℝ) / R) * ((R / ((7 / 8 : ℝ) * (K : ℝ))) / (6 / 7 : ℝ)) = 4 / 3 := by
        field_simp [hR0.ne', hK0.ne']; ring
      exact hmul.trans_eq hval
    have hpow_lb : (16 / 81 : ℝ) ≤ (1 - x) ^ (M - 2) :=
      sixteen_div_81_le_exp_neg_four_thirds.trans
        ((Real.exp_le_exp.mpr (by linarith)).trans hexp_pow)
    have hLR : (1 / 4 : ℝ) < (L : ℝ) / R := (lt_div_iff₀ hR0).mpr (by linarith)
    have hLRlog : (2 : ℝ) ≤ ((L : ℝ) / R) * Real.log (R / δ) := by nlinarith
    nlinarith

/-- Lower bound comparing the uniform factor `(1 - L / ((7/8) K))^(M - 2)` to the exact
falling-factorial product in Phase 1B. -/
private theorem phase1B_pow_le_prod {K L M : ℕ}
    (hKM78 : (7 / 8 : ℝ) * (K : ℝ) ≤ ((K - M : ℕ) : ℝ)) (hL_le : (L : ℝ) ≤ (7 / 8 : ℝ) * (K : ℝ))
    (hK0 : (0 : ℝ) < (K : ℝ)) :
    (1 - (L : ℝ) / ((7 / 8 : ℝ) * (K : ℝ))) ^ (M - 2) ≤
      ∏ a ∈ Finset.range (M - 2), (1 - ((L - 1 : ℕ) : ℝ) / ((K - 2 - a : ℕ) : ℝ)) := by
  have h1x0 : 0 ≤ 1 - (L : ℝ) / ((7 / 8 : ℝ) * (K : ℝ)) := by
    linarith [(div_le_one (by positivity : (0 : ℝ) < (7 / 8 : ℝ) * (K : ℝ))).mpr hL_le]
  conv_lhs => rw [← Finset.card_range (M - 2), ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => h1x0) fun a ha => ?_
  have ha' := Finset.mem_range.mp ha
  have hden : (7 / 8 : ℝ) * (K : ℝ) ≤ ((K - 2 - a : ℕ) : ℝ) :=
    hKM78.trans (by exact_mod_cast (by omega : K - M ≤ K - 2 - a))
  have hnum : ((L - 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.sub_le L 1
  have hdiv := (div_le_div_of_nonneg_right hnum (by positivity)).trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg L) (by positivity) hden)
  linarith

/-- Coefficient lower bound `(2 / 3) * (L / R) * log (R / δ) ≤ spike prefix`. -/
private theorem phase1B_coef_le {K L M : ℕ} {R δ : ℝ} (hR0 : 0 < R) (hK2 : 2 ≤ K)
    (hM8 : 8 ≤ M) (hKR_lt : (K : ℝ) / R ≤ (M : ℝ) + 1) (hlog : 0 ≤ Real.log (R / δ)) :
    (2 / 3 : ℝ) * ((L : ℝ) / R) * Real.log (R / δ) ≤
      (R * Real.log (R / δ) / (K : ℝ)) * ((M : ℝ) * ((M : ℝ) - 1)) *
        ((L : ℝ) / ((K - 1 : ℕ) : ℝ)) := by
  have hK0 : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK1_pos : (0 : ℝ) < ((K - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_real : (8 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM8
  have hMM : (2 / 3 : ℝ) * ((K : ℝ) / R) ^ 2 ≤ (M : ℝ) * ((M : ℝ) - 1) := by
    have h2 : (8 / 9 : ℝ) * ((K : ℝ) / R) ≤ (M : ℝ) := by linarith
    have h3 : (7 / 8 : ℝ) * (M : ℝ) ≤ (M : ℝ) - 1 := by linarith
    have hsq : (64 / 81 : ℝ) * ((K : ℝ) / R) ^ 2 ≤ (M : ℝ) ^ 2 := by
      have hKR0 : 0 ≤ (K : ℝ) / R := by positivity
      nlinarith
    nlinarith
  have hdivK : (L : ℝ) / (K : ℝ) ≤ (L : ℝ) / ((K - 1 : ℕ) : ℝ) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg L) hK1_pos (by exact_mod_cast Nat.sub_le K 1)
  have hstep1 : (R * Real.log (R / δ) / (K : ℝ)) * ((2 / 3 : ℝ) * ((K : ℝ) / R) ^ 2) *
      ((L : ℝ) / (K : ℝ)) = (2 / 3 : ℝ) * ((L : ℝ) / R) * Real.log (R / δ) := by
    field_simp [hR0.ne', hK0.ne']
  rw [← hstep1]
  have hpre : 0 ≤ R * Real.log (R / δ) / (K : ℝ) := by positivity
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMM hpre) (by positivity)).trans
    (mul_le_mul_of_nonneg_left hdivK (mul_nonneg hpre (by nlinarith)))

/-- **Phase 1B release lower bound**: for `L ∈ [R / (8 * log (R / δ)), R]` under `8 ≤ R`,
`8 * R ≤ K`, `8 ≤ log (R / δ)`, the spike guarantees `K * β * q(L) ≥ 1 + 1 / 18`. -/
theorem robustSoliton_release_ge_phase1B {K L : ℕ} {R δ : ℝ}
    (hL : 1 ≤ L) (hδ : 0 < δ) (hδR : δ < R) (hR8 : 8 ≤ R) (h8RK : 8 * R ≤ (K : ℝ))
    (hlog : 8 ≤ Real.log (R / δ))
    (hL_lo : R / (8 * Real.log (R / δ)) ≤ (L : ℝ)) (hL_hi : (L : ℝ) ≤ R) :
    1 + (1 : ℝ) / 18 ≤
      (K : ℝ) * robustSolitonNorm K R δ * ltReleaseProb K (robustSoliton K R δ) L := by
  have hK64 : 64 ≤ K := by exact_mod_cast (by linarith only [hR8, h8RK] : (64 : ℝ) ≤ (K : ℝ))
  have hLK : L ≤ K - 1 :=
    Nat.le_sub_one_of_lt (by
      exact_mod_cast (by linarith only [hL_hi, hR8, h8RK] : (L : ℝ) < (K : ℝ)))
  rw [robustSoliton_release_decomp hL hLK hδ hδR]
  set M := ⌊(K : ℝ) / R⌋₊
  have hR0 : 0 < R := by linarith only [hR8]
  have hK0 : (0 : ℝ) < (K : ℝ) := by linarith only [hR8, h8RK]
  have hM8 : 8 ≤ M := Nat.le_floor (by exact_mod_cast ((le_div_iff₀ hR0).mpr h8RK))
  have hM_le : (M : ℝ) ≤ (K : ℝ) / R := Nat.floor_le (by positivity)
  have hMK8 : (M : ℝ) ≤ (K : ℝ) / 8 :=
    hM_le.trans (div_le_div_of_nonneg_left hK0.le (by norm_num) hR8)
  have h8MK : 8 * (M : ℝ) ≤ (K : ℝ) := by
    have := mul_le_mul_of_nonneg_left hMK8 (by norm_num : (0 : ℝ) ≤ 8)
    linarith only [this]
  have hML : M + L ≤ K + 1 :=
    Nat.le_succ_of_le (by exact_mod_cast
      (by linarith only [h8MK, hL_hi, h8RK, hR8] : (M : ℝ) + (L : ℝ) ≤ (K : ℝ)))
  have hKM78 : (7 / 8 : ℝ) * (K : ℝ) ≤ ((K - M : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : M ≤ K)]; linarith only [h8MK]
  have hspike_le : (K : ℝ) * (robustSolitonTau K R δ M *
      (((L : ℝ) * ((K - L - 1).choose (M - 2) : ℝ)) / (K.choose M : ℝ))) ≤
      (K : ℝ) * ltReleaseProb K (robustSolitonTau K R δ) L := by
    rw [ltReleaseProb, Finset.mul_sum]
    exact Finset.single_le_sum (f := fun d => (K : ℝ) * (robustSolitonTau K R δ d *
      (((L : ℝ) * ((K - L - 1).choose (d - 2) : ℝ)) / (K.choose d : ℝ))))
      (fun d _ => mul_nonneg hK0.le (mul_nonneg (robustSolitonTau_nonneg hδ hδR d) (by positivity)))
      (show M ∈ Finset.Icc 2 (K - L + 1) from Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hspike_eq := tau_spike_term_eq (R := R) (δ := δ) hL (by omega : 2 ≤ M) hML rfl
  have hprod0 : 0 ≤ ∏ a ∈ Finset.range (M - 2),
      (1 - ((L - 1 : ℕ) : ℝ) / ((K - 2 - a : ℕ) : ℝ)) :=
    Finset.prod_nonneg fun a ha => by
      have ha' := Finset.mem_range.mp ha
      have hle : ((L - 1 : ℕ) : ℝ) ≤ ((K - 2 - a : ℕ) : ℝ) := by
        exact_mod_cast (by omega : L - 1 ≤ K - 2 - a)
      exact sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr (by omega : 0 < K - 2 - a))).mpr hle)
  have h1 := phase1B_falling_prod_bound hR0 h8RK hlog hM_le hL_lo hL_hi
  have h2 := phase1B_pow_le_prod (L := L) hKM78 (by linarith only [hL_hi, h8RK, hR8]) hK0
  have h3 := phase1B_coef_le (L := L) hR0 (by omega) hM8 (Nat.lt_floor_add_one _).le
    ((by norm_num : (0 : ℝ) ≤ 8).trans hlog)
  have h4 := choose_spike_ratio_ge hL (by omega : 2 ≤ M) hML
  have hM_real : (8 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM8
  have hfinal : (1 / 18 : ℝ) ≤ (K : ℝ) * ltReleaseProb K (robustSolitonTau K R δ) L := by
    calc (1 / 18 : ℝ)
        ≤ _ := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 hprod0
      _ = (R * Real.log (R / δ) / (K : ℝ)) * ((M : ℝ) * ((M : ℝ) - 1)) *
            (((L : ℝ) / ((K - 1 : ℕ) : ℝ)) *
              ∏ a ∈ Finset.range (M - 2), (1 - ((L - 1 : ℕ) : ℝ) / ((K - 2 - a : ℕ) : ℝ))) := by
        ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left h4 (mul_nonneg (by positivity) (by nlinarith only [hM_real]))
      _ ≤ (K : ℝ) * ltReleaseProb K (robustSolitonTau K R δ) L := hspike_eq ▸ hspike_le
  exact add_le_add (le_refl 1) hfinal

/-! ### Phase 2 Cumulative Coverage Lower Bound -/

/-- Exact ratio `C(K - L, M - 1) / C(K, M)` expressed as `(M / K)` times a falling product. -/
private theorem choose_cov_spike_eq_prod {K L M : ℕ} (hL : 1 ≤ L) (hM : 1 ≤ M)
    (hML : M + L ≤ K + 1) :
    (((K - L).choose (M - 1) : ℕ) : ℝ) / (K.choose M : ℝ) =
      ((M : ℝ) / (K : ℝ)) *
        ∏ a ∈ Finset.range (L - 1), (1 - ((M - 1 : ℕ) : ℝ) / ((K - 1 - a : ℕ) : ℝ)) := by
  have hK0 : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : (M : ℝ) * (K.choose M : ℝ) = (K : ℝ) * (((K - 1).choose (M - 1) : ℕ) : ℝ) :=
    mul_choose_eq_choose_pred (by omega) hM
  have h2 := choose_sub_div_choose_eq_prod (n := K - 1) (k := M - 1) (t := L - 1) (by omega)
  rw [show K - 1 - (L - 1) = K - L by omega] at h2
  have hc1 : (K.choose M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hc2 : (((K - 1).choose (M - 1) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [← h2]
  field_simp [hK0.ne', hc1, hc2]
  linear_combination -((((K - L).choose (M - 1) : ℕ) : ℝ) * h1)

/-- Bernoulli lower bound on the falling product in Phase 2 coverage. -/
private theorem cov_spike_prod_ge {K L M : ℕ} {R : ℝ} (hL : 1 ≤ L) (hM1 : 1 ≤ M)
    (hML : M + L ≤ K + 1) (hR0 : 0 < R) (hM_le : (M : ℝ) ≤ (K : ℝ) / R)
    (hKL78 : (7 / 8 : ℝ) * (K : ℝ) ≤ ((K - L : ℕ) : ℝ)) :
    1 - (8 / 7 : ℝ) * ((L : ℝ) / R) ≤
      ∏ a ∈ Finset.range (L - 1), (1 - ((M - 1 : ℕ) : ℝ) / ((K - 1 - a : ℕ) : ℝ)) := by
  have hK0 : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb := (Finset.range (L - 1)).one_sub_prod_le_sum_one_sub
    (b := fun a => 1 - ((M - 1 : ℕ) : ℝ) / ((K - 1 - a : ℕ) : ℝ))
    (fun a ha => by
      have ha' := Finset.mem_range.mp ha
      have hpos : (0 : ℝ) < ((K - 1 - a : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hle : ((M - 1 : ℕ) : ℝ) / ((K - 1 - a : ℕ) : ℝ) ≤ 1 :=
        (div_le_one hpos).mpr (by exact_mod_cast (by omega : M - 1 ≤ K - 1 - a))
      linarith)
    (fun a _ => sub_le_self _ (by positivity))
  simp only [sub_sub_cancel] at hb
  have hsum_le : ∑ a ∈ Finset.range (L - 1), ((M - 1 : ℕ) : ℝ) / ((K - 1 - a : ℕ) : ℝ) ≤
      (8 / 7 : ℝ) * ((L : ℝ) / R) := by
    have hterm : ∀ a ∈ Finset.range (L - 1),
        ((M - 1 : ℕ) : ℝ) / ((K - 1 - a : ℕ) : ℝ) ≤ ((K : ℝ) / R) / ((7 / 8 : ℝ) * (K : ℝ)) := by
      intro a ha
      have ha' := Finset.mem_range.mp ha
      have hnum : ((M - 1 : ℕ) : ℝ) ≤ (K : ℝ) / R :=
        (by exact_mod_cast Nat.sub_le M 1 : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ)).trans hM_le
      have hden : (7 / 8 : ℝ) * (K : ℝ) ≤ ((K - 1 - a : ℕ) : ℝ) :=
        hKL78.trans (by exact_mod_cast (by omega : K - L ≤ K - 1 - a))
      exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
    calc
      ∑ a ∈ Finset.range (L - 1), ((M - 1 : ℕ) : ℝ) / ((K - 1 - a : ℕ) : ℝ)
          ≤ ∑ _a ∈ Finset.range (L - 1), ((K : ℝ) / R) / ((7 / 8 : ℝ) * (K : ℝ)) :=
        Finset.sum_le_sum hterm
      _ = ((L - 1 : ℕ) : ℝ) * (((K : ℝ) / R) / ((7 / 8 : ℝ) * (K : ℝ))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (L : ℝ) * (((K : ℝ) / R) / ((7 / 8 : ℝ) * (K : ℝ))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le L 1) (by positivity)
      _ = (8 / 7 : ℝ) * ((L : ℝ) / R) := by field_simp [hR0.ne', hK0.ne']
  linarith

/-- Spike coverage contribution is at least `log (R / δ) - 3 / 4`. -/
private theorem cov_spike_term_ge {K L M : ℕ} {R δ : ℝ} (hL : 1 ≤ L) (hM1 : 1 ≤ M)
    (hML : M + L ≤ K + 1) (hR0 : 0 < R) (hlog : 8 ≤ Real.log (R / δ))
    (hRK_log : R * Real.log (R / δ) ≤ (K : ℝ) / 4) (hL_hi : (L : ℝ) ≤ R / (4 * Real.log (R / δ)))
    (hM_ge : (K : ℝ) / R - 1 ≤ (M : ℝ)) (hM_le : (M : ℝ) ≤ (K : ℝ) / R) :
    Real.log (R / δ) - 3 / 4 ≤
      (R * Real.log (R / δ)) * ((((K - L).choose (M - 1) : ℕ) : ℝ) / (K.choose M : ℝ)) := by
  have hK0 : (0 : ℝ) < (K : ℝ) := by nlinarith
  have h32RK : 32 * R ≤ (K : ℝ) := by nlinarith
  have hLK : L ≤ K := by
    have : (L : ℝ) ≤ R := hL_hi.trans (div_le_self hR0.le (by linarith))
    exact_mod_cast (by linarith : (L : ℝ) ≤ (K : ℝ))
  have hKL78 : (7 / 8 : ℝ) * (K : ℝ) ≤ ((K - L : ℕ) : ℝ) := by
    have : (L : ℝ) ≤ R := hL_hi.trans (div_le_self hR0.le (by linarith))
    rw [Nat.cast_sub hLK]; linarith
  rw [choose_cov_spike_eq_prod hL hM1 hML,
    show R * Real.log (R / δ) * ((M : ℝ) / (K : ℝ) *
      ∏ a ∈ Finset.range (L - 1), (1 - ((M - 1 : ℕ) : ℝ) / ((K - 1 - a : ℕ) : ℝ))) =
      (R * (M : ℝ) / (K : ℝ)) * Real.log (R / δ) *
        ∏ a ∈ Finset.range (L - 1), (1 - ((M - 1 : ℕ) : ℝ) / ((K - 1 - a : ℕ) : ℝ)) by ring]
  have hRM : 1 - R / (K : ℝ) ≤ R * (M : ℝ) / (K : ℝ) := by
    rw [le_div_iff₀ hK0]
    have hm := mul_le_mul_of_nonneg_left hM_ge hR0.le
    rw [mul_sub, mul_div_cancel₀ _ hR0.ne', mul_one] at hm
    nlinarith [div_mul_cancel₀ R hK0.ne']
  have hprod_ge := cov_spike_prod_ge hL hM1 hML hR0 hM_le hKL78
  have hLR_log : (L : ℝ) / R * Real.log (R / δ) ≤ 1 / 4 := by
    have h := (le_div_iff₀ (by positivity : 0 < 4 * Real.log (R / δ))).mp hL_hi
    rw [div_mul_eq_mul_div, div_le_iff₀ hR0]; linarith
  have hRK_err : (R / (K : ℝ)) * Real.log (R / δ) ≤ 1 / 4 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hK0]; linarith
  have hfac2 : 0 ≤ 1 - (8 / 7 : ℝ) * ((L : ℝ) / R) := by
    have hL32 : (L : ℝ) ≤ R / 32 :=
      hL_hi.trans (div_le_div_of_nonneg_left hR0.le (by norm_num) (by linarith))
    have : (L : ℝ) / R ≤ 1 / 32 := (div_le_iff₀ hR0).mpr (by linarith)
    linarith
  have hlog0 : 0 ≤ Real.log (R / δ) := by linarith
  have hmul := mul_le_mul (mul_le_mul_of_nonneg_right hRM hlog0) hprod_ge hfac2
    (mul_nonneg (by positivity) hlog0)
  have hnonneg : 0 ≤ (8 / 7 : ℝ) * (R / (K : ℝ)) * ((L : ℝ) / R) * Real.log (R / δ) := by positivity
  have hexp : (1 - R / (K : ℝ)) * Real.log (R / δ) * (1 - (8 / 7 : ℝ) * ((L : ℝ) / R)) =
      Real.log (R / δ) - (R / (K : ℝ)) * Real.log (R / δ) -
        (8 / 7 : ℝ) * ((L : ℝ) / R * Real.log (R / δ)) +
        (8 / 7 : ℝ) * (R / (K : ℝ)) * ((L : ℝ) / R) * Real.log (R / δ) := by ring
  linarith

/-- **Phase 2 cumulative coverage lower bound**: at `L ≤ R / (4 * log (R / δ))`, combining the
ideal-Soliton tail `log (K / L)` and the Robust Soliton spike `τ(⌊K / R⌋₊)` yields
`K * β * ltCoverageProb K (robustSoliton K R δ) L ≥ log (K / L) + log (R / δ) - 3 / 4`. -/
theorem robustSoliton_cov_sum_ge {K L : ℕ} {R δ : ℝ}
    (hL : 1 ≤ L) (hδ : 0 < δ) (hδR : δ < R) (hR8 : 8 ≤ R)
    (hlog : 8 ≤ Real.log (R / δ)) (hRK_log : R * Real.log (R / δ) ≤ (K : ℝ) / 4)
    (hL_hi : (L : ℝ) ≤ R / (4 * Real.log (R / δ))) :
    Real.log ((K : ℝ) / (L : ℝ)) + Real.log (R / δ) - 3 / 4 ≤
      (K : ℝ) * robustSolitonNorm K R δ * ltCoverageProb K (robustSoliton K R δ) L := by
  have hR0 : 0 < R := by linarith
  have hK0 : (0 : ℝ) < (K : ℝ) := by nlinarith
  have hK64 : 64 ≤ K := by exact_mod_cast (by nlinarith : (64 : ℝ) ≤ (K : ℝ))
  have hKne : K ≠ 0 := by omega
  have h32RK : 32 * R ≤ (K : ℝ) := by nlinarith
  have hLK : L ≤ K := by
    have : (L : ℝ) ≤ R := hL_hi.trans (div_le_self hR0.le (by linarith))
    exact_mod_cast (by linarith : (L : ℝ) ≤ (K : ℝ))
  have hβ0 : robustSolitonNorm K R δ ≠ 0 := by
    linarith [one_le_robustSolitonNorm (K := K) hδ hδR]
  have hsplit : (K : ℝ) * robustSolitonNorm K R δ * ltCoverageProb K (robustSoliton K R δ) L =
      (K : ℝ) * ltCoverageProb K (idealSoliton K) L +
        (K : ℝ) * ltCoverageProb K (robustSolitonTau K R δ) L := by
    have hlin : robustSolitonNorm K R δ * ltCoverageProb K (robustSoliton K R δ) L =
        ltCoverageProb K (idealSoliton K) L + ltCoverageProb K (robustSolitonTau K R δ) L := by
      unfold ltCoverageProb robustSoliton
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => by field_simp [hβ0]
    rw [mul_assoc, hlin, mul_add]
  rw [hsplit, idealSoliton_cov_sum_eq hL hLK]
  set M := ⌊(K : ℝ) / R⌋₊
  have hM32 : 32 ≤ M := Nat.le_floor (by exact_mod_cast ((le_div_iff₀ hR0).mpr h32RK))
  have hM_le : (M : ℝ) ≤ (K : ℝ) / R := Nat.floor_le (by positivity)
  have hML : M + L ≤ K + 1 := by
    have h1 : (M : ℝ) ≤ (K : ℝ) / 8 :=
      hM_le.trans (div_le_div_of_nonneg_left hK0.le (by norm_num) hR8)
    have h2 : (L : ℝ) ≤ R := hL_hi.trans (div_le_self hR0.le (by linarith))
    exact Nat.le_succ_of_le (by exact_mod_cast (by linarith : (M : ℝ) + (L : ℝ) ≤ (K : ℝ)))
  have hspike_le : (R * Real.log (R / δ)) *
      ((((K - L).choose (M - 1) : ℕ) : ℝ) / (K.choose M : ℝ)) ≤
      (K : ℝ) * ltCoverageProb K (robustSolitonTau K R δ) L := by
    have heq : (R * Real.log (R / δ)) *
        ((((K - L).choose (M - 1) : ℕ) : ℝ) / (K.choose M : ℝ)) =
        (K : ℝ) * (robustSolitonTau K R δ M *
          ((((K - L).choose (M - 1) : ℕ) : ℝ) / (K.choose M : ℝ))) := by
      simp only [robustSolitonTau, hKne, ↓reduceIte, lt_irrefl, and_false, show 1 ≤ M by omega,
        and_self, M]
      field_simp [hK0.ne']
    rw [heq, ltCoverageProb, Finset.mul_sum]
    exact Finset.single_le_sum (f := fun d => (K : ℝ) * (robustSolitonTau K R δ d *
      ((((K - L).choose (d - 1) : ℕ) : ℝ) / (K.choose d : ℝ))))
      (fun d _ => mul_nonneg hK0.le (mul_nonneg (robustSolitonTau_nonneg hδ hδR d) (by positivity)))
      (show M ∈ Finset.Icc 1 (K - L + 1) from Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hrho_ge := log_div_le_sum_inv hL hLK
  have hsp_ge := cov_spike_term_ge hL (by omega) hML hR0 hlog hRK_log hL_hi
    (by linarith [Nat.lt_floor_add_one ((K : ℝ) / R)]) hM_le
  linarith

end Cslib.Code.LTCodes
