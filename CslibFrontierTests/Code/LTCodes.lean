/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module

import CslibFrontier.Foundations.Data.Code.LTCodes.Basic
import CslibFrontier.Foundations.Data.Code.LTCodes.Bounds
import CslibFrontier.Foundations.Data.Code.LTCodes.Peeling
import Mathlib.Data.ZMod.Basic

set_option linter.privateModule false

/-!
# Tests: LT Codes Core Distributions, Peeling Decoder, and Bounds

Checked concrete witnesses for `Cslib.Code.LTCodes`:

1. `witness_idealSoliton_K4`: exact normalization `1`, release probability `1 / 4` at `L = 1, 2, 3`,
   and expected degree `1 / 4 + 1 + 1 / 2 + 1 / 3` for Ideal Soliton at `K = 4`.
2. `witness_ltPeel_K3`: computational `decide` witness of 3-symbol peeling completeness and
   encoding injectivity over `ZMod 2`, paired with a stopping-set failure witness and a
   subset boundary check.
3. `witness_robustSoliton_bounds_params`: concrete non-vacuous parameters (`K = 2 ^ 46`,
   `R = 2 ^ 34`, `δ = 1 / 4`) satisfying the Robust Soliton overhead, expected-degree,
   Phase 1A/1B release, and Phase 2 coverage bounds.
-/

namespace CslibFrontierTests.Code.LTCodes

open Cslib.Code.LTCodes
open scoped BigOperators

/-- Concrete 3-symbol peeling-complete graph over `K = 3`: `{0}`, `{0, 1}`, `{1, 2}`. -/
def ltWitnessGraphK3Good : Fin 3 → Finset (Fin 3)
  | 0 => {0}
  | 1 => {0, 1}
  | 2 => {1, 2}

/-- Concrete 2-symbol non-recoverable stopping-set graph over `K = 3`: `{0, 1}`, `{1, 2}`. -/
def ltWitnessGraphK3Bad : Fin 2 → Finset (Fin 3)
  | 0 => {0, 1}
  | 1 => {1, 2}

/-- **Concrete Witness 1 (Ideal Soliton at `K = 4`)**: exact normalization `∑ ρ = 1`, exact release
probability `1 / 4` at `L = 1, 2, 3`, and exact expected degree `1 / 4 + 1 + 1 / 2 + 1 / 3`. -/
theorem witness_idealSoliton_K4 :
    (∑ d ∈ Finset.Icc 1 4, idealSoliton 4 d) = 1 ∧
    ltReleaseProb 4 (idealSoliton 4) 1 = 1 / 4 ∧
    ltReleaseProb 4 (idealSoliton 4) 2 = 1 / 4 ∧
    ltReleaseProb 4 (idealSoliton 4) 3 = 1 / 4 ∧
    (∑ d ∈ Finset.Icc (1 : ℕ) 4, (d : ℝ) * idealSoliton 4 d) = 1 / 4 + 1 + 1 / 2 + 1 / 3 := by
  refine ⟨sum_idealSoliton_eq_one (by norm_num),
    by simpa using idealSoliton_release_prob_eq (K := 4) (L := 1) (by norm_num) (by norm_num),
    by simpa using idealSoliton_release_prob_eq (K := 4) (L := 2) (by norm_num) (by norm_num),
    by simpa using idealSoliton_release_prob_eq (K := 4) (L := 3) (by norm_num) (by norm_num), ?_⟩
  simp [Finset.sum_Icc_succ_top, idealSoliton]
  norm_num

/-- **Concrete Witness 2 (Peeling Decoder at `K = 3` over `ZMod 2`)**:
3-symbol peeling recovery and encoding injectivity verified on `x = ![1, 0, 1]`, paired with a
2-symbol stopping-set failure example (`¬ ltPeelComplete` and `IsStoppingSet Finset.univ`) and a
non-stopping subset witness (`¬ IsStoppingSet ltWitnessGraphK3Bad {0, 2}`). -/
theorem witness_ltPeel_K3 :
    let x : Fin 3 → ZMod 2 := ![1, 0, 1]
    ltPeelComplete ltWitnessGraphK3Good ∧
    (∀ i : Fin 3, (ltPeel (ltEncode ltWitnessGraphK3Good x)).recovered i = some (x i)) ∧
    Function.Injective
      (fun y : Fin 3 → ZMod 2 => fun j => (ltEncode ltWitnessGraphK3Good y j).value) ∧
    (∀ U : Finset (Fin 3), ¬ IsStoppingSet ltWitnessGraphK3Good U) ∧
    ¬ ltPeelComplete ltWitnessGraphK3Bad ∧
    IsStoppingSet ltWitnessGraphK3Bad Finset.univ ∧
    ¬ IsStoppingSet ltWitnessGraphK3Bad {0, 2} := by
  have hgood : ltPeelComplete ltWitnessGraphK3Good := by unfold ltPeelComplete; decide
  refine ⟨hgood, by decide,
    (ltEncode_injective_of_ltPeelComplete (F := ZMod 2) hgood).1,
    (ltPeelComplete_iff_no_stoppingSet ltWitnessGraphK3Good).mp hgood,
    by unfold ltPeelComplete; decide, ?_, ?_⟩
  · refine ⟨Finset.univ_nonempty, fun j => ?_⟩
    fin_cases j <;> decide
  · intro ⟨_, hno1⟩
    exact hno1 0 (by decide)

/-- Elementary bounds `1 / 2 ≤ log 2 ≤ 1` derived directly from `x + 1 ≤ exp x`. -/
private theorem log_two_bounds : (1 / 2 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 1 := by
  constructor
  · have h1 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
      rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 2 : ℝ)).le
      rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at hm; linarith
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h2
  · have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    simpa [Real.log_exp] using Real.log_le_log (by norm_num) h1

/-- **Concrete Witness 3 (Non-Vacuous Robust Soliton Analytic Bounds)**:
concrete parameters `K = 2 ^ 46`, `R = 2 ^ 34`, `δ = 1 / 4` satisfy every hypothesis of
`robustSoliton_overhead_le`, `expectedDegree_robustSoliton_le_log`,
`robustSoliton_release_ge_phase1A`, `robustSoliton_release_ge_phase1B`, and
`robustSoliton_cov_sum_ge`, establishing non-vacuous sub-2% overhead and release/coverage bounds. -/
theorem witness_robustSoliton_bounds_params :
    let K : ℕ := 2 ^ 46
    let R : ℝ := (2 ^ 34 : ℝ)
    let δ : ℝ := (1 / 4 : ℝ)
    ∃ _ : 1 ≤ K, ∃ _ : 0 < δ, ∃ _ : δ < R,
      robustSolitonNorm K R δ ≤ 1 + (1 + 48 * Real.log 2) / 2 ^ 12 ∧
      ∑ d ∈ Finset.Icc 1 K, (d : ℝ) * robustSoliton K R δ d ≤ 2 + 192 * Real.log 2 ∧
      1 + R / ((2 ^ 35 : ℝ) + 1) ≤
        (K : ℝ) * robustSolitonNorm K R δ * ltReleaseProb K (robustSoliton K R δ) (2 ^ 35) ∧
      1 + (1 : ℝ) / 18 ≤
        (K : ℝ) * robustSolitonNorm K R δ * ltReleaseProb K (robustSoliton K R δ) (2 ^ 33) ∧
      Real.log ((K : ℝ) / (2 ^ 20 : ℝ)) + Real.log (R / δ) - 3 / 4 ≤
        (K : ℝ) * robustSolitonNorm K R δ * ltCoverageProb K (robustSoliton K R δ) (2 ^ 20) := by
  intro K R δ
  obtain ⟨hlog2_lo, hlog2_hi⟩ := log_two_bounds
  have hK : 1 ≤ K := by norm_num [K]
  have hδ : 0 < δ := by norm_num [δ]
  have hδR : δ < R := by norm_num [δ, R]
  have hR8 : 8 ≤ R := by norm_num [R]
  have hRK : R ≤ (K : ℝ) := by norm_num [K, R]
  have hlogRδ : Real.log (R / δ) = 36 * Real.log 2 := by
    rw [show R / δ = (2 : ℝ) ^ (36 : ℕ) by norm_num [R, δ], Real.log_pow]; norm_num
  have hlogKR : Real.log ((K : ℝ) / R) = 12 * Real.log 2 := by
    rw [show (K : ℝ) / R = (2 : ℝ) ^ (12 : ℕ) by norm_num [K, R], Real.log_pow]; norm_num
  have hlogKδ : Real.log ((K : ℝ) / δ) = 48 * Real.log 2 := by
    rw [show (K : ℝ) / δ = (2 : ℝ) ^ (48 : ℕ) by norm_num [K, δ], Real.log_pow]; norm_num
  have hlog : 8 ≤ Real.log (R / δ) := by rw [hlogRδ]; linarith
  have hov := robustSoliton_overhead_le hK hδ hδR hRK
  rw [hlogKR, hlogRδ] at hov
  have hov' : robustSolitonNorm K R δ ≤ 1 + (1 + 48 * Real.log 2) / 2 ^ 12 := by
    convert hov using 2; dsimp [K, R]; ring
  have hdeg := expectedDegree_robustSoliton_le_log hK hδ (by norm_num [δ]) hδR hRK
  rw [hlogKδ] at hdeg
  have hdeg' : ∑ d ∈ Finset.Icc 1 K, (d : ℝ) * robustSoliton K R δ d ≤ 2 + 192 * Real.log 2 := by
    linarith
  have h1A := robustSoliton_release_ge_phase1A (K := K) (L := 2 ^ 35) (R := R) (δ := δ)
    (by norm_num) (by norm_num [K]) hδ hδR (by norm_num [R]) (by norm_num [K, R]) hlog
  have h1B := robustSoliton_release_ge_phase1B (K := K) (L := 2 ^ 33) (R := R) (δ := δ)
    (by norm_num) hδ hδR hR8 (by norm_num [K, R]) hlog
    (by
      rw [hlogRδ]
      have hpos : (0 : ℝ) < 8 * (36 * Real.log 2) := by positivity
      rw [div_le_iff₀ hpos]
      dsimp [R]; nlinarith)
    (by norm_num [R])
  have h2 := robustSoliton_cov_sum_ge (K := K) (L := 2 ^ 20) (R := R) (δ := δ)
    (by norm_num) hδ hδR hR8 hlog (by rw [hlogRδ]; dsimp [K, R]; nlinarith)
    (by
      rw [hlogRδ]
      have hpos : (0 : ℝ) < 4 * (36 * Real.log 2) := by positivity
      rw [le_div_iff₀ hpos]
      dsimp [R]; nlinarith)
  exact ⟨hK, hδ, hδR, hov', hdeg',
    by convert h1A using 2; norm_num, h1B, by convert h2 using 2; norm_num⟩

end CslibFrontierTests.Code.LTCodes
