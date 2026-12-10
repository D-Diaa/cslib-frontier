/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module

import CslibFrontier.Foundations.Data.Code.LTCodes
import CslibFrontier.Foundations.Data.Code.LTCodes.Basic
import CslibFrontier.Foundations.Data.Code.LTCodes.Bounds
import CslibFrontier.Foundations.Data.Code.LTCodes.Concentration
import CslibFrontier.Foundations.Data.Code.LTCodes.Coupling
import CslibFrontier.Foundations.Data.Code.LTCodes.Coverage
import CslibFrontier.Foundations.Data.Code.LTCodes.Ensemble
import CslibFrontier.Foundations.Data.Code.LTCodes.Peeling
import CslibFrontier.Foundations.Data.Code.LTCodes.Recovery
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.ZMod.Basic

set_option linter.privateModule false

/-!
# Tests: LT Codes Core Distributions, Peeling Decoder, and Bounds

Checked concrete witnesses for `Cslib.Code.LTCodes`:

1. `witness_idealSoliton_K4`: exact expected degree `1 / 4 + 1 + 1 / 2 + 1 / 3` for Ideal Soliton
   at `K = 4`.
2. `witness_ltPeel_K3`: computational `decide` witness of 3-symbol peeling completeness and
   encoding injectivity over `ZMod 2`, paired with a stopping-set failure witness and a
   subset boundary check.
3. `witness_robustSoliton_bounds_params`: concrete non-vacuous parameters (`K = 2 ^ 46`,
   `R = 2 ^ 34`, `δ = 1 / 4`) satisfying the Robust Soliton overhead, expected-degree,
   Phase 1A/1B release, and Phase 2 coverage bounds.
4. `witness_releaseTimePMF_K3`: concrete `releaseStep` checks by `decide` and exact
   `releaseTimePMF` marginal evaluations `1 / 3` under `idealSolitonPMF` at `K = 3`.
5. `witness_abstractRippleFail_late_params` and `witness_lt_robustSoliton_recovery_params`:
   concrete `(K = 2 ^ 46, R = 2 ^ 34, δ = 1 / 4, N = 2 ^ 46 + 2 ^ 40)` witnesses instantiating
   `ltGraphPMF_peelFail_eq_abstractRippleFail`, `abstractRippleFail_late_le` (`≤ 1 / 16`), and
   `lt_robustSoliton_recovery` (`≤ 1 / 4`) with `~1.56%` overhead.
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

/-- **Concrete Witness 1 (Ideal Soliton at `K = 4`)**: exact expected degree
`1 / 4 + 1 + 1 / 2 + 1 / 3`. -/
theorem witness_idealSoliton_K4 :
    (∑ d ∈ Finset.Icc (1 : ℕ) 4, (d : ℝ) * idealSoliton 4 d) = 1 / 4 + 1 + 1 / 2 + 1 / 3 := by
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
    ltEncode_injective_of_ltPeelComplete (F := ZMod 2) hgood,
    (ltPeelComplete_iff_no_stoppingSet ltWitnessGraphK3Good).mp hgood,
    by unfold ltPeelComplete; decide, ?_, ?_⟩
  · refine ⟨Finset.univ_nonempty, fun j => ?_⟩
    fin_cases j <;> decide
  · intro ⟨_, hno1⟩
    exact hno1 0 (by decide)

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
  have hlog2_lo : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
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

/-- **Concrete Witness 4 (Release Step and `releaseTimePMF` at `K = 3`)**: checks
`releaseStep` directly by `decide` and verifies `releaseTimePMF` assigns mass `1 / 3` at steps
`0` and `1` under `idealSolitonPMF`. -/
theorem witness_releaseTimePMF_K3 :
    let hK : 1 ≤ 3 := by decide
    releaseStep hK ({0} : Finset (Fin 3)) = 0 ∧
    releaseStep hK ({0, 2} : Finset (Fin 3)) = 1 ∧
    (releaseTimePMF hK (idealSolitonPMF hK) 0).toReal = 1 / 3 ∧
    (releaseTimePMF hK (idealSolitonPMF hK) 1).toReal = 1 / 3 := by
  intro hK
  have hzero : (releaseTimePMF hK (idealSolitonPMF hK) 0).toReal = 1 / 3 := by
    change (releaseTimePMF hK (idealSolitonPMF hK) ⟨0, hK⟩).toReal = 1 / 3
    rw [releaseTimePMF_zero_toReal hK (idealSolitonPMF hK), idealSolitonPMF, PMF.ofFintype_apply,
      ENNReal.toReal_ofReal (idealSoliton_nonneg 3 1)]
    norm_num [idealSoliton]
  have hsucc : (releaseTimePMF hK (idealSolitonPMF hK) 1).toReal = 1 / 3 := by
    rw [releaseTimePMF_succ_toReal hK (idealSolitonPMF hK) (t := 1) (by decide)]
    rw [show 3 - (1 : Fin 3).val = 2 by decide]
    have hw : ltReleaseProb 3 (fun d => if h : d ∈ Finset.Icc 1 3 then
          (idealSolitonPMF hK ⟨d, h⟩).toReal else 0) 2 =
        ltReleaseProb 3 (idealSoliton 3) 2 := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd' := Finset.mem_Icc.mp hd
      have hm : d ∈ Finset.Icc 1 3 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      simp only [hm, ↓reduceDIte, idealSolitonPMF, PMF.ofFintype_apply,
        ENNReal.toReal_ofReal (idealSoliton_nonneg 3 d)]
    rw [hw]
    simpa using idealSoliton_release_prob_eq (K := 3) (L := 2) (by decide) (by decide)
  exact ⟨by decide, by decide, hzero, hsucc⟩

/-- Shared parameter-verification helper at `K = 2 ^ 46`, `R = 2 ^ 34`, `δ = 1 / 4`,
`N = 2 ^ 46 + 2 ^ 40`. -/
private theorem witness_params_2_46 :
    let K : ℕ := 2 ^ 46
    let R : ℝ := (2 ^ 34 : ℝ)
    let δ : ℝ := (1 / 4 : ℝ)
    let N : ℕ := 2 ^ 46 + 2 ^ 40
    1 ≤ K ∧ 0 < δ ∧ δ < R ∧
      8 ≤ R ∧
      8 ≤ Real.log (R / δ) ∧
      R * Real.log (R / δ) ≤ (K : ℝ) / 4 ∧
      20000 * (K : ℝ) * Real.log (4 * (K : ℝ) ^ 2 / δ) ≤ R ^ 2 ∧
      400000 * Real.log (R / δ) * Real.log (4 * (K : ℝ) ^ 2 / δ) ≤ R ∧
      robustSolitonNorm K R δ * (K : ℝ) ≤ (N : ℝ) := by
  intro K R δ N
  have hlog2_lo : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hK : 1 ≤ K := by norm_num [K]
  have hδ : 0 < δ := by norm_num [δ]
  have hδR : δ < R := by norm_num [δ, R]
  have hlogRδ : Real.log (R / δ) = 36 * Real.log 2 := by
    rw [show R / δ = (2 : ℝ) ^ (36 : ℕ) by norm_num [R, δ], Real.log_pow]
    norm_num
  have hlogKδ : Real.log (4 * (K : ℝ) ^ 2 / δ) = 96 * Real.log 2 := by
    rw [show 4 * (K : ℝ) ^ 2 / δ = (2 : ℝ) ^ (96 : ℕ) by norm_num [K, δ], Real.log_pow]
    norm_num
  have hlogKR : Real.log ((K : ℝ) / R) = 12 * Real.log 2 := by
    rw [show (K : ℝ) / R = (2 : ℝ) ^ (12 : ℕ) by norm_num [K, R], Real.log_pow]
    norm_num
  have hlog : 8 ≤ Real.log (R / δ) := by rw [hlogRδ]; linarith
  have hRK_log : R * Real.log (R / δ) ≤ (K : ℝ) / 4 := by
    rw [hlogRδ]
    dsimp [K, R]
    nlinarith
  have hR_quad : 20000 * (K : ℝ) * Real.log (4 * (K : ℝ) ^ 2 / δ) ≤ R ^ 2 := by
    rw [hlogKδ]
    dsimp [K, R]
    nlinarith
  have hR_lad : 400000 * Real.log (R / δ) * Real.log (4 * (K : ℝ) ^ 2 / δ) ≤ R := by
    rw [hlogRδ, hlogKδ]
    dsimp [R]
    nlinarith
  have hN : robustSolitonNorm K R δ * (K : ℝ) ≤ (N : ℝ) := by
    have hov := robustSoliton_overhead_le hK hδ hδR (by norm_num [K, R] : R ≤ (K : ℝ))
    rw [hlogKR, hlogRδ] at hov
    have hK0 : (0 : ℝ) < (K : ℝ) := by norm_num [K]
    have hmul := mul_le_mul_of_nonneg_right hov hK0.le
    have hsimp : (1 + R / (K : ℝ) * (1 + 12 * Real.log 2 + 36 * Real.log 2)) * (K : ℝ) =
        (K : ℝ) + R * (1 + 48 * Real.log 2) := by
      field_simp [hK0.ne']
      ring
    rw [hsimp] at hmul
    dsimp [K, R, N] at hmul ⊢
    nlinarith
  exact ⟨hK, hδ, hδR, by norm_num [R], hlog, hRK_log, hR_quad, hR_lad, hN⟩

/-- **Concrete Witness 5 (Coupling and Phase-2 Late-Step Failure Bound)**:
instantiates `ltGraphPMF_peelFail_eq_abstractRippleFail` at `K = 3, N = 4` and proves that
concrete parameters `K = 2 ^ 46`, `R = 2 ^ 34`, `δ = 1 / 4`, `N = 2 ^ 46 + 2 ^ 40` (~1.56%
overhead) satisfy every hypothesis of `abstractRippleFail_late_le`, giving late-step ripple
failure probability at most `1 / 16`. -/
theorem witness_abstractRippleFail_late_params :
    (ltGraphPMF 4 (idealSolitonPMF (by decide : 1 ≤ 3))).toOuterMeasure {G | ¬ ltPeelComplete G} =
      (abstractRipplePMF 4 (by decide : 1 ≤ 3) (idealSolitonPMF (by decide : 1 ≤ 3))).toOuterMeasure
        {fin | ∃ s : Fin 3, ¬ (fin.histRipple s).Nonempty} ∧
    let K : ℕ := 2 ^ 46
    let R : ℝ := (2 ^ 34 : ℝ)
    let δ : ℝ := (1 / 4 : ℝ)
    let N : ℕ := 2 ^ 46 + 2 ^ 40
    ∃ (hK : 1 ≤ K) (hδ : 0 < δ) (hδR : δ < R),
      ((abstractRipplePMF N hK (robustSolitonPMF hK hδ hδR)).toOuterMeasure
        {fin | ∃ s : Fin K, K - ⌊R / (4 * Real.log (R / δ))⌋₊ < s.val ∧
          ¬ (fin.histRipple s).Nonempty}).toReal ≤ (1 / 16 : ℝ) := by
  refine ⟨ltGraphPMF_peelFail_eq_abstractRippleFail (by decide : 1 ≤ 3) _, ?_⟩
  intro K R δ N
  obtain ⟨hK, hδ, hδR, hR8, hlog, hRK_log, _, hR_lad, hN⟩ := witness_params_2_46
  have hK' : 1 ≤ K := hK
  have hδ' : 0 < δ := hδ
  have hδR' : δ < R := hδR
  have hlate := abstractRippleFail_late_le (N := N) hK' hδ' hδR' hR8 hlog hRK_log hR_lad hN
  have hle : δ / 4 ≤ (1 / 16 : ℝ) := by norm_num [δ]
  exact ⟨hK', hδ', hδR', le_trans hlate hle⟩

/-- **Concrete Witness 6 (End-to-End Robust Soliton Recovery Non-Vacuity)**:
explicit parameters `K = 2 ^ 46`, `R = 2 ^ 34`, `δ = 1 / 4`, `N = 2 ^ 46 + 2 ^ 40` (`~1.56%`
overhead, `0 < δ < 1`) satisfy every hypothesis of `lt_robustSoliton_recovery` and instantiate it
to a genuine non-vacuous decoding failure bound `≤ 1 / 4`. -/
theorem witness_lt_robustSoliton_recovery_params :
    let K : ℕ := 2 ^ 46
    let R : ℝ := (2 ^ 34 : ℝ)
    let δ : ℝ := (1 / 4 : ℝ)
    let N : ℕ := 2 ^ 46 + 2 ^ 40
    ∃ (hK : 1 ≤ K) (hδ : 0 < δ) (hδR : δ < R),
      δ < 1 ∧
      8 ≤ R ∧
      8 ≤ Real.log (R / δ) ∧
      R * Real.log (R / δ) ≤ (K : ℝ) / 4 ∧
      20000 * (K : ℝ) * Real.log (4 * (K : ℝ) ^ 2 / δ) ≤ R ^ 2 ∧
      400000 * Real.log (R / δ) * Real.log (4 * (K : ℝ) ^ 2 / δ) ≤ R ∧
      robustSolitonNorm K R δ * (K : ℝ) ≤ (N : ℝ) ∧
      ((ltGraphPMF N (robustSolitonPMF hK hδ hδR)).toOuterMeasure
        {G | ¬ ltPeelComplete G}).toReal ≤ δ := by
  intro K R δ N
  obtain ⟨hK, hδ, hδR, hR8, hlog, hRK_log, hR_quad, hR_lad, hN⟩ := witness_params_2_46
  have hK' : 1 ≤ K := hK
  have hδ' : 0 < δ := hδ
  have hδR' : δ < R := hδR
  exact ⟨hK', hδ', hδR', by norm_num [δ], hR8, hlog, hRK_log, hR_quad, hR_lad, hN,
    lt_robustSoliton_recovery hK' hδ' hδR' hR8 hlog hRK_log hR_quad hR_lad hN⟩

end CslibFrontierTests.Code.LTCodes
