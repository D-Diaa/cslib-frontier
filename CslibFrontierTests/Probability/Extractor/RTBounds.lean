/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Probability.BitString.LinearHash
import CslibFrontier.Probability.Extractor.LeftoverHash
import CslibFrontier.Probability.Extractor.RTBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tests for `CslibFrontier.Probability.Extractor.RTBounds`

Concrete non-vacuity and boundary witnesses for `Cslib.Probability.IsDisperser` and the
Radhakrishnan–Ta-Shma seed and entropy-loss lower bounds:

* `concrete_strongExtractor_nonvacuous`: a concrete `LinearHash` strong extractor (`n = 21`,
  `m = 6`, `K = 2 ^ 18`, `ε = 1 / 16`) satisfying every hypothesis of
  `strongExtractor_seed_lower_bound` and `strongExtractor_entropy_loss_lower_bound` with a
  strictly positive lower bound.
* `concrete_weakExtractor_disperser_nonvacuous`: a concrete seed-outputting weak extractor
  simultaneously satisfying every hypothesis of `disperser_choose_bound`,
  `disperser_seed_lower_bound`, `extractor_seed_lower_bound`, and
  `extractor_entropy_loss_lower_bound`.
* Boundary checks for `weakExtractor_seed_passthrough` (`D = M`) and a constant-map refutation
  `¬ IsDisperser`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Probability.Extractor.RTBounds

open Cslib.Probability

/-- Concrete strong extractor witness via linear hashing (`n = 21`, `m = 6`, `K = 2 ^ 18`,
`ε = 1 / 16`): satisfies every hypothesis of `strongExtractor_seed_lower_bound` and
`strongExtractor_entropy_loss_lower_bound` with a strictly positive non-trivial seed bound. -/
theorem concrete_strongExtractor_nonvacuous :
    let Input := Fin 21 → Bool
    let Seed := Fin 6 → Fin 21 → Bool
    let Output := Fin 6 → Bool
    let K : ℕ := 2 ^ 18
    let ε : ℝ := 1 / 16
    ∃ ext : Input → Seed → Output,
      IsStrongExtractor ext 18 ε ∧
      1 ≤ K ∧ 131072 ≤ K ∧ (18 : ℝ) ≤ Real.logb 2 K ∧
      2 * K ≤ Fintype.card Input ∧ 4 * K ≤ Fintype.card Input ∧
      2 ≤ Fintype.card Output ∧ 0 < ε ∧ ε ≤ 1 / 16 ∧ ε ≤ 1 / 2 ∧
      0 < Real.log ((Fintype.card Input : ℝ) / K) / (864 * ε ^ 2) ∧
      Real.log ((Fintype.card Input : ℝ) / K) / (864 * ε ^ 2) ≤ Fintype.card Seed ∧
      (Fintype.card Output : ℝ) ≤ 262144 * K * ε ^ 2 := by
  intro Input Seed Output K ε
  let ext : Input → Seed → Output := fun x s => Cslib.BitString.LinearHash.hash s x
  have hlog8 : Real.logb 2 ((1 / 8 : ℝ)⁻¹) = 3 := by
    rw [show ((1 / 8 : ℝ)⁻¹) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  have hext : IsStrongExtractor ext 18 ε := by
    have h := Cslib.BitString.LinearHash.isStrongExtractor 21 6 (δ := 1 / 8) (by norm_num)
      (k := 18) (by rw [hlog8]; norm_num)
    rw [show (1 / 8 : ℝ) / 2 = ε by norm_num [ε]] at h
    exact h
  have hK1 : 1 ≤ K := by norm_num [K]
  have hK2 : 131072 ≤ K := by norm_num [K]
  have hk : (18 : ℝ) ≤ Real.logb 2 K := by
    rw [show (K : ℝ) = (2 : ℝ) ^ (18 : ℕ) by norm_num [K], Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  have hcardI : Fintype.card Input = 2 ^ 21 := by simp [Input]
  have hcardO : Fintype.card Output = 2 ^ 6 := by simp [Output]
  have hKN2 : 2 * K ≤ Fintype.card Input := by rw [hcardI]; norm_num [K]
  have hKN4 : 4 * K ≤ Fintype.card Input := by rw [hcardI]; norm_num [K]
  have hM : 2 ≤ Fintype.card Output := by rw [hcardO]; norm_num
  have hε0 : 0 < ε := by norm_num [ε]
  have hε16 : ε ≤ 1 / 16 := by norm_num [ε]
  have hε2 : ε ≤ 1 / 2 := by norm_num [ε]
  have hlog_pos : 0 < Real.log ((Fintype.card Input : ℝ) / K) / (864 * ε ^ 2) := by
    refine div_pos (Real.log_pos ?_) (by positivity)
    rw [hcardI]; norm_num [K]
  exact ⟨ext, hext, hK1, hK2, hk, hKN2, hKN4, hM, hε0, hε16, hε2, hlog_pos,
    strongExtractor_seed_lower_bound hext hK1 hk hKN2 hM hε0 hε16,
    strongExtractor_entropy_loss_lower_bound hext hK2 hk hKN4 hM hε0 hε2⟩

/-- Concrete weak extractor and disperser witness (`Output = Seed × (Fin 6 → Bool)`):
simultaneously satisfies every hypothesis of `disperser_choose_bound`,
`disperser_seed_lower_bound`, `extractor_seed_lower_bound`, and
`extractor_entropy_loss_lower_bound` with strictly positive non-trivial bounds. -/
theorem concrete_weakExtractor_disperser_nonvacuous :
    let Input := Fin 21 → Bool
    let Seed := Fin 6 → Fin 21 → Bool
    let Output := Seed × (Fin 6 → Bool)
    let K : ℕ := 2 ^ 18
    let ε : ℝ := 1 / 16
    ∃ ext : Input → Seed → Output,
      IsExtractor ext 18 ε ∧ IsDisperser ext K ε ∧
      0 < ε ∧ ε < 1 ∧ 1 ≤ ε * Fintype.card Output ∧
      2 * Fintype.card Seed ≤ Fintype.card Output ∧
      ⌊ε * Fintype.card Output⌋₊ + 1 + Fintype.card Seed ≤ Fintype.card Output ∧
      2 * (⌊ε * Fintype.card Output⌋₊ + 1) ≤ Fintype.card Output ∧
      0 < Fintype.card Input *
        Nat.choose (Fintype.card Output - Fintype.card Seed) (⌊ε * Fintype.card Output⌋₊ + 1) ∧
      Fintype.card Input *
          Nat.choose (Fintype.card Output - Fintype.card Seed) (⌊ε * Fintype.card Output⌋₊ + 1) <
        K * Nat.choose (Fintype.card Output) (⌊ε * Fintype.card Output⌋₊ + 1) ∧
      0 < Real.log ((Fintype.card Input : ℝ) / K) / (32 * ε) ∧
      Real.log ((Fintype.card Input : ℝ) / K) / (32 * ε) ≤ Fintype.card Seed ∧
      Real.log ((Fintype.card Input : ℝ) / K) / (864 * ε ^ 2) ≤ Fintype.card Seed ∧
      (Fintype.card Output : ℝ) ≤ 262144 * K * Fintype.card Seed * ε ^ 2 := by
  intro Input Seed Output K ε
  obtain ⟨ext0, hext0, hK1, hK2, hk, hKN2, hKN4, hM, hε0, hε16, hε2, _, _, _⟩ :=
    concrete_strongExtractor_nonvacuous
  let ext : Input → Seed → Output := fun x s => (s, ext0 x s)
  have hext : IsExtractor ext 18 ε := hext0
  have hdisp : IsDisperser ext K ε := isExtractor_isDisperser hext hK1 hk
  have hcard6 : Fintype.card (Fin 6 → Bool) = 64 := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; norm_num
  have hcardO : Fintype.card Output = Fintype.card Seed * 64 := by
    change Fintype.card (Seed × (Fin 6 → Bool)) = Fintype.card Seed * 64
    rw [Fintype.card_prod, hcard6]
  have hDpos : 1 ≤ Fintype.card Seed := Fintype.card_pos (α := Seed)
  have hεM_eq : ε * (Fintype.card Output : ℝ) = ((4 * Fintype.card Seed : ℕ) : ℝ) := by
    rw [hcardO]; push_cast; dsimp only [ε]; ring
  have hfloor : ⌊ε * Fintype.card Output⌋₊ = 4 * Fintype.card Seed := by
    rw [hεM_eq, Nat.floor_natCast]
  have hε1 : ε < 1 := by norm_num [ε]
  have hεM : 1 ≤ ε * Fintype.card Output := by
    rw [hεM_eq]; exact_mod_cast (by omega : 1 ≤ 4 * Fintype.card Seed)
  have hDM : 2 * Fintype.card Seed ≤ Fintype.card Output := by omega
  have htD : ⌊ε * Fintype.card Output⌋₊ + 1 + Fintype.card Seed ≤ Fintype.card Output := by omega
  have htM : 2 * (⌊ε * Fintype.card Output⌋₊ + 1) ≤ Fintype.card Output := by omega
  have hch_pos : 0 < Fintype.card Input *
      Nat.choose (Fintype.card Output - Fintype.card Seed) (⌊ε * Fintype.card Output⌋₊ + 1) :=
    Nat.mul_pos (Fintype.card_pos (α := Input)) (Nat.choose_pos (by omega))
  have hlog32_pos : 0 < Real.log ((Fintype.card Input : ℝ) / K) / (32 * ε) := by
    refine div_pos (Real.log_pos ?_) (by positivity)
    have hcardI : Fintype.card Input = 2 ^ 21 := by simp [Input]
    rw [hcardI]; norm_num [K]
  exact ⟨ext, hext, hdisp, hε0, hε1, hεM, hDM, htD, htM, hch_pos,
    disperser_choose_bound hdisp hε0 hε1 htD, hlog32_pos,
    disperser_seed_lower_bound hdisp hε0 hε1 hεM hDM htM,
    extractor_seed_lower_bound hext hK1 hk hKN2 hDM hε0 hε16,
    extractor_entropy_loss_lower_bound hext hK2 hk hKN4 hDM hε0 hε2⟩

/-- Sharpness boundary check: `weakExtractor_seed_passthrough` produces a valid `(0, 0)`-extractor
with `Output = Seed` (`M = D`), violating the `2 * D ≤ M` hypothesis. -/
example : IsExtractor (fun (_ : Fin 4 → Bool) (s : Bool) => s) 0 0 ∧
    ¬ (2 * Fintype.card Bool ≤ Fintype.card Bool) :=
  ⟨weakExtractor_seed_passthrough _ _, by decide⟩

open Classical in
/-- Non-disperser refutation check: a constant function onto `Fin 4` is not `(1, 1 / 2)`-dispersing.
-/
example : ¬ IsDisperser (fun (_ : Fin 2 → Bool) (_ : Bool) => (0 : Fin 4)) 1 (1 / 2) := by
  intro h
  have h1 := h {0} (by simp)
  rw [Fintype.card_fin] at h1
  norm_num at h1

end CslibFrontierTests.Probability.Extractor.RTBounds
