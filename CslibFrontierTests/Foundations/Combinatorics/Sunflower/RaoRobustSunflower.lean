/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Combinatorics.Sunflower.RaoRobustSunflower
import Mathlib.Tactic.NormNum

/-!
# Checked Non-Vacuity Witnesses for `Sunflower.RaoRobustSunflower`

Exercises the inhomogeneous `ℚ`-valued Bernoulli measure and cover-cost bounds, the base-`5`
two-parameter spread lemma, weak-inequality antichain/uniform robust sunflower extraction,
`< 5 r` pairwise-disjoint extraction, and `(w + 1)`-free non-uniform sunflower and plucking bounds
on concrete witnesses, verifying zero-`Real` / zero-`Complex` isolation.
-/

assert_not_exists Real
assert_not_exists Complex

namespace CslibFrontierTests.Foundations.Combinatorics.Sunflower.RaoRobustSunflower

open Cslib Cslib.SetFamily

/-- Concrete inhomogeneous Bernoulli evaluation on `Fin 2` (`p 0 = 1 / 3`, `p 1 = 1 / 2`) for
`H = {{0}, {1}}`, alongside `ratInhomBernProb_univ` and `ratInhomBernProb_const`. -/
example :
    let p : Fin 2 → ℚ := fun i => if i = 0 then 1 / 3 else 1 / 2
    let H : Finset (Finset (Fin 2)) := {{0}, {1}}
    ratInhomBernProb p (upperClosure H) = 2 / 3 ∧
      ratInhomBernProb p Finset.univ = 1 ∧
      ratInhomBernProb (fun _ : Fin 2 => (1 / 2 : ℚ)) (upperClosure H) =
        ratBernProb (1 / 2) (upperClosure H) := by
  intro p H
  refine ⟨?_, ratInhomBernProb_univ _, ratInhomBernProb_const _ _⟩
  have hU : upperClosure H = ({{0}, {1}, {0, 1}} : Finset (Finset (Fin 2))) := by decide
  have hc0 : (Finset.univ : Finset (Fin 2)) \ {0} = {1} := by decide
  have hc1 : (Finset.univ : Finset (Fin 2)) \ {1} = {0} := by decide
  have hc01 : (Finset.univ : Finset (Fin 2)) \ {0, 1} = ∅ := by decide
  rw [ratInhomBernProb, hU, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, hc0, hc1, hc01]
  simp only [Finset.prod_singleton, Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1),
    Finset.prod_empty, p]
  norm_num

/-- Concrete non-vacuous witnesses for `inhom_paleyZygmund_coverCost_le`,
`inhom_halving_coverCost_le`, and `inhom_halving_coverCost_le_min` on `H = {{0}, {1}}` on `Fin 2`
with non-constant weights `q 0 = 1 / 4`, `q 1 = 1 / 2` (minimum cover cost `3 / 4`). -/
example :
    let q : Fin 2 → ℚ := fun i => if i = 0 then 1 / 4 else 1 / 2
    let H : Finset (Finset (Fin 2)) := {{0}, {1}}
    (3 / 4 : ℚ) ≤ (1 + 1 / 2) ^ 1 * ratInhomBernProb (inhomOddsStep q (1 / 2)) (upperClosure H) ∧
      (3 / 4 : ℚ) ≤ (5 / 4) * ratInhomBernProb
        (fun x => 1 - (1 / (4 * q x + 1)) ^ (Nat.log 2 1 + 1)) (upperClosure H) ∧
      (3 / 4 : ℚ) ≤ (5 / 4) * ratInhomBernProb
        (fun x => min 1 (4 * ((Nat.log 2 1 + 1 : ℕ) : ℚ) * q x)) (upperClosure H) := by
  intro q H
  have hq : ∀ x : Fin 2, 0 ≤ q x := by
    intro x
    dsimp only [q]
    split_ifs <;> norm_num
  have hcov : ∀ G : Finset (Finset (Fin 2)), (∀ S ∈ H, ∃ T ∈ G, T ⊆ S) →
      (3 / 4 : ℚ) ≤ ∑ T ∈ G, ratProdWt q T := by
    intro G hG
    have h0' : ∀ T : Finset (Fin 2), 0 ≤ ratProdWt q T := fun T => by
      induction T using Finset.induction_on with
      | empty => simp [ratProdWt]
      | insert a s ha ih =>
        rw [ratProdWt, Finset.prod_insert ha]
        exact mul_nonneg (hq a) ih
    have h0 : ∀ T ∈ G, 0 ≤ ratProdWt q T := fun T _ => h0' T
    by_cases hem : (∅ : Finset (Fin 2)) ∈ G
    · have h1 : ratProdWt q ∅ ≤ ∑ T ∈ G, ratProdWt q T :=
        Finset.single_le_sum h0 hem
      have h1' : ratProdWt q ∅ = 1 := by simp [ratProdWt]
      linarith
    · obtain ⟨T₀, hT₀G, hT₀sub⟩ := hG {0} (by decide)
      obtain ⟨T₁, hT₁G, hT₁sub⟩ := hG {1} (by decide)
      have hT₀ : T₀ = {0} := by
        rcases Finset.subset_singleton_iff.mp hT₀sub with rfl | rfl
        · exact absurd hT₀G hem
        · rfl
      have hT₁ : T₁ = {1} := by
        rcases Finset.subset_singleton_iff.mp hT₁sub with rfl | rfl
        · exact absurd hT₁G hem
        · rfl
      have hsub : ({({0} : Finset (Fin 2)), {1}} : Finset (Finset (Fin 2))) ⊆ G := by
        intro T hT
        simp only [Finset.mem_insert, Finset.mem_singleton] at hT
        rcases hT with rfl | rfl
        · exact hT₀ ▸ hT₀G
        · exact hT₁ ▸ hT₁G
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub fun T hTG _ => h0 T hTG
      have hval : ∑ T ∈ ({({0} : Finset (Fin 2)), {1}} : Finset (Finset (Fin 2))),
          ratProdWt q T = 3 / 4 := by
        rw [Finset.sum_pair (by decide)]
        simp only [ratProdWt, Finset.prod_singleton, q]
        norm_num
      linarith
  have hw : ∀ S ∈ H, S.card ≤ 1 := by decide
  exact ⟨inhom_paleyZygmund_coverCost_le hw hq (by norm_num) hcov,
    inhom_halving_coverCost_le hw hq hcov, inhom_halving_coverCost_le_min hw hq hcov⟩

/-- Concrete boundary values and strict domination
`raoSunflowerBase 3 16 = 60 ≤ 70 = (5 * 3 - 1) * (Nat.log 2 16 + 1) < 200 = ratSunflowerBase 3 16`.
-/
example :
    raoSunflowerBase 2 10 = 32 ∧
      raoSunflowerBase 3 16 = 60 ∧
      raoSunflowerBase 3 16 ≤ (5 * 3 - 1) * (Nat.log 2 16 + 1) ∧
      raoSunflowerBase 3 16 < ratSunflowerBase 3 16 :=
  ⟨rfl, rfl, (raoSunflowerBase_le_five_mul_sub_one (by decide) 16).1,
    raoSunflowerBase_lt_ratSunflowerBase 3 16⟩

/-- Concrete non-vacuous witnesses for `raoSpread_base5_hit_gt`,
`exists_isRobustSunflower_of_uniform_pow_le`,
`exists_pairwiseDisjoint_of_isRatSpread_raoSunflowerBase`, and
`containsSunflower_of_antichain_raoSunflowerBase_pow_le` on the `8` singletons of `Fin 8`. -/
example :
    let F8 : Finset (Finset (Fin 8)) := Finset.univ.image fun i : Fin 8 => ({i} : Finset (Fin 8))
    1 - (1 / 2 : ℚ) < ratBernProb (1 / 2) (upperClosure F8) ∧
      (∃ S ⊆ F8, ∃ K : Finset (Fin 8), IsRobustSunflower (1 / 2) (1 / 2) S K) ∧
      (∃ D ⊆ F8, D.card = 2 ∧ (D : Set (Finset (Fin 8))).Pairwise Disjoint) ∧
      ContainsSunflower 2 F8 := by
  intro F8
  have hF8card : F8.card = 8 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => Finset.singleton_injective h),
      Finset.card_univ, Fintype.card_fin]
  have hF8unif : ∀ S ∈ F8, S.card = 1 := fun S hS => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hS
    exact Finset.card_singleton i
  have hF8ant : ∀ A ∈ F8, ∀ B ∈ F8, A ⊆ B → A = B := fun A hA B hB hAB =>
    Finset.eq_of_subset_of_card_le hAB (by rw [hF8unif A hA, hF8unif B hB])
  have hF8pos : ∀ S ∈ F8, S.Nonempty := fun S hS =>
    Finset.card_pos.mp (by rw [hF8unif S hS]; decide)
  have hF8sp : IsRatSpread (raoSunflowerBase 2 1 : ℚ) F8 := by
    intro T
    rw [show raoSunflowerBase 2 1 = 8 by decide, hF8card]
    rcases T.eq_empty_or_nonempty with rfl | ⟨x, hxT⟩
    · simp [Finset.filter_true_of_mem, hF8card]
    · by_cases h1 : T.card = 1
      · have hle : (F8.filter (T ⊆ ·)).card ≤ 1 := Finset.card_le_one.mpr fun S₁ h₁ S₂ h₂ =>
          (Finset.eq_of_subset_of_card_le (Finset.mem_filter.mp h₁).2
            (by rw [hF8unif S₁ (Finset.mem_filter.mp h₁).1, h1])).symm.trans
          (Finset.eq_of_subset_of_card_le (Finset.mem_filter.mp h₂).2
            (by rw [hF8unif S₂ (Finset.mem_filter.mp h₂).1, h1]))
        rw [h1, pow_one]
        exact_mod_cast (show 8 * (F8.filter (T ⊆ ·)).card ≤ 8 by omega)
      · have h0 : (F8.filter (T ⊆ ·)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro S hS hTS
          have hle := Finset.card_le_card hTS
          have hpos := Finset.card_pos.mpr ⟨x, hxT⟩
          rw [hF8unif S hS] at hle
          omega
        simp [h0]
  have hf : ⌊(1 / 2 : ℚ)⁻¹⌋₊ = 2 := by
    rw [show (1 / 2 : ℚ)⁻¹ = (2 : ℕ) by norm_num, Nat.floor_natCast]
  have hthresh : ((4 * (Nat.log 5 ⌊(1 / 2 : ℚ)⁻¹⌋₊ + 1) * (Nat.log 2 1 + 1) : ℕ) : ℚ) ≤
      (1 / 2 : ℚ) * (raoSunflowerBase 2 1 : ℚ) := by
    rw [hf, show Nat.log 5 2 = 0 by decide, show Nat.log 2 1 = 0 by decide,
      show raoSunflowerBase 2 1 = 8 by decide]
    norm_num
  have hrob_large : (((4 * (Nat.log 5 ⌊(1 / 2 : ℚ)⁻¹⌋₊ + 1) * (Nat.log 2 1 + 1) : ℕ) : ℚ) /
      (1 / 2 : ℚ)) ^ 1 ≤ (F8.card : ℚ) := by
    rw [hf, hF8card, show Nat.log 5 2 = 0 by decide, show Nat.log 2 1 = 0 by decide]
    norm_num
  exact ⟨raoSpread_base5_hit_gt ⟨{0}, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
      (fun S hS => (hF8unif S hS).le) (by norm_num) (by norm_num) (by decide) hF8sp hthresh,
    exists_isRobustSunflower_of_uniform_pow_le le_rfl hF8unif (by norm_num) (by norm_num)
      (by norm_num) hrob_large,
    exists_pairwiseDisjoint_of_isRatSpread_raoSunflowerBase
      ⟨{0}, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩ hF8pos
      (fun S hS => (hF8unif S hS).le) hF8sp,
    containsSunflower_of_antichain_raoSunflowerBase_pow_le hF8ant hF8pos
      (fun S hS => (hF8unif S hS).le) (by rw [hF8card]; decide)⟩

/-- Concrete non-vacuous witnesses for `containsSunflower_of_forall_card_le_raoSunflowerBase` and
`card_pluckNormalForm_le_raoSunflowerBase` on a non-uniform family over `ℕ` at `w = 1, r = 2`. -/
example :
    let F9 : Finset (Finset ℕ) := insert ∅ ((Finset.range 8).image fun i => ({i} : Finset ℕ))
    ContainsSunflower 2 F9 ∧
      (pluckNormalForm 2 F9).card ≤ (raoSunflowerBase 2 1) ^ 1 := by
  intro F9
  have hF9w : ∀ S ∈ F9, S.card ≤ 1 := fun S hS => by
    rcases Finset.mem_insert.mp hS with rfl | hS'
    · simp
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hS'
      exact (Finset.card_singleton i).le
  have hF9card : (raoSunflowerBase 2 1) ^ 1 < F9.card := by
    have hnot : (∅ : Finset ℕ) ∉ (Finset.range 8).image fun i => ({i} : Finset ℕ) := by
      simp
    rw [show F9 = insert ∅ ((Finset.range 8).image fun i => ({i} : Finset ℕ)) from rfl,
      Finset.card_insert_of_notMem hnot,
      Finset.card_image_of_injective _ (fun _ _ h => Finset.singleton_injective h),
      Finset.card_range]
    decide
  exact ⟨containsSunflower_of_forall_card_le_raoSunflowerBase hF9w hF9card,
    card_pluckNormalForm_le_raoSunflowerBase (by decide) hF9w⟩

end CslibFrontierTests.Foundations.Combinatorics.Sunflower.RaoRobustSunflower
