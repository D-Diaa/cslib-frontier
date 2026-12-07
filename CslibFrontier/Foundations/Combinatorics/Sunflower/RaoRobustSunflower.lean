/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SetFamily.SpreadLemmaAndSunflowerBound
public import CslibFrontier.Foundations.Combinatorics.Sunflower
public import CslibFrontier.Foundations.Combinatorics.Sunflower.Pluck
public import CslibFrontier.Init
public import Mathlib.Data.Nat.Log

import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inhomogeneous Max-Multiplicative `C = 4` Spread Lemma and Full Rao Robust Sunflowers

Strictly zero-`Real`, zero-`Complex`, computable formalization over `ℚ` (`assert_not_exists Real`,
`assert_not_exists Complex`) of:

1. **Disjoint-Event Max-Multiplicative Inhomogeneous Rao / Park–Pham Cover-Cost Bound:**
   For any coordinate weight profile `q : X → ℚ` (`0 ≤ q x`) and width-`≤ ℓ` set family `H` on a
   finite ground type `X`, splitting `2 ^ X` into `upperClosure H` (where `{∅}` covers `H` at unit
   cost) and `univ \ upperClosure H` under the exact odds-ratio density
   `inhomOddsStep q a x = q x / (q x + a)` collapses trajectory error accumulation from an additive
   sum `1 + ∑ ε_j` to a trajectory maximum `max (1 + binomTailErr ℓ t a) K`
   (`inhom_coverCost_step_le`). Specializing `t = 0` yields the single-round inhomogeneous
   Paley–Zygmund cover bound `(1 + a) ^ ℓ` (`inhom_paleyZygmund_coverCost_le`), while iterating
   `t = ℓ / 2` at `a = 1 / 4` via Pascal symmetry (`binomTailErr ℓ (ℓ / 2) (1 / 4) ≤ 1 / 4`) yields
   the `5 / 4` (`hit ≥ 4 / 5`) multi-round inhomogeneous threshold bound
   (`inhom_halving_coverCost_le`, `inhom_halving_coverCost_le_min`).
2. **Base-`5` `(α, β)`-Robust Sunflower Lemma and Core-Erasure `< 5 r` Sunflower Bounds:**
   Combining `RaoEncodingStep`'s single-pass `4 / 5` hitting
   (`rao_ratBernProb_ge_of_isRatFracSpread`) and `t`-fold independent union boosting
   (`rao_spread_miss_prob_le`, effective slope `4 / log₂ 5 < 2`) gives the base-`5` two-parameter
   spread bound (`raoSpread_base5_hit_gt`).
   Pairing this with weak-inequality antichain link extraction
   (`exists_antichain_isRatSpread_link`, `exists_isRobustSunflower_of_antichain_pow_le`,
   `exists_isRobustSunflower_of_uniform_pow_le`) and integer core-erasure link extraction removes
   both the `- 1` slack on antichains and the `(w + 1)` factor on arbitrary `w`-bounded families
   (`raoSunflowerBase r w ≤ (5 * r - 1) * (⌊log₂ w⌋ + 1)`,
   `containsSunflower_of_forall_card_le_raoSunflowerBase`,
   `card_pluckNormalForm_le_raoSunflowerBase`).

## Main definitions

* `Cslib.SetFamily.ratProdWt`: coordinate product weight `∏ x ∈ T, q x` over `ℚ`.
* `Cslib.SetFamily.ratInhomBernProb`: inhomogeneous `ℚ`-valued Bernoulli product event probability
  on `2 ^ X`.
* `Cslib.SetFamily.inhomOddsStep`: exact per-round odds-ratio step `q x / (q x + a)`.
* `Cslib.SetFamily.binomTailErr`: binomial tail error `∑ r ∈ Icc (t + 1) ℓ, C(ℓ, r) a ^ r`.
* `Cslib.SetFamily.raoSunflowerBase`: sharpened integer sunflower base
  `4 * ((5 * (r - 1)) / 4 + 1) * (Nat.log 2 w + 1)`.

## Main results

* `Cslib.SetFamily.ratInhomBernProb_univ`, `Cslib.SetFamily.ratInhomBernProb_const`:
  total-probability normalization and agreement with `ratBernProb` on constant marginals.
* `Cslib.SetFamily.inhom_coverCost_step_le`: single-step max-multiplicative inhomogeneous
  cover-cost bound.
* `Cslib.SetFamily.inhom_paleyZygmund_coverCost_le`: `t = 0` single-round inhomogeneous `(1 + a)^ℓ`
  cover-cost bound.
* `Cslib.SetFamily.inhom_halving_coverCost_le`, `Cslib.SetFamily.inhom_halving_coverCost_le_min`:
  multi-round `C = 4` (`5 / 4` factor) inhomogeneous cover-cost bounds.
* `Cslib.SetFamily.raoSpread_base5_hit_gt`: base-`5` two-parameter `(α, β)`-spread lemma.
* `Cslib.SetFamily.exists_antichain_isRatSpread_link`: weak-inequality (`≤`) antichain spread-link
  extraction over `ℚ`.
* `Cslib.SetFamily.exists_isRobustSunflower_of_antichain_pow_le`,
  `Cslib.SetFamily.exists_isRobustSunflower_of_uniform_pow_le`: full Rao `(α, β)`-robust sunflower
  existence under weak cardinality threshold `((4 (⌊log₅ ⌊β⁻¹⌋⌋ + 1) (⌊log₂ w⌋ + 1)) / α) ^ w`.
* `Cslib.SetFamily.raoSunflowerBase_le_five_mul_sub_one`,
  `Cslib.SetFamily.raoSunflowerBase_lt_ratSunflowerBase`: `≤ (5 r - 1) (⌊log₂ w⌋ + 1)` bound and
  strict domination over `ratSunflowerBase`.
* `Cslib.SetFamily.exists_pairwiseDisjoint_of_isRatSpread_raoSunflowerBase`: `r` pairwise disjoint
  sets in any nonempty `IsRatSpread (raoSunflowerBase r w)` family of nonempty `≤ w`-sets on any
  ground type `α`.
* `Cslib.containsSunflower_of_antichain_raoSunflowerBase_pow_le`,
  `Cslib.containsSunflower_of_forall_card_le_raoSunflowerBase`,
  `Cslib.card_pluckNormalForm_le_raoSunflowerBase`: weak-inequality antichain and `(w + 1)`-free
  non-uniform sunflower and plucking bounds.

## References

* [R. Alweiss, S. Lovett, K. Wu, J. Zhang, *Improved bounds for the sunflower
  lemma*][AlweissLovettWuZhang2021]
* [T. Bell, S. Chueluecha, L. Warnke, *Note on sunflowers*][BellChueluechaWarnke2021]
* [P. Erdős, R. Rado, *Intersection theorems for systems of sets*][ErdosRado1960]
* [K. Frankston, J. Kahn, B. Narayanan, J. Park, *Thresholds versus fractional
  expectation-thresholds*][FrankstonKahnNarayananPark2021]
* [J. Kahn, G. Kalai, *Thresholds and expectation thresholds*][KahnKalai2007]
* [J. Park, H. T. Pham, *A proof of the Kahn–Kalai conjecture*][ParkPham2024]
* [A. Rao, *Coding for Sunflowers*][Rao2020]
* [M. Talagrand, *Are many small sets explicitly small?*][Talagrand2010Small]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.SetFamily

open Finset

/-! ### 1. Inhomogeneous `ℚ`-Valued Bernoulli Product Law and Odds-Ratio Coupling -/

/-- Coordinate product weight `∏ x ∈ T, q x` over `ℚ`. -/
@[expose] def ratProdWt {X : Type*} (q : X → ℚ) (T : Finset X) : ℚ :=
  ∏ x ∈ T, q x

private def ratInhomBernWt {X : Type*} [Fintype X] [DecidableEq X]
    (p : X → ℚ) (W : Finset X) : ℚ :=
  (∏ x ∈ W, p x) * (∏ x ∈ Finset.univ \ W, (1 - p x))

/-- Inhomogeneous `ℚ`-valued Bernoulli product probability of an event `U ⊆ 2 ^ X`. -/
@[expose] def ratInhomBernProb {X : Type*} [Fintype X] [DecidableEq X]
    (p : X → ℚ) (U : Finset (Finset X)) : ℚ :=
  ∑ W ∈ U, (∏ x ∈ W, p x) * (∏ x ∈ Finset.univ \ W, (1 - p x))

/-- Exact per-round odds-ratio coordinate density `q x / (q x + a)`. -/
@[expose] def inhomOddsStep {X : Type*} (q : X → ℚ) (a : ℚ) (x : X) : ℚ :=
  q x / (q x + a)

/-- Binomial tail error `∑ r ∈ Icc (t + 1) ℓ, C(ℓ, r) a ^ r` over `ℚ`. -/
@[expose] def binomTailErr (ℓ t : ℕ) (a : ℚ) : ℚ :=
  ∑ r ∈ Icc (t + 1) ℓ, (ℓ.choose r : ℚ) * a ^ r

private theorem ratProdWt_nonneg {X : Type*} {q : X → ℚ} (hq : ∀ x, 0 ≤ q x) (T : Finset X) :
    0 ≤ ratProdWt q T :=
  prod_nonneg fun x _ => hq x

private theorem ratInhomBernWt_nonneg {X : Type*} [Fintype X] [DecidableEq X] {p : X → ℚ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∀ x, p x ≤ 1) (W : Finset X) :
    0 ≤ ratInhomBernWt p W :=
  mul_nonneg (prod_nonneg fun x _ => hp0 x) (prod_nonneg fun x _ => sub_nonneg.2 (hp1 x))

private theorem sum_powerset_prod_mul_prod {X : Type*} [DecidableEq X] (S : Finset X)
    (a b : X → ℚ) :
    ∑ A ∈ S.powerset, (∏ x ∈ A, a x) * (∏ x ∈ S \ A, b x) = ∏ x ∈ S, (a x + b x) := by
  induction S using Finset.induction_on with
  | empty => simp only [powerset_empty, sum_singleton, prod_empty, sdiff_empty, mul_one]
  | @insert x s hx ih =>
    rw [powerset_insert, sum_union]
    · rw [sum_image]
      · have h1 : ∑ A ∈ s.powerset, (∏ y ∈ A, a y) * (∏ y ∈ insert x s \ A, b y) =
            b x * ∑ A ∈ s.powerset, (∏ y ∈ A, a y) * (∏ y ∈ s \ A, b y) := by
          rw [mul_sum]
          refine sum_congr rfl fun A hA => ?_
          have hxA : x ∉ A := fun h => hx (mem_powerset.1 hA h)
          rw [insert_sdiff_of_notMem s hxA, prod_insert (fun h => hx (sdiff_subset h))]
          ring
        have h2 : ∑ A ∈ s.powerset,
              (∏ y ∈ insert x A, a y) * (∏ y ∈ insert x s \ insert x A, b y) =
            a x * ∑ A ∈ s.powerset, (∏ y ∈ A, a y) * (∏ y ∈ s \ A, b y) := by
          rw [mul_sum]
          refine sum_congr rfl fun A hA => ?_
          have hxA : x ∉ A := fun h => hx (mem_powerset.1 hA h)
          have hsdiff : insert x s \ insert x A = s \ A := by
            ext y; simp only [mem_sdiff, mem_insert]
            have hyx : y = x → y ∉ s := fun h => h ▸ hx
            tauto
          rw [prod_insert hxA, hsdiff]
          ring
        rw [h1, h2, ih, prod_insert hx]
        ring
      · intro A hA B hB hAB
        have hxA : x ∉ A := fun h => hx (mem_powerset.1 hA h)
        have hxB : x ∉ B := fun h => hx (mem_powerset.1 hB h)
        simpa only [erase_insert hxA, erase_insert hxB] using congrArg (·.erase x) hAB
    · refine disjoint_left.2 fun A hA hAim => ?_
      obtain ⟨B, -, rfl⟩ := mem_image.1 hAim
      exact hx (mem_powerset.1 hA (mem_insert_self x B))

/-- The inhomogeneous Bernoulli weights sum to `1` over `2 ^ X`. -/
theorem ratInhomBernProb_univ {X : Type*} [Fintype X] [DecidableEq X] (p : X → ℚ) :
    ratInhomBernProb p (Finset.univ : Finset (Finset X)) = 1 := by
  have huniv : (Finset.univ : Finset (Finset X)) = (Finset.univ : Finset X).powerset := by
    ext W
    simp only [mem_univ, mem_powerset, subset_univ]
  rw [ratInhomBernProb, huniv]
  simpa only [ratInhomBernWt, add_sub_cancel, prod_const_one] using
    sum_powerset_prod_mul_prod (Finset.univ : Finset X) p (fun x => 1 - p x)

/-- Constant inhomogeneous marginals agree with homogeneous `ratBernProb`. -/
theorem ratInhomBernProb_const {X : Type*} [Fintype X] [DecidableEq X] (p : ℚ)
    (U : Finset (Finset X)) :
    ratInhomBernProb (fun _ => p) U = ratBernProb p U := by
  unfold ratInhomBernProb ratBernProb
  refine sum_congr rfl fun W _ => ?_
  rw [prod_const, prod_const, card_sdiff_of_subset (subset_univ W), card_univ]

private theorem ratInhomBernWt_inner_sum {X : Type*} [Fintype X] [DecidableEq X]
    (p₂ : X → ℚ) {W W₁ : Finset X} (hW₁sub : W₁ ⊆ W) :
    ∑ D ∈ W₁.powerset, ratInhomBernWt p₂ ((W \ W₁) ∪ D) =
      (∏ x ∈ W \ W₁, p₂ x) * (∏ x ∈ Finset.univ \ W, (1 - p₂ x)) := by
  have hpull : ∑ D ∈ W₁.powerset, ratInhomBernWt p₂ ((W \ W₁) ∪ D) =
      (∏ x ∈ W \ W₁, p₂ x) * (∏ x ∈ Finset.univ \ W, (1 - p₂ x)) *
        ∑ D ∈ W₁.powerset, (∏ x ∈ D, p₂ x) * (∏ x ∈ W₁ \ D, (1 - p₂ x)) := by
    rw [mul_sum]
    refine sum_congr rfl fun D hD => ?_
    have hDsub : D ⊆ W₁ := mem_powerset.1 hD
    have hdisj1 : Disjoint (W \ W₁) D := disjoint_sdiff_self_left.mono_right hDsub
    have hrem_eq : Finset.univ \ ((W \ W₁) ∪ D) = (Finset.univ \ W) ∪ (W₁ \ D) := by
      ext x; simp only [mem_sdiff, mem_univ, true_and, mem_union]
      have h1 := @hW₁sub x; have h2 := @hDsub x; tauto
    have hdisj2 : Disjoint (Finset.univ \ W) (W₁ \ D) :=
      disjoint_left.2 fun x hx1 hx2 => (mem_sdiff.1 hx1).right (hW₁sub (mem_sdiff.1 hx2).left)
    rw [ratInhomBernWt, prod_union hdisj1, hrem_eq, prod_union hdisj2]
    ring
  rw [hpull, sum_powerset_prod_mul_prod,
    show (∏ x ∈ W₁, (p₂ x + (1 - p₂ x))) = 1 by simp only [add_sub_cancel, prod_const_one],
    mul_one]

private theorem ratInhomBernWt_union_fiber {X : Type*} [Fintype X] [DecidableEq X]
    (p₁ p₂ : X → ℚ) (W : Finset X) :
    ∑ W₁ ∈ W.powerset, ratInhomBernWt p₁ W₁ *
      ∑ D ∈ W₁.powerset, ratInhomBernWt p₂ ((W \ W₁) ∪ D) =
    ratInhomBernWt (fun x => p₁ x + p₂ x - p₁ x * p₂ x) W := by
  have houter :
      ∑ W₁ ∈ W.powerset, ratInhomBernWt p₁ W₁ *
        ((∏ x ∈ W \ W₁, p₂ x) * (∏ x ∈ Finset.univ \ W, (1 - p₂ x))) =
      (∏ x ∈ Finset.univ \ W, ((1 - p₁ x) * (1 - p₂ x))) *
        ∑ W₁ ∈ W.powerset, (∏ x ∈ W₁, p₁ x) * (∏ x ∈ W \ W₁, (1 - p₁ x) * p₂ x) := by
    rw [mul_sum]
    refine sum_congr rfl fun W₁ hW₁ => ?_
    have hW₁sub : W₁ ⊆ W := mem_powerset.1 hW₁
    have hrem : Finset.univ \ W₁ = (Finset.univ \ W) ∪ (W \ W₁) := by
      ext x; simp only [mem_sdiff, mem_univ, true_and, mem_union]
      have h1 := @hW₁sub x; tauto
    have hdisj : Disjoint (Finset.univ \ W) (W \ W₁) :=
      disjoint_left.2 fun x hx1 hx2 => (mem_sdiff.1 hx1).right (mem_sdiff.1 hx2).left
    rw [ratInhomBernWt, hrem, prod_union hdisj, prod_mul_distrib, prod_mul_distrib]
    ring
  calc
    ∑ W₁ ∈ W.powerset, ratInhomBernWt p₁ W₁ *
        ∑ D ∈ W₁.powerset, ratInhomBernWt p₂ ((W \ W₁) ∪ D)
      = ∑ W₁ ∈ W.powerset, ratInhomBernWt p₁ W₁ *
          ((∏ x ∈ W \ W₁, p₂ x) * (∏ x ∈ Finset.univ \ W, (1 - p₂ x))) :=
        sum_congr rfl fun W₁ hW₁ => by rw [ratInhomBernWt_inner_sum p₂ (mem_powerset.1 hW₁)]
    _ = (∏ x ∈ Finset.univ \ W, ((1 - p₁ x) * (1 - p₂ x))) *
          (∏ x ∈ W, (p₁ x + (1 - p₁ x) * p₂ x)) := by
        rw [houter, sum_powerset_prod_mul_prod]
    _ = ratInhomBernWt (fun x => p₁ x + p₂ x - p₁ x * p₂ x) W := by
        unfold ratInhomBernWt; rw [mul_comm]
        congr 1
        · exact prod_congr rfl fun _ _ => by ring
        · exact prod_congr rfl fun _ _ => by ring

private theorem sum_ratInhomBernWt_union_pair {X : Type*} [Fintype X] [DecidableEq X]
    (p₁ p₂ : X → ℚ) (W : Finset X) :
    ∑ q ∈ (Finset.univ : Finset (Finset X × Finset X)).filter (fun q => q.fst ∪ q.snd = W),
      ratInhomBernWt p₁ q.fst * ratInhomBernWt p₂ q.snd =
    ∑ W₁ ∈ W.powerset, ratInhomBernWt p₁ W₁ *
      ∑ D ∈ W₁.powerset, ratInhomBernWt p₂ ((W \ W₁) ∪ D) := by
  have hsigma : ∑ W₁ ∈ W.powerset,
        ratInhomBernWt p₁ W₁ * ∑ D ∈ W₁.powerset, ratInhomBernWt p₂ ((W \ W₁) ∪ D) =
      ∑ x ∈ W.powerset.sigma (fun W₁ => W₁.powerset),
        ratInhomBernWt p₁ x.fst * ratInhomBernWt p₂ ((W \ x.fst) ∪ x.snd) := by
    rw [sum_sigma]
    exact sum_congr rfl fun _ _ => by rw [mul_sum]
  rw [hsigma]
  refine sum_bij (fun q _ => ⟨q.fst, q.fst ∩ q.snd⟩) ?_ ?_ ?_ ?_
  · intro q hq
    refine mem_sigma.2 ⟨mem_powerset.2 ?_, mem_powerset.2 inter_subset_left⟩
    rw [← (mem_filter.1 hq).right]
    exact subset_union_left
  · intro q₁ hq₁ q₂ hq₂ heq
    have hU₁ : q₁.fst ∪ q₁.snd = W := (mem_filter.1 hq₁).right
    have hU₂ : q₂.fst ∪ q₂.snd = W := (mem_filter.1 hq₂).right
    have hfst : q₁.fst = q₂.fst := congrArg Sigma.fst heq
    have hsnd : q₁.fst ∩ q₁.snd = q₂.fst ∩ q₂.snd := by
      simpa only [Sigma.mk.inj_iff, hfst, heq_eq_eq, true_and] using heq
    refine Prod.ext hfst ?_
    ext x
    have hx1 : x ∈ q₁.snd ↔ x ∈ q₁.fst ∩ q₁.snd ∨ x ∈ W \ q₁.fst := by
      rw [← hU₁, mem_inter, mem_sdiff, mem_union]
      tauto
    have hx2 : x ∈ q₂.snd ↔ x ∈ q₂.fst ∩ q₂.snd ∨ x ∈ W \ q₂.fst := by
      rw [← hU₂, mem_inter, mem_sdiff, mem_union]
      tauto
    rw [hx1, hx2, hsnd, hfst]
  · intro x hx
    obtain ⟨h1', h2'⟩ := mem_sigma.1 hx
    have hW₁ : x.fst ⊆ W := mem_powerset.1 h1'
    have hD : x.snd ⊆ x.fst := mem_powerset.1 h2'
    refine ⟨(x.fst, (W \ x.fst) ∪ x.snd), mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
    · ext y
      simp only [mem_union, mem_sdiff]
      exact ⟨fun hy => hy.elim (fun h => hW₁ h) (fun h => h.elim And.left fun hd => hW₁ (hD hd)),
        fun hy => by by_cases h : y ∈ x.fst <;> tauto⟩
    · refine Sigma.ext rfl (heq_of_eq ?_)
      ext y
      simp only [mem_inter, mem_union, mem_sdiff]
      exact ⟨fun ⟨h1, h2⟩ => h2.elim (fun h => absurd h1 h.2) id, fun hy => ⟨hD hy, Or.inr hy⟩⟩
  · intro q hq
    have hU : q.fst ∪ q.snd = W := (mem_filter.1 hq).right
    have hrec : (W \ q.fst) ∪ (q.fst ∩ q.snd) = q.snd := by
      ext x
      rw [← hU]
      simp only [mem_union, mem_sdiff, mem_inter]
      tauto
    rw [hrec]

private theorem sum_ratInhomBernWt_union {X : Type*} [Fintype X] [DecidableEq X]
    (p₁ p₂ : X → ℚ) (f : Finset X → ℚ) :
    ∑ W₁ : Finset X, ratInhomBernWt p₁ W₁ * ∑ W₂ : Finset X, ratInhomBernWt p₂ W₂ * f (W₁ ∪ W₂) =
      ∑ W : Finset X, ratInhomBernWt (fun x => p₁ x + p₂ x - p₁ x * p₂ x) W * f W := by
  have h1 : ∑ W₁ : Finset X, ratInhomBernWt p₁ W₁ *
        ∑ W₂ : Finset X, ratInhomBernWt p₂ W₂ * f (W₁ ∪ W₂) =
      ∑ q : Finset X × Finset X, ratInhomBernWt p₁ q.fst * ratInhomBernWt p₂ q.snd *
        f (q.fst ∪ q.snd) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun W₁ _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [h1]
  refine (sum_fiberwise_of_maps_to (g := fun q : Finset X × Finset X => q.fst ∪ q.snd)
    (fun _ _ => mem_univ _) _).symm.trans ?_
  refine sum_congr rfl fun W _ => ?_
  have hcongr : ∑ q ∈ (Finset.univ : Finset (Finset X × Finset X)).filter
        (fun q => q.fst ∪ q.snd = W),
        ratInhomBernWt p₁ q.fst * ratInhomBernWt p₂ q.snd * f (q.fst ∪ q.snd) =
      (∑ q ∈ (Finset.univ : Finset (Finset X × Finset X)).filter (fun q => q.fst ∪ q.snd = W),
        ratInhomBernWt p₁ q.fst * ratInhomBernWt p₂ q.snd) * f W := by
    rw [sum_mul]; exact sum_congr rfl fun q hq => by rw [(mem_filter.1 hq).right]
  change ∑ q ∈ (Finset.univ : Finset (Finset X × Finset X)).filter
      (fun q => q.fst ∪ q.snd = W), _ = _
  rw [hcongr, sum_ratInhomBernWt_union_pair, ratInhomBernWt_union_fiber]

private theorem ratInhomBernProb_mono_p {X : Type*} [Fintype X] [DecidableEq X]
    {U : Finset (Finset X)} (hup : ∀ W₁ W₂, W₁ ∈ U → W₁ ⊆ W₂ → W₂ ∈ U)
    {p₁ p₂ : X → ℚ} (hp₁0 : ∀ x, 0 ≤ p₁ x) (hp₁₂ : ∀ x, p₁ x ≤ p₂ x)
    (hp₂1 : ∀ x, p₂ x ≤ 1) :
    ratInhomBernProb p₁ U ≤ ratInhomBernProb p₂ U := by
  let r : X → ℚ := fun x => if p₁ x = 1 then 0 else (p₂ x - p₁ x) / (1 - p₁ x)
  have hr0 : ∀ x, 0 ≤ r x := fun x => by
    dsimp only [r]; split_ifs with hx
    · exact le_rfl
    · exact div_nonneg (sub_nonneg.2 (hp₁₂ x)) (sub_nonneg.2 ((hp₁₂ x).trans (hp₂1 x)))
  have hr1 : ∀ x, r x ≤ 1 := fun x => by
    dsimp only [r]; split_ifs with hx
    · exact zero_le_one
    · have hpos : 0 < 1 - p₁ x := sub_pos.2 (lt_of_le_of_ne ((hp₁₂ x).trans (hp₂1 x)) hx)
      exact (div_le_one hpos).2 (by linarith [hp₂1 x])
  have hcomb : (fun x => p₁ x + r x - p₁ x * r x) = p₂ := by
    funext x; dsimp only [r]; split_ifs with hx
    · have hp2 : p₂ x = 1 := le_antisymm (hp₂1 x) (hx ▸ hp₁₂ x)
      rw [hx, hp2]; ring
    · have hne : 1 - p₁ x ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
      field_simp [hne]; ring
  have hind : ∀ p, ratInhomBernProb p U =
      ∑ W : Finset X, ratInhomBernWt p W * if W ∈ U then (1 : ℚ) else 0 := fun p => by
    simp only [ratInhomBernProb, ratInhomBernWt, mul_ite, mul_one, mul_zero, sum_ite_mem,
      univ_inter]
  rw [hind p₁, hind p₂, ← hcomb,
    ← sum_ratInhomBernWt_union p₁ r (fun W => if W ∈ U then 1 else 0)]
  refine sum_le_sum fun W₁ _ => mul_le_mul_of_nonneg_left ?_
    (ratInhomBernWt_nonneg hp₁0 (fun x => (hp₁₂ x).trans (hp₂1 x)) W₁)
  split_ifs with hW₁
  · have hall : ∀ W₂ : Finset X, (if W₁ ∪ W₂ ∈ U then (1 : ℚ) else 0) = 1 := fun W₂ => by
      simp only [hup W₁ (W₁ ∪ W₂) hW₁ subset_union_left, ↓reduceIte]
    simp only [hall, mul_one]
    exact (ratInhomBernProb_univ r).ge
  · refine sum_nonneg fun W₂ _ => mul_nonneg (ratInhomBernWt_nonneg hr0 hr1 W₂) ?_
    split_ifs <;> norm_num

/-! ### 2. Disjoint-Event Max-Multiplicative Inhomogeneous Rao / Park–Pham Theorem -/

private def minFragments {X : Type*} [Fintype X] [DecidableEq X]
    (H : Finset (Finset X)) (W : Finset X) : Finset (Finset X) :=
  Finset.univ.filter fun T =>
    Disjoint T W ∧ (W ∪ T) ∈ upperClosure H ∧
      ∀ T' ∈ T.ssubsets, (W ∪ T') ∉ upperClosure H

private theorem exists_minFragment_subset {X : Type*} [Fintype X] [DecidableEq X]
    {H : Finset (Finset X)} {W S : Finset X} (hS : S ∈ H) :
    ∃ T ∈ minFragments H W, T ⊆ S := by
  have hmem : S \ W ∈ (S \ W).powerset.filter (fun T => (W ∪ T) ∈ upperClosure H) := by
    refine mem_filter.2 ⟨mem_powerset.2 Subset.rfl,
      mem_filter.2 ⟨mem_univ _, S, hS, fun x hx => ?_⟩⟩
    by_cases hxW : x ∈ W
    · exact mem_union_left _ hxW
    · exact mem_union_right _ (mem_sdiff.2 ⟨hx, hxW⟩)
  obtain ⟨T, hT, hTmin⟩ := exists_min_image
    ((S \ W).powerset.filter (fun T => (W ∪ T) ∈ upperClosure H)) Finset.card ⟨S \ W, hmem⟩
  have hTsub : T ⊆ S \ W := mem_powerset.1 (mem_filter.1 hT).left
  refine ⟨T, mem_filter.2 ⟨mem_univ _, disjoint_sdiff_self_left.mono_left hTsub,
    (mem_filter.1 hT).right, fun T' hT' hup => ?_⟩, hTsub.trans sdiff_subset⟩
  have hT'sub : T' ⊂ T := mem_ssubsets.1 hT'
  exact Nat.not_lt_of_ge
    (hTmin T' (mem_filter.2 ⟨mem_powerset.2 (hT'sub.subset.trans hTsub), hup⟩))
    (card_lt_card hT'sub)

private theorem ratInhomBernWt_odds_mul_prodWt {X : Type*} [Fintype X] [DecidableEq X]
    {q : X → ℚ} (hq : ∀ x, 0 ≤ q x) {a : ℚ} (ha : 0 < a) {W T : Finset X}
    (hdisj : Disjoint T W) :
    ratInhomBernWt (inhomOddsStep q a) W * ratProdWt q T =
      ratInhomBernWt (inhomOddsStep q a) (W ∪ T) * a ^ T.card := by
  set p₀ := inhomOddsStep q a
  have hident : ∀ x, (1 - p₀ x) * q x = a * p₀ x := fun x => by
    dsimp only [p₀, inhomOddsStep]
    have hpos : q x + a ≠ 0 := (add_pos_of_nonneg_of_pos (hq x) ha).ne'
    field_simp [hpos]; ring
  have hrem : Finset.univ \ W = (Finset.univ \ (W ∪ T)) ∪ T := by
    ext x; simp only [mem_sdiff, mem_univ, true_and, mem_union]
    have hd : x ∈ T → x ∉ W := fun h => disjoint_left.1 hdisj h
    tauto
  have hdisj_rem : Disjoint (Finset.univ \ (W ∪ T)) T :=
    disjoint_left.2 fun x hx1 hxT => (mem_sdiff.1 hx1).right (mem_union_right _ hxT)
  have hTprod : (∏ x ∈ T, (1 - p₀ x)) * (∏ x ∈ T, q x) = a ^ T.card * (∏ x ∈ T, p₀ x) := by
    rw [← prod_mul_distrib,
      show (∏ x ∈ T, (1 - p₀ x) * q x) = ∏ x ∈ T, (a * p₀ x) from
        prod_congr rfl fun x _ => hident x,
      prod_mul_distrib, prod_const]
  unfold ratInhomBernWt ratProdWt
  rw [hrem, prod_union hdisj_rem, prod_union hdisj.symm]
  calc
    (∏ x ∈ W, p₀ x) * ((∏ x ∈ Finset.univ \ (W ∪ T), (1 - p₀ x)) * ∏ x ∈ T, (1 - p₀ x)) *
        ∏ x ∈ T, q x
      = (∏ x ∈ W, p₀ x) * (∏ x ∈ Finset.univ \ (W ∪ T), (1 - p₀ x)) *
          ((∏ x ∈ T, (1 - p₀ x)) * ∏ x ∈ T, q x) := by ring
    _ = (∏ x ∈ W, p₀ x) * (∏ x ∈ Finset.univ \ (W ∪ T), (1 - p₀ x)) *
          (a ^ T.card * ∏ x ∈ T, p₀ x) := by rw [hTprod]
    _ = ((∏ x ∈ W, p₀ x) * ∏ x ∈ T, p₀ x) * (∏ x ∈ Finset.univ \ (W ∪ T), (1 - p₀ x)) *
          a ^ T.card := by ring

private theorem sum_powerset_gt_le_binomTailErr {X : Type*} {S : Finset X} {ℓ t : ℕ}
    (hS : S.card ≤ ℓ) {a : ℚ} (ha : 0 ≤ a) :
    ∑ T ∈ S.powerset.filter (fun T => t < T.card), a ^ T.card ≤ binomTailErr ℓ t a := by
  have hfib : ∑ T ∈ S.powerset.filter (fun T => t < T.card), a ^ T.card =
      ∑ r ∈ Icc (t + 1) S.card, (S.card.choose r : ℚ) * a ^ r := by
    refine (sum_fiberwise_of_maps_to (g := Finset.card) (t := Icc (t + 1) S.card)
      (fun T hT => mem_Icc.2 ⟨(mem_filter.1 hT).right,
        card_le_card (mem_powerset.1 (mem_filter.1 hT).left)⟩) _).symm.trans ?_
    refine sum_congr rfl fun r hr => ?_
    have hrgt : t < r := (mem_Icc.1 hr).left
    have hflt : ({T ∈ S.powerset.filter (fun T => t < T.card) | T.card = r}) =
        S.powersetCard r := by
      ext T; simp only [mem_filter, mem_powerset, mem_powersetCard]
      exact ⟨fun ⟨⟨hs, _⟩, hc⟩ => ⟨hs, hc⟩, fun ⟨hs, hc⟩ => ⟨⟨hs, hc ▸ hrgt⟩, hc⟩⟩
    change ∑ T ∈ {T ∈ S.powerset.filter (fun T => t < T.card) | T.card = r}, _ = _
    rw [hflt, show (∑ T ∈ S.powersetCard r, a ^ T.card) = ∑ _T ∈ S.powersetCard r, a ^ r from
      sum_congr rfl fun T hT => by rw [(mem_powersetCard.1 hT).right],
      sum_const, card_powersetCard, nsmul_eq_mul]
  rw [hfib, binomTailErr]
  calc
    ∑ r ∈ Icc (t + 1) S.card, (S.card.choose r : ℚ) * a ^ r
      ≤ ∑ r ∈ Icc (t + 1) S.card, (ℓ.choose r : ℚ) * a ^ r :=
        sum_le_sum fun r _ => mul_le_mul_of_nonneg_right
          (Nat.cast_le.2 (Nat.choose_le_choose r hS)) (pow_nonneg ha _)
    _ ≤ ∑ r ∈ Icc (t + 1) ℓ, (ℓ.choose r : ℚ) * a ^ r :=
        sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hS)
          fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ha _)

private theorem minFragment_sub_witness {X : Type*} [Fintype X] [DecidableEq X]
    {H : Finset (Finset X)} {W T S : Finset X} (hTm : T ∈ minFragments H W)
    (hSH : S ∈ H) (hsub : S ⊆ W ∪ T) : T ⊆ S := by
  obtain ⟨_, _, hmin⟩ := (mem_filter.1 hTm).right
  set T' := S \ W
  have hT'sub : T' ⊆ T := fun b hb =>
    (mem_union.1 (hsub (mem_sdiff.1 hb).left)).resolve_left (mem_sdiff.1 hb).right
  have hT'up : W ∪ T' ∈ upperClosure H := mem_filter.2 ⟨mem_univ _, S, hSH,
    fun b hb => by by_cases hbW : b ∈ W <;>
      [exact mem_union_left _ hbW; exact mem_union_right _ (mem_sdiff.2 ⟨hb, hbW⟩)]⟩
  have hT'eq : T' = T := by
    by_contra hne
    exact hmin T' (mem_ssubsets.2 (Finset.ssubset_iff_subset_ne.2 ⟨hT'sub, hne⟩)) hT'up
  exact hT'eq ▸ sdiff_subset

private theorem sum_large_minFragments_inhom_le {X : Type*} [Fintype X] [DecidableEq X]
    {ℓ t : ℕ} {H : Finset (Finset X)} (hℓ : ∀ S ∈ H, S.card ≤ ℓ)
    {q : X → ℚ} (hq : ∀ x, 0 ≤ q x) {a : ℚ} (ha : 0 < a) (D : Finset (Finset X)) :
    ∑ W ∈ D, ratInhomBernWt (inhomOddsStep q a) W *
      ∑ T ∈ (minFragments H W).filter (fun T => t < T.card), ratProdWt q T ≤
    ratInhomBernProb (inhomOddsStep q a) (upperClosure H) * binomTailErr ℓ t a := by
  classical
  set p₀ := inhomOddsStep q a
  have hp0 : ∀ x, 0 ≤ p₀ x := fun x => div_nonneg (hq x) (add_pos_of_nonneg_of_pos (hq x) ha).le
  have hp1 : ∀ x, p₀ x ≤ 1 := fun x =>
    (div_le_one (add_pos_of_nonneg_of_pos (hq x) ha)).2 (by linarith)
  choose χ hχ_mem hχ_sub using fun (U : Finset X) (hU : U ∈ upperClosure H) =>
    (mem_filter.1 hU).right
  set S₁ := D.sigma fun W => (minFragments H W).filter (fun T => t < T.card)
  set S₂ := (upperClosure H).attach.sigma fun U =>
    (χ U.val U.property).powerset.filter (fun T => t < T.card)
  let φ : (Σ _ : Finset X, Finset X) → Finset X × Finset X := fun x => (x.fst ∪ x.snd, x.snd)
  let ψ : (Σ U : {U // U ∈ upperClosure H}, Finset X) → Finset X × Finset X :=
    fun y => (y.fst.val, y.snd)
  let g : Finset X × Finset X → ℚ := fun z => ratInhomBernWt p₀ z.fst * a ^ z.snd.card
  have hφ_inj : Set.InjOn φ S₁ := fun x₁ hx₁ x₂ hx₂ heq => by
    have hm1 := (mem_filter.1 (mem_sigma.1 hx₁).right).left
    have hm2 := (mem_filter.1 (mem_sigma.1 hx₂).right).left
    rw [minFragments] at hm1 hm2
    have hU : x₁.fst ∪ x₁.snd = x₂.fst ∪ x₂.snd := congrArg Prod.fst heq
    have hT : x₁.snd = x₂.snd := congrArg Prod.snd heq
    have hW : x₁.fst = x₂.fst := by
      rw [← union_sdiff_cancel_right (mem_filter.1 hm1).right.left.symm,
        ← union_sdiff_cancel_right (mem_filter.1 hm2).right.left.symm, hU, hT]
    exact Sigma.ext hW (heq_of_eq hT)
  have hψ_inj : Set.InjOn ψ S₂ := fun y₁ _ y₂ _ heq =>
    Sigma.ext (Subtype.ext (congrArg Prod.fst heq)) (heq_of_eq (congrArg Prod.snd heq))
  have him_sub : S₁.image φ ⊆ S₂.image ψ := fun z hz => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    obtain ⟨hTm, hTgt⟩ := mem_filter.1 (mem_sigma.1 hx).right
    have hTm' := hTm; rw [minFragments] at hTm'
    have hUmem := (mem_filter.1 hTm').right.right.left
    exact mem_image.2 ⟨⟨⟨x.fst ∪ x.snd, hUmem⟩, x.snd⟩, mem_sigma.2 ⟨mem_attach _ _,
      mem_filter.2 ⟨mem_powerset.2 (minFragment_sub_witness hTm (hχ_mem _ hUmem) (hχ_sub _ hUmem)),
        hTgt⟩⟩, rfl⟩
  calc
    ∑ W ∈ D, ratInhomBernWt p₀ W *
        ∑ T ∈ (minFragments H W).filter (fun T => t < T.card), ratProdWt q T
      = ∑ x ∈ S₁, g (φ x) := by
        rw [sum_sigma]; refine sum_congr rfl fun W _ => ?_
        rw [mul_sum]; refine sum_congr rfl fun T hT => ?_
        have hTm := (mem_filter.1 hT).left; rw [minFragments] at hTm
        exact ratInhomBernWt_odds_mul_prodWt hq ha (mem_filter.1 hTm).right.left
    _ = ∑ z ∈ S₁.image φ, g z := (sum_image hφ_inj).symm
    _ ≤ ∑ z ∈ S₂.image ψ, g z := sum_le_sum_of_subset_of_nonneg him_sub fun z _ _ =>
        mul_nonneg (ratInhomBernWt_nonneg hp0 hp1 z.fst) (pow_nonneg ha.le _)
    _ = ∑ U ∈ (upperClosure H).attach, ratInhomBernWt p₀ U.val *
          ∑ T ∈ (χ U.val U.property).powerset.filter (fun T => t < T.card), a ^ T.card := by
        rw [sum_image hψ_inj, sum_sigma]; exact sum_congr rfl fun _ _ => by rw [mul_sum]
    _ ≤ ∑ U ∈ (upperClosure H).attach, ratInhomBernWt p₀ U.val * binomTailErr ℓ t a :=
        sum_le_sum fun U _ => mul_le_mul_of_nonneg_left
          (sum_powerset_gt_le_binomTailErr (hℓ _ (hχ_mem U.val U.property)) ha.le)
          (ratInhomBernWt_nonneg hp0 hp1 U.val)
    _ = ratInhomBernProb p₀ (upperClosure H) * binomTailErr ℓ t a := by
        rw [← sum_mul, sum_attach (upperClosure H) (fun U => ratInhomBernWt p₀ U)]; rfl

private theorem disjoint_event_union_ge {X : Type*} [Fintype X] [DecidableEq X]
    {H : Finset (Finset X)} {t : ℕ} {p₀ pRem : X → ℚ}
    (hp₀0 : ∀ x, 0 ≤ p₀ x) (hp₀1 : ∀ x, p₀ x ≤ 1)
    (hpR0 : ∀ x, 0 ≤ pRem x) (hpR1 : ∀ x, pRem x ≤ 1) :
    ratInhomBernProb p₀ (upperClosure H) +
      ∑ W ∈ Finset.univ \ upperClosure H, ratInhomBernWt p₀ W *
        ratInhomBernProb pRem (upperClosure ((minFragments H W).filter (fun T => T.card ≤ t))) ≤
    ratInhomBernProb (fun x => 1 - (1 - p₀ x) * (1 - pRem x)) (upperClosure H) := by
  have hptot : (fun x => 1 - (1 - p₀ x) * (1 - pRem x)) =
      (fun x => p₀ x + pRem x - p₀ x * pRem x) := funext fun x => by ring
  have hind : ratInhomBernProb (fun x => p₀ x + pRem x - p₀ x * pRem x) (upperClosure H) =
      ∑ W : Finset X, ratInhomBernWt (fun x => p₀ x + pRem x - p₀ x * pRem x) W *
        if W ∈ upperClosure H then (1 : ℚ) else 0 := by
    simp only [ratInhomBernProb, ratInhomBernWt, mul_ite, mul_one, mul_zero, sum_ite_mem,
      univ_inter]
  rw [hptot, hind,
    ← sum_ratInhomBernWt_union p₀ pRem (fun W => if W ∈ upperClosure H then 1 else 0)]
  conv_rhs => rw [← sum_sdiff (subset_univ (upperClosure H)), add_comm]
  refine add_le_add ?_ ?_
  · rw [ratInhomBernProb]
    refine sum_le_sum fun W₁ hW₁ => ?_
    have hall : ∀ W₂ : Finset X, (if W₁ ∪ W₂ ∈ upperClosure H then (1 : ℚ) else 0) = 1 :=
      fun W₂ => by
        obtain ⟨S, hS, hSW₁⟩ := (mem_filter.1 hW₁).right
        have hmem : W₁ ∪ W₂ ∈ upperClosure H :=
          mem_filter.2 ⟨mem_univ _, S, hS, hSW₁.trans subset_union_left⟩
        simp only [hmem, ↓reduceIte]
    simp only [hall, mul_one]
    have huniv_pRem : ∑ W₂ : Finset X, ratInhomBernWt pRem W₂ = 1 := ratInhomBernProb_univ pRem
    rw [huniv_pRem, mul_one]
    exact le_rfl
  · refine sum_le_sum fun W₁ _ => mul_le_mul_of_nonneg_left ?_ (ratInhomBernWt_nonneg hp₀0 hp₀1 W₁)
    have hrw : ratInhomBernProb pRem
          (upperClosure ((minFragments H W₁).filter (fun T => T.card ≤ t))) =
        ∑ W₂ : Finset X, ratInhomBernWt pRem W₂ *
          if W₂ ∈ upperClosure ((minFragments H W₁).filter (fun T => T.card ≤ t))
          then (1 : ℚ) else 0 := by
      simp only [ratInhomBernProb, ratInhomBernWt, mul_ite, mul_one, mul_zero, sum_ite_mem,
        univ_inter]
    rw [hrw]
    refine sum_le_sum fun W₂ _ => mul_le_mul_of_nonneg_left ?_ (ratInhomBernWt_nonneg hpR0 hpR1 W₂)
    split_ifs with hmem hup
    · exact le_rfl
    · exfalso
      obtain ⟨T, hT, hTW₂⟩ := (mem_filter.1 hmem).right
      have hTm := (mem_filter.1 hT).left; rw [minFragments] at hTm
      obtain ⟨S, hS, hSWT⟩ := (mem_filter.1 (mem_filter.1 hTm).right.right.left).right
      exact hup (mem_filter.2 ⟨mem_univ _, S, hS, hSWT.trans (union_subset_union_right hTW₂)⟩)
    · exact zero_le_one
    · exact le_rfl

private theorem coverCost_miss_split {X : Type*} [Fintype X] [DecidableEq X] {t : ℕ}
    {H : Finset (Finset X)} {q pRem : X → ℚ} (hq : ∀ x, 0 ≤ q x) {K c : ℚ}
    (hrem : ∀ H' : Finset (Finset X), (∀ T ∈ H', T.card ≤ t) →
      ∀ c' : ℚ, (∀ G : Finset (Finset X), (∀ T ∈ H', ∃ U ∈ G, U ⊆ T) →
        c' ≤ ∑ U ∈ G, ratProdWt q U) →
        c' ≤ K * ratInhomBernProb pRem (upperClosure H'))
    (hcov : ∀ G : Finset (Finset X), (∀ S ∈ H, ∃ T ∈ G, T ⊆ S) →
      c ≤ ∑ T ∈ G, ratProdWt q T)
    (W : Finset X) :
    c ≤ K * ratInhomBernProb pRem
          (upperClosure ((minFragments H W).filter (fun T => T.card ≤ t))) +
        ∑ T ∈ (minFragments H W).filter (fun T => t < T.card), ratProdWt q T := by
  classical
  set Hsm := (minFragments H W).filter (fun T => T.card ≤ t)
  set Hlg := (minFragments H W).filter (fun T => t < T.card)
  set covs := (Finset.univ : Finset (Finset (Finset X))).filter
    fun G => ∀ S ∈ Hsm, ∃ T ∈ G, T ⊆ S
  obtain ⟨Gopt, hGopt, hGmin⟩ := exists_min_image covs (fun G => ∑ T ∈ G, ratProdWt q T)
    ⟨Hsm, mem_filter.2 ⟨mem_univ _, fun S hS => ⟨S, hS, Subset.rfl⟩⟩⟩
  have hcomb : ∀ S ∈ H, ∃ T ∈ Gopt ∪ Hlg, T ⊆ S := fun S hS => by
    obtain ⟨T, hT, hTS⟩ := exists_minFragment_subset (W := W) hS
    by_cases hle : T.card ≤ t
    · obtain ⟨T', hT', hT'T⟩ := (mem_filter.1 hGopt).right T (mem_filter.2 ⟨hT, hle⟩)
      exact ⟨T', mem_union_left _ hT', hT'T.trans hTS⟩
    · exact ⟨T, mem_union_right _ (mem_filter.2 ⟨hT, by omega⟩), hTS⟩
  have hu := sum_union_inter (s₁ := Gopt) (s₂ := Hlg) (f := ratProdWt q)
  have hi : 0 ≤ ∑ T ∈ Gopt ∩ Hlg, ratProdWt q T := sum_nonneg fun T _ => ratProdWt_nonneg hq T
  have hrem_le := hrem Hsm (fun T hT => (mem_filter.1 hT).right)
    (∑ T ∈ Gopt, ratProdWt q T) (fun G' hG' => hGmin G' (mem_filter.2 ⟨mem_univ _, hG'⟩))
  linarith [hcov (Gopt ∪ Hlg) hcomb]

/-- **Disjoint-Event Max-Multiplicative Inhomogeneous Rao / Park–Pham Step Theorem:**
splitting `2 ^ X` into `upperClosure H` and `univ \ upperClosure H` bounds the integral cover cost
`c` of an `ℓ`-bounded family `H` by `max (1 + binomTailErr ℓ t a) K` times the composed product
measure at `1 - (1 - inhomOddsStep q a x) * (1 - pRem x)`. -/
theorem inhom_coverCost_step_le {X : Type*} [Fintype X] [DecidableEq X] {ℓ t : ℕ}
    {H : Finset (Finset X)} (hℓ : ∀ S ∈ H, S.card ≤ ℓ)
    {q pRem : X → ℚ} (hq : ∀ x, 0 ≤ q x)
    (hpR0 : ∀ x, 0 ≤ pRem x) (hpR1 : ∀ x, pRem x ≤ 1)
    {a K c : ℚ} (ha : 0 < a)
    (hrem : ∀ H' : Finset (Finset X), (∀ T ∈ H', T.card ≤ t) →
      ∀ c' : ℚ, (∀ G : Finset (Finset X), (∀ T ∈ H', ∃ U ∈ G, U ⊆ T) →
        c' ≤ ∑ U ∈ G, ratProdWt q U) →
        c' ≤ K * ratInhomBernProb pRem (upperClosure H'))
    (hcov : ∀ G : Finset (Finset X), (∀ S ∈ H, ∃ T ∈ G, T ⊆ S) →
      c ≤ ∑ T ∈ G, ratProdWt q T) :
    c ≤ max (1 + binomTailErr ℓ t a) K *
      ratInhomBernProb (fun x => 1 - (1 - inhomOddsStep q a x) * (1 - pRem x))
        (upperClosure H) := by
  classical
  set p₀ := inhomOddsStep q a
  have hp₀0 : ∀ x, 0 ≤ p₀ x := fun x => div_nonneg (hq x) (add_pos_of_nonneg_of_pos (hq x) ha).le
  have hp₀1 : ∀ x, p₀ x ≤ 1 := fun x =>
    (div_le_one (add_pos_of_nonneg_of_pos (hq x) ha)).2 (by linarith)
  have herr0 : 0 ≤ binomTailErr ℓ t a :=
    sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ha.le _)
  have hM0 : 0 ≤ max (1 + binomTailErr ℓ t a) K :=
    (by linarith : (0 : ℚ) ≤ 1 + binomTailErr ℓ t a).trans (le_max_left _ _)
  by_cases hH : H = ∅
  · subst hH
    have hc0 : c ≤ 0 := by
      simpa only [sum_empty] using hcov ∅ (fun _ h => absurd h (notMem_empty _))
    have hpt0 : ∀ x, 0 ≤ 1 - (1 - p₀ x) * (1 - pRem x) := fun x => by
      nlinarith [hp₀0 x, hp₀1 x, hpR0 x, hpR1 x]
    have hpt1 : ∀ x, 1 - (1 - p₀ x) * (1 - pRem x) ≤ 1 := fun x => by
      nlinarith [hp₀0 x, hp₀1 x, hpR0 x, hpR1 x]
    exact hc0.trans (mul_nonneg hM0
      (sum_nonneg fun W _ => ratInhomBernWt_nonneg hpt0 hpt1 W))
  · have hc1 : c ≤ 1 := by
      simpa only [sum_singleton, ratProdWt, prod_empty] using
        hcov {∅} (fun _ _ => ⟨∅, mem_singleton_self _, empty_subset _⟩)
    let Hsm := fun W => (minFragments H W).filter (fun T => T.card ≤ t)
    let Hlg := fun W => (minFragments H W).filter (fun T => t < T.card)
    set A := ratInhomBernProb p₀ (upperClosure H)
    set B := ∑ W ∈ Finset.univ \ upperClosure H,
      ratInhomBernWt p₀ W * ratInhomBernProb pRem (upperClosure (Hsm W))
    have hc_eq : c = ∑ W ∈ upperClosure H, ratInhomBernWt p₀ W * c +
        ∑ W ∈ Finset.univ \ upperClosure H, ratInhomBernWt p₀ W * c := by
      rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset (subset_univ _),
        ← sum_mul, show ∑ W : Finset X, ratInhomBernWt p₀ W = 1 from ratInhomBernProb_univ p₀,
        one_mul]
    have hA_le : ∑ W ∈ upperClosure H, ratInhomBernWt p₀ W * c ≤ A := by
      simpa only [A, ratInhomBernProb, ratInhomBernWt, mul_one] using
        sum_le_sum fun W _ => mul_le_mul_of_nonneg_left hc1 (ratInhomBernWt_nonneg hp₀0 hp₀1 W)
    have hB_le : ∑ W ∈ Finset.univ \ upperClosure H, ratInhomBernWt p₀ W * c ≤
        K * B + ∑ W ∈ Finset.univ \ upperClosure H,
          ratInhomBernWt p₀ W * ∑ T ∈ Hlg W, ratProdWt q T := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun W _ => ?_
      have hW0 := ratInhomBernWt_nonneg hp₀0 hp₀1 W
      nlinarith [coverCost_miss_split hq hrem hcov W]
    have hlg := sum_large_minFragments_inhom_le (t := t) hℓ hq ha (Finset.univ \ upperClosure H)
    have hA0 : 0 ≤ A := sum_nonneg fun W _ => ratInhomBernWt_nonneg hp₀0 hp₀1 W
    have hB0 : 0 ≤ B := sum_nonneg fun W _ => mul_nonneg (ratInhomBernWt_nonneg hp₀0 hp₀1 W)
      (sum_nonneg fun W₂ _ => ratInhomBernWt_nonneg hpR0 hpR1 W₂)
    have hM1 : 1 + binomTailErr ℓ t a ≤ max (1 + binomTailErr ℓ t a) K := le_max_left _ _
    have hM2 : K ≤ max (1 + binomTailErr ℓ t a) K := le_max_right _ _
    have hab := disjoint_event_union_ge (H := H) (t := t) hp₀0 hp₀1 hpR0 hpR1
    nlinarith

private theorem inhom_coverCost_zero_width_le {X : Type*} [Fintype X] [DecidableEq X]
    {H' : Finset (Finset X)} (h0 : ∀ T ∈ H', T.card ≤ 0) {q : X → ℚ}
    {K c' : ℚ} (hK : 1 ≤ K)
    (hc' : ∀ G : Finset (Finset X), (∀ T ∈ H', ∃ U ∈ G, U ⊆ T) →
      c' ≤ ∑ U ∈ G, ratProdWt q U) :
    c' ≤ K * ratInhomBernProb (fun _ => 0) (upperClosure H') := by
  by_cases hH' : H' = ∅
  · subst hH'
    have hc'0 : c' ≤ 0 := by
      simpa only [sum_empty] using hc' ∅ (fun _ h => absurd h (notMem_empty _))
    exact hc'0.trans (mul_nonneg (zero_le_one.trans hK)
      (sum_nonneg fun W _ => ratInhomBernWt_nonneg (fun _ => le_rfl) (fun _ => zero_le_one) W))
  · obtain ⟨S, hS⟩ := ne_empty_iff_nonempty.1 hH'
    have hSe : S = ∅ := card_eq_zero.1 (Nat.le_zero.1 (h0 S hS))
    have hc'1 : c' ≤ 1 := by
      simpa only [sum_singleton, ratProdWt, prod_empty] using
        hc' {∅} (fun _ _ => ⟨∅, mem_singleton_self _, empty_subset _⟩)
    have hU : upperClosure H' = Finset.univ := by
      ext W; simp only [upperClosure, mem_filter, mem_univ, true_and, iff_true]
      exact ⟨S, hS, hSe ▸ empty_subset W⟩
    rw [hU, ratInhomBernProb_univ]; linarith

/-- **Single-Round Inhomogeneous Paley–Zygmund Cover-Cost Corollary (`t = 0`):**
setting `t = 0` and `pRem = 0` bounds `c` by `(1 + a) ^ ℓ * ratInhomBernProb (inhomOddsStep q a)
(upperClosure H)`. -/
theorem inhom_paleyZygmund_coverCost_le {X : Type*} [Fintype X] [DecidableEq X] {ℓ : ℕ}
    {H : Finset (Finset X)} (hℓ : ∀ S ∈ H, S.card ≤ ℓ) {q : X → ℚ} (hq : ∀ x, 0 ≤ q x)
    {a c : ℚ} (ha : 0 < a)
    (hcov : ∀ G : Finset (Finset X), (∀ S ∈ H, ∃ T ∈ G, T ⊆ S) →
      c ≤ ∑ T ∈ G, ratProdWt q T) :
    c ≤ (1 + a) ^ ℓ * ratInhomBernProb (inhomOddsStep q a) (upperClosure H) := by
  have hstep := inhom_coverCost_step_le (t := 0) (K := 1) hℓ hq (fun _ => le_rfl)
    (fun _ => zero_le_one) ha (fun _ h0 _ hc' => inhom_coverCost_zero_width_le h0 le_rfl hc') hcov
  have hpt : (fun x => 1 - (1 - inhomOddsStep q a x) * (1 - (0 : ℚ))) = inhomOddsStep q a :=
    funext fun x => by ring
  have htail : 1 + binomTailErr ℓ 0 a = (1 + a) ^ ℓ := by
    rw [add_comm (1 : ℚ) a, add_pow]
    have hsplit : range (ℓ + 1) = insert 0 (Icc 1 ℓ) := by
      ext r; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [hsplit, sum_insert (by simp only [mem_Icc]; omega)]
    simp only [pow_zero, Nat.sub_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one,
      binomTailErr]
    congr 1; refine sum_congr rfl fun r _ => by ring
  have h1a : 1 ≤ (1 + a) ^ ℓ := one_le_pow₀ (by linarith)
  rw [hpt, htail, max_eq_left h1a] at hstep
  exact hstep

/-! ### 3. Multi-Round `C = 4` Pascal Bound and `hit ≥ 4 / 5` Spread Lemmas -/

private theorem binomTailErr_halving_quarter_le (ℓ : ℕ) :
    binomTailErr ℓ (ℓ / 2) (1 / 4 : ℚ) ≤ 1 / 4 := by
  set S := Icc (ℓ / 2 + 1) ℓ
  set S' := S.image (ℓ - ·)
  have hdisj : Disjoint S S' := disjoint_left.2 fun r hr hs => by
    obtain ⟨s, hsS, rfl⟩ := mem_image.1 hs
    have hr1 := (mem_Icc.1 hr).left
    have hs1 := (mem_Icc.1 hsS).left
    omega
  have hsub : S ∪ S' ⊆ range (ℓ + 1) := fun r hr => by
    rcases mem_union.1 hr with hrS | hrS'
    · exact mem_range.2 (by have := (mem_Icc.1 hrS).right; omega)
    · obtain ⟨_, _, rfl⟩ := mem_image.1 hrS'
      exact mem_range.2 (by omega)
  have hcard_S' : ∑ r ∈ S', ℓ.choose r = ∑ s ∈ S, ℓ.choose s := by
    rw [sum_image (fun s₁ hs₁ s₂ hs₂ heq => by
      have h1 := (mem_Icc.1 hs₁).right
      have h2 := (mem_Icc.1 hs₂).right
      omega)]
    exact sum_congr rfl fun s hs => Nat.choose_symm (mem_Icc.1 hs).right
  have h2sum_nat : 2 * ∑ r ∈ S, ℓ.choose r ≤ 2 ^ ℓ := by
    calc
      2 * ∑ r ∈ S, ℓ.choose r
        = ∑ r ∈ S ∪ S', ℓ.choose r := by rw [sum_union hdisj, hcard_S', two_mul]
      _ ≤ ∑ r ∈ range (ℓ + 1), ℓ.choose r :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
      _ = 2 ^ ℓ := Nat.sum_range_choose ℓ
  have hsumQ : (∑ r ∈ S, (ℓ.choose r : ℚ)) ≤ (2 : ℚ) ^ ℓ / 2 := by
    have h2 : 2 * (∑ r ∈ S, ℓ.choose r) ≤ 2 ^ ℓ := h2sum_nat
    cast_linarith
  have hpow : ∀ r ∈ S, (1 / 4 : ℚ) ^ r ≤ (1 / 2 : ℚ) ^ (ℓ + 1) := fun r hr => by
    have hle : ℓ + 1 ≤ 2 * r := by
      have := (mem_Icc.1 hr).left
      omega
    have h4 : (1 / 4 : ℚ) ^ r = (1 / 2 : ℚ) ^ (2 * r) := by
      rw [show (1 / 4 : ℚ) = (1 / 2 : ℚ) ^ 2 by norm_num, ← pow_mul]
    rw [h4]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
  calc
    binomTailErr ℓ (ℓ / 2) (1 / 4 : ℚ)
      ≤ ∑ r ∈ S, (ℓ.choose r : ℚ) * (1 / 2 : ℚ) ^ (ℓ + 1) :=
        sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (hpow r hr) (Nat.cast_nonneg _)
    _ = (∑ r ∈ S, (ℓ.choose r : ℚ)) * (1 / 2 : ℚ) ^ (ℓ + 1) := (sum_mul _ _ _).symm
    _ ≤ ((2 : ℚ) ^ ℓ / 2) * (1 / 2 : ℚ) ^ (ℓ + 1) :=
        mul_le_mul_of_nonneg_right hsumQ (by positivity)
    _ = 1 / 4 := by
        rw [pow_succ, one_div, inv_pow]
        have h2pos : (2 : ℚ) ^ ℓ ≠ 0 := by positivity
        field_simp [h2pos]
        ring

private def halvingRounds : ℕ → ℕ
  | 0 => 0
  | w + 1 => Nat.log 2 (w + 1) + 1

private theorem halvingRounds_succ (w : ℕ) :
    halvingRounds (w + 1) = halvingRounds ((w + 1) / 2) + 1 := by
  rcases w with _ | w
  · decide
  · have hpos : 0 < (w + 2) / 2 := by omega
    have hlog : Nat.log 2 (w + 2) = Nat.log 2 ((w + 2) / 2) + 1 :=
      Nat.log_of_one_lt_of_le (by decide) (by omega)
    cases hq : (w + 2) / 2 with
    | zero => omega
    | succ k => simp only [halvingRounds, hlog, hq]

private theorem halvingRounds_le_log_succ : ∀ w : ℕ, halvingRounds w ≤ Nat.log 2 w + 1
  | 0 => Nat.zero_le _
  | _ + 1 => le_rfl

private theorem inhom_halving_rounds_le {X : Type*} [Fintype X] [DecidableEq X] :
    ∀ w : ℕ, ∀ {H : Finset (Finset X)}, (∀ S ∈ H, S.card ≤ w) →
      ∀ {q : X → ℚ}, (∀ x, 0 ≤ q x) →
      ∀ {c : ℚ}, (∀ G : Finset (Finset X), (∀ S ∈ H, ∃ T ∈ G, T ⊆ S) →
        c ≤ ∑ T ∈ G, ratProdWt q T) →
      c ≤ (5 / 4 : ℚ) * ratInhomBernProb
        (fun x => 1 - (1 - inhomOddsStep q (1 / 4) x) ^ halvingRounds w) (upperClosure H) := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro H hw q hq c hcov
    rcases w with _ | w
    · simp only [halvingRounds, pow_zero, sub_self]
      exact inhom_coverCost_zero_width_le hw (by norm_num) hcov
    · set p₀ := inhomOddsStep q (1 / 4)
      have hp₀0 : ∀ x, 0 ≤ p₀ x := fun x => div_nonneg (hq x) (by linarith [hq x])
      have hp₀1 : ∀ x, p₀ x ≤ 1 := fun x => (div_le_one (by linarith [hq x])).2 (by linarith)
      set pRem := fun x => 1 - (1 - p₀ x) ^ halvingRounds ((w + 1) / 2)
      have hpR0 : ∀ x, 0 ≤ pRem x := fun x =>
        sub_nonneg.2 (pow_le_one₀ (sub_nonneg.2 (hp₀1 x)) (sub_le_self 1 (hp₀0 x)))
      have hpR1 : ∀ x, pRem x ≤ 1 := fun x =>
        sub_le_self 1 (pow_nonneg (sub_nonneg.2 (hp₀1 x)) _)
      have hstep := inhom_coverCost_step_le (t := (w + 1) / 2) (K := 5 / 4) hw hq hpR0 hpR1
        (by norm_num : (0 : ℚ) < 1 / 4)
        (fun H' hH' c' hc' => ih ((w + 1) / 2) (by omega) hH' hq hc') hcov
      have hmax : max (1 + binomTailErr (w + 1) ((w + 1) / 2) (1 / 4)) (5 / 4) = 5 / 4 :=
        max_eq_right (by linarith [binomTailErr_halving_quarter_le (w + 1)])
      have hpt : (fun x => 1 - (1 - p₀ x) * (1 - pRem x)) =
          (fun x => 1 - (1 - p₀ x) ^ halvingRounds (w + 1)) := funext fun x => by
        rw [halvingRounds_succ, pow_succ']; dsimp only [pRem]; ring
      rw [hmax, hpt] at hstep
      exact hstep

/-- **Multi-Round `C = 4` Inhomogeneous Rao / Park–Pham Cover-Cost Bound (`5 / 4` factor):**
for any coordinate profile `q : X → ℚ` (`0 ≤ q x`) and `w`-bounded family `H`, every uniform lower
bound `c` on integral `q`-covers obeys
`c ≤ (5 / 4) * ratInhomBernProb (fun x => 1 - (1 / (4 * q x + 1)) ^ (⌊log₂ w⌋ + 1))
(upperClosure H)`. -/
theorem inhom_halving_coverCost_le {X : Type*} [Fintype X] [DecidableEq X] {w : ℕ}
    {H : Finset (Finset X)} (hw : ∀ S ∈ H, S.card ≤ w) {q : X → ℚ} (hq : ∀ x, 0 ≤ q x)
    {c : ℚ} (hcov : ∀ G : Finset (Finset X), (∀ S ∈ H, ∃ T ∈ G, T ⊆ S) →
      c ≤ ∑ T ∈ G, ratProdWt q T) :
    c ≤ (5 / 4 : ℚ) * ratInhomBernProb
      (fun x => 1 - (1 / (4 * q x + 1)) ^ (Nat.log 2 w + 1)) (upperClosure H) := by
  have hmain := inhom_halving_rounds_le w hw hq hcov
  have h1sub : ∀ x, 1 - inhomOddsStep q (1 / 4) x = 1 / (4 * q x + 1) := fun x => by
    dsimp only [inhomOddsStep]
    rw [one_sub_div (by linarith [hq x]),
      div_eq_div_iff (by linarith [hq x]) (by linarith [hq x])]
    ring
  have hinv0 : ∀ x, 0 ≤ 1 / (4 * q x + 1) := fun x =>
    div_nonneg zero_le_one (by linarith [hq x])
  have hinv1 : ∀ x, 1 / (4 * q x + 1) ≤ 1 := fun x =>
    (div_le_one (by linarith [hq x])).2 (by linarith [hq x])
  have hmono := ratInhomBernProb_mono_p (upperClosure_upper H)
    (p₁ := fun x => 1 - (1 - inhomOddsStep q (1 / 4) x) ^ halvingRounds w)
    (p₂ := fun x => 1 - (1 / (4 * q x + 1)) ^ (Nat.log 2 w + 1))
    (fun x => by rw [h1sub x]; exact sub_nonneg.2 (pow_le_one₀ (hinv0 x) (hinv1 x)))
    (fun x => by
      rw [h1sub x]
      exact sub_le_sub_left
        (pow_le_pow_of_le_one (hinv0 x) (hinv1 x) (halvingRounds_le_log_succ w)) 1)
    (fun x => sub_le_self 1 (pow_nonneg (hinv0 x) _))
  exact hmain.trans (mul_le_mul_of_nonneg_left hmono (by norm_num))

private theorem one_sub_inv_pow_le_min {u : ℚ} (hu : 0 ≤ u) (k : ℕ) :
    1 - (1 / (4 * u + 1)) ^ k ≤ min 1 (4 * (k : ℚ) * u) := by
  have hr0 : 0 ≤ 1 / (4 * u + 1) := div_nonneg zero_le_one (by linarith)
  refine le_min (sub_le_self 1 (pow_nonneg hr0 _)) ?_
  induction k with
  | zero => simp only [pow_zero, sub_self, Nat.cast_zero, mul_zero, zero_mul, le_refl]
  | succ k ih =>
    set r := 1 / (4 * u + 1)
    have hr1 : r ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have h1sub : 1 - r ≤ 4 * u := by
      dsimp only [r]
      have hpos : (0 : ℚ) < 4 * u + 1 := by linarith
      have heq : 1 - 1 / (4 * u + 1) = 4 * u / (4 * u + 1) := by field_simp [hpos.ne']; ring
      rw [heq]; exact div_le_self (by linarith) (by linarith)
    have hpow1 : r ^ k ≤ 1 := pow_le_one₀ hr0 hr1
    have hstep : 1 - r ^ (k + 1) = (1 - r ^ k) + r ^ k * (1 - r) := by rw [pow_succ]; ring
    rw [hstep, Nat.cast_add, Nat.cast_one]
    have hmul : r ^ k * (1 - r) ≤ 1 * (4 * u) :=
      mul_le_mul hpow1 h1sub (sub_nonneg.2 hr1) zero_le_one
    linarith

/-- **Clamped `C = 4` Inhomogeneous Cover-Cost Corollary:**
`c ≤ (5 / 4) * ratInhomBernProb (fun x => min 1 (4 * (⌊log₂ w⌋ + 1) * q x)) (upperClosure H)`. -/
theorem inhom_halving_coverCost_le_min {X : Type*} [Fintype X] [DecidableEq X] {w : ℕ}
    {H : Finset (Finset X)} (hw : ∀ S ∈ H, S.card ≤ w) {q : X → ℚ} (hq : ∀ x, 0 ≤ q x)
    {c : ℚ} (hcov : ∀ G : Finset (Finset X), (∀ S ∈ H, ∃ T ∈ G, T ⊆ S) →
      c ≤ ∑ T ∈ G, ratProdWt q T) :
    c ≤ (5 / 4 : ℚ) * ratInhomBernProb
      (fun x => min 1 (4 * ((Nat.log 2 w + 1 : ℕ) : ℚ) * q x)) (upperClosure H) := by
  have hmain := inhom_halving_coverCost_le hw hq hcov
  have hmono := ratInhomBernProb_mono_p (upperClosure_upper H)
    (fun x => sub_nonneg.2 (pow_le_one₀ (div_nonneg zero_le_one (by linarith [hq x]))
      ((div_le_one (by linarith [hq x])).2 (by linarith [hq x]))))
    (fun x => one_sub_inv_pow_le_min (hq x) (Nat.log 2 w + 1))
    (fun _ => min_le_left _ _)
  exact hmain.trans (mul_le_mul_of_nonneg_left hmono (by norm_num))

/-- **Two-Parameter `(α, β)`-Spread Lemma with Base-`5` Decay (`C_eff = 4 / log₂ 5 < 2`):**
for any `0 < β`, setting `t = ⌊log₅ ⌊β⁻¹⌋₊⌋ + 1` ensures `(1 / 5) ^ t < β` strictly, so
`4 * (⌊log₅ ⌊β⁻¹⌋₊⌋ + 1) * (⌊log₂ w⌋ + 1) ≤ α * κ` gives
`1 - β < ratBernProb α (upperClosure F)`. -/
theorem raoSpread_base5_hit_gt {X : Type*} [Fintype X] [DecidableEq X] {w : ℕ}
    {F : Finset (Finset X)} (hne : F.Nonempty) (hw : ∀ S ∈ F, S.card ≤ w)
    {α β κ : ℚ} (hα1 : α ≤ 1) (hβ0 : 0 < β) (hκ : 0 < κ) (hsp : IsRatSpread κ F)
    (hthresh : ((4 * (Nat.log 5 ⌊β⁻¹⌋₊ + 1) * (Nat.log 2 w + 1) : ℕ) : ℚ) ≤ α * κ) :
    1 - β < ratBernProb α (upperClosure F) := by
  set t : ℕ := Nat.log 5 ⌊β⁻¹⌋₊ + 1
  have hmiss := rao_spread_miss_prob_le hne hw hα1 hκ hsp hthresh
  have hpow_gt : ⌊β⁻¹⌋₊ + 1 ≤ 5 ^ t := Nat.lt_pow_succ_log_self (by decide : 1 < 5) ⌊β⁻¹⌋₊
  have hinv_lt : β⁻¹ < (5 : ℚ) ^ t :=
    (Nat.lt_floor_add_one β⁻¹).trans_le (by exact_mod_cast hpow_gt)
  have h5pos : (0 : ℚ) < (5 : ℚ) ^ t := by positivity
  have h5t_lt : (1 / 5 : ℚ) ^ t < β := by
    rw [one_div, inv_pow]
    calc
      ((5 : ℚ) ^ t)⁻¹ < (β⁻¹)⁻¹ := (inv_lt_inv₀ h5pos (inv_pos.2 hβ0)).2 hinv_lt
      _ = β := inv_inv β
  linarith

/-! ### 4. Weak-Inequality Antichain & `(w + 1)`-Free Core-Erasure Sunflower Theorems -/

private theorem link_filter_card_eq {X : Type*} [DecidableEq X] {F S : Finset (Finset X)}
    {K T : Finset X} (hdisj : Disjoint T K) (hSK : ∀ A ∈ S, K ⊆ A)
    (hSF : ∀ A, A ∈ S ↔ A ∈ F ∧ K ⊆ A ∧ A ≠ K) (hTne : T.Nonempty) :
    ((S.image (· \ K)).filter (T ⊆ ·)).card = (F.filter (K ∪ T ⊆ ·)).card := by
  refine card_bij (fun B _ => B ∪ K) ?_ ?_ ?_
  · intro B hB
    obtain ⟨hBi, hTB⟩ := mem_filter.1 hB
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hBi
    rw [sdiff_union_of_subset (hSK A hA)]
    exact mem_filter.2 ⟨(hSF A).1 hA |>.left, union_subset (hSK A hA) (hTB.trans sdiff_subset)⟩
  · intro B₁ h₁ B₂ h₂ heq
    obtain ⟨A₁, hA₁, rfl⟩ := mem_image.1 (mem_filter.1 h₁).left
    obtain ⟨A₂, hA₂, rfl⟩ := mem_image.1 (mem_filter.1 h₂).left
    rw [sdiff_union_of_subset (hSK A₁ hA₁), sdiff_union_of_subset (hSK A₂ hA₂)] at heq
    rw [heq]
  · intro A hA
    obtain ⟨hAF, hKTA⟩ := mem_filter.1 hA
    have hKA : K ⊆ A := subset_union_left.trans hKTA
    have hneAK : A ≠ K := fun heq => by
      subst heq; obtain ⟨y, hy⟩ := hTne
      exact disjoint_left.1 hdisj hy (hKTA (mem_union_right _ hy))
    exact ⟨A \ K, mem_filter.2 ⟨mem_image.2 ⟨A, (hSF A).2 ⟨hAF, hKA, hneAK⟩, rfl⟩,
      subset_sdiff.2 ⟨subset_union_right.trans hKTA, hdisj⟩⟩, sdiff_union_of_subset hKA⟩

private theorem link_filter_eq_empty_of_not_disjoint {X : Type*} [DecidableEq X]
    {S : Finset (Finset X)} {K T : Finset X} (hnot : ¬ Disjoint T K) :
    ((S.image (· \ K)).filter (T ⊆ ·)) = ∅ := by
  ext B; simp only [mem_filter, notMem_empty, iff_false, not_and]
  intro hB hTB; obtain ⟨A, -, rfl⟩ := mem_image.1 hB
  exact hnot (disjoint_sdiff_self_left.mono_left hTB)

private theorem isRatSpread_antichain_link {X : Type*} [DecidableEq X] {w : ℕ}
    {F : Finset (Finset X)} (hw : ∀ A ∈ F, A.card ≤ w) {K : Finset X}
    (hKnot : K ∉ F.filter (K ⊆ ·)) {κ : ℚ} (hκ : 1 < κ)
    (hScard_ge : κ ^ (w - K.card) ≤ ((F.filter (K ⊆ ·)).card : ℚ))
    (hKmax : ∀ L ∈ F.biUnion Finset.ssubsets,
      κ ^ L.card * ((F.filter (L ⊆ ·)).card : ℚ) ≤
        κ ^ K.card * ((F.filter (K ⊆ ·)).card : ℚ)) :
    IsRatSpread κ ((F.filter (K ⊆ ·)).image (· \ K)) := by
  set S := F.filter (K ⊆ ·)
  have hκ0 : 0 < κ := zero_lt_one.trans hκ
  have hinj : Set.InjOn (· \ K) S := fun A hA B hB heq => by
    dsimp only at heq
    rw [← sdiff_union_of_subset (mem_filter.1 hA).right,
      ← sdiff_union_of_subset (mem_filter.1 hB).right, heq]
  intro T
  rw [card_image_of_injOn hinj]
  by_cases hT0 : T = ∅
  · subst hT0
    have hflt : (S.image (· \ K)).filter (∅ ⊆ ·) = S.image (· \ K) :=
      filter_true_of_mem fun _ _ => empty_subset _
    rw [hflt, card_image_of_injOn hinj, card_empty, pow_zero, one_mul]
  · by_cases hdisj : Disjoint T K
    · rw [link_filter_card_eq hdisj (fun A hA => (mem_filter.1 hA).right)
        (fun A => ⟨fun hA => ⟨(mem_filter.1 hA).left, (mem_filter.1 hA).right,
          fun heq => hKnot (heq ▸ hA)⟩, fun ⟨h1, h2, _⟩ => mem_filter.2 ⟨h1, h2⟩⟩)
        (ne_empty_iff_nonempty.1 hT0)]
      by_cases hex : ∃ A ∈ F, K ∪ T ⊂ A
      · obtain ⟨A, hAF, hKTA⟩ := hex
        have hmax := hKmax (K ∪ T) (mem_biUnion.2 ⟨A, hAF, mem_ssubsets.2 hKTA⟩)
        have hmul : κ ^ K.card * (κ ^ T.card * ((F.filter (K ∪ T ⊆ ·)).card : ℚ)) ≤
            κ ^ K.card * (S.card : ℚ) := by
          calc
            κ ^ K.card * (κ ^ T.card * ((F.filter (K ∪ T ⊆ ·)).card : ℚ))
              = κ ^ (K ∪ T).card * ((F.filter (K ∪ T ⊆ ·)).card : ℚ) := by
                rw [card_union_of_disjoint hdisj.symm, pow_add]; ring
            _ ≤ κ ^ K.card * (S.card : ℚ) := hmax
        exact le_of_mul_le_mul_left hmul (pow_pos hκ0 K.card)
      · by_cases hneF : (F.filter (K ∪ T ⊆ ·)).Nonempty
        · obtain ⟨A, hA⟩ := hneF
          have hAK : K ∪ T = A := eq_of_subset_of_not_ssubset (mem_filter.1 hA).right
            fun hs => hex ⟨A, (mem_filter.1 hA).left, hs⟩
          have hle1 : (F.filter (K ∪ T ⊆ ·)).card ≤ 1 := card_le_one.2 fun B₁ h₁ B₂ h₂ =>
            (eq_of_subset_of_not_ssubset (mem_filter.1 h₁).right
              fun hs => hex ⟨B₁, (mem_filter.1 h₁).left, hs⟩).symm.trans
            (eq_of_subset_of_not_ssubset (mem_filter.1 h₂).right
              fun hs => hex ⟨B₂, (mem_filter.1 h₂).left, hs⟩)
          have hTle : T.card ≤ w - K.card := by
            have hc := hw A (mem_filter.1 hA).left
            rw [← hAK, card_union_of_disjoint hdisj.symm] at hc; omega
          calc
            κ ^ T.card * ((F.filter (K ∪ T ⊆ ·)).card : ℚ)
              ≤ κ ^ T.card * 1 :=
                mul_le_mul_of_nonneg_left (by exact_mod_cast hle1) (pow_nonneg hκ0.le _)
            _ ≤ κ ^ (w - K.card) := by rw [mul_one]; exact pow_le_pow_right₀ hκ.le hTle
            _ ≤ (S.card : ℚ) := hScard_ge
        · rw [not_nonempty_iff_eq_empty.1 hneF, card_empty, Nat.cast_zero, mul_zero]
          exact Nat.cast_nonneg _
    · rw [link_filter_eq_empty_of_not_disjoint hdisj, card_empty, Nat.cast_zero, mul_zero]
      exact Nat.cast_nonneg _

/-- **Weak-Inequality Antichain Spread-Link Extraction:** every antichain `F` of nonempty
`≤ w`-sets satisfying `κ ^ w ≤ #F` (`1 < κ`) admits a maximal-weight core `K` whose link
`S = F.filter (K ⊆ ·)` is nonempty, has exact intersection `K`, avoids `K`, and has `κ`-spread
petals `S.image (· \ K)`. -/
theorem exists_antichain_isRatSpread_link {X : Type*} [DecidableEq X] {w : ℕ}
    {F : Finset (Finset X)} (hant : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → A = B)
    (hpos : ∀ A ∈ F, A.Nonempty) (hw : ∀ A ∈ F, A.card ≤ w)
    {κ : ℚ} (hκ : 1 < κ) (hlarge : κ ^ w ≤ (F.card : ℚ)) :
    ∃ K : Finset X, let S := F.filter (K ⊆ ·)
      S.Nonempty ∧ (∀ x, x ∈ K ↔ ∀ A ∈ S, x ∈ A) ∧ K ∉ S ∧
        (∀ B ∈ S.image (· \ K), B.card ≤ w) ∧ IsRatSpread κ (S.image (· \ K)) := by
  have hκ0 : 0 < κ := zero_lt_one.trans hκ
  obtain ⟨A₀, hA₀⟩ : F.Nonempty :=
    card_pos.1 (Nat.cast_pos.1 ((pow_pos hκ0 w).trans_le hlarge))
  set P : Finset (Finset X) := F.biUnion Finset.ssubsets
  have hempP : (∅ : Finset X) ∈ P := mem_biUnion.2
    ⟨A₀, hA₀, mem_ssubsets.2
      (Finset.ssubset_iff_subset_ne.2 ⟨empty_subset _, (hpos A₀ hA₀).ne_empty.symm⟩)⟩
  let Φ : Finset X → ℚ := fun K => κ ^ K.card * ((F.filter (K ⊆ ·)).card : ℚ)
  obtain ⟨K, hKP, hKmax⟩ := exists_max_image P Φ ⟨∅, hempP⟩
  obtain ⟨A₁, hA₁F, hKA₁s⟩ := mem_biUnion.1 hKP
  have hKA₁ : K ⊂ A₁ := mem_ssubsets.1 hKA₁s
  have hKlt : K.card < w := (card_lt_card hKA₁).trans_le (hw A₁ hA₁F)
  set S := F.filter (K ⊆ ·)
  have hSne : S.Nonempty := ⟨A₁, mem_filter.2 ⟨hA₁F, hKA₁.subset⟩⟩
  have hΦ_ge : κ ^ w ≤ Φ K := by
    have h0 : Φ ∅ = (F.card : ℚ) := by
      simp only [Φ, card_empty, pow_zero, one_mul,
        show F.filter (∅ ⊆ ·) = F by ext A; simp only [mem_filter, empty_subset, and_true]]
    exact hlarge.trans (h0 ▸ hKmax ∅ hempP)
  have hScard_ge : κ ^ (w - K.card) ≤ (S.card : ℚ) := by
    have hpow : κ ^ K.card * κ ^ (w - K.card) = κ ^ w := by
      rw [← pow_add, Nat.add_sub_of_le hKlt.le]
    exact le_of_mul_le_mul_left (hpow.trans_le hΦ_ge) (pow_pos hκ0 K.card)
  have hScard1 : 1 < S.card := by
    have hgt1 : (1 : ℚ) < (S.card : ℚ) :=
      (one_lt_pow₀ hκ (by omega : w - K.card ≠ 0)).trans_le hScard_ge
    exact_mod_cast hgt1
  have hKnot : K ∉ S := fun hK => hKA₁.ne (hant K (mem_filter.1 hK).left A₁ hA₁F hKA₁.subset)
  have hKiff : ∀ x, x ∈ K ↔ ∀ A ∈ S, x ∈ A := fun x => by
    refine ⟨fun hx A hA => (mem_filter.1 hA).right hx, fun hall => ?_⟩
    by_contra hxK
    obtain ⟨B₁, B₂, hB₁, hB₂, hne⟩ := one_lt_card_iff.1 hScard1
    have hs1 : insert x K ⊆ B₁ := insert_subset (hall B₁ hB₁) (mem_filter.1 hB₁).right
    have hs2 : insert x K ⊆ B₂ := insert_subset (hall B₂ hB₂) (mem_filter.1 hB₂).right
    obtain ⟨B, hBS, hKB⟩ : ∃ A ∈ S, insert x K ⊂ A := by
      by_cases heq1 : insert x K = B₁
      · exact ⟨B₂, hB₂, Finset.ssubset_iff_subset_ne.2 ⟨hs2, heq1 ▸ hne⟩⟩
      · exact ⟨B₁, hB₁, Finset.ssubset_iff_subset_ne.2 ⟨hs1, heq1⟩⟩
    have hinsP : insert x K ∈ P := mem_biUnion.2 ⟨B, (mem_filter.1 hBS).left, mem_ssubsets.2 hKB⟩
    have hflt : F.filter (insert x K ⊆ ·) = S := by
      ext A; simp only [S, mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (subset_insert x K).trans h2⟩,
        fun ⟨h1, h2⟩ => ⟨h1, insert_subset (hall A (mem_filter.2 ⟨h1, h2⟩)) h2⟩⟩
    have hΦ_ins : Φ (insert x K) = κ * Φ K := by
      simp only [Φ, hflt, S, card_insert_of_notMem hxK, pow_succ']; ring
    nlinarith [hKmax (insert x K) hinsP, (pow_pos hκ0 w).trans_le hΦ_ge]
  refine ⟨K, hSne, hKiff, hKnot, fun B hB => ?_,
    isRatSpread_antichain_link hw hKnot hκ hScard_ge hKmax⟩
  obtain ⟨A, hA, rfl⟩ := mem_image.1 hB
  exact (card_le_card sdiff_subset).trans (hw A (mem_filter.1 hA).left)

/-- **Full Rao `(α, β)`-Robust Sunflower Theorem for Antichains (`C = 4`, Base-`5`, Weak `≤`):**
every antichain `F` of nonempty `≤ w`-sets satisfying the weak cardinality threshold
`(((4 * (⌊log₅ ⌊β⁻¹⌋₊⌋ + 1) * (⌊log₂ w⌋ + 1) : ℕ) : ℚ) / α) ^ w ≤ #F` contains an `(α, β)`-robust
sunflower. -/
theorem exists_isRobustSunflower_of_antichain_pow_le {X : Type*} [Fintype X] [DecidableEq X]
    {w : ℕ} {F : Finset (Finset X)} (hant : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → A = B)
    (hpos : ∀ A ∈ F, A.Nonempty) (hw : ∀ A ∈ F, A.card ≤ w)
    {α β : ℚ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β)
    (hlarge : (((4 * (Nat.log 5 ⌊β⁻¹⌋₊ + 1) * (Nat.log 2 w + 1) : ℕ) : ℚ) / α) ^ w ≤
      (F.card : ℚ)) :
    ∃ S ⊆ F, ∃ K : Finset X, IsRobustSunflower α β S K := by
  set M : ℕ := 4 * (Nat.log 5 ⌊β⁻¹⌋₊ + 1) * (Nat.log 2 w + 1)
  have hM4 : 4 ≤ M := by
    have h1 : 1 ≤ Nat.log 5 ⌊β⁻¹⌋₊ + 1 := Nat.succ_pos _
    have h2 : 1 ≤ Nat.log 2 w + 1 := Nat.succ_pos _
    dsimp only [M]; nlinarith
  set κ : ℚ := (M : ℚ) / α
  have hκ1 : 1 < κ := (one_lt_div hα0).2 (hα1.trans_lt (by exact_mod_cast (show 1 < M by omega)))
  obtain ⟨K, hSne, hKiff, hKnot, hbw, hsp⟩ :=
    exists_antichain_isRatSpread_link hant hpos hw hκ1 hlarge
  refine ⟨F.filter (K ⊆ ·), filter_subset _ F, K, hSne, hKiff, hKnot, ?_⟩
  have hthresh : (M : ℚ) ≤ α * κ := by simp only [κ]; rw [mul_div_cancel₀ _ hα0.ne']
  exact raoSpread_base5_hit_gt (hSne.image (· \ K)) hbw hα1 hβ0 (zero_lt_one.trans hκ1) hsp hthresh

/-- **Full Rao `(α, β)`-Robust Sunflower Theorem for `w`-Uniform Families (`1 ≤ w`, Weak `≤`).** -/
theorem exists_isRobustSunflower_of_uniform_pow_le {X : Type*} [Fintype X] [DecidableEq X]
    {w : ℕ} (hw1 : 1 ≤ w) {F : Finset (Finset X)} (hunif : ∀ A ∈ F, A.card = w)
    {α β : ℚ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β)
    (hlarge : (((4 * (Nat.log 5 ⌊β⁻¹⌋₊ + 1) * (Nat.log 2 w + 1) : ℕ) : ℚ) / α) ^ w ≤
      (F.card : ℚ)) :
    ∃ S ⊆ F, ∃ K : Finset X, IsRobustSunflower α β S K :=
  exists_isRobustSunflower_of_antichain_pow_le
    (fun A hA B hB hAB => eq_of_subset_of_card_le hAB (by rw [hunif A hA, hunif B hB]))
    (fun A hA => card_pos.1 (by rw [hunif A hA]; exact hw1))
    (fun A hA => (hunif A hA).le) hα0 hα1 hβ0 hlarge

private theorem isRatSpread_coreErase_link {X : Type*} [DecidableEq X] {M w : ℕ}
    {F₀ : Finset (Finset X)} (hw0 : ∀ A ∈ F₀, A.card ≤ w) {K : Finset X}
    (hKge : M ^ (w - K.card) ≤ (F₀.filter (K ⊂ ·)).card)
    (hmax : ∀ L : Finset X, L.card < w → M ^ (w - L.card) ≤ (F₀.filter (L ⊂ ·)).card →
      L.card ≤ K.card) :
    IsRatSpread (M : ℚ) (((F₀.filter (K ⊂ ·))).image (· \ K)) := by
  set S := F₀.filter (K ⊂ ·)
  have hinj : Set.InjOn (· \ K) S := fun A hA B hB heq => by
    dsimp only at heq
    rw [← sdiff_union_of_subset (mem_filter.1 hA).right.subset,
      ← sdiff_union_of_subset (mem_filter.1 hB).right.subset, heq]
  intro T
  rw [card_image_of_injOn hinj]
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · simp [card_image_of_injOn hinj]
  · by_cases hdisj : Disjoint T K
    · have hTpos : 1 ≤ T.card := card_pos.2 hTne
      rw [link_filter_card_eq hdisj (fun A hA => (mem_filter.1 hA).right.subset)
        (fun A => ⟨fun hA => ⟨(mem_filter.1 hA).left, (mem_filter.1 hA).right.subset,
          (mem_filter.1 hA).right.ne.symm⟩,
          fun ⟨h1, h2, h3⟩ => mem_filter.2 ⟨h1, Finset.ssubset_iff_subset_ne.2 ⟨h2, h3.symm⟩⟩⟩)
        hTne]
      have hKTcard : (K ∪ T).card = K.card + T.card := card_union_of_disjoint hdisj.symm
      suffices hnat : M ^ T.card * (F₀.filter (K ∪ T ⊆ ·)).card ≤ S.card by exact_mod_cast hnat
      rcases lt_trichotomy (K ∪ T).card w with hltw | heqw | hgtw
      · have hstrict_lt : (F₀.filter (K ∪ T ⊂ ·)).card < M ^ (w - (K ∪ T).card) := by
          by_contra hge
          have := hmax (K ∪ T) hltw (Nat.le_of_not_lt hge)
          omega
        have hsub_ins : F₀.filter (K ∪ T ⊆ ·) ⊆ insert (K ∪ T) (F₀.filter (K ∪ T ⊂ ·)) :=
          fun A hA => by
            by_cases heq : K ∪ T = A
            · exact heq ▸ mem_insert_self _ _
            · exact mem_insert_of_mem (mem_filter.2 ⟨(mem_filter.1 hA).left,
                Finset.ssubset_iff_subset_ne.2 ⟨(mem_filter.1 hA).right, heq⟩⟩)
        have hle_pow : (F₀.filter (K ∪ T ⊆ ·)).card ≤ M ^ (w - (K ∪ T).card) := by
          have := (card_le_card hsub_ins).trans (card_insert_le _ _)
          omega
        calc M ^ T.card * (F₀.filter (K ∪ T ⊆ ·)).card
            ≤ M ^ T.card * M ^ (w - (K ∪ T).card) := Nat.mul_le_mul_left _ hle_pow
          _ = M ^ (w - K.card) := by
                rw [← pow_add, show T.card + (w - (K ∪ T).card) = w - K.card by omega]
          _ ≤ S.card := hKge
      · have hle1 : (F₀.filter (K ∪ T ⊆ ·)).card ≤ 1 := card_le_one.2 fun A₁ h₁ A₂ h₂ => by
          have c1 := hw0 A₁ (mem_filter.1 h₁).left
          have c2 := hw0 A₂ (mem_filter.1 h₂).left
          exact (eq_of_subset_of_card_le (mem_filter.1 h₁).right (by omega)).symm.trans
            (eq_of_subset_of_card_le (mem_filter.1 h₂).right (by omega))
        calc M ^ T.card * (F₀.filter (K ∪ T ⊆ ·)).card
            ≤ M ^ (w - K.card) * 1 := by
              rw [show T.card = w - K.card by omega]
              exact Nat.mul_le_mul_left _ hle1
          _ ≤ S.card := by simpa only [mul_one] using hKge
      · have hemp : F₀.filter (K ∪ T ⊆ ·) = ∅ := filter_eq_empty_iff.2 fun A hAF hsub => by
          have := (card_le_card hsub).trans (hw0 A hAF)
          omega
        simp only [hemp, card_empty, mul_zero, Nat.zero_le]
    · simp only [link_filter_eq_empty_of_not_disjoint hdisj, card_empty, Nat.cast_zero, mul_zero,
        Nat.cast_nonneg]

private theorem exists_coreErase_spread_link {X : Type*} [Finite X] [DecidableEq X] {M w : ℕ}
    (hM : 2 ≤ M) (hw1 : 1 ≤ w) {F : Finset (Finset X)} (hw : ∀ A ∈ F, A.card ≤ w)
    (hlarge : M ^ w ≤ (F.erase ∅).card) :
    ∃ K : Finset X, let S := (F.erase ∅).filter (K ⊂ ·)
      S.Nonempty ∧ (∀ x, x ∈ K ↔ ∀ A ∈ S, x ∈ A) ∧ K ∉ S ∧
        (∀ B ∈ S.image (· \ K), B.card ≤ w) ∧ IsRatSpread (M : ℚ) (S.image (· \ K)) := by
  let _ : Fintype X := Fintype.ofFinite X
  set F₀ := F.erase ∅
  have hw0 : ∀ A ∈ F₀, A.card ≤ w := fun A hA => hw A (mem_erase.1 hA).right
  set Q := (Finset.univ : Finset (Finset X)).filter fun K =>
    K.card < w ∧ M ^ (w - K.card) ≤ (F₀.filter (K ⊂ ·)).card
  have hempQ : (∅ : Finset X) ∈ Q := by
    refine mem_filter.2 ⟨mem_univ _, hw1, ?_⟩
    have hflt : F₀.filter (∅ ⊂ ·) = F₀ := by
      ext A
      simp only [F₀, mem_filter, mem_erase, Finset.ssubset_iff_subset_ne, empty_subset, true_and]
      exact ⟨And.left, fun ⟨hne, hAF⟩ => ⟨⟨hne, hAF⟩, hne.symm⟩⟩
    simpa only [card_empty, Nat.sub_zero, hflt] using hlarge
  obtain ⟨K, hKQ, hKmax⟩ := exists_max_image Q Finset.card ⟨∅, hempQ⟩
  obtain ⟨hKlt, hKge⟩ := (mem_filter.1 hKQ).right
  set S := F₀.filter (K ⊂ ·)
  have hScard2 : 2 ≤ S.card :=
    (hM.trans (Nat.le_self_pow (by omega : w - K.card ≠ 0) M)).trans hKge
  have hSne : S.Nonempty := card_pos.1 (by omega)
  have hKnot : K ∉ S := fun hK => (mem_filter.1 hK).right.ne rfl
  have hKiff : ∀ x, x ∈ K ↔ ∀ A ∈ S, x ∈ A := fun x => by
    refine ⟨fun hx A hA => (mem_filter.1 hA).right.subset hx, fun hall => ?_⟩
    by_contra hxK
    set K' := insert x K
    have hK'card : K'.card = K.card + 1 := card_insert_of_notMem hxK
    have hK'lt : K'.card < w := by
      by_contra hge
      have hSle1 : S.card ≤ 1 := card_le_one.2 fun A₁ h₁ A₂ h₂ => by
        have hs1 : K' ⊆ A₁ := insert_subset (hall A₁ h₁) (mem_filter.1 h₁).right.subset
        have hs2 : K' ⊆ A₂ := insert_subset (hall A₂ h₂) (mem_filter.1 h₂).right.subset
        have hc1 := hw0 A₁ (mem_filter.1 h₁).left
        have hc2 := hw0 A₂ (mem_filter.1 h₂).left
        exact (eq_of_subset_of_card_le hs1 (by omega)).symm.trans
          (eq_of_subset_of_card_le hs2 (by omega))
      omega
    have hsub_erase : S.erase K' ⊆ F₀.filter (K' ⊂ ·) := fun A hA => by
      obtain ⟨hne, hAS⟩ := mem_erase.1 hA
      exact mem_filter.2 ⟨(mem_filter.1 hAS).left, Finset.ssubset_iff_subset_ne.2
        ⟨insert_subset (hall A hAS) (mem_filter.1 hAS).right.subset, hne.symm⟩⟩
    have hcard_ge : M ^ (w - K'.card) ≤ (F₀.filter (K' ⊂ ·)).card := by
      have herase : S.card - 1 ≤ (S.erase K').card := by
        by_cases hm : K' ∈ S
        · rw [card_erase_of_mem hm]
        · rw [erase_eq_of_notMem hm]; omega
      have hpow_step : M ^ (w - K'.card) + 1 ≤ M ^ (w - K.card) := by
        have hd : w - K.card = (w - K'.card) + 1 := by omega
        have h1 : 1 ≤ M ^ (w - K'.card) := Nat.one_le_pow _ _ (by omega)
        rw [hd, pow_succ']; nlinarith
      exact (by omega : M ^ (w - K'.card) ≤ S.card - 1).trans
        (herase.trans (card_le_card hsub_erase))
    have := hKmax K' (mem_filter.2 ⟨mem_univ _, hK'lt, hcard_ge⟩)
    omega
  refine ⟨K, hSne, hKiff, hKnot, fun B hB => ?_,
    isRatSpread_coreErase_link hw0 hKge fun L hLw hLg =>
      hKmax L (mem_filter.2 ⟨mem_univ _, hLw, hLg⟩)⟩
  obtain ⟨A, hA, rfl⟩ := mem_image.1 hB
  exact (card_le_card sdiff_subset).trans (hw0 A (mem_filter.1 hA).left)

/-- Sharpened `C = 4` integer sunflower base
`4 * ((5 * (r - 1)) / 4 + 1) * (Nat.log 2 w + 1)`. -/
@[expose] def raoSunflowerBase (r w : ℕ) : ℕ :=
  4 * ((5 * (r - 1)) / 4 + 1) * (Nat.log 2 w + 1)

private theorem four_le_raoSunflowerBase (r w : ℕ) : 4 ≤ raoSunflowerBase r w := by
  unfold raoSunflowerBase
  have h1 : 1 ≤ (5 * (r - 1)) / 4 + 1 := Nat.succ_pos _
  have h2 : 1 ≤ Nat.log 2 w + 1 := Nat.succ_pos _
  nlinarith

/-- For all `2 ≤ r`, `raoSunflowerBase r w ≤ (5 * r - 1) * (Nat.log 2 w + 1)` and
`raoSunflowerBase r w ≤ 8 * (r - 1) * (Nat.log 2 w + 1)`. -/
theorem raoSunflowerBase_le_five_mul_sub_one {r : ℕ} (hr : 2 ≤ r) (w : ℕ) :
    raoSunflowerBase r w ≤ (5 * r - 1) * (Nat.log 2 w + 1) ∧
      raoSunflowerBase r w ≤ 8 * (r - 1) * (Nat.log 2 w + 1) := by
  unfold raoSunflowerBase
  exact ⟨Nat.mul_le_mul_right _ (by omega), Nat.mul_le_mul_right _ (by omega)⟩

/-- Strict pointwise domination `raoSunflowerBase r w < ratSunflowerBase r w` for all `r, w`. -/
theorem raoSunflowerBase_lt_ratSunflowerBase (r w : ℕ) :
    raoSunflowerBase r w < ratSunflowerBase r w := by
  unfold raoSunflowerBase ratSunflowerBase
  exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.succ_pos _)

private theorem exists_sunflower_of_spread_link {X : Type*} [Finite X] [DecidableEq X]
    {r w : ℕ} {S : Finset (Finset X)} {K : Finset X}
    (hSne : S.Nonempty) (hKiff : ∀ x, x ∈ K ↔ ∀ A ∈ S, x ∈ A) (hKnot : K ∉ S)
    (hbw : ∀ B ∈ S.image (· \ K), B.card ≤ w)
    (hsp : IsRatSpread (raoSunflowerBase r w : ℚ) (S.image (· \ K))) :
    ∃ T ⊆ S, T.card = r ∧ Cslib.IsSunflower T K := by
  let _ : Fintype X := Fintype.ofFinite X
  set m : ℕ := (5 * (r - 1)) / 4 + 1
  have hm : 1 ≤ m := Nat.succ_pos _
  have hm_strict : 5 * (r - 1) < 4 * m := by omega
  set κ : ℚ := (raoSunflowerBase r w : ℚ)
  have hκ0 : 0 < κ := Nat.cast_pos.2 (Nat.lt_of_lt_of_le (by decide : 0 < 4)
    (four_le_raoSunflowerBase r w))
  have hhit := rao_ratBernProb_ge_of_isRatFracSpread hbw (inv_nonneg.2 hκ0.le)
    (isRatFracSpread_of_isRatSpread (hSne.image (· \ K)) hκ0 hsp)
  have hmin_eq : min (1 : ℚ) (4 * ((Nat.log 2 w + 1 : ℕ) : ℚ) * κ⁻¹) = (m : ℚ)⁻¹ := by
    have hlogpos : (0 : ℚ) < ((Nat.log 2 w + 1 : ℕ) : ℚ) := Nat.cast_pos.2 (Nat.succ_pos _)
    have hmpos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.2 hm
    have hκeq : κ = 4 * (m : ℚ) * ((Nat.log 2 w + 1 : ℕ) : ℚ) := by
      simp only [κ, raoSunflowerBase, m]; push_cast; ring
    have hval : 4 * ((Nat.log 2 w + 1 : ℕ) : ℚ) * κ⁻¹ = (m : ℚ)⁻¹ := by
      rw [hκeq]; field_simp [hlogpos.ne', hmpos.ne']
    rw [hval]
    exact min_eq_right (inv_le_one_of_one_le₀ (by exact_mod_cast hm))
  rw [hmin_eq] at hhit
  set β : ℚ := 1 - ((r - 1 : ℕ) : ℚ) / (m : ℚ)
  have hmpos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.2 hm
  have hrm : ((r - 1 : ℕ) : ℚ) ≤ (m : ℚ) * (1 - β) := by
    simp only [β, sub_sub_cancel]; rw [mul_div_cancel₀ _ hmpos.ne']
  have h1sub : 1 - β < (4 / 5 : ℚ) := by
    simp only [β, sub_sub_cancel]
    rw [div_lt_div_iff₀ hmpos (by norm_num)]
    cast_linarith
  have hrob : IsRobustSunflower (m : ℚ)⁻¹ β S K :=
    ⟨hSne, hKiff, hKnot, lt_of_lt_of_le h1sub hhit⟩
  exact IsRobustSunflower.exists_isSunflower hm hrob hrm

private def toBiUnionSub {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (A : Finset α) :
    Finset {x : α // x ∈ F.biUnion id} :=
  Finset.univ.filter fun y => y.val ∈ A

private def ofSubFinset {α : Type*} [DecidableEq α] {U : Finset α}
    (B : Finset {x : α // x ∈ U}) : Finset α :=
  B.image Subtype.val

private theorem ofSubFinset_injective {α : Type*} [DecidableEq α] {U : Finset α} :
    Function.Injective (ofSubFinset (U := U)) := fun B₁ B₂ heq => by
  ext y
  simpa only [ofSubFinset, mem_image, Subtype.val_inj, exists_eq_right] using
    Finset.ext_iff.1 heq y.val

private theorem ofSubFinset_toBiUnionSub {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {A : Finset α} (hA : A ∈ F) :
    ofSubFinset (toBiUnionSub F A) = A := by
  ext x; simp only [ofSubFinset, toBiUnionSub, mem_image, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨⟨_, _⟩, hy, rfl⟩ => hy, fun hx => ⟨⟨x, mem_biUnion.2 ⟨A, hA, hx⟩⟩, hx, rfl⟩⟩

private theorem toBiUnionSub_injOn {α : Type*} [DecidableEq α] (F : Finset (Finset α)) :
    Set.InjOn (toBiUnionSub F) F := fun _ hA _ hB heq => by
  rw [← ofSubFinset_toBiUnionSub hA, ← ofSubFinset_toBiUnionSub hB, heq]

private theorem card_mem_image_toBiUnionSub_le {α : Type*} [DecidableEq α]
    {F : Finset (Finset α)} {w : ℕ} (hw : ∀ A ∈ F, A.card ≤ w) :
    ∀ B ∈ F.image (toBiUnionSub F), B.card ≤ w := fun B hB => by
  obtain ⟨A, hA, rfl⟩ := mem_image.1 hB
  rw [← card_image_of_injective _ Subtype.val_injective]
  change (ofSubFinset (toBiUnionSub F A)).card ≤ w
  rw [ofSubFinset_toBiUnionSub hA]; exact hw A hA

private theorem lift_containsSunflower_to_univ {α : Type*} [DecidableEq α] {r : ℕ}
    {F : Finset (Finset α)}
    (hfin : Cslib.ContainsSunflower r (F.image (toBiUnionSub F))) :
    Cslib.ContainsSunflower r F := by
  obtain ⟨T', hT'F, hT'c, K', hT'sun⟩ := hfin
  refine ⟨T'.image ofSubFinset, ?_,
    by rw [card_image_of_injective _ ofSubFinset_injective, hT'c], ofSubFinset K', ?_, ?_⟩
  · intro A hA; obtain ⟨B, hB, rfl⟩ := mem_image.1 hA
    obtain ⟨A₀, hA₀, rfl⟩ := mem_image.1 (hT'F hB); rwa [ofSubFinset_toBiUnionSub hA₀]
  · intro A hA; obtain ⟨B, hB, rfl⟩ := mem_image.1 hA
    exact image_subset_image (hT'sun.subset_of_mem hB)
  · intro A₁ h₁ A₂ h₂ hne
    obtain ⟨B₁, hB₁, rfl⟩ := mem_image.1 h₁; obtain ⟨B₂, hB₂, rfl⟩ := mem_image.1 h₂
    rw [ofSubFinset, ofSubFinset, ofSubFinset, ← image_inter B₁ B₂ Subtype.val_injective,
      hT'sun.right hB₁ hB₂ fun h => hne (by rw [h])]

private theorem isRatSpread_restrict_biUnion {α : Type*} [DecidableEq α] {κ : ℚ}
    {F : Finset (Finset α)} (hsp : IsRatSpread κ F) :
    IsRatSpread κ (F.image (toBiUnionSub F)) := by
  set H := F.image (toBiUnionSub F)
  intro T
  have hflt : (H.filter (T ⊆ ·)).card = (F.filter (ofSubFinset T ⊆ ·)).card := by
    refine card_bij (fun B _ => ofSubFinset B) ?_ (fun _ _ _ _ h => ofSubFinset_injective h) ?_
    · intro B hB
      obtain ⟨hBH, hTB⟩ := mem_filter.1 hB
      obtain ⟨A, hA, rfl⟩ := mem_image.1 hBH
      rw [ofSubFinset_toBiUnionSub hA]
      exact mem_filter.2 ⟨hA, (image_subset_image hTB).trans_eq (ofSubFinset_toBiUnionSub hA)⟩
    · intro A hA; obtain ⟨hAF, hTA⟩ := mem_filter.1 hA
      refine ⟨toBiUnionSub F A, mem_filter.2 ⟨mem_image.2 ⟨A, hAF, rfl⟩, fun y hy => ?_⟩,
        ofSubFinset_toBiUnionSub hAF⟩
      exact mem_filter.2 ⟨mem_univ _, hTA (mem_image.2 ⟨y, hy, rfl⟩)⟩
  rw [hflt, card_image_of_injOn (toBiUnionSub_injOn F),
    ← card_image_of_injective T Subtype.val_injective]
  exact hsp (ofSubFinset T)

/-- **Sharpened `< 5 r` Pure-`ℚ` Pairwise-Disjoint Extraction:** every nonempty
`IsRatSpread (raoSunflowerBase r w : ℚ)` family of nonempty finite sets of size at most `w` on any
ground type `α` contains `r` pairwise disjoint sets. -/
theorem exists_pairwiseDisjoint_of_isRatSpread_raoSunflowerBase {α : Type*} [DecidableEq α]
    {r w : ℕ} {F : Finset (Finset α)} (hFne : F.Nonempty) (hFpos : ∀ S ∈ F, S.Nonempty)
    (hFw : ∀ S ∈ F, S.card ≤ w) (hsp : IsRatSpread (raoSunflowerBase r w : ℚ) F) :
    ∃ D ⊆ F, D.card = r ∧ (D : Set (Finset α)).Pairwise Disjoint := by
  rcases r with _ | r'
  · exact ⟨∅, empty_subset _, card_empty, fun _ h => absurd (mem_coe.mp h) (notMem_empty _)⟩
  · set H := F.image (toBiUnionSub F)
    have hHsp : IsRatSpread (raoSunflowerBase (r' + 1) w : ℚ) H := isRatSpread_restrict_biUnion hsp
    have hκ1 : (1 : ℚ) < (raoSunflowerBase (r' + 1) w : ℚ) := by
      exact_mod_cast Nat.lt_of_lt_of_le (by decide : 1 < 4) (four_le_raoSunflowerBase (r' + 1) w)
    have hHne : H.Nonempty := hFne.image (toBiUnionSub F)
    have hKiff : ∀ x, x ∈ (∅ : Finset {x // x ∈ F.biUnion id}) ↔ ∀ B ∈ H, x ∈ B := fun x => by
      simp only [notMem_empty, false_iff]
      intro hall
      have h1 := hHsp {x}
      have hflt : H.filter ({x} ⊆ ·) = H := by
        ext B
        simp only [mem_filter, singleton_subset_iff, and_iff_left_iff_imp]
        exact hall B
      rw [card_singleton, pow_one, hflt] at h1
      have hHposQ : (0 : ℚ) < (H.card : ℚ) := Nat.cast_pos.2 hHne.card_pos
      nlinarith
    have him : H.image (· \ ∅) = H := by
      ext B
      simp only [sdiff_empty, image_id']
    have hHw : ∀ B ∈ H, B.card ≤ w := card_mem_image_toBiUnionSub_le hFw
    have h0not : (∅ : Finset {x // x ∈ F.biUnion id}) ∉ H := fun h0 => by
      obtain ⟨A, hA, heq⟩ := mem_image.1 h0
      obtain ⟨x, hx⟩ := hFpos A hA
      have hx' : (⟨x, mem_biUnion.2 ⟨A, hA, hx⟩⟩ : {x // x ∈ F.biUnion id}) ∈ toBiUnionSub F A :=
        mem_filter.2 ⟨mem_univ _, hx⟩
      rw [heq] at hx'
      exact notMem_empty _ hx'
    obtain ⟨D, hDH, hDcard, hDsun⟩ := exists_sunflower_of_spread_link hHne hKiff h0not
      (him.symm ▸ hHw) (him.symm ▸ hHsp)
    refine ⟨D.image ofSubFinset, ?_,
      by rw [card_image_of_injective _ ofSubFinset_injective, hDcard], ?_⟩
    · intro A hA
      obtain ⟨B, hB, rfl⟩ := mem_image.1 hA
      obtain ⟨A₀, hA₀, rfl⟩ := mem_image.1 (hDH hB)
      rwa [ofSubFinset_toBiUnionSub hA₀]
    · intro A₁ h₁ A₂ h₂ hne
      obtain ⟨B₁, hB₁, rfl⟩ := mem_image.1 (mem_coe.1 h₁)
      obtain ⟨B₂, hB₂, rfl⟩ := mem_image.1 (mem_coe.1 h₂)
      rw [disjoint_iff_inter_eq_empty, ofSubFinset, ofSubFinset,
        ← image_inter B₁ B₂ Subtype.val_injective,
        hDsun.right hB₁ hB₂ (fun h => hne (by rw [h])), image_empty]

end Cslib.SetFamily

namespace Cslib

open Finset Cslib.SetFamily

/-- **Weak-Inequality Antichain Rao Sunflower Theorem (`≤ (5 r - 1) (⌊log₂ w⌋ + 1)` base):**
every antichain `F` of nonempty sets of size at most `w` on any ground type `α` satisfying
`(raoSunflowerBase r w) ^ w ≤ #F` contains an `r`-sunflower. -/
theorem containsSunflower_of_antichain_raoSunflowerBase_pow_le {α : Type*} [DecidableEq α]
    {r w : ℕ} {F : Finset (Finset α)} (hant : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → A = B)
    (hpos : ∀ A ∈ F, A.Nonempty) (hw : ∀ A ∈ F, A.card ≤ w)
    (hlarge : (raoSunflowerBase r w) ^ w ≤ F.card) :
    ContainsSunflower r F := by
  refine lift_containsSunflower_to_univ ?_
  set F' := F.image (toBiUnionSub F)
  have hκ1 : (1 : ℚ) < (raoSunflowerBase r w : ℚ) := by
    exact_mod_cast Nat.lt_of_lt_of_le (by decide : 1 < 4) (four_le_raoSunflowerBase r w)
  have hlarge' : ((raoSunflowerBase r w : ℚ)) ^ w ≤ (F'.card : ℚ) := by
    rw [card_image_of_injOn (toBiUnionSub_injOn F)]; exact_mod_cast hlarge
  obtain ⟨K, hSne, hKiff, hKnot, hbw, hsp⟩ := exists_antichain_isRatSpread_link
    (fun B₁ h₁ B₂ h₂ h12 => by
      obtain ⟨A₁, hA₁, rfl⟩ := mem_image.1 h₁; obtain ⟨A₂, hA₂, rfl⟩ := mem_image.1 h₂
      congr 1; exact hant A₁ hA₁ A₂ hA₂ (by
        rw [← ofSubFinset_toBiUnionSub hA₁, ← ofSubFinset_toBiUnionSub hA₂]
        exact image_subset_image h12))
    (fun B hB => by
      obtain ⟨A, hA, rfl⟩ := mem_image.1 hB; obtain ⟨x, hx⟩ := hpos A hA
      exact ⟨⟨x, mem_biUnion.2 ⟨A, hA, hx⟩⟩, mem_filter.2 ⟨mem_univ _, hx⟩⟩)
    (card_mem_image_toBiUnionSub_le hw)
    hκ1 hlarge'
  obtain ⟨T, hTS, hTcard, hTsun⟩ := exists_sunflower_of_spread_link hSne hKiff hKnot hbw hsp
  exact ⟨T, hTS.trans (filter_subset _ F'), hTcard, K, hTsun⟩

/-- **`(w + 1)`-Free Non-Uniform Rao Sunflower Theorem:**
every family `F` of finite sets of size at most `w` on any ground type `α` with
`(raoSunflowerBase r w) ^ w < #F` contains an `r`-sunflower, eliminating the `(w + 1)` factor of
size-pigeonhole reductions. -/
theorem containsSunflower_of_forall_card_le_raoSunflowerBase {α : Type*} [DecidableEq α]
    {r w : ℕ} {F : Finset (Finset α)} (hw : ∀ A ∈ F, A.card ≤ w)
    (hlarge : (raoSunflowerBase r w) ^ w < F.card) :
    ContainsSunflower r F := by
  rcases r with _ | r'
  · exact ⟨∅, empty_subset _, card_empty, ∅, fun _ h => absurd h (notMem_empty _),
      fun _ h => absurd h (notMem_empty _)⟩
  · rcases r' with _ | r''
    · obtain ⟨A₀, hA₀⟩ := card_pos.1 (Nat.zero_lt_of_lt hlarge)
      exact ⟨{A₀}, singleton_subset_iff.2 hA₀, card_singleton A₀, A₀,
        fun A hA => (mem_singleton.1 hA).symm ▸ Subset.rfl,
        fun A₁ h₁ A₂ h₂ hne => absurd ((mem_singleton.1 h₁).trans (mem_singleton.1 h₂).symm) hne⟩
    · rcases w with _ | w'
      · exfalso
        have hsub : F ⊆ {∅} := fun A hA =>
          mem_singleton.2 (card_eq_zero.1 (Nat.le_zero.1 (hw A hA)))
        have hle1 : F.card ≤ 1 := (card_le_card hsub).trans_eq (card_singleton _)
        simp only [pow_zero] at hlarge; omega
      · refine lift_containsSunflower_to_univ ?_
        set F' := F.image (toBiUnionSub F)
        set M : ℕ := raoSunflowerBase (r'' + 1 + 1) (w' + 1)
        have hM2 : 2 ≤ M := (by decide : 2 ≤ 4).trans (four_le_raoSunflowerBase _ _)
        have herase_ge : M ^ (w' + 1) ≤ (F'.erase ∅).card := by
          have hFc : F'.card = F.card := card_image_of_injOn (toBiUnionSub_injOn F)
          have hlt : M ^ (w' + 1) < F'.card := hFc.symm ▸ hlarge
          by_cases hm : ∅ ∈ F'
          · rw [card_erase_of_mem hm]; omega
          · rw [erase_eq_of_notMem hm]; omega
        obtain ⟨K, hSne, hKiff, hKnot, hbw, hsp⟩ :=
          exists_coreErase_spread_link hM2 (Nat.succ_pos w')
            (card_mem_image_toBiUnionSub_le hw) herase_ge
        obtain ⟨T, hTS, hTcard, hTsun⟩ := exists_sunflower_of_spread_link hSne hKiff hKnot hbw hsp
        exact ⟨T, hTS.trans ((filter_subset _ _).trans (erase_subset _ _)), hTcard, K, hTsun⟩

/-- **`(w + 1)`-Free Pluck Normal-Form Bound (`≤ (raoSunflowerBase p w) ^ w`):**
for `2 ≤ p`, plucking all `p`-petalled sunflowers from any `w`-bounded family leaves at most
`(raoSunflowerBase p w) ^ w` sets. -/
theorem card_pluckNormalForm_le_raoSunflowerBase {α : Type*} [DecidableEq α] {p w : ℕ}
    (hp : 2 ≤ p) {F : Finset (Finset α)} (hF : ∀ s ∈ F, s.card ≤ w) :
    (pluckNormalForm p F).card ≤ (raoSunflowerBase p w) ^ w :=
  not_lt.1 fun h => not_containsSunflower_pluckNormalForm hp F
    (containsSunflower_of_forall_card_le_raoSunflowerBase (forall_card_le_pluckNormalForm hF) h)

end Cslib

assert_not_exists Real
assert_not_exists Complex
