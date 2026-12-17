/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Geometry.Euclidean.RademacherShellAveraging
public import CslibFrontier.Foundations.Geometry.Euclidean.SphericalDesign
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

import CslibFrontier.Foundations.Data.Finset.SymmDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tuple-factor criterion for spherical `t`-designs and shared shell averaging

This module complements `CslibFrontier.Foundations.Geometry.Euclidean.RademacherShellAveraging`
with coordinate-tuple averaging machinery (for background on spherical `t`-designs, cf.
[DelsarteGoethalsSeidel1977], [Venkov2001]) on `EuclideanSpace ℝ (Fin d)`:

* **Even-tuple spherical-design criterion (`isSphericalDesign_of_even_tuple_factor`):** an
  antipodal finite nonempty shell `X` of radius `r > 0` satisfying a uniform double-factorial
  coordinate-tuple factorization up to order `2 * mMax` is a spherical `(2 * mMax + 1)`-design.
* **Shared coordinate-tuple sums (`sum_dTypeRoots_tuple`, `sum_blockSignShell_tuple`):** exact
  coordinate-product sums over `D_d`-type root shells and even-parity `±α` block sign shells.

## Main definitions

* `Cslib.ForMathlib.SphericalDesign.blockSignShell`: finite set of even-cardinality `±α` signed
  vectors supported on a block family `ℬ`.

## Main results

* `Cslib.ForMathlib.SphericalDesign.isSphericalDesign_of_even_tuple_factor`: multinomial pairing
  criterion for antipodal spherical `(2 * mMax + 1)`-designs.
* `Cslib.ForMathlib.SphericalDesign.dTypeRoots_neg_mem`,
  `Cslib.ForMathlib.SphericalDesign.mem_dTypeRoots_iff_abs`,
  `Cslib.ForMathlib.SphericalDesign.sum_dTypeRoots_tuple`: antipodality, coordinate
  characterization, and coordinate-tuple sums over `dTypeRoots d c`.
* `Cslib.ForMathlib.SphericalDesign.mem_blockSignShell_iff`,
  `Cslib.ForMathlib.SphericalDesign.blockSignShell_card`,
  `Cslib.ForMathlib.SphericalDesign.mem_blockSignShell_norm`,
  `Cslib.ForMathlib.SphericalDesign.blockSignShell_neg_mem`,
  `Cslib.ForMathlib.SphericalDesign.mem_blockSignShell_apply`,
  `Cslib.ForMathlib.SphericalDesign.disjoint_dTypeRoots_blockSignShell`,
  `Cslib.ForMathlib.SphericalDesign.sum_blockSignShell_tuple`: membership, cardinality, norm,
  antipodality, disjointness, and tuple-sum API for `blockSignShell`.
* `Cslib.ForMathlib.SphericalDesign.exists_eq_two_of_sum_eq_card_add_one`,
  `Cslib.ForMathlib.SphericalDesign.prod_doubleFactorial_eq_one_of_sum_eq_card`,
  `Cslib.ForMathlib.SphericalDesign.prod_doubleFactorial_eq_three_of_sum_eq_card_add_one`,
  `Cslib.ForMathlib.SphericalDesign.sum_coordMult_half_of_even`,
  `Cslib.ForMathlib.SphericalDesign.odd_coordMult_card_le`,
  `Cslib.ForMathlib.SphericalDesign.prod_sign_comp_eq_prod_filter_odd`: shared multiplicity and
  parity-sign helpers.

## References

* P. Delsarte, J. M. Goethals, and J. J. Seidel, *Spherical codes and designs*, Geom. Dedicata 6
  (1977), no. 3, 363–388 ([DelsarteGoethalsSeidel1977]; bibliographic metadata only, internal
  locators not inspected locally).
* B. Venkov, *Réseaux et designs sphériques*, in *Réseaux euclidiens, designs sphériques et
  formes modulaires*, Monogr. L'Enseign. Math. 37, Geneva, 2001, pp. 10–86 ([Venkov2001];
  bibliographic metadata only, internal locators not inspected locally).
-/

public section

namespace Cslib.ForMathlib.SphericalDesign

open Cslib.BitString
open scoped BigOperators symmDiff

section MultiplicityHelpers

private def coordMult {m : ℕ} {ι : Type*} [DecidableEq ι] (f : Fin m → ι) (i : ι) : ℕ :=
  (Finset.univ.filter fun t => f t = i).card

private theorem sum_coordMult_eq {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Fin m → ι) :
    ∑ i : ι, coordMult f i = m := by
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin m))) (t := (Finset.univ : Finset ι))
    (f := f) (fun _ _ => Finset.mem_univ _)
  simpa only [coordMult, Finset.card_univ, Fintype.card_fin] using h.symm

/-- If a positive integer family on `S` sums to `S.card + 1`, a unique coordinate equals `2` and
all others equal `1`. -/
theorem exists_eq_two_of_sum_eq_card_add_one {ι : Type*} [DecidableEq ι]
    {S : Finset ι} {a : ι → ℕ} (hpos : ∀ i ∈ S, 1 ≤ a i) (hsum : ∑ i ∈ S, a i = S.card + 1) :
    ∃ j ∈ S, a j = 2 ∧ ∀ i ∈ S.erase j, a i = 1 := by
  obtain ⟨j, hj, hj2⟩ : ∃ j ∈ S, 2 ≤ a j := by
    by_contra h
    push Not at h
    have hle : ∑ i ∈ S, a i ≤ S.card := by
      simpa only [Finset.sum_const, smul_eq_mul, mul_one] using
        Finset.sum_le_sum fun i hi => Nat.lt_succ_iff.mp (h i hi)
    omega
  have hrest : S.card - 1 ≤ ∑ i ∈ S.erase j, a i := by
    have hge := Finset.sum_le_sum (s := S.erase j) fun i hi =>
      hpos i (Finset.mem_erase.mp hi).right
    simpa only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hj] using hge
  have hsp := hsum
  rw [← Finset.add_sum_erase S a hj] at hsp
  have hposS : 1 ≤ S.card := Finset.card_pos.mpr ⟨j, hj⟩
  have hsum_ej : ∑ i ∈ S.erase j, a i = ∑ _i ∈ S.erase j, (1 : ℕ) := by
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hj]
    omega
  have hall := (Finset.sum_eq_sum_iff_of_le (fun i hi => hpos i (Finset.mem_erase.mp hi).right)).mp
    hsum_ej.symm
  exact ⟨j, hj, by omega, fun i hi => (hall i hi).symm⟩

/-- For any positive integer family `a` on `S` summing to `S.card`, `∏ i ∈ S, (2 * a i - 1)‼ = 1`.
-/
theorem prod_doubleFactorial_eq_one_of_sum_eq_card {ι : Type*}
    {S : Finset ι} (a : ι → ℕ) (hpos : ∀ i ∈ S, 1 ≤ a i)
    (hsum : ∑ i ∈ S, a i = S.card) :
    (∏ i ∈ S, ((Nat.doubleFactorial (2 * a i - 1) : ℕ) : ℝ)) = 1 := by
  have hsum' : ∑ _i ∈ S, (1 : ℕ) = ∑ i ∈ S, a i := by simp [hsum]
  have hall := (Finset.sum_eq_sum_iff_of_le hpos).mp hsum'
  refine Finset.prod_eq_one fun i hi => ?_
  rw [← hall i hi]
  norm_num [Nat.doubleFactorial]

/-- For any positive integer family `a` on `S` summing to `S.card + 1`,
`∏ i ∈ S, (2 * a i - 1)‼ = 3`. -/
theorem prod_doubleFactorial_eq_three_of_sum_eq_card_add_one {ι : Type*}
    {S : Finset ι} (a : ι → ℕ) (hpos : ∀ i ∈ S, 1 ≤ a i)
    (hsum : ∑ i ∈ S, a i = S.card + 1) :
    (∏ i ∈ S, ((Nat.doubleFactorial (2 * a i - 1) : ℕ) : ℝ)) = 3 := by
  classical
  obtain ⟨j, hj, hj2, hrest⟩ := exists_eq_two_of_sum_eq_card_add_one hpos hsum
  have hsum_ej : ∑ i ∈ S.erase j, a i = (S.erase j).card := by
    rw [Finset.sum_congr rfl hrest, Finset.sum_const, smul_eq_mul, mul_one]
  have hrest_prod : (∏ i ∈ S.erase j, ((Nat.doubleFactorial (2 * a i - 1) : ℕ) : ℝ)) = 1 :=
    prod_doubleFactorial_eq_one_of_sum_eq_card a
      (fun i hi => hpos i (Finset.mem_erase.mp hi).right) hsum_ej
  rw [← Finset.mul_prod_erase S _ hj, hj2, hrest_prod, mul_one]
  norm_num [Nat.doubleFactorial]

/-- Summary of half-multiplicities, support bounds, and odd double-factorial product for an
even-multiplicity coordinate tuple. -/
theorem sum_coordMult_half_of_even {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} {f : Fin (2 * k) → ι}
    (hev : ∀ i : ι, Even (Finset.univ.filter fun t => f t = i).card) :
    let S := Finset.univ.filter fun i : ι => 0 < (Finset.univ.filter fun t => f t = i).card
    (∑ i ∈ S, (Finset.univ.filter fun t => f t = i).card / 2) = k ∧
      (∀ i ∈ S, 1 ≤ (Finset.univ.filter fun t => f t = i).card / 2) ∧
      (1 ≤ k → 1 ≤ S.card ∧ S.card ≤ k) ∧
      (∏ i : ι, ((Nat.doubleFactorial (2 * ((Finset.univ.filter fun t => f t = i).card / 2) - 1) :
        ℕ) : ℝ)) =
        ∏ i ∈ S, ((Nat.doubleFactorial (2 * ((Finset.univ.filter fun t => f t = i).card / 2) - 1) :
          ℕ) : ℝ) := by
  intro S
  have hdiv : ∀ i : ι, 2 * ((Finset.univ.filter fun t => f t = i).card / 2) =
      (Finset.univ.filter fun t => f t = i).card := fun i => by
    obtain ⟨m, hm⟩ := hev i; omega
  have hsum_all := sum_coordMult_eq f
  have hzero : ∀ i : ι, i ∉ S → (Finset.univ.filter fun t => f t = i).card / 2 = 0 :=
    fun i hi => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hi
      omega
  have hsum_S : (∑ i ∈ S, (Finset.univ.filter fun t => f t = i).card / 2) = k := by
    have hsum_u : ∑ i : ι, (Finset.univ.filter fun t => f t = i).card / 2 = k := by
      have hmul : 2 * ∑ i : ι, (Finset.univ.filter fun t => f t = i).card / 2 = 2 * k := by
        rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ => hdiv i]
        exact hsum_all
      omega
    exact (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => hzero i hi).trans hsum_u
  have hpos : ∀ i ∈ S, 1 ≤ (Finset.univ.filter fun t => f t = i).card / 2 := fun i hi => by
    have hgt : 0 < (Finset.univ.filter fun t => f t = i).card := (Finset.mem_filter.mp hi).right
    have := hdiv i; omega
  have hbounds : 1 ≤ k → 1 ≤ S.card ∧ S.card ≤ k := fun hk => by
    have hne : S.Nonempty := ⟨f ⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.card_pos.mpr ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩⟩
    have hge := Finset.sum_le_sum hpos
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hsum_S] at hge
    exact ⟨Finset.card_pos.mpr hne, hge⟩
  have hprod :
      (∏ i : ι, ((Nat.doubleFactorial (2 * ((Finset.univ.filter fun t => f t = i).card / 2) - 1) :
        ℕ) : ℝ)) =
      ∏ i ∈ S, ((Nat.doubleFactorial (2 * ((Finset.univ.filter fun t => f t = i).card / 2) - 1) :
        ℕ) : ℝ) := by
    refine (Finset.prod_subset (Finset.filter_subset _ _) fun i _ hi => ?_).symm
    rw [hzero i hi]
    norm_num [Nat.doubleFactorial]
  exact ⟨hsum_S, hpos, hbounds, hprod⟩

/-- The number of coordinates occurring an odd number of times in `f : Fin m → ι` is at most
`m`. -/
theorem odd_coordMult_card_le {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (f : Fin m → ι) :
    (Finset.univ.filter fun i : ι => Odd (Finset.univ.filter fun t => f t = i).card).card ≤ m := by
  set O := Finset.univ.filter fun i : ι => Odd (Finset.univ.filter fun t => f t = i).card
  have hpos : ∀ i ∈ O, 1 ≤ (Finset.univ.filter fun t => f t = i).card := fun i hi => by
    obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hi).right; omega
  calc
    O.card = ∑ _i ∈ O, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ ∑ i ∈ O, (Finset.univ.filter fun t => f t = i).card := Finset.sum_le_sum hpos
    _ ≤ ∑ i : ι, (Finset.univ.filter fun t => f t = i).card :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ = m := sum_coordMult_eq f

/-- Fiberwise sign collapse: a product of `±1` signs indexed by `f : Fin m → ι` collapses to
coordinates with odd multiplicity. -/
theorem prod_sign_comp_eq_prod_filter_odd {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (f : Fin m → ι) (g : ι → ℝ) (hg : ∀ i : ι, g i ^ 2 = 1) :
    (∏ t : Fin m, g (f t)) =
      ∏ i ∈ Finset.univ.filter fun i : ι => Odd (Finset.univ.filter fun t => f t = i).card,
        g i := by
  rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (fun t _ => Finset.mem_univ (f t)), Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hcongr : (∏ t ∈ Finset.univ.filter (fun t => f t = i), g (f t)) =
      g i ^ (Finset.univ.filter fun t => f t = i).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).right]
  rw [hcongr]
  rcases Nat.even_or_odd (Finset.univ.filter fun t => f t = i).card with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hnot : ¬ Odd (Finset.univ.filter fun t => f t = i).card :=
      Nat.not_odd_iff_even.mpr ⟨r, hr⟩
    rw [ite_eq_right hnot, show (Finset.univ.filter fun t => f t = i).card = 2 * r by omega,
      pow_mul, hg i, one_pow]
  · rw [ite_eq_left ⟨r, hr⟩, show (Finset.univ.filter fun t => f t = i).card = 2 * r + 1 by omega,
      pow_add, pow_mul, hg i, one_pow, one_mul, pow_one]

end MultiplicityHelpers

section MultinomialPairing

private noncomputable def multW {m d : ℕ} (f : Fin m → Fin d) : ℝ :=
  if ∀ i, Even (coordMult f i)
  then ∏ i, ((Nat.doubleFactorial (2 * (coordMult f i / 2) - 1) : ℕ) : ℝ)
  else 0

private def removePair {k d : ℕ} (j : Fin (2 * k + 1)) (f : Fin (2 * k + 2) → Fin d) :
    Fin (2 * k) → Fin d :=
  fun t => f (j.succAbove t).castSucc

private def pairEquiv {k d : ℕ} (j : Fin (2 * k + 1)) :
    Fin d × Fin d × (Fin (2 * k) → Fin d) ≃ (Fin (2 * k + 2) → Fin d) where
  toFun q :=
    Fin.snoc (α := fun _ => Fin d) (Fin.insertNth (α := fun _ => Fin d) j q.1 q.2.2) q.2.1
  invFun f := (f j.castSucc, f (Fin.last (2 * k + 1)), removePair j f)
  left_inv q := by
    rcases q with ⟨c₁, c₂, f'⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [Fin.snoc_castSucc (α := fun _ => Fin d)]
    · simp [Fin.snoc_last (α := fun _ => Fin d)]
    · ext t
      simp [removePair, Fin.snoc_castSucc (α := fun _ => Fin d)]
  right_inv f := by
    funext t
    refine Fin.lastCases ?_ (fun i => ?_) t
    · exact Fin.snoc_last (α := fun _ => Fin d)
        (f (Fin.last (2 * k + 1)))
        (Fin.insertNth (α := fun _ => Fin d) j (f j.castSucc) (removePair j f))
    · change (Fin.snoc (α := fun _ => Fin d)
        (Fin.insertNth (α := fun _ => Fin d) j (f j.castSucc) (removePair j f))
        (f (Fin.last (2 * k + 1)))) i.castSucc = f i.castSucc
      rw [Fin.snoc_castSucc (α := fun _ => Fin d)]
      rcases eq_or_ne i j with rfl | hne
      · exact Fin.insertNth_apply_same (α := fun _ => Fin d) _ _ _
      · obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hne
        exact Fin.insertNth_apply_succAbove (α := fun _ => Fin d) _ _ _ _

private theorem coordMult_removePair {k d : ℕ} {f : Fin (2 * k + 2) → Fin d}
    {j : Fin (2 * k + 1)} (hj : f j.castSucc = f (Fin.last (2 * k + 1))) (i : Fin d) :
    coordMult f i =
      coordMult (removePair j f) i + if i = f (Fin.last (2 * k + 1)) then 2 else 0 := by
  unfold coordMult removePair
  rw [Finset.card_filter, Fin.sum_univ_castSucc, Fin.sum_univ_succAbove _ j, hj,
    ← Finset.card_filter]
  by_cases hi : i = f (Fin.last (2 * k + 1))
  · subst hi; simp only [↓reduceIte]; omega
  · have hne : f (Fin.last (2 * k + 1)) ≠ i := fun h => hi h.symm
    simp only [hi, hne, ↓reduceIte]; omega

private theorem prod_removePair_step {k d : ℕ} {f : Fin (2 * k + 2) → Fin d}
    (hev : ∀ i, Even (coordMult f i)) {j : Fin (2 * k + 1)}
    (hj : f j.castSucc = f (Fin.last (2 * k + 1))) :
    ((coordMult f (f (Fin.last (2 * k + 1))) - 1 : ℕ) : ℝ) * multW (removePair j f) =
      multW f := by
  set c₀ : Fin d := f (Fin.last (2 * k + 1))
  have hm : ∀ i, coordMult f i = coordMult (removePair j f) i + if i = c₀ then 2 else 0 :=
    coordMult_removePair hj
  have hev' : ∀ i, Even (coordMult (removePair j f) i) := fun i => by
    have hmi := hm i
    by_cases hi : i = c₀
    · subst hi
      simp only [↓reduceIte] at hmi
      obtain ⟨r, hr⟩ := hev c₀; exact ⟨r - 1, by omega⟩
    · simp only [hi, ↓reduceIte, add_zero] at hmi
      exact hmi ▸ hev i
  simp only [multW, ite_eq_left hev, ite_eq_left hev']
  have hcm0 : coordMult f c₀ = coordMult (removePair j f) c₀ + 2 := by
    simpa only [↓reduceIte] using hm c₀
  obtain ⟨r, hr⟩ := hev c₀
  have hpos0 : 0 < coordMult f c₀ :=
    Finset.card_pos.mpr ⟨Fin.last _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have h21 : 2 * (coordMult f c₀ / 2) - 1 = (2 * (coordMult (removePair j f) c₀ / 2)) + 1 := by
    omega
  have hc0_eq : ((coordMult f c₀ - 1 : ℕ) : ℝ) *
      ((Nat.doubleFactorial (2 * (coordMult (removePair j f) c₀ / 2) - 1) : ℕ) : ℝ) =
      ((Nat.doubleFactorial (2 * (coordMult f c₀ / 2) - 1) : ℕ) : ℝ) := by
    rw [h21, Nat.doubleFactorial_add_one,
      show 2 * (coordMult (removePair j f) c₀ / 2) + 1 = coordMult f c₀ - 1 by omega]
    push_cast; rfl
  have hrest : (∏ i ∈ Finset.univ.erase c₀,
      ((Nat.doubleFactorial (2 * (coordMult (removePair j f) i / 2) - 1) : ℕ) : ℝ)) =
      ∏ i ∈ Finset.univ.erase c₀,
        ((Nat.doubleFactorial (2 * (coordMult f i / 2) - 1) : ℕ) : ℝ) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hmi := hm i
    simp only [(Finset.mem_erase.mp hi).left, ↓reduceIte, add_zero] at hmi
    rw [hmi]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c₀), ← mul_assoc, hc0_eq, hrest]

private theorem sum_removePair_eq_multW {k d : ℕ} (f : Fin (2 * k + 2) → Fin d) :
    (∑ j : Fin (2 * k + 1), if f j.castSucc = f (Fin.last (2 * k + 1)) then multW (removePair j f)
      else 0) = multW f := by
  set c₀ : Fin d := f (Fin.last (2 * k + 1))
  by_cases hev : ∀ i, Even (coordMult f i)
  · have hcnt : (∑ j : Fin (2 * k + 1), if f j.castSucc = c₀ then (1 : ℝ) else 0) =
        ((coordMult f c₀ - 1 : ℕ) : ℝ) := by
      have hm : coordMult f c₀ =
          (∑ j : Fin (2 * k + 1), if f j.castSucc = c₀ then 1 else 0) + 1 := by
        simp only [coordMult, Finset.card_filter, Fin.sum_univ_castSucc, c₀, ↓reduceIte]
      have hcast : ((coordMult f c₀ - 1 : ℕ) : ℝ) = (coordMult f c₀ : ℝ) - 1 := by
        rw [hm, Nat.add_sub_cancel]; push_cast; ring
      rw [hcast, hm]; push_cast; ring
    have hpos : (0 : ℝ) < ((coordMult f c₀ - 1 : ℕ) : ℝ) := by
      obtain ⟨r, hr⟩ := hev c₀
      have h0 : 0 < coordMult f c₀ :=
        Finset.card_pos.mpr ⟨Fin.last _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      exact Nat.cast_pos.mpr (by omega)
    have hmul : ((coordMult f c₀ - 1 : ℕ) : ℝ) *
        (∑ j : Fin (2 * k + 1), if f j.castSucc = c₀ then multW (removePair j f) else 0) =
        ((coordMult f c₀ - 1 : ℕ) : ℝ) * multW f := by
      rw [Finset.mul_sum]
      calc (∑ j : Fin (2 * k + 1), ((coordMult f c₀ - 1 : ℕ) : ℝ) *
            (if f j.castSucc = c₀ then multW (removePair j f) else 0))
          = ∑ j : Fin (2 * k + 1), (if f j.castSucc = c₀ then (1 : ℝ) else 0) * multW f := by
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hj : f j.castSucc = c₀
            · simp only [hj, ↓reduceIte, one_mul]; exact prod_removePair_step hev hj
            · simp only [hj, ↓reduceIte, mul_zero, zero_mul]
        _ = (∑ j : Fin (2 * k + 1), if f j.castSucc = c₀ then (1 : ℝ) else 0) * multW f :=
            (Finset.sum_mul _ _ _).symm
        _ = ((coordMult f c₀ - 1 : ℕ) : ℝ) * multW f := by rw [hcnt]
    exact mul_left_cancel₀ hpos.ne' hmul
  · simp only [multW, ite_eq_right hev]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : f j.castSucc = f (Fin.last (2 * k + 1))
    · rw [ite_eq_left hj]
      have hnot : ¬ ∀ i, Even (coordMult (removePair j f) i) := fun h => hev fun i => by
        rw [coordMult_removePair hj i]
        split_ifs
        · exact (h i).add even_two
        · simpa using h i
      exact ite_eq_right hnot
    · exact ite_eq_right hj

private theorem doubleFactorial_mul_norm_sq_pow {d k : ℕ} (u : Fin d → ℝ) :
    ((Nat.doubleFactorial (2 * k - 1) : ℕ) : ℝ) * (∑ i : Fin d, u i ^ 2) ^ k =
      ∑ f : Fin (2 * k) → Fin d, multW f * ∏ t : Fin (2 * k), u (f t) := by
  induction k with
  | zero =>
      simp only [Nat.mul_zero, Nat.zero_sub, Nat.doubleFactorial, Nat.cast_one, pow_zero, mul_one]
      rw [Fintype.sum_subsingleton _ (fun t : Fin 0 => t.elim0)]
      simp [multW, coordMult]
  | succ k ih =>
      have hstep : ((Nat.doubleFactorial (2 * (k + 1) - 1) : ℕ) : ℝ) *
          (∑ i : Fin d, u i ^ 2) ^ (k + 1) =
          ∑ j : Fin (2 * k + 1), (∑ c : Fin d, u c ^ 2) *
            (((Nat.doubleFactorial (2 * k - 1) : ℕ) : ℝ) * (∑ i : Fin d, u i ^ 2) ^ k) := by
        rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, Nat.doubleFactorial_add_one, pow_succ,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
      rw [hstep, ih]
      have hterm : ∀ j : Fin (2 * k + 1),
          (∑ c : Fin d, u c ^ 2) * (∑ f' : Fin (2 * k) → Fin d,
            multW f' * ∏ t : Fin (2 * k), u (f' t)) =
          ∑ f : Fin (2 * k + 2) → Fin d,
            (if f j.castSucc = f (Fin.last (2 * k + 1)) then multW (removePair j f) else 0) *
              ∏ t : Fin (2 * k + 2), u (f t) := fun j => by
        rw [← Equiv.sum_comp (pairEquiv j)]
        simp only [Fintype.sum_prod_type]
        have hpair : ∀ c₁ c₂ (f' : Fin (2 * k) → Fin d),
            (pairEquiv j (c₁, c₂, f')) j.castSucc = c₁ ∧
              (pairEquiv j (c₁, c₂, f')) (Fin.last (2 * k + 1)) = c₂ ∧
              removePair j (pairEquiv j (c₁, c₂, f')) = f' ∧
              (∏ t : Fin (2 * k + 2), u (pairEquiv j (c₁, c₂, f') t)) =
                u c₂ * u c₁ * ∏ t : Fin (2 * k), u (f' t) := fun c₁ c₂ f' => by
          refine ⟨by simp [pairEquiv, Fin.snoc_castSucc (α := fun _ => Fin d)],
            by simp [pairEquiv, Fin.snoc_last (α := fun _ => Fin d)],
            funext fun t => by
              simp [removePair, pairEquiv, Fin.snoc_castSucc (α := fun _ => Fin d)],
            ?_⟩
          have h0 : pairEquiv j (c₁, c₂, f') = Fin.snoc (α := fun _ => Fin d)
              (Fin.insertNth (α := fun _ => Fin d) j c₁ f') c₂ := rfl
          rw [h0, Fin.prod_univ_castSucc, Fin.snoc_last (α := fun _ => Fin d),
            Finset.prod_congr rfl (fun i _ => by rw [Fin.snoc_castSucc (α := fun _ => Fin d)]),
            Fin.prod_univ_succAbove _ j, Fin.insertNth_apply_same]
          simp only [Fin.insertNth_apply_succAbove]
          ring
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro c₁ _
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun f' _ => ?_
        rw [Finset.sum_congr rfl fun c₂ _ => by
          rcases hpair c₁ c₂ f' with ⟨h1, h2, h3, h4⟩
          rw [h1, h2, h3, h4]]
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        ring
      rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_comm]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.sum_mul, sum_removePair_eq_multW]
      rfl

private theorem sum_inner_even_pow_of_tuple_factor {d : ℕ}
    (X : Finset (EuclideanSpace ℝ (Fin d))) (k : ℕ) (C : ℝ)
    (hfac : ∀ f : Fin (2 * k) → Fin d,
      (∑ v ∈ X, ∏ t : Fin (2 * k), v (f t)) = C * multW f)
    (u : EuclideanSpace ℝ (Fin d)) :
    (∑ v ∈ X, inner ℝ u v ^ (2 * k)) =
      C * ((Nat.doubleFactorial (2 * k - 1) : ℕ) : ℝ) * ‖u‖ ^ (2 * k) := by
  have hpow : ∀ v : EuclideanSpace ℝ (Fin d),
      inner ℝ u v ^ (2 * k) =
        ∑ f : Fin (2 * k) → Fin d, (∏ t : Fin (2 * k), u (f t)) * (∏ t : Fin (2 * k), v (f t)) :=
    fun v => by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_pow]
      exact Finset.sum_congr rfl fun f _ => by rw [Finset.prod_mul_distrib, mul_comm]
  calc ∑ v ∈ X, inner ℝ u v ^ (2 * k)
      = ∑ v ∈ X, ∑ f : Fin (2 * k) → Fin d,
          (∏ t : Fin (2 * k), u (f t)) * (∏ t : Fin (2 * k), v (f t)) :=
        Finset.sum_congr rfl fun v _ => hpow v
    _ = ∑ f : Fin (2 * k) → Fin d,
          (∏ t : Fin (2 * k), u (f t)) * (∑ v ∈ X, ∏ t : Fin (2 * k), v (f t)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun f _ => by rw [Finset.mul_sum]
    _ = C * ∑ f : Fin (2 * k) → Fin d, multW f * ∏ t : Fin (2 * k), u (f t) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun f _ => by rw [hfac f]; ring
    _ = C * (((Nat.doubleFactorial (2 * k - 1) : ℕ) : ℝ) * (∑ i : Fin d, u i ^ 2) ^ k) := by
        rw [← doubleFactorial_mul_norm_sq_pow]
    _ = C * ((Nat.doubleFactorial (2 * k - 1) : ℕ) : ℝ) * ‖u‖ ^ (2 * k) := by
        rw [← EuclideanSpace.real_norm_sq_eq u, ← pow_mul, mul_assoc]

private def doubleIdx {k d : ℕ} (g : Fin k → Fin d) : Fin (2 * k) → Fin d :=
  fun t => g ⟨t.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩

private def twoFinEquiv (k : ℕ) : Fin k × Bool ≃ Fin (2 * k) where
  toFun p := ⟨2 * p.1.val + if p.2 then 1 else 0, by
    have hj := p.1.isLt
    cases p.2
    · simp
    · simp; omega⟩
  invFun t := (⟨t.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩, decide (t.val % 2 = 1))
  left_inv p := by
    rcases p with ⟨j, b⟩
    have hj := j.isLt
    refine Prod.ext (Fin.ext ?_) ?_
    · cases b
      · simp
      · simp; omega
    · cases b <;> simp [Nat.add_mod]
  right_inv t := by
    ext; dsimp
    rcases Nat.mod_two_eq_zero_or_one t.val with h | h <;> (simp [h]; omega)

private theorem twoFinEquiv_div_two {k : ℕ} (j : Fin k) (b : Bool) :
    (⟨((twoFinEquiv k) (j, b)).val / 2, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin k) = j := by
  ext
  cases b
  · simp [twoFinEquiv]
  · simp [twoFinEquiv]; omega

private theorem coordMult_doubleIdx {k d : ℕ} (g : Fin k → Fin d) (i : Fin d) :
    coordMult (doubleIdx g) i = 2 * coordMult g i := by
  unfold coordMult
  rw [Finset.card_filter, ← Equiv.sum_comp (twoFinEquiv k)]
  simp only [Fintype.sum_prod_type]
  have hterm : ∀ j : Fin k, ∀ b : Bool,
      (if doubleIdx g ((twoFinEquiv k) (j, b)) = i then 1 else 0) =
      if g j = i then 1 else 0 := fun j b => by
    simp only [doubleIdx, twoFinEquiv_div_two]
  simp_rw [hterm, Fintype.sum_bool, ← two_mul, ← Finset.mul_sum, ← Finset.card_filter]

private theorem sum_doubleFactorial_coordMult (d k : ℕ) :
    (∑ g : Fin k → Fin d,
      ∏ i : Fin d, ((Nat.doubleFactorial (2 * coordMult g i - 1) : ℕ) : ℝ)) =
      ∏ j ∈ Finset.range k, ((d + 2 * j : ℕ) : ℝ) := by
  induction k with
  | zero =>
      rw [Fintype.sum_subsingleton _ (fun t : Fin 0 => t.elim0)]
      simp [coordMult]
  | succ k ih =>
      rw [← Fintype.sum_equiv (Fin.snocEquiv fun _ : Fin (k + 1) => Fin d) _ _ (fun _ => rfl)]
      simp only [Fintype.sum_prod_type, Fin.snocEquiv_apply]
      have hcoord : ∀ (g' : Fin k → Fin d) (c i : Fin d),
          coordMult (Fin.snoc (α := fun _ => Fin d) g' c) i =
            coordMult g' i + if i = c then 1 else 0 := fun g' c i => by
        unfold coordMult
        rw [Finset.card_filter, Fin.sum_univ_castSucc, Fin.snoc_last (α := fun _ => Fin d)]
        simp only [Fin.snoc_castSucc (α := fun _ => Fin d), ← Finset.card_filter]
        by_cases hi : i = c
        · subst hi; simp
        · have hci : c ≠ i := fun h => hi h.symm
          simp [hi, hci]
      have hstep : ∀ (g' : Fin k → Fin d) (c : Fin d),
          (∏ i : Fin d, ((Nat.doubleFactorial
            (2 * coordMult (Fin.snoc (α := fun _ => Fin d) g' c) i - 1) : ℕ) : ℝ)) =
            ((2 * coordMult g' c + 1 : ℕ) : ℝ) *
              ∏ i : Fin d, ((Nat.doubleFactorial (2 * coordMult g' i - 1) : ℕ) : ℝ) := by
        intro g' c
        have hmul : ((2 * coordMult g' c + 1 : ℕ) : ℝ) *
            ((Nat.doubleFactorial (2 * coordMult g' c - 1) : ℕ) : ℝ) =
            ((Nat.doubleFactorial (2 * coordMult (Fin.snoc (α := fun _ => Fin d) g' c) c - 1) :
              ℕ) : ℝ) := by
          rw [hcoord, ite_eq_left rfl,
            show 2 * (coordMult g' c + 1) - 1 = 2 * coordMult g' c + 1 by omega,
            Nat.doubleFactorial_add_one]
          push_cast; ring
        have hrest : (∏ i ∈ Finset.univ.erase c,
            ((Nat.doubleFactorial (2 * coordMult (Fin.snoc (α := fun _ => Fin d) g' c) i - 1) :
              ℕ) : ℝ)) =
            ∏ i ∈ Finset.univ.erase c,
              ((Nat.doubleFactorial (2 * coordMult g' i - 1) : ℕ) : ℝ) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          rw [hcoord, ite_eq_right (Finset.mem_erase.mp hi).left, add_zero]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c), ← mul_assoc, hmul, hrest]
      simp_rw [hstep]
      have hsum_c : ∀ g' : Fin k → Fin d,
          (∑ c : Fin d, ((2 * coordMult g' c + 1 : ℕ) : ℝ)) = ((d + 2 * k : ℕ) : ℝ) := fun g' => by
        have hnat : ∑ c : Fin d, (2 * coordMult g' c + 1) = d + 2 * k := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_coordMult_eq g', Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
          omega
        exact_mod_cast hnat
      have hinner : ∀ g' : Fin k → Fin d,
          (∑ c : Fin d, ((2 * coordMult g' c + 1 : ℕ) : ℝ) *
            ∏ i : Fin d, ((Nat.doubleFactorial (2 * coordMult g' i - 1) : ℕ) : ℝ)) =
          ((d + 2 * k : ℕ) : ℝ) *
            ∏ i : Fin d, ((Nat.doubleFactorial (2 * coordMult g' i - 1) : ℕ) : ℝ) := fun g' => by
        rw [← Finset.sum_mul, hsum_c g']
      rw [Finset.sum_comm, Finset.sum_congr rfl fun g' _ => hinner g', ← Finset.mul_sum, ih,
        Finset.prod_range_succ, mul_comm]

private theorem cast_doubleFactorial_two_mul_sub_one (k : ℕ) :
    ((Nat.doubleFactorial (2 * k - 1) : ℕ) : ℝ) = ∏ i ∈ Finset.range k, ((2 * i + 1 : ℕ) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, Nat.doubleFactorial_add_one,
        Finset.prod_range_succ, mul_comm, ← ih]
      push_cast; ring

/-- An antipodal finite nonempty shell `X` of radius `r > 0` satisfying the odd double-factorial
tuple-factor law up to order `2 * mMax` is a spherical `(2 * mMax + 1)`-design. -/
theorem isSphericalDesign_of_even_tuple_factor {d mMax : ℕ}
    (X : Finset (EuclideanSpace ℝ (Fin d))) (hne : X.Nonempty) (r : ℝ) (hr : 0 < r)
    (hsph : ∀ v ∈ X, ‖v‖ = r) (hneg : ∀ v ∈ X, -v ∈ X) (C : ℕ → ℝ)
    (hfac : ∀ k : ℕ, 1 ≤ k → k ≤ mMax → ∀ f : Fin (2 * k) → Fin d,
      (∑ v ∈ X, ∏ t : Fin (2 * k), v (f t)) =
        C k * (if ∀ i : Fin d, Even ((Finset.univ.filter fun t => f t = i).card)
          then ∏ i : Fin d,
            ((Nat.doubleFactorial (2 * ((Finset.univ.filter fun t => f t = i).card / 2) - 1) :
              ℕ) : ℝ)
          else 0)) :
    IsSphericalDesign X (2 * mMax + 1) := by
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · obtain ⟨v₀, hv₀⟩ := hne
      have hnorm := hsph v₀ hv₀
      rw [Subsingleton.elim v₀ 0, norm_zero] at hnorm
      exact absurd hnorm.symm hr.ne'
    · exact hd
  have hC : ∀ k : ℕ, 1 ≤ k → k ≤ mMax →
      C k * ((Nat.doubleFactorial (2 * k - 1) : ℕ) : ℝ) =
        sphericalZonalCoeff d (2 * k) r * (X.card : ℝ) := by
    intro k hk1 hkm
    have hprod_pos : (0 : ℝ) < ∏ j ∈ Finset.range k, ((d + 2 * j : ℕ) : ℝ) :=
      Finset.prod_pos fun j _ => Nat.cast_pos.mpr (by omega)
    have hlhs : (∑ g : Fin k → Fin d, ∑ v ∈ X, ∏ t : Fin (2 * k), v (doubleIdx g t)) =
        r ^ (2 * k) * (X.card : ℝ) := by
      rw [Finset.sum_comm]
      have hv_sum : ∀ v ∈ X,
          (∑ g : Fin k → Fin d, ∏ t : Fin (2 * k), v (doubleIdx g t)) = r ^ (2 * k) :=
        fun v hv => by
          have hterm : ∀ g : Fin k → Fin d,
              (∏ t : Fin (2 * k), v (doubleIdx g t)) = ∏ j : Fin k, v (g j) ^ 2 := fun g => by
            rw [← Equiv.prod_comp (twoFinEquiv k)]
            simp only [Fintype.prod_prod_type, doubleIdx, twoFinEquiv_div_two, Fintype.prod_bool,
              sq]
          rw [Finset.sum_congr rfl fun g _ => hterm g,
            ← Fintype.sum_pow (f := fun i : Fin d => v i ^ 2),
            ← EuclideanSpace.real_norm_sq_eq v, hsph v hv, pow_mul]
      rw [Finset.sum_congr rfl hv_sum, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hrhs : (∑ g : Fin k → Fin d, ∑ v ∈ X, ∏ t : Fin (2 * k), v (doubleIdx g t)) =
        C k * ∏ j ∈ Finset.range k, ((d + 2 * j : ℕ) : ℝ) := by
      have hterm : ∀ g : Fin k → Fin d,
          (∑ v ∈ X, ∏ t : Fin (2 * k), v (doubleIdx g t)) =
            C k * ∏ i : Fin d, ((Nat.doubleFactorial (2 * coordMult g i - 1) : ℕ) : ℝ) :=
        fun g => by
          rw [hfac k hk1 hkm (doubleIdx g)]
          have hev : ∀ i : Fin d, Even (coordMult (doubleIdx g) i) := fun i =>
            ⟨coordMult g i, by rw [coordMult_doubleIdx, two_mul]⟩
          change C k * multW (doubleIdx g) = _
          simp only [multW, ite_eq_left hev]
          congr 1
          exact Finset.prod_congr rfl fun i _ => by
            rw [coordMult_doubleIdx, Nat.mul_div_cancel_left _ (by norm_num)]
      rw [Finset.sum_congr rfl fun g _ => hterm g, ← Finset.mul_sum, sum_doubleFactorial_coordMult]
    rw [eq_div_of_mul_eq hprod_pos.ne' (hrhs.symm.trans hlhs), sphericalZonalCoeff,
      ite_eq_left (even_two_mul k), Nat.mul_div_cancel_left k (by norm_num),
      ← cast_doubleFactorial_two_mul_sub_one]
    ring
  refine (isSphericalDesign_iff_zonalMoments hne hr hsph).mpr fun m hm u => ?_
  rcases Nat.even_or_odd m with hmev | hmodd
  · rcases eq_or_ne m 0 with rfl | hm0
    · simp only [pow_zero, Finset.sum_const, nsmul_eq_mul, sphericalZonalCoeff, Even.zero,
        ↓reduceIte, Nat.zero_div, Finset.range_zero, Finset.prod_empty, mul_one, div_one]
      ring
    · obtain ⟨k, rfl⟩ := hmev
      have hk1 : 1 ≤ k := by omega
      have hkm : k ≤ mMax := by omega
      rw [← two_mul, sum_inner_even_pow_of_tuple_factor X k (C k) (hfac k hk1 hkm) u, hC k hk1 hkm]
  · have hzero : (∑ v ∈ X, inner ℝ u v ^ m) = 0 := sum_eq_zero_of_antipodal hmodd hneg u
    have hnot : ¬ Even m := Nat.not_even_iff_odd.mpr hmodd
    simp only [hzero, sphericalZonalCoeff, ite_eq_right hnot, zero_mul]

end MultinomialPairing

section DTypeTupleSums

private theorem dTypePair_sum_of_subset {d m : ℕ} (c : ℝ) (f : Fin m → Fin d) {i j : Fin d}
    (hij : i < j)
    (hsub : (Finset.univ.filter fun r : Fin d => 0 < coordMult f r) ⊆ ({i, j} : Finset (Fin d))) :
    let g := fun s₁ s₂ : ℝ => ∏ t : Fin m, (dTypeVec i j s₁ s₂) (f t)
    g (-c) (-c) + g (-c) c + g c (-c) + g c c =
      if ∀ r : Fin d, Even (coordMult f r) then 4 * c ^ m else 0 := by
  intro g
  set S := Finset.univ.filter fun r : Fin d => 0 < coordMult f r
  have hcoord : ∀ t : Fin m, f t = i ∨ f t = j := fun t => by
    have ht : f t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hsub ht
  have hfj : (Finset.univ.filter fun t : Fin m => ¬ f t = i) =
      Finset.univ.filter fun t => f t = j := Finset.ext fun t => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => (hcoord t).resolve_left h, fun h h' => hij.ne (h'.symm.trans h)⟩
  have hsum_deg : coordMult f i + coordMult f j = m := by
    simpa only [coordMult, hfj, Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
        (p := fun t => f t = i)
  have hg_eq : ∀ s₁ s₂ : ℝ, g s₁ s₂ = s₁ ^ coordMult f i * s₂ ^ coordMult f j := fun s₁ s₂ => by
    have hterm : ∀ t : Fin m, (dTypeVec i j s₁ s₂) (f t) = if f t = i then s₁ else s₂ :=
      fun t => by rcases hcoord t with h | h <;> simp [dTypeVec, h, hij.ne, hij.ne']
    simp only [g, hterm, Finset.prod_ite, Finset.prod_const, coordMult, hfj]
  have hev_iff : (∀ r, Even (coordMult f r)) ↔ Even (coordMult f i) ∧ Even (coordMult f j) :=
    ⟨fun h => ⟨h i, h j⟩, fun ⟨hi, hj⟩ r => by
      by_cases hr : r ∈ S
      · rcases Finset.mem_insert.mp (hsub hr) with rfl | h'
        · exact hi
        · exact (Finset.mem_singleton.mp h') ▸ hj
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hr
        exact hr ▸ Even.zero⟩
  have hpair : ∀ n : ℕ, (-c) ^ n + c ^ n = if Even n then 2 * c ^ n else 0 := fun n => by
    rcases Nat.even_or_odd n with h | h
    · rw [ite_eq_left h, h.neg_pow]; ring
    · rw [ite_eq_right (Nat.not_even_iff_odd.mpr h), h.neg_pow]; ring
  rw [show g (-c) (-c) + g (-c) c + g c (-c) + g c c =
      ((-c) ^ coordMult f i + c ^ coordMult f i) *
        ((-c) ^ coordMult f j + c ^ coordMult f j) by
      rw [hg_eq, hg_eq, hg_eq, hg_eq]; ring,
    hpair, hpair]
  by_cases hi : Even (coordMult f i) <;> by_cases hj : Even (coordMult f j)
  · rw [ite_eq_left hi, ite_eq_left hj, ite_eq_left (hev_iff.mpr ⟨hi, hj⟩),
      show 2 * c ^ coordMult f i * (2 * c ^ coordMult f j) =
        4 * c ^ (coordMult f i + coordMult f j) by rw [pow_add]; ring, hsum_deg]
  · simp [hi, hj, hev_iff]
  · simp [hi, hj, hev_iff]
  · simp [hi, hj, hev_iff]

private theorem count_lt_pairs_superset_real {d : ℕ} (S : Finset (Fin d)) (hne : S.Nonempty) :
    (∑ i : Fin d, ∑ j : Fin d, if i < j ∧ S ⊆ ({i, j} : Finset (Fin d)) then (1 : ℝ) else 0) =
      if S.card = 1 then (d : ℝ) - 1 else if S.card = 2 then 1 else 0 := by
  have hcnt : (∑ i : Fin d, ∑ j : Fin d,
      if i < j ∧ S ⊆ ({i, j} : Finset (Fin d)) then (1 : ℝ) else 0) =
      (((Finset.univ : Finset (Fin d × Fin d)).filter fun q =>
        q.1 < q.2 ∧ S ⊆ ({q.1, q.2} : Finset (Fin d))).card : ℝ) := by
    symm
    rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [hcnt]
  by_cases h1 : S.card = 1
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
    have hbij : ((Finset.univ : Finset (Fin d × Fin d)).filter fun q =>
        q.1 < q.2 ∧ ({x} : Finset (Fin d)) ⊆ {q.1, q.2}).card = (Finset.univ.erase x).card :=
      (Finset.card_bij (fun p _ => if p < x then (p, x) else (x, p))
        (fun p hp => by
          by_cases hlt : p < x
          · simp [hlt]
          · simp [hlt, lt_of_le_of_ne (not_lt.mp hlt) (Finset.mem_erase.mp hp).left.symm])
        (fun p₁ hp₁ p₂ hp₂ heq => by
          by_cases hlt₁ : p₁ < x <;> by_cases hlt₂ : p₂ < x <;>
            simp only [hlt₁, hlt₂, ↓reduceIte, Prod.mk.injEq] at heq
          · exact heq.1
          · exact absurd heq.1 (Finset.mem_erase.mp hp₁).left
          · exact absurd heq.1.symm (Finset.mem_erase.mp hp₂).left
          · exact heq.2)
        fun q hq => by
          rcases Finset.mem_filter.mp hq with ⟨_, hlt, hsub⟩
          rcases Finset.mem_insert.mp (hsub (Finset.mem_singleton_self x)) with rfl | hq2
          · exact ⟨q.2, Finset.mem_erase.mpr ⟨hlt.ne', Finset.mem_univ _⟩,
              by simp [not_lt.mpr hlt.le]⟩
          · rcases Finset.mem_singleton.mp hq2 with rfl
            exact ⟨q.1, Finset.mem_erase.mpr ⟨hlt.ne, Finset.mem_univ _⟩, by simp [hlt]⟩).symm
    rw [Finset.card_singleton, ite_eq_left rfl, hbij, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, Nat.cast_sub (show 1 ≤ d from x.pos), Nat.cast_one]
  · rw [ite_eq_right h1]
    by_cases h2 : S.card = 2
    · rw [ite_eq_left h2]
      have hpair_lt : ∀ a b : Fin d, a < b →
          ((Finset.univ : Finset (Fin d × Fin d)).filter fun q =>
            q.1 < q.2 ∧ ({a, b} : Finset (Fin d)) ⊆ {q.1, q.2}) = {(a, b)} := fun a b hab => by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert]
        exact ⟨by
            rintro ⟨hq, rfl | rfl, rfl | rfl⟩ <;>
              [exact absurd rfl hab.ne; rfl; exact absurd hq (not_lt.mpr hab.le);
                exact absurd rfl hab.ne],
          fun h => h ▸ ⟨hab, Or.inl rfl, Or.inr rfl⟩⟩
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h2
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · rw [hpair_lt x y hlt, Finset.card_singleton]; norm_num
      · rw [Finset.pair_comm, hpair_lt y x hgt, Finset.card_singleton]; norm_num
    · rw [ite_eq_right h2]
      have hge3 : 3 ≤ S.card := by have := Finset.card_pos.mpr hne; omega
      rw [Finset.filter_eq_empty_iff.mpr fun q _ hq => by
        have := (Finset.card_le_card hq.2).trans Finset.card_le_two; omega, Finset.card_empty]
      norm_num

/-- Negating a root vector in `dTypeRoots d c` stays in `dTypeRoots d c`. -/
theorem dTypeRoots_neg_mem {d : ℕ} {c : ℝ} {v : EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ dTypeRoots d c) : -v ∈ dTypeRoots d c := by
  rcases mem_dTypeRoots_iff.mp hv with ⟨i, j, hij, b₁, b₂, rfl⟩
  refine mem_dTypeRoots_iff.mpr ⟨i, j, hij, !b₁, !b₂, ?_⟩
  ext k
  simp only [PiLp.neg_apply, dTypeVec, signVal_not]
  split_ifs <;> ring

/-- Coordinate characterization of `dTypeRoots d c` for `c > 0`. -/
theorem mem_dTypeRoots_iff_abs {d : ℕ} {c : ℝ} (hc : 0 < c) {v : EuclideanSpace ℝ (Fin d)} :
    v ∈ dTypeRoots d c ↔
      ∃ i j : Fin d, i ≠ j ∧ |v i| = c ∧ |v j| = c ∧ ∀ k, k ≠ i → k ≠ j → v k = 0 := by
  have hsign : ∀ x : ℝ, |x| = c → signVal (decide (x < 0)) * c = x := fun x hx => by
    rcases (abs_eq hc.le).mp hx with rfl | rfl
    · simp [not_lt.mpr hc.le]
    · simp [hc]
  constructor
  · intro hv
    rcases mem_dTypeRoots_iff.mp hv with ⟨i, j, hij, b₁, b₂, rfl⟩
    refine ⟨i, j, hij.ne, ?_, ?_, fun k hki hkj => by simp [dTypeVec, hki, hkj]⟩
    · simp [dTypeVec, hij.ne, abs_mul, abs_of_pos hc]
    · simp [dTypeVec, hij.ne', abs_mul, abs_of_pos hc]
  · rintro ⟨i, j, hij, hvi, hvj, hzero⟩
    rcases lt_trichotomy i j with hlt | heq | hgt
    · refine mem_dTypeRoots_iff.mpr ⟨i, j, hlt, decide (v i < 0), decide (v j < 0), ?_⟩
      ext k
      by_cases hki : k = i <;> by_cases hkj : k = j
      · subst hki; exact absurd hkj hij
      · subst hki; simp [dTypeVec, hkj, hsign (v k) hvi]
      · subst hkj; simp [dTypeVec, hki, hsign (v k) hvj]
      · simp [dTypeVec, hki, hkj, hzero k hki hkj]
    · exact absurd heq hij
    · refine mem_dTypeRoots_iff.mpr ⟨j, i, hgt, decide (v j < 0), decide (v i < 0), ?_⟩
      ext k
      by_cases hkj : k = j <;> by_cases hki : k = i
      · subst hki; exact absurd hkj hij
      · subst hkj; simp [dTypeVec, hki, hsign (v k) hvj]
      · subst hki; simp [dTypeVec, hkj, hsign (v k) hvi]
      · simp [dTypeVec, hki, hkj, hzero k hki hkj]

/-- General coordinate-tuple evaluation over `dTypeRoots d c` for any positive even degree. -/
theorem sum_dTypeRoots_tuple {d k : ℕ} (hk : 1 ≤ k) (c : ℝ) (f : Fin (2 * k) → Fin d) :
    (∑ v ∈ dTypeRoots d c, ∏ t : Fin (2 * k), v (f t)) =
      if ∀ i : Fin d, Even ((Finset.univ.filter fun t => f t = i).card) then
        let S := Finset.univ.filter fun i : Fin d =>
          0 < (Finset.univ.filter fun t => f t = i).card
        if S.card = 1 then 4 * ((d : ℝ) - 1) * c ^ (2 * k)
        else if S.card = 2 then 4 * c ^ (2 * k)
        else 0
      else 0 := by
  change _ = if ∀ i : Fin d, Even (coordMult f i) then
      let S := Finset.univ.filter fun i : Fin d => 0 < coordMult f i
      if S.card = 1 then 4 * ((d : ℝ) - 1) * c ^ (2 * k)
      else if S.card = 2 then 4 * c ^ (2 * k) else 0 else 0
  by_cases hc : c = 0
  · subst hc
    have hlhs : (∑ v ∈ dTypeRoots d 0, ∏ t : Fin (2 * k), v (f t)) = 0 :=
      Finset.sum_eq_zero fun v hv => by
        rcases mem_dTypeRoots_iff.mp hv with ⟨i, j, _, _, _, rfl⟩
        exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) (by simp [dTypeVec])
    have h0pow : (0 : ℝ) ^ (2 * k) = 0 := zero_pow (by omega)
    rw [hlhs]
    split_ifs <;> simp [h0pow]
  · rw [sum_dTypeRoots hc]
    set S := Finset.univ.filter fun i : Fin d => 0 < coordMult f i
    have hS_ne : S.Nonempty := ⟨f ⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.card_pos.mpr ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩⟩
    have hterm : ∀ i j : Fin d,
        (if i < j then
          (∏ t : Fin (2 * k), (dTypeVec i j (-c) (-c)) (f t)) +
            (∏ t : Fin (2 * k), (dTypeVec i j (-c) c) (f t)) +
            (∏ t : Fin (2 * k), (dTypeVec i j c (-c)) (f t)) +
            (∏ t : Fin (2 * k), (dTypeVec i j c c) (f t)) else 0) =
        (if i < j ∧ S ⊆ {i, j} then (1 : ℝ) else 0) *
          (if ∀ r, Even (coordMult f r) then 4 * c ^ (2 * k) else 0) := fun i j => by
      by_cases hij : i < j
      · by_cases hsub : S ⊆ {i, j}
        · rw [ite_eq_left hij, ite_eq_left ⟨hij, hsub⟩, one_mul,
            dTypePair_sum_of_subset c f hij hsub]
        · have hzero : ∀ s₁ s₂ : ℝ, (∏ t : Fin (2 * k), (dTypeVec i j s₁ s₂) (f t)) = 0 :=
            fun s₁ s₂ => by
              obtain ⟨r, hrS, hr_not⟩ := Finset.not_subset.mp hsub
              obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp (Finset.mem_filter.mp hrS).right
              have hri : r ≠ i := fun h => hr_not (h ▸ Finset.mem_insert_self _ _)
              have hrj : r ≠ j :=
                fun h => hr_not (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
              exact Finset.prod_eq_zero (Finset.mem_univ t₀) (by
                simp [dTypeVec, (Finset.mem_filter.mp ht₀).right, hri, hrj])
          simp [hij, hsub, hzero]
      · simp [hij]
    simp_rw [hterm, ← Finset.sum_mul, count_lt_pairs_superset_real S hS_ne]
    split_ifs <;> ring

end DTypeTupleSums

section BlockSignShell

private def evenSubsets {d : ℕ} (B : Finset (Fin d)) : Finset (Finset (Fin d)) :=
  B.powerset.filter fun T => Even T.card

private noncomputable def signedBlockVec {d : ℕ} (α : ℝ) (B T : Finset (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i => if i ∈ B then (if i ∈ T then -α else α) else 0

private theorem sum_powerset_prod_sign {d : ℕ} {B A : Finset (Fin d)} (hAB : A ⊆ B) :
    (∑ T ∈ B.powerset, ∏ i ∈ A, (if i ∈ T then (-1 : ℝ) else 1)) =
      if A = ∅ then (2 : ℝ) ^ B.card else 0 := by
  by_cases hA : A = ∅
  · subst hA
    simp [Finset.card_powerset]
  · rw [ite_eq_right hA]
    obtain ⟨a, haA⟩ := Finset.ne_empty_iff_nonempty.mp hA
    refine Finset.sum_involution (fun T _ => T ∆ {a}) (fun T _ => ?_) (fun T _ _ h => ?_)
      (fun T hT => ?_) fun T _ => ?_
    · rw [← Finset.mul_prod_erase A _ haA, ← Finset.mul_prod_erase A _ haA]
      have hsame : (∏ i ∈ A.erase a, if i ∈ T ∆ {a} then (-1 : ℝ) else 1) =
          ∏ i ∈ A.erase a, if i ∈ T then (-1 : ℝ) else 1 :=
        Finset.prod_congr rfl fun i hi => by
          by_cases hiT : i ∈ T <;>
            simp [Finset.mem_symmDiff_singleton, hiT, (Finset.mem_erase.mp hi).left]
      have hflip : (if a ∈ T ∆ {a} then (-1 : ℝ) else 1) = -(if a ∈ T then (-1 : ℝ) else 1) := by
        by_cases haT : a ∈ T <;> simp [Finset.mem_symmDiff_singleton, haT]
      rw [hsame, hflip]; ring
    · have ha_mem : a ∈ T ∆ {a} ↔ a ∉ T := by simp [Finset.mem_symmDiff_singleton]
      rw [h] at ha_mem
      exact iff_not_self ha_mem
    · rw [Finset.mem_powerset, Finset.symmDiff_singleton_eq]
      have hTB := Finset.mem_powerset.mp hT
      split_ifs
      · exact (Finset.erase_subset _ _).trans hTB
      · exact Finset.insert_subset_iff.mpr ⟨hAB haA, hTB⟩
    · simp only [symmDiff_symmDiff_cancel_right]

private theorem evenSubsets_card {d : ℕ} {B : Finset (Fin d)} (hB : B.Nonempty) :
    (evenSubsets B).card = 2 ^ (B.card - 1) := by
  have hreal : ((evenSubsets B).card : ℝ) = (2 : ℝ) ^ (B.card - 1) := by
    have hind : ∀ T ∈ B.powerset,
        (if Even T.card then (1 : ℝ) else 0) =
          (1 + ∏ i ∈ B, (if i ∈ T then (-1 : ℝ) else 1)) / 2 := fun T hT => by
      have hprod : (∏ i ∈ B, (if i ∈ T then (-1 : ℝ) else 1)) = (-1 : ℝ) ^ T.card := by
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, one_pow, mul_one,
          Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hT)]
      rw [hprod]
      rcases Nat.even_or_odd T.card with hev | hod
      · rw [ite_eq_left hev, hev.neg_one_pow]; ring
      · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hod), hod.neg_one_pow]; ring
    rw [evenSubsets, Finset.card_filter, Nat.cast_sum]
    simp_rw [apply_ite (Nat.cast : ℕ → ℝ), Nat.cast_one, Nat.cast_zero]
    rw [Finset.sum_congr rfl hind]
    simp_rw [div_eq_mul_inv, add_mul, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [sum_powerset_prod_sign Finset.Subset.rfl, ite_eq_right hB.ne_empty, zero_mul, add_zero,
      Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, mul_one,
      ← Nat.sub_add_cancel (Finset.card_pos.mpr hB), pow_succ]
    push_cast; ring
  exact_mod_cast hreal

private theorem signedBlockVec_neg {d : ℕ} (α : ℝ) (B T : Finset (Fin d)) :
    -signedBlockVec α B T = signedBlockVec α B (B \ T) := by
  ext i
  simp only [PiLp.neg_apply, signedBlockVec]
  by_cases hiB : i ∈ B
  · by_cases hiT : i ∈ T <;> simp [hiB, hiT]
  · simp [hiB]

private theorem signedBlockVec_inj {d : ℕ} {α : ℝ} (hα : α ≠ 0)
    {B₁ T₁ B₂ T₂ : Finset (Fin d)} (hT₁ : T₁ ⊆ B₁) (hT₂ : T₂ ⊆ B₂)
    (heq : signedBlockVec α B₁ T₁ = signedBlockVec α B₂ T₂) : B₁ = B₂ ∧ T₁ = T₂ := by
  have hcoord : ∀ i : Fin d, (signedBlockVec α B₁ T₁) i = (signedBlockVec α B₂ T₂) i :=
    fun i => congr_arg (fun v : EuclideanSpace ℝ (Fin d) => v i) heq
  have hB : B₁ = B₂ := by
    ext i
    have hi := hcoord i
    simp only [signedBlockVec] at hi
    by_cases h1 : i ∈ B₁ <;> by_cases h2 : i ∈ B₂
    · exact ⟨fun _ => h2, fun _ => h1⟩
    · simp only [h1, h2, ↓reduceIte] at hi
      exfalso; split_ifs at hi <;> exact hα (by linarith)
    · simp only [h1, h2, ↓reduceIte] at hi
      exfalso; split_ifs at hi <;> exact hα (by linarith)
    · exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
  subst hB
  refine ⟨rfl, Finset.ext fun i => ?_⟩
  have hi := hcoord i
  simp only [signedBlockVec] at hi
  by_cases hiB : i ∈ B₁
  · simp only [hiB, ↓reduceIte] at hi
    by_cases h1 : i ∈ T₁ <;> by_cases h2 : i ∈ T₂
    · exact ⟨fun _ => h2, fun _ => h1⟩
    · simp only [h1, h2, ↓reduceIte] at hi; exact absurd (by linarith : α = 0) hα
    · simp only [h1, h2, ↓reduceIte] at hi; exact absurd (by linarith : α = 0) hα
    · exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
  · exact ⟨fun h => absurd (hT₁ h) hiB, fun h => absurd (hT₂ h) hiB⟩

private theorem sum_evenSubsets_prod_sign {d w : ℕ} (hw : 0 < w) {B O : Finset (Fin d)}
    (hB : B.card = w) (hOB : O ⊆ B) :
    (∑ T ∈ evenSubsets B, ∏ i ∈ O, (if i ∈ T then (-1 : ℝ) else 1)) =
      if O = ∅ ∨ O = B then (2 : ℝ) ^ (w - 1) else 0 := by
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hfilt : (∑ T ∈ evenSubsets B, ∏ i ∈ O, (if i ∈ T then (-1 : ℝ) else 1)) =
      (∑ T ∈ B.powerset, (1 / 2 : ℝ) * ∏ i ∈ O, (if i ∈ T then (-1 : ℝ) else 1)) +
        ∑ T ∈ B.powerset, (1 / 2 : ℝ) * ∏ i ∈ B \ O, (if i ∈ T then (-1 : ℝ) else 1) := by
    rw [evenSubsets, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hprod_B : (∏ i ∈ B, (if i ∈ T then (-1 : ℝ) else 1)) = (-1 : ℝ) ^ T.card := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, one_pow, mul_one,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hT)]
    have hprod_BO : (∏ i ∈ B, (if i ∈ T then (-1 : ℝ) else 1)) *
        (∏ i ∈ O, (if i ∈ T then (-1 : ℝ) else 1)) =
        ∏ i ∈ B \ O, (if i ∈ T then (-1 : ℝ) else 1) := by
      have hsq : (∏ i ∈ O, (if i ∈ T then (-1 : ℝ) else 1) *
          if i ∈ T then (-1 : ℝ) else 1) = 1 :=
        Finset.prod_eq_one fun i _ => by split_ifs <;> norm_num
      rw [← Finset.prod_sdiff hOB, mul_assoc, ← Finset.prod_mul_distrib, hsq, mul_one]
    rcases Nat.even_or_odd T.card with hev | hod
    · rw [ite_eq_left hev, ← hprod_BO, hprod_B, hev.neg_one_pow]; ring
    · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hod), ← hprod_BO, hprod_B, hod.neg_one_pow]; ring
  rw [hfilt, ← Finset.mul_sum, ← Finset.mul_sum, sum_powerset_prod_sign hOB,
    sum_powerset_prod_sign Finset.sdiff_subset, hB]
  simp only [show B \ O = ∅ ↔ O = B by
    rw [Finset.sdiff_eq_empty_iff_subset]
    exact ⟨Finset.Subset.antisymm hOB, fun h => h.symm.subset⟩]
  have hpow : (2 : ℝ)⁻¹ * (2 : ℝ) ^ w = (2 : ℝ) ^ (w - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hw, pow_succ]
    ring
  by_cases hO0 : O = ∅ <;> by_cases hOB' : O = B
  · exact absurd (hO0 ▸ hOB'.symm) hBne.ne_empty
  · simp [hO0, hBne.ne_empty.symm, hpow]
  · simp [hOB', hBne.ne_empty, hpow]
  · simp [hO0, hOB']

private theorem sum_signedBlockVec_evenSubsets {d w m : ℕ} (hw : 0 < w) (α : ℝ)
    {B : Finset (Fin d)} (hB : B.card = w) (f : Fin m → Fin d) :
    (∑ T ∈ evenSubsets B, ∏ t : Fin m, (signedBlockVec α B T) (f t)) =
      if (∀ t, f t ∈ B) ∧
          ((∀ i, Even (coordMult f i)) ∨ (Finset.univ.filter fun i => Odd (coordMult f i)) = B)
      then (2 : ℝ) ^ (w - 1) * α ^ m else 0 := by
  by_cases hfB : ∀ t, f t ∈ B
  · let O := Finset.univ.filter fun i : Fin d => Odd (coordMult f i)
    have hsum_prod : (∑ T ∈ evenSubsets B, ∏ t : Fin m, (signedBlockVec α B T) (f t)) =
        α ^ m * ∑ T ∈ evenSubsets B, ∏ i ∈ O, (if i ∈ T then (-1 : ℝ) else 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      have hterm : ∀ t : Fin m, (signedBlockVec α B T) (f t) =
          α * (if f t ∈ T then (-1 : ℝ) else 1) := fun t => by
        simp only [signedBlockVec, hfB t, ↓reduceIte]; split_ifs <;> ring
      rw [Finset.prod_congr rfl fun t _ => hterm t, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      exact congr_arg (α ^ m * ·) (prod_sign_comp_eq_prod_filter_odd f
        (fun i => if i ∈ T then (-1 : ℝ) else 1) fun i => by split_ifs <;> norm_num)
    have hOB : O ⊆ B := fun i hi => by
      obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hi).right
      obtain ⟨t, ht⟩ := Finset.card_pos.mp (by omega : 0 < coordMult f i)
      exact (Finset.mem_filter.mp ht).right ▸ hfB t
    have hO_iff : O = ∅ ↔ ∀ i, Even (coordMult f i) := by
      simp only [O, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies,
        Nat.not_odd_iff_even]
    rw [hsum_prod, sum_evenSubsets_prod_sign hw hB hOB]
    change _ = if (∀ t, f t ∈ B) ∧ ((∀ i, Even (coordMult f i)) ∨ O = B)
        then (2 : ℝ) ^ (w - 1) * α ^ m else 0
    by_cases hcond : O = ∅ ∨ O = B
    · have hc : (∀ t, f t ∈ B) ∧ ((∀ i, Even (coordMult f i)) ∨ O = B) :=
        ⟨hfB, hcond.imp hO_iff.mp id⟩
      rw [ite_eq_left hcond, ite_eq_left hc]; ring
    · have hnc : ¬ ((∀ t, f t ∈ B) ∧ ((∀ i, Even (coordMult f i)) ∨ O = B)) :=
        fun h => hcond (h.right.imp hO_iff.mpr id)
      rw [ite_eq_right hcond, ite_eq_right hnc, mul_zero]
  · rw [ite_eq_right fun h : (∀ t, f t ∈ B) ∧ _ => hfB h.left]
    obtain ⟨t₀, ht₀⟩ := not_forall.mp hfB
    exact Finset.sum_eq_zero fun T _ =>
      Finset.prod_eq_zero (Finset.mem_univ t₀) (by simp [signedBlockVec, ht₀])

/-- Even-cardinality `±α` block sign shell supported on a block family `ℬ`. -/
noncomputable def blockSignShell {d : ℕ} (ℬ : Finset (Finset (Fin d))) (α : ℝ) :
    Finset (EuclideanSpace ℝ (Fin d)) :=
  open Classical in ℬ.biUnion fun B => (evenSubsets B).image (signedBlockVec α B)

/-- Membership characterization for `blockSignShell ℬ α`. -/
theorem mem_blockSignShell_iff {d : ℕ} {ℬ : Finset (Finset (Fin d))} {α : ℝ}
    {v : EuclideanSpace ℝ (Fin d)} :
    v ∈ blockSignShell ℬ α ↔
      ∃ B ∈ ℬ, ∃ T ⊆ B, Even T.card ∧
        v = WithLp.toLp 2 fun i => if i ∈ B then (if i ∈ T then -α else α) else 0 := by
  classical
  simp only [blockSignShell, evenSubsets, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨B, hB, T, ⟨hTB, hevT⟩, rfl⟩
    exact ⟨B, hB, T, hTB, hevT, rfl⟩
  · rintro ⟨B, hB, T, hTB, hevT, rfl⟩
    exact ⟨B, hB, T, ⟨hTB, hevT⟩, rfl⟩

/-- Coordinate values of vectors in `blockSignShell ℬ α` belong to `{α, -α, 0}`. -/
theorem mem_blockSignShell_apply {d : ℕ} {ℬ : Finset (Finset (Fin d))} {α : ℝ}
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ blockSignShell ℬ α) (i : Fin d) :
    v i = α ∨ v i = -α ∨ v i = 0 := by
  rcases mem_blockSignShell_iff.mp hv with ⟨B, _, T, _, _, rfl⟩
  by_cases hiB : i ∈ B <;> by_cases hiT : i ∈ T <;> simp [hiB, hiT]

/-- Cardinality of `blockSignShell ℬ α` for `α ≠ 0` when every block has positive size `w`. -/
theorem blockSignShell_card {d w : ℕ} (hw : 0 < w) {ℬ : Finset (Finset (Fin d))} {α : ℝ}
    (hα : α ≠ 0) (hcard : ∀ B ∈ ℬ, B.card = w) :
    (blockSignShell ℬ α).card = 2 ^ (w - 1) * ℬ.card := by
  classical
  rw [blockSignShell, Finset.card_biUnion]
  · have hterm : ∀ B ∈ ℬ, ((evenSubsets B).image (signedBlockVec α B)).card = 2 ^ (w - 1) :=
      fun B hB => by
        rw [Finset.card_image_of_injOn]
        · rw [evenSubsets_card (Finset.card_pos.mp (by rw [hcard B hB]; exact hw)), hcard B hB]
        · intro T₁ hT₁ T₂ hT₂ heq
          exact (signedBlockVec_inj hα (Finset.mem_powerset.mp (Finset.mem_filter.mp hT₁).left)
            (Finset.mem_powerset.mp (Finset.mem_filter.mp hT₂).left) heq).right
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  · intro B₁ _ B₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro v hv₁ hv₂
    rcases Finset.mem_image.mp hv₁ with ⟨T₁, hT₁, rfl⟩
    rcases Finset.mem_image.mp hv₂ with ⟨T₂, hT₂, heq⟩
    exact hne (signedBlockVec_inj hα (Finset.mem_powerset.mp (Finset.mem_filter.mp hT₁).left)
      (Finset.mem_powerset.mp (Finset.mem_filter.mp hT₂).left) heq.symm).left

/-- Every vector in `blockSignShell ℬ α` has norm `√w * |α|` when all blocks have size `w`. -/
theorem mem_blockSignShell_norm {d : ℕ} (w : ℕ) {ℬ : Finset (Finset (Fin d))} {α : ℝ}
    (hcard : ∀ B ∈ ℬ, B.card = w) {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ blockSignShell ℬ α) :
    ‖v‖ = Real.sqrt w * |α| := by
  rcases mem_blockSignShell_iff.mp hv with ⟨B, hB, T, _, _, rfl⟩
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg α)),
    EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg w), sq_abs]
  have hterm : ∀ i : Fin d,
      (if i ∈ B then (if i ∈ T then -α else α) else 0) ^ 2 = if i ∈ B then α ^ 2 else 0 :=
    fun i => by by_cases hiB : i ∈ B <;> by_cases hiT : i ∈ T <;> simp [hiB, hiT]
  simp only [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
    hcard B hB]

/-- Negating a vector in `blockSignShell ℬ α` preserves membership when all blocks have even
cardinality. -/
theorem blockSignShell_neg_mem {d : ℕ} {ℬ : Finset (Finset (Fin d))} {α : ℝ}
    (heven : ∀ B ∈ ℬ, Even B.card) {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ blockSignShell ℬ α) :
    -v ∈ blockSignShell ℬ α := by
  rcases mem_blockSignShell_iff.mp hv with ⟨B, hB, T, hTB, hevT, rfl⟩
  change -signedBlockVec α B T ∈ blockSignShell ℬ α
  rw [signedBlockVec_neg]
  refine mem_blockSignShell_iff.mpr ⟨B, hB, B \ T, Finset.sdiff_subset, ?_, rfl⟩
  rw [Finset.card_sdiff_of_subset hTB]
  obtain ⟨r, hr⟩ := heven B hB
  obtain ⟨k, hk⟩ := hevT
  exact ⟨r - k, by omega⟩

/-- `dTypeRoots d c` is disjoint from `blockSignShell ℬ α` whenever `c ≠ 0` and `|α| ≠ |c|`. -/
theorem disjoint_dTypeRoots_blockSignShell {d : ℕ} (ℬ : Finset (Finset (Fin d))) {c α : ℝ}
    (hc : c ≠ 0) (hne : |α| ≠ |c|) : Disjoint (dTypeRoots d c) (blockSignShell ℬ α) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  rcases mem_dTypeRoots_iff.mp hv₁ with ⟨i, j, hij, b₁, b₂, rfl⟩
  have hi_abs : |(dTypeVec i j (signVal b₁ * c) (signVal b₂ * c)) i| = |c| := by
    simp [dTypeVec, hij.ne, abs_mul]
  rcases mem_blockSignShell_apply hv₂ i with hi | hi | hi
  · rw [hi] at hi_abs; exact hne hi_abs
  · rw [hi, abs_neg] at hi_abs; exact hne hi_abs
  · rw [hi, abs_zero] at hi_abs; exact hc (abs_eq_zero.mp hi_abs.symm)

/-- Coordinate-tuple product sum over `blockSignShell ℬ α` when every block has positive size `w`.
-/
theorem sum_blockSignShell_tuple {d w m : ℕ} (hw : 0 < w) (ℬ : Finset (Finset (Fin d)))
    (α : ℝ) (hα : α ≠ 0) (hcard : ∀ B ∈ ℬ, B.card = w) (f : Fin m → Fin d) :
    (∑ v ∈ blockSignShell ℬ α, ∏ t : Fin m, v (f t)) =
      if ∀ i : Fin d, Even (Finset.univ.filter fun t => f t = i).card then
        let S := Finset.univ.filter fun i : Fin d =>
          0 < (Finset.univ.filter fun t => f t = i).card
        (2 : ℝ) ^ (w - 1) * α ^ m * ((ℬ.filter fun B => S ⊆ B).card : ℝ)
      else
        let O := Finset.univ.filter fun i : Fin d =>
          Odd (Finset.univ.filter fun t => f t = i).card
        if O ∈ ℬ ∧ ∀ t, f t ∈ O then (2 : ℝ) ^ (w - 1) * α ^ m else 0 := by
  classical
  have hmem : ∀ {B T : Finset (Fin d)}, T ∈ evenSubsets B → T ⊆ B := fun hT =>
    Finset.mem_powerset.mp (Finset.mem_filter.mp hT).left
  have hsplit : (∑ v ∈ blockSignShell ℬ α, ∏ t : Fin m, v (f t)) =
      ∑ B ∈ ℬ, ∑ T ∈ evenSubsets B, ∏ t : Fin m, (signedBlockVec α B T) (f t) := by
    rw [blockSignShell, Finset.sum_biUnion]
    · exact Finset.sum_congr rfl fun B _ => Finset.sum_image fun _ h₁ _ h₂ heq =>
        (signedBlockVec_inj hα (hmem h₁) (hmem h₂) heq).right
    · intro B₁ _ B₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro v hv₁ hv₂
      rcases Finset.mem_image.mp hv₁ with ⟨T₁, hT₁, rfl⟩
      rcases Finset.mem_image.mp hv₂ with ⟨T₂, hT₂, heq⟩
      exact hne (signedBlockVec_inj hα (hmem hT₁) (hmem hT₂) heq.symm).left
  rw [hsplit, Finset.sum_congr rfl fun B hB => sum_signedBlockVec_evenSubsets hw α (hcard B hB) f]
  change _ = if ∀ i : Fin d, Even (coordMult f i) then _ else _
  by_cases hev : ∀ i : Fin d, Even (coordMult f i)
  · rw [ite_eq_left hev]
    set S := Finset.univ.filter fun i : Fin d => 0 < coordMult f i
    have hiff : ∀ B : Finset (Fin d), (∀ t, f t ∈ B) ↔ S ⊆ B := fun B =>
      ⟨fun hf i hi => by
        obtain ⟨t, ht⟩ := Finset.card_pos.mp (Finset.mem_filter.mp hi).right
        exact (Finset.mem_filter.mp ht).right ▸ hf t,
       fun hsub t => hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩)⟩
    rw [Finset.sum_congr rfl (g := fun B => if S ⊆ B then (2 : ℝ) ^ (w - 1) * α ^ m else 0)
        (fun B _ => by simp only [hiff B, eq_true hev, true_or, and_true]),
      Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero]
    change ((ℬ.filter fun B => S ⊆ B).card : ℝ) * ((2 : ℝ) ^ (w - 1) * α ^ m) =
      (2 : ℝ) ^ (w - 1) * α ^ m * ((ℬ.filter fun B => S ⊆ B).card : ℝ)
    ring
  · rw [ite_eq_right hev]
    set O := Finset.univ.filter fun i : Fin d => Odd (coordMult f i)
    have hOeq : ∀ B ∈ ℬ,
        (if (∀ t, f t ∈ B) ∧ ((∀ i, Even (coordMult f i)) ∨ O = B)
          then (2 : ℝ) ^ (w - 1) * α ^ m else 0) =
          if B = O ∧ ∀ t, f t ∈ O then (2 : ℝ) ^ (w - 1) * α ^ m else 0 := fun B _ => by
      by_cases hBO : B = O
      · subst hBO; simp
      · simp [hev, hBO, eq_comm]
    rw [Finset.sum_congr rfl hOeq]
    change (∑ B ∈ ℬ, if B = O ∧ ∀ t, f t ∈ O then (2 : ℝ) ^ (w - 1) * α ^ m else 0) =
      if O ∈ ℬ ∧ ∀ t, f t ∈ O then (2 : ℝ) ^ (w - 1) * α ^ m else 0
    by_cases hO : O ∈ ℬ ∧ ∀ t, f t ∈ O
    · have hOr : O = O ∧ ∀ t, f t ∈ O := ⟨rfl, hO.right⟩
      rw [ite_eq_left hO, Finset.sum_eq_single O (fun _ _ hBO => ite_eq_right fun h => hBO h.left)
        fun hno => absurd hO.left hno, ite_eq_left hOr]
    · rw [ite_eq_right hO]
      exact Finset.sum_eq_zero fun B hB => ite_eq_right fun ⟨heq, hf⟩ => hO ⟨heq ▸ hB, hf⟩

end BlockSignShell

end Cslib.ForMathlib.SphericalDesign
