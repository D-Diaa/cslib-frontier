/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Lattice.ExtremalSphericalDesigns
public import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.Basic
public import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.BinaryGolay
public import CslibFrontier.Foundations.Geometry.Euclidean.SphericalDesign
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Extremal spherical `11`-design of the Leech lattice `Λ_{24}`

This file constructs the `759`-block Steiner system `S(5, 8, 24)` from weight-`8` codewords of
the extended binary Golay code `extBinaryGolay24` and proves Venkov's extremal spherical
`11`-design theorem ([DelsarteGoethalsSeidel1977], [Venkov2001]) for the `196560` minimal vectors
of the Leech lattice `Λ_{24}` (`t^* = 12`).

## Main results

* `Cslib.ForMathlib.ZLattice.golayOctads`: `759`-block Steiner system `S(5, 8, 24)`
  (`Cslib.ForMathlib.ZLattice.isSteinerSystem_golayOctads`), its intersection numbers
  (`Cslib.ForMathlib.ZLattice.card_golayOctads_superset_eval`), and the self-dual binary
  character sum (`Cslib.ForMathlib.ZLattice.sum_golay_prod_rademacherSign`).
* `Cslib.ForMathlib.ZLattice.leechMinShell`: minimal `196560`-vector norm-`√32` shell of `Λ_{24}`
  in `ℝ^24`, proving `Cslib.ForMathlib.ZLattice.leechMinShell_card`,
  `Cslib.ForMathlib.ZLattice.isSphericalDesign_leechMinShell` (`11`-design), and
  `Cslib.ForMathlib.ZLattice.not_isSphericalDesign_leechMinShell_twelve` (`t^* = 12`).

## References

* P. Delsarte, J. M. Goethals, and J. J. Seidel, *Spherical codes and designs*, Geom. Dedicata 6
  (1977), no. 3, 363–388 (`DelsarteGoethalsSeidel1977`).
* B. Venkov, *Réseaux et designs sphériques*, in *Réseaux euclidiens, designs sphériques et
  formes modulaires*, Monogr. L'Enseign. Math. 37, Geneva, 2001, pp. 10–86 (`Venkov2001`).
-/

public section

namespace Cslib.ForMathlib.ZLattice

open Cslib.Code.TietavainenGolay Cslib.ForMathlib.SphericalDesign
open scoped BigOperators

section SteinerGolay

private theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The `4096`-element extended binary Golay code `[24, 12, 8]_2` as a `Finset`. -/
@[expose, irreducible] noncomputable def golayCodewords : Finset (Fin 24 → ZMod 2) :=
  open Classical in Finset.univ.filter (· ∈ extBinaryGolay24)

theorem mem_golayCodewords {c : Fin 24 → ZMod 2} :
    c ∈ golayCodewords ↔ c ∈ extBinaryGolay24 := by
  classical
  simp only [golayCodewords, Finset.mem_filter, Finset.mem_univ, true_and]

theorem golayCodewords_card : golayCodewords.card = 4096 := by
  classical
  unfold golayCodewords
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases extBinaryGolay24_properties with ⟨hdim, _⟩
  have hcard := @card_finset_of_submodule (ZMod 2) _ _ 24 extBinaryGolay24 _
  rw [hdim, ZMod.card] at hcard
  have hconv : (open Classical in Finset.univ.filter (· ∈ extBinaryGolay24)).card =
      (Finset.univ.filter fun c : Fin 24 → ZMod 2 => c ∈ extBinaryGolay24).card := by
    congr 1
  rw [hconv, hcard]
  norm_num

theorem allOnes_mem_golayCodewords : (fun _ : Fin 24 => (1 : ZMod 2)) ∈ golayCodewords := by
  classical
  rcases extBinaryGolay24_properties with ⟨_, _, _, _, _, _, _, hA24⟩
  have hpos : 0 < (Finset.univ.filter fun c : Fin 24 → ZMod 2 =>
      c ∈ extBinaryGolay24 ∧ codeWordWeight c = 24).card := by omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
  rcases Finset.mem_filter.mp hc with ⟨_, hcG, hwt⟩
  have hall : ∀ i : Fin 24, c i ≠ 0 := by
    have hsub : (Finset.univ.filter fun i : Fin 24 => c i ≠ 0) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa only [codeWordWeight, Finset.card_univ,
        Fintype.card_fin] using hwt)
    intro i
    have hi : i ∈ Finset.univ.filter fun i : Fin 24 => c i ≠ 0 := hsub.symm ▸ Finset.mem_univ i
    exact (Finset.mem_filter.mp hi).right
  have heq : c = fun _ : Fin 24 => (1 : ZMod 2) := funext fun i => by
    rcases zmod2_cases (c i) with h | h
    · exact absurd h (hall i)
    · exact h
  exact mem_golayCodewords.mpr (heq ▸ hcG)

private def wordSupp {n : ℕ} (c : Fin n → ZMod 2) : Finset (Fin n) :=
  Finset.univ.filter fun i => c i ≠ 0

private theorem wordSupp_inj {n : ℕ} : Function.Injective (wordSupp (n := n)) := by
  intro c₁ c₂ heq
  funext i
  have hiff : c₁ i ≠ 0 ↔ c₂ i ≠ 0 := by
    have h := Finset.ext_iff.mp heq i
    simpa only [wordSupp, Finset.mem_filter, Finset.mem_univ, true_and] using h
  rcases zmod2_cases (c₁ i) with h1 | h1 <;>
    rcases zmod2_cases (c₂ i) with h2 | h2
  · rw [h1, h2]
  · exfalso; exact absurd (hiff.mpr (by rw [h2]; decide)) (by rw [h1]; decide)
  · exfalso; exact absurd (hiff.mp (by rw [h1]; decide)) (by rw [h2]; decide)
  · rw [h1, h2]

/-- The `759` octads (weight-`8` supports) of the extended binary Golay code `extBinaryGolay24`. -/
@[expose, irreducible] noncomputable def golayOctads : Finset (Finset (Fin 24)) :=
  open Classical in
  (golayCodewords.filter fun c => codeWordWeight c = 8).image
    (fun c => Finset.univ.filter fun i => c i ≠ 0)

theorem mem_golayOctads_iff {B : Finset (Fin 24)} :
    B ∈ golayOctads ↔
      ∃ c ∈ extBinaryGolay24, codeWordWeight c = 8 ∧
        (Finset.univ.filter fun i => c i ≠ 0) = B := by
  classical
  simp only [golayOctads, Finset.mem_image, Finset.mem_filter, mem_golayCodewords]
  constructor
  · rintro ⟨c, ⟨hc, hwt⟩, rfl⟩; exact ⟨c, hc, hwt, rfl⟩
  · rintro ⟨c, hc, hwt, rfl⟩; exact ⟨c, ⟨hc, hwt⟩, rfl⟩

theorem golayOctads_card : golayOctads.card = 759 := by
  classical
  unfold golayOctads
  rcases extBinaryGolay24_properties with ⟨_, _, _, _, hA8, _⟩
  change (Finset.image wordSupp (golayCodewords.filter fun c => codeWordWeight c = 8)).card = 759
  rw [Finset.card_image_of_injOn wordSupp_inj.injOn]
  have hconv : (golayCodewords.filter fun c => codeWordWeight c = 8).card =
      (Finset.univ.filter fun c : Fin 24 → ZMod 2 =>
        c ∈ extBinaryGolay24 ∧ codeWordWeight c = 8).card := by
    congr 1; ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_golayCodewords]
  rw [hconv, hA8]

theorem card_mem_golayOctads {B : Finset (Fin 24)} (hB : B ∈ golayOctads) : B.card = 8 := by
  rcases mem_golayOctads_iff.mp hB with ⟨c, _, hwt, rfl⟩
  exact hwt

private theorem golayOctads_disjoint_five {B₁ B₂ : Finset (Fin 24)}
    (h1 : B₁ ∈ golayOctads) (h2 : B₂ ∈ golayOctads) (hne : B₁ ≠ B₂) :
    Disjoint (B₁.powersetCard 5) (B₂.powersetCard 5) := by
  classical
  rw [Finset.disjoint_left]
  intro T hT1 hT2
  rcases Finset.mem_powersetCard.mp hT1 with ⟨hTB1, hTcard⟩
  have hTB2 : T ⊆ B₂ := (Finset.mem_powersetCard.mp hT2).left
  rcases mem_golayOctads_iff.mp h1 with ⟨c₁, hc1G, hwt1, rfl⟩
  rcases mem_golayOctads_iff.mp h2 with ⟨c₂, hc2G, hwt2, rfl⟩
  have hcne : c₁ ≠ c₂ := fun h => hne (congrArg (fun c => Finset.univ.filter fun i => c i ≠ 0) h)
  have hsum_ne : c₁ + c₂ ≠ 0 := fun h => by
    apply hcne
    funext i
    have hi : c₁ i + c₂ i = 0 := congr_fun h i
    rcases zmod2_cases (c₁ i) with ha | ha <;>
      rcases zmod2_cases (c₂ i) with hb | hb <;>
      simp only [ha, hb] at hi ⊢ <;> exact absurd hi (by decide)
  rcases extBinaryGolay24_properties with ⟨_, _, _, hmin8, _⟩
  have hwt_sum : 8 ≤ codeWordWeight (c₁ + c₂) :=
    hmin8 (c₁ + c₂) (extBinaryGolay24.add_mem hc1G hc2G) hsum_ne
  have hadd := codeWordWeight_add_zmod2 c₁ c₂
  have h5 : 5 ≤ (Finset.univ.filter fun i : Fin 24 => c₁ i ≠ 0 ∧ c₂ i ≠ 0).card := by
    rw [← hTcard]
    refine Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · exact (Finset.mem_filter.mp (hTB1 hi)).right
    · exact (Finset.mem_filter.mp (hTB2 hi)).right
  omega

/-- The `759` octads of `extBinaryGolay24` form the Steiner system `S(5, 8, 24)`. -/
theorem isSteinerSystem_golayOctads : IsSteinerSystem 5 8 24 golayOctads := by
  refine ⟨fun B hB => card_mem_golayOctads hB, fun T hT => ?_⟩
  let U : Finset (Finset (Fin 24)) := golayOctads.biUnion fun B => B.powersetCard 5
  have hU_sub : U ⊆ (Finset.univ : Finset (Fin 24)).powersetCard 5 := by
    intro S hS
    rcases Finset.mem_biUnion.mp hS with ⟨B, _, hSB⟩
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hSB).right⟩
  have hU_card : U.card = ((Finset.univ : Finset (Fin 24)).powersetCard 5).card := by
    rw [Finset.card_biUnion (fun B₁ h1 B₂ h2 hne => golayOctads_disjoint_five h1 h2 hne)]
    have hterm : ∀ B ∈ golayOctads, (B.powersetCard 5).card = Nat.choose 8 5 := fun B hB => by
      rw [Finset.card_powersetCard, card_mem_golayOctads hB]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, golayOctads_card,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    decide
  have hU_eq : U = (Finset.univ : Finset (Fin 24)).powersetCard 5 :=
    Finset.eq_of_subset_of_card_le hU_sub hU_card.ge
  have hTU : T ∈ U := hU_eq ▸ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT⟩
  rcases Finset.mem_biUnion.mp hTU with ⟨B, hB, hTB⟩
  refine ⟨B, ⟨hB, (Finset.mem_powersetCard.mp hTB).left⟩, fun B' ⟨hB', hTB'⟩ => ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (golayOctads_disjoint_five hB' hB hne)
    (Finset.mem_powersetCard.mpr ⟨hTB', hT⟩) hTB

/-- Steiner intersection formula `(golayOctads.filter (T ⊆ ·)).card * C(8 - |T|, 5 - |T|) =
C(24 - |T|, 5 - |T|)` for every subset `T` of size `|T| ≤ 5`. -/
theorem card_golayOctads_superset (T : Finset (Fin 24)) (hT : T.card ≤ 5) :
    (golayOctads.filter fun B => T ⊆ B).card * (8 - T.card).choose (5 - T.card) =
      (24 - T.card).choose (5 - T.card) := by
  let Srem := (Finset.univ \ T).powersetCard (5 - T.card)
  let U := (golayOctads.filter fun B => T ⊆ B).biUnion fun B => (B \ T).powersetCard (5 - T.card)
  have hdisj : ∀ B₁ ∈ golayOctads.filter fun B => T ⊆ B,
      ∀ B₂ ∈ golayOctads.filter fun B => T ⊆ B,
        B₁ ≠ B₂ → Disjoint ((B₁ \ T).powersetCard (5 - T.card))
          ((B₂ \ T).powersetCard (5 - T.card)) := by
    intro B₁ h1 B₂ h2 hne
    rw [Finset.disjoint_left]
    intro X hX1 hX2
    rcases Finset.mem_filter.mp h1 with ⟨hB1, hTB1⟩
    rcases Finset.mem_filter.mp h2 with ⟨hB2, hTB2⟩
    rcases Finset.mem_powersetCard.mp hX1 with ⟨hXB1, hXcard⟩
    have hXB2 : X ⊆ B₂ \ T := (Finset.mem_powersetCard.mp hX2).left
    have hdisjTX : Disjoint T X := Finset.disjoint_left.mpr fun a haT haX =>
      (Finset.mem_sdiff.mp (hXB1 haX)).right haT
    have hTX5 : (T ∪ X).card = 5 := by
      rw [Finset.card_union_of_disjoint hdisjTX, hXcard]; omega
    exact Finset.disjoint_left.mp (golayOctads_disjoint_five hB1 hB2 hne)
      (Finset.mem_powersetCard.mpr ⟨Finset.union_subset hTB1
        (hXB1.trans Finset.sdiff_subset), hTX5⟩)
      (Finset.mem_powersetCard.mpr ⟨Finset.union_subset hTB2
        (hXB2.trans Finset.sdiff_subset), hTX5⟩)
  have heq : U = Srem := by
    ext X
    simp only [U, Srem, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨B, ⟨_, _⟩, hXBT, hXc⟩
      exact ⟨fun a ha => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        (Finset.mem_sdiff.mp (hXBT ha)).right⟩, hXc⟩
    · rintro ⟨hXuniv, hXc⟩
      have hdisjTX : Disjoint T X := Finset.disjoint_left.mpr fun a haT haX =>
        (Finset.mem_sdiff.mp (hXuniv haX)).right haT
      have hTX5 : (T ∪ X).card = 5 := by
        rw [Finset.card_union_of_disjoint hdisjTX, hXc]; omega
      obtain ⟨B, ⟨hB, hTB⟩, _⟩ := isSteinerSystem_golayOctads.right (T ∪ X) hTX5
      refine ⟨B, ⟨hB, Finset.subset_union_left.trans hTB⟩, fun a ha => ?_, hXc⟩
      exact Finset.mem_sdiff.mpr ⟨hTB (Finset.mem_union_right _ ha),
        (Finset.mem_sdiff.mp (hXuniv ha)).right⟩
  have hU_card : U.card = (golayOctads.filter fun B => T ⊆ B).card *
      (8 - T.card).choose (5 - T.card) := by
    rw [Finset.card_biUnion hdisj]
    have hterm : ∀ B ∈ golayOctads.filter fun B => T ⊆ B,
        ((B \ T).powersetCard (5 - T.card)).card = (8 - T.card).choose (5 - T.card) :=
      fun B hB => by
        rcases Finset.mem_filter.mp hB with ⟨hBg, hTB⟩
        rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hTB, card_mem_golayOctads hBg]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  rw [← hU_card, heq]
  simp only [Srem, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ T),
    Finset.card_univ, Fintype.card_fin]

/-- Evaluated intersection counts `{B ∈ golayOctads | T ⊆ B}.card` for `|T| ≤ 5`. -/
theorem card_golayOctads_superset_eval (T : Finset (Fin 24)) (hT : T.card ≤ 5) :
    (golayOctads.filter fun B => T ⊆ B).card =
      if T.card = 0 then 759 else if T.card = 1 then 253 else if T.card = 2 then 77
      else if T.card = 3 then 21 else if T.card = 4 then 5 else 1 := by
  have h := card_golayOctads_superset T hT
  have hch : Nat.choose 8 5 = 56 ∧ Nat.choose 24 5 = 42504 ∧
      Nat.choose 7 4 = 35 ∧ Nat.choose 23 4 = 8855 ∧
      Nat.choose 6 3 = 20 ∧ Nat.choose 22 3 = 1540 ∧
      Nat.choose 5 2 = 10 ∧ Nat.choose 21 2 = 210 := by decide
  rcases hch with ⟨h85, h245, h74, h234, h63, h223, h52, h212⟩
  interval_cases hTc : T.card <;> norm_num at h ⊢ <;>
    first
    | omega
    | (rw [h85, h245] at h; omega)
    | (rw [h74, h234] at h; omega)
    | (rw [h63, h223] at h; omega)
    | (rw [h52, h212] at h; omega)

private theorem rademacherSign_zmod2 (x : ZMod 2) :
    rademacherSign (decide (x ≠ 0)) = if x = 0 then (1 : ℝ) else (-1 : ℝ) := by
  rcases zmod2_cases x with rfl | rfl
  · simp only [ne_eq, not_true_eq_false, decide_false, rademacherSign_false, ↓reduceIte]
  · have h10 : (1 : ZMod 2) ≠ 0 := by decide
    rw [decide_eq_true h10, rademacherSign_true, ite_eq_right h10]

private theorem prod_rademacherSign_eq_paritySum (S : Finset (Fin 24)) (c : Fin 24 → ZMod 2) :
    (∏ j ∈ S, rademacherSign (decide (c j ≠ 0))) =
      if ∑ j ∈ S, c j = 0 then (1 : ℝ) else (-1 : ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty, ↓reduceIte]
  | @insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, rademacherSign_zmod2]
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases zmod2_cases (c a) with hca | hca <;>
        rcases zmod2_cases (∑ j ∈ S, c j) with hs | hs <;>
        simp only [hca, hs, add_zero, zero_add, h10, h11, ↓reduceIte] <;> norm_num

private theorem prod_rademacherSign_add (S : Finset (Fin 24)) (c₁ c₂ : Fin 24 → ZMod 2) :
    (∏ j ∈ S, rademacherSign (decide ((c₁ + c₂) j ≠ 0))) =
      (∏ j ∈ S, rademacherSign (decide (c₁ j ≠ 0))) *
        (∏ j ∈ S, rademacherSign (decide (c₂ j ≠ 0))) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [rademacherSign_zmod2, rademacherSign_zmod2, rademacherSign_zmod2]
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases (c₁ j) with h1 | h1 <;>
    rcases zmod2_cases (c₂ j) with h2 | h2 <;>
    simp only [Pi.add_apply, h1, h2, add_zero, zero_add, h10, h11, ↓reduceIte] <;> norm_num

/-- A nonempty coordinate subset of size `≤ 11` that is not an octad cannot support a Golay
codeword. -/
theorem golay_indicator_not_mem {S : Finset (Fin 24)} (hS : S.card ≤ 11) (hSne : S.Nonempty)
    (hNot : S ∉ golayOctads) :
    (fun i : Fin 24 => if i ∈ S then (1 : ZMod 2) else 0) ∉ extBinaryGolay24 := by
  classical
  intro hwG
  let w : Fin 24 → ZMod 2 := fun i => if i ∈ S then 1 else 0
  rcases extBinaryGolay24_properties with ⟨_, _, hwt4, hmin8, _⟩
  have hw_ne : w ≠ 0 := fun h => by
    obtain ⟨a, haS⟩ := hSne
    have := congr_fun h a
    simp only [w, haS, ↓reduceIte, Pi.zero_apply] at this
    exact absurd this (by decide)
  have hwt_w : codeWordWeight w = S.card := by
    unfold codeWordWeight
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, w]
    by_cases hi : i ∈ S <;> simp only [hi, ↓reduceIte, ne_eq, one_ne_zero,
      not_false_eq_true, not_true_eq_false]
  have h4 := hwt4 w hwG
  have h8 := hmin8 w hwG hw_ne
  have hS8 : S.card = 8 := by omega
  have hsupp : (Finset.univ.filter fun i => w i ≠ 0) = S := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, w]
    by_cases hi : i ∈ S <;> simp only [hi, ↓reduceIte, ne_eq, one_ne_zero,
      not_false_eq_true, not_true_eq_false]
  exact hNot (mem_golayOctads_iff.mpr ⟨w, hwG, hwt_w ▸ hS8, hsupp⟩)

/-- Binary Golay character sum over `golayCodewords` for any subset `S` with `|S| ≤ 11`. -/
theorem sum_golay_prod_rademacherSign {S : Finset (Fin 24)} (hS : S.card ≤ 11) :
    (∑ c ∈ golayCodewords, ∏ j ∈ S, rademacherSign (decide (c j ≠ 0))) =
      if S = ∅ ∨ S ∈ golayOctads then (4096 : ℝ) else 0 := by
  classical
  let w : Fin 24 → ZMod 2 := fun i => if i ∈ S then 1 else 0
  have hdot : ∀ c : Fin 24 → ZMod 2, dotProduct c w = ∑ j ∈ S, c j := fun c => by
    simp only [dotProduct, w, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
  by_cases hSO : S = ∅ ∨ S ∈ golayOctads
  · rw [ite_eq_left hSO]
    have hconst : ∀ c ∈ golayCodewords, (∏ j ∈ S, rademacherSign (decide (c j ≠ 0))) = 1 :=
      fun c hc => by
        rw [prod_rademacherSign_eq_paritySum]
        rcases hSO with rfl | hOct
        · simp only [Finset.sum_empty, ↓reduceIte]
        · rcases mem_golayOctads_iff.mp hOct with ⟨w₀, hw₀G, _, hw₀S⟩
          have hw₀_eq : w₀ = w := funext fun i => by
            have hi : i ∈ S ↔ w₀ i ≠ 0 := by
              rw [← hw₀S]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases zmod2_cases (w₀ i) with h | h <;> by_cases his : i ∈ S
            · exact absurd (hi.mp his) (by rw [h]; decide)
            · simp only [w, his, ↓reduceIte, h]
            · simp only [w, his, ↓reduceIte, h]
            · exact absurd (hi.mpr (by rw [h]; decide)) his
          rcases extBinaryGolay24_properties with ⟨_, hdual, _⟩
          have hd0 := (hdual w).mpr (hw₀_eq ▸ hw₀G) c (mem_golayCodewords.mp hc)
          rw [← hdot c, hd0]
          exact ite_eq_left rfl
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one, golayCodewords_card]
    norm_num
  · rw [ite_eq_right hSO]
    have hSne : S.Nonempty := Finset.ne_empty_iff_nonempty.mp fun h => hSO (Or.inl h)
    have hw_not := golay_indicator_not_mem hS hSne fun h => hSO (Or.inr h)
    rcases extBinaryGolay24_properties with ⟨_, hdual, _⟩
    obtain ⟨c₀, hc₀⟩ := not_forall.mp fun h => hw_not ((hdual w).mp h)
    rcases not_imp.mp hc₀ with ⟨hc₀G, hc₀_ne⟩
    have hc₀_val : (∏ j ∈ S, rademacherSign (decide (c₀ j ≠ 0))) = (-1 : ℝ) := by
      rw [prod_rademacherSign_eq_paritySum, ← hdot c₀, ite_eq_right hc₀_ne]
    have hshift : (∑ c ∈ golayCodewords, ∏ j ∈ S, rademacherSign (decide (c j ≠ 0))) =
        -(∑ c ∈ golayCodewords, ∏ j ∈ S, rademacherSign (decide (c j ≠ 0))) := by
      conv_lhs =>
        rw [← Finset.sum_bijective (fun c => c₀ + c)
          ⟨fun _ _ h => add_left_cancel h, fun c => ⟨c₀ + c, funext fun i => by
            simp only [Pi.add_apply]; rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]⟩⟩
          (fun c => ⟨fun hc => mem_golayCodewords.mpr
              (extBinaryGolay24.add_mem hc₀G (mem_golayCodewords.mp hc)),
            fun hc => by
              have hc' := extBinaryGolay24.add_mem hc₀G (mem_golayCodewords.mp hc)
              have hcc : c₀ + (c₀ + c) = c := funext fun i => by
                simp only [Pi.add_apply]; rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
              exact mem_golayCodewords.mpr (hcc ▸ hc')⟩)
          (fun _ _ => rfl)]
      simp_rw [prod_rademacherSign_add, hc₀_val, neg_one_mul, Finset.sum_neg_distrib]
    linarith

end SteinerGolay

section LeechLattice

private def coordMult24 {m : ℕ} (f : Fin m → Fin 24) (i : Fin 24) : ℕ :=
  (Finset.univ.filter fun t => f t = i).card

/-- Type-III Leech minimal vector associated with Golay codeword `c` and special coordinate
`i₀`, having entry `± 3` at `i₀` and `± 1` elsewhere. -/
@[expose] noncomputable def leechType3Vec (c : Fin 24 → ZMod 2) (i₀ : Fin 24) :
    EuclideanSpace ℝ (Fin 24) :=
  WithLp.toLp 2 fun j => rademacherSign (decide (c j ≠ 0)) * (if j = i₀ then (-3 : ℝ) else 1)

/-- Type-II minimal vectors of `Λ_{24}` (`97152` vectors with `± 2` entries on Golay octads). -/
@[expose, irreducible] noncomputable def leechType2 : Finset (EuclideanSpace ℝ (Fin 24)) :=
  blockSignShell golayOctads 2

/-- Type-III minimal vectors of `Λ_{24}` (`98304` vectors of shape `(± 3, (± 1)^23)`). -/
@[expose, irreducible] noncomputable def leechType3 : Finset (EuclideanSpace ℝ (Fin 24)) :=
  open Classical in
  (golayCodewords ×ˢ (Finset.univ : Finset (Fin 24))).image fun q => leechType3Vec q.fst q.snd

private theorem leechType3Vec_inj {c₁ c₂ : Fin 24 → ZMod 2} {i₁ i₂ : Fin 24}
    (heq : leechType3Vec c₁ i₁ = leechType3Vec c₂ i₂) : c₁ = c₂ ∧ i₁ = i₂ := by
  have hc : ∀ j, (leechType3Vec c₁ i₁) j = (leechType3Vec c₂ i₂) j :=
    fun j => congr_arg (fun v : EuclideanSpace ℝ (Fin 24) => v j) heq
  have hi : i₁ = i₂ := by
    by_contra hne
    have h1 := congr_arg abs (hc i₁)
    simp only [leechType3Vec, ↓reduceIte, hne, abs_mul] at h1
    have hs : ∀ b : Bool, |rademacherSign b| = 1 := fun b => by
      cases b <;> simp only [rademacherSign_false, rademacherSign_true, abs_one, abs_neg]
    rw [hs, hs] at h1
    norm_num at h1
  subst hi
  refine ⟨funext fun j => ?_, rfl⟩
  have hj := hc j
  simp only [leechType3Vec] at hj
  have hnz : (if j = i₁ then (-3 : ℝ) else 1) ≠ 0 := by split_ifs <;> norm_num
  have hrs := mul_right_cancel₀ hnz hj
  rcases zmod2_cases (c₁ j) with h1 | h1 <;> rcases zmod2_cases (c₂ j) with h2 | h2
  · exact h1.trans h2.symm
  · have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp only [h1, h2, ne_eq, not_true_eq_false, decide_false, decide_eq_true h10,
      rademacherSign_false, rademacherSign_true] at hrs
    norm_num at hrs
  · have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp only [h1, h2, ne_eq, not_true_eq_false, decide_false, decide_eq_true h10,
      rademacherSign_false, rademacherSign_true] at hrs
    norm_num at hrs
  · exact h1.trans h2.symm

theorem leechType2_card : leechType2.card = 97152 := by
  unfold leechType2
  rw [blockSignShell_card (by norm_num : (2 : ℝ) ≠ 0) fun _ hB => card_mem_golayOctads hB,
    golayOctads_card]

theorem leechType3_card : leechType3.card = 98304 := by
  classical
  unfold leechType3
  rw [Finset.card_image_of_injOn (fun ⟨c₁, i₁⟩ _ ⟨c₂, i₂⟩ _ h => by
    obtain ⟨hc, hi⟩ := leechType3Vec_inj h; subst hc hi; rfl),
    Finset.card_product, golayCodewords_card, Finset.card_univ, Fintype.card_fin]

/-- Minimal `196560`-vector norm-`√32` shell of the Leech lattice `Λ_{24}` in `ℝ^24`. -/
@[expose, irreducible] noncomputable def leechMinShell : Finset (EuclideanSpace ℝ (Fin 24)) :=
  open Classical in dTypeRoots 24 4 ∪ (leechType2 ∪ leechType3)

private theorem abs_leechType3Vec_diag (c : Fin 24 → ZMod 2) (i₀ : Fin 24) :
    |(leechType3Vec c i₀) i₀| = 3 := by
  simp only [leechType3Vec, ↓reduceIte, abs_mul]
  cases decide (c i₀ ≠ 0) <;> simp only [rademacherSign_false, rademacherSign_true] <;> norm_num

private theorem disjoint_dTypeRoots_abs_three {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d)))
    (hS : ∀ v ∈ S, ∃ i₀, |v i₀| = 3) : Disjoint (dTypeRoots d 4) S := by
  rw [Finset.disjoint_left]
  intro v hv hvS
  obtain ⟨i₀, h3⟩ := hS v hvS
  rcases mem_dTypeRoots_iff.mp hv with ⟨i, j, hij, b₁, b₂, rfl⟩
  simp only [dTypeVec] at h3
  by_cases hi : i₀ = i
  · subst hi; rw [ite_eq_left rfl, ite_eq_right hij.ne, add_zero, abs_mul] at h3
    cases b₁ <;> simp only [rademacherSign_false, rademacherSign_true] at h3 <;> norm_num at h3
  · by_cases hj : i₀ = j
    · subst hj; rw [ite_eq_right hij.ne.symm, ite_eq_left rfl, zero_add, abs_mul] at h3
      cases b₂ <;> simp only [rademacherSign_false, rademacherSign_true] at h3 <;> norm_num at h3
    · rw [ite_eq_right hi, ite_eq_right hj, add_zero, abs_zero] at h3; norm_num at h3

private theorem disjoint_dTypeRoots_leechType3 : Disjoint (dTypeRoots 24 4) leechType3 := by
  classical
  refine disjoint_dTypeRoots_abs_three leechType3 fun v hv₃ => ?_
  unfold leechType3 at hv₃
  rcases Finset.mem_image.mp hv₃ with ⟨⟨c, i₀⟩, _, rfl⟩
  exact ⟨i₀, abs_leechType3Vec_diag c i₀⟩

private theorem disjoint_leechType2_leechType3 : Disjoint leechType2 leechType3 := by
  classical
  unfold leechType2 leechType3
  rw [Finset.disjoint_left]
  intro v hv₂ hv₃
  rcases mem_blockSignShell_iff.mp hv₂ with ⟨B, _, T, _, rfl⟩
  rcases Finset.mem_image.mp hv₃ with ⟨⟨c, i₀⟩, _, heq⟩
  have hdiag := abs_leechType3Vec_diag c i₀
  rw [heq] at hdiag
  simp only [signedBlockVec] at hdiag
  split_ifs at hdiag <;> norm_num at hdiag

theorem leechMinShell_card : leechMinShell.card = 196560 := by
  classical
  unfold leechMinShell
  have h1 : Disjoint (dTypeRoots 24 4) (leechType2 ∪ leechType3) :=
    Finset.disjoint_union_right.mpr
      ⟨by unfold leechType2; exact disjoint_dTypeRoots_blockSignShell golayOctads (by norm_num),
       disjoint_dTypeRoots_leechType3⟩
  rw [Finset.card_union_of_disjoint h1,
    Finset.card_union_of_disjoint disjoint_leechType2_leechType3,
    dTypeRoots_card (d := 24) (by norm_num), leechType2_card, leechType3_card]
  decide

theorem leechMinShell_nonempty : leechMinShell.Nonempty :=
  Finset.card_pos.mp (by rw [leechMinShell_card]; omega)

theorem mem_leechMinShell_norm {v : EuclideanSpace ℝ (Fin 24)} (hv : v ∈ leechMinShell) :
    ‖v‖ = Real.sqrt 32 := by
  classical
  unfold leechMinShell at hv
  rw [Finset.mem_union, Finset.mem_union, mem_dTypeRoots_iff] at hv
  rcases hv with ⟨i, j, hij, b₁, b₂, rfl⟩ | hv₂ | hv₃
  · rw [norm_dTypeVec hij.ne (by norm_num), ← sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _)
      (by norm_num)) (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by norm_num)]
    norm_num
  · unfold leechType2 at hv₂
    rw [mem_blockSignShell_norm (by norm_num) (fun _ hB => card_mem_golayOctads hB) hv₂,
      ← sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (by norm_num)) (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  · unfold leechType3 at hv₃
    rcases Finset.mem_image.mp hv₃ with ⟨⟨c, i₀⟩, _, rfl⟩
    rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), EuclideanSpace.norm_sq_eq,
      Real.sq_sqrt (by norm_num)]
    have hterm : ∀ j : Fin 24, ‖(leechType3Vec c i₀) j‖ ^ 2 = if j = i₀ then 9 else 1 := fun j => by
      simp only [leechType3Vec, Real.norm_eq_abs, sq_abs]
      cases decide (c j ≠ 0) <;>
        simp only [rademacherSign_false, rademacherSign_true] <;> split_ifs <;> norm_num
    rw [Finset.sum_congr rfl fun j _ => hterm j,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), ite_eq_left rfl,
      Finset.sum_congr rfl fun j hj => ite_eq_right (Finset.mem_erase.mp hj).1,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num

theorem leechMinShell_neg_mem {v : EuclideanSpace ℝ (Fin 24)} (hv : v ∈ leechMinShell) :
    -v ∈ leechMinShell := by
  classical
  unfold leechMinShell at hv ⊢
  rw [Finset.mem_union, Finset.mem_union, mem_dTypeRoots_iff] at hv ⊢
  rcases hv with ⟨i, j, hij, b₁, b₂, rfl⟩ | hv₂ | hv₃
  · refine Or.inl ⟨i, j, hij, !b₁, !b₂, ?_⟩
    ext k; simp only [PiLp.neg_apply, dTypeVec]
    cases b₁ <;> cases b₂ <;> simp only [Bool.not_false, Bool.not_true, rademacherSign_false,
      rademacherSign_true] <;> split_ifs <;> ring
  · unfold leechType2 at hv₂ ⊢
    exact Or.inr (Or.inl (blockSignShell_neg_mem (fun _ hB => card_mem_golayOctads hB) hv₂))
  · unfold leechType3 at hv₃ ⊢
    rcases Finset.mem_image.mp hv₃ with ⟨⟨c, i₀⟩, hmem, rfl⟩
    have hcG := (Finset.mem_product.mp hmem).left
    refine Or.inr (Or.inr (Finset.mem_image.mpr ⟨(c + fun _ => 1, i₀),
      Finset.mem_product.mpr ⟨mem_golayCodewords.mpr (extBinaryGolay24.add_mem
        (mem_golayCodewords.mp hcG) (mem_golayCodewords.mp allOnes_mem_golayCodewords)),
        Finset.mem_univ _⟩, ?_⟩))
    ext j
    simp only [leechType3Vec, PiLp.neg_apply, Pi.add_apply]
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases zmod2_cases (c j) with hj | hj <;>
      simp only [hj, zero_add, ne_eq, not_true_eq_false, decide_false, decide_eq_true h10, h11,
        rademacherSign_false, rademacherSign_true] <;> ring

private theorem prod_rademacherSign_coord_eq {m : ℕ} (c : Fin 24 → ZMod 2) (f : Fin m → Fin 24) :
    (∏ t : Fin m, rademacherSign (decide (c (f t) ≠ 0))) =
      ∏ j ∈ Finset.univ.filter fun i : Fin 24 => Odd (coordMult24 f i),
        rademacherSign (decide (c j ≠ 0)) := by
  rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (fun t _ => Finset.mem_univ (f t))]
  have hfib : ∀ i : Fin 24,
      (∏ t ∈ Finset.univ.filter (fun t => f t = i), rademacherSign (decide (c (f t) ≠ 0))) =
        if Odd (coordMult24 f i) then rademacherSign (decide (c i ≠ 0)) else 1 := fun i => by
    have hcongr : (∏ t ∈ Finset.univ.filter (fun t => f t = i),
        rademacherSign (decide (c (f t) ≠ 0))) =
        rademacherSign (decide (c i ≠ 0)) ^ coordMult24 f i := by
      unfold coordMult24
      rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).right]
    rw [hcongr]
    rcases Nat.even_or_odd (coordMult24 f i) with hev | hod
    · rw [ite_eq_right (Nat.not_odd_iff_even.mpr hev)]
      cases decide (c i ≠ 0) <;> simp only [rademacherSign_false, rademacherSign_true, one_pow,
        hev.neg_one_pow]
    · rw [ite_eq_left hod]
      cases decide (c i ≠ 0) <;> simp only [rademacherSign_false, rademacherSign_true, one_pow,
        hod.neg_one_pow]
  rw [Finset.prod_congr rfl fun i _ => hfib i, Finset.prod_filter]

private theorem sum_coordMult24_eq (m : ℕ) (f : Fin m → Fin 24) :
    ∑ i : Fin 24, coordMult24 f i = m := by
  have := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin m))) (t := (Finset.univ : Finset (Fin 24)))
    (f := f) (fun _ _ => Finset.mem_univ _)
  simpa only [coordMult24, Finset.card_univ, Fintype.card_fin] using this.symm

private theorem odd_coordMult24_card_le {m : ℕ} (f : Fin m → Fin 24) :
    (Finset.univ.filter fun i : Fin 24 => Odd (coordMult24 f i)).card ≤ m := by
  set O := Finset.univ.filter fun i : Fin 24 => Odd (coordMult24 f i)
  have hpos : ∀ i ∈ O, 1 ≤ coordMult24 f i := fun i hi => by
    obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hi).right; omega
  calc
    O.card = ∑ _i ∈ O, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ ∑ i ∈ O, coordMult24 f i := Finset.sum_le_sum hpos
    _ ≤ ∑ i : Fin 24, coordMult24 f i := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ = m := sum_coordMult24_eq m f

/-- Partitioning a sum over `leechMinShell` into type-I, type-II, and type-III subshells. -/
theorem sum_leechMinShell_eq (g : EuclideanSpace ℝ (Fin 24) → ℝ) :
    (∑ v ∈ leechMinShell, g v) = (∑ v ∈ dTypeRoots 24 4, g v) +
      (∑ v ∈ blockSignShell golayOctads 2, g v) + (∑ v ∈ leechType3, g v) := by
  classical
  unfold leechMinShell
  have h1 : Disjoint (dTypeRoots 24 4) (leechType2 ∪ leechType3) :=
    Finset.disjoint_union_right.mpr
      ⟨by unfold leechType2; exact disjoint_dTypeRoots_blockSignShell golayOctads (by norm_num),
       disjoint_dTypeRoots_leechType3⟩
  rw [Finset.sum_union h1, Finset.sum_union disjoint_leechType2_leechType3, add_assoc]
  unfold leechType2
  rfl

/-- Coordinate-tuple product sum over `leechType3` whenever `|O_f| ≤ 11`. -/
theorem sum_leechType3_tuple {m : ℕ} (f : Fin m → Fin 24)
    (hO_le : (Finset.univ.filter fun i : Fin 24 =>
      Odd (Finset.univ.filter fun t => f t = i).card).card ≤ 11) :
    (∑ v ∈ leechType3, ∏ t : Fin m, v (f t)) =
      let O := Finset.univ.filter fun i : Fin 24 => Odd (Finset.univ.filter fun t => f t = i).card
      if (∀ i : Fin 24, Even (Finset.univ.filter fun t => f t = i).card) ∨ O ∈ golayOctads then
        4096 * ∑ i₀ : Fin 24, (-3 : ℝ) ^ (Finset.univ.filter fun t => f t = i₀).card
      else 0 := by
  classical
  unfold leechType3
  rw [Finset.sum_image (fun ⟨c₁, i₁⟩ _ ⟨c₂, i₂⟩ _ h => by
    obtain ⟨hc, hi⟩ := leechType3Vec_inj h
    subst hc hi
    rfl), Finset.sum_product]
  have hterm : ∀ c : Fin 24 → ZMod 2, ∀ i₀ : Fin 24,
      (∏ t : Fin m, (leechType3Vec c i₀) (f t)) =
        (∏ j ∈ Finset.univ.filter fun i => Odd (coordMult24 f i),
          rademacherSign (decide (c j ≠ 0))) * (-3 : ℝ) ^ coordMult24 f i₀ := fun c i₀ => by
    simp only [leechType3Vec, Finset.prod_mul_distrib, prod_rademacherSign_coord_eq]
    congr 1
    simp only [Finset.prod_ite, Finset.prod_const, one_pow, mul_one, coordMult24]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [← Finset.sum_mul]
  set O := Finset.univ.filter fun i : Fin 24 => Odd (coordMult24 f i)
  have hO_le' : O.card ≤ 11 := hO_le
  rw [sum_golay_prod_rademacherSign hO_le']
  have hOe : O = ∅ ↔ ∀ i : Fin 24, Even (coordMult24 f i) := by
    simp only [O, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies, Nat.not_odd_iff_even]
  split_ifs with h1 h2 h3
  · rfl
  · exfalso
    apply h2
    rcases h1 with h1 | h1
    · left
      intro i
      exact hOe.mp h1 i
    · right
      exact h1
  · exfalso
    apply h1
    rcases h3 with h3 | h3
    · left
      exact hOe.mpr fun i => h3 i
    · right
      exact h3
  · simp only [zero_mul]

private theorem octad_one_three_of_sum_ten {O : Finset (Fin 24)} (hO8 : O.card = 8)
    (w : Fin 24 → ℕ) (hodd : ∀ i ∈ O, Odd (w i)) (hsum : ∑ i ∈ O, w i = 10) :
    ∃ j₀ ∈ O, w j₀ = 3 ∧ ∀ i ∈ O.erase j₀, w i = 1 := by
  have hpos : ∀ i ∈ O, 1 ≤ w i := fun i hi => by obtain ⟨r, hr⟩ := hodd i hi; omega
  obtain ⟨j₀, hj₀, hj₀3⟩ : ∃ j₀ ∈ O, 3 ≤ w j₀ := by
    by_contra h; push Not at h
    have hle : ∑ i ∈ O, w i ≤ 8 := by
      have h1 : ∀ i ∈ O, w i ≤ 1 := fun i hi => by
        obtain ⟨r, hr⟩ := hodd i hi; have := h i hi; omega
      simpa only [Finset.sum_const, smul_eq_mul, mul_one, hO8] using Finset.sum_le_sum h1
    omega
  have hrest : 7 ≤ ∑ i ∈ O.erase j₀, w i := by
    have hge : ∑ _i ∈ O.erase j₀, (1 : ℕ) ≤ ∑ i ∈ O.erase j₀, w i :=
      Finset.sum_le_sum fun i hi => hpos i (Finset.mem_erase.mp hi).right
    simpa only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hj₀, hO8] using hge
  rw [← Finset.add_sum_erase O w hj₀] at hsum
  have hj₀_eq : w j₀ = 3 := by omega
  have hsum_ej : ∑ i ∈ O.erase j₀, w i = (O.erase j₀).card := by
    rw [Finset.card_erase_of_mem hj₀, hO8]; omega
  exact ⟨j₀, hj₀, hj₀_eq, forall_eq_one_of_sum_eq_card w
    (fun i hi => hpos i (Finset.mem_erase.mp hi).right) hsum_ej⟩

private theorem sum_odd_octad_subset {k : ℕ} (hk45 : k = 4 ∨ k = 5)
    {f : Fin (2 * k) → Fin 24}
    (hO : (Finset.univ.filter fun i : Fin 24 => Odd (coordMult24 f i)) ∈ golayOctads)
    (hsub : ∀ t, f t ∈ Finset.univ.filter fun i : Fin 24 => Odd (coordMult24 f i)) :
    128 * (2 : ℝ) ^ (2 * k) + 4096 * ∑ i₀ : Fin 24, (-3 : ℝ) ^ coordMult24 f i₀ = 0 := by
  set O := Finset.univ.filter fun i : Fin 24 => Odd (coordMult24 f i)
  have hO8 : O.card = 8 := card_mem_golayOctads hO
  have hposO : ∀ i ∈ O, 1 ≤ coordMult24 f i := fun i hi => by
    obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hi).right; omega
  have htot : ∑ i : Fin 24, coordMult24 f i = 2 * k := sum_coordMult24_eq (2 * k) f
  have hzero : ∀ i ∉ O, coordMult24 f i = 0 := fun i hi => by
    by_contra hne
    have hpos : 0 < coordMult24 f i := Nat.pos_of_ne_zero hne
    obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
    exact hi ((Finset.mem_filter.mp ht).right ▸ hsub t)
  have hO_sum : ∑ i ∈ O, coordMult24 f i = 2 * k := by
    have hout_nat : ∑ i ∈ Finset.univ \ O, coordMult24 f i = 0 :=
      Finset.sum_eq_zero fun i hi => hzero i (Finset.mem_sdiff.mp hi).right
    have hsplit := Finset.sum_sdiff (Finset.subset_univ O) (f := coordMult24 f)
    omega
  have hsum_out : ∑ i ∈ Finset.univ \ O, (-3 : ℝ) ^ coordMult24 f i = 16 := by
    rw [Finset.sum_congr rfl fun i hi => by rw [hzero i (Finset.mem_sdiff.mp hi).right, pow_zero],
      Finset.sum_const, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hO8, nsmul_eq_mul]; norm_num
  have hsum_in : ∑ i ∈ O, (-3 : ℝ) ^ coordMult24 f i = if k = 4 then -24 else -48 := by
    rcases hk45 with hk | hk
    · rw [ite_eq_left hk]
      have hall := forall_eq_one_of_sum_eq_card (coordMult24 f) hposO
        (by rw [hO_sum, hk, hO8])
      rw [Finset.sum_congr rfl fun i hi => by rw [hall i hi, pow_one], Finset.sum_const, hO8,
        nsmul_eq_mul]; norm_num
    · have hk4 : k ≠ 4 := by omega
      rw [ite_eq_right hk4]
      obtain ⟨j₀, hj₀, hj₀3, hrest⟩ := octad_one_three_of_sum_ten hO8 (coordMult24 f)
        (fun i hi => (Finset.mem_filter.mp hi).right) (by omega)
      rw [← Finset.add_sum_erase O (fun i => (-3 : ℝ) ^ coordMult24 f i) hj₀, hj₀3,
        Finset.sum_congr rfl fun i hi => by rw [hrest i hi, pow_one], Finset.sum_const,
        Finset.card_erase_of_mem hj₀, hO8, nsmul_eq_mul]; norm_num
  rw [← Finset.sum_sdiff (Finset.subset_univ O), hsum_out, hsum_in]
  rcases hk45 with hk | hk <;> (rw [hk]; norm_num)

private theorem sum_odd_octad_not_subset {k : ℕ} (hk5 : k ≤ 5) {f : Fin (2 * k) → Fin 24}
    (hO : (Finset.univ.filter fun i : Fin 24 => Odd (coordMult24 f i)) ∈ golayOctads)
    (hnsub : ¬ ∀ t, f t ∈ Finset.univ.filter fun i : Fin 24 => Odd (coordMult24 f i)) :
    (∑ i₀ : Fin 24, (-3 : ℝ) ^ coordMult24 f i₀) = 0 := by
  set O := Finset.univ.filter fun i : Fin 24 => Odd (coordMult24 f i)
  have hO8 : O.card = 8 := card_mem_golayOctads hO
  have hposO : ∀ i ∈ O, 1 ≤ coordMult24 f i := fun i hi => by
    obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hi).right; omega
  have htot : ∑ i : Fin 24, coordMult24 f i = 2 * k := sum_coordMult24_eq (2 * k) f
  have hO_ge8 : 8 ≤ ∑ i ∈ O, coordMult24 f i := by
    simpa only [Finset.sum_const, smul_eq_mul, mul_one, hO8] using Finset.sum_le_sum hposO
  obtain ⟨t₀, ht₀⟩ := not_forall.mp hnsub
  let i₁ := f t₀
  have hi₁O : i₁ ∉ O := ht₀
  have hi₁_ge2 : 2 ≤ coordMult24 f i₁ := by
    have hev : Even (coordMult24 f i₁) := by
      simpa only [O, Finset.mem_filter, Finset.mem_univ, true_and, Nat.not_odd_iff_even] using ht₀
    have hpos : 0 < coordMult24 f i₁ :=
      Finset.card_pos.mpr ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    obtain ⟨r, hr⟩ := hev; omega
  have hsplit : coordMult24 f i₁ + ∑ i ∈ O, coordMult24 f i ≤ 2 * k := by
    rw [← Finset.sum_insert hi₁O]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
      Nat.zero_le _).trans htot.le
  have hk5' : k = 5 := by omega
  subst hk5'
  have hallO := forall_eq_one_of_sum_eq_card (coordMult24 f) hposO (by omega)
  have hzero : ∀ i : Fin 24, i ≠ i₁ → i ∉ O → coordMult24 f i = 0 := fun i hne hiO => by
    by_contra hp
    have hi_notin : i ∉ insert i₁ O := by simp only [Finset.mem_insert, not_or]; exact ⟨hne, hiO⟩
    have hle := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (insert i (insert i₁ O)))
      fun _ _ _ => Nat.zero_le _).trans htot.le
    rw [Finset.sum_insert hi_notin, Finset.sum_insert hi₁O] at hle
    have : 1 ≤ coordMult24 f i := Nat.pos_of_ne_zero hp
    omega
  have hrem : ∑ i ∈ (Finset.univ \ O).erase i₁, (-3 : ℝ) ^ coordMult24 f i = 15 := by
    rw [Finset.sum_congr rfl fun i hi => by
      rw [hzero i (Finset.mem_erase.mp hi).left
        (Finset.mem_sdiff.mp (Finset.mem_erase.mp hi).right).right, pow_zero],
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi₁O⟩),
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hO8]
    norm_num
  rw [← Finset.sum_sdiff (Finset.subset_univ O),
    ← Finset.add_sum_erase (Finset.univ \ O) (fun i => (-3 : ℝ) ^ coordMult24 f i)
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi₁O⟩), hrem,
    show coordMult24 f i₁ = 2 by omega,
    Finset.sum_congr rfl fun i hi => by rw [hallO i hi, pow_one], Finset.sum_const, hO8]
  norm_num

private theorem sum_neg_three_pow_odd_octad {k : ℕ} (hk5 : k ≤ 5) {f : Fin (2 * k) → Fin 24}
    (hO : (Finset.univ.filter fun i : Fin 24 => Odd (coordMult24 f i)) ∈ golayOctads) :
    (let O := Finset.univ.filter fun i : Fin 24 => Odd (coordMult24 f i)
    (if ∀ t, f t ∈ O then 128 * (2 : ℝ) ^ (2 * k) else 0) +
      4096 * ∑ i₀ : Fin 24, (-3 : ℝ) ^ coordMult24 f i₀) = 0 := by
  set O := Finset.univ.filter fun i : Fin 24 => Odd (coordMult24 f i)
  have hO8 : O.card = 8 := card_mem_golayOctads hO
  have htot : ∑ i : Fin 24, coordMult24 f i = 2 * k := sum_coordMult24_eq (2 * k) f
  have hge8 : 8 ≤ 2 * k := by
    have hposO : ∀ i ∈ O, 1 ≤ coordMult24 f i := fun i hi => by
      obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hi).right; omega
    have h1 := Finset.sum_le_sum hposO
    have h2 := Finset.sum_le_univ_sum_of_nonneg (s := O) (f := coordMult24 f) fun _ => Nat.zero_le _
    simp only [Finset.sum_const, smul_eq_mul, mul_one, hO8] at h1
    omega
  dsimp only
  by_cases hsub : ∀ t, f t ∈ O
  · rw [ite_eq_left hsub]; exact sum_odd_octad_subset (by omega) hO hsub
  · rw [ite_eq_right hsub, zero_add, sum_odd_octad_not_subset hk5 hO hsub, mul_zero]

/-- For an even-multiplicity tuple, `∑ i₀, (-3)^(coordMult f i₀) = (24 - |S|) + ∑ i ∈ S, 9^a_i`. -/
theorem sum_neg_three_pow_even {k : ℕ} {f : Fin (2 * k) → Fin 24}
    (hev : ∀ i : Fin 24, Even (Finset.univ.filter fun t => f t = i).card) :
    let S := Finset.univ.filter fun i : Fin 24 => 0 < (Finset.univ.filter fun t => f t = i).card
    (∑ i₀ : Fin 24, (-3 : ℝ) ^ (Finset.univ.filter fun t => f t = i₀).card) =
      (24 - (S.card : ℝ)) +
        ∑ i ∈ S, (9 : ℝ) ^ ((Finset.univ.filter fun t => f t = i).card / 2) := by
  intro S
  have hterm : ∀ i : Fin 24, (-3 : ℝ) ^ (Finset.univ.filter fun t => f t = i).card =
      (9 : ℝ) ^ ((Finset.univ.filter fun t => f t = i).card / 2) := fun i => by
    obtain ⟨a, ha⟩ := hev i
    rw [show (Finset.univ.filter fun t => f t = i).card = 2 * a by omega, Nat.mul_div_cancel_left _
      (by norm_num), pow_mul]
    norm_num
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.sum_sdiff (Finset.subset_univ S)]
  have hout : ∑ i ∈ Finset.univ \ S,
      (9 : ℝ) ^ ((Finset.univ.filter fun t => f t = i).card / 2) = 24 - (S.card : ℝ) := by
    have h0 : ∀ i ∈ Finset.univ \ S,
        (9 : ℝ) ^ ((Finset.univ.filter fun t => f t = i).card / 2) = 1 := fun i hi => by
      have hni := (Finset.mem_sdiff.mp hi).right
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hni
      rw [hni, Nat.zero_div, pow_zero]
    rw [Finset.sum_congr rfl h0, Finset.sum_const,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), nsmul_eq_mul, mul_one,
      Nat.cast_sub (Finset.card_le_card (Finset.subset_univ S)), Finset.card_univ, Fintype.card_fin]
    norm_num
  rw [hout]

private theorem sum_nine_pow_of_sum_eq_card_succ {k : ℕ} {S : Finset (Fin 24)} (a : Fin 24 → ℕ)
    (hcard : S.card + 1 = k) (hpos : ∀ i ∈ S, 1 ≤ a i) (hsum : ∑ i ∈ S, a i = k) :
    (∑ i ∈ S, (9 : ℝ) ^ a i) = 81 + 9 * ((S.card : ℝ) - 1) := by
  obtain ⟨j, hj, hj2⟩ : ∃ j ∈ S, 2 ≤ a j := by
    by_contra h; push Not at h
    have hle : ∑ i ∈ S, a i ≤ S.card := by
      simpa only [Finset.sum_const, smul_eq_mul, mul_one] using
        Finset.sum_le_sum fun i hi => Nat.lt_succ_iff.mp (h i hi)
    omega
  have hrest : S.card - 1 ≤ ∑ i ∈ S.erase j, a i := by
    have hge : ∑ _i ∈ S.erase j, (1 : ℕ) ≤ ∑ i ∈ S.erase j, a i :=
      Finset.sum_le_sum fun i hi => hpos i (Finset.mem_erase.mp hi).right
    simpa only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hj] using hge
  have hsum_sp := hsum
  rw [← Finset.add_sum_erase S a hj] at hsum_sp
  have hj_eq : a j = 2 := by have := Finset.card_pos.mpr ⟨j, hj⟩; omega
  have hsum_ej : ∑ i ∈ S.erase j, a i = (S.erase j).card := by
    rw [Finset.card_erase_of_mem hj]; omega
  have hall : ∀ i ∈ S.erase j, a i = 1 :=
    forall_eq_one_of_sum_eq_card a (fun i hi => hpos i (Finset.mem_erase.mp hi).right) hsum_ej
  rw [← Finset.add_sum_erase S (fun i => (9 : ℝ) ^ a i) hj, hj_eq,
    Finset.sum_congr rfl fun i hi => by rw [hall i hi, pow_one], Finset.sum_const,
    Finset.card_erase_of_mem hj, nsmul_eq_mul, Nat.cast_sub (Finset.card_pos.mpr ⟨j, hj⟩),
    Nat.cast_one]
  norm_num; ring

private theorem leech_even_card_two {k : ℕ} (hk45 : k = 4 ∨ k = 5) {S : Finset (Fin 24)}
    (hSc : S.card = 2) {a : Fin 24 → ℕ} (hpos : ∀ i ∈ S, 1 ≤ a i) (hsum : ∑ i ∈ S, a i = k) :
    (4 * (4 : ℝ) ^ (2 * k) + 128 * (2 : ℝ) ^ (2 * k) * 77 +
        4096 * ((24 - 2 : ℝ) + ∑ i ∈ S, (9 : ℝ) ^ a i)) =
      (393216 : ℝ) * ∏ i ∈ S, oddDoubleFact (a i) := by
  obtain ⟨i₁, i₂, hne, rfl⟩ := Finset.card_eq_two.mp hSc
  have h1 := hpos i₁ (Finset.mem_insert_self _ _)
  have h2 := hpos i₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rw [Finset.sum_pair hne] at hsum
  rw [Finset.sum_pair hne, Finset.prod_pair hne]
  rcases hk45 with rfl | rfl
  · have h1_le : a i₁ ≤ 3 := by omega
    interval_cases ha : a i₁ <;>
      (rw [show a i₂ = 4 - a i₁ by omega, ha];
       simp only [oddDoubleFact, Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  · have h1_le : a i₁ ≤ 4 := by omega
    interval_cases ha : a i₁ <;>
      (rw [show a i₂ = 5 - a i₁ by omega, ha];
       simp only [oddDoubleFact, Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)

private theorem leech_even_card_three_k5 {S : Finset (Fin 24)} (hSc : S.card = 3)
    {a : Fin 24 → ℕ} (hpos : ∀ i ∈ S, 1 ≤ a i) (hsum : ∑ i ∈ S, a i = 5) :
    (128 * (2 : ℝ) ^ 10 * 21 + 4096 * ((24 - 3 : ℝ) + ∑ i ∈ S, (9 : ℝ) ^ a i)) =
      (393216 : ℝ) * ∏ i ∈ S, oddDoubleFact (a i) := by
  obtain ⟨i₁, i₂, i₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hSc
  have h1 := hpos i₁ (Finset.mem_insert_self _ _)
  have h2 := hpos i₂ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have h3 := hpos i₃
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have hnot1 : i₁ ∉ ({i₂, i₃} : Finset (Fin 24)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h12, h13⟩
  rw [Finset.sum_insert hnot1, Finset.sum_pair h23] at hsum
  rw [Finset.sum_insert hnot1, Finset.sum_pair h23, Finset.prod_insert hnot1, Finset.prod_pair h23]
  have ha1_le : a i₁ ≤ 3 := by omega
  have ha2_le : a i₂ ≤ 3 := by omega
  interval_cases ha1 : a i₁ <;> interval_cases ha2 : a i₂ <;>
    (try omega) <;>
    (rw [show a i₃ = 5 - a i₁ - a i₂ by omega, ha1, ha2];
     simp only [oddDoubleFact, Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)

private theorem sum_leechMinShell_even_tuple {k : ℕ} (hk1 : 1 ≤ k) (hk5 : k ≤ 5)
    (f : Fin (2 * k) → Fin 24)
    (hev : ∀ i : Fin 24, Even (Finset.univ.filter fun t => f t = i).card) :
    (∑ v ∈ leechMinShell, ∏ t : Fin (2 * k), v (f t)) =
      (if k = 1 then (262080 : ℝ) else if k = 2 then 322560 else if k = 3 then 368640 else 393216) *
        ∏ i : Fin 24, oddDoubleFact ((Finset.univ.filter fun t => f t = i).card / 2) := by
  rw [sum_leechMinShell_eq, sum_dTypeRoots_tuple hk1 (by norm_num : (4 : ℝ) ≠ 0) f,
    sum_blockSignShell_tuple golayOctads 2 (by norm_num) (fun _ hB => card_mem_golayOctads hB) f,
    sum_leechType3_tuple f ((odd_coordMult24_card_le f).trans (by omega)),
    sum_neg_three_pow_even hev, ite_eq_left hev, ite_eq_left hev, ite_eq_left (Or.inl hev)]
  rcases sum_coordMult_half_of_even hev with ⟨hsum, hpos, hbounds, hprod⟩
  rcases hbounds hk1 with ⟨hS1, hSk⟩
  dsimp only
  rw [hprod, card_golayOctads_superset_eval _ (hSk.trans hk5)]
  set S := Finset.univ.filter fun i : Fin 24 => 0 < (Finset.univ.filter fun t => f t = i).card
  set a : Fin 24 → ℕ := fun i => (Finset.univ.filter fun t => f t = i).card / 2
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  by_cases hSc1 : S.card = 1
  · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hSc1
    have ha_eq : (Finset.univ.filter fun t => f t = i₀).card / 2 = k := by
      simpa only [hi₀, Finset.sum_singleton] using hsum
    rw [hSc1, hi₀, Finset.sum_singleton, Finset.prod_singleton, ha_eq]
    rcases hk_cases with hk | hk | hk | hk | hk <;> simp only [hk] <;> norm_num [oddDoubleFact]
  · by_cases hSk_eq : S.card = k
    · have hall := forall_eq_one_of_sum_eq_card a hpos (hsum.trans hSk_eq.symm)
      have h9 : ∑ i ∈ S, (9 : ℝ) ^ a i = 9 * (S.card : ℝ) := by
        rw [Finset.sum_congr rfl fun i hi => by rw [hall i hi, pow_one], Finset.sum_const,
          nsmul_eq_mul]; ring
      rw [h9, hSk_eq, prod_oddDoubleFact_eq_one_of_sum_eq_card a hSk_eq hpos hsum]
      rcases hk_cases with hk | hk | hk | hk | hk <;> simp only [hk] <;> norm_num
    · by_cases hSk1 : S.card + 1 = k
      · rw [prod_oddDoubleFact_eq_three_of_sum_eq_card_succ a hSk1 hpos hsum,
          sum_nine_pow_of_sum_eq_card_succ a hSk1 hpos hsum, show S.card = k - 1 by omega]
        rcases (by omega : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with hk | hk | hk | hk <;>
          simp only [hk] <;> norm_num
      · rcases (by omega : S.card = 2 ∨ S.card = 3) with hSc2 | hSc3
        · have hk45 : k = 4 ∨ k = 5 := by omega
          rw [hSc2]; have hle := leech_even_card_two hk45 hSc2 hpos hsum
          rcases hk45 with rfl | rfl <;> (norm_num at hle ⊢; linarith)
        · have hk5' : k = 5 := by omega
          subst hk5'; rw [hSc3]; have hle := leech_even_card_three_k5 hSc3 hpos hsum
          norm_num at hle ⊢; linarith

private theorem sum_leechMinShell_tuple {k : ℕ} (hk1 : 1 ≤ k) (hk5 : k ≤ 5)
    (f : Fin (2 * k) → Fin 24) :
    (∑ v ∈ leechMinShell, ∏ t : Fin (2 * k), v (f t)) =
      (if k = 1 then (262080 : ℝ) else if k = 2 then 322560 else if k = 3 then 368640 else 393216) *
        (if ∀ i : Fin 24, Even (Finset.univ.filter fun t => f t = i).card
          then ∏ i : Fin 24, oddDoubleFact ((Finset.univ.filter fun t => f t = i).card / 2)
          else 0) := by
  by_cases hev : ∀ i : Fin 24, Even (Finset.univ.filter fun t => f t = i).card
  · rw [ite_eq_left hev]
    exact sum_leechMinShell_even_tuple hk1 hk5 f hev
  · rw [ite_eq_right hev, mul_zero, sum_leechMinShell_eq,
      sum_dTypeRoots_tuple hk1 (by norm_num : (4 : ℝ) ≠ 0) f,
      sum_blockSignShell_tuple golayOctads 2 (by norm_num) (fun _ hB => card_mem_golayOctads hB) f,
      sum_leechType3_tuple f ((odd_coordMult24_card_le f).trans (by omega)),
      ite_eq_right hev, ite_eq_right hev, zero_add]
    set O := Finset.univ.filter fun i : Fin 24 => Odd (Finset.univ.filter fun t => f t = i).card
    by_cases hO : O ∈ golayOctads
    · rw [ite_eq_left (Or.inr hO), if_congr (and_iff_right hO) rfl rfl]
      exact sum_neg_three_pow_odd_octad hk5 hO
    · have hnot1 : ¬ (O ∈ golayOctads ∧ ∀ t, f t ∈ O) := fun h => hO h.left
      have hnot2 : ¬ ((∀ i : Fin 24, Even (Finset.univ.filter fun t => f t = i).card) ∨
          O ∈ golayOctads) := not_or.mpr ⟨hev, hO⟩
      rw [ite_eq_right hnot1, ite_eq_right hnot2, add_zero]

/-- **Venkov's `11`-design theorem for the Leech lattice `Λ_{24}`** ([Venkov2001],
[DelsarteGoethalsSeidel1977]). The `196560` minimal vectors of `Λ_{24}` on the sphere of radius
`√32` in `ℝ^24` form a spherical `11`-design. -/
theorem isSphericalDesign_leechMinShell : IsSphericalDesign leechMinShell 11 := by
  let C : ℕ → ℝ := fun k =>
    if k = 1 then 262080 else if k = 2 then 322560 else if k = 3 then 368640 else 393216
  refine isSphericalDesign_of_even_tuple_factor leechMinShell leechMinShell_nonempty (Real.sqrt 32)
    (Real.sqrt_pos.mpr (by norm_num)) (fun _ hv => mem_leechMinShell_norm hv)
    (fun _ hv => leechMinShell_neg_mem hv) C ?_ fun k hk1 hk5 f =>
      sum_leechMinShell_tuple hk1 hk5 f
  intro k hk1 hk5
  rw [leechMinShell_card]
  interval_cases k <;>
    simp only [C, oddDoubleFact, sphericalZonalCoeff,
      show Even (2 * 1) by decide, show Even (2 * 2) by decide, show Even (2 * 3) by decide,
      show Even (2 * 4) by decide, show Even (2 * 5) by decide,
      ↓reduceIte, Finset.prod_range_succ, Finset.prod_range_zero,
      show (Real.sqrt 32) ^ 2 = 32 from Real.sq_sqrt (by norm_num),
      show (Real.sqrt 32) ^ 4 = (Real.sqrt 32 ^ 2) ^ 2 by ring,
      show (Real.sqrt 32) ^ 6 = (Real.sqrt 32 ^ 2) ^ 3 by ring,
      show (Real.sqrt 32) ^ 8 = (Real.sqrt 32 ^ 2) ^ 4 by ring,
      show (Real.sqrt 32) ^ 10 = (Real.sqrt 32 ^ 2) ^ 5 by ring] <;>
    norm_num

/-- The `196560` minimal vectors of `Λ_{24}` fail to form a `12`-design (`t^* = 12`). -/
theorem not_isSphericalDesign_leechMinShell_twelve : ¬ IsSphericalDesign leechMinShell 12 := by
  classical
  intro h12
  rcases basisZero_inner_pow (d := 23) (m := 12) leechMinShell with ⟨hn, hlhs_eq⟩
  let u : EuclideanSpace ℝ (Fin 24) := WithLp.toLp 2 fun j => if j = 0 then 1 else 0
  have hmom := (isSphericalDesign_iff_zonalMoments h12.1 (Real.sqrt_pos.mpr (by norm_num))
    (fun v hv => @mem_leechMinShell_norm v hv)).1 h12 12 (le_refl 12) u
  rcases coordMult_constZero 23 (by norm_num : 1 ≤ 6) with ⟨hev, hS⟩
  have hO0 : (Finset.univ.filter fun i : Fin 24 =>
      Odd (Finset.univ.filter fun t : Fin 12 => (0 : Fin 24) = i).card).card ≤ 11 := by
    rw [Finset.filter_eq_empty_iff.mpr fun i _ => Nat.not_odd_iff_even.mpr (hev i),
      Finset.card_empty]
    omega
  have hlhs_val : (∑ v ∈ leechMinShell, ∏ _t : Fin 12, v (0 : Fin 24)) = 3853025280 := by
    rw [sum_leechMinShell_eq,
      sum_dTypeRoots_tuple (d := 24) (k := 6) (by norm_num) (by norm_num : (4 : ℝ) ≠ 0) _,
      sum_blockSignShell_tuple golayOctads 2 (by norm_num) (fun _ hB => card_mem_golayOctads hB) _,
      sum_leechType3_tuple _ hO0, sum_neg_three_pow_even hev, ite_eq_left hev, ite_eq_left hev,
      ite_eq_left (Or.inl hev)]
    dsimp only
    rw [hS, Finset.card_singleton, Finset.sum_singleton,
      card_golayOctads_superset_eval _ (by norm_num),
      show (Finset.univ.filter fun _t : Fin 12 => (0 : Fin 24) = 0).card / 2 = 6 by
        rw [Finset.filter_eq_self.mpr fun _ _ => rfl, Finset.card_univ, Fintype.card_fin]]
    norm_num
  rw [hlhs_eq, hlhs_val, leechMinShell_card, hn, one_pow, mul_one] at hmom
  simp only [sphericalZonalCoeff, show Even 12 by decide, ↓reduceIte, Finset.prod_range_succ,
    Finset.prod_range_zero, show (Real.sqrt 32) ^ 12 = (Real.sqrt 32 ^ 2) ^ 6 by ring,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 32)] at hmom
  linarith

end LeechLattice

section Witnesses

private example :
    (∑ v ∈ leechMinShell, (v 0 + v 1) ^ 10) = 11890851840 := by
  let u : EuclideanSpace ℝ (Fin 24) := dTypeVec (0 : Fin 24) 1 (rademacherSign false * 1)
    (rademacherSign false * 1)
  have h01 : (0 : Fin 24) ≠ 1 := by decide
  have hmom := (isSphericalDesign_iff_zonalMoments leechMinShell_nonempty
    (Real.sqrt_pos.mpr (by norm_num)) (fun _ hv => mem_leechMinShell_norm hv)).1
    isSphericalDesign_leechMinShell 10 (by norm_num) u
  have hinner : ∀ v : EuclideanSpace ℝ (Fin 24), v 0 + v 1 = inner ℝ u v := fun v => by
    dsimp only [u]
    rw [real_inner_comm, inner_dTypeVec v h01]
    simp [rademacherSign]
  have hu10 : ‖u‖ ^ 10 = 32 := by
    have hu : ‖u‖ = Real.sqrt 2 := (norm_dTypeVec h01 zero_le_one false false).trans (mul_one _)
    rw [show ‖u‖ ^ 10 = (‖u‖ ^ 2) ^ 5 by ring, hu, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [Finset.sum_congr rfl fun v _ => by rw [hinner v], hmom, leechMinShell_card, hu10]
  simp only [sphericalZonalCoeff, show Even 10 by decide, ↓reduceIte, Finset.prod_range_succ,
    Finset.prod_range_zero, show Real.sqrt 32 ^ 10 = (Real.sqrt 32 ^ 2) ^ 5 by ring,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 32)]
  norm_num

end Witnesses

end Cslib.ForMathlib.ZLattice
