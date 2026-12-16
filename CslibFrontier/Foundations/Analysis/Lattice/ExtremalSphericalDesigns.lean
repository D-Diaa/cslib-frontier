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

import Mathlib.Algebra.CharP.Pi
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Extremal spherical `t`-designs for `BW_{16}` and shared shell averaging

This file develops the odd double-factorial tuple-averaging criterion, shared type-II / type-I
shell tuple sums, and the extremal spherical `7`-design theorem ([DelsarteGoethalsSeidel1977],
[Venkov2001]) for the Barnes–Wall lattice `BW_{16}` (`4320` minimal vectors, `t^* = 8`).

## Main results

* `Cslib.ForMathlib.ZLattice.oddDoubleFact_mul_norm_sq_pow` &
  `Cslib.ForMathlib.ZLattice.isSphericalDesign_of_even_tuple_factor`:
  exact `(2k-1)!! * ‖u‖^{2k}` multinomial pairing criterion for antipodal spherical
  `(2 * mMax + 1)`-designs.
* `Cslib.ForMathlib.ZLattice.sum_signedBlockVec_evenSubsets`,
  `Cslib.ForMathlib.ZLattice.sum_blockSignShell_tuple`, &
  `Cslib.ForMathlib.ZLattice.sum_dTypeRoots_tuple`: shared coordinate tuple sums over even-parity
  block sign shells and `D`-type coordinate root shells.
* `Cslib.ForMathlib.ZLattice.bw16MinShell`: minimal `4320`-vector norm-`√8` shell of `BW_{16}` in
  `ℝ^16`, proving `Cslib.ForMathlib.ZLattice.bw16MinShell_card`,
  `Cslib.ForMathlib.ZLattice.isSphericalDesign_bw16MinShell` (`7`-design), and
  `Cslib.ForMathlib.ZLattice.not_isSphericalDesign_bw16MinShell_eight` (`t^* = 8`).

## References

* P. Delsarte, J. M. Goethals, and J. J. Seidel, *Spherical codes and designs*, Geom. Dedicata 6
  (1977), no. 3, 363–388 ([DelsarteGoethalsSeidel1977]; bibliographic metadata only, internal
  locators not inspected locally).
* B. Venkov, *Réseaux et designs sphériques*, in *Réseaux euclidiens, designs sphériques et
  formes modulaires*, Monogr. L'Enseign. Math. 37, Geneva, 2001, pp. 10–86 ([Venkov2001];
  bibliographic metadata only, internal locators not inspected locally).
-/

public section

namespace Cslib.ForMathlib.ZLattice

open Cslib.BitString Cslib.ForMathlib.SphericalDesign
open scoped BigOperators

section MultinomialPairing

/-- Odd double factorial `(2k - 1)!! = ∏ j < k, (2j + 1)`. -/
@[expose] noncomputable def oddDoubleFact (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, ((2 * j + 1 : ℕ) : ℝ)

@[simp] theorem oddDoubleFact_zero : oddDoubleFact 0 = 1 := by
  simp only [oddDoubleFact, Finset.range_zero, Finset.prod_empty]

@[simp] theorem oddDoubleFact_succ (k : ℕ) :
    oddDoubleFact (k + 1) = ((2 * k + 1 : ℕ) : ℝ) * oddDoubleFact k := by
  simp only [oddDoubleFact, Finset.prod_range_succ, mul_comm]

theorem oddDoubleFact_pos (k : ℕ) : 0 < oddDoubleFact k := by
  induction k with
  | zero => simp only [oddDoubleFact_zero, zero_lt_one]
  | succ k ih =>
      rw [oddDoubleFact_succ]
      positivity

private def coordMult {m d : ℕ} (f : Fin m → Fin d) (i : Fin d) : ℕ :=
  (Finset.univ.filter fun t => f t = i).card

private noncomputable def multW {m d : ℕ} (f : Fin m → Fin d) : ℝ :=
  if ∀ i, Even (coordMult f i) then ∏ i, oddDoubleFact (coordMult f i / 2) else 0

private def insPair {k d : ℕ} (j : Fin (2 * k + 1)) (c : Fin d)
    (f' : Fin (2 * k) → Fin d) : Fin (2 * k + 2) → Fin d :=
  Fin.snoc (α := fun _ => Fin d) (Fin.insertNth (α := fun _ => Fin d) j c f') c

private theorem evenWeight_succ_last {k d : ℕ} (j : Fin (2 * k + 1)) (c : Fin d)
    (f' : Fin (2 * k) → Fin d) (i : Fin d) :
    coordMult (insPair j c f') i = coordMult f' i + (if i = c then 2 else 0) := by
  unfold coordMult insPair
  rw [Finset.card_filter, Fin.sum_univ_castSucc]
  have hlast : Fin.snoc (α := fun _ => Fin d) (Fin.insertNth (α := fun _ => Fin d) j c f') c
      (Fin.last (2 * k + 1)) = c :=
    Fin.snoc_last (α := fun _ => Fin d) _ _
  have hcast : ∀ t : Fin (2 * k + 1),
      Fin.snoc (α := fun _ => Fin d) (Fin.insertNth (α := fun _ => Fin d) j c f') c t.castSucc =
        Fin.insertNth (α := fun _ => Fin d) j c f' t :=
    fun t => Fin.snoc_castSucc (α := fun _ => Fin d) _ _ t
  simp_rw [hcast, hlast]
  have hsum : (∑ t : Fin (2 * k + 1),
      if Fin.insertNth (α := fun _ => Fin d) j c f' t = i then 1 else 0) =
      (if c = i then 1 else 0) + ∑ t : Fin (2 * k), if f' t = i then 1 else 0 := by
    rw [Fin.sum_univ_succAbove _ j]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  rw [hsum, ← Finset.card_filter]
  by_cases hic : i = c
  · subst hic; simp only [↓reduceIte]; omega
  · have hci : c ≠ i := fun h => hic h.symm
    simp only [hic, hci, ↓reduceIte]; omega

private theorem insPair_prod {k d : ℕ} (u : Fin d → ℝ) (j : Fin (2 * k + 1)) (c : Fin d)
    (f' : Fin (2 * k) → Fin d) :
    (∏ t : Fin (2 * k + 2), u (insPair j c f' t)) =
      u c ^ 2 * ∏ t : Fin (2 * k), u (f' t) := by
  unfold insPair
  rw [Fin.prod_univ_castSucc, Fin.snoc_last (α := fun _ => Fin d)]
  have hcast : (∏ t : Fin (2 * k + 1),
      u (Fin.snoc (α := fun _ => Fin d)
        (Fin.insertNth (α := fun _ => Fin d) j c f') c t.castSucc)) =
      ∏ t : Fin (2 * k + 1), u (Fin.insertNth (α := fun _ => Fin d) j c f' t) :=
    Finset.prod_congr rfl fun t _ => by rw [Fin.snoc_castSucc (α := fun _ => Fin d)]
  rw [hcast, Fin.prod_univ_succAbove _ j]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  ring

private theorem insPair_eq_iff {k d : ℕ} (j : Fin (2 * k + 1)) (c : Fin d)
    (f' : Fin (2 * k) → Fin d) (f : Fin (2 * k + 2) → Fin d) :
    insPair j c f' = f ↔
      c = f (Fin.last (2 * k + 1)) ∧ f j.castSucc = f (Fin.last (2 * k + 1)) ∧
        f' = fun t : Fin (2 * k) => f (j.succAbove t).castSucc := by
  constructor
  · rintro rfl
    refine ⟨(Fin.snoc_last (α := fun _ => Fin d) _ _).symm, ?_, funext fun t => ?_⟩
    · simp only [insPair, Fin.snoc_castSucc (α := fun _ => Fin d),
        Fin.snoc_last (α := fun _ => Fin d), Fin.insertNth_apply_same]
    · simp only [insPair, Fin.snoc_castSucc (α := fun _ => Fin d),
        Fin.insertNth_apply_succAbove]
  · rintro ⟨hc, hj, hf'⟩
    ext t
    refine Fin.lastCases ?_ (fun i => ?_) t
    · simp only [insPair, Fin.snoc_last (α := fun _ => Fin d), hc]
    · simp only [insPair, Fin.snoc_castSucc (α := fun _ => Fin d)]
      by_cases hi : i = j
      · subst hi; simp only [Fin.insertNth_apply_same, hc, hj]
      · obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hi
        simp only [Fin.insertNth_apply_succAbove, hf']

private theorem sum_c_f_insPair {k d : ℕ} (f : Fin (2 * k + 2) → Fin d) (j : Fin (2 * k + 1)) :
    (∑ c : Fin d, ∑ f' : Fin (2 * k) → Fin d,
      if insPair j c f' = f then multW f' else 0) =
      if f j.castSucc = f (Fin.last (2 * k + 1)) then
        multW (fun t : Fin (2 * k) => f (j.succAbove t).castSucc)
      else 0 := by
  set c₀ : Fin d := f (Fin.last (2 * k + 1))
  set f₀ : Fin (2 * k) → Fin d := fun t => f (j.succAbove t).castSucc
  rw [Finset.sum_eq_single c₀]
  · rw [Finset.sum_eq_single f₀]
    · by_cases hj : f j.castSucc = c₀
      · have heq : insPair j c₀ f₀ = f := (insPair_eq_iff j c₀ f₀ f).mpr ⟨rfl, hj, rfl⟩
        rw [ite_eq_left_iff.mpr fun h => absurd heq h,
          ite_eq_left_iff.mpr fun h => absurd hj h]
      · have hne : insPair j c₀ f₀ ≠ f := fun h => by
          rcases (insPair_eq_iff _ _ _ _).mp h with ⟨_, hfj, _⟩
          exact hj hfj
        rw [ite_eq_right_iff.mpr fun h => absurd h hne, ite_eq_right_iff.mpr fun h => absurd h hj]
    · intro f' _ hf'
      exact ite_eq_right_iff.mpr fun h => by
        rcases (insPair_eq_iff _ _ _ _).mp h with ⟨_, _, hff'⟩
        exact absurd hff' hf'
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro c _ hc
    refine Finset.sum_eq_zero fun f' _ => ite_eq_right_iff.mpr fun h => ?_
    rcases (insPair_eq_iff _ _ _ _).mp h with ⟨hcc₀, _, _⟩
    exact absurd hcc₀ hc
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem multW_insPair_even_rel {k d : ℕ} {f : Fin (2 * k + 2) → Fin d}
    {j : Fin (2 * k + 1)} (hj : f j.castSucc = f (Fin.last (2 * k + 1))) :
    (∀ i, Even (coordMult (fun t => f (j.succAbove t).castSucc) i) ↔ Even (coordMult f i)) ∧
      (∀ i, coordMult f i = coordMult (fun t => f (j.succAbove t).castSucc) i +
        (if i = f (Fin.last (2 * k + 1)) then 2 else 0)) := by
  set c₀ : Fin d := f (Fin.last (2 * k + 1))
  have heq : insPair j c₀ (fun t => f (j.succAbove t).castSucc) = f :=
    (insPair_eq_iff j c₀ (fun t => f (j.succAbove t).castSucc) f).mpr ⟨rfl, hj, rfl⟩
  have hm : ∀ i, coordMult f i = coordMult (fun t => f (j.succAbove t).castSucc) i +
      (if i = c₀ then 2 else 0) := fun i => by
    calc coordMult f i
        = coordMult (insPair j c₀ (fun t => f (j.succAbove t).castSucc)) i := by rw [heq]
      _ = coordMult (fun t => f (j.succAbove t).castSucc) i + (if i = c₀ then 2 else 0) :=
          evenWeight_succ_last j c₀ _ i
  refine ⟨fun i => ?_, hm⟩
  rw [hm i]
  by_cases hi : i = c₀
  · simp only [hi, ↓reduceIte, Nat.even_add, even_two, iff_true]
  · simp only [hi, ↓reduceIte, add_zero]

private theorem sum_castSucc_eq_cnt {k d : ℕ} (f : Fin (2 * k + 2) → Fin d) :
    (∑ j : Fin (2 * k + 1), if f j.castSucc = f (Fin.last (2 * k + 1)) then (1 : ℝ) else 0) =
      ((coordMult f (f (Fin.last (2 * k + 1))) - 1 : ℕ) : ℝ) := by
  set c₀ : Fin d := f (Fin.last (2 * k + 1))
  have hm : coordMult f c₀ = 1 + (Finset.univ.filter fun j : Fin (2 * k + 1) =>
      f j.castSucc = c₀).card := by
    unfold coordMult
    rw [Finset.card_filter, Fin.sum_univ_castSucc, Finset.card_filter]
    have hL : (if f (Fin.last (2 * k + 1)) = c₀ then 1 else 0) = 1 :=
      ite_eq_left_iff.mpr fun h => absurd rfl h
    rw [hL, add_comm]
  rw [hm, Nat.add_sub_cancel_left, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp only [Nat.cast_one, Nat.cast_zero]

private theorem prod_oddDoubleFact_step {k d : ℕ} {f : Fin (2 * k + 2) → Fin d}
    (hev : ∀ i, Even (coordMult f i)) {j : Fin (2 * k + 1)}
    (hj : f j.castSucc = f (Fin.last (2 * k + 1))) :
    ((coordMult f (f (Fin.last (2 * k + 1))) - 1 : ℕ) : ℝ) *
      (∏ i, oddDoubleFact (coordMult (fun t => f (j.succAbove t).castSucc) i / 2)) =
      ∏ i, oddDoubleFact (coordMult f i / 2) := by
  set c₀ : Fin d := f (Fin.last (2 * k + 1))
  have hm := (multW_insPair_even_rel hj).right
  have hc0_eq : coordMult f c₀ = coordMult (fun t => f (j.succAbove t).castSucc) c₀ + 2 := by
    have hcm := hm c₀
    change coordMult f c₀ =
      coordMult (fun t => f (j.succAbove t).castSucc) c₀ + (if c₀ = c₀ then 2 else 0) at hcm
    simpa only [↓reduceIte] using hcm
  have hc2 : 2 ≤ coordMult f c₀ := by omega
  have hc0_split : coordMult f c₀ / 2 =
      coordMult (fun t => f (j.succAbove t).castSucc) c₀ / 2 + 1 := by omega
  have hdiv : ∀ i, oddDoubleFact (coordMult f i / 2) =
      (if i = c₀ then (((coordMult f c₀ - 1 : ℕ) : ℝ)) else 1) *
        oddDoubleFact (coordMult (fun t => f (j.succAbove t).castSucc) i / 2) := fun i => by
    by_cases hi : i = c₀
    · rw [hi, ite_eq_left_iff.mpr fun h => absurd rfl h, hc0_split, oddDoubleFact_succ]
      have h21 : 2 * (coordMult (fun t => f (j.succAbove t).castSucc) c₀ / 2) + 1 =
          coordMult f c₀ - 1 := by
        obtain ⟨b, hb⟩ := hev c₀; omega
      rw [h21]
    · have hcm := hm i; rw [ite_eq_right_iff.mpr fun h => absurd h hi, add_zero] at hcm
      rw [ite_eq_right_iff.mpr fun h => absurd h hi, one_mul, hcm]
  rw [Finset.prod_congr rfl fun i _ => hdiv i, Finset.prod_mul_distrib, Finset.prod_ite_eq',
    ite_eq_left_iff.mpr fun h => absurd (Finset.mem_univ c₀) h]

private theorem multWeight_eq_sum_insPair {k d : ℕ} (f : Fin (2 * k + 2) → Fin d) :
    multW f = ∑ j : Fin (2 * k + 1), ∑ c : Fin d, ∑ f' : Fin (2 * k) → Fin d,
      if insPair j c f' = f then multW f' else 0 := by
  simp_rw [sum_c_f_insPair]
  set c₀ : Fin d := f (Fin.last (2 * k + 1))
  by_cases hev : ∀ i, Even (coordMult f i)
  · have hpos : 0 < ((coordMult f c₀ - 1 : ℕ) : ℝ) := by
      obtain ⟨b, hb⟩ := hev c₀
      have h1 : 0 < coordMult f c₀ := by
        unfold coordMult
        exact Finset.card_pos.mpr ⟨Fin.last _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      exact Nat.cast_pos.mpr (by omega)
    have hfin : (∑ j : Fin (2 * k + 1),
        if f j.castSucc = c₀ then multW (fun t => f (j.succAbove t).castSucc) else 0) =
        ∑ j : Fin (2 * k + 1), if f j.castSucc = c₀ then
          ∏ i, oddDoubleFact (coordMult (fun t => f (j.succAbove t).castSucc) i / 2) else 0 :=
      Finset.sum_congr rfl fun j _ => by
        by_cases hj : f j.castSucc = c₀
        · have hev' : ∀ i, Even (coordMult (fun t => f (j.succAbove t).castSucc) i) := fun i =>
            ((multW_insPair_even_rel hj).left i).mpr (hev i)
          rw [ite_eq_left_iff.mpr fun h => absurd hj h,
            ite_eq_left_iff.mpr fun h => absurd hj h, multW,
            ite_eq_left_iff.mpr fun h => absurd hev' h]
        · rw [ite_eq_right_iff.mpr fun h => absurd h hj,
            ite_eq_right_iff.mpr fun h => absurd h hj]
    have hmul_sum : ((coordMult f c₀ - 1 : ℕ) : ℝ) *
        (∑ j : Fin (2 * k + 1), if f j.castSucc = c₀ then
          ∏ i, oddDoubleFact (coordMult (fun t => f (j.succAbove t).castSucc) i / 2) else 0) =
        ((coordMult f c₀ - 1 : ℕ) : ℝ) * ∏ i, oddDoubleFact (coordMult f i / 2) := by
      rw [Finset.mul_sum]
      have hstep : ∀ j : Fin (2 * k + 1), ((coordMult f c₀ - 1 : ℕ) : ℝ) *
          (if f j.castSucc = c₀ then
            ∏ i, oddDoubleFact (coordMult (fun t => f (j.succAbove t).castSucc) i / 2) else 0) =
          (if f j.castSucc = c₀ then (1 : ℝ) else 0) *
            ∏ i, oddDoubleFact (coordMult f i / 2) := fun j => by
        by_cases hj : f j.castSucc = c₀
        · rw [ite_eq_left_iff.mpr fun h => absurd hj h,
            ite_eq_left_iff.mpr fun h => absurd hj h, one_mul]
          exact prod_oddDoubleFact_step hev hj
        · rw [ite_eq_right_iff.mpr fun h => absurd h hj,
            ite_eq_right_iff.mpr fun h => absurd h hj, mul_zero, zero_mul]
      rw [Finset.sum_congr rfl fun j _ => hstep j, ← Finset.sum_mul, sum_castSucc_eq_cnt]
    rw [multW, ite_eq_left_iff.mpr fun h => absurd hev h, hfin]
    exact (mul_left_cancel₀ hpos.ne' hmul_sum).symm
  · rw [multW, ite_eq_right_iff.mpr fun h => absurd h hev]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : f j.castSucc = c₀
    · have hnot : ¬ ∀ i, Even (coordMult (fun t => f (j.succAbove t).castSucc) i) := fun h =>
        hev fun i => ((multW_insPair_even_rel hj).left i).mp (h i)
      rw [ite_eq_left_iff.mpr fun h => absurd hj h, multW,
        ite_eq_right_iff.mpr fun h => absurd h hnot]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hj]

private theorem oddDoubleFact_step_lhs {d k : ℕ} (u : Fin d → ℝ) :
    ((2 * k + 1 : ℕ) : ℝ) * (∑ c : Fin d, u c ^ 2) *
        (∑ f' : Fin (2 * k) → Fin d, multW f' * ∏ t : Fin (2 * k), u (f' t)) =
      ∑ j : Fin (2 * k + 1), ∑ c : Fin d, ∑ f' : Fin (2 * k) → Fin d,
        multW f' * ∏ t : Fin (2 * k + 2), u (insPair j c f' t) := by
  have hterm : ∀ j : Fin (2 * k + 1),
      (∑ c : Fin d, ∑ f' : Fin (2 * k) → Fin d,
        multW f' * ∏ t : Fin (2 * k + 2), u (insPair j c f' t)) =
      (∑ c : Fin d, u c ^ 2) *
        (∑ f' : Fin (2 * k) → Fin d, multW f' * ∏ t : Fin (2 * k), u (f' t)) := fun j => by
    simp_rw [insPair_prod]
    have h1 : ∀ c : Fin d, (∑ f' : Fin (2 * k) → Fin d,
        multW f' * (u c ^ 2 * ∏ t : Fin (2 * k), u (f' t))) =
        u c ^ 2 * ∑ f' : Fin (2 * k) → Fin d, multW f' * ∏ t : Fin (2 * k), u (f' t) :=
      fun c => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun f' _ => by ring
    simp_rw [h1, ← Finset.sum_mul]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem oddDoubleFact_step_rhs {d k : ℕ} (u : Fin d → ℝ) :
    (∑ f : Fin (2 * k + 2) → Fin d, multW f * ∏ t : Fin (2 * k + 2), u (f t)) =
      ∑ j : Fin (2 * k + 1), ∑ c : Fin d, ∑ f' : Fin (2 * k) → Fin d,
        multW f' * ∏ t : Fin (2 * k + 2), u (insPair j c f' t) := by
  have h1 : (∑ f : Fin (2 * k + 2) → Fin d, multW f * ∏ t : Fin (2 * k + 2), u (f t)) =
      ∑ f : Fin (2 * k + 2) → Fin d,
        ∑ j : Fin (2 * k + 1), ∑ c : Fin d, ∑ f' : Fin (2 * k) → Fin d,
          if insPair j c f' = f then
            multW f' * ∏ t : Fin (2 * k + 2), u (insPair j c f' t)
          else 0 := by
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [multWeight_eq_sum_insPair f, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun f' _ => ?_
    by_cases heq : insPair j c f' = f
    · rw [ite_eq_left_iff.mpr fun h => absurd heq h,
        ite_eq_left_iff.mpr fun h => absurd heq h, heq]
    · rw [ite_eq_right_iff.mpr fun h => absurd h heq,
        ite_eq_right_iff.mpr fun h => absurd h heq, zero_mul]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f' _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h => absurd (Finset.mem_univ _) h]

/-- Exact `(2k - 1)!! * ‖u‖^{2k}` multinomial pairing identity over `Fin (2k) → Fin d`. -/
theorem oddDoubleFact_mul_norm_sq_pow {d k : ℕ} (u : Fin d → ℝ) :
    oddDoubleFact k * (∑ i : Fin d, u i ^ 2) ^ k =
      ∑ f : Fin (2 * k) → Fin d,
        (if ∀ i : Fin d, Even ((Finset.univ.filter fun t => f t = i).card)
         then ∏ i : Fin d, oddDoubleFact ((Finset.univ.filter fun t => f t = i).card / 2)
         else 0) * ∏ t : Fin (2 * k), u (f t) := by
  change oddDoubleFact k * (∑ i : Fin d, u i ^ 2) ^ k =
    ∑ f : Fin (2 * k) → Fin d, multW f * ∏ t : Fin (2 * k), u (f t)
  induction k with
  | zero =>
      simp only [oddDoubleFact_zero, pow_zero, mul_one]
      let fEmpty : Fin (2 * 0) → Fin d := fun t => False.elim (Nat.not_lt_zero _ t.isLt)
      have huniq : (Finset.univ : Finset (Fin (2 * 0) → Fin d)) = {fEmpty} := by
        ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact funext fun t => absurd t.isLt (by omega)
      rw [huniq, Finset.sum_singleton]
      have h0 : ∀ i : Fin d, coordMult fEmpty i = 0 := fun _ => by
        unfold coordMult
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro t _
        exact absurd t.isLt (by omega)
      have hev0 : ∀ i : Fin d, Even (coordMult fEmpty i) := fun i => by
        rw [h0 i]; exact even_iff_two_dvd.mpr (dvd_zero 2)
      rw [multW, ite_eq_left_iff.mpr fun h => absurd hev0 h]
      have hprod1 : (∏ i : Fin d, oddDoubleFact (coordMult fEmpty i / 2)) = 1 :=
        Finset.prod_eq_one fun i _ => by rw [h0 i]; rfl
      have hpe : (∏ t : Fin (2 * 0), u (fEmpty t)) = 1 :=
        Finset.prod_eq_one fun t _ => absurd t.isLt (by omega)
      rw [hprod1, one_mul, hpe]
  | succ k ih =>
      have hlhs : oddDoubleFact (k + 1) * (∑ i : Fin d, u i ^ 2) ^ (k + 1) =
          ((2 * k + 1 : ℕ) : ℝ) * (∑ c : Fin d, u c ^ 2) *
            (oddDoubleFact k * (∑ i : Fin d, u i ^ 2) ^ k) := by
        rw [oddDoubleFact_succ, pow_succ]; ring
      rw [hlhs, ih, oddDoubleFact_step_lhs u]
      exact (oddDoubleFact_step_rhs u).symm

/-- Any finite set `X ⊆ ℝ^d` whose coordinate-tuple sums at degree `2k` factor through the
odd double-factorial pairing weight satisfies `∑ v ∈ X, ⟪u, v⟫^(2k) = C * (2k - 1)!! * ‖u‖^(2k)`. -/
theorem sum_inner_even_pow_of_tuple_factor {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d)))
    (k : ℕ) (C : ℝ)
    (hfac : ∀ f : Fin (2 * k) → Fin d,
      (∑ v ∈ X, ∏ t : Fin (2 * k), v (f t)) =
        C * (if ∀ i : Fin d, Even ((Finset.univ.filter fun t => f t = i).card)
          then ∏ i : Fin d, oddDoubleFact ((Finset.univ.filter fun t => f t = i).card / 2)
          else 0))
    (u : EuclideanSpace ℝ (Fin d)) :
    (∑ v ∈ X, inner ℝ u v ^ (2 * k)) = C * oddDoubleFact k * ‖u‖ ^ (2 * k) := by
  have hpow : ∀ v : EuclideanSpace ℝ (Fin d),
      inner ℝ u v ^ (2 * k) =
        ∑ f : Fin (2 * k) → Fin d, (∏ t : Fin (2 * k), u (f t)) * (∏ t : Fin (2 * k), v (f t)) :=
    fun v => by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rw [Fintype.sum_pow]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib, mul_comm]
  calc ∑ v ∈ X, inner ℝ u v ^ (2 * k)
      = ∑ v ∈ X, ∑ f : Fin (2 * k) → Fin d,
          (∏ t : Fin (2 * k), u (f t)) * (∏ t : Fin (2 * k), v (f t)) :=
        Finset.sum_congr rfl fun v _ => hpow v
    _ = ∑ f : Fin (2 * k) → Fin d,
          (∏ t : Fin (2 * k), u (f t)) * (∑ v ∈ X, ∏ t : Fin (2 * k), v (f t)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun f _ => by rw [Finset.mul_sum]
    _ = C * ∑ f : Fin (2 * k) → Fin d,
          (if ∀ i : Fin d, Even ((Finset.univ.filter fun t => f t = i).card)
           then ∏ i : Fin d, oddDoubleFact ((Finset.univ.filter fun t => f t = i).card / 2)
           else 0) * ∏ t : Fin (2 * k), u (f t) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [hfac f]
        ring
    _ = C * (oddDoubleFact k * (∑ i : Fin d, u i ^ 2) ^ k) := by
        rw [← oddDoubleFact_mul_norm_sq_pow]
    _ = C * oddDoubleFact k * ‖u‖ ^ (2 * k) := by
        have hnsq : ∑ i : Fin d, u i ^ 2 = ‖u‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
        rw [hnsq, ← pow_mul, mul_assoc]

/-- An antipodal finite nonempty shell `X` of radius `r > 0` satisfying the odd double-factorial
tuple-factor law up to order `2 * mMax` is a spherical `(2 * mMax + 1)`-design. -/
theorem isSphericalDesign_of_even_tuple_factor {d mMax : ℕ}
    (X : Finset (EuclideanSpace ℝ (Fin d))) (hne : X.Nonempty) (r : ℝ) (hr : 0 < r)
    (hsph : ∀ v ∈ X, ‖v‖ = r) (hneg : ∀ v ∈ X, -v ∈ X) (C : ℕ → ℝ)
    (hC : ∀ k : ℕ, 1 ≤ k → k ≤ mMax →
      C k * oddDoubleFact k = sphericalZonalCoeff d (2 * k) r * (X.card : ℝ))
    (hfac : ∀ k : ℕ, 1 ≤ k → k ≤ mMax → ∀ f : Fin (2 * k) → Fin d,
      (∑ v ∈ X, ∏ t : Fin (2 * k), v (f t)) =
        C k * (if ∀ i : Fin d, Even ((Finset.univ.filter fun t => f t = i).card)
          then ∏ i : Fin d, oddDoubleFact ((Finset.univ.filter fun t => f t = i).card / 2)
          else 0)) :
    IsSphericalDesign X (2 * mMax + 1) := by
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
    simp only [hzero, sphericalZonalCoeff, ite_eq_right_iff.mpr fun h => absurd h hnot, zero_mul]

/-- Any positive integer family on `S` summing to `S.card` is identically `1`. -/
theorem forall_eq_one_of_sum_eq_card {ι : Type*} {S : Finset ι} (a : ι → ℕ)
    (hpos : ∀ i ∈ S, 1 ≤ a i) (hsum : ∑ i ∈ S, a i = S.card) : ∀ i ∈ S, a i = 1 := by
  classical
  intro j hj
  by_contra hjne
  have hj2 : 2 ≤ a j := by have := hpos j hj; omega
  have hrest : S.card - 1 ≤ ∑ i ∈ S.erase j, a i := by
    have hge : ∑ _i ∈ S.erase j, (1 : ℕ) ≤ ∑ i ∈ S.erase j, a i :=
      Finset.sum_le_sum fun i hi => hpos i (Finset.mem_erase.mp hi).right
    simpa only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hj] using hge
  rw [← Finset.add_sum_erase S a hj] at hsum
  have := Finset.card_pos.mpr ⟨j, hj⟩
  omega

theorem prod_oddDoubleFact_eq_one_of_sum_eq_card {d k : ℕ} {S : Finset (Fin d)}
    (a : Fin d → ℕ) (hcard : S.card = k) (hpos : ∀ i ∈ S, 1 ≤ a i)
    (hsum : ∑ i ∈ S, a i = k) :
    (∏ i ∈ S, oddDoubleFact (a i)) = 1 := by
  have hall := forall_eq_one_of_sum_eq_card a hpos (hsum.trans hcard.symm)
  refine Finset.prod_eq_one fun i hi => ?_
  rw [hall i hi]
  norm_num [oddDoubleFact]

theorem prod_oddDoubleFact_eq_three_of_sum_eq_card_succ {d k : ℕ} {S : Finset (Fin d)}
    (a : Fin d → ℕ) (hcard : S.card + 1 = k) (hpos : ∀ i ∈ S, 1 ≤ a i)
    (hsum : ∑ i ∈ S, a i = k) :
    (∏ i ∈ S, oddDoubleFact (a i)) = 3 := by
  have hex : ∃ j ∈ S, 2 ≤ a j := by
    by_contra h
    push Not at h
    have hle : ∑ i ∈ S, a i ≤ S.card := by
      have hle' : ∑ i ∈ S, a i ≤ ∑ _i ∈ S, (1 : ℕ) :=
        Finset.sum_le_sum fun i hi => Nat.lt_succ_iff.mp (h i hi)
      simpa only [Finset.sum_const, smul_eq_mul, mul_one] using hle'
    omega
  obtain ⟨j, hj, hj2⟩ := hex
  have hrest : S.card - 1 ≤ ∑ i ∈ S.erase j, a i := by
    have hge : ∑ _i ∈ S.erase j, (1 : ℕ) ≤ ∑ i ∈ S.erase j, a i :=
      Finset.sum_le_sum fun i hi => hpos i (Finset.mem_erase.mp hi).right
    simpa only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hj] using hge
  have hsum_sp := hsum
  rw [← Finset.add_sum_erase S a hj] at hsum_sp
  have hpos_card : 1 ≤ S.card := Finset.card_pos.mpr ⟨j, hj⟩
  have haj_eq : a j = 2 := by omega
  have hprod_ej : (∏ i ∈ S.erase j, oddDoubleFact (a i)) = 1 :=
    prod_oddDoubleFact_eq_one_of_sum_eq_card (k := k - 2) a
      (by rw [Finset.card_erase_of_mem hj]; omega)
      (fun i hi => hpos i (Finset.mem_erase.mp hi).right) (by omega)
  rw [← Finset.mul_prod_erase S (fun i => oddDoubleFact (a i)) hj, haj_eq, hprod_ej, mul_one]
  norm_num [oddDoubleFact]

theorem sum_coordMult_half_of_even {d k : ℕ} {f : Fin (2 * k) → Fin d}
    (hev : ∀ i : Fin d, Even (Finset.univ.filter fun t => f t = i).card) :
    let S := Finset.univ.filter fun i : Fin d => 0 < (Finset.univ.filter fun t => f t = i).card
    (∑ i ∈ S, (Finset.univ.filter fun t => f t = i).card / 2) = k ∧
      (∀ i ∈ S, 1 ≤ (Finset.univ.filter fun t => f t = i).card / 2) ∧
      (1 ≤ k → 1 ≤ S.card ∧ S.card ≤ k) ∧
      (∏ i : Fin d, oddDoubleFact ((Finset.univ.filter fun t => f t = i).card / 2)) =
        ∏ i ∈ S, oddDoubleFact ((Finset.univ.filter fun t => f t = i).card / 2) := by
  intro S
  have hdiv : ∀ i : Fin d, 2 * ((Finset.univ.filter fun t => f t = i).card / 2) =
      (Finset.univ.filter fun t => f t = i).card := fun i => by
    obtain ⟨m, hm⟩ := hev i; omega
  have hsum_all : (∑ i : Fin d, (Finset.univ.filter fun t => f t = i).card) = 2 * k := by
    have := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin (2 * k)))) (t := (Finset.univ : Finset (Fin d)))
      (f := f) (fun _ _ => Finset.mem_univ _)
    simpa only [Finset.card_univ, Fintype.card_fin] using this.symm
  have hzero : ∀ i : Fin d, i ∉ S → (Finset.univ.filter fun t => f t = i).card / 2 = 0 :=
    fun i hi => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hi
      omega
  have hsum_S : (∑ i ∈ S, (Finset.univ.filter fun t => f t = i).card / 2) = k := by
    have hsum_u : ∑ i : Fin d, (Finset.univ.filter fun t => f t = i).card / 2 = k := by
      have hmul : 2 * ∑ i : Fin d, (Finset.univ.filter fun t => f t = i).card / 2 = 2 * k := by
        rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ => hdiv i, hsum_all]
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
  have hprod : (∏ i : Fin d, oddDoubleFact ((Finset.univ.filter fun t => f t = i).card / 2)) =
      ∏ i ∈ S, oddDoubleFact ((Finset.univ.filter fun t => f t = i).card / 2) := by
    refine (Finset.prod_subset (Finset.filter_subset _ _) fun i _ hi => ?_).symm
    rw [hzero i hi, oddDoubleFact_zero]
  exact ⟨hsum_S, hpos, hbounds, hprod⟩

end MultinomialPairing

section SharedShellTuples

/-- Even-cardinality subsets of a finite coordinate support `B ⊆ Fin d`. -/
@[expose] def evenSubsets {d : ℕ} (B : Finset (Fin d)) : Finset (Finset (Fin d)) :=
  B.powerset.filter fun T => Even T.card

/-- Type-II signed vector supported on `B` with `-α` on `T` and `+α` on `B \ T`. -/
@[expose] noncomputable def signedBlockVec {d : ℕ} (α : ℝ) (B T : Finset (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i => if i ∈ B then (if i ∈ T then -α else α) else 0

theorem evenSubsets_card {d : ℕ} {B : Finset (Fin d)} (hB : B.Nonempty) :
    (evenSubsets B).card = 2 ^ (B.card - 1) := by
  obtain ⟨x, hxB⟩ := hB
  let B' := B.erase x
  have hxB' : x ∉ B' := Finset.notMem_erase x B
  have hB'B : B' ⊆ B := Finset.erase_subset x B
  have hbij : B'.powerset.card = (evenSubsets B).card := by
    refine Finset.card_bij (fun U _ => if Even U.card then U else insert x U) ?_ ?_ ?_
    · intro U hU
      have hUB' : U ⊆ B' := Finset.mem_powerset.mp hU
      have hUB : U ⊆ B := hUB'.trans hB'B
      have hxU : x ∉ U := fun h => hxB' (hUB' h)
      by_cases hev : Even U.card
      · rw [ite_eq_left_iff.mpr fun h => absurd hev h]
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hUB, hev⟩
      · rw [ite_eq_right_iff.mpr fun h => absurd h hev]
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr
          ⟨hxB, hUB⟩), ?_⟩
        rw [Finset.card_insert_of_notMem hxU]
        obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hev
        exact ⟨k + 1, by omega⟩
    · intro U₁ hU₁ U₂ hU₂ heq
      have hx₁ : x ∉ U₁ := fun h => hxB' (Finset.mem_powerset.mp hU₁ h)
      have hx₂ : x ∉ U₂ := fun h => hxB' (Finset.mem_powerset.mp hU₂ h)
      have her := congr_arg (fun S => Finset.erase S x) heq
      have hs1 : (if Even U₁.card then U₁ else insert x U₁).erase x = U₁ := by
        by_cases he : Even U₁.card
        · rw [ite_eq_left_iff.mpr fun h => absurd he h, Finset.erase_eq_of_notMem hx₁]
        · rw [ite_eq_right_iff.mpr fun h => absurd h he, Finset.erase_insert hx₁]
      have hs2 : (if Even U₂.card then U₂ else insert x U₂).erase x = U₂ := by
        by_cases he : Even U₂.card
        · rw [ite_eq_left_iff.mpr fun h => absurd he h, Finset.erase_eq_of_notMem hx₂]
        · rw [ite_eq_right_iff.mpr fun h => absurd h he, Finset.erase_insert hx₂]
      rw [hs1, hs2] at her
      exact her
    · intro T hT
      rcases Finset.mem_filter.mp hT with ⟨hTP, hevT⟩
      have hTB : T ⊆ B := Finset.mem_powerset.mp hTP
      refine ⟨T.erase x, Finset.mem_powerset.mpr (Finset.erase_subset_erase x hTB), ?_⟩
      by_cases hxT : x ∈ T
      · have hne : ¬ Even (T.erase x).card := by
          rw [Finset.card_erase_of_mem hxT]
          obtain ⟨k, hk⟩ := hevT
          have hpos : 0 < T.card := Finset.card_pos.mpr ⟨x, hxT⟩
          exact Nat.not_even_iff_odd.mpr ⟨k - 1, by omega⟩
        rw [ite_eq_right_iff.mpr fun h => absurd h hne, Finset.insert_erase hxT]
      · rw [Finset.erase_eq_of_notMem hxT, ite_eq_left_iff.mpr fun h => absurd hevT h]
  rw [← hbij, Finset.card_powerset, Finset.card_erase_of_mem hxB]

theorem norm_signedBlockVec {d : ℕ} {α : ℝ} (hα : 0 ≤ α) {B T : Finset (Fin d)}
    (hB : B.card = 8) : ‖signedBlockVec α B T‖ = Real.sqrt 8 * α := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hα),
    EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (by norm_num)]
  have hterm : ∀ i : Fin d, ‖(signedBlockVec α B T) i‖ ^ 2 = if i ∈ B then α ^ 2 else 0 :=
    fun i => by
      simp only [signedBlockVec, Real.norm_eq_abs, sq_abs]
      by_cases hiB : i ∈ B
      · rw [ite_eq_left_iff.mpr fun h => absurd hiB h, ite_eq_left_iff.mpr fun h => absurd hiB h]
        split_ifs <;> ring
      · rw [ite_eq_right_iff.mpr fun h => absurd h hiB,
          ite_eq_right_iff.mpr fun h => absurd h hiB]
        ring
  simp only [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hB]
  ring

theorem signedBlockVec_neg {d : ℕ} (α : ℝ) (B T : Finset (Fin d)) :
    -signedBlockVec α B T = signedBlockVec α B (B \ T) := by
  ext i
  simp only [PiLp.neg_apply, signedBlockVec]
  by_cases hiB : i ∈ B
  · by_cases hiT : i ∈ T
    · have hiBT : i ∉ B \ T := fun h => (Finset.mem_sdiff.mp h).right hiT
      simp only [hiB, hiT, hiBT, ↓reduceIte, neg_neg]
    · have hiBT : i ∈ B \ T := Finset.mem_sdiff.mpr ⟨hiB, hiT⟩
      simp only [hiB, hiT, hiBT, ↓reduceIte]
  · simp only [hiB, ↓reduceIte, neg_zero]

theorem signedBlockVec_inj {d : ℕ} {α : ℝ} (hα : α ≠ 0)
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
  refine ⟨rfl, ?_⟩
  ext i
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

private theorem prod_signedBlockVec_of_subset {d m : ℕ} (α : ℝ) {B T : Finset (Fin d)}
    (f : Fin m → Fin d) (hfB : ∀ t, f t ∈ B) :
    (∏ t : Fin m, (signedBlockVec α B T) (f t)) =
      α ^ m * ∏ i ∈ Finset.univ.filter fun i : Fin d => Odd (coordMult f i),
        (if i ∈ T then (-1 : ℝ) else 1) := by
  have hterm : ∀ t : Fin m, (signedBlockVec α B T) (f t) =
      α * (if f t ∈ T then (-1 : ℝ) else 1) := fun t => by
    simp only [signedBlockVec, hfB t, ↓reduceIte]
    split_ifs <;> ring
  rw [Finset.prod_congr rfl fun t _ => hterm t, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (fun t _ => Finset.mem_univ (f t))]
  have hfib : ∀ i : Fin d,
      (∏ t ∈ Finset.univ.filter (fun t => f t = i), if f t ∈ T then (-1 : ℝ) else 1) =
        if Odd (coordMult f i) then (if i ∈ T then (-1 : ℝ) else 1) else 1 := fun i => by
    have hcongr : (∏ t ∈ Finset.univ.filter (fun t => f t = i),
        if f t ∈ T then (-1 : ℝ) else 1) =
        (if i ∈ T then (-1 : ℝ) else 1) ^ coordMult f i := by
      unfold coordMult
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun t ht => ?_
      rw [(Finset.mem_filter.mp ht).right]
    rw [hcongr]
    rcases Nat.even_or_odd (coordMult f i) with hev | hod
    · rw [ite_eq_right_iff.mpr fun h => absurd h (Nat.not_odd_iff_even.mpr hev)]
      split_ifs
      · exact hev.neg_one_pow
      · exact one_pow _
    · rw [ite_eq_left_iff.mpr fun h => absurd hod h]
      split_ifs
      · exact hod.neg_one_pow
      · exact one_pow _
  rw [Finset.prod_congr rfl fun i _ => hfib i, Finset.prod_filter]

private theorem symmDiff_pair_indicator_eq {d : ℕ} (T : Finset (Fin d)) {a b : Fin d}
    (hab : a ≠ b) (x : Fin d) :
    (if x ∈ symmDiff T {a, b} then (1 : ℤ) else 0) =
      (if x ∈ T then 1 else 0) + (if x = a then (if a ∈ T then (-1 : ℤ) else 1) else 0) +
        (if x = b then (if b ∈ T then (-1 : ℤ) else 1) else 0) := by
  by_cases hxa : x = a
  · subst hxa
    have haab : x ∈ ({x, b} : Finset (Fin d)) := Finset.mem_insert_self _ _
    by_cases haT : x ∈ T
    · have hns : x ∉ symmDiff T {x, b} := fun h => by
        rcases Finset.mem_symmDiff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact h2 haab
        · exact h2 haT
      simp only [hns, ↓reduceIte, haT, hab]
      norm_num
    · have hs' : x ∈ symmDiff T {x, b} := Finset.mem_symmDiff.mpr (Or.inr ⟨haab, haT⟩)
      simp only [hs', ↓reduceIte, haT, hab, zero_add, add_zero]
  · by_cases hxb : x = b
    · subst hxb
      have hxab : x ∈ ({a, x} : Finset (Fin d)) :=
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      by_cases hbT : x ∈ T
      · have hns : x ∉ symmDiff T {a, x} := fun h => by
          rcases Finset.mem_symmDiff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact h2 hxab
          · exact h2 hbT
        simp only [hns, ↓reduceIte, hxa, hbT, add_zero, add_neg_cancel]
      · have hs' : x ∈ symmDiff T {a, x} := Finset.mem_symmDiff.mpr (Or.inr ⟨hxab, hbT⟩)
        simp only [hs', ↓reduceIte, hxa, hbT, zero_add]
    · have hnx : x ∉ ({a, b} : Finset (Fin d)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hxa, hxb⟩
      have hiff : x ∈ symmDiff T {a, b} ↔ x ∈ T := by
        simp only [Finset.mem_symmDiff, hnx, false_and, or_false, not_false_eq_true, and_true]
      by_cases hxT : x ∈ T
      · simp only [hiff.mpr hxT, hxT, hxa, hxb, ↓reduceIte, add_zero]
      · have hns : x ∉ symmDiff T {a, b} := fun h => hxT (hiff.mp h)
        simp only [hns, hxT, hxa, hxb, ↓reduceIte, add_zero]

private theorem evenSubsets_symmDiff_mem {d : ℕ} {B T : Finset (Fin d)}
    (hT : T ∈ evenSubsets B) {a b : Fin d} (hab : a ≠ b) (ha : a ∈ B) (hb : b ∈ B) :
    symmDiff T {a, b} ∈ evenSubsets B := by
  rcases Finset.mem_filter.mp hT with ⟨hTP, hevT⟩
  have hTB : T ⊆ B := Finset.mem_powerset.mp hTP
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_symmDiff.mp hx with ⟨hxT, _⟩ | ⟨hxab, _⟩
    · exact hTB hxT
    · rcases Finset.mem_insert.mp hxab with rfl | hx1
      · exact ha
      · rw [Finset.mem_singleton.mp hx1]; exact hb
  · have hcard : ((symmDiff T {a, b}).card : ℤ) = (T.card : ℤ) +
        (if a ∈ T then (-1 : ℤ) else 1) + (if b ∈ T then (-1 : ℤ) else 1) := by
      simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      have h1 : (∑ x ∈ symmDiff T {a, b}, (1 : ℤ)) =
          ∑ x : Fin d, if x ∈ symmDiff T {a, b} then 1 else 0 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      have h2 : (∑ x ∈ T, (1 : ℤ)) = ∑ x : Fin d, if x ∈ T then 1 else 0 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [h1, h2]
      simp_rw [symmDiff_pair_indicator_eq T hab]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    obtain ⟨k, hk⟩ := hevT
    refine ⟨(symmDiff T {a, b}).card / 2, ?_⟩
    have h2 : ((symmDiff T {a, b}).card : ℤ) % 2 = 0 := by
      rw [hcard, hk]
      by_cases haT : a ∈ T <;> by_cases hbT : b ∈ T <;>
        simp only [haT, hbT, ↓reduceIte] <;> omega
    omega

private theorem prod_sign_symmDiff_neg {d : ℕ} {O : Finset (Fin d)} {a b : Fin d}
    (haO : a ∈ O) (hbO : b ∉ O) (T : Finset (Fin d)) :
    (∏ i ∈ O, (if i ∈ symmDiff T {a, b} then (-1 : ℝ) else 1)) =
      -(∏ i ∈ O, (if i ∈ T then (-1 : ℝ) else 1)) := by
  have ha_split : ∀ g : Fin d → ℝ, ∏ i ∈ O, g i = g a * ∏ i ∈ O.erase a, g i := fun g =>
    (Finset.mul_prod_erase O g haO).symm
  rw [ha_split _, ha_split _]
  have hsame : (∏ i ∈ O.erase a, (if i ∈ symmDiff T {a, b} then (-1 : ℝ) else 1)) =
      ∏ i ∈ O.erase a, (if i ∈ T then (-1 : ℝ) else 1) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hia : i ≠ a := (Finset.mem_erase.mp hi).left
    have hib : i ≠ b := fun h => hbO (h ▸ (Finset.mem_erase.mp hi).right)
    have hni : i ∉ ({a, b} : Finset (Fin d)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hia, hib⟩
    simp only [Finset.mem_symmDiff, hni, false_and, or_false, not_false_eq_true, and_true]
  have hhead : (if a ∈ symmDiff T {a, b} then (-1 : ℝ) else 1) =
      -(if a ∈ T then (-1 : ℝ) else 1) := by
    have haab : a ∈ ({a, b} : Finset (Fin d)) := Finset.mem_insert_self _ _
    by_cases haT : a ∈ T
    · have hns : a ∉ symmDiff T {a, b} := fun h => by
        rcases Finset.mem_symmDiff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact h2 haab
        · exact h2 haT
      simp only [hns, haT, ↓reduceIte]
      norm_num
    · have hs' : a ∈ symmDiff T {a, b} := Finset.mem_symmDiff.mpr (Or.inr ⟨haab, haT⟩)
      simp only [hs', haT, ↓reduceIte]
  rw [hsame, hhead]
  ring

private theorem sum_evenSubsets_prod_sign {d : ℕ} {B O : Finset (Fin d)} (hB : B.card = 8)
    (hOB : O ⊆ B) :
    (∑ T ∈ evenSubsets B, ∏ i ∈ O, (if i ∈ T then (-1 : ℝ) else 1)) =
      if O = ∅ ∨ O = B then (128 : ℝ) else 0 := by
  by_cases hOE : O = ∅ ∨ O = B
  · rw [ite_eq_left_iff.mpr fun h => absurd hOE h]
    have hconst : ∀ T ∈ evenSubsets B, (∏ i ∈ O, (if i ∈ T then (-1 : ℝ) else 1)) = 1 :=
      fun T hT => by
        rcases Finset.mem_filter.mp hT with ⟨hTP, hevT⟩
        have hTB : T ⊆ B := Finset.mem_powerset.mp hTP
        rcases hOE with rfl | hOB_eq
        · exact Finset.prod_empty
        · subst hOB_eq
          have heq : (∏ i ∈ O, (if i ∈ T then (-1 : ℝ) else 1)) = (-1 : ℝ) ^ T.card := by
            rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, one_pow, mul_one,
              Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hTB]
          rw [heq]
          exact hevT.neg_one_pow
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one,
      evenSubsets_card (Finset.card_pos.mp (by omega)), hB]
    norm_num
  · rw [ite_eq_right_iff.mpr fun h => absurd h hOE]
    have hneO : O.Nonempty := Finset.ne_empty_iff_nonempty.mp fun h => hOE (Or.inl h)
    have hneBO : (B \ O).Nonempty := Finset.ne_empty_iff_nonempty.mp fun h =>
      hOE (Or.inr (Finset.eq_of_subset_of_card_le hOB
        (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp h))))
    obtain ⟨a, haO⟩ := hneO
    obtain ⟨b, hbBO⟩ := hneBO
    have haB : a ∈ B := hOB haO
    have hbB : b ∈ B := (Finset.mem_sdiff.mp hbBO).left
    have hbO : b ∉ O := (Finset.mem_sdiff.mp hbBO).right
    have hab : a ≠ b := fun h => hbO (h ▸ haO)
    have hsum_neg : (∑ T ∈ evenSubsets B, ∏ i ∈ O, (if i ∈ T then (-1 : ℝ) else 1)) =
        -(∑ T ∈ evenSubsets B, ∏ i ∈ O, (if i ∈ T then (-1 : ℝ) else 1)) := by
      conv_lhs =>
        rw [← Finset.sum_bijective (fun T => symmDiff T {a, b})
          ⟨fun _ _ h => by
            have := congr_arg (fun S => symmDiff S {a, b}) h
            simpa only [symmDiff_symmDiff_cancel_right] using this,
           fun T => ⟨symmDiff T {a, b}, by simp only [symmDiff_symmDiff_cancel_right]⟩⟩
          (fun _ => ⟨fun hT => evenSubsets_symmDiff_mem hT hab haB hbB,
            fun hT => by
              simpa only [symmDiff_symmDiff_cancel_right] using
                evenSubsets_symmDiff_mem hT hab haB hbB⟩)
          (fun _ _ => rfl)]
      simp_rw [prod_sign_symmDiff_neg haO hbO, Finset.sum_neg_distrib]
    linarith

/-- Coordinate-tuple product sum over all even-sign vectors `signedBlockVec α B T`. -/
theorem sum_signedBlockVec_evenSubsets {d m : ℕ} (α : ℝ) {B : Finset (Fin d)}
    (hB : B.card = 8) (f : Fin m → Fin d) :
    (∑ T ∈ evenSubsets B, ∏ t : Fin m, (signedBlockVec α B T) (f t)) =
      if (∀ t, f t ∈ B) ∧
          ((∀ i, Even (Finset.univ.filter fun t => f t = i).card) ∨
            (Finset.univ.filter fun i => Odd (Finset.univ.filter fun t => f t = i).card) = B)
      then 128 * α ^ m else 0 := by
  change _ = if (∀ t, f t ∈ B) ∧
      ((∀ i, Even (coordMult f i)) ∨ (Finset.univ.filter fun i => Odd (coordMult f i)) = B)
    then 128 * α ^ m else 0
  by_cases hfB : ∀ t, f t ∈ B
  · have hsum_prod : (∑ T ∈ evenSubsets B, ∏ t : Fin m, (signedBlockVec α B T) (f t)) =
        α ^ m * ∑ T ∈ evenSubsets B,
          ∏ i ∈ Finset.univ.filter fun i : Fin d => Odd (coordMult f i),
            (if i ∈ T then (-1 : ℝ) else 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun T _ => prod_signedBlockVec_of_subset α f hfB
    let O := Finset.univ.filter fun i : Fin d => Odd (coordMult f i)
    have hOB : O ⊆ B := fun i hi => by
      have hod : Odd (coordMult f i) := (Finset.mem_filter.mp hi).right
      have hpos : 0 < coordMult f i := by obtain ⟨k, hk⟩ := hod; omega
      obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
      have hft : f t = i := (Finset.mem_filter.mp ht).right
      exact hft ▸ hfB t
    have hO_iff : O = ∅ ↔ ∀ i, Even (coordMult f i) := by
      simp only [O, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies,
        Nat.not_odd_iff_even]
    rw [hsum_prod, sum_evenSubsets_prod_sign hB hOB]
    simp_rw [hO_iff]
    by_cases hcond : (∀ i, Even (coordMult f i)) ∨ O = B
    · have hc2 : (∀ t, f t ∈ B) ∧ ((∀ i, Even (coordMult f i)) ∨ O = B) := ⟨hfB, hcond⟩
      rw [ite_eq_left_iff.mpr fun h => absurd hcond h,
        ite_eq_left_iff.mpr fun h => absurd hc2 h]
      ring
    · have hc2 : ¬ ((∀ t, f t ∈ B) ∧ ((∀ i, Even (coordMult f i)) ∨ O = B)) :=
        fun h => hcond h.right
      rw [ite_eq_right_iff.mpr fun h => absurd h hcond,
        ite_eq_right_iff.mpr fun h => absurd h hc2, mul_zero]
  · have hnot : ¬ ((∀ t, f t ∈ B) ∧ ((∀ i, Even (coordMult f i)) ∨
        (Finset.univ.filter fun i => Odd (coordMult f i)) = B)) := fun h => hfB h.left
    rw [ite_eq_right hnot]
    refine Finset.sum_eq_zero fun T _ => ?_
    obtain ⟨t₀, ht₀⟩ := not_forall.mp hfB
    exact Finset.prod_eq_zero (Finset.mem_univ t₀) (by simp only [signedBlockVec, ht₀, ↓reduceIte])

private theorem count_lt_pairs_one {d : ℕ} (x : Fin d) :
    (Finset.univ.filter fun p : Fin d × Fin d =>
      match p with | (a, b) => a < b ∧ ({x} : Finset (Fin d)) ⊆ {a, b}).card = d - 1 := by
  have hbij : (Finset.univ.erase x).card = (Finset.univ.filter fun p : Fin d × Fin d =>
      match p with | (a, b) => a < b ∧ ({x} : Finset (Fin d)) ⊆ {a, b}).card := by
    refine Finset.card_bij (fun j _ => if j < x then (j, x) else (x, j)) ?_ ?_ ?_
    · intro j hj
      have hjx : j ≠ x := (Finset.mem_erase.mp hj).left
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases lt_trichotomy j x with hlt | heq | hgt
      · simp only [hlt, ↓reduceIte, Finset.singleton_subset_iff, Finset.mem_insert,
          Finset.mem_singleton, or_true, and_self]
      · exact absurd heq hjx
      · have hnot : ¬ j < x := not_lt.mpr hgt.le
        simp only [hnot, ↓reduceIte, hgt, Finset.singleton_subset_iff, Finset.mem_insert,
          Finset.mem_singleton, true_or, and_self]
    · intro j₁ hj₁ j₂ hj₂ heq
      have hj₁x : j₁ ≠ x := (Finset.mem_erase.mp hj₁).left
      have hj₂x : j₂ ≠ x := (Finset.mem_erase.mp hj₂).left
      have recover : ∀ j, j ≠ x →
          (if (if j < x then (j, x) else (x, j)).fst = x
           then (if j < x then (j, x) else (x, j)).snd
           else (if j < x then (j, x) else (x, j)).fst) = j := fun j hj => by
        by_cases h : j < x
        · simp only [h, ↓reduceIte, hj]
        · simp only [h, ↓reduceIte]
      rw [← recover j₁ hj₁x, heq, recover j₂ hj₂x]
    · intro p hp
      rcases p with ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.singleton_subset_iff,
        Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with ⟨hab, rfl | rfl⟩
      · refine ⟨b, Finset.mem_erase.mpr ⟨hab.ne', Finset.mem_univ _⟩, ?_⟩
        simp only [not_lt.mpr hab.le, ↓reduceIte]
      · refine ⟨a, Finset.mem_erase.mpr ⟨hab.ne, Finset.mem_univ _⟩, ?_⟩
        simp only [hab, ↓reduceIte]
  rw [← hbij, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]

private theorem count_lt_pairs_superset {d : ℕ} (S : Finset (Fin d)) (hne : S.Nonempty) :
    (Finset.univ.filter fun p : Fin d × Fin d =>
      match p with | (a, b) => a < b ∧ S ⊆ ({a, b} : Finset (Fin d))).card =
      if S.card = 1 then d - 1 else if S.card = 2 then 1 else 0 := by
  by_cases h1 : S.card = 1
  · rw [ite_eq_left_iff.mpr fun h => absurd h1 h]
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
    exact count_lt_pairs_one x
  · rw [ite_eq_right_iff.mpr fun h => absurd h h1]
    by_cases h2 : S.card = 2
    · rw [ite_eq_left_iff.mpr fun h => absurd h2 h]
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h2
      let lo := if x < y then x else y
      let hi := if x < y then y else x
      have hlohi : lo < hi := by
        rcases lt_trichotomy x y with h | h | h
        · simp only [lo, hi, h, ↓reduceIte]
        · exact absurd h hxy
        · simp only [lo, hi, not_lt.mpr h.le, ↓reduceIte, h]
      have hS_eq : ({x, y} : Finset (Fin d)) = {lo, hi} := by
        by_cases h : x < y
        · simp only [lo, hi, h, ↓reduceIte]
        · simp only [lo, hi, h, ↓reduceIte, Finset.pair_comm]
      have huniq : (Finset.univ.filter fun p : Fin d × Fin d =>
          match p with | (a, b) => a < b ∧ ({x, y} : Finset (Fin d)) ⊆ {a, b}) = {(lo, hi)} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hS_eq]
        constructor
        · rintro ⟨hab, hsub⟩
          have hcard : ({lo, hi} : Finset (Fin d)).card = 2 := Finset.card_pair hlohi.ne
          have hcard_ab : ({a, b} : Finset (Fin d)).card ≤ 2 := Finset.card_le_two
          have heq : ({lo, hi} : Finset (Fin d)) = {a, b} :=
            Finset.eq_of_subset_of_card_le hsub (by omega)
          have ha_mem : a ∈ ({lo, hi} : Finset (Fin d)) := heq.symm ▸ Finset.mem_insert_self _ _
          have hb_mem : b ∈ ({lo, hi} : Finset (Fin d)) :=
            heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
          rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl
          · exact absurd hab (lt_irrefl _)
          · rfl
          · exact absurd (hlohi.trans hab) (lt_irrefl _)
          · exact absurd hab (lt_irrefl _)
        · rintro ⟨rfl, rfl⟩; exact ⟨hlohi, Finset.Subset.rfl⟩
      rw [huniq, Finset.card_singleton]
    · rw [ite_eq_right_iff.mpr fun h => absurd h h2]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ⟨a, b⟩ _ ⟨_, hsub⟩
      have hle : S.card ≤ 2 := (Finset.card_le_card hsub).trans Finset.card_le_two
      have hpos : 0 < S.card := Finset.card_pos.mpr hne
      omega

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
  have hg_eq : ∀ s₁ s₂ : ℝ, g s₁ s₂ = s₁ ^ coordMult f i * s₂ ^ coordMult f j := fun s₁ s₂ => by
    have hterm : ∀ t : Fin m, (dTypeVec i j s₁ s₂) (f t) = if f t = i then s₁ else s₂ :=
      fun t => by rcases hcoord t with h | h <;>
        simp only [dTypeVec, h, hij.ne, hij.ne', ↓reduceIte, add_zero, zero_add]
    have hfj : (Finset.univ.filter fun t : Fin m => ¬ f t = i) =
        Finset.univ.filter fun t => f t = j := Finset.ext fun t => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => (hcoord t).resolve_left h, fun h h' => hij.ne (h'.symm.trans h)⟩
    simp only [g, hterm, Finset.prod_ite, Finset.prod_const, coordMult, hfj]
  have hsum_deg : coordMult f i + coordMult f j = m := by
    have hun : (Finset.univ.filter fun t : Fin m => f t = i) ∪
        (Finset.univ.filter fun t : Fin m => f t = j) = Finset.univ := Finset.ext fun t => by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact hcoord t
    unfold coordMult
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun t _ h1 h2 =>
      hij.ne (h1.symm.trans h2)), hun, Finset.card_univ, Fintype.card_fin]
  have hev_iff : (∀ r, Even (coordMult f r)) ↔ Even (coordMult f i) ∧ Even (coordMult f j) :=
    ⟨fun h => ⟨h i, h j⟩, fun ⟨hi, hj⟩ r => by
      by_cases hr : r ∈ S
      · rcases Finset.mem_insert.mp (hsub hr) with rfl | h'
        · exact hi
        · rw [Finset.mem_singleton.mp h']
          exact hj
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hr
        rw [hr]
        exact Even.zero⟩
  have hpair : ∀ n : ℕ, (-c) ^ n + c ^ n = if Even n then 2 * c ^ n else 0 := fun n => by
    rcases Nat.even_or_odd n with h | h
    · rw [ite_eq_left h, h.neg_pow]
      ring
    · rw [ite_eq_right (Nat.not_even_iff_odd.mpr h), h.neg_pow]
      ring
  have hfact : g (-c) (-c) + g (-c) c + g c (-c) + g c c =
      ((-c) ^ coordMult f i + c ^ coordMult f i) *
        ((-c) ^ coordMult f j + c ^ coordMult f j) := by
    rw [hg_eq, hg_eq, hg_eq, hg_eq]
    ring
  rw [hfact, hpair, hpair]
  by_cases hev : ∀ r, Even (coordMult f r)
  · have hij_ev := hev_iff.mp hev
    have hpow : 2 * c ^ coordMult f i * (2 * c ^ coordMult f j) =
        4 * c ^ (coordMult f i + coordMult f j) := by
      rw [pow_add]
      ring
    rw [ite_eq_left hij_ev.left, ite_eq_left hij_ev.right, ite_eq_left hev, hpow, hsum_deg]
  · have hnot : ¬ (Even (coordMult f i) ∧ Even (coordMult f j)) := fun h => hev (hev_iff.mpr h)
    rw [ite_eq_right hev]
    by_cases hi : Even (coordMult f i)
    · rw [ite_eq_left hi, ite_eq_right fun hj => hnot ⟨hi, hj⟩, mul_zero]
    · rw [ite_eq_right hi, zero_mul]

private theorem dTypePair_sum {d m : ℕ} (c : ℝ) (f : Fin m → Fin d) {i j : Fin d}
    (hij : i < j) :
    let g := fun s₁ s₂ : ℝ => ∏ t : Fin m, (dTypeVec i j s₁ s₂) (f t)
    g (-c) (-c) + g (-c) c + g c (-c) + g c c =
      if (Finset.univ.filter fun r : Fin d => 0 < coordMult f r) ⊆ ({i, j} : Finset (Fin d)) ∧
          ∀ r : Fin d, Even (coordMult f r) then
        4 * c ^ m
      else 0 := by
  intro g
  set S := Finset.univ.filter fun r : Fin d => 0 < coordMult f r
  by_cases hsub : S ⊆ {i, j}
  · rw [dTypePair_sum_of_subset c f hij hsub]
    by_cases hev : ∀ r : Fin d, Even (coordMult f r)
    · rw [ite_eq_left hev, ite_eq_left ⟨hsub, hev⟩]
    · rw [ite_eq_right hev, ite_eq_right fun h => hev h.right]
  · have hzero : ∀ s₁ s₂ : ℝ, g s₁ s₂ = 0 := fun s₁ s₂ => by
      obtain ⟨r, hrS, hr_not⟩ := Finset.not_subset.mp hsub
      obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp (Finset.mem_filter.mp hrS).right
      have hri : r ≠ i := fun h => hr_not (h ▸ Finset.mem_insert_self _ _)
      have hrj : r ≠ j :=
        fun h => hr_not (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      exact Finset.prod_eq_zero (Finset.mem_univ t₀) (by
        simp only [dTypeVec, (Finset.mem_filter.mp ht₀).right, hri, hrj, ↓reduceIte, add_zero])
    rw [hzero, hzero, hzero, hzero, add_zero, add_zero, add_zero]
    rw [ite_eq_right (fun h : S ⊆ {i, j} ∧ ∀ r, Even (coordMult f r) => hsub h.left)]

/-- General coordinate-tuple evaluation over `dTypeRoots d c` for any positive even degree. -/
theorem sum_dTypeRoots_tuple {d k : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc : c ≠ 0)
    (f : Fin (2 * k) → Fin d) :
    (∑ v ∈ dTypeRoots d c, ∏ t : Fin (2 * k), v (f t)) =
      if ∀ i : Fin d, Even ((Finset.univ.filter fun t => f t = i).card) then
        let S := Finset.univ.filter fun i : Fin d =>
          0 < (Finset.univ.filter fun t => f t = i).card
        if S.card = 1 then 4 * ((d : ℝ) - 1) * c ^ (2 * k)
        else if S.card = 2 then 4 * c ^ (2 * k)
        else 0
      else 0 := by
  change (∑ v ∈ dTypeRoots d c, _) = if ∀ i : Fin d, Even (coordMult f i) then
      let S := Finset.univ.filter fun i : Fin d => 0 < coordMult f i
      if S.card = 1 then 4 * ((d : ℝ) - 1) * c ^ (2 * k)
      else if S.card = 2 then 4 * c ^ (2 * k) else 0 else 0
  rw [sum_dTypeRoots hc]
  let S := Finset.univ.filter fun i : Fin d => 0 < coordMult f i
  have hS_ne : S.Nonempty := ⟨f ⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Finset.card_pos.mpr ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩⟩
  have hterm : ∀ i j : Fin d,
      (if i < j then
        (∏ t : Fin (2 * k), (dTypeVec i j (-c) (-c)) (f t)) +
          (∏ t : Fin (2 * k), (dTypeVec i j (-c) c) (f t)) +
          (∏ t : Fin (2 * k), (dTypeVec i j c (-c)) (f t)) +
          (∏ t : Fin (2 * k), (dTypeVec i j c c) (f t)) else 0) =
      if i < j ∧ S ⊆ {i, j} ∧ ∀ r, Even (coordMult f r) then 4 * c ^ (2 * k) else 0 :=
    fun i j => by
      by_cases hij : i < j
      · rw [ite_eq_left hij]
        have hd := dTypePair_sum c f hij
        dsimp only at hd
        rw [hd]
        by_cases hcnd : S ⊆ {i, j} ∧ ∀ r, Even (coordMult f r)
        · rw [ite_eq_left hcnd, ite_eq_left ⟨hij, hcnd⟩]
        · rw [ite_eq_right hcnd, ite_eq_right fun h => hcnd h.right]
      · rw [ite_eq_right hij, ite_eq_right fun h => hij h.left]
  simp_rw [hterm]
  by_cases hev : ∀ i : Fin d, Even (coordMult f i)
  · rw [ite_eq_left hev]
    have hsum : (∑ i : Fin d, ∑ j : Fin d,
        if i < j ∧ S ⊆ {i, j} ∧ ∀ r, Even (coordMult f r) then 4 * c ^ (2 * k) else 0) =
        ((Finset.univ.filter fun p : Fin d × Fin d =>
          match p with | (a, b) => a < b ∧ S ⊆ ({a, b} : Finset (Fin d))).card : ℝ) *
          (4 * c ^ (2 * k)) := by
      rw [← Finset.sum_product']
      simp only [Finset.univ_product_univ]
      rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero]
      congr 3; ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨ha, hs, _⟩ => ⟨ha, hs⟩, fun ⟨ha, hs⟩ => ⟨ha, hs, hev⟩⟩
    rw [hsum, count_lt_pairs_superset S hS_ne]
    by_cases h1 : S.card = 1
    · rw [ite_eq_left h1, ite_eq_left h1, Nat.cast_sub (Fin.pos hS_ne.choose), Nat.cast_one]
      ring
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : S.card = 2 <;> [rw [ite_eq_left h2, ite_eq_left h2];
        rw [ite_eq_right h2, ite_eq_right h2]] <;> norm_num
  · rw [ite_eq_right hev]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
      ite_eq_right fun h => hev h.right.right

/-- Even-cardinality `±α` block sign shell supported on a block family `ℬ`. -/
@[expose] noncomputable def blockSignShell {d : ℕ} (ℬ : Finset (Finset (Fin d))) (α : ℝ) :
    Finset (EuclideanSpace ℝ (Fin d)) :=
  open Classical in ℬ.biUnion fun B => (evenSubsets B).image (signedBlockVec α B)

theorem mem_blockSignShell_iff {d : ℕ} {ℬ : Finset (Finset (Fin d))} {α : ℝ}
    {v : EuclideanSpace ℝ (Fin d)} :
    v ∈ blockSignShell ℬ α ↔ ∃ B ∈ ℬ, ∃ T ∈ evenSubsets B, signedBlockVec α B T = v := by
  classical
  simp only [blockSignShell, Finset.mem_biUnion, Finset.mem_image]

theorem blockSignShell_card {d : ℕ} {ℬ : Finset (Finset (Fin d))} {α : ℝ} (hα : α ≠ 0)
    (hcard : ∀ B ∈ ℬ, B.card = 8) :
    (blockSignShell ℬ α).card = 128 * ℬ.card := by
  classical
  rw [blockSignShell, Finset.card_biUnion]
  · have hterm : ∀ B ∈ ℬ, ((evenSubsets B).image (signedBlockVec α B)).card = 128 :=
      fun B hB => by
        rw [Finset.card_image_of_injOn]
        · rw [evenSubsets_card (Finset.card_pos.mp (by rw [hcard B hB]; omega)), hcard B hB]
          norm_num
        · intro T₁ hT₁ T₂ hT₂ heq
          exact (signedBlockVec_inj hα (Finset.mem_powerset.mp (Finset.mem_filter.mp hT₁).left)
            (Finset.mem_powerset.mp (Finset.mem_filter.mp hT₂).left) heq).right
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  · intro B₁ _ B₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro v hv₁ hv₂
    rcases Finset.mem_image.mp hv₁ with ⟨T₁, hT₁, rfl⟩
    rcases Finset.mem_image.mp hv₂ with ⟨T₂, hT₂, heq⟩
    have hB := (signedBlockVec_inj hα (Finset.mem_powerset.mp (Finset.mem_filter.mp hT₁).left)
      (Finset.mem_powerset.mp (Finset.mem_filter.mp hT₂).left) heq.symm).left
    exact hne hB

theorem mem_blockSignShell_norm {d : ℕ} {ℬ : Finset (Finset (Fin d))} {α : ℝ} (hα : 0 ≤ α)
    (hcard : ∀ B ∈ ℬ, B.card = 8) {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ blockSignShell ℬ α) :
    ‖v‖ = Real.sqrt 8 * α := by
  rcases mem_blockSignShell_iff.mp hv with ⟨B, hB, _, _, rfl⟩
  exact norm_signedBlockVec hα (hcard B hB)

theorem blockSignShell_neg_mem {d : ℕ} {ℬ : Finset (Finset (Fin d))} {α : ℝ}
    (hcard : ∀ B ∈ ℬ, B.card = 8) {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ blockSignShell ℬ α) :
    -v ∈ blockSignShell ℬ α := by
  rcases mem_blockSignShell_iff.mp hv with ⟨B, hB, T, hT, rfl⟩
  rw [signedBlockVec_neg]
  refine mem_blockSignShell_iff.mpr ⟨B, hB, B \ T, ?_, rfl⟩
  rcases Finset.mem_filter.mp hT with ⟨hTP, hevT⟩
  have hTB : T ⊆ B := Finset.mem_powerset.mp hTP
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, ?_⟩
  rw [Finset.card_sdiff_of_subset hTB, hcard B hB]
  obtain ⟨k, hk⟩ := hevT
  exact ⟨4 - k, by omega⟩

theorem disjoint_dTypeRoots_blockSignShell {d : ℕ} (ℬ : Finset (Finset (Fin d))) {c α : ℝ}
    (hlt : |α| < |c|) : Disjoint (dTypeRoots d c) (blockSignShell ℬ α) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  rcases mem_dTypeRoots_iff.mp hv₁ with ⟨i, j, hij, b₁, _, rfl⟩
  rcases mem_blockSignShell_iff.mp hv₂ with ⟨B, _, T, _, heq⟩
  have hi : (dTypeVec i j (signVal b₁ * c) (signVal _ * c)) i =
      (signedBlockVec α B T) i :=
    congr_arg (fun w : EuclideanSpace ℝ (Fin d) => w i) heq.symm
  simp only [dTypeVec, hij.ne, ↓reduceIte, add_zero, signedBlockVec] at hi
  have h1 : |signVal b₁ * c| = |c| := by
    cases b₁ <;>
      simp only [signVal_false, signVal_true, one_mul, neg_one_mul, abs_neg]
  have h2 : |(if i ∈ B then (if i ∈ T then -α else α) else 0)| ≤ |α| := by
    split_ifs <;> simp only [abs_neg, abs_zero, abs_nonneg, le_refl]
  linarith [congr_arg abs hi]

theorem dTypeRoots_neg_mem {d : ℕ} {c : ℝ} {v : EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ dTypeRoots d c) : -v ∈ dTypeRoots d c := by
  rcases mem_dTypeRoots_iff.mp hv with ⟨i, j, hij, b₁, b₂, rfl⟩
  refine mem_dTypeRoots_iff.mpr ⟨i, j, hij, !b₁, !b₂, ?_⟩
  ext k
  simp only [PiLp.neg_apply, dTypeVec]
  cases b₁ <;> cases b₂ <;> simp only [Bool.not_false, Bool.not_true, signVal_false,
    signVal_true] <;> split_ifs <;> ring

/-- Splitting a sum over `blockSignShell ℬ α` into block sums over `evenSubsets B`. -/
theorem sum_blockSignShell_eq {d : ℕ} (ℬ : Finset (Finset (Fin d))) (α : ℝ) (hα : α ≠ 0)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    (∑ v ∈ blockSignShell ℬ α, g v) =
      ∑ B ∈ ℬ, ∑ T ∈ evenSubsets B, g (signedBlockVec α B T) := by
  classical
  rw [blockSignShell, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun B _ => Finset.sum_image fun T₁ hT₁ T₂ hT₂ heq => ?_
    exact (signedBlockVec_inj hα (Finset.mem_powerset.mp (Finset.mem_filter.mp hT₁).left)
      (Finset.mem_powerset.mp (Finset.mem_filter.mp hT₂).left) heq).right
  · intro B₁ _ B₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro v hv₁ hv₂
    rcases Finset.mem_image.mp hv₁ with ⟨T₁, hT₁, rfl⟩
    rcases Finset.mem_image.mp hv₂ with ⟨T₂, hT₂, heq⟩
    exact hne (signedBlockVec_inj hα (Finset.mem_powerset.mp (Finset.mem_filter.mp hT₁).left)
      (Finset.mem_powerset.mp (Finset.mem_filter.mp hT₂).left) heq.symm).left

/-- Coordinate-tuple product sum over `blockSignShell ℬ α` when every block has cardinality `8`. -/
theorem sum_blockSignShell_tuple {d m : ℕ} (ℬ : Finset (Finset (Fin d))) (α : ℝ) (hα : α ≠ 0)
    (hcard : ∀ B ∈ ℬ, B.card = 8) (f : Fin m → Fin d) :
    (∑ v ∈ blockSignShell ℬ α, ∏ t : Fin m, v (f t)) =
      if ∀ i : Fin d, Even (Finset.univ.filter fun t => f t = i).card then
        let S := Finset.univ.filter fun i : Fin d =>
          0 < (Finset.univ.filter fun t => f t = i).card
        128 * α ^ m * ((ℬ.filter fun B => S ⊆ B).card : ℝ)
      else
        let O := Finset.univ.filter fun i : Fin d =>
          Odd (Finset.univ.filter fun t => f t = i).card
        if O ∈ ℬ ∧ ∀ t, f t ∈ O then 128 * α ^ m else 0 := by
  rw [sum_blockSignShell_eq ℬ α hα,
    Finset.sum_congr rfl fun B hB => sum_signedBlockVec_evenSubsets α (hcard B hB) f]
  by_cases hev : ∀ i : Fin d, Even (Finset.univ.filter fun t => f t = i).card
  · rw [ite_eq_left hev]
    have hiff : ∀ B : Finset (Fin d),
        (∀ t, f t ∈ B) ↔ (Finset.univ.filter fun i : Fin d =>
          0 < (Finset.univ.filter fun t => f t = i).card) ⊆ B := fun B =>
      ⟨fun hf i hi => by
        obtain ⟨t, ht⟩ := Finset.card_pos.mp (Finset.mem_filter.mp hi).right
        exact (Finset.mem_filter.mp ht).right ▸ hf t,
       fun hsub t => hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩)⟩
    have hsimp : ∀ B ∈ ℬ,
        (if (∀ t, f t ∈ B) ∧ ((∀ i, Even (Finset.univ.filter fun t => f t = i).card) ∨
              (Finset.univ.filter fun i => Odd (Finset.univ.filter fun t => f t = i).card) = B)
          then 128 * α ^ m else 0) =
          if (Finset.univ.filter fun i : Fin d =>
            0 < (Finset.univ.filter fun t => f t = i).card) ⊆ B then 128 * α ^ m else 0 := by
      intro B _
      by_cases hSB : (Finset.univ.filter fun i : Fin d =>
          0 < (Finset.univ.filter fun t => f t = i).card) ⊆ B
      · rw [ite_eq_left ⟨(hiff B).mpr hSB, Or.inl hev⟩, ite_eq_left hSB]
      · rw [ite_eq_right fun h => hSB ((hiff B).mp h.left), ite_eq_right hSB]
    rw [Finset.sum_congr rfl hsimp]
    simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
    ring
  · rw [ite_eq_right hev]
    set O := Finset.univ.filter fun i : Fin d => Odd (Finset.univ.filter fun t => f t = i).card
    have hOeq : ∀ B ∈ ℬ,
        (if (∀ t, f t ∈ B) ∧
            ((∀ i, Even (Finset.univ.filter fun t => f t = i).card) ∨ O = B)
          then 128 * α ^ m else 0) =
          if B = O ∧ ∀ t, f t ∈ O then 128 * α ^ m else 0 := fun B _ => by
      by_cases hBO : B = O
      · subst hBO; simp only [or_true, and_true, true_and]
      · have hn : ¬ ((∀ t, f t ∈ B) ∧
            ((∀ i, Even (Finset.univ.filter fun t => f t = i).card) ∨ O = B)) := by
          rintro ⟨_, he | he⟩
          · exact hev he
          · exact hBO he.symm
        rw [ite_eq_right hn, ite_eq_right fun h => hBO h.left]
    rw [Finset.sum_congr rfl hOeq]
    by_cases hO : O ∈ ℬ ∧ ∀ t, f t ∈ O
    · rw [ite_eq_left hO, Finset.sum_eq_single O (fun _ _ hBO => ite_eq_right fun h => hBO h.left)
        fun hno => absurd hO.left hno, ite_eq_left ⟨rfl, hO.right⟩]
    · rw [ite_eq_right hO]
      exact Finset.sum_eq_zero fun B hB => ite_eq_right fun ⟨heq, hf⟩ => hO ⟨heq ▸ hB, hf⟩

end SharedShellTuples

section BW16

private theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Canonical bijection `Fin 16 ≃ (Fin 4 → ZMod 2)` indexing coordinates of `BW_{16}` by `𝔽₂⁴`. -/
@[expose] noncomputable def fin16EquivVec4 : Fin 16 ≃ (Fin 4 → ZMod 2) :=
  (Fintype.equivFinOfCardEq (by norm_num [ZMod.card])).symm

private def basisVec4 (i : Fin 4) : Fin 4 → ZMod 2 := fun j => if j = i then 1 else 0

private theorem dotProduct_basisVec4_left (i : Fin 4) (d : Fin 4 → ZMod 2) :
    dotProduct (basisVec4 i) d = d i := by
  simp only [dotProduct, basisVec4, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

private theorem add_dotProduct_vec4 (x y d : Fin 4 → ZMod 2) :
    dotProduct (x + y) d = dotProduct x d + dotProduct y d := by
  simp only [dotProduct, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem card_dotProduct_eq_eight {d : Fin 4 → ZMod 2} (hd : d ≠ 0) (b : ZMod 2) :
    (Finset.univ.filter fun x : Fin 4 → ZMod 2 => dotProduct x d = b).card = 8 := by
  have hex : ∃ i₀ : Fin 4, d i₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hd (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  have hi₀1 : d i₀ = 1 := (zmod2_cases (d i₀)).resolve_left hi₀
  let S₀ := Finset.univ.filter fun x : Fin 4 → ZMod 2 => dotProduct x d = 0
  let S₁ := Finset.univ.filter fun x : Fin 4 → ZMod 2 => dotProduct x d = 1
  have hshift : ∀ x : Fin 4 → ZMod 2,
      dotProduct (x + basisVec4 i₀) d = dotProduct x d + 1 := fun x => by
    rw [add_dotProduct_vec4, dotProduct_comm, dotProduct_basisVec4_left, hi₀1]
  have hbij : S₀.card = S₁.card := by
    refine Finset.card_bij (fun x _ => x + basisVec4 i₀) ?_ ?_ ?_
    · intro x hx
      have h0 : dotProduct x d = 0 := (Finset.mem_filter.mp hx).right
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hshift, h0, zero_add]⟩
    · intro _ _ _ _ h; exact add_right_cancel h
    · intro y hy
      refine ⟨y + basisVec4 i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have h1 : dotProduct y d = 1 := (Finset.mem_filter.mp hy).right
        rw [hshift, h1]; decide
      · funext j; simp only [Pi.add_apply]
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hun : S₀ ∪ S₁ = Finset.univ := by
    ext x; simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact zmod2_cases (dotProduct x d)
  have hdisj : Disjoint S₀ S₁ := Finset.disjoint_filter.mpr fun _ _ h0 h1 =>
    absurd (h0.symm.trans h1) (by decide)
  have htot := congr_arg Finset.card hun
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fun, ZMod.card,
    Fintype.card_fin] at htot
  rcases zmod2_cases b with rfl | rfl <;> change _ = 8
  · exact (by omega : S₀.card = 8)
  · exact (by omega : S₁.card = 8)

private theorem add_self_vec4_cancel (x y : Fin 4 → ZMod 2) : x + (x + y) = y := by
  funext j; simp only [Pi.add_apply]; rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]

private theorem exists_dotProduct_one_zero {a b : Fin 4 → ZMod 2} (ha : a ≠ 0) (hab : a ≠ b) :
    ∃ u : Fin 4 → ZMod 2, dotProduct u a = 1 ∧ dotProduct u b = 0 := by
  obtain ⟨j, hj⟩ : ∃ j : Fin 4, a j ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (funext h)
  have haj : a j = 1 := (zmod2_cases (a j)).resolve_left hj
  by_cases hbj : b j = 0
  · exact ⟨basisVec4 j, by simp [dotProduct_basisVec4_left, haj],
      by simp [dotProduct_basisVec4_left, hbj]⟩
  · have hbj1 : b j = 1 := (zmod2_cases (b j)).resolve_left hbj
    obtain ⟨k, hk⟩ : ∃ k : Fin 4, a k ≠ b k := by
      by_contra h
      push Not at h
      exact hab (funext h)
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases zmod2_cases (a k) with hak | hak <;> rcases zmod2_cases (b k) with hbk | hbk
    · exact absurd (hak.trans hbk.symm) hk
    · exact ⟨basisVec4 j + basisVec4 k,
        by simp [dotProduct_basisVec4_left, haj, hak],
        by simp [dotProduct_basisVec4_left, hbj1, hbk, h11]⟩
    · exact ⟨basisVec4 k,
        by simp [dotProduct_basisVec4_left, hak],
        by simp [dotProduct_basisVec4_left, hbk]⟩
    · exact absurd (hak.trans hbk.symm) hk

private theorem card_two_dotProduct_eq_four {d₁ d₂ : Fin 4 → ZMod 2} (h1 : d₁ ≠ 0) (h2 : d₂ ≠ 0)
    (h12 : d₁ ≠ d₂) :
    (Finset.univ.filter fun a : Fin 4 → ZMod 2 =>
      dotProduct a d₁ = 0 ∧ dotProduct a d₂ = 0).card = 4 := by
  let φ : (Fin 4 → ZMod 2) → ZMod 2 × ZMod 2 := fun a => (dotProduct a d₁, dotProduct a d₂)
  have hadd : ∀ a v, φ (a + v) = φ a + φ v := fun a v => by
    ext <;> simp only [φ, Prod.fst_add, Prod.snd_add, add_dotProduct_vec4]
  obtain ⟨u₀, hu₀₁, hu₀₂⟩ := exists_dotProduct_one_zero h1 h12
  obtain ⟨u₁, hu₁₂, hu₁₁⟩ := exists_dotProduct_one_zero h2 h12.symm
  have hu₀ : φ u₀ = (1, 0) := Prod.ext hu₀₁ hu₀₂
  have hu₁ : φ u₁ = (0, 1) := Prod.ext hu₁₁ hu₁₂
  have hfib_eq : ∀ y : ZMod 2 × ZMod 2,
      (Finset.univ.filter fun a => φ a = (0, 0)).card =
        (Finset.univ.filter fun a => φ a = y).card := fun ⟨a, b⟩ => by
    obtain ⟨v, hv⟩ : ∃ v, φ v = (a, b) := by
      rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
      · exact ⟨0, by simp [φ]⟩
      · exact ⟨u₁, hu₁⟩
      · exact ⟨u₀, hu₀⟩
      · exact ⟨u₀ + u₁, by rw [hadd, hu₀, hu₁]; ext <;> simp⟩
    refine Finset.card_bij (fun x _ => x + v)
      (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hadd, (Finset.mem_filter.mp hx).right, hv]
        ext <;> simp⟩)
      (fun _ _ _ _ h => add_right_cancel h)
      fun y hy => ⟨y + v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hadd, (Finset.mem_filter.mp hy).right, hv]
        ext <;> simp [CharTwo.add_self_eq_zero]⟩,
        funext fun j => by
          simp only [Pi.add_apply]
          rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]⟩
  have htot := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin 4 → ZMod 2))) (t := (Finset.univ : Finset (ZMod 2 × ZMod 2)))
    (f := φ) (fun _ _ => Finset.mem_univ _)
  have hsum : (∑ y : ZMod 2 × ZMod 2, (Finset.univ.filter fun a => φ a = y).card) =
      4 * (Finset.univ.filter fun a => φ a = (0, 0)).card := by
    rw [Finset.sum_congr rfl fun y _ => (hfib_eq y).symm, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, ZMod.card]
    ring
  rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at htot
  norm_num at htot
  rw [show (Finset.univ.filter fun a : Fin 4 → ZMod 2 =>
      dotProduct a d₁ = 0 ∧ dotProduct a d₂ = 0) =
      Finset.univ.filter fun a => φ a = (0, 0) from Finset.ext fun a => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, φ, Prod.mk.injEq]]
  linarith

/-- Affine hyperplane `{u ∈ 𝔽₂⁴ | p.fst ⬝ u = p.snd}` viewed as a subset of `Fin 16`. -/
@[expose] noncomputable def hyperplaneBlock (p : (Fin 4 → ZMod 2) × ZMod 2) : Finset (Fin 16) :=
  Finset.univ.filter fun u => dotProduct p.fst (fin16EquivVec4 u) = p.snd

/-- The `30` affine hyperplanes of `𝔽₂⁴` viewed as `8`-element blocks in `Fin 16`. -/
@[expose] noncomputable def bw16Blocks : Finset (Finset (Fin 16)) :=
  (Finset.univ.filter fun p : (Fin 4 → ZMod 2) × ZMod 2 => p.fst ≠ 0).image hyperplaneBlock

private theorem hyperplaneBlock_injOn :
    Set.InjOn hyperplaneBlock
      ((Finset.univ.filter fun p : (Fin 4 → ZMod 2) × ZMod 2 => p.fst ≠ 0) :
        Set ((Fin 4 → ZMod 2) × ZMod 2)) := by
  rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
  have ha₁ : a₁ ≠ 0 := (Finset.mem_filter.mp hp₁).right
  have hiff : ∀ x : Fin 4 → ZMod 2, dotProduct a₁ x = b₁ ↔ dotProduct a₂ x = b₂ := fun x => by
    have hmem := Finset.ext_iff.mp heq (fin16EquivVec4.symm x)
    simpa only [hyperplaneBlock, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.apply_symm_apply] using hmem
  have hex : ∃ i₀ : Fin 4, a₁ i₀ ≠ 0 := by by_contra h; push Not at h; exact ha₁ (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  let x₀ : Fin 4 → ZMod 2 := if b₁ = 0 then 0 else basisVec4 i₀
  have hx₀1 : dotProduct a₁ x₀ = b₁ := by
    rcases zmod2_cases b₁ with rfl | rfl
    · simp only [x₀, ↓reduceIte, dotProduct_zero]
    · simp only [x₀, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte, dotProduct_comm a₁,
        dotProduct_basisVec4_left]
      exact (zmod2_cases (a₁ i₀)).resolve_left hi₀
  have hx₀2 : dotProduct a₂ x₀ = b₂ := (hiff x₀).mp hx₀1
  have ha_eq : a₁ = a₂ := by
    funext k
    have htest := hiff (x₀ + basisVec4 k)
    rw [dotProduct_comm a₁, add_dotProduct_vec4, dotProduct_comm x₀ a₁, hx₀1,
      dotProduct_basisVec4_left, dotProduct_comm a₂, add_dotProduct_vec4, dotProduct_comm x₀ a₂,
      hx₀2, dotProduct_basisVec4_left] at htest
    rcases zmod2_cases (a₁ k) with h1 | h1 <;> rcases zmod2_cases (a₂ k) with h2 | h2
    · exact h1.trans h2.symm
    · have hc := htest.mp (by rw [h1, add_zero])
      rw [h2] at hc; exact absurd (add_left_cancel (hc.trans (add_zero b₂).symm)) (by decide)
    · have hc := htest.mpr (by rw [h2, add_zero])
      rw [h1] at hc; exact absurd (add_left_cancel (hc.trans (add_zero b₁).symm)) (by decide)
    · exact h1.trans h2.symm
  subst ha_eq
  have hb_eq : b₁ = b₂ := hx₀1.symm.trans hx₀2
  subst hb_eq; rfl

theorem bw16Blocks_card : bw16Blocks.card = 30 := by
  rw [bw16Blocks, Finset.card_image_of_injOn hyperplaneBlock_injOn]
  have hprod : (Finset.univ.filter fun p : (Fin 4 → ZMod 2) × ZMod 2 => p.fst ≠ 0) =
      (Finset.univ.filter fun a : Fin 4 → ZMod 2 => a ≠ 0) ×ˢ
        (Finset.univ : Finset (ZMod 2)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true]
  have hne : (Finset.univ.filter fun a : Fin 4 → ZMod 2 => a ≠ 0).card = 15 := by
    have heq : (Finset.univ.filter fun a : Fin 4 → ZMod 2 => a ≠ 0) = Finset.univ.erase 0 := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
        and_true]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_fin]
    norm_num
  rw [hprod, Finset.card_product, hne, Finset.card_univ, ZMod.card]

theorem card_mem_bw16Blocks {B : Finset (Fin 16)} (hB : B ∈ bw16Blocks) : B.card = 8 := by
  rcases Finset.mem_image.mp hB with ⟨⟨a, b⟩, hp, rfl⟩
  have ha : a ≠ 0 := (Finset.mem_filter.mp hp).right
  have hbij : (hyperplaneBlock (a, b)).card =
      (Finset.univ.filter fun x : Fin 4 → ZMod 2 => dotProduct x a = b).card := by
    refine Finset.card_bij (fun u _ => fin16EquivVec4 u) ?_ ?_ ?_
    · intro u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [dotProduct_comm]; exact (Finset.mem_filter.mp hu).right⟩
    · intro _ _ _ _ h; exact fin16EquivVec4.injective h
    · intro x hx
      refine ⟨fin16EquivVec4.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [dotProduct_comm, Equiv.apply_symm_apply]; exact (Finset.mem_filter.mp hx).right
      · exact Equiv.apply_symm_apply _ _
  rw [hbij, card_dotProduct_eq_eight ha b]

/-- Each point of `Fin 16` lies in exactly `15` affine hyperplane blocks of `bw16Blocks`. -/
theorem bw16Blocks_count_one (u : Fin 16) :
    (bw16Blocks.filter fun B => {u} ⊆ B).card = 15 := by
  let x := fin16EquivVec4 u
  let A := (Finset.univ : Finset (Fin 4 → ZMod 2)).erase 0
  have hbij : A.card = (bw16Blocks.filter fun B => {u} ⊆ B).card := by
    refine Finset.card_bij (fun a _ => hyperplaneBlock (a, dotProduct a x)) ?_ ?_ ?_
    · intro a ha
      have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).left
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(a, dotProduct a x),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0⟩, rfl⟩, ?_⟩
      exact Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    · intro a₁ ha₁ a₂ ha₂ heq
      have h := hyperplaneBlock_injOn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_erase.mp ha₁).left⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_erase.mp ha₂).left⟩) heq
      exact congr_arg Prod.fst h
    · intro B hB
      rcases Finset.mem_filter.mp hB with ⟨hBB, huB⟩
      rcases Finset.mem_image.mp hBB with ⟨⟨a, b⟩, hp, rfl⟩
      have hb : dotProduct a x = b := (Finset.mem_filter.mp
        (Finset.singleton_subset_iff.mp huB)).right
      exact ⟨a, Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hp).right, Finset.mem_univ _⟩,
        by rw [hb]⟩
  rw [← hbij, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
    ZMod.card, Fintype.card_fin]
  norm_num

/-- Any two distinct points of `Fin 16` lie in exactly `7` blocks of `bw16Blocks`. -/
theorem bw16Blocks_count_two {u₁ u₂ : Fin 16} (hne : u₁ ≠ u₂) :
    (bw16Blocks.filter fun B => {u₁, u₂} ⊆ B).card = 7 := by
  let x₁ := fin16EquivVec4 u₁
  let x₂ := fin16EquivVec4 u₂
  let d := x₁ + x₂
  have hd : d ≠ 0 := fun h => by
    have h12 : x₁ = x₂ := by
      have := congr_arg (fun y => x₁ + y) h
      simpa only [d, ← add_assoc, CharTwo.add_self_eq_zero, zero_add, add_zero] using this.symm
    exact hne (fin16EquivVec4.injective h12)
  let A := (Finset.univ.filter fun a : Fin 4 → ZMod 2 => dotProduct a d = 0).erase 0
  have hbij : A.card = (bw16Blocks.filter fun B => {u₁, u₂} ⊆ B).card := by
    refine Finset.card_bij (fun a _ => hyperplaneBlock (a, dotProduct a x₁)) ?_ ?_ ?_
    · intro a ha
      rcases Finset.mem_erase.mp ha with ⟨ha0, haf⟩
      have had : dotProduct a d = 0 := (Finset.mem_filter.mp haf).right
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(a, dotProduct a x₁),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0⟩, rfl⟩, ?_⟩
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      · rw [Finset.mem_singleton.mp hu']
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hx2 : x₂ = x₁ + d := by
          funext j; simp only [d, Pi.add_apply]
          rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
        change a ⬝ᵥ x₂ = a ⬝ᵥ x₁
        rw [hx2, dotProduct_comm a, add_dotProduct_vec4, dotProduct_comm x₁, dotProduct_comm d,
          had, add_zero]
    · intro a₁ ha₁ a₂ ha₂ heq
      exact congr_arg Prod.fst (hyperplaneBlock_injOn
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_erase.mp ha₁).left⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_erase.mp ha₂).left⟩) heq)
    · intro B hB
      rcases Finset.mem_filter.mp hB with ⟨hBB, hsub⟩
      rcases Finset.mem_image.mp hBB with ⟨⟨a, b⟩, hp, rfl⟩
      have ha0 : a ≠ 0 := (Finset.mem_filter.mp hp).right
      have hb1 : dotProduct a x₁ = b :=
        (Finset.mem_filter.mp (hsub (Finset.mem_insert_self _ _))).right
      have hb2 : dotProduct a x₂ = b := (Finset.mem_filter.mp
        (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))).right
      have had : dotProduct a d = 0 := by
        rw [dotProduct_comm a, add_dotProduct_vec4, dotProduct_comm x₁, dotProduct_comm x₂,
          hb1, hb2]
        rcases zmod2_cases b with rfl | rfl <;> decide
      exact ⟨a, Finset.mem_erase.mpr ⟨ha0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, had⟩⟩,
        by rw [hb1]⟩
  have h0 : (0 : Fin 4 → ZMod 2) ∈
      Finset.univ.filter fun a : Fin 4 → ZMod 2 => dotProduct a d = 0 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, zero_dotProduct _⟩
  rw [← hbij, Finset.card_erase_of_mem h0, card_dotProduct_eq_eight hd 0]

/-- Any three distinct points of `Fin 16` lie in exactly `3` blocks of `bw16Blocks`. -/
theorem bw16Blocks_count_three {u₁ u₂ u₃ : Fin 16} (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃)
    (h23 : u₂ ≠ u₃) :
    (bw16Blocks.filter fun B => {u₁, u₂, u₃} ⊆ B).card = 3 := by
  let x₁ := fin16EquivVec4 u₁
  let x₂ := fin16EquivVec4 u₂
  let x₃ := fin16EquivVec4 u₃
  let d₁ := x₁ + x₂
  let d₂ := x₁ + x₃
  have hd1 : d₁ ≠ 0 := fun h => h12 (fin16EquivVec4.injective
    ((add_self_vec4_cancel x₁ x₂).symm.trans ((show x₁ + x₂ = 0 from h) ▸ add_zero x₁)).symm)
  have hd2 : d₂ ≠ 0 := fun h => h13 (fin16EquivVec4.injective
    ((add_self_vec4_cancel x₁ x₃).symm.trans ((show x₁ + x₃ = 0 from h) ▸ add_zero x₁)).symm)
  have hd12 : d₁ ≠ d₂ := fun h => h23 (fin16EquivVec4.injective (add_left_cancel h))
  let A := (Finset.univ.filter fun a : Fin 4 → ZMod 2 =>
    dotProduct a d₁ = 0 ∧ dotProduct a d₂ = 0).erase 0
  have hbij : A.card = (bw16Blocks.filter fun B => {u₁, u₂, u₃} ⊆ B).card := by
    refine Finset.card_bij (fun a _ => hyperplaneBlock (a, dotProduct a x₁)) ?_ ?_ ?_
    · intro a ha
      rcases Finset.mem_erase.mp ha with ⟨ha0, haf⟩
      rcases (Finset.mem_filter.mp haf).right with ⟨had1, had2⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(a, dotProduct a x₁),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0⟩, rfl⟩, fun u hu => ?_⟩
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      · rcases Finset.mem_insert.mp hu' with rfl | hu''
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          change a ⬝ᵥ x₂ = a ⬝ᵥ x₁
          rw [← add_self_vec4_cancel x₁ x₂, dotProduct_comm a, add_dotProduct_vec4,
            dotProduct_comm x₁, dotProduct_comm (x₁ + x₂), had1, add_zero]
        · rw [Finset.mem_singleton.mp hu'']
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          change a ⬝ᵥ x₃ = a ⬝ᵥ x₁
          rw [← add_self_vec4_cancel x₁ x₃, dotProduct_comm a, add_dotProduct_vec4,
            dotProduct_comm x₁, dotProduct_comm (x₁ + x₃), had2, add_zero]
    · intro a₁ ha₁ a₂ ha₂ heq
      exact congr_arg Prod.fst (hyperplaneBlock_injOn
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_erase.mp ha₁).left⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_erase.mp ha₂).left⟩) heq)
    · intro B hB
      rcases Finset.mem_filter.mp hB with ⟨hBB, hsub⟩
      rcases Finset.mem_image.mp hBB with ⟨⟨a, b⟩, hp, rfl⟩
      have hb1 := (Finset.mem_filter.mp (hsub (Finset.mem_insert_self _ _))).right
      have hb2 := (Finset.mem_filter.mp
        (hsub (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))).right
      have hb3 := (Finset.mem_filter.mp (hsub
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))).right
      have hd_eq : ∀ y, a ⬝ᵥ y = b → a ⬝ᵥ (x₁ + y) = 0 := fun y hy => by
        rw [dotProduct_comm a, add_dotProduct_vec4, dotProduct_comm x₁, dotProduct_comm y, hb1, hy,
          CharTwo.add_self_eq_zero]
      exact ⟨a, Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hp).right,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd_eq x₂ hb2, hd_eq x₃ hb3⟩⟩, by rw [hb1]⟩
  have h0 : (0 : Fin 4 → ZMod 2) ∈ Finset.univ.filter fun a : Fin 4 → ZMod 2 =>
      dotProduct a d₁ = 0 ∧ dotProduct a d₂ = 0 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, zero_dotProduct _, zero_dotProduct _⟩
  rw [← hbij, Finset.card_erase_of_mem h0, card_two_dotProduct_eq_four hd1 hd2 hd12]

/-- Block-containment multiplicity for `bw16Blocks` on any nonempty `S ⊆ Fin 16` with `|S| ≤ 3`. -/
theorem bw16Blocks_superset_card {S : Finset (Fin 16)} (h1 : 1 ≤ S.card) (h3 : S.card ≤ 3) :
    (bw16Blocks.filter fun B => S ⊆ B).card =
      if S.card = 1 then 15 else if S.card = 2 then 7 else 3 := by
  interval_cases hSc : S.card
  · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hSc
    exact bw16Blocks_count_one u
  · obtain ⟨u₁, u₂, hne, rfl⟩ := Finset.card_eq_two.mp hSc
    exact bw16Blocks_count_two hne
  · obtain ⟨u₁, u₂, u₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hSc
    exact bw16Blocks_count_three h12 h13 h23

/-- Type-II minimal vectors of `BW_{16}` (`3840` vectors with support on affine hyperplanes). -/
@[expose, irreducible] noncomputable def bw16Type2 : Finset (EuclideanSpace ℝ (Fin 16)) :=
  blockSignShell bw16Blocks 1

theorem bw16Type2_card : bw16Type2.card = 3840 := by
  rw [bw16Type2, blockSignShell_card one_ne_zero fun _ hB => card_mem_bw16Blocks hB,
    bw16Blocks_card]

/-- Minimal `4320`-vector norm-`√8` shell of the Barnes–Wall lattice `BW_{16}` in `ℝ^16`. -/
@[expose, irreducible] noncomputable def bw16MinShell : Finset (EuclideanSpace ℝ (Fin 16)) :=
  open Classical in dTypeRoots 16 2 ∪ bw16Type2

private theorem disjoint_dTypeRoots_bw16Type2 : Disjoint (dTypeRoots 16 2) bw16Type2 := by
  unfold bw16Type2
  exact disjoint_dTypeRoots_blockSignShell bw16Blocks (by norm_num)

theorem bw16MinShell_card : bw16MinShell.card = 4320 := by
  classical
  unfold bw16MinShell
  rw [Finset.card_union_of_disjoint disjoint_dTypeRoots_bw16Type2,
    dTypeRoots_card (d := 16) (by norm_num), bw16Type2_card]
  decide

theorem bw16MinShell_nonempty : bw16MinShell.Nonempty :=
  Finset.card_pos.mp (by rw [bw16MinShell_card]; omega)

theorem mem_bw16MinShell_norm {v : EuclideanSpace ℝ (Fin 16)} (hv : v ∈ bw16MinShell) :
    ‖v‖ = Real.sqrt 8 := by
  classical
  unfold bw16MinShell at hv
  rw [Finset.mem_union, mem_dTypeRoots_iff] at hv
  rcases hv with ⟨i, j, hij, b₁, b₂, rfl⟩ | hv2
  · rw [norm_dTypeVec hij.ne b₁ b₂, abs_of_nonneg (by norm_num),
      ← sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (by norm_num)) (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  · unfold bw16Type2 at hv2
    rw [mem_blockSignShell_norm zero_le_one (fun _ hB => card_mem_bw16Blocks hB) hv2, mul_one]

theorem bw16MinShell_neg_mem {v : EuclideanSpace ℝ (Fin 16)} (hv : v ∈ bw16MinShell) :
    -v ∈ bw16MinShell := by
  classical
  unfold bw16MinShell at hv ⊢
  rw [Finset.mem_union, mem_dTypeRoots_iff] at hv ⊢
  rcases hv with ⟨i, j, hij, b₁, b₂, rfl⟩ | hv2
  · refine Or.inl ⟨i, j, hij, !b₁, !b₂, ?_⟩
    ext k
    simp only [PiLp.neg_apply, dTypeVec]
    cases b₁ <;> cases b₂ <;> simp only [Bool.not_false, Bool.not_true, signVal_false,
      signVal_true] <;> split_ifs <;> ring
  · unfold bw16Type2 at hv2 ⊢
    exact Or.inr (blockSignShell_neg_mem (fun _ hB => card_mem_bw16Blocks hB) hv2)

private theorem bw16Blocks_not_mem_of_odd_card_le {k : ℕ} (hk3 : k ≤ 3)
    (f : Fin (2 * k) → Fin 16) :
    (Finset.univ.filter fun i : Fin 16 =>
      Odd (Finset.univ.filter fun t => f t = i).card) ∉ bw16Blocks := by
  intro hO
  have hcard8 := card_mem_bw16Blocks hO
  set O := Finset.univ.filter fun i : Fin 16 => Odd (Finset.univ.filter fun t => f t = i).card
  have hpos : ∀ i ∈ O, 1 ≤ (Finset.univ.filter fun t => f t = i).card := fun i hi => by
    obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hi).right
    omega
  have htot : (∑ i : Fin 16, (Finset.univ.filter fun t => f t = i).card) = 2 * k := by
    have := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin (2 * k)))) (t := (Finset.univ : Finset (Fin 16)))
      (f := f) (fun _ _ => Finset.mem_univ _)
    simpa only [Finset.card_univ, Fintype.card_fin] using this.symm
  have hle : O.card ≤ 2 * k := calc
    O.card = ∑ _i ∈ O, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ ∑ i ∈ O, (Finset.univ.filter fun t => f t = i).card := Finset.sum_le_sum hpos
    _ ≤ ∑ i : Fin 16, (Finset.univ.filter fun t => f t = i).card :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ = 2 * k := htot
  omega

private theorem sum_bw16MinShell_tuple {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3)
    (f : Fin (2 * k) → Fin 16) :
    (∑ v ∈ bw16MinShell, ∏ t : Fin (2 * k), v (f t)) =
      (if k = 1 then (2160 : ℝ) else if k = 2 then 960 else 384) *
        (if ∀ i : Fin 16, Even (Finset.univ.filter fun t => f t = i).card
          then ∏ i : Fin 16, oddDoubleFact ((Finset.univ.filter fun t => f t = i).card / 2)
          else 0) := by
  classical
  unfold bw16MinShell bw16Type2
  rw [Finset.sum_union (disjoint_dTypeRoots_blockSignShell bw16Blocks (by norm_num)),
    sum_dTypeRoots_tuple hk1 (by norm_num : (2 : ℝ) ≠ 0) f,
    sum_blockSignShell_tuple bw16Blocks 1 one_ne_zero (fun _ hB => card_mem_bw16Blocks hB) f]
  by_cases hev : ∀ i : Fin 16, Even (Finset.univ.filter fun t => f t = i).card
  · rw [ite_eq_left hev, ite_eq_left hev, ite_eq_left hev]
    rcases sum_coordMult_half_of_even hev with ⟨hsum, hpos, hbounds, hprod⟩
    rcases hbounds hk1 with ⟨hS1, hSk⟩
    dsimp only
    rw [hprod, bw16Blocks_superset_card hS1 (hSk.trans hk3)]
    set S := Finset.univ.filter fun i : Fin 16 =>
      0 < (Finset.univ.filter fun t => f t = i).card
    set a : Fin 16 → ℕ := fun i => (Finset.univ.filter fun t => f t = i).card / 2
    rcases eq_or_ne k 1 with rfl | hk1'
    · have hSc : S.card = 1 := by omega
      have ha1 : ∏ i ∈ S, oddDoubleFact (a i) = 1 :=
        prod_oddDoubleFact_eq_one_of_sum_eq_card a hSc hpos hsum
      rw [hSc, ha1]
      norm_num
    · rcases eq_or_ne k 2 with rfl | hk2'
      · interval_cases hSc : S.card
        · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hSc
          have ha2 : (Finset.univ.filter fun t => f t = i₀).card / 2 = 2 := by
            simpa only [hi₀, Finset.sum_singleton] using hsum
          rw [hi₀, Finset.prod_singleton, ha2]
          norm_num [oddDoubleFact]
        · rw [prod_oddDoubleFact_eq_one_of_sum_eq_card a hSc hpos hsum]
          norm_num
      · have hk3' : k = 3 := by omega
        subst hk3'
        interval_cases hSc : S.card
        · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hSc
          have ha3 : (Finset.univ.filter fun t => f t = i₀).card / 2 = 3 := by
            simpa only [hi₀, Finset.sum_singleton] using hsum
          rw [hi₀, Finset.prod_singleton, ha3]
          norm_num [oddDoubleFact]
        · rw [prod_oddDoubleFact_eq_three_of_sum_eq_card_succ a (by omega) hpos hsum]
          norm_num
        · rw [prod_oddDoubleFact_eq_one_of_sum_eq_card a hSc hpos hsum]
          norm_num
  · rw [ite_eq_right hev, ite_eq_right hev, ite_eq_right hev, mul_zero, zero_add]
    exact ite_eq_right fun h => bw16Blocks_not_mem_of_odd_card_le hk3 f h.left

/-- **Venkov's `7`-design theorem for `BW_{16}`** ([Venkov2001], [DelsarteGoethalsSeidel1977]).
The `4320` minimal vectors of the Barnes–Wall lattice `BW_{16}` on the sphere of radius `√8` in
`ℝ^16` form a spherical `7`-design. -/
theorem isSphericalDesign_bw16MinShell : IsSphericalDesign bw16MinShell 7 := by
  let C : ℕ → ℝ := fun k => if k = 1 then 2160 else if k = 2 then 960 else 384
  refine isSphericalDesign_of_even_tuple_factor bw16MinShell bw16MinShell_nonempty (Real.sqrt 8)
    (Real.sqrt_pos.mpr (by norm_num)) (fun v hv => @mem_bw16MinShell_norm v hv)
    (fun v hv => @bw16MinShell_neg_mem v hv) C ?_ fun k hk1 hk3 f =>
      sum_bw16MinShell_tuple hk1 hk3 f
  intro k hk1 hk3
  rw [bw16MinShell_card]
  interval_cases k <;>
    simp only [C, oddDoubleFact, sphericalZonalCoeff,
      show Even (2 * 1) by decide, show Even (2 * 2) by decide, show Even (2 * 3) by decide,
      ↓reduceIte, Finset.prod_range_succ, Finset.prod_range_zero,
      show (Real.sqrt 8) ^ 2 = 8 from Real.sq_sqrt (by norm_num),
      show (Real.sqrt 8) ^ 4 = (Real.sqrt 8 ^ 2) ^ 2 by ring,
      show (Real.sqrt 8) ^ 6 = (Real.sqrt 8 ^ 2) ^ 3 by ring] <;>
    norm_num

/-- Coordinate-basis vector `e_0` moment identity and norm `1` in `ℝ^{d+1}`. -/
theorem basisZero_inner_pow {d m : ℕ} (X : Finset (EuclideanSpace ℝ (Fin (d + 1)))) :
    let u : EuclideanSpace ℝ (Fin (d + 1)) := WithLp.toLp 2 fun j => if j = 0 then 1 else 0
    ‖u‖ = 1 ∧ (∑ v ∈ X, inner ℝ u v ^ m) =
      ∑ v ∈ X, ∏ _t : Fin m, v (0 : Fin (d + 1)) := by
  intro u
  refine ⟨?_, Finset.sum_congr rfl fun v _ => ?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
    simp [u]
  · have hterm : ∀ x : Fin (d + 1),
        v x * (if x = 0 then (1 : ℝ) else 0) = if x = 0 then v 0 else 0 := fun x => by
      by_cases hx : x = 0
      · subst hx; simp only [↓reduceIte, mul_one]
      · simp only [hx, ↓reduceIte, mul_zero]
    have hin : inner ℝ u v = v 0 := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, u]
      rw [Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_ite_eq']
      exact ite_eq_left (Finset.mem_univ 0)
    simp only [hin, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Multiplicity parity and support of the constant-zero tuple on `Fin (2 * k)` (`1 ≤ k`). -/
theorem coordMult_constZero (d : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    let f₀ : Fin (2 * k) → Fin (d + 1) := fun _ => 0
    (∀ i : Fin (d + 1), Even (Finset.univ.filter fun t => f₀ t = i).card) ∧
      (Finset.univ.filter fun i : Fin (d + 1) =>
        0 < (Finset.univ.filter fun t => f₀ t = i).card) = {0} := by
  intro f₀
  have hcard : ∀ i : Fin (d + 1), (Finset.univ.filter fun t : Fin (2 * k) => f₀ t = i).card =
      if i = 0 then 2 * k else 0 := fun i => by
    by_cases hi : i = 0
    · subst hi
      rw [ite_eq_left rfl, show (Finset.univ.filter fun t : Fin (2 * k) => f₀ t = 0) = Finset.univ
        from Finset.filter_eq_self.mpr fun _ _ => rfl, Finset.card_univ, Fintype.card_fin]
    · rw [ite_eq_right hi, show (Finset.univ.filter fun t : Fin (2 * k) => f₀ t = i) = ∅ from
        Finset.filter_eq_empty_iff.mpr fun _ _ h => hi h.symm, Finset.card_empty]
  refine ⟨fun i => ?_, Finset.ext fun i => ?_⟩
  · rw [hcard i]; split_ifs
    · exact ⟨k, two_mul k⟩
    · exact Even.zero
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hcard i]
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => by omega⟩
    · exact ⟨fun hlt => absurd hlt (Nat.not_lt_zero _), fun heq => absurd heq h⟩

/-- The `4320` minimal vectors of `BW_{16}` fail to form an `8`-design (`t^* = 8`). -/
theorem not_isSphericalDesign_bw16MinShell_eight : ¬ IsSphericalDesign bw16MinShell 8 := by
  classical
  intro h8
  rcases basisZero_inner_pow (d := 15) (m := 8) bw16MinShell with ⟨hn, hlhs_eq⟩
  let u : EuclideanSpace ℝ (Fin 16) := WithLp.toLp 2 fun j => if j = 0 then 1 else 0
  have hmom := (isSphericalDesign_iff_zonalMoments h8.1 (Real.sqrt_pos.mpr (by norm_num))
    (fun v hv => @mem_bw16MinShell_norm v hv)).1 h8 8 (le_refl 8) u
  rcases coordMult_constZero 15 (by norm_num : 1 ≤ 4) with ⟨hev, hS⟩
  have hlhs_val : (∑ v ∈ bw16MinShell, ∏ _t : Fin 8, v (0 : Fin 16)) = 17280 := by
    unfold bw16MinShell bw16Type2
    rw [Finset.sum_union (disjoint_dTypeRoots_blockSignShell bw16Blocks (by norm_num)),
      sum_dTypeRoots_tuple (d := 16) (k := 4) (by norm_num) (by norm_num : (2 : ℝ) ≠ 0) _,
      sum_blockSignShell_tuple bw16Blocks 1 one_ne_zero (fun _ hB => card_mem_bw16Blocks hB) _,
      ite_eq_left hev, ite_eq_left hev]
    dsimp only
    rw [hS, Finset.card_singleton, bw16Blocks_count_one 0]
    norm_num
  rw [hlhs_eq, hlhs_val, bw16MinShell_card, hn, one_pow, mul_one] at hmom
  simp only [sphericalZonalCoeff, show Even 8 by decide, ↓reduceIte, Finset.prod_range_succ,
    Finset.prod_range_zero, show (Real.sqrt 8) ^ 8 = (Real.sqrt 8 ^ 2) ^ 4 by ring,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)] at hmom
  linarith

end BW16

section Witnesses

private example :
    (∑ v ∈ bw16MinShell, (v 0 + v 1) ^ 6) = 46080 := by
  let u : EuclideanSpace ℝ (Fin 16) := dTypeVec (0 : Fin 16) 1 (signVal false * 1)
    (signVal false * 1)
  have h01 : (0 : Fin 16) ≠ 1 := by decide
  have hmom := (isSphericalDesign_iff_zonalMoments bw16MinShell_nonempty
    (Real.sqrt_pos.mpr (by norm_num)) (fun _ hv => mem_bw16MinShell_norm hv)).1
    isSphericalDesign_bw16MinShell 6 (by norm_num) u
  have hinner : ∀ v : EuclideanSpace ℝ (Fin 16), v 0 + v 1 = inner ℝ u v := fun v => by
    dsimp only [u]
    rw [real_inner_comm, inner_dTypeVec v 0 1]
    simp [signVal]
  have hu6 : ‖u‖ ^ 6 = 8 := by
    have hu : ‖u‖ = Real.sqrt 2 := (norm_dTypeVec h01 false false).trans (by simp)
    rw [show ‖u‖ ^ 6 = (‖u‖ ^ 2) ^ 3 by ring, hu, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [Finset.sum_congr rfl fun v _ => by rw [hinner v], hmom, bw16MinShell_card, hu6]
  simp only [sphericalZonalCoeff, show Even 6 by decide, ↓reduceIte, Finset.prod_range_succ,
    Finset.prod_range_zero, show Real.sqrt 8 ^ 6 = (Real.sqrt 8 ^ 2) ^ 3 by ring,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
  norm_num

end Witnesses

end Cslib.ForMathlib.ZLattice
