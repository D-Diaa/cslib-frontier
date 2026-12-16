/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Lattice.RademacherShellAveraging
public import CslibFrontier.Foundations.Analysis.Lattice.SiegelWeilEisenstein
public import CslibFrontier.Foundations.Geometry.Euclidean.SphericalDesign
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spherical `t`-designs of classical root and unimodular lattices

This file establishes the classical spherical `t`-design theorems ([DelsarteGoethalsSeidel1977],
[Venkov2001]) for the `D_4` root lattice, the canonical `E_8` root lattice from
`CslibFrontier.Foundations.Analysis.Lattice.SiegelWeilEisenstein`, and sharp 18-dimensional
non-design / non-isotropy boundary witnesses:

* **All-shell `5`-design for `D_4` (`t^* = 6`):** Every nonempty norm shell of `d4Lattice` (`r > 0`)
  is a spherical `5`-design (`Cslib.ForMathlib.ZLattice.isSphericalDesign_d4Shell`), proved via
  signed-permutation and Hadamard-reflection (`h4Action`) invariance. Its `24`-root minimal shell
  `d4Roots` on the sphere of radius `√2` fails to be a `6`-design
  (`Cslib.ForMathlib.ZLattice.not_isSphericalDesign_d4Roots_six`).
* **All-shell `7`-design for `E_8` (`t^* = 8`):** Every nonempty norm shell of the canonical
  `Cslib.ForMathlib.ZLattice.e8Lattice` (`r > 0`) is a spherical `7`-design
  (`Cslib.ForMathlib.ZLattice.isSphericalDesign_e8Shell`), proved via permutation, even-sign
  Rademacher averaging, and block-Hadamard (`h8Action`) invariance. We also formalize the order-8
  automorphism `Cslib.ForMathlib.ZLattice.jE8Action` (`J^4 = -I`) preserving `e8Lattice`, equate
  the canonical `240`-root minimal shell `Cslib.ForMathlib.ZLattice.e8Roots` with `e8Shell (√2)`
  (`Cslib.ForMathlib.ZLattice.e8Roots_eq_e8Shell`), and show `e8Roots` breaks at `8`
  (`Cslib.ForMathlib.ZLattice.not_isSphericalDesign_e8Roots_eight`).
* **18-dimensional sharp counterexamples (`t^* = 4`, non-isotropy):** Included in the same module
  as compact (`< 210` lines) sharp boundary witnesses showing that neither spherical `3`-design
  strength nor minimal-norm `3`-design regularity carries higher shells: `shell18Min` (`36` vectors
  of norm `4`) is a `3`-design (`Cslib.ForMathlib.ZLattice.isSphericalDesign_shell18Min`) breaking
  at `4`, while `shell18Second` (`2^17` vectors supported on the first `17` coordinates) fails even
  `2`-design isotropy (`Cslib.ForMathlib.ZLattice.not_isSphericalDesign_shell18Second_two`).

## References

* P. Delsarte, J. M. Goethals, and J. J. Seidel, *Spherical codes and designs*, Geom. Dedicata 6
  (1977), no. 3, 363–388 (`DelsarteGoethalsSeidel1977`).
* B. Venkov, *Réseaux et designs sphériques*, in *Réseaux euclidiens, designs sphériques et
  formes modulaires*, Monogr. L'Enseign. Math. 37, Geneva, 2001, pp. 10–86 (`Venkov2001`).
-/

public section

namespace Cslib.ForMathlib.ZLattice

open Cslib.ForMathlib.SphericalDesign
open scoped BigOperators

private theorem norm_sq_eq_sum_sq {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    ‖u‖ ^ 2 = ∑ i : Fin d, u i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]

private theorem norm_pow_four_eq_sum_sq {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    ‖u‖ ^ 4 = (∑ i : Fin d, u i ^ 4) +
      2 * ∑ i : Fin d, ∑ j : Fin d, if i < j then u i ^ 2 * u j ^ 2 else 0 := by
  have hlt := sum_lt_symm_eq (fun i j => u i ^ 2 * u j ^ 2) (fun _ _ => by ring)
  have h4i : (∑ i : Fin d, u i ^ 2 * u i ^ 2) = ∑ i : Fin d, u i ^ 4 :=
    Finset.sum_congr rfl fun i _ => by ring
  have hsq : (∑ i : Fin d, u i ^ 2) ^ 2 = ∑ i : Fin d, ∑ j : Fin d, u i ^ 2 * u j ^ 2 := by
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  rw [show ‖u‖ ^ 4 = (‖u‖ ^ 2) ^ 2 by ring, norm_sq_eq_sum_sq u, hsq]
  linarith [hlt, h4i]

private theorem sphericalZonalCoeff_odd (d k : ℕ) (r : ℝ) :
    sphericalZonalCoeff d (2 * k + 1) r = 0 := by
  simp [sphericalZonalCoeff]

private theorem sphericalZonalCoeff_two (d : ℕ) (r : ℝ) :
    sphericalZonalCoeff d 2 r = r ^ 2 / d := by
  simp only [sphericalZonalCoeff, show Even 2 by decide, ↓reduceIte,
    Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num

private theorem sphericalZonalCoeff_four (d : ℕ) (r : ℝ) :
    sphericalZonalCoeff d 4 r = 3 * r ^ 4 / ((d : ℝ) * (d + 2)) := by
  simp only [sphericalZonalCoeff, show Even 4 by decide, ↓reduceIte,
    Finset.prod_range_succ, Finset.prod_range_zero]
  push_cast
  ring

private theorem shell_zonalMoment_odd {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))} {r : ℝ}
    (hanti : ∀ v ∈ S, -v ∈ S) (k : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    (∑ v ∈ S, inner ℝ u v ^ (2 * k + 1)) =
      sphericalZonalCoeff d (2 * k + 1) r * S.card * ‖u‖ ^ (2 * k + 1) := by
  rw [sphericalZonalCoeff_odd, zero_mul, zero_mul]
  exact sum_eq_zero_of_antipodal ⟨k, rfl⟩ hanti u

private theorem shell_zonalMoment_four_of_expansion {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))} {r : ℝ} (hd : 0 < d)
    (S4 S22 : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (h4 : (∑ v ∈ S, inner ℝ u v ^ 4) =
      S4 * (∑ i : Fin d, u i ^ 4) +
        (6 * S22) * ∑ i : Fin d, ∑ j : Fin d, if i < j then u i ^ 2 * u j ^ 2 else 0)
    (hrel : S4 = 3 * S22)
    (hsum : (d : ℝ) * (d + 2) * S4 = 3 * r ^ 4 * S.card) :
    (∑ v ∈ S, inner ℝ u v ^ 4) =
      sphericalZonalCoeff d 4 r * S.card * ‖u‖ ^ 4 := by
  have hd_ne : (d : ℝ) ≠ 0 := by positivity
  have hd2_ne : (d : ℝ) + 2 ≠ 0 := by positivity
  have hS22 : S22 = S4 / 3 := by linarith
  have hS4 : S4 = 3 * r ^ 4 * S.card / ((d : ℝ) * (d + 2)) := by
    field_simp
    linarith
  rw [h4, hS22, hS4, sphericalZonalCoeff_four, norm_pow_four_eq_sum_sq u]
  field_simp
  ring

private theorem sum_shell_ne_coord_pow_pair {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hperm : ∀ π : Equiv.Perm (Fin d), ∀ v ∈ S, permVec π v ∈ S) (a b : ℕ)
    {i₀ i₁ : Fin d} (hi₀₁ : i₀ ≠ i₁) :
    (∑ v ∈ S, ∑ i : Fin d, ∑ j : Fin d, if i ≠ j then v i ^ a * v j ^ b else 0) =
      (d : ℝ) * (d - 1) * ∑ v ∈ S, v i₀ ^ a * v i₁ ^ b := by
  rw [Finset.sum_comm]
  have hi : ∀ i : Fin d, (∑ v ∈ S, ∑ j : Fin d, if i ≠ j then v i ^ a * v j ^ b else 0) =
      ((d : ℝ) - 1) * ∑ v ∈ S, v i₀ ^ a * v i₁ ^ b := fun i => by
    rw [Finset.sum_comm]
    have hj : ∀ j : Fin d, (∑ v ∈ S, if i ≠ j then v i ^ a * v j ^ b else 0) =
        (if j = i then (0 : ℝ) else 1) * ∑ v ∈ S, v i₀ ^ a * v i₁ ^ b := fun j => by
      by_cases hij : j = i
      · simp only [hij, ne_self_iff_false, ↓reduceIte, zero_mul, Finset.sum_const_zero]
      · have hne : i ≠ j := fun h => hij h.symm
        simp only [hij, ne_eq, hne, not_false_eq_true, ↓reduceIte, one_mul,
          sum_coord_pow_pair_eq hperm a b hne hi₀₁]
    have hcnt : (∑ j : Fin d, if j = i then (0 : ℝ) else (1 : ℝ)) = (d : ℝ) - 1 := by
      have hterm : ∀ j : Fin d, (if j = i then (0 : ℝ) else (1 : ℝ)) =
          1 - if j = i then (1 : ℝ) else 0 := fun j => by
        split_ifs <;> norm_num
      simp only [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, nsmul_eq_mul, mul_one]
    simp_rw [hj, ← Finset.sum_mul, hcnt]
  simp_rw [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem shell_deg4_sum_of_relation {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    {r : ℝ} {i₀ i₁ : Fin d} (hi₀₁ : i₀ ≠ i₁) (hsph : ∀ v ∈ S, ‖v‖ = r)
    (hperm : ∀ π : Equiv.Perm (Fin d), ∀ v ∈ S, permVec π v ∈ S)
    (hrel : (∑ v ∈ S, v i₀ ^ 4) = 3 * ∑ v ∈ S, v i₀ ^ 2 * v i₁ ^ 2) :
    (d : ℝ) * (d + 2) * (∑ v ∈ S, v i₀ ^ 4) = 3 * r ^ 4 * S.card := by
  have htot : (∑ v ∈ S, (∑ i : Fin d, v i ^ 2) ^ 2) = r ^ 4 * S.card := by
    have hv : ∀ v ∈ S, (∑ i : Fin d, v i ^ 2) ^ 2 = r ^ 4 := fun v hv => by
      have hs : (∑ i : Fin d, v i ^ 2) = r ^ 2 := by
        rw [← hsph v hv, norm_sq_eq_sum_sq]
      rw [hs]
      ring
    rw [Finset.sum_congr rfl hv, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsq : ∀ v : EuclideanSpace ℝ (Fin d),
      (∑ i : Fin d, v i ^ 2) ^ 2 = (∑ i : Fin d, v i ^ 4) +
        ∑ i : Fin d, ∑ j : Fin d, if i ≠ j then v i ^ 2 * v j ^ 2 else 0 := fun v => by
    have hne := sum_ne_pair_eq (fun i => v i ^ 2) (fun j => v j ^ 2)
    have h4 : (∑ i : Fin d, v i ^ 2 * v i ^ 2) = ∑ i : Fin d, v i ^ 4 :=
      Finset.sum_congr rfl fun i _ => by ring
    linarith
  simp_rw [hsq, Finset.sum_add_distrib] at htot
  have hs4 : (∑ v ∈ S, ∑ i : Fin d, v i ^ 4) = d * ∑ v ∈ S, v i₀ ^ 4 := by
    rw [Finset.sum_comm]
    have hs : ∀ i : Fin d, (∑ v ∈ S, v i ^ 4) = ∑ v ∈ S, v i₀ ^ 4 := fun i =>
      sum_coord_pow_eq hperm 4 i i₀
    simp_rw [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hs4, sum_shell_ne_coord_pow_pair hperm 2 2 hi₀₁] at htot
  calc (d : ℝ) * (d + 2) * (∑ v ∈ S, v i₀ ^ 4)
      = 3 * ((d : ℝ) * (∑ v ∈ S, v i₀ ^ 4) +
          (d : ℝ) * ((d : ℝ) - 1) * (∑ v ∈ S, v i₀ ^ 2 * v i₁ ^ 2)) := by
        rw [hrel]
        ring
    _ = 3 * r ^ 4 * S.card := by
        rw [htot]
        ring

private theorem sum_dTypeRoots_e0_pow_even {d : ℕ} [NeZero d] {p : ℕ} (hp : Even p)
    (hp_pos : 0 < p) :
    (∑ v ∈ dTypeRoots d 1,
      inner ℝ (WithLp.toLp 2 fun k : Fin d => if k = (0 : Fin d) then (1 : ℝ) else 0) v ^ p) =
      4 * ((d : ℝ) - 1) := by
  let e₀ : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun k : Fin d => if k = (0 : Fin d) then 1 else 0
  rw [sum_dTypeRoots (d := d) one_ne_zero]
  have ht : ∀ i j : Fin d, i < j →
      inner ℝ e₀ (dTypeVec i j (-1) (-1)) ^ p + inner ℝ e₀ (dTypeVec i j (-1) 1) ^ p +
      inner ℝ e₀ (dTypeVec i j 1 (-1)) ^ p + inner ℝ e₀ (dTypeVec i j 1 1) ^ p =
      if i = 0 then 4 else 0 := fun i j hij => by
    rw [inner_dTypeVec e₀ hij.ne, inner_dTypeVec e₀ hij.ne, inner_dTypeVec e₀ hij.ne,
      inner_dTypeVec e₀ hij.ne]
    by_cases hi0 : i = 0
    · subst hi0
      have hj0 : j ≠ 0 := hij.ne'
      simp only [e₀, ↓reduceIte, hj0, mul_one, mul_zero, add_zero, hp.neg_pow, one_pow]
      norm_num
    · have hj0 : j ≠ 0 := fun hj => by
        subst hj
        exact absurd hij (Fin.not_lt_zero i)
      simp only [e₀, hi0, hj0, ↓reduceIte, mul_zero, add_zero, zero_pow hp_pos.ne']
  have hsum : (∑ i : Fin d, ∑ j : Fin d, if i < j then
      inner ℝ e₀ (dTypeVec i j (-1) (-1)) ^ p + inner ℝ e₀ (dTypeVec i j (-1) 1) ^ p +
      inner ℝ e₀ (dTypeVec i j 1 (-1)) ^ p + inner ℝ e₀ (dTypeVec i j 1 1) ^ p else 0) =
      ∑ i : Fin d, ∑ j : Fin d, if i < j then (if i = (0 : Fin d) then (4 : ℝ) else 0) else 0 :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      by_cases hij : i < j
      · simp only [hij, ↓reduceIte, ht i j hij]
      · simp only [hij, ↓reduceIte]
  rw [hsum, Finset.sum_eq_single (0 : Fin d)]
  · have hlt : ∀ j : Fin d, (if (0 : Fin d) < j then (4 : ℝ) else 0) =
        4 - if j = 0 then (4 : ℝ) else 0 := fun j => by
      by_cases hj0 : j = 0
      · subst hj0
        simp
      · have hpos : (0 : Fin d) < j :=
          Fin.lt_def.2 (Nat.pos_of_ne_zero fun h => hj0 (Fin.ext (by simp [h])))
        simp [hpos, hj0]
    simp only [↓reduceIte, hlt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, Finset.sum_ite_eq', Finset.mem_univ, nsmul_eq_mul]
    ring
  · intro i _ hi0
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [hi0, ↓reduceIte, ite_self]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

section D4Lattice

/-- The `D_4` root lattice `{x ∈ ℤ^4 | 2 ∣ ∑ i, x_i}` in `EuclideanSpace ℝ (Fin 4)`. -/
@[expose] def d4Lattice : Submodule ℤ (EuclideanSpace ℝ (Fin 4)) where
  carrier := {x | (∀ i : Fin 4, ∃ z : ℤ, x i = z) ∧ ∃ s : ℤ, ∑ i : Fin 4, x i = 2 * s}
  zero_mem' := ⟨fun _ => ⟨0, by simp only [PiLp.zero_apply, Int.cast_zero]⟩,
    ⟨0, by simp only [PiLp.zero_apply, Finset.sum_const_zero, Int.cast_zero, mul_zero]⟩⟩
  add_mem' := fun {x y} hx hy =>
    ⟨fun i => let ⟨zx, hzx⟩ := hx.1 i; let ⟨zy, hzy⟩ := hy.1 i
       ⟨zx + zy, by simp only [PiLp.add_apply, Int.cast_add, hzx, hzy]⟩,
     let ⟨sx, hsx⟩ := hx.2; let ⟨sy, hsy⟩ := hy.2
     ⟨sx + sy, by simp only [PiLp.add_apply, Finset.sum_add_distrib, Int.cast_add, hsx, hsy]; ring⟩⟩
  smul_mem' := fun c {x} hx =>
    ⟨fun i => let ⟨z, hz⟩ := hx.1 i
       ⟨c * z, by simp only [PiLp.smul_apply, zsmul_eq_mul, Int.cast_mul]; rw [hz]⟩,
     let ⟨s, hs⟩ := hx.2
     ⟨c * s, by
       simp only [PiLp.smul_apply, zsmul_eq_mul, ← Finset.mul_sum, Int.cast_mul, hs]
       ring⟩⟩

theorem mem_d4Lattice_iff {v : EuclideanSpace ℝ (Fin 4)} :
    v ∈ d4Lattice ↔ (∀ i : Fin 4, ∃ z : ℤ, v i = z) ∧ ∃ s : ℤ, ∑ i : Fin 4, v i = 2 * s :=
  Iff.rfl

/-- Finite sphere shell `{v ∈ d4Lattice | ‖v‖ = r}` for any radius `r : ℝ`. -/
@[expose] noncomputable def d4Shell (r : ℝ) : Finset (EuclideanSpace ℝ (Fin 4)) :=
  open Classical in
  let B : ℤ := ⌈r⌉
  ((Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-B) B).image
    (fun z : Fin 4 → ℤ => WithLp.toLp 2 (fun i => (z i : ℝ)))).filter
    fun v => v ∈ d4Lattice ∧ ‖v‖ = r

theorem mem_d4Shell_iff {r : ℝ} {v : EuclideanSpace ℝ (Fin 4)} :
    v ∈ d4Shell r ↔ v ∈ d4Lattice ∧ ‖v‖ = r := by
  classical
  simp only [d4Shell, Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨_, hv⟩; exact hv
  · rintro ⟨hL, hr⟩
    choose z hz using (mem_d4Lattice_iff.1 hL).1
    refine ⟨⟨z, fun i => ?_, ?_⟩, hL, hr⟩
    · have hle : |v i| ≤ ‖v‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
      rw [hr, hz i, abs_le] at hle
      have hB1 : (z i : ℝ) ≤ ⌈r⌉ := hle.2.trans (Int.le_ceil r)
      have hB2 : ((-⌈r⌉ : ℤ) : ℝ) ≤ z i := by
        rw [Int.cast_neg]
        linarith [Int.le_ceil r]
      exact ⟨Int.cast_le.1 hB2, Int.cast_le.1 hB1⟩
    · ext i; simp only [hz i]

/-- Hadamard reflection involution `H_4` in `Aut(D_4) = W(F_4)`. -/
@[expose] noncomputable def h4Action (v : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun k : Fin 4 =>
    if k = 0 then (v 0 + v 1 + v 2 + v 3) / 2
    else if k = 1 then (v 0 + v 1 - v 2 - v 3) / 2
    else if k = 2 then (v 0 - v 1 + v 2 - v 3) / 2
    else (v 0 - v 1 - v 2 + v 3) / 2

private theorem forall_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ k : Fin 4, P k := fun k => by
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private theorem piLp_ext4 {x y : EuclideanSpace ℝ (Fin 4)} (h0 : x 0 = y 0) (h1 : x 1 = y 1)
    (h2 : x 2 = y 2) (h3 : x 3 = y 3) : x = y :=
  PiLp.ext (forall_fin4 h0 h1 h2 h3)

private theorem h4Action_zero (v : EuclideanSpace ℝ (Fin 4)) :
    h4Action v 0 = (v 0 + v 1 + v 2 + v 3) / 2 := rfl

private theorem h4Action_one (v : EuclideanSpace ℝ (Fin 4)) :
    h4Action v 1 = (v 0 + v 1 - v 2 - v 3) / 2 := rfl

private theorem h4Action_two (v : EuclideanSpace ℝ (Fin 4)) :
    h4Action v 2 = (v 0 - v 1 + v 2 - v 3) / 2 := rfl

private theorem h4Action_three (v : EuclideanSpace ℝ (Fin 4)) :
    h4Action v 3 = (v 0 - v 1 - v 2 + v 3) / 2 := rfl

private theorem h4Action_inner (u v : EuclideanSpace ℝ (Fin 4)) :
    inner ℝ (h4Action u) v = inner ℝ u (h4Action v) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_four,
    h4Action_zero, h4Action_one, h4Action_two, h4Action_three]
  ring

theorem h4Action_involutive (v : EuclideanSpace ℝ (Fin 4)) : h4Action (h4Action v) = v := by
  refine piLp_ext4 ?_ ?_ ?_ ?_ <;>
    simp only [h4Action_zero, h4Action_one, h4Action_two, h4Action_three] <;> ring

theorem norm_h4Action (v : EuclideanSpace ℝ (Fin 4)) : ‖h4Action v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs, h4Action_zero, h4Action_one,
    h4Action_two, h4Action_three]
  ring

theorem h4Action_mem_d4Lattice {v : EuclideanSpace ℝ (Fin 4)} (hv : v ∈ d4Lattice) :
    h4Action v ∈ d4Lattice := by
  rw [mem_d4Lattice_iff] at hv ⊢
  choose z hz using hv.1
  rcases hv.2 with ⟨s, hs⟩
  have hzsum : (z 0 + z 1 + z 2 + z 3 : ℝ) = 2 * s := by
    simpa only [Fin.sum_univ_four, hz] using hs
  refine ⟨forall_fin4 ?_ ?_ ?_ ?_, ⟨z 0, ?_⟩⟩
  · exact ⟨s, by rw [h4Action_zero, hz 0, hz 1, hz 2, hz 3, hzsum]; push_cast; ring⟩
  · exact ⟨s - z 2 - z 3, by rw [h4Action_one, hz 0, hz 1, hz 2, hz 3]; push_cast; linarith⟩
  · exact ⟨s - z 1 - z 3, by rw [h4Action_two, hz 0, hz 1, hz 2, hz 3]; push_cast; linarith⟩
  · exact ⟨s - z 1 - z 2, by rw [h4Action_three, hz 0, hz 1, hz 2, hz 3]; push_cast; linarith⟩
  · simp only [Fin.sum_univ_four, h4Action_zero, h4Action_one, h4Action_two, h4Action_three,
      hz 0]
    ring

private theorem d4Shell_perm {r : ℝ} (π : Equiv.Perm (Fin 4)) {v : EuclideanSpace ℝ (Fin 4)}
    (hv : v ∈ d4Shell r) : permVec π v ∈ d4Shell r := by
  rw [mem_d4Shell_iff, mem_d4Lattice_iff] at hv ⊢
  refine ⟨⟨fun i => hv.1.1 (π i), ?_⟩, (norm_permVec π v).trans hv.2⟩
  rcases hv.1.2 with ⟨s, hs⟩
  exact ⟨s, by simpa only [permVec] using (Fintype.sum_equiv π _ _ fun _ => rfl).trans hs⟩

private theorem d4Shell_flipSign {r : ℝ} (σ : Fin 4 → Bool) {v : EuclideanSpace ℝ (Fin 4)}
    (hv : v ∈ d4Shell r) : flipSignVec σ v ∈ d4Shell r := by
  rw [mem_d4Shell_iff, mem_d4Lattice_iff] at hv ⊢
  choose z hz using hv.1.1
  rcases hv.1.2 with ⟨s, hs⟩
  refine ⟨⟨fun i => ?_, ?_⟩, (norm_flipSignVec σ v).trans hv.2⟩
  · cases hσ : σ i
    · exact ⟨z i, by simp only [flipSignVec, hσ, rademacherSign_false, one_mul, hz]⟩
    · exact ⟨-z i, by simp only [flipSignVec, hσ, rademacherSign_true, neg_one_mul, hz,
        Int.cast_neg]⟩
  · refine ⟨s - ∑ i : Fin 4, if σ i then z i else 0, ?_⟩
    have hdiff : ∀ i : Fin 4,
        rademacherSign (σ i) * v i = v i - (if σ i then 2 * (z i : ℝ) else 0) := fun i => by
      cases hσ : σ i
      · simp only [rademacherSign_false, one_mul, Bool.false_eq_true, ↓reduceIte, sub_zero]
      · simp only [rademacherSign_true, neg_one_mul, ↓reduceIte, hz i]; ring
    simp_rw [flipSignVec, hdiff, Finset.sum_sub_distrib, hs]
    have h2 : (∑ i : Fin 4, if σ i then 2 * (z i : ℝ) else 0) =
        2 * ((∑ i : Fin 4, if σ i then z i else 0 : ℤ) : ℝ) := by
      rw [Int.cast_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    rw [h2]; push_cast; ring

private theorem d4Shell_h4Action {r : ℝ} {v : EuclideanSpace ℝ (Fin 4)} (hv : v ∈ d4Shell r) :
    h4Action v ∈ d4Shell r := by
  rw [mem_d4Shell_iff] at hv ⊢
  exact ⟨h4Action_mem_d4Lattice hv.1, (norm_h4Action v).trans hv.2⟩

private theorem d4Shell_h4_relation {r : ℝ} :
    (∑ v ∈ d4Shell r, v 0 ^ 4) = 3 * ∑ v ∈ d4Shell r, v 0 ^ 2 * v 1 ^ 2 := by
  have h4 : ∀ u : EuclideanSpace ℝ (Fin 4),
      (∑ v ∈ d4Shell r, inner ℝ u v ^ 4) =
        (∑ v ∈ d4Shell r, v 0 ^ 4) * (∑ i : Fin 4, u i ^ 4) +
          (6 * ∑ v ∈ d4Shell r, v 0 ^ 2 * v 1 ^ 2) *
            ∑ i : Fin 4, ∑ j : Fin 4, if i < j then u i ^ 2 * u j ^ 2 else 0 :=
    sum_inner_four_of_fullSign_perm (S := d4Shell r) (by omega : 2 ≤ 4)
      d4Shell_perm d4Shell_flipSign
  let w : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 fun _ => (1 / 2 : ℝ)
  let e₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 fun k : Fin 4 => if k = 0 then 1 else 0
  have hw : h4Action w = e₀ := by
    refine piLp_ext4 ?_ ?_ ?_ ?_
    · simp only [h4Action_zero, w, e₀]; norm_num
    · simp only [h4Action_one, w, e₀]; norm_num
    · simp only [h4Action_two, w, e₀]; norm_num
    · simp only [h4Action_three, w, e₀]; norm_num
  have hinv : (∑ v ∈ d4Shell r, inner ℝ (h4Action w) v ^ 4) =
      ∑ v ∈ d4Shell r, inner ℝ w v ^ 4 :=
    Finset.sum_bij (fun v _ => h4Action v) (fun _ hv => d4Shell_h4Action hv)
      (fun _ _ _ _ h => by simpa only [h4Action_involutive] using congrArg h4Action h)
      (fun v hv => ⟨h4Action v, d4Shell_h4Action hv, h4Action_involutive v⟩)
      (fun _ _ => by rw [h4Action_inner])
  rw [hw, h4 _, h4 _] at hinv
  have hp1 : (∑ i : Fin 4, e₀ i ^ 4) = 1 := by simp [e₀]
  have hp2 : (∑ i : Fin 4, ∑ j : Fin 4, if i < j then e₀ i ^ 2 * e₀ j ^ 2 else 0) = 0 := by
    simp [e₀, Fin.sum_univ_four]
  have hq1 : (∑ i : Fin 4, w i ^ 4) = 1 / 4 := by simp [w]; norm_num
  have hq2 : (∑ i : Fin 4, ∑ j : Fin 4, if i < j then w i ^ 2 * w j ^ 2 else 0) = 3 / 8 := by
    have hid : ∀ i j : Fin 4, (if i < j then w i ^ 2 * w j ^ 2 else 0) =
        if i < j then (1 / 16 : ℝ) else 0 := fun i j => by
      by_cases hij : i < j
      · simp [w, hij]; norm_num
      · simp [hij]
    simp_rw [hid, Fin.sum_univ_four]; norm_num
  rw [hp1, hp2, hq1, hq2] at hinv
  linarith

/-- **Venkov's all-shell `5`-design theorem for `D_4`:** every nonempty sphere shell of `d4Lattice`
of positive radius is a spherical `5`-design. -/
theorem isSphericalDesign_d4Shell {r : ℝ} (hr : 0 < r) (hne : (d4Shell r).Nonempty) :
    IsSphericalDesign (d4Shell r) 5 := by
  have hsph : ∀ v ∈ d4Shell r, ‖v‖ = r := fun v hv => (mem_d4Shell_iff.1 hv).2
  have hanti : ∀ v ∈ d4Shell r, -v ∈ d4Shell r := fun v hv => by
    rw [mem_d4Shell_iff] at hv ⊢
    exact ⟨d4Lattice.neg_mem hv.1, (norm_neg v).trans hv.2⟩
  refine isSphericalDesign_iff_zonalMoments hne hr hsph |>.2 fun m hm u => ?_
  have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
  rcases hm_cases with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [sphericalZonalCoeff]
  · exact shell_zonalMoment_odd hanti 0 u
  · have h2 := sum_inner_sq_of_symm (by omega : 0 < 4) hsph d4Shell_perm
      (fun _ _ _ _ hv => d4Shell_flipSign _ hv) (by omega : 2 < 4) u
    rw [sphericalZonalCoeff_two]
    simpa using h2
  · exact shell_zonalMoment_odd hanti 1 u
  · have h4 := sum_inner_four_of_fullSign_perm (S := d4Shell r) (by omega : 2 ≤ 4)
      d4Shell_perm d4Shell_flipSign u
    have h0 : (⟨0, by omega⟩ : Fin 4) = 0 := rfl
    have h1 : (⟨1, by omega⟩ : Fin 4) = 1 := rfl
    simp only [h0, h1] at h4
    exact shell_zonalMoment_four_of_expansion (by omega : 0 < 4)
      (∑ v ∈ d4Shell r, v 0 ^ 4) (∑ v ∈ d4Shell r, v 0 ^ 2 * v 1 ^ 2) u
      h4 (d4Shell_h4_relation (r := r))
      (shell_deg4_sum_of_relation (by decide : (0 : Fin 4) ≠ 1) hsph d4Shell_perm
        (d4Shell_h4_relation (r := r)))
  · exact shell_zonalMoment_odd hanti 2 u

/-- Minimal `24`-root shell of `D_4` (`± e_i ± e_j` for `0 ≤ i < j < 4`, norm `√2`). -/
@[expose] noncomputable def d4Roots : Finset (EuclideanSpace ℝ (Fin 4)) := dTypeRoots 4 1

theorem d4Roots_card : d4Roots.card = 24 := by
  simpa only [d4Roots] using (dTypeRoots_card (d := 4) (c := 1) one_ne_zero).trans (by decide)

theorem d4Roots_eq_d4Shell : d4Roots = d4Shell (Real.sqrt 2) := by
  ext v
  rw [d4Roots, mem_d4Shell_iff, mem_d4Lattice_iff]
  constructor
  · rw [mem_dTypeRoots_iff]
    rintro ⟨i, j, hij, b₁, b₂, rfl⟩
    have hn : ‖dTypeVec i j (rademacherSign b₁ * 1) (rademacherSign b₂ * 1)‖ = Real.sqrt 2 := by
      simpa only [mul_one] using norm_dTypeVec hij.ne zero_le_one b₁ b₂
    refine ⟨⟨fun k => ⟨if k = i then (if b₁ then -1 else 1) else
        if k = j then (if b₂ then -1 else 1) else 0, by
      by_cases hki : k = i <;> by_cases hkj : k = j
      · exact absurd (hki.symm.trans hkj) hij.ne
      · cases b₁ <;> simp [dTypeVec, hki, hij.ne, rademacherSign]
      · cases b₂ <;> simp [dTypeVec, hkj, hij.ne', rademacherSign]
      · simp [dTypeVec, hki, hkj]⟩,
      ⟨(if b₁ then -1 else 1) + (if b₂ then -1 else 1) |> fun s =>
        if s = 2 then 1 else if s = -2 then -1 else 0, ?_⟩⟩, hn⟩
    · have hsum : (∑ k : Fin 4, (dTypeVec i j (rademacherSign b₁ * 1)
          (rademacherSign b₂ * 1)) k) = rademacherSign b₁ + rademacherSign b₂ := by
        simp only [dTypeVec, mul_one, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
      rw [hsum]
      cases b₁ <;> cases b₂ <;> norm_num
  · rintro ⟨hL, hn⟩
    exact mem_dTypeRoots_one_of_int_sq_eq_two hL.1 hn

/-- The `24`-root minimal shell of `D_4` is a spherical `5`-design. -/
theorem isSphericalDesign_d4Roots : IsSphericalDesign d4Roots 5 := by
  rw [d4Roots_eq_d4Shell]
  refine isSphericalDesign_d4Shell (Real.sqrt_pos.2 (by norm_num)) ?_
  rw [← d4Roots_eq_d4Shell, ← Finset.card_pos, d4Roots_card]
  omega

/-- The `24`-root minimal shell of `D_4` fails to be a spherical `6`-design (`t^* = 6`). -/
theorem not_isSphericalDesign_d4Roots_six : ¬ IsSphericalDesign d4Roots 6 := by
  intro h6
  let u : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 fun k : Fin 4 => if k = 0 then 1 else 0
  have hmom := (isSphericalDesign_iff_zonalMoments h6.1 (Real.sqrt_pos.2 (by norm_num))
    (fun v hv => (mem_d4Shell_iff.1 (d4Roots_eq_d4Shell ▸ hv)).2)).1 h6 6 (le_refl 6) u
  have hlhs : (∑ v ∈ d4Roots, inner ℝ u v ^ 6) = 12 := by
    rw [d4Roots]
    simpa [u] using (sum_dTypeRoots_e0_pow_even (d := 4) (by decide : Even 6)
      (by omega)).trans (by norm_num : 4 * ((4 : ℝ) - 1) = 12)
  have hrhs : sphericalZonalCoeff 4 6 (Real.sqrt 2) * d4Roots.card * ‖u‖ ^ 6 = 15 := by
    have hn : ‖u‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
      simp [u]
    rw [d4Roots_card, hn, one_pow, mul_one]
    simp only [sphericalZonalCoeff, show Even 6 by decide, ↓reduceIte, Finset.prod_range_succ,
      Finset.prod_range_zero, show Real.sqrt 2 ^ 6 = (Real.sqrt 2 ^ 2) ^ 3 by ring,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  linarith

end D4Lattice

section E8Lattice

/-- Finite sphere shell `{v ∈ e8Lattice | ‖v‖ = r}` for any radius `r : ℝ`. -/
@[expose] noncomputable def e8Shell (r : ℝ) : Finset (EuclideanSpace ℝ (Fin 8)) :=
  open Classical in
  let B : ℤ := ⌈2 * r⌉
  ((Fintype.piFinset fun _ : Fin 8 => Finset.Icc (-B) B).image
    (fun z : Fin 8 → ℤ => WithLp.toLp 2 (fun i => (z i : ℝ) / 2))).filter
    fun v => v ∈ e8Lattice ∧ ‖v‖ = r

theorem mem_e8Shell_iff {r : ℝ} {v : EuclideanSpace ℝ (Fin 8)} :
    v ∈ e8Shell r ↔ v ∈ e8Lattice ∧ ‖v‖ = r := by
  classical
  simp only [e8Shell, Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨_, hv⟩; exact hv
  · rintro ⟨hL, hr⟩
    rcases hL with ⟨z, hz, hpar, h4⟩
    refine ⟨⟨z, fun i => ?_, ?_⟩, ⟨z, hz, hpar, h4⟩, hr⟩
    · have hle : |v i| ≤ ‖v‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
      rw [hr, hz i, abs_le] at hle
      have hB1 : (z i : ℝ) ≤ ⌈2 * r⌉ := by linarith [Int.le_ceil (2 * r)]
      have hB2 : ((-⌈2 * r⌉ : ℤ) : ℝ) ≤ z i := by
        rw [Int.cast_neg]
        linarith [Int.le_ceil (2 * r)]
      exact ⟨Int.cast_le.1 hB2, Int.cast_le.1 hB1⟩
    · ext i
      exact (hz i).symm

/-- Isometric `ℤ[ζ_8]`-action `J_{E_8}` (`J^4 = -I`) preserving `e8Lattice`. -/
@[expose] noncomputable def jE8Action (v : EuclideanSpace ℝ (Fin 8)) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 fun k : Fin 8 =>
    if k = 0 then -v 3
    else if k = 1 then v 0
    else if k = 2 then v 1
    else if k = 3 then v 2
    else if k = 4 then -v 7
    else if k = 5 then v 4
    else if k = 6 then v 5
    else v 6

private theorem forall_fin8 {P : Fin 8 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) : ∀ k : Fin 8, P k := fun k => by
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

private theorem piLp_ext8 {x y : EuclideanSpace ℝ (Fin 8)} (h0 : x 0 = y 0) (h1 : x 1 = y 1)
    (h2 : x 2 = y 2) (h3 : x 3 = y 3) (h4 : x 4 = y 4) (h5 : x 5 = y 5)
    (h6 : x 6 = y 6) (h7 : x 7 = y 7) : x = y :=
  PiLp.ext (forall_fin8 h0 h1 h2 h3 h4 h5 h6 h7)

private theorem jE8Action_zero (v : EuclideanSpace ℝ (Fin 8)) : jE8Action v 0 = -v 3 := rfl
private theorem jE8Action_one (v : EuclideanSpace ℝ (Fin 8)) : jE8Action v 1 = v 0 := rfl
private theorem jE8Action_two (v : EuclideanSpace ℝ (Fin 8)) : jE8Action v 2 = v 1 := rfl
private theorem jE8Action_three (v : EuclideanSpace ℝ (Fin 8)) : jE8Action v 3 = v 2 := rfl
private theorem jE8Action_four (v : EuclideanSpace ℝ (Fin 8)) : jE8Action v 4 = -v 7 := rfl
private theorem jE8Action_five (v : EuclideanSpace ℝ (Fin 8)) : jE8Action v 5 = v 4 := rfl
private theorem jE8Action_six (v : EuclideanSpace ℝ (Fin 8)) : jE8Action v 6 = v 5 := rfl
private theorem jE8Action_seven (v : EuclideanSpace ℝ (Fin 8)) : jE8Action v 7 = v 6 := rfl

theorem jE8Action_pow_four (v : EuclideanSpace ℝ (Fin 8)) :
    jE8Action^[4] v = -v := by
  refine piLp_ext8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
      PiLp.neg_apply, jE8Action_zero, jE8Action_one, jE8Action_two, jE8Action_three,
      jE8Action_four, jE8Action_five, jE8Action_six, jE8Action_seven]

theorem norm_jE8Action (v : EuclideanSpace ℝ (Fin 8)) : ‖jE8Action v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_eight, Real.norm_eq_abs, sq_abs, jE8Action_zero, jE8Action_one,
    jE8Action_two, jE8Action_three, jE8Action_four, jE8Action_five, jE8Action_six, jE8Action_seven]
  ring

theorem jE8Action_mem_e8Lattice {v : EuclideanSpace ℝ (Fin 8)} (hv : v ∈ e8Lattice) :
    jE8Action v ∈ e8Lattice := by
  rcases hv with ⟨y, hy, hpar, ⟨q, hq⟩⟩
  let y' : Fin 8 → ℤ := fun k => match k with
    | ⟨0, _⟩ => -y 3
    | ⟨1, _⟩ => y 0
    | ⟨2, _⟩ => y 1
    | ⟨3, _⟩ => y 2
    | ⟨4, _⟩ => -y 7
    | ⟨5, _⟩ => y 4
    | ⟨6, _⟩ => y 5
    | ⟨7, _⟩ => y 6
  refine ⟨y', fun k => ?_, ?_, ?_⟩
  · fin_cases k <;> simp [jE8Action, y', hy, neg_div]
  · rcases hpar with h | h
    · exact Or.inl fun k => by fin_cases k <;> simp [y', h]
    · exact Or.inr fun k => by
        fin_cases k
        · exact (h 3).neg
        · exact h 0
        · exact h 1
        · exact h 2
        · exact (h 7).neg
        · exact h 4
        · exact h 5
        · exact h 6
  · suffices h2 : 2 ∣ y 3 + y 7 by
      rcases h2 with ⟨t, ht⟩
      refine ⟨q - t, ?_⟩
      simp only [Fin.sum_univ_eight] at hq ⊢
      dsimp only [y']
      linarith
    rcases hpar with h | h
    · rcases h 3 with ⟨a, ha⟩
      rcases h 7 with ⟨b, hb⟩
      exact ⟨a + b, by linarith⟩
    · rcases h 3 with ⟨a, ha⟩
      rcases h 7 with ⟨b, hb⟩
      exact ⟨a + b + 1, by linarith⟩

/-- Block-Hadamard involution `H_8 = diag(H_4, H_4)` in `Aut(E_8)`. -/
@[expose] noncomputable def h8Action (v : EuclideanSpace ℝ (Fin 8)) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 fun k : Fin 8 =>
    if k = 0 then (v 0 + v 1 + v 2 + v 3) / 2
    else if k = 1 then (v 0 + v 1 - v 2 - v 3) / 2
    else if k = 2 then (v 0 - v 1 + v 2 - v 3) / 2
    else if k = 3 then (v 0 - v 1 - v 2 + v 3) / 2
    else if k = 4 then (v 4 + v 5 + v 6 + v 7) / 2
    else if k = 5 then (v 4 + v 5 - v 6 - v 7) / 2
    else if k = 6 then (v 4 - v 5 + v 6 - v 7) / 2
    else (v 4 - v 5 - v 6 + v 7) / 2

private theorem h8Action_zero (v : EuclideanSpace ℝ (Fin 8)) :
    h8Action v 0 = (v 0 + v 1 + v 2 + v 3) / 2 := rfl
private theorem h8Action_one (v : EuclideanSpace ℝ (Fin 8)) :
    h8Action v 1 = (v 0 + v 1 - v 2 - v 3) / 2 := rfl
private theorem h8Action_two (v : EuclideanSpace ℝ (Fin 8)) :
    h8Action v 2 = (v 0 - v 1 + v 2 - v 3) / 2 := rfl
private theorem h8Action_three (v : EuclideanSpace ℝ (Fin 8)) :
    h8Action v 3 = (v 0 - v 1 - v 2 + v 3) / 2 := rfl
private theorem h8Action_four (v : EuclideanSpace ℝ (Fin 8)) :
    h8Action v 4 = (v 4 + v 5 + v 6 + v 7) / 2 := rfl
private theorem h8Action_five (v : EuclideanSpace ℝ (Fin 8)) :
    h8Action v 5 = (v 4 + v 5 - v 6 - v 7) / 2 := rfl
private theorem h8Action_six (v : EuclideanSpace ℝ (Fin 8)) :
    h8Action v 6 = (v 4 - v 5 + v 6 - v 7) / 2 := rfl
private theorem h8Action_seven (v : EuclideanSpace ℝ (Fin 8)) :
    h8Action v 7 = (v 4 - v 5 - v 6 + v 7) / 2 := rfl

private theorem h8Action_inner (u v : EuclideanSpace ℝ (Fin 8)) :
    inner ℝ (h8Action u) v = inner ℝ u (h8Action v) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_eight,
    h8Action_zero, h8Action_one, h8Action_two, h8Action_three, h8Action_four,
    h8Action_five, h8Action_six, h8Action_seven]
  ring

theorem h8Action_involutive (v : EuclideanSpace ℝ (Fin 8)) : h8Action (h8Action v) = v := by
  refine piLp_ext8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [h8Action_zero, h8Action_one, h8Action_two, h8Action_three, h8Action_four,
      h8Action_five, h8Action_six, h8Action_seven] <;> ring

theorem norm_h8Action (v : EuclideanSpace ℝ (Fin 8)) : ‖h8Action v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_eight, Real.norm_eq_abs, sq_abs, h8Action_zero, h8Action_one,
    h8Action_two, h8Action_three, h8Action_four, h8Action_five, h8Action_six, h8Action_seven]
  ring

theorem h8Action_mem_e8Lattice {v : EuclideanSpace ℝ (Fin 8)} (hv : v ∈ e8Lattice) :
    h8Action v ∈ e8Lattice := by
  rcases hv with ⟨y, hy, hpar, ⟨q, hq⟩⟩
  obtain ⟨p, a, hap⟩ : ∃ p : ℤ, ∃ a : Fin 8 → ℤ, ∀ i, y i = 2 * a i + p := by
    rcases hpar with h | h
    · choose a ha using h
      exact ⟨0, a, fun i => by linarith [ha i]⟩
    · choose a ha using h
      exact ⟨1, a, ha⟩
  let y' : Fin 8 → ℤ := fun k => match k with
    | ⟨0, _⟩ => a 0 + a 1 + a 2 + a 3 + 2 * p
    | ⟨1, _⟩ => a 0 + a 1 - a 2 - a 3
    | ⟨2, _⟩ => a 0 - a 1 + a 2 - a 3
    | ⟨3, _⟩ => a 0 - a 1 - a 2 + a 3
    | ⟨4, _⟩ => a 4 + a 5 + a 6 + a 7 + 2 * p
    | ⟨5, _⟩ => a 4 + a 5 - a 6 - a 7
    | ⟨6, _⟩ => a 4 - a 5 + a 6 - a 7
    | ⟨7, _⟩ => a 4 - a 5 - a 6 + a 7
  have hasum : ∑ i : Fin 8, a i = 2 * (q - 2 * p) := by
    simp_rw [hap, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hq
    norm_num at hq
    linarith
  have ha4567 : a 4 + a 5 + a 6 + a 7 = 2 * (q - 2 * p) - (a 0 + a 1 + a 2 + a 3) := by
    simp only [Fin.sum_univ_eight] at hasum
    linarith
  have hv : ∀ i, v i = (a i : ℝ) + (p : ℝ) / 2 := fun i => by
    rw [hy i, hap i]
    push_cast
    ring
  refine ⟨y', ?_, ?_, ⟨a 0 + a 4 + p, ?_⟩⟩
  · refine forall_fin8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (first
        | rw [h8Action_zero, hv 0, hv 1, hv 2, hv 3]
        | rw [h8Action_one, hv 0, hv 1, hv 2, hv 3]
        | rw [h8Action_two, hv 0, hv 1, hv 2, hv 3]
        | rw [h8Action_three, hv 0, hv 1, hv 2, hv 3]
        | rw [h8Action_four, hv 4, hv 5, hv 6, hv 7]
        | rw [h8Action_five, hv 4, hv 5, hv 6, hv 7]
        | rw [h8Action_six, hv 4, hv 5, hv 6, hv 7]
        | rw [h8Action_seven, hv 4, hv 5, hv 6, hv 7]) <;>
      dsimp only [y'] <;> push_cast <;> ring
  · rcases Int.even_or_odd (a 0 + a 1 + a 2 + a 3) with ⟨s, hs⟩ | ⟨s, hs⟩
    · exact Or.inl fun k => by rw [Int.even_iff]; fin_cases k <;> dsimp only [y'] <;> omega
    · exact Or.inr fun k => by rw [Int.odd_iff]; fin_cases k <;> dsimp only [y'] <;> omega
  · simp only [Fin.sum_univ_eight]
    dsimp only [y']
    ring

private theorem e8Shell_perm {r : ℝ} (π : Equiv.Perm (Fin 8)) {v : EuclideanSpace ℝ (Fin 8)}
    (hv : v ∈ e8Shell r) : permVec π v ∈ e8Shell r := by
  rw [mem_e8Shell_iff] at hv ⊢
  rcases hv with ⟨⟨y, hy, hpar, h4⟩, hnr⟩
  refine ⟨⟨fun i => y (π i), fun i => hy (π i), ?_, ?_⟩, (norm_permVec π v).trans hnr⟩
  · rcases hpar with h | h
    · exact Or.inl fun i => h (π i)
    · exact Or.inr fun i => h (π i)
  · simpa only [Fintype.sum_equiv π _ _ fun _ => rfl] using h4

private theorem e8Shell_evenFlip {r : ℝ} (σ : Fin 8 → Bool)
    (hσ : (Finset.univ.filter fun k => σ k).card % 2 = 0)
    {v : EuclideanSpace ℝ (Fin 8)} (hv : v ∈ e8Shell r) :
    flipSignVec σ v ∈ e8Shell r := by
  rw [mem_e8Shell_iff] at hv ⊢
  rcases hv with ⟨⟨y, hy, hpar, ⟨q, hq⟩⟩, hnr⟩
  let y' : Fin 8 → ℤ := fun i => if σ i then -y i else y i
  refine ⟨⟨y', fun i => ?_, ?_, ?_⟩, (norm_flipSignVec σ v).trans hnr⟩
  · cases h : σ i <;> simp [flipSignVec, y', h, hy i, neg_div]
  · rcases hpar with h | h
    · exact Or.inl fun i => by cases hi : σ i <;> simp [y', hi, h i]
    · exact Or.inr fun i => by
        cases hi : σ i
        · simp only [y', hi, Bool.false_eq_true, ↓reduceIte]
          exact h i
        · simp only [y', hi, ↓reduceIte]
          exact (h i).neg
  · have hy' : ∀ i : Fin 8, y' i = y i - 2 * if σ i then y i else 0 := fun i => by
      cases hi : σ i
      · simp only [y', hi, Bool.false_eq_true, ↓reduceIte, mul_zero, sub_zero]
      · simp only [y', hi, ↓reduceIte]
        ring
    have hsum_y' : (∑ i : Fin 8, y' i) = 4 * q - 2 * ∑ i : Fin 8, if σ i then y i else 0 := by
      simp_rw [hy', Finset.sum_sub_distrib, hq, ← Finset.mul_sum]
    suffices h2 : 2 ∣ ∑ i : Fin 8, if σ i then y i else 0 by
      rcases h2 with ⟨k, hk⟩
      exact ⟨q - k, by linarith⟩
    rcases hpar with h | h
    · refine ⟨∑ i : Fin 8, if σ i then Classical.choose (h i) else 0, ?_⟩
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs
      · linarith [Classical.choose_spec (h i)]
      · ring
    · obtain ⟨c, hc⟩ : ∃ c : ℤ, ((Finset.univ.filter fun i => σ i).card : ℤ) = 2 * c :=
        ⟨((Finset.univ.filter fun i => σ i).card / 2 : ℕ), by omega⟩
      refine ⟨c + ∑ i : Fin 8, if σ i then Classical.choose (h i) else 0, ?_⟩
      have hterm : ∀ i : Fin 8, (if σ i then y i else 0) =
          (if σ i then (1 : ℤ) else 0) + 2 * (if σ i then Classical.choose (h i) else 0) :=
        fun i => by
          split_ifs
          · linarith [Classical.choose_spec (h i)]
          · ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hcard : (∑ i : Fin 8, if σ i then (1 : ℤ) else 0) = 2 * c := by
        rw [Finset.card_filter, Nat.cast_sum] at hc
        simpa only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using hc
      linarith

private theorem e8Shell_h8Action {r : ℝ} {v : EuclideanSpace ℝ (Fin 8)} (hv : v ∈ e8Shell r) :
    h8Action v ∈ e8Shell r := by
  rw [mem_e8Shell_iff] at hv ⊢
  exact ⟨h8Action_mem_e8Lattice hv.1, (norm_h8Action v).trans hv.2⟩

private theorem e8Shell_h8_deg4_relation {r : ℝ} :
    (∑ v ∈ e8Shell r, v 0 ^ 4) = 3 * ∑ v ∈ e8Shell r, v 0 ^ 2 * v 1 ^ 2 := by
  have h4 : ∀ u : EuclideanSpace ℝ (Fin 8),
      (∑ v ∈ e8Shell r, inner ℝ u v ^ 4) =
        (∑ v ∈ e8Shell r, v 0 ^ 4) * (∑ i : Fin 8, u i ^ 4) +
          (6 * ∑ v ∈ e8Shell r, v 0 ^ 2 * v 1 ^ 2) *
            ∑ i : Fin 8, ∑ j : Fin 8, if i < j then u i ^ 2 * u j ^ 2 else 0 :=
    sum_inner_four_of_evenSign_perm (S := e8Shell r) (by omega : 4 < 8)
      e8Shell_perm e8Shell_evenFlip
  let w : EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 fun k : Fin 8 =>
    if Fin.val k < 4 then (1 / 2 : ℝ) else 0
  let e₀ : EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 fun k : Fin 8 => if k = 0 then 1 else 0
  have hw : h8Action w = e₀ := by
    refine piLp_ext8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [h8Action_zero, w, e₀]; norm_num
    · simp only [h8Action_one, w, e₀]; norm_num
    · simp only [h8Action_two, w, e₀]; norm_num
    · simp only [h8Action_three, w, e₀]; norm_num
    · simp only [h8Action_four, w, e₀]; norm_num
    · simp only [h8Action_five, w, e₀]; norm_num
    · simp only [h8Action_six, w, e₀]; norm_num
    · simp only [h8Action_seven, w, e₀]; norm_num
  have hinv : (∑ v ∈ e8Shell r, inner ℝ (h8Action w) v ^ 4) =
      ∑ v ∈ e8Shell r, inner ℝ w v ^ 4 :=
    Finset.sum_bij (fun v _ => h8Action v) (fun _ hv => e8Shell_h8Action hv)
      (fun _ _ _ _ h => by simpa only [h8Action_involutive] using congrArg h8Action h)
      (fun v hv => ⟨h8Action v, e8Shell_h8Action hv, h8Action_involutive v⟩)
      (fun _ _ => by rw [h8Action_inner])
  rw [hw, h4 _, h4 _] at hinv
  have hp1 : (∑ i : Fin 8, e₀ i ^ 4) = 1 := by simp [e₀]
  have hp2 : (∑ i : Fin 8, ∑ j : Fin 8, if i < j then e₀ i ^ 2 * e₀ j ^ 2 else 0) = 0 := by
    simp [e₀, Fin.sum_univ_eight]
  have hq1 : (∑ i : Fin 8, w i ^ 4) = 1 / 4 := by simp [w, Fin.sum_univ_eight]; norm_num
  have hq2 : (∑ i : Fin 8, ∑ j : Fin 8, if i < j then w i ^ 2 * w j ^ 2 else 0) = 3 / 8 := by
    have hid : ∀ i j : Fin 8, (if i < j then w i ^ 2 * w j ^ 2 else 0) =
        if i < j ∧ Fin.val i < 4 ∧ Fin.val j < 4 then (1 / 16 : ℝ) else 0 := fun i j => by
      by_cases hij : i < j
      · by_cases hi4 : Fin.val i < 4 <;> by_cases hj4 : Fin.val j < 4
        · simp [w, hij, hi4, hj4]; norm_num
        · simp [w, hij, hi4, hj4]
        · simp [w, hij, hi4, hj4]
        · simp [w, hij, hi4, hj4]
      · simp [hij]
    simp_rw [hid, Fin.sum_univ_eight]
    norm_num
  rw [hp1, hp2, hq1, hq2] at hinv
  linarith

private theorem e8Shell_h8_deg6_relations {r : ℝ} :
    (∑ v ∈ e8Shell r, v 0 ^ 4 * v 1 ^ 2) =
      3 * (∑ v ∈ e8Shell r, v 0 ^ 2 * v 1 ^ 2 * v 2 ^ 2) ∧
    (∑ v ∈ e8Shell r, v 0 ^ 6) =
      15 * (∑ v ∈ e8Shell r, v 0 ^ 2 * v 1 ^ 2 * v 2 ^ 2) := by
  have h6 : ∀ u : EuclideanSpace ℝ (Fin 8),
      (∑ v ∈ e8Shell r, inner ℝ u v ^ 6) =
        (∑ v ∈ e8Shell r, v 0 ^ 6 - 15 * ∑ v ∈ e8Shell r, v 0 ^ 4 * v 1 ^ 2 +
            30 * ∑ v ∈ e8Shell r, v 0 ^ 2 * v 1 ^ 2 * v 2 ^ 2) * (∑ i : Fin 8, u i ^ 6) +
          (15 * ∑ v ∈ e8Shell r, v 0 ^ 4 * v 1 ^ 2 -
            45 * ∑ v ∈ e8Shell r, v 0 ^ 2 * v 1 ^ 2 * v 2 ^ 2) *
            (∑ i : Fin 8, u i ^ 4) * (∑ i : Fin 8, u i ^ 2) +
          (15 * ∑ v ∈ e8Shell r, v 0 ^ 2 * v 1 ^ 2 * v 2 ^ 2) * (∑ i : Fin 8, u i ^ 2) ^ 3 :=
    sum_inner_six_of_evenSign_perm (S := e8Shell r) (by omega : 6 < 8)
      e8Shell_perm e8Shell_evenFlip
  have hh8 : ∀ w : EuclideanSpace ℝ (Fin 8),
      (∑ v ∈ e8Shell r, inner ℝ (h8Action w) v ^ 6) = ∑ v ∈ e8Shell r, inner ℝ w v ^ 6 := fun w =>
    Finset.sum_bij (fun v _ => h8Action v) (fun _ hv => e8Shell_h8Action hv)
      (fun _ _ _ _ h => by simpa only [h8Action_involutive] using congrArg h8Action h)
      (fun v hv => ⟨h8Action v, e8Shell_h8Action hv, h8Action_involutive v⟩)
      (fun _ _ => by rw [h8Action_inner])
  let w₁ : EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 fun k : Fin 8 =>
    if Fin.val k < 4 then (1 / 2 : ℝ) else 0
  let e₀ : EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 fun k : Fin 8 => if k = 0 then 1 else 0
  have hw₁ : h8Action w₁ = e₀ := by
    refine piLp_ext8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (simp only [h8Action_zero, h8Action_one, h8Action_two, h8Action_three,
        h8Action_four, h8Action_five, h8Action_six, h8Action_seven, w₁, e₀]; norm_num)
  have hrel₁ := hh8 w₁
  rw [hw₁, h6 _, h6 _] at hrel₁
  have hp_w1 : (∑ i : Fin 8, w₁ i ^ 2) = 1 ∧ (∑ i : Fin 8, w₁ i ^ 4) = 1 / 4 ∧
      (∑ i : Fin 8, w₁ i ^ 6) = 1 / 16 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [w₁, Fin.sum_univ_eight] <;> norm_num
  have hp_hw1 : (∑ i : Fin 8, e₀ i ^ 2) = 1 ∧ (∑ i : Fin 8, e₀ i ^ 4) = 1 ∧
      (∑ i : Fin 8, e₀ i ^ 6) = 1 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [e₀]
  let w₂ : EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 fun _ => (1 / 2 : ℝ)
  let e₀₄ : EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 fun k : Fin 8 =>
    (if k = 0 then (1 : ℝ) else 0) + (if k = 4 then 1 else 0)
  have hw₂ : h8Action w₂ = e₀₄ := by
    refine piLp_ext8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (simp only [h8Action_zero, h8Action_one, h8Action_two, h8Action_three,
        h8Action_four, h8Action_five, h8Action_six, h8Action_seven, w₂, e₀₄]; norm_num)
  have hrel₂ := hh8 w₂
  rw [hw₂, h6 _, h6 _] at hrel₂
  have hp_w2 : (∑ i : Fin 8, w₂ i ^ 2) = 2 ∧ (∑ i : Fin 8, w₂ i ^ 4) = 1 / 2 ∧
      (∑ i : Fin 8, w₂ i ^ 6) = 1 / 8 := by
    refine ⟨?_, ?_, ?_⟩ <;> (simp only [w₂, Fin.sum_univ_eight]; norm_num)
  have hp_hw2 : (∑ i : Fin 8, e₀₄ i ^ 2) = 2 ∧ (∑ i : Fin 8, e₀₄ i ^ 4) = 2 ∧
      (∑ i : Fin 8, e₀₄ i ^ 6) = 2 := by
    refine ⟨?_, ?_, ?_⟩ <;> (simp [e₀₄, Fin.sum_univ_eight]; norm_num)
  simp only [hp_w1.1, hp_w1.2.1, hp_w1.2.2, hp_hw1.1, hp_hw1.2.1, hp_hw1.2.2] at hrel₁
  simp only [hp_w2.1, hp_w2.2.1, hp_w2.2.2, hp_hw2.1, hp_hw2.2.1, hp_hw2.2.2] at hrel₂
  constructor <;> linarith

private theorem e8Shell_sum_cube_split (v : EuclideanSpace ℝ (Fin 8)) :
    (∑ i : Fin 8, v i ^ 2) ^ 3 =
      (∑ i : Fin 8, v i ^ 6) +
        3 * (∑ i : Fin 8, ∑ j : Fin 8, if i ≠ j then v i ^ 4 * v j ^ 2 else 0) +
        (∑ i : Fin 8, ∑ j : Fin 8, ∑ k : Fin 8,
          if i ≠ j ∧ i ≠ k ∧ j ≠ k then v i ^ 2 * v j ^ 2 * v k ^ 2 else 0) := by
  rw [sum_cube_eq_split (fun i => v i ^ 2)]
  have h1 : (∑ i : Fin 8, (v i ^ 2) ^ 3) = ∑ i : Fin 8, v i ^ 6 :=
    Finset.sum_congr rfl fun i _ => by ring
  have h2 : (∑ i : Fin 8, ∑ j : Fin 8, if i ≠ j then (v i ^ 2) ^ 2 * v j ^ 2 else 0) =
      ∑ i : Fin 8, ∑ j : Fin 8, if i ≠ j then v i ^ 4 * v j ^ 2 else 0 :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  rw [h1, h2]

private theorem e8Shell_sum_42 {r : ℝ} :
    (∑ v ∈ e8Shell r, ∑ i : Fin 8, ∑ j : Fin 8, if i ≠ j then v i ^ 4 * v j ^ 2 else 0) =
      56 * ∑ v ∈ e8Shell r, v 0 ^ 4 * v 1 ^ 2 := by
  simpa only using (sum_shell_ne_coord_pow_pair e8Shell_perm 4 2
    (by decide : (0 : Fin 8) ≠ 1)).trans (by norm_num)

private theorem e8Shell_triple_one_count :
    (∑ i : Fin 8, ∑ j : Fin 8, ∑ k : Fin 8,
      if i ≠ j ∧ i ≠ k ∧ j ≠ k then (1 : ℝ) else 0) = 336 := by
  have hid : ∀ i j : Fin 8, (∑ k : Fin 8, if i ≠ j ∧ i ≠ k ∧ j ≠ k then (1 : ℝ) else 0) =
      if i ≠ j then 6 else 0 := fun i j => by
    by_cases hij : i ≠ j
    · have hterm : ∀ k : Fin 8, (if i ≠ j ∧ i ≠ k ∧ j ≠ k then (1 : ℝ) else 0) =
          1 - (if k = i then (1 : ℝ) else 0) - (if k = j then (1 : ℝ) else 0) := fun k => by
        by_cases hki : k = i
        · subst hki; simp [hij]
        · by_cases hkj : k = j
          · subst hkj; simp [hij, hki]
          · have hik : i ≠ k := fun h => hki h.symm
            have hjk : j ≠ k := fun h => hkj h.symm
            simp [hij, hki, hkj, hik, hjk]
      rw [Finset.sum_congr rfl fun k _ => hterm k, ite_eq_left hij]
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, nsmul_eq_mul]
      norm_num
    · simp only [hij, false_and, ↓reduceIte, Finset.sum_const_zero]
  have hij : ∀ i : Fin 8, (∑ j : Fin 8, if i ≠ j then (6 : ℝ) else 0) = 42 := fun i => by
    have hterm : ∀ j : Fin 8, (if i ≠ j then (6 : ℝ) else 0) =
        6 - if j = i then (6 : ℝ) else 0 := fun j => by
      by_cases h : j = i
      · subst h; simp
      · have hne : i ≠ j := fun h' => h h'.symm
        simp [h, hne]
    rw [Finset.sum_congr rfl fun j _ => hterm j]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, nsmul_eq_mul]
    norm_num
  simp_rw [hid, hij, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

private theorem e8Shell_sum_222 {r : ℝ} :
    (∑ v ∈ e8Shell r, ∑ i : Fin 8, ∑ j : Fin 8, ∑ k : Fin 8,
      if i ≠ j ∧ i ≠ k ∧ j ≠ k then v i ^ 2 * v j ^ 2 * v k ^ 2 else 0) =
      336 * ∑ v ∈ e8Shell r, v 0 ^ 2 * v 1 ^ 2 * v 2 ^ 2 := by
  rw [Finset.sum_comm]
  have h012 : (0 : Fin 8) ≠ 1 ∧ (0 : Fin 8) ≠ 2 ∧ (1 : Fin 8) ≠ 2 := by decide
  have hi : ∀ i j k : Fin 8, (∑ v ∈ e8Shell r,
      if i ≠ j ∧ i ≠ k ∧ j ≠ k then v i ^ 2 * v j ^ 2 * v k ^ 2 else 0) =
      (if i ≠ j ∧ i ≠ k ∧ j ≠ k then (1 : ℝ) else 0) *
        ∑ v ∈ e8Shell r, v 0 ^ 2 * v 1 ^ 2 * v 2 ^ 2 := fun i j k => by
    by_cases hijk : i ≠ j ∧ i ≠ k ∧ j ≠ k
    · simp only [ne_eq, hijk.1, hijk.2.1, hijk.2.2, not_false_eq_true, and_self, ↓reduceIte,
        one_mul, sum_coord_triple_sq_eq e8Shell_perm hijk h012]
    · simp only [hijk, ↓reduceIte, zero_mul, Finset.sum_const_zero]
  have hcomm : (∑ i : Fin 8, ∑ v ∈ e8Shell r, ∑ j : Fin 8, ∑ k : Fin 8,
      if i ≠ j ∧ i ≠ k ∧ j ≠ k then v i ^ 2 * v j ^ 2 * v k ^ 2 else 0) =
      (∑ i : Fin 8, ∑ j : Fin 8, ∑ k : Fin 8,
        if i ≠ j ∧ i ≠ k ∧ j ≠ k then (1 : ℝ) else 0) *
        ∑ v ∈ e8Shell r, v 0 ^ 2 * v 1 ^ 2 * v 2 ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => hi i j k
  rw [hcomm, e8Shell_triple_one_count]

private theorem e8Shell_norm6_sum {r : ℝ} (hsph : ∀ v ∈ e8Shell r, ‖v‖ = r) :
    (∑ v ∈ e8Shell r, v 0 ^ 2 * v 1 ^ 2 * v 2 ^ 2) = r ^ 6 / 960 * (e8Shell r).card := by
  have htot : (∑ v ∈ e8Shell r, (∑ i : Fin 8, v i ^ 2) ^ 3) = r ^ 6 * (e8Shell r).card := by
    have hv : ∀ v ∈ e8Shell r, (∑ i : Fin 8, v i ^ 2) ^ 3 = r ^ 6 := fun v hv => by
      have hs : (∑ i : Fin 8, v i ^ 2) = r ^ 2 := by
        rw [← hsph v hv, EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
      rw [hs]; ring
    rw [Finset.sum_congr rfl hv, Finset.sum_const, nsmul_eq_mul, mul_comm]
  simp_rw [e8Shell_sum_cube_split, Finset.sum_add_distrib, ← Finset.mul_sum] at htot
  have hs6 : (∑ v ∈ e8Shell r, ∑ i : Fin 8, v i ^ 6) = 8 * ∑ v ∈ e8Shell r, v 0 ^ 6 := by
    rw [Finset.sum_comm]
    have hs : ∀ i : Fin 8, (∑ v ∈ e8Shell r, v i ^ 6) = ∑ v ∈ e8Shell r, v 0 ^ 6 := fun i =>
      sum_coord_pow_eq e8Shell_perm 6 i 0
    simp_rw [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rw [hs6, e8Shell_sum_42, e8Shell_sum_222] at htot
  obtain ⟨hE, hD⟩ := e8Shell_h8_deg6_relations (r := r)
  linarith

/-- **Venkov's all-shell `7`-design theorem for `E_8`:** every nonempty sphere shell of `e8Lattice`
of positive radius is a spherical `7`-design. -/
theorem isSphericalDesign_e8Shell {r : ℝ} (hr : 0 < r) (hne : (e8Shell r).Nonempty) :
    IsSphericalDesign (e8Shell r) 7 := by
  have hsph : ∀ v ∈ e8Shell r, ‖v‖ = r := fun v hv => (mem_e8Shell_iff.1 hv).2
  have hanti : ∀ v ∈ e8Shell r, -v ∈ e8Shell r := fun v hv => by
    rw [mem_e8Shell_iff] at hv ⊢
    exact ⟨e8Lattice.neg_mem hv.1, (norm_neg v).trans hv.2⟩
  refine isSphericalDesign_iff_zonalMoments hne hr hsph |>.2 fun m hm u => ?_
  have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
  rcases hm_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [sphericalZonalCoeff]
  · exact shell_zonalMoment_odd hanti 0 u
  · have h2 := sum_inner_sq_of_symm (by omega : 0 < 8) hsph e8Shell_perm
      (fun i j hij _ hv => e8Shell_evenFlip _ (by
        have hc : (Finset.univ.filter fun k : Fin 8 => decide (k = i ∨ k = j)) = {i, j} := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
            Finset.mem_insert, Finset.mem_singleton]
        rw [hc, Finset.card_pair hij]) hv)
      (by omega : 2 < 8) u
    rw [sphericalZonalCoeff_two]
    simpa using h2
  · exact shell_zonalMoment_odd hanti 1 u
  · have h4 := sum_inner_four_of_evenSign_perm (S := e8Shell r) (by omega : 4 < 8)
      e8Shell_perm e8Shell_evenFlip u
    have h0 : (⟨0, by omega⟩ : Fin 8) = 0 := rfl
    have h1 : (⟨1, by omega⟩ : Fin 8) = 1 := rfl
    simp only [h0, h1] at h4
    exact shell_zonalMoment_four_of_expansion (by omega : 0 < 8)
      (∑ v ∈ e8Shell r, v 0 ^ 4) (∑ v ∈ e8Shell r, v 0 ^ 2 * v 1 ^ 2) u
      h4 (e8Shell_h8_deg4_relation (r := r))
      (shell_deg4_sum_of_relation (by decide : (0 : Fin 8) ≠ 1) hsph e8Shell_perm
        (e8Shell_h8_deg4_relation (r := r)))
  · exact shell_zonalMoment_odd hanti 2 u
  · have hsc : sphericalZonalCoeff 8 6 r = r ^ 6 / 64 := by
      simp only [sphericalZonalCoeff, show Even 6 by decide, ↓reduceIte,
        Finset.prod_range_succ, Finset.prod_range_zero]
      norm_num
      ring
    obtain ⟨hE, hD⟩ := e8Shell_h8_deg6_relations (r := r)
    have h6 := sum_inner_six_of_evenSign_perm (S := e8Shell r) (by omega : 6 < 8)
      e8Shell_perm e8Shell_evenFlip u
    have h0 : (⟨0, by omega⟩ : Fin 8) = 0 := rfl
    have h1 : (⟨1, by omega⟩ : Fin 8) = 1 := rfl
    have h2 : (⟨2, by omega⟩ : Fin 8) = 2 := rfl
    simp only [h0, h1, h2] at h6
    rw [h6, hE, hD, e8Shell_norm6_sum hsph, ← norm_sq_eq_sum_sq u, hsc]
    ring
  · exact shell_zonalMoment_odd hanti 3 u

/-- The canonical `240`-root minimal shell `e8Roots` equals the norm-`√2` shell `e8Shell (√2)`. -/
theorem e8Roots_eq_e8Shell : e8Roots = e8Shell (Real.sqrt 2) := by
  ext v
  rw [mem_e8Shell_iff, mem_e8Roots_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
    exact h
  · intro h
    rw [h, Real.sq_sqrt (by norm_num)]

theorem jE8Action_mem_e8Roots {v : EuclideanSpace ℝ (Fin 8)} (hv : v ∈ e8Roots) :
    jE8Action v ∈ e8Roots := by
  rw [e8Roots_eq_e8Shell, mem_e8Shell_iff] at hv ⊢
  exact ⟨jE8Action_mem_e8Lattice hv.1, (norm_jE8Action v).trans hv.2⟩

/-- The `240`-root minimal shell of `E_8` is a spherical `7`-design. -/
theorem isSphericalDesign_e8Roots : IsSphericalDesign e8Roots 7 := by
  rw [e8Roots_eq_e8Shell]
  refine isSphericalDesign_e8Shell (Real.sqrt_pos.2 (by norm_num)) ?_
  rw [← e8Roots_eq_e8Shell, ← Finset.card_pos, card_e8Roots]
  omega

private theorem e8IntRoots_eq_dTypeRoots : e8IntRoots = dTypeRoots 8 1 := by
  ext x
  rw [mem_e8IntRoots_iff, mem_dTypeRoots_iff]
  constructor
  · rintro ⟨i, j, hij, s₁, s₂, rfl⟩
    refine ⟨i, j, hij, !s₁, !s₂, ?_⟩
    ext k
    by_cases hki : k = i
    · subst hki
      cases s₁ <;> simp [dTypeVec, hij.ne, rademacherSign]
    · by_cases hkj : k = j
      · subst hkj
        cases s₂ <;> simp [dTypeVec, hij.ne', rademacherSign]
      · simp [dTypeVec, hki, hkj]
  · rintro ⟨i, j, hij, b₁, b₂, rfl⟩
    refine ⟨i, j, hij, !b₁, !b₂, ?_⟩
    ext k
    by_cases hki : k = i
    · subst hki
      cases b₁ <;> simp [dTypeVec, hij.ne, rademacherSign]
    · by_cases hkj : k = j
      · subst hkj
        cases b₂ <;> simp [dTypeVec, hij.ne', rademacherSign]
      · simp [dTypeVec, hki, hkj]

private theorem sum_e8HalfRoots_e0_pow_eight :
    (∑ v ∈ e8HalfRoots,
      inner ℝ (WithLp.toLp 2 fun k : Fin 8 => if k = 0 then (1 : ℝ) else 0) v ^ 8) =
      1 / 2 := by
  let u : EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 fun k : Fin 8 => if k = 0 then 1 else 0
  have hterm : ∀ v ∈ e8HalfRoots, inner ℝ u v ^ 8 = (1 / 256 : ℝ) := fun v hv => by
    rcases mem_e8HalfRoots_iff.1 hv with ⟨σ, _, rfl⟩
    have hin : inner ℝ u (WithLp.toLp 2 fun k => if σ k then (-1 / 2 : ℝ) else 1 / 2) =
        if σ 0 then (-1 / 2 : ℝ) else 1 / 2 := by
      simp [u, PiLp.inner_apply, RCLike.inner_apply]
    rw [hin]
    cases σ 0 <;> norm_num
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_e8HalfRoots, nsmul_eq_mul]
  norm_num

/-- The `240`-root minimal shell of `E_8` fails to be a spherical `8`-design (`t^* = 8`). -/
theorem not_isSphericalDesign_e8Roots_eight : ¬ IsSphericalDesign e8Roots 8 := by
  classical
  intro h8
  let u : EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 fun k : Fin 8 => if k = 0 then 1 else 0
  have hmom := (isSphericalDesign_iff_zonalMoments h8.1 (Real.sqrt_pos.2 (by norm_num))
    (fun v hv => (mem_e8Shell_iff.1 (e8Roots_eq_e8Shell ▸ hv)).2)).1 h8 8 (le_refl 8) u
  have hlhs : (∑ v ∈ e8Roots, inner ℝ u v ^ 8) = 57 / 2 := by
    rw [e8Roots_eq_union, Finset.sum_union disjoint_e8IntRoots_e8HalfRoots,
      e8IntRoots_eq_dTypeRoots]
    have h1 := (sum_dTypeRoots_e0_pow_even (d := 8) (by decide : Even 8) (by omega)).trans
      (by norm_num : 4 * ((8 : ℝ) - 1) = 28)
    have h2 := sum_e8HalfRoots_e0_pow_eight
    linarith
  have hrhs : sphericalZonalCoeff 8 8 (Real.sqrt 2) * e8Roots.card * ‖u‖ ^ 8 = 30 := by
    have hn : ‖u‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
      simp [u]
    rw [card_e8Roots, hn, one_pow, mul_one]
    simp only [sphericalZonalCoeff, show Even 8 by decide, ↓reduceIte, Finset.prod_range_succ,
      Finset.prod_range_zero, show Real.sqrt 2 ^ 8 = (Real.sqrt 2 ^ 2) ^ 4 by ring,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  linarith

end E8Lattice

section Shell18Counterexample

/-- Minimal `36`-vector coordinate shell `{± 4 e_i : i ∈ Fin 18}` of norm `4` in `ℝ^18`. -/
@[expose] noncomputable def shell18Min : Finset (EuclideanSpace ℝ (Fin 18)) :=
  open Classical in
  (Finset.univ ×ˢ Finset.univ).image fun p : Fin 18 × Bool =>
    WithLp.toLp 2 (fun k => if k = p.fst then rademacherSign p.snd * 4 else 0)

private theorem shell18Min_injOn :
    Set.InjOn (fun p : Fin 18 × Bool =>
      WithLp.toLp 2 (fun k => if k = p.fst then rademacherSign p.snd * 4 else 0))
      ((Finset.univ ×ˢ (Finset.univ : Finset Bool) : Finset (Fin 18 × Bool)) :
        Set (Fin 18 × Bool)) := by
  rintro ⟨i₁, b₁⟩ _ ⟨i₂, b₂⟩ _ heq
  have hcoord := fun k => congrArg (fun v : EuclideanSpace ℝ (Fin 18) => v k) heq
  have hi : i₁ = i₂ := by
    by_contra h
    have h0 := hcoord i₁
    simp only [eq_self, ↓reduceIte, h] at h0
    cases b₁ <;> simp only [rademacherSign_false, rademacherSign_true] at h0 <;> norm_num at h0
  subst hi
  have hb : b₁ = b₂ := by
    have h0 := hcoord i₁
    simp only [eq_self, ↓reduceIte] at h0
    cases b₁ <;> cases b₂ <;> simp only [rademacherSign_false, rademacherSign_true] at h0 <;>
      first | rfl | norm_num at h0
  subst hb; rfl

theorem shell18Min_card : shell18Min.card = 36 := by
  classical
  rw [shell18Min, Finset.card_image_of_injOn shell18Min_injOn, Finset.card_product,
    Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_bool]

private theorem norm_mem_shell18Min {v : EuclideanSpace ℝ (Fin 18)} (hv : v ∈ shell18Min) :
    ‖v‖ = 4 := by
  classical
  simp only [shell18Min, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
    and_true, Prod.exists] at hv
  rcases hv with ⟨i, b, rfl⟩
  rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq]
  have hterm : ∀ k : Fin 18,
      ‖(if k = i then rademacherSign b * 4 else 0 : ℝ)‖ ^ 2 = if k = i then (16 : ℝ) else 0 :=
    fun k => by
      by_cases hk : k = i
      · subst hk; simp only [↓reduceIte, Real.norm_eq_abs, sq_abs, mul_pow, rademacherSign_sq,
          one_mul]; norm_num
      · simp [hk]
  simp_rw [hterm, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  norm_num

/-- The `36`-vector 18D coordinate shell is a spherical `3`-design. -/
theorem isSphericalDesign_shell18Min : IsSphericalDesign shell18Min 3 := by
  classical
  have hne : shell18Min.Nonempty := by rw [← Finset.card_pos, shell18Min_card]; omega
  refine (isSphericalDesign_iff_zonalMoments hne (by norm_num)
      fun _ hv => norm_mem_shell18Min hv).2
    fun m hm u => ?_
  have hsum : ∀ p : ℕ, (∑ v ∈ shell18Min, inner ℝ u v ^ p) =
      ∑ i : Fin 18, ((4 * u i) ^ p + (-4 * u i) ^ p) := fun p => by
    rw [shell18Min, Finset.sum_image (fun x hx y hy h => shell18Min_injOn hx hy h),
      Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool]
    have hd : ∀ b : Bool, inner ℝ u (WithLp.toLp 2 (fun k =>
        if k = i then rademacherSign b * 4 else 0)) = rademacherSign b * 4 * u i := fun b => by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [hk]
      · simp
    rw [hd false, hd true, rademacherSign_false, rademacherSign_true]
    ring_nf
  have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hm_cases with rfl | rfl | rfl | rfl
  · simp [sphericalZonalCoeff]
  · rw [hsum 1, sphericalZonalCoeff]
    simp only [show ¬ Even 1 by decide, ↓reduceIte, zero_mul]
    exact Finset.sum_eq_zero fun i _ => by ring
  · have hnorm : (∑ i : Fin 18, u i ^ 2) = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
    have hsc : sphericalZonalCoeff 18 2 4 = 8 / 9 := by
      simp only [sphericalZonalCoeff, show Even 2 by decide, ↓reduceIte,
        Finset.prod_range_succ, Finset.prod_range_zero]
      norm_num
    rw [hsum 2, shell18Min_card, hsc]
    have h2 : ∀ i : Fin 18, (4 * u i) ^ 2 + (-4 * u i) ^ 2 = 32 * u i ^ 2 := fun i => by ring
    simp_rw [h2, ← Finset.mul_sum, hnorm]
    norm_num
  · rw [hsum 3, sphericalZonalCoeff]
    simp only [show ¬ Even 3 by decide, ↓reduceIte, zero_mul]
    exact Finset.sum_eq_zero fun i _ => by ring

/-- The `36`-vector 18D coordinate shell fails to be a spherical `4`-design (`t^* = 4`). -/
theorem not_isSphericalDesign_shell18Min_four : ¬ IsSphericalDesign shell18Min 4 := by
  classical
  intro h4
  let u : EuclideanSpace ℝ (Fin 18) := WithLp.toLp 2 (fun i : Fin 18 => if i = 0 then 1 else 0)
  have hmom := (isSphericalDesign_iff_zonalMoments h4.1 (by norm_num)
    (fun _ hv => norm_mem_shell18Min hv)).1 h4 4 (le_refl 4) u
  have hlhs : (∑ v ∈ shell18Min, inner ℝ u v ^ 4) = 512 := by
    rw [shell18Min, Finset.sum_image (fun x hx y hy h => shell18Min_injOn hx hy h),
      Finset.sum_product]
    have hterm : ∀ i : Fin 18, (∑ b : Bool, inner ℝ u (WithLp.toLp 2 (fun k =>
        if k = i then rademacherSign b * 4 else 0)) ^ 4) = if i = 0 then (512 : ℝ) else 0 :=
      fun i => by
        rw [Fintype.sum_bool]
        have hd : ∀ b : Bool, inner ℝ u (WithLp.toLp 2 (fun k =>
            if k = i then rademacherSign b * 4 else 0)) =
            if i = 0 then rademacherSign b * 4 else 0 := fun b => by
          simp only [u, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
          rw [Finset.sum_eq_single i]
          · by_cases hi : i = 0 <;> simp [hi]
          · intro k _ hk; simp [hk]
          · simp
        rw [hd false, hd true]
        by_cases hi : i = 0
        · simp only [hi, ↓reduceIte, rademacherSign_false, rademacherSign_true]; norm_num
        · simp only [hi, ↓reduceIte]; norm_num
    simp_rw [hterm, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
  have hrhs : sphericalZonalCoeff 18 4 4 * shell18Min.card * ‖u‖ ^ 4 = 384 / 5 := by
    have hn : ‖u‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
      simp [u]
    rw [shell18Min_card, hn, one_pow, mul_one]
    simp only [sphericalZonalCoeff, show Even 4 by decide, ↓reduceIte, Finset.prod_range_succ,
      Finset.prod_range_zero]
    norm_num
  linarith

/-- Second shell `{(±1)^{17} × {0}}` of cardinality `2^17` on the `√17`-sphere in `ℝ^18`. -/
@[expose] noncomputable def shell18Second : Finset (EuclideanSpace ℝ (Fin 18)) :=
  open Classical in
  (Finset.univ : Finset (Fin 17 → Bool)).image fun σ =>
    WithLp.toLp 2 (fun k : Fin 18 =>
      if hk : Fin.val k < 17 then rademacherSign (σ ⟨Fin.val k, hk⟩) else 0)

theorem shell18Second_card : shell18Second.card = 2 ^ 17 := by
  classical
  have hinj : Set.InjOn (fun σ : Fin 17 → Bool =>
      WithLp.toLp 2 (fun k : Fin 18 =>
        if hk : Fin.val k < 17 then rademacherSign (σ ⟨Fin.val k, hk⟩) else 0))
      ((Finset.univ : Finset (Fin 17 → Bool)) : Set (Fin 17 → Bool)) := by
    intro σ₁ _ σ₂ _ heq
    ext j
    have hj := congrArg (fun v : EuclideanSpace ℝ (Fin 18) => v ⟨Fin.val j, by omega⟩) heq
    clear heq
    simp only [Fin.isLt j, ↓reduceDIte] at hj
    cases h1 : σ₁ j <;> cases h2 : σ₂ j <;>
      simp only [h1, h2, rademacherSign_false, rademacherSign_true] at hj <;>
      first | rfl | norm_num at hj
  rw [shell18Second, Finset.card_image_of_injOn hinj, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]

/-- The `2^17`-vector second shell fails to be a spherical `2`-design (`v 17 = 0` everywhere). -/
theorem not_isSphericalDesign_shell18Second_two : ¬ IsSphericalDesign shell18Second 2 := by
  intro h2
  have hsph : ∀ v ∈ shell18Second, ‖v‖ = Real.sqrt 17 := by
    intro v hv
    classical
    simp only [shell18Second, Finset.mem_image, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨σ, rfl⟩
    rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), EuclideanSpace.norm_sq_eq,
      Real.sq_sqrt (by norm_num)]
    have hterm : ∀ k : Fin 18,
        ‖(if hk : Fin.val k < 17 then rademacherSign (σ ⟨Fin.val k, hk⟩) else 0 : ℝ)‖ ^ 2 =
        1 - if k = 17 then (1 : ℝ) else 0 := fun k => by
      by_cases hk : Fin.val k < 17
      · have hne : k ≠ 17 := fun h => by subst h; omega
        simp only [hk, ↓reduceDIte, Real.norm_eq_abs, sq_abs, rademacherSign_sq, hne, ↓reduceIte,
          sub_zero]
      · have heq17 : k = 17 := Fin.ext (by omega)
        subst heq17
        rw [dite_eq_right hk, norm_zero, zero_pow (by norm_num)]
        simp only [↓reduceIte, sub_self]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Finset.sum_ite_eq', nsmul_eq_mul]
    simp only [Finset.mem_univ, ↓reduceIte]
    norm_num
  let e₁₇ : EuclideanSpace ℝ (Fin 18) := WithLp.toLp 2 (fun k : Fin 18 => if k = 17 then 1 else 0)
  have hmom := (isSphericalDesign_iff_zonalMoments h2.1 (Real.sqrt_pos.2 (by norm_num)) hsph).1
    h2 2 (le_refl 2) e₁₇
  have hlhs : (∑ v ∈ shell18Second, inner ℝ e₁₇ v ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun v hv => ?_
    classical
    simp only [shell18Second, Finset.mem_image, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨σ, rfl⟩
    have h0 : inner ℝ e₁₇ (WithLp.toLp 2 (fun k : Fin 18 =>
        if hk : Fin.val k < 17 then rademacherSign (σ ⟨Fin.val k, hk⟩) else 0)) = 0 := by
      simp only [e₁₇, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rw [Finset.sum_eq_single 17]
      · simp
      · intro k _ hk; simp [hk]
      · simp
    rw [h0]; norm_num
  have hpos : 0 < sphericalZonalCoeff 18 2 (Real.sqrt 17) * shell18Second.card * ‖e₁₇‖ ^ 2 := by
    have hn : ‖e₁₇‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
      simp [e₁₇]
    have hsc : sphericalZonalCoeff 18 2 (Real.sqrt 17) = 17 / 18 := by
      simp only [sphericalZonalCoeff, show Even 2 by decide, ↓reduceIte, Finset.prod_range_succ,
        Finset.prod_range_zero, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17)]
      norm_num
    rw [shell18Second_card, hn, hsc]
    positivity
  linarith

end Shell18Counterexample

section Witnesses

private example :
    (WithLp.toLp 2 fun k : Fin 4 => if k = 0 then (1 : ℝ) else 0) ∉ d4Lattice := by
  intro hmem
  rcases (mem_d4Lattice_iff.1 hmem).2 with ⟨s, hs⟩
  simp only [Fin.sum_univ_four, ↓reduceIte, Fin.isValue] at hs
  have h1 : ((1 : ℤ) : ℝ) = ((2 * s : ℤ) : ℝ) := by
    simpa using hs
  have h1' : (1 : ℤ) = 2 * s := Int.cast_injective h1
  omega

private theorem twoBasisZero_mem_d4Shell_two :
    (WithLp.toLp 2 fun k : Fin 4 => if k = 0 then (2 : ℝ) else 0) ∈ d4Shell 2 := by
  rw [mem_d4Shell_iff, mem_d4Lattice_iff]
  refine ⟨⟨fun k => ⟨if k = 0 then 2 else 0, by split_ifs with hk <;> simp [hk]⟩,
      ⟨1, by simp only [Fin.sum_univ_four, ↓reduceIte, Fin.isValue]; norm_num⟩⟩, ?_⟩
  rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq]
  simp

private example (u : EuclideanSpace ℝ (Fin 4)) :
    (∑ v ∈ d4Shell (Real.sqrt 2), inner ℝ u v ^ 4) +
        3 * (∑ v ∈ d4Shell 2, inner ℝ u v ^ 4) =
      ((d4Shell (Real.sqrt 2)).card * (1 / 2 : ℝ) + 3 * (d4Shell 2).card * 2) * ‖u‖ ^ 4 := by
  let X : Fin 2 → Finset (EuclideanSpace ℝ (Fin 4)) := fun s =>
    if s = 0 then d4Shell (Real.sqrt 2) else d4Shell 2
  let r : Fin 2 → ℝ := fun s => if s = 0 then Real.sqrt 2 else 2
  let w : Fin 2 → ℝ := fun s => if s = 0 then 1 else 3
  have hne0 : (d4Shell (Real.sqrt 2)).Nonempty := by
    rw [← d4Roots_eq_d4Shell, ← Finset.card_pos, d4Roots_card]
    omega
  have hne2 : (d4Shell 2).Nonempty := ⟨_, twoBasisZero_mem_d4Shell_two⟩
  have hm := IsSphericalDesign.weightedSum_zonalMoment Finset.univ X r w
    (fun s _ => by fin_cases s <;> simp [r, Real.sqrt_pos])
    (fun s _ v hv => by
      fin_cases s <;> simp only [X, r, Fin.isValue] at hv ⊢
      · exact (mem_d4Shell_iff.1 hv).2
      · exact (mem_d4Shell_iff.1 hv).2)
    (fun s _ => by
      fin_cases s <;> simp only [X, Fin.isValue]
      · exact isSphericalDesign_d4Shell (Real.sqrt_pos.mpr (by norm_num)) hne0
      · exact isSphericalDesign_d4Shell (by norm_num) hne2)
    (m := 4) (by norm_num) u
  have hsc0 : sphericalZonalCoeff 4 4 (Real.sqrt 2) = 1 / 2 := by
    simp only [sphericalZonalCoeff, show Even 4 by decide, ↓reduceIte, Finset.prod_range_succ,
      Finset.prod_range_zero, show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hsc2 : sphericalZonalCoeff 4 4 2 = 2 := by
    simp only [sphericalZonalCoeff, show Even 4 by decide, ↓reduceIte, Finset.prod_range_succ,
      Finset.prod_range_zero]
    norm_num
  simpa [Fin.sum_univ_two, X, r, w, hsc0, hsc2] using hm

private example :
    let S := e8Roots.image ((1 / Real.sqrt 2) • ·)
    (∑ v ∈ S, (v 0 + v 1) ^ 4) = 36 := by
  intro S
  have hc : (0 : ℝ) < 1 / Real.sqrt 2 := one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hS : IsSphericalDesign S 7 :=
    (isSphericalDesign_image_smul_iff hc).mpr isSphericalDesign_e8Roots
  have hne : S.Nonempty := hS.1
  have hsph : ∀ v ∈ S, ‖v‖ = 1 := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
    rw [norm_smul, Real.norm_of_nonneg hc.le, (mem_e8Shell_iff.1 (e8Roots_eq_e8Shell ▸ hw)).2]
    exact one_div_mul_cancel (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hcard : S.card = 240 := by
    rw [Finset.card_image_of_injective _ (smul_right_injective _ hc.ne'), card_e8Roots]
  let u : EuclideanSpace ℝ (Fin 8) := dTypeVec (0 : Fin 8) 1 (rademacherSign false * 1)
    (rademacherSign false * 1)
  have h01 : (0 : Fin 8) ≠ 1 := by decide
  have hmom := (isSphericalDesign_iff_zonalMoments hne one_pos hsph).1 hS 4 (by norm_num) u
  have hinner : ∀ v : EuclideanSpace ℝ (Fin 8), v 0 + v 1 = inner ℝ u v := fun v => by
    dsimp only [u]
    rw [real_inner_comm, inner_dTypeVec v h01]
    simp [rademacherSign]
  have hu4 : ‖u‖ ^ 4 = 4 := by
    have hu : ‖u‖ = Real.sqrt 2 := (norm_dTypeVec h01 zero_le_one false false).trans (mul_one _)
    rw [hu, show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [Finset.sum_congr rfl fun v _ => by rw [hinner v], hmom, hcard, hu4]
  simp only [sphericalZonalCoeff, show Even 4 by decide, ↓reduceIte, Finset.prod_range_succ,
    Finset.prod_range_zero]
  norm_num

end Witnesses

end Cslib.ForMathlib.ZLattice
