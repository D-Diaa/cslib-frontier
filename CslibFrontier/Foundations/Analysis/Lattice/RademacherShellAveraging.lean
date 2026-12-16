/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rademacher hypercube moments, `D_d`-type root sums, and permutation-sign shell averaging

This module provides combinatorics and hypercube-averaging identities on
`EuclideanSpace ℝ (Fin d)` used to prove spherical `t`-design identities
([DelsarteGoethalsSeidel1977], [Venkov2001]) for classical root and extremal lattices:

* **Hypercube Rademacher moments:** alternating sign vanishing
  (`Cslib.ForMathlib.ZLattice.rademacher_alt_zero`), even-parity sign sums
  (`Cslib.ForMathlib.ZLattice.sum_evenSign_rademacher_eq`), and exact closed-form polynomials
  for even moments up to degree `10` (`Cslib.ForMathlib.ZLattice.rademacher_moment_two` through
  `Cslib.ForMathlib.ZLattice.rademacher_moment_ten`).
* **`D_d`-type root sums (`Cslib.ForMathlib.ZLattice.dTypeRoots`):** exact cardinality
  `4 * Nat.choose d 2` and closed-form moment formulas `∑ v ∈ dTypeRoots d c, ⟪u, v⟫ ^ m` for
  `m = 2, 4, 6, 8, 10`.
* **Group-invariant shell averaging:** reduction of degree-`2, 4, 6` spherical moments on finite
  sets invariant under coordinate permutations `permVec` and sign-flip actions `flipSignVec`.

## References

* P. Delsarte, J. M. Goethals, and J. J. Seidel, *Spherical codes and designs*, Geom. Dedicata 6
  (1977), no. 3, 363–388 (`DelsarteGoethalsSeidel1977`).
* B. Venkov, *Réseaux et designs sphériques*, in *Réseaux euclidiens, designs sphériques et
  formes modulaires*, Monogr. L'Enseign. Math. 37, Geneva, 2001, pp. 10–86 (`Venkov2001`).
-/

public section

namespace Cslib.ForMathlib.ZLattice

open scoped BigOperators

section RademacherAndRoots

/-- Sign map `{false ↦ 1, true ↦ -1}` used for Rademacher hypercube averaging. -/
@[expose] def rademacherSign (b : Bool) : ℝ := if b then -1 else 1

@[simp] theorem rademacherSign_false : rademacherSign false = 1 := rfl
@[simp] theorem rademacherSign_true : rademacherSign true = -1 := rfl

theorem rademacherSign_sq (b : Bool) : rademacherSign b ^ 2 = 1 := by
  cases b <;> norm_num

/-- Finite-dimensional sign-flip linear isometry on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def flipSignVec {d : ℕ} (σ : Fin d → Bool)
    (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => rademacherSign (σ i) * v i)

/-- Coordinate-permutation isometry on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def permVec {d : ℕ} (π : Equiv.Perm (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => v (π i))

theorem flipSignVec_involutive {d : ℕ} (σ : Fin d → Bool) (v : EuclideanSpace ℝ (Fin d)) :
    flipSignVec σ (flipSignVec σ v) = v := by
  ext i
  simp only [flipSignVec, rademacherSign]
  cases σ i <;> norm_num

theorem norm_flipSignVec {d : ℕ} (σ : Fin d → Bool) (v : EuclideanSpace ℝ (Fin d)) :
    ‖flipSignVec σ v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [flipSignVec, Real.norm_eq_abs, sq_abs, mul_pow, rademacherSign_sq, one_mul]

theorem permVec_inv_left {d : ℕ} (π : Equiv.Perm (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    permVec π⁻¹ (permVec π v) = v := by
  ext i
  simp only [permVec, Equiv.Perm.inv_def, Equiv.apply_symm_apply]

theorem permVec_inv_right {d : ℕ} (π : Equiv.Perm (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    permVec π (permVec π⁻¹ v) = v := by
  ext i
  simp only [permVec, Equiv.Perm.inv_def, Equiv.symm_apply_apply]

theorem norm_permVec {d : ℕ} (π : Equiv.Perm (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    ‖permVec π v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  simp only [permVec, Real.norm_eq_abs, sq_abs]
  exact Fintype.sum_equiv π _ (fun i => v i ^ 2) fun _ => rfl

private def flipCoordEquiv {n : ℕ} (k₀ : Fin n) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun σ := Function.update σ k₀ (!σ k₀)
  invFun σ := Function.update σ k₀ (!σ k₀)
  left_inv σ := by
    ext k
    by_cases hk : k = k₀
    · subst hk; simp only [Function.update_self, Bool.not_not]
    · simp only [Function.update_of_ne hk]
  right_inv σ := by
    ext k
    by_cases hk : k = k₀
    · subst hk; simp only [Function.update_self, Bool.not_not]
    · simp only [Function.update_of_ne hk]

theorem rademacher_alt_zero {n p : ℕ} (hp : p < n) (w : Fin n → ℝ) :
    (∑ σ : Fin n → Bool,
      (∏ k : Fin n, rademacherSign (σ k)) * (∑ k : Fin n, rademacherSign (σ k) * w k) ^ p) = 0 := by
  have hpow : ∀ σ : Fin n → Bool,
      (∑ k : Fin n, rademacherSign (σ k) * w k) ^ p =
        ∑ f : Fin p → Fin n, ∏ r : Fin p, (rademacherSign (σ (f r)) * w (f r)) := fun σ => by
    rw [Finset.sum_pow' Finset.univ (fun k => rademacherSign (σ k) * w k) p]
    exact Fintype.sum_equiv (Equiv.refl _) _ _ fun _ => rfl
  simp_rw [hpow, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun f _ => ?_
  have hcard : (Finset.univ.image f).card < (Finset.univ : Finset (Fin n)).card := by
    calc (Finset.univ.image f).card ≤ (Finset.univ : Finset (Fin p)).card := Finset.card_image_le
      _ = p := Fintype.card_fin p
      _ < n := hp
      _ = (Finset.univ : Finset (Fin n)).card := (Fintype.card_fin n).symm
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hnot : ∀ r : Fin p, f r ≠ k₀ := fun r hr =>
    hk₀ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, hr⟩)
  have hflip_prod : ∀ σ : Fin n → Bool,
      (∏ k : Fin n, rademacherSign (flipCoordEquiv k₀ σ k)) =
        -(∏ k : Fin n, rademacherSign (σ k)) := fun σ => by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀),
      ← Finset.mul_prod_erase Finset.univ (fun k => rademacherSign (σ k)) (Finset.mem_univ k₀)]
    have hhead : rademacherSign (flipCoordEquiv k₀ σ k₀) = -rademacherSign (σ k₀) := by
      simp only [flipCoordEquiv, Equiv.coe_fn_mk, Function.update_self, rademacherSign]
      cases σ k₀ <;> norm_num
    have htail : (∏ k ∈ Finset.univ.erase k₀, rademacherSign (flipCoordEquiv k₀ σ k)) =
        ∏ k ∈ Finset.univ.erase k₀, rademacherSign (σ k) :=
      Finset.prod_congr rfl fun k hk => by
        simp only [flipCoordEquiv, Equiv.coe_fn_mk,
          Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [hhead, htail, neg_mul]
  have hflip_mon : ∀ σ : Fin n → Bool,
      (∏ r : Fin p, rademacherSign (flipCoordEquiv k₀ σ (f r)) * w (f r)) =
        ∏ r : Fin p, rademacherSign (σ (f r)) * w (f r) := fun σ =>
    Finset.prod_congr rfl fun r _ => by
      simp only [flipCoordEquiv, Equiv.coe_fn_mk, Function.update_of_ne (hnot r)]
  have hneg : (∑ σ : Fin n → Bool,
        (∏ k : Fin n, rademacherSign (σ k)) * ∏ r : Fin p, rademacherSign (σ (f r)) * w (f r)) =
      -(∑ σ : Fin n → Bool,
        (∏ k : Fin n, rademacherSign (σ k)) * ∏ r : Fin p, rademacherSign (σ (f r)) * w (f r)) := by
    conv_lhs =>
      rw [← Fintype.sum_equiv (flipCoordEquiv k₀) _
        (fun σ => (∏ k : Fin n, rademacherSign (σ k)) *
          ∏ r : Fin p, rademacherSign (σ (f r)) * w (f r))
        (fun _ => rfl)]
    simp_rw [hflip_prod, hflip_mon, neg_mul, Finset.sum_neg_distrib]
  linarith

theorem prod_rademacherSign_eq_ite_even {n : ℕ} (σ : Fin n → Bool) :
    (if (Finset.univ.filter fun k : Fin n => σ k).card % 2 = 0 then (1 : ℝ) else 0) =
      (1 + ∏ k : Fin n, rademacherSign (σ k)) / 2 := by
  have hprod : ∀ s : Finset (Fin n),
      (∏ k ∈ s, rademacherSign (σ k)) =
        if (s.filter fun k => σ k).card % 2 = 0 then 1 else -1 := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty, Finset.filter_empty, Finset.card_empty,
        Nat.zero_mod, ↓reduceIte]
    | @insert a s ha ih =>
      have hna : a ∉ s.filter fun k => σ k := fun h => ha (Finset.mem_filter.1 h).1
      rw [Finset.prod_insert ha, Finset.filter_insert, ih]
      by_cases hsa : σ a
      · have hsa' : σ a = true := hsa
        simp only [hsa', ↓reduceIte, Finset.card_insert_of_notMem hna, rademacherSign]
        rcases Nat.mod_two_eq_zero_or_one (s.filter fun k => σ k).card with hc | hc
        · have hc1 : ((s.filter fun k => σ k).card + 1) % 2 ≠ 0 := by omega
          simp only [hc, hc1, ↓reduceIte]; norm_num
        · have hc1 : ((s.filter fun k => σ k).card + 1) % 2 = 0 := by omega
          simp only [hc, hc1, ↓reduceIte]; norm_num
      · simp only [hsa, Bool.false_eq_true, ↓reduceIte, rademacherSign, one_mul]
  rw [hprod Finset.univ]
  split_ifs <;> norm_num

theorem sum_evenSign_rademacher_eq {n p : ℕ} (hp : p < n) (w : Fin n → ℝ) :
    (∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool =>
        (Finset.univ.filter fun k => σ k).card % 2 = 0),
        (∑ k : Fin n, rademacherSign (σ k) * w k) ^ p) =
      (1 / 2 : ℝ) * ∑ σ : Fin n → Bool, (∑ k : Fin n, rademacherSign (σ k) * w k) ^ p := by
  have hfilt : (∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool =>
        (Finset.univ.filter fun k => σ k).card % 2 = 0),
        (∑ k : Fin n, rademacherSign (σ k) * w k) ^ p) =
      ∑ σ : Fin n → Bool,
        (if (Finset.univ.filter fun k : Fin n => σ k).card % 2 = 0 then (1 : ℝ) else 0) *
          (∑ k : Fin n, rademacherSign (σ k) * w k) ^ p := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => by split_ifs <;> simp only [one_mul, zero_mul]
  have hterm : ∀ σ : Fin n → Bool,
      (if (Finset.univ.filter fun k : Fin n => σ k).card % 2 = 0 then (1 : ℝ) else 0) *
        (∑ k : Fin n, rademacherSign (σ k) * w k) ^ p =
      (1 / 2 : ℝ) * ((∑ k : Fin n, rademacherSign (σ k) * w k) ^ p +
        (∏ k : Fin n, rademacherSign (σ k)) * (∑ k : Fin n, rademacherSign (σ k) * w k) ^ p) :=
    fun σ => by rw [prod_rademacherSign_eq_ite_even]; ring
  rw [hfilt]
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, rademacher_alt_zero hp w, add_zero]

private def boolFinSuccEquiv (n : ℕ) : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) where
  toFun p := Fin.cons p.1 p.2
  invFun σ := (σ 0, fun i => σ i.succ)
  left_inv := fun ⟨b, σ⟩ => Prod.ext rfl (by ext i; simp only [Fin.cons_succ])
  right_inv σ := by
    ext i
    exact Fin.cases (by simp only [Fin.cons_zero]) (fun _ => by simp only [Fin.cons_succ]) i

private theorem card_bool_fun_real (n : ℕ) :
    ((Finset.univ : Finset (Fin n → Bool)).card : ℝ) = (2 : ℝ) ^ n := by
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat]

private theorem rademacher_step {n p : ℕ} (w : Fin (n + 1) → ℝ) :
    (∑ σ : Fin (n + 1) → Bool, (∑ k : Fin (n + 1), rademacherSign (σ k) * w k) ^ p) =
      ∑ τ : Fin n → Bool,
        ((w 0 + ∑ k : Fin n, rademacherSign (τ k) * w k.succ) ^ p +
          (-w 0 + ∑ k : Fin n, rademacherSign (τ k) * w k.succ) ^ p) := by
  rw [← Fintype.sum_equiv (boolFinSuccEquiv n) _ _ (fun _ => rfl), Fintype.sum_prod_type]
  simp only [boolFinSuccEquiv, Equiv.coe_fn_mk, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Fintype.sum_bool]
  simp only [rademacherSign_false, rademacherSign_true, one_mul, neg_one_mul]
  ring

theorem rademacher_moment_two (n : ℕ) (w : Fin n → ℝ) :
    (∑ σ : Fin n → Bool, (∑ k : Fin n, rademacherSign (σ k) * w k) ^ 2) =
      (2 : ℝ) ^ n * (∑ i : Fin n, w i ^ 2) := by
  induction n with
  | zero => simp only [Fin.sum_univ_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero, mul_zero]
  | succ n ih =>
    rw [rademacher_step, Fin.sum_univ_succ]
    have hexp : ∀ τ : Fin n → Bool,
        (w 0 + ∑ k : Fin n, rademacherSign (τ k) * w k.succ) ^ 2 +
          (-w 0 + ∑ k : Fin n, rademacherSign (τ k) * w k.succ) ^ 2 =
        2 * w 0 ^ 2 + 2 * (∑ k : Fin n, rademacherSign (τ k) * w k.succ) ^ 2 := fun _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h0 : (∑ _τ : Fin n → Bool, w 0 ^ 2) = (2 : ℝ) ^ n * w 0 ^ 2 := by
      simp only [Finset.sum_const, nsmul_eq_mul, card_bool_fun_real]
    rw [h0, ih (fun i => w i.succ), pow_succ]
    ring

theorem rademacher_moment_four (n : ℕ) (w : Fin n → ℝ) :
    (∑ σ : Fin n → Bool, (∑ k : Fin n, rademacherSign (σ k) * w k) ^ 4) =
      (2 : ℝ) ^ n * (3 * (∑ i : Fin n, w i ^ 2) ^ 2 - 2 * (∑ i : Fin n, w i ^ 4)) := by
  induction n with
  | zero => simp only [Fin.sum_univ_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero, mul_zero, sub_self]
  | succ n ih =>
    rw [rademacher_step, Fin.sum_univ_succ (fun i => w i ^ 2), Fin.sum_univ_succ (fun i => w i ^ 4)]
    have hexp : ∀ τ : Fin n → Bool,
        (w 0 + ∑ k : Fin n, rademacherSign (τ k) * w k.succ) ^ 4 +
          (-w 0 + ∑ k : Fin n, rademacherSign (τ k) * w k.succ) ^ 4 =
        2 * w 0 ^ 4 +
          12 * w 0 ^ 2 * (∑ k : Fin n, rademacherSign (τ k) * w k.succ) ^ 2 +
          2 * (∑ k : Fin n, rademacherSign (τ k) * w k.succ) ^ 4 := fun _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h0 : (∑ _τ : Fin n → Bool, w 0 ^ 4) = (2 : ℝ) ^ n * w 0 ^ 4 := by
      simp only [Finset.sum_const, nsmul_eq_mul, card_bool_fun_real]
    rw [h0, rademacher_moment_two n (fun i => w i.succ), ih (fun i => w i.succ), pow_succ]
    ring

theorem rademacher_moment_six (n : ℕ) (w : Fin n → ℝ) :
    (∑ σ : Fin n → Bool, (∑ k : Fin n, rademacherSign (σ k) * w k) ^ 6) =
      (2 : ℝ) ^ n * (16 * (∑ i : Fin n, w i ^ 6) -
        30 * (∑ i : Fin n, w i ^ 4) * (∑ i : Fin n, w i ^ 2) +
        15 * (∑ i : Fin n, w i ^ 2) ^ 3) := by
  induction n with
  | zero => simp only [Fin.sum_univ_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero, mul_zero, sub_zero, add_zero]
  | succ n ih =>
    rw [rademacher_step, Fin.sum_univ_succ (fun i => w i ^ 2),
      Fin.sum_univ_succ (fun i => w i ^ 4), Fin.sum_univ_succ (fun i => w i ^ 6)]
    have hexp : ∀ τ : Fin n → Bool,
        (w 0 + ∑ k : Fin n, rademacherSign (τ k) * w k.succ) ^ 6 +
          (-w 0 + ∑ k : Fin n, rademacherSign (τ k) * w k.succ) ^ 6 =
        2 * w 0 ^ 6 +
          30 * w 0 ^ 4 * (∑ k : Fin n, rademacherSign (τ k) * w k.succ) ^ 2 +
          30 * w 0 ^ 2 * (∑ k : Fin n, rademacherSign (τ k) * w k.succ) ^ 4 +
          2 * (∑ k : Fin n, rademacherSign (τ k) * w k.succ) ^ 6 := fun _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h0 : (∑ _τ : Fin n → Bool, w 0 ^ 6) = (2 : ℝ) ^ n * w 0 ^ 6 := by
      simp only [Finset.sum_const, nsmul_eq_mul, card_bool_fun_real]
    rw [h0, rademacher_moment_two n (fun i => w i.succ),
      rademacher_moment_four n (fun i => w i.succ), ih (fun i => w i.succ), pow_succ]
    ring

theorem rademacher_moment_eight (n : ℕ) (w : Fin n → ℝ) :
    (∑ σ : Fin n → Bool, (∑ k : Fin n, rademacherSign (σ k) * w k) ^ 8) =
      (2 : ℝ) ^ n * (105 * (∑ i : Fin n, w i ^ 2) ^ 4 -
        420 * (∑ i : Fin n, w i ^ 2) ^ 2 * (∑ i : Fin n, w i ^ 4) +
        448 * (∑ i : Fin n, w i ^ 2) * (∑ i : Fin n, w i ^ 6) +
        140 * (∑ i : Fin n, w i ^ 4) ^ 2 - 272 * (∑ i : Fin n, w i ^ 8)) := by
  induction n with
  | zero => simp only [Fin.sum_univ_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero, mul_zero, sub_zero, add_zero]
  | succ n ih =>
    rw [rademacher_step, Fin.sum_univ_succ (fun i => w i ^ 2),
      Fin.sum_univ_succ (fun i => w i ^ 4), Fin.sum_univ_succ (fun i => w i ^ 6),
      Fin.sum_univ_succ (fun i => w i ^ 8)]
    have hexp : ∀ τ : Fin n → Bool,
        (w 0 + ∑ k : Fin n, rademacherSign (τ k) * w k.succ) ^ 8 +
          (-w 0 + ∑ k : Fin n, rademacherSign (τ k) * w k.succ) ^ 8 =
        2 * w 0 ^ 8 +
          56 * w 0 ^ 6 * (∑ k : Fin n, rademacherSign (τ k) * w k.succ) ^ 2 +
          140 * w 0 ^ 4 * (∑ k : Fin n, rademacherSign (τ k) * w k.succ) ^ 4 +
          56 * w 0 ^ 2 * (∑ k : Fin n, rademacherSign (τ k) * w k.succ) ^ 6 +
          2 * (∑ k : Fin n, rademacherSign (τ k) * w k.succ) ^ 8 := fun _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h0 : (∑ _τ : Fin n → Bool, w 0 ^ 8) = (2 : ℝ) ^ n * w 0 ^ 8 := by
      simp only [Finset.sum_const, nsmul_eq_mul, card_bool_fun_real]
    rw [h0, rademacher_moment_two n (fun i => w i.succ),
      rademacher_moment_four n (fun i => w i.succ),
      rademacher_moment_six n (fun i => w i.succ), ih (fun i => w i.succ), pow_succ]
    ring

theorem rademacher_moment_ten (n : ℕ) (w : Fin n → ℝ) :
    (∑ σ : Fin n → Bool, (∑ k : Fin n, rademacherSign (σ k) * w k) ^ 10) =
      (2 : ℝ) ^ n * (945 * (∑ i : Fin n, w i ^ 2) ^ 5 -
        6300 * (∑ i : Fin n, w i ^ 2) ^ 3 * (∑ i : Fin n, w i ^ 4) +
        10080 * (∑ i : Fin n, w i ^ 2) ^ 2 * (∑ i : Fin n, w i ^ 6) +
        6300 * (∑ i : Fin n, w i ^ 2) * (∑ i : Fin n, w i ^ 4) ^ 2 -
        12240 * (∑ i : Fin n, w i ^ 2) * (∑ i : Fin n, w i ^ 8) -
        6720 * (∑ i : Fin n, w i ^ 4) * (∑ i : Fin n, w i ^ 6) +
        7936 * (∑ i : Fin n, w i ^ 10)) := by
  induction n with
  | zero => simp only [Fin.sum_univ_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero, mul_zero, sub_zero, add_zero]
  | succ n ih =>
    rw [rademacher_step, Fin.sum_univ_succ (fun i => w i ^ 2),
      Fin.sum_univ_succ (fun i => w i ^ 4), Fin.sum_univ_succ (fun i => w i ^ 6),
      Fin.sum_univ_succ (fun i => w i ^ 8), Fin.sum_univ_succ (fun i => w i ^ 10)]
    have hexp : ∀ τ : Fin n → Bool,
        (w 0 + ∑ k : Fin n, rademacherSign (τ k) * w k.succ) ^ 10 +
          (-w 0 + ∑ k : Fin n, rademacherSign (τ k) * w k.succ) ^ 10 =
        2 * w 0 ^ 10 +
          90 * w 0 ^ 8 * (∑ k : Fin n, rademacherSign (τ k) * w k.succ) ^ 2 +
          420 * w 0 ^ 6 * (∑ k : Fin n, rademacherSign (τ k) * w k.succ) ^ 4 +
          420 * w 0 ^ 4 * (∑ k : Fin n, rademacherSign (τ k) * w k.succ) ^ 6 +
          90 * w 0 ^ 2 * (∑ k : Fin n, rademacherSign (τ k) * w k.succ) ^ 8 +
          2 * (∑ k : Fin n, rademacherSign (τ k) * w k.succ) ^ 10 := fun _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h0 : (∑ _τ : Fin n → Bool, w 0 ^ 10) = (2 : ℝ) ^ n * w 0 ^ 10 := by
      simp only [Finset.sum_const, nsmul_eq_mul, card_bool_fun_real]
    rw [h0, rademacher_moment_two n (fun i => w i.succ),
      rademacher_moment_four n (fun i => w i.succ),
      rademacher_moment_six n (fun i => w i.succ),
      rademacher_moment_eight n (fun i => w i.succ), ih (fun i => w i.succ), pow_succ]
    ring

end RademacherAndRoots

section DTypeRoots

/-- Canonical `D_d`-type vector with `s₁` at `i`, `s₂` at `j`, and `0` elsewhere. -/
@[expose] noncomputable def dTypeVec {d : ℕ} (i j : Fin d) (s₁ s₂ : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun k => (if k = i then s₁ else 0) + (if k = j then s₂ else 0))

/-- Finite `D_d`-type root set `{±c e_i ± c e_j : 0 ≤ i < j < d}` of size `4 * choose d 2`. -/
@[expose] noncomputable def dTypeRoots (d : ℕ) (c : ℝ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  open Classical in
  ((Finset.univ.filter fun p : Fin d × Fin d => p.1 < p.2) ×ˢ
    (Finset.univ ×ˢ Finset.univ)).image
    fun ⟨⟨i, j⟩, ⟨b₁, b₂⟩⟩ =>
      dTypeVec i j (rademacherSign b₁ * c) (rademacherSign b₂ * c)

theorem inner_dTypeVec {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) {i j : Fin d} (_hij : i ≠ j)
    (s₁ s₂ : ℝ) :
    inner ℝ u (dTypeVec i j s₁ s₂) = s₁ * u i + s₂ * u j := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dTypeVec]
  simp_rw [add_mul, Finset.sum_add_distrib]
  have h1 : (∑ k : Fin d, (if k = i then s₁ else 0) * u k) = s₁ * u i := by
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]
    · intro k _ hk; simp only [hk, ↓reduceIte, zero_mul]
    · simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff]
  have h2 : (∑ k : Fin d, (if k = j then s₂ else 0) * u k) = s₂ * u j := by
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]
    · intro k _ hk; simp only [hk, ↓reduceIte, zero_mul]
    · simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff]
  rw [h1, h2]

theorem norm_dTypeVec {d : ℕ} {i j : Fin d} (hij : i ≠ j) {c : ℝ} (hc : 0 ≤ c) (b₁ b₂ : Bool) :
    ‖dTypeVec i j (rademacherSign b₁ * c) (rademacherSign b₂ * c)‖ = Real.sqrt 2 * c := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hc),
    EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (by norm_num)]
  simp only [dTypeVec, Real.norm_eq_abs, sq_abs]
  have hterm : ∀ k : Fin d,
      ((if k = i then rademacherSign b₁ * c else 0) +
        (if k = j then rademacherSign b₂ * c else 0)) ^ 2 =
      (if k = i then c ^ 2 else 0) + (if k = j then c ^ 2 else 0) := fun k => by
    by_cases hki : k = i
    · subst hki
      simp only [↓reduceIte, hij, add_zero, mul_pow, rademacherSign_sq, one_mul]
    · by_cases hkj : k = j
      · subst hkj; simp only [hki, ↓reduceIte, zero_add, mul_pow, rademacherSign_sq, one_mul]
      · simp only [hki, hkj, ↓reduceIte, add_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

theorem mem_dTypeRoots_iff {d : ℕ} {c : ℝ} {v : EuclideanSpace ℝ (Fin d)} :
    v ∈ dTypeRoots d c ↔
      ∃ i j : Fin d, i < j ∧ ∃ b₁ b₂ : Bool,
        v = dTypeVec i j (rademacherSign b₁ * c) (rademacherSign b₂ * c) := by
  classical
  simp only [dTypeRoots, Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
    and_true, true_and, Prod.exists]
  constructor
  · rintro ⟨i, j, b₁, b₂, hij, rfl⟩
    exact ⟨i, j, hij, b₁, b₂, rfl⟩
  · rintro ⟨i, j, hij, b₁, b₂, rfl⟩
    exact ⟨i, j, b₁, b₂, hij, rfl⟩

private theorem pair_eq_pair_of_lt {α : Type*} [LinearOrder α] {a₁ b₁ a₂ b₂ : α}
    (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) (heq : ({a₁, b₁} : Finset α) = {a₂, b₂}) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have ha₁ : a₁ ∈ ({a₂, b₂} : Finset α) := heq ▸ Finset.mem_insert_self _ _
  have ha₂ : a₂ ∈ ({a₁, b₁} : Finset α) := heq.symm ▸ Finset.mem_insert_self _ _
  have hb₁ : b₁ ∈ ({a₂, b₂} : Finset α) :=
    heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hb₂ : b₂ ∈ ({a₁, b₁} : Finset α) :=
    heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁ ha₂ hb₁ hb₂
  rcases ha₁ with rfl | rfl <;> rcases ha₂ with h | h <;> rcases hb₁ with h' | h' <;>
    rcases hb₂ with h'' | h'' <;> exact ⟨by order, by order⟩

private theorem card_fin_lt_pairs (d : ℕ) :
    (Finset.univ.filter fun p : Fin d × Fin d => p.1 < p.2).card = Nat.choose d 2 := by
  let S : Finset (Fin d × Fin d) := Finset.univ.filter fun p => p.1 < p.2
  have hbij : S.card = (Finset.powersetCard 2 (Finset.univ : Finset (Fin d))).card := by
    refine Finset.card_bij (fun p _ => {p.1, p.2}) ?_ ?_ ?_
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, Finset.card_pair hp.ne⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      obtain ⟨hmin, hmax⟩ := pair_eq_pair_of_lt hp₁ hp₂ heq
      exact Prod.ext hmin hmax
    · intro A hA
      rw [Finset.mem_powersetCard] at hA
      rcases Finset.card_eq_two.1 hA.2 with ⟨x, y, hxy, rfl⟩
      rcases lt_or_gt_of_ne hxy with hlt | hlt
      · exact ⟨(x, y), Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      · exact ⟨(y, x), Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩, Finset.pair_comm y x⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private theorem dTypeRoots_injOn (d : ℕ) {c : ℝ} (hc : c ≠ 0) :
    Set.InjOn
      (fun ⟨⟨i, j⟩, ⟨b₁, b₂⟩⟩ =>
        dTypeVec i j (rademacherSign b₁ * c) (rademacherSign b₂ * c))
      (((Finset.univ.filter fun p : Fin d × Fin d => p.1 < p.2) ×ˢ
        ((Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset Bool)) :
          Finset ((Fin d × Fin d) × (Bool × Bool))) :
        Set ((Fin d × Fin d) × (Bool × Bool))) := by
  rintro ⟨⟨i₁, j₁⟩, ⟨a₁, b₁⟩⟩ h₁ ⟨⟨i₂, j₂⟩, ⟨a₂, b₂⟩⟩ h₂ heq
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter,
    Finset.mem_univ, true_and, and_true] at h₁ h₂
  have hcoord : ∀ k, (dTypeVec i₁ j₁ (rademacherSign a₁ * c) (rademacherSign b₁ * c)) k =
      (dTypeVec i₂ j₂ (rademacherSign a₂ * c) (rademacherSign b₂ * c)) k :=
    fun k => congrArg (fun v : EuclideanSpace ℝ (Fin d) => v k) heq
  have hne₀ : ∀ b : Bool, rademacherSign b * c ≠ 0 := fun b =>
    mul_ne_zero (by cases b <;> norm_num) hc
  have hsupp : ∀ i j a b (hij : i < j) (k : Fin d),
      (dTypeVec i j (rademacherSign a * c) (rademacherSign b * c)) k ≠ 0 ↔ k = i ∨ k = j := by
    intro i j a b hij k
    simp only [dTypeVec]
    constructor
    · intro hne
      by_contra h
      push Not at h
      simp only [h.1, h.2, ↓reduceIte, add_zero, ne_eq, not_true_eq_false] at hne
    · rintro (rfl | rfl)
      · simp only [↓reduceIte, hij.ne, add_zero, ne_eq, hne₀, not_false_eq_true]
      · simp only [hij.ne', ↓reduceIte, zero_add, ne_eq, hne₀, not_false_eq_true]
  have hset : ({i₁, j₁} : Finset (Fin d)) = {i₂, j₂} := by
    ext k
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rw [← hsupp i₁ j₁ a₁ b₁ h₁ k, hcoord k, hsupp i₂ j₂ a₂ b₂ h₂ k]
  obtain ⟨hi, hj⟩ := pair_eq_pair_of_lt h₁ h₂ hset
  subst hi hj
  have ha : a₁ = a₂ := by
    have hci := hcoord i₁
    simp only [dTypeVec, ↓reduceIte, h₁.ne, add_zero, mul_eq_mul_right_iff, hc, or_false] at hci
    cases a₁ <;> cases a₂ <;> simp only [rademacherSign_false, rademacherSign_true] at hci <;>
      first | rfl | norm_num at hci
  have hb : b₁ = b₂ := by
    have hcj := hcoord j₁
    simp only [dTypeVec, h₁.ne', ↓reduceIte, zero_add, mul_eq_mul_right_iff, hc, or_false] at hcj
    cases b₁ <;> cases b₂ <;> simp only [rademacherSign_false, rademacherSign_true] at hcj <;>
      first | rfl | norm_num at hcj
  subst ha hb
  rfl

theorem dTypeRoots_card {d : ℕ} {c : ℝ} (hc : c ≠ 0) :
    (dTypeRoots d c).card = 4 * Nat.choose d 2 := by
  classical
  rw [dTypeRoots, Finset.card_image_of_injOn (dTypeRoots_injOn d hc), Finset.card_product,
    Finset.card_product, card_fin_lt_pairs, Finset.card_univ, Fintype.card_bool]
  ring

theorem sum_dTypeRoots {d : ℕ} {c : ℝ} (hc : c ≠ 0) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    (∑ v ∈ dTypeRoots d c, f v) =
      ∑ i : Fin d, ∑ j : Fin d, if i < j then
        f (dTypeVec i j (-c) (-c)) + f (dTypeVec i j (-c) c) +
          f (dTypeVec i j c (-c)) + f (dTypeVec i j c c)
      else 0 := by
  classical
  rw [dTypeRoots, Finset.sum_image (fun x hx y hy h => dTypeRoots_injOn d hc hx hy h),
    Finset.sum_product, Finset.sum_filter, Fintype.sum_prod_type]
  simp_rw [Finset.sum_product, Fintype.sum_bool, rademacherSign_true, rademacherSign_false,
    neg_one_mul, one_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

theorem sum_lt_symm_eq {d : ℕ} (g : Fin d → Fin d → ℝ) (hsym : ∀ i j, g i j = g j i) :
    2 * (∑ i : Fin d, ∑ j : Fin d, if i < j then g i j else 0) =
      (∑ i : Fin d, ∑ j : Fin d, g i j) - ∑ i : Fin d, g i i := by
  have hsplit : ∀ i j : Fin d,
      (if i < j then g i j else 0) + (if j < i then g i j else 0) +
        (if i = j then g i j else 0) = g i j := fun i j => by
    rcases lt_trichotomy i j with h | rfl | h
    · simp only [h, h.not_gt, h.ne, ↓reduceIte, add_zero]
    · simp only [lt_self_iff_false, ↓reduceIte, zero_add]
    · simp only [h, h.not_gt, h.ne', ↓reduceIte, zero_add, add_zero]
  have htot :
      (∑ i : Fin d, ∑ j : Fin d, if i < j then g i j else 0) +
      (∑ i : Fin d, ∑ j : Fin d, if j < i then g i j else 0) +
      (∑ i : Fin d, ∑ j : Fin d, if i = j then g i j else 0) =
        ∑ i : Fin d, ∑ j : Fin d, g i j := by
    simp_rw [← Finset.sum_add_distrib, hsplit]
  have hswap :
      (∑ i : Fin d, ∑ j : Fin d, if j < i then g i j else 0) =
        ∑ i : Fin d, ∑ j : Fin d, if i < j then g i j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsym j i]
  have hdiag : (∑ i : Fin d, ∑ j : Fin d, if i = j then g i j else 0) = ∑ i : Fin d, g i i :=
    Finset.sum_congr rfl fun i _ => by simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  linarith

theorem sum_dTypeRoots_odd_eq_zero {d m : ℕ} {c : ℝ} (hc : c ≠ 0) (hm : Odd m)
    (u : EuclideanSpace ℝ (Fin d)) :
    (∑ v ∈ dTypeRoots d c, inner ℝ u v ^ m) = 0 := by
  rw [sum_dTypeRoots hc]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split_ifs with hij
  · rw [inner_dTypeVec u hij.ne, inner_dTypeVec u hij.ne, inner_dTypeVec u hij.ne,
      inner_dTypeVec u hij.ne]
    have hneg : ∀ a : ℝ, (-a) ^ m = -(a ^ m) := fun a => hm.neg_pow a
    have h1 : (-c * u i + -c * u j) = -(c * u i + c * u j) := by ring
    have h2 : (-c * u i + c * u j) = -(c * u i + -c * u j) := by ring
    rw [h1, h2, hneg, hneg]
    ring
  · rfl

theorem sum_dTypeRoots_evenPow_general {d m : ℕ} {c : ℝ} (hc : c ≠ 0) (hm : Even m)
    (u : EuclideanSpace ℝ (Fin d)) :
    (∑ v ∈ dTypeRoots d c, inner ℝ u v ^ m) =
      2 * c ^ m * ∑ i : Fin d, ∑ j : Fin d,
        if i < j then (u i + u j) ^ m + (u i - u j) ^ m else 0 := by
  rw [sum_dTypeRoots hc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hij
  · rw [inner_dTypeVec u hij.ne, inner_dTypeVec u hij.ne, inner_dTypeVec u hij.ne,
      inner_dTypeVec u hij.ne]
    have hneg : ∀ a : ℝ, (-a) ^ m = a ^ m := fun a => hm.neg_pow a
    have h1 : -c * u i + -c * u j = -(c * (u i + u j)) := by ring
    have h2 : -c * u i + c * u j = -(c * (u i - u j)) := by ring
    have h3 : c * u i + -c * u j = c * (u i - u j) := by ring
    have h4 : c * u i + c * u j = c * (u i + u j) := by ring
    rw [h1, h2, h3, h4, hneg, hneg, mul_pow, mul_pow]
    ring
  · rw [mul_zero]

private theorem sum_norm_sq_coords {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, u i ^ 2 = ‖u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]

theorem sum_dTypeRoots_pow_two {d : ℕ} {c : ℝ} (hc : c ≠ 0) (u : EuclideanSpace ℝ (Fin d)) :
    (∑ v ∈ dTypeRoots d c, inner ℝ u v ^ 2) =
      4 * ((d : ℝ) - 1) * c ^ 2 * ‖u‖ ^ 2 := by
  rw [sum_dTypeRoots_evenPow_general hc ⟨1, rfl⟩]
  have hterm : ∀ i j : Fin d, (u i + u j) ^ 2 + (u i - u j) ^ 2 = 2 * (u i ^ 2 + u j ^ 2) :=
    fun i j => by ring
  have hsym := sum_lt_symm_eq (fun i j => 2 * (u i ^ 2 + u j ^ 2)) (fun i j => by ring)
  simp_rw [hterm]
  have hfull : (∑ i : Fin d, ∑ j : Fin d, 2 * (u i ^ 2 + u j ^ 2)) =
      4 * (d : ℝ) * ‖u‖ ^ 2 := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, sum_norm_sq_coords]
    ring
  have hdiag : (∑ i : Fin d, 2 * (u i ^ 2 + u i ^ 2)) = 4 * ‖u‖ ^ 2 := by
    have h4 : ∀ i : Fin d, 2 * (u i ^ 2 + u i ^ 2) = 4 * u i ^ 2 := fun i => by ring
    simp_rw [h4, ← Finset.mul_sum, sum_norm_sq_coords]
  have hlt : (∑ i : Fin d, ∑ j : Fin d, if i < j then 2 * (u i ^ 2 + u j ^ 2) else 0) =
      (4 * (d : ℝ) * ‖u‖ ^ 2 - 4 * ‖u‖ ^ 2) / 2 := by linarith
  rw [hlt]; ring

theorem sum_dTypeRoots_pow_four {d : ℕ} {c : ℝ} (hc : c ≠ 0) (u : EuclideanSpace ℝ (Fin d)) :
    (∑ v ∈ dTypeRoots d c, inner ℝ u v ^ 4) =
      c ^ 4 * ((4 * (d : ℝ) - 16) * (∑ i : Fin d, u i ^ 4) + 12 * ‖u‖ ^ 4) := by
  rw [sum_dTypeRoots_evenPow_general hc ⟨2, rfl⟩]
  have hterm : ∀ i j : Fin d,
      (u i + u j) ^ 4 + (u i - u j) ^ 4 = 2 * (u i ^ 4 + 6 * u i ^ 2 * u j ^ 2 + u j ^ 4) :=
    fun i j => by ring
  have hsym := sum_lt_symm_eq (fun i j => 2 * (u i ^ 4 + 6 * u i ^ 2 * u j ^ 2 + u j ^ 4))
    (fun i j => by ring)
  simp_rw [hterm]
  have hfull : (∑ i : Fin d, ∑ j : Fin d, 2 * (u i ^ 4 + 6 * u i ^ 2 * u j ^ 2 + u j ^ 4)) =
      4 * (d : ℝ) * (∑ i : Fin d, u i ^ 4) + 12 * ‖u‖ ^ 4 := by
    have hprod : (∑ i : Fin d, ∑ j : Fin d, 12 * u i ^ 2 * u j ^ 2) = 12 * ‖u‖ ^ 4 := by
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sum_norm_sq_coords]; ring
    have hadd : ∀ i j : Fin d,
        2 * (u i ^ 4 + 6 * u i ^ 2 * u j ^ 2 + u j ^ 4) =
          (2 * u i ^ 4 + 2 * u j ^ 4) + 12 * u i ^ 2 * u j ^ 2 := fun i j => by ring
    simp_rw [hadd, Finset.sum_add_distrib, hprod, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have hdiag : (∑ i : Fin d, 2 * (u i ^ 4 + 6 * u i ^ 2 * u i ^ 2 + u i ^ 4)) =
      16 * (∑ i : Fin d, u i ^ 4) := by
    have h16 : ∀ i : Fin d, 2 * (u i ^ 4 + 6 * u i ^ 2 * u i ^ 2 + u i ^ 4) = 16 * u i ^ 4 :=
      fun i => by ring
    simp_rw [h16, ← Finset.mul_sum]
  have hlt : (∑ i : Fin d, ∑ j : Fin d,
      if i < j then 2 * (u i ^ 4 + 6 * u i ^ 2 * u j ^ 2 + u j ^ 4) else 0) =
      (4 * (d : ℝ) * (∑ i : Fin d, u i ^ 4) + 12 * ‖u‖ ^ 4 - 16 * (∑ i : Fin d, u i ^ 4)) / 2 := by
    linarith
  rw [hlt]; ring

theorem sum_dTypeRoots_pow_six {d : ℕ} {c : ℝ} (hc : c ≠ 0) (u : EuclideanSpace ℝ (Fin d)) :
    (∑ v ∈ dTypeRoots d c, inner ℝ u v ^ 6) =
      c ^ 6 * ((4 * (d : ℝ) - 64) * (∑ i : Fin d, u i ^ 6) +
        60 * (∑ i : Fin d, u i ^ 4) * ‖u‖ ^ 2) := by
  rw [sum_dTypeRoots_evenPow_general hc ⟨3, rfl⟩]
  have hterm : ∀ i j : Fin d,
      (u i + u j) ^ 6 + (u i - u j) ^ 6 =
        2 * (u i ^ 6 + 15 * u i ^ 4 * u j ^ 2 + 15 * u i ^ 2 * u j ^ 4 + u j ^ 6) :=
    fun i j => by ring
  have hsym := sum_lt_symm_eq
    (fun i j => 2 * (u i ^ 6 + 15 * u i ^ 4 * u j ^ 2 + 15 * u i ^ 2 * u j ^ 4 + u j ^ 6))
    (fun i j => by ring)
  simp_rw [hterm]
  have hfull : (∑ i : Fin d, ∑ j : Fin d,
      2 * (u i ^ 6 + 15 * u i ^ 4 * u j ^ 2 + 15 * u i ^ 2 * u j ^ 4 + u j ^ 6)) =
      4 * (d : ℝ) * (∑ i : Fin d, u i ^ 6) + 60 * (∑ i : Fin d, u i ^ 4) * ‖u‖ ^ 2 := by
    have hc1 : (∑ i : Fin d, ∑ j : Fin d, 30 * u i ^ 4 * u j ^ 2) =
        30 * (∑ i : Fin d, u i ^ 4) * ‖u‖ ^ 2 := by
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sum_norm_sq_coords]
    have hc2 : (∑ i : Fin d, ∑ j : Fin d, 30 * u i ^ 2 * u j ^ 4) =
        30 * (∑ i : Fin d, u i ^ 4) * ‖u‖ ^ 2 := by
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sum_norm_sq_coords]; ring
    have hadd : ∀ i j : Fin d,
        2 * (u i ^ 6 + 15 * u i ^ 4 * u j ^ 2 + 15 * u i ^ 2 * u j ^ 4 + u j ^ 6) =
          ((2 * u i ^ 6 + 2 * u j ^ 6) + 30 * u i ^ 4 * u j ^ 2) + 30 * u i ^ 2 * u j ^ 4 :=
      fun i j => by ring
    simp_rw [hadd, Finset.sum_add_distrib, hc1, hc2, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have hdiag : (∑ i : Fin d,
      2 * (u i ^ 6 + 15 * u i ^ 4 * u i ^ 2 + 15 * u i ^ 2 * u i ^ 4 + u i ^ 6)) =
      64 * (∑ i : Fin d, u i ^ 6) := by
    have h64 : ∀ i : Fin d,
        2 * (u i ^ 6 + 15 * u i ^ 4 * u i ^ 2 + 15 * u i ^ 2 * u i ^ 4 + u i ^ 6) =
          64 * u i ^ 6 := fun i => by ring
    simp_rw [h64, ← Finset.mul_sum]
  have hlt : (∑ i : Fin d, ∑ j : Fin d,
      if i < j then 2 * (u i ^ 6 + 15 * u i ^ 4 * u j ^ 2 +
        15 * u i ^ 2 * u j ^ 4 + u j ^ 6) else 0) =
      (4 * (d : ℝ) * (∑ i : Fin d, u i ^ 6) + 60 * (∑ i : Fin d, u i ^ 4) * ‖u‖ ^ 2 -
        64 * (∑ i : Fin d, u i ^ 6)) / 2 := by linarith
  rw [hlt]; ring

theorem sum_dTypeRoots_pow_eight {d : ℕ} {c : ℝ} (hc : c ≠ 0) (u : EuclideanSpace ℝ (Fin d)) :
    (∑ v ∈ dTypeRoots d c, inner ℝ u v ^ 8) =
      c ^ 8 * ((4 * (d : ℝ) - 256) * (∑ i : Fin d, u i ^ 8) +
        112 * (∑ i : Fin d, u i ^ 6) * ‖u‖ ^ 2 + 140 * (∑ i : Fin d, u i ^ 4) ^ 2) := by
  rw [sum_dTypeRoots_evenPow_general hc ⟨4, rfl⟩]
  have hterm : ∀ i j : Fin d, (u i + u j) ^ 8 + (u i - u j) ^ 8 =
      2 * (u i ^ 8 + 28 * u i ^ 6 * u j ^ 2 + 70 * u i ^ 4 * u j ^ 4 +
        28 * u i ^ 2 * u j ^ 6 + u j ^ 8) := fun i j => by ring
  have hsym := sum_lt_symm_eq (fun i j => 2 * (u i ^ 8 + 28 * u i ^ 6 * u j ^ 2 +
    70 * u i ^ 4 * u j ^ 4 + 28 * u i ^ 2 * u j ^ 6 + u j ^ 8)) (fun i j => by ring)
  simp_rw [hterm]
  have hfull : (∑ i : Fin d, ∑ j : Fin d, 2 * (u i ^ 8 + 28 * u i ^ 6 * u j ^ 2 +
      70 * u i ^ 4 * u j ^ 4 + 28 * u i ^ 2 * u j ^ 6 + u j ^ 8)) =
      4 * (d : ℝ) * (∑ i : Fin d, u i ^ 8) + 112 * (∑ i : Fin d, u i ^ 6) * ‖u‖ ^ 2 +
        140 * (∑ i : Fin d, u i ^ 4) ^ 2 := by
    have hc1 : (∑ i : Fin d, ∑ j : Fin d, 56 * u i ^ 6 * u j ^ 2) =
        56 * (∑ i : Fin d, u i ^ 6) * ‖u‖ ^ 2 := by
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sum_norm_sq_coords]
    have hc2 : (∑ i : Fin d, ∑ j : Fin d, 56 * u i ^ 2 * u j ^ 6) =
        56 * (∑ i : Fin d, u i ^ 6) * ‖u‖ ^ 2 := by
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sum_norm_sq_coords]; ring
    have hc3 : (∑ i : Fin d, ∑ j : Fin d, 140 * u i ^ 4 * u j ^ 4) =
        140 * (∑ i : Fin d, u i ^ 4) ^ 2 := by
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]; ring
    have hadd : ∀ i j : Fin d,
        2 * (u i ^ 8 + 28 * u i ^ 6 * u j ^ 2 + 70 * u i ^ 4 * u j ^ 4 +
          28 * u i ^ 2 * u j ^ 6 + u j ^ 8) =
          (((2 * u i ^ 8 + 2 * u j ^ 8) + 56 * u i ^ 6 * u j ^ 2) +
            140 * u i ^ 4 * u j ^ 4) + 56 * u i ^ 2 * u j ^ 6 := fun i j => by ring
    simp_rw [hadd, Finset.sum_add_distrib, hc1, hc2, hc3, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have hdiag : (∑ i : Fin d, 2 * (u i ^ 8 + 28 * u i ^ 6 * u i ^ 2 +
      70 * u i ^ 4 * u i ^ 4 + 28 * u i ^ 2 * u i ^ 6 + u i ^ 8)) =
      256 * (∑ i : Fin d, u i ^ 8) := by
    have h256 : ∀ i : Fin d, 2 * (u i ^ 8 + 28 * u i ^ 6 * u i ^ 2 +
        70 * u i ^ 4 * u i ^ 4 + 28 * u i ^ 2 * u i ^ 6 + u i ^ 8) = 256 * u i ^ 8 :=
      fun i => by ring
    simp_rw [h256, ← Finset.mul_sum]
  have hlt : (∑ i : Fin d, ∑ j : Fin d,
      if i < j then 2 * (u i ^ 8 + 28 * u i ^ 6 * u j ^ 2 + 70 * u i ^ 4 * u j ^ 4 +
        28 * u i ^ 2 * u j ^ 6 + u j ^ 8) else 0) =
      (4 * (d : ℝ) * (∑ i : Fin d, u i ^ 8) + 112 * (∑ i : Fin d, u i ^ 6) * ‖u‖ ^ 2 +
        140 * (∑ i : Fin d, u i ^ 4) ^ 2 - 256 * (∑ i : Fin d, u i ^ 8)) / 2 := by linarith
  rw [hlt]; ring

theorem sum_dTypeRoots_pow_ten {d : ℕ} {c : ℝ} (hc : c ≠ 0) (u : EuclideanSpace ℝ (Fin d)) :
    (∑ v ∈ dTypeRoots d c, inner ℝ u v ^ 10) =
      c ^ 10 * ((4 * (d : ℝ) - 1024) * (∑ i : Fin d, u i ^ 10) +
        180 * (∑ i : Fin d, u i ^ 8) * ‖u‖ ^ 2 +
        840 * (∑ i : Fin d, u i ^ 6) * (∑ i : Fin d, u i ^ 4)) := by
  rw [sum_dTypeRoots_evenPow_general hc ⟨5, rfl⟩]
  have hterm : ∀ i j : Fin d, (u i + u j) ^ 10 + (u i - u j) ^ 10 =
      2 * (u i ^ 10 + 45 * u i ^ 8 * u j ^ 2 + 210 * u i ^ 6 * u j ^ 4 +
        210 * u i ^ 4 * u j ^ 6 + 45 * u i ^ 2 * u j ^ 8 + u j ^ 10) := fun i j => by ring
  have hsym := sum_lt_symm_eq (fun i j => 2 * (u i ^ 10 + 45 * u i ^ 8 * u j ^ 2 +
    210 * u i ^ 6 * u j ^ 4 + 210 * u i ^ 4 * u j ^ 6 + 45 * u i ^ 2 * u j ^ 8 + u j ^ 10))
    (fun i j => by ring)
  simp_rw [hterm]
  have hfull : (∑ i : Fin d, ∑ j : Fin d, 2 * (u i ^ 10 + 45 * u i ^ 8 * u j ^ 2 +
      210 * u i ^ 6 * u j ^ 4 + 210 * u i ^ 4 * u j ^ 6 +
      45 * u i ^ 2 * u j ^ 8 + u j ^ 10)) =
      4 * (d : ℝ) * (∑ i : Fin d, u i ^ 10) + 180 * (∑ i : Fin d, u i ^ 8) * ‖u‖ ^ 2 +
        840 * (∑ i : Fin d, u i ^ 6) * (∑ i : Fin d, u i ^ 4) := by
    have hc1 : (∑ i : Fin d, ∑ j : Fin d, 90 * u i ^ 8 * u j ^ 2) =
        90 * (∑ i : Fin d, u i ^ 8) * ‖u‖ ^ 2 := by
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sum_norm_sq_coords]
    have hc2 : (∑ i : Fin d, ∑ j : Fin d, 90 * u i ^ 2 * u j ^ 8) =
        90 * (∑ i : Fin d, u i ^ 8) * ‖u‖ ^ 2 := by
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sum_norm_sq_coords]; ring
    have hc3 : (∑ i : Fin d, ∑ j : Fin d, 420 * u i ^ 6 * u j ^ 4) =
        420 * (∑ i : Fin d, u i ^ 6) * (∑ i : Fin d, u i ^ 4) := by
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    have hc4 : (∑ i : Fin d, ∑ j : Fin d, 420 * u i ^ 4 * u j ^ 6) =
        420 * (∑ i : Fin d, u i ^ 6) * (∑ i : Fin d, u i ^ 4) := by
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]; ring
    have hadd : ∀ i j : Fin d,
        2 * (u i ^ 10 + 45 * u i ^ 8 * u j ^ 2 + 210 * u i ^ 6 * u j ^ 4 +
          210 * u i ^ 4 * u j ^ 6 + 45 * u i ^ 2 * u j ^ 8 + u j ^ 10) =
          ((((2 * u i ^ 10 + 2 * u j ^ 10) + 90 * u i ^ 8 * u j ^ 2) +
            420 * u i ^ 6 * u j ^ 4) + 420 * u i ^ 4 * u j ^ 6) + 90 * u i ^ 2 * u j ^ 8 :=
      fun i j => by ring
    simp_rw [hadd, Finset.sum_add_distrib, hc1, hc2, hc3, hc4, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have hdiag : (∑ i : Fin d, 2 * (u i ^ 10 + 45 * u i ^ 8 * u i ^ 2 +
      210 * u i ^ 6 * u i ^ 4 + 210 * u i ^ 4 * u i ^ 6 +
      45 * u i ^ 2 * u i ^ 8 + u i ^ 10)) = 1024 * (∑ i : Fin d, u i ^ 10) := by
    have h1024 : ∀ i : Fin d, 2 * (u i ^ 10 + 45 * u i ^ 8 * u i ^ 2 +
        210 * u i ^ 6 * u i ^ 4 + 210 * u i ^ 4 * u i ^ 6 +
        45 * u i ^ 2 * u i ^ 8 + u i ^ 10) = 1024 * u i ^ 10 := fun i => by ring
    simp_rw [h1024, ← Finset.mul_sum]
  have hlt : (∑ i : Fin d, ∑ j : Fin d,
      if i < j then 2 * (u i ^ 10 + 45 * u i ^ 8 * u j ^ 2 + 210 * u i ^ 6 * u j ^ 4 +
        210 * u i ^ 4 * u j ^ 6 + 45 * u i ^ 2 * u j ^ 8 + u j ^ 10) else 0) =
      (4 * (d : ℝ) * (∑ i : Fin d, u i ^ 10) + 180 * (∑ i : Fin d, u i ^ 8) * ‖u‖ ^ 2 +
        840 * (∑ i : Fin d, u i ^ 6) * (∑ i : Fin d, u i ^ 4) -
        1024 * (∑ i : Fin d, u i ^ 10)) / 2 := by linarith
  rw [hlt]; ring

theorem mem_dTypeRoots_one_of_int_sq_eq_two {d : ℕ} {v : EuclideanSpace ℝ (Fin d)}
    (hz : ∀ k : Fin d, ∃ z : ℤ, v k = z) (hn : ‖v‖ = Real.sqrt 2) :
    v ∈ dTypeRoots d 1 := by
  choose z hz using hz
  have hsq : ∑ k : Fin d, z k ^ 2 = 2 := by
    have h2 : (∑ k : Fin d, ((z k : ℝ)) ^ 2) = (2 : ℝ) := by
      have hn2 : ‖v‖ ^ 2 = 2 := by rw [hn, Real.sq_sqrt (by norm_num)]
      rw [← hn2, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun k _ => by rw [Real.norm_eq_abs, sq_abs, hz k]
    exact_mod_cast h2
  have hzk : ∀ k : Fin d, z k = -1 ∨ z k = 0 ∨ z k = 1 := fun k => by
    have hle : z k ^ 2 ≤ 2 := hsq ▸ Finset.single_le_sum (fun m _ => sq_nonneg (z m))
      (Finset.mem_univ k)
    have : |z k| ≤ 1 := by nlinarith [sq_abs (z k)]
    rcases abs_le.1 this with ⟨_, _⟩
    omega
  have hcnt : (Finset.univ.filter fun k : Fin d => z k ≠ 0).card = 2 := by
    rw [Finset.card_filter]
    have heach : ∀ k : Fin d, (if z k ≠ 0 then (1 : ℕ) else 0) = (z k ^ 2).toNat := fun k => by
      rcases hzk k with h | h | h <;> simp [h]
    have hsum : (∑ k : Fin d, (z k ^ 2).toNat : ℤ) = ∑ k : Fin d, z k ^ 2 := by
      exact Finset.sum_congr rfl fun k _ => Int.toNat_of_nonneg (sq_nonneg _)
    have hnat : ∑ k : Fin d, (z k ^ 2).toNat = 2 := by exact_mod_cast hsum.trans hsq
    simpa only [heach] using hnat
  rcases Finset.card_eq_two.1 hcnt with ⟨a, b, hab, hpair⟩
  have hmem : ∀ i j : Fin d, i < j → (Finset.univ.filter fun k : Fin d => z k ≠ 0) = {i, j} →
      v ∈ dTypeRoots d 1 := by
    intro i j hij hfilt
    have hne0 : ∀ k, z k ≠ 0 ↔ k = i ∨ k = j := fun k => by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton] using Finset.ext_iff.1 hfilt k
    have hi : z i = -1 ∨ z i = 1 := by
      rcases hzk i with h | h | h
      · exact Or.inl h
      · exact absurd ((hne0 i).2 (Or.inl rfl)) (by simp [h])
      · exact Or.inr h
    have hj : z j = -1 ∨ z j = 1 := by
      rcases hzk j with h | h | h
      · exact Or.inl h
      · exact absurd ((hne0 j).2 (Or.inr rfl)) (by simp [h])
      · exact Or.inr h
    rw [mem_dTypeRoots_iff]
    refine ⟨i, j, hij, decide (z i = -1), decide (z j = -1), ?_⟩
    ext k; rw [hz k]
    by_cases hki : k = i
    · subst hki; simp only [dTypeVec, mul_one, ↓reduceIte, hij.ne, add_zero]
      rcases hi with h | h <;> simp [h]
    · by_cases hkj : k = j
      · subst hkj; simp only [dTypeVec, mul_one, hij.ne', ↓reduceIte, zero_add]
        rcases hj with h | h <;> simp [h]
      · have hk0 : z k = 0 := by by_contra h; exact (hne0 k).1 h |>.elim hki hkj
        simp only [dTypeVec, mul_one, hki, hkj, ↓reduceIte, add_zero, hk0, Int.cast_zero]
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · exact hmem a b hlt hpair
  · exact hmem b a hlt (hpair.trans (Finset.pair_comm a b))

end DTypeRoots

section ShellSymmetry

theorem sum_eq_zero_of_antipodal {d m : ℕ} (hm : Odd m) {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hanti : ∀ v ∈ S, -v ∈ S) (u : EuclideanSpace ℝ (Fin d)) :
    (∑ v ∈ S, inner ℝ u v ^ m) = 0 := by
  have heq : (∑ v ∈ S, inner ℝ u (-v) ^ m) = ∑ v ∈ S, inner ℝ u v ^ m :=
    Finset.sum_bij (fun v _ => -v) hanti (fun _ _ _ _ h => neg_inj.1 h)
      (fun v hv => ⟨-v, hanti v hv, neg_neg v⟩) (fun _ _ => rfl)
  have hneg : (∑ v ∈ S, inner ℝ u (-v) ^ m) = -(∑ v ∈ S, inner ℝ u v ^ m) := by
    simp_rw [inner_neg_right, hm.neg_pow, Finset.sum_neg_distrib]
  linarith

theorem sum_coord_pow_eq {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hperm : ∀ π : Equiv.Perm (Fin d), ∀ v ∈ S, permVec π v ∈ S) (k : ℕ) (i j : Fin d) :
    (∑ v ∈ S, v i ^ k) = ∑ v ∈ S, v j ^ k :=
  Finset.sum_bij (fun v _ => permVec (Equiv.swap i j) v) (fun v hv => hperm _ v hv)
    (fun _ _ _ _ h => by
      simpa only [permVec_inv_left] using congrArg (permVec (Equiv.swap i j)⁻¹) h)
    (fun v hv => ⟨permVec (Equiv.swap i j)⁻¹ v, hperm _ v hv, permVec_inv_right _ v⟩)
    (fun _ _ => by simp only [permVec, Equiv.swap_apply_right])

private theorem exists_perm_pair {d : ℕ} {i₁ j₁ i₂ j₂ : Fin d} (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂) :
    ∃ π : Equiv.Perm (Fin d), π i₂ = i₁ ∧ π j₂ = j₁ := by
  let π₁ := Equiv.swap i₁ i₂
  have h1i : π₁ i₂ = i₁ := Equiv.swap_apply_right i₁ i₂
  have hj2_ne : π₁ j₂ ≠ i₁ := fun h => h₂ (π₁.injective (h.trans h1i.symm)).symm
  refine ⟨Equiv.swap j₁ (π₁ j₂) * π₁, ?_, ?_⟩
  · simp only [Equiv.Perm.coe_mul, Function.comp_apply, h1i,
      Equiv.swap_apply_of_ne_of_ne h₁ hj2_ne.symm]
  · simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_right]

private theorem exists_perm_triple {d : ℕ} {i₁ j₁ k₁ i₂ j₂ k₂ : Fin d}
    (h₁ : i₁ ≠ j₁ ∧ i₁ ≠ k₁ ∧ j₁ ≠ k₁) (h₂ : i₂ ≠ j₂ ∧ i₂ ≠ k₂ ∧ j₂ ≠ k₂) :
    ∃ π : Equiv.Perm (Fin d), π i₂ = i₁ ∧ π j₂ = j₁ ∧ π k₂ = k₁ := by
  obtain ⟨π₂, h2i, h2j⟩ := exists_perm_pair h₁.1 h₂.1
  have hk1 : π₂ k₂ ≠ i₁ := fun h => h₂.2.1 (π₂.injective (h.trans h2i.symm)).symm
  have hk2 : π₂ k₂ ≠ j₁ := fun h => h₂.2.2 (π₂.injective (h.trans h2j.symm)).symm
  refine ⟨Equiv.swap k₁ (π₂ k₂) * π₂, ?_, ?_, ?_⟩
  · simp only [Equiv.Perm.coe_mul, Function.comp_apply, h2i,
      Equiv.swap_apply_of_ne_of_ne h₁.2.1 hk1.symm]
  · simp only [Equiv.Perm.coe_mul, Function.comp_apply, h2j,
      Equiv.swap_apply_of_ne_of_ne h₁.2.2 hk2.symm]
  · simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_right]

theorem sum_coord_pow_pair_eq {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hperm : ∀ π : Equiv.Perm (Fin d), ∀ v ∈ S, permVec π v ∈ S) (a b : ℕ)
    {i₁ j₁ i₂ j₂ : Fin d} (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂) :
    (∑ v ∈ S, v i₁ ^ a * v j₁ ^ b) = ∑ v ∈ S, v i₂ ^ a * v j₂ ^ b := by
  obtain ⟨π, hpi, hpj⟩ := exists_perm_pair h₁ h₂
  exact Finset.sum_bij (fun v _ => permVec π v) (fun v hv => hperm π v hv)
    (fun _ _ _ _ h => by simpa only [permVec_inv_left] using congrArg (permVec π⁻¹) h)
    (fun v hv => ⟨permVec π⁻¹ v, hperm π⁻¹ v hv, permVec_inv_right π v⟩)
    (fun _ _ => by simp only [permVec, hpi, hpj])

theorem sum_coord_pair_sq_eq {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hperm : ∀ π : Equiv.Perm (Fin d), ∀ v ∈ S, permVec π v ∈ S)
    {i₁ j₁ i₂ j₂ : Fin d} (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂) :
    (∑ v ∈ S, v i₁ ^ 2 * v j₁ ^ 2) = ∑ v ∈ S, v i₂ ^ 2 * v j₂ ^ 2 :=
  sum_coord_pow_pair_eq hperm 2 2 h₁ h₂

theorem sum_coord_triple_sq_eq {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hperm : ∀ π : Equiv.Perm (Fin d), ∀ v ∈ S, permVec π v ∈ S)
    {i₁ j₁ k₁ i₂ j₂ k₂ : Fin d}
    (h₁ : i₁ ≠ j₁ ∧ i₁ ≠ k₁ ∧ j₁ ≠ k₁) (h₂ : i₂ ≠ j₂ ∧ i₂ ≠ k₂ ∧ j₂ ≠ k₂) :
    (∑ v ∈ S, v i₁ ^ 2 * v j₁ ^ 2 * v k₁ ^ 2) = ∑ v ∈ S, v i₂ ^ 2 * v j₂ ^ 2 * v k₂ ^ 2 := by
  obtain ⟨π, hpi, hpj, hpk⟩ := exists_perm_triple h₁ h₂
  exact Finset.sum_bij (fun v _ => permVec π v) (fun v hv => hperm π v hv)
    (fun _ _ _ _ h => by simpa only [permVec_inv_left] using congrArg (permVec π⁻¹) h)
    (fun v hv => ⟨permVec π⁻¹ v, hperm π⁻¹ v hv, permVec_inv_right π v⟩)
    (fun _ _ => by simp only [permVec, hpi, hpj, hpk])

theorem sum_inner_sq_of_symm {d : ℕ} (hd : 0 < d)
    {S : Finset (EuclideanSpace ℝ (Fin d))} {r : ℝ} (hsph : ∀ v ∈ S, ‖v‖ = r)
    (hperm : ∀ π : Equiv.Perm (Fin d), ∀ v ∈ S, permVec π v ∈ S)
    (hsign : ∀ i j : Fin d, i ≠ j → ∀ v ∈ S,
      flipSignVec (fun k => decide (k = i ∨ k = j)) v ∈ S)
    (hd2 : 2 < d) (u : EuclideanSpace ℝ (Fin d)) :
    (∑ v ∈ S, inner ℝ u v ^ 2) = (r ^ 2 / d) * S.card * ‖u‖ ^ 2 := by
  have hflip : ∀ i j : Fin d, i ≠ j → (∑ v ∈ S, v i * v j) = 0 := fun i j hij => by
    have hc : ({i, j} : Finset (Fin d)).card < (Finset.univ : Finset (Fin d)).card := by
      calc ({i, j} : Finset (Fin d)).card ≤ 2 := Finset.card_le_two
        _ < d := hd2
        _ = (Finset.univ : Finset (Fin d)).card := (Fintype.card_fin d).symm
    obtain ⟨k₀, -, hk₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk₀
    have hk₀i : i ≠ k₀ := fun h => hk₀.1 h.symm
    have hk₀j : j ≠ k₀ := fun h => hk₀.2 h.symm
    let σ : Fin d → Bool := fun k => decide (k = i ∨ k = k₀)
    have hbij : (∑ v ∈ S, (flipSignVec σ v) i * (flipSignVec σ v) j) = ∑ v ∈ S, v i * v j :=
      Finset.sum_bij (fun v _ => flipSignVec σ v) (fun v hv => hsign i k₀ hk₀i v hv)
        (fun _ _ _ _ h => by
          simpa only [flipSignVec_involutive] using congrArg (flipSignVec σ) h)
        (fun v hv => ⟨flipSignVec σ v, hsign i k₀ hk₀i v hv, flipSignVec_involutive σ v⟩)
        (fun _ _ => rfl)
    have hneg : (∑ v ∈ S, (flipSignVec σ v) i * (flipSignVec σ v) j) = -(∑ v ∈ S, v i * v j) := by
      simp_rw [flipSignVec]
      have hsi : rademacherSign (σ i) = -1 := by
        simp only [σ, true_or, decide_true, rademacherSign_true]
      have hsj : rademacherSign (σ j) = 1 := by
        simp only [σ, hij.symm, hk₀j, or_self, decide_false, rademacherSign_false]
      simp_rw [hsi, hsj, neg_one_mul, one_mul, neg_mul, Finset.sum_neg_distrib]
    linarith
  have hexp : (∑ v ∈ S, inner ℝ u v ^ 2) =
      ∑ i : Fin d, ∑ j : Fin d, (u i * u j) * ∑ v ∈ S, v i * v j := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sq, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun v _ => by ring
  let i₀ : Fin d := ⟨0, hd⟩
  have hdiag : ∀ i : Fin d, (∑ j : Fin d, (u i * u j) * ∑ v ∈ S, v i * v j) =
      u i ^ 2 * ∑ v ∈ S, v i₀ ^ 2 := fun i => by
    rw [Finset.sum_eq_single i]
    · have hv : (∑ v ∈ S, v i * v i) = ∑ v ∈ S, v i₀ ^ 2 := by
        rw [Finset.sum_congr rfl fun v _ => (sq _).symm, sum_coord_pow_eq hperm 2 i i₀]
      rw [hv]
      ring
    · intro j _ hji
      rw [hflip i j hji.symm, mul_zero]
    · simp
  have hsum_v : (d : ℝ) * ∑ v ∈ S, v i₀ ^ 2 = r ^ 2 * S.card := by
    have hnorm_v : (∑ v ∈ S, ∑ i : Fin d, v i ^ 2) = r ^ 2 * S.card := by
      rw [Finset.sum_congr rfl fun v hv => by rw [sum_norm_sq_coords, hsph v hv],
        Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [Finset.sum_comm] at hnorm_v
    simp_rw [fun i => sum_coord_pow_eq hperm 2 i i₀, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hnorm_v
    exact hnorm_v
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  have hv0 : (∑ v ∈ S, v i₀ ^ 2) = r ^ 2 / d * S.card := by
    field_simp
    linarith
  rw [hexp]
  simp_rw [hdiag, ← Finset.sum_mul, sum_norm_sq_coords, hv0]
  ring

private theorem cube_term_split {d : ℕ} (a : Fin d → ℝ) (i j k : Fin d) :
    a i * a j * a k =
      (if i = j ∧ j = k then a i ^ 3 else 0) +
      ((if i = j ∧ i ≠ k then a i ^ 2 * a k else 0) +
       (if i = k ∧ i ≠ j then a i ^ 2 * a j else 0) +
       (if j = k ∧ j ≠ i then a j ^ 2 * a i else 0)) +
      (if i ≠ j ∧ i ≠ k ∧ j ≠ k then a i * a j * a k else 0) := by
  by_cases hij : i = j
  · subst hij
    by_cases hik : i = k
    · subst hik
      simp only [eq_self, and_self, ne_eq, not_true_eq_false, and_false, ↓reduceIte, add_zero]
      ring
    · simp only [eq_self, hik, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte,
        and_false, and_true, add_zero, zero_add]
      ring
  · by_cases hik : i = k
    · subst hik
      have hjk : i ≠ j := hij
      simp only [eq_self, hjk, Ne.symm hjk, ne_eq, not_true_eq_false, not_false_eq_true,
        ↓reduceIte, and_false, and_true, add_zero, zero_add]
      ring
    · by_cases hjk : j = k
      · subst hjk
        simp only [eq_self, hij, Ne.symm hij, ne_eq, not_true_eq_false, not_false_eq_true,
          ↓reduceIte, and_false, and_true, add_zero, zero_add]
        ring
      · simp only [hij, hik, hjk, ne_eq, not_false_eq_true, ↓reduceIte, and_false, false_and,
          true_and, add_zero, zero_add]

theorem sum_cube_eq_split {d : ℕ} (a : Fin d → ℝ) :
    (∑ i : Fin d, a i) ^ 3 = (∑ i : Fin d, a i ^ 3) +
      3 * (∑ i : Fin d, ∑ j : Fin d, if i ≠ j then a i ^ 2 * a j else 0) +
      (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
        if i ≠ j ∧ i ≠ k ∧ j ≠ k then a i * a j * a k else 0) := by
  have h3 : (∑ i : Fin d, a i) ^ 3 =
      ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, a i * a j * a k := by
    rw [pow_succ, pow_two, Finset.sum_mul, Finset.sum_mul, Finset.sum_comm]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by ring
  have hite : ∀ (x : Fin d) (P : Prop) [Decidable P] (v : ℝ),
      (∑ k : Fin d, if x = k ∧ P then v else 0) = if P then v else 0 := fun x P _ v => by
    by_cases hP : P
    · simp [hP]
    · simp [hP]
  have hd : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
      if i = j ∧ j = k then a i ^ 3 else 0) = ∑ i : Fin d, a i ^ 3 :=
    Finset.sum_congr rfl fun i _ => by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [hji.symm]
      · simp
  have h1 : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
      if i = j ∧ i ≠ k then a i ^ 2 * a k else 0) =
      ∑ i : Fin d, ∑ k : Fin d, if i ≠ k then a i ^ 2 * a k else 0 :=
    Finset.sum_congr rfl fun i _ => by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [hji.symm]
      · simp
  have h2 : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
      if i = k ∧ i ≠ j then a i ^ 2 * a j else 0) =
      ∑ i : Fin d, ∑ j : Fin d, if i ≠ j then a i ^ 2 * a j else 0 :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hite i (i ≠ j) _
  have h3' : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
      if j = k ∧ j ≠ i then a j ^ 2 * a i else 0) =
      ∑ j : Fin d, ∑ i : Fin d, if j ≠ i then a j ^ 2 * a i else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => hite j (j ≠ i) _
  have hsplit : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, a i * a j * a k) =
      ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
        ((if i = j ∧ j = k then a i ^ 3 else 0) +
         ((if i = j ∧ i ≠ k then a i ^ 2 * a k else 0) +
          (if i = k ∧ i ≠ j then a i ^ 2 * a j else 0) +
          (if j = k ∧ j ≠ i then a j ^ 2 * a i else 0)) +
         (if i ≠ j ∧ i ≠ k ∧ j ≠ k then a i * a j * a k else 0)) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => cube_term_split a i j k
  rw [h3, hsplit]
  simp only [Finset.sum_add_distrib]
  rw [hd, h1, h2, h3']
  ring

theorem sum_ne_pair_eq {d : ℕ} (a b : Fin d → ℝ) :
    (∑ i : Fin d, ∑ j : Fin d, if i ≠ j then a i * b j else 0) =
      (∑ i : Fin d, a i) * (∑ j : Fin d, b j) - ∑ i : Fin d, a i * b i := by
  have hsplit : ∀ i j : Fin d, (if i ≠ j then a i * b j else 0) +
      (if i = j then a i * b j else 0) = a i * b j := fun i j => by
    by_cases h : i = j <;> simp [h]
  have htot : (∑ i : Fin d, ∑ j : Fin d, if i ≠ j then a i * b j else 0) +
      (∑ i : Fin d, ∑ j : Fin d, if i = j then a i * b j else 0) =
      (∑ i : Fin d, a i) * (∑ j : Fin d, b j) := by
    simp_rw [← Finset.sum_add_distrib, hsplit, Finset.sum_mul, Finset.mul_sum]
  have hdiag : (∑ i : Fin d, ∑ j : Fin d, if i = j then a i * b j else 0) =
      ∑ i : Fin d, a i * b i :=
    Finset.sum_congr rfl fun i _ => by simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  linarith

private theorem card_evenSign_bool_real (d : ℕ) (hd : 0 < d) :
    ((Finset.univ.filter fun σ : Fin d → Bool =>
      (Finset.univ.filter fun k => σ k).card % 2 = 0).card : ℝ) = (1 / 2 : ℝ) * (2 : ℝ) ^ d := by
  have hs := sum_evenSign_rademacher_eq (p := 0) hd (fun _ : Fin d => (0 : ℝ))
  have hL : (∑ σ ∈ Finset.univ.filter (fun σ : Fin d → Bool =>
      (Finset.univ.filter fun k => σ k).card % 2 = 0),
      (∑ k : Fin d, rademacherSign (σ k) * (0 : ℝ)) ^ 0) =
      ((Finset.univ.filter fun σ : Fin d → Bool =>
        (Finset.univ.filter fun k => σ k).card % 2 = 0).card : ℝ) := by
    simp only [pow_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hR : (∑ σ : Fin d → Bool, (∑ k : Fin d, rademacherSign (σ k) * (0 : ℝ)) ^ 0) =
      (2 : ℝ) ^ d := by
    simp only [pow_zero, Finset.sum_const, nsmul_eq_mul, mul_one, card_bool_fun_real]
  rw [hL, hR] at hs
  exact hs

private theorem sum_inner_four_of_rad_and_perm {d : ℕ} (hd : 2 ≤ d)
    {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hperm : ∀ π : Equiv.Perm (Fin d), ∀ v ∈ S, permVec π v ∈ S)
    (hmain : ∀ u : EuclideanSpace ℝ (Fin d), (∑ v ∈ S, inner ℝ u v ^ 4) =
      3 * (∑ v ∈ S, (∑ i : Fin d, u i ^ 2 * v i ^ 2) ^ 2) -
        2 * (∑ v ∈ S, ∑ i : Fin d, u i ^ 4 * v i ^ 4))
    (u : EuclideanSpace ℝ (Fin d)) :
    (∑ v ∈ S, inner ℝ u v ^ 4) =
      (∑ v ∈ S, v ⟨0, by omega⟩ ^ 4) * (∑ i : Fin d, u i ^ 4) +
        6 * (∑ v ∈ S, v ⟨0, by omega⟩ ^ 2 * v ⟨1, by omega⟩ ^ 2) *
          (∑ i : Fin d, ∑ j : Fin d, if i < j then u i ^ 2 * u j ^ 2 else 0) := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have h10 : i₀ ≠ i₁ := by simp only [i₀, i₁, ne_eq, Fin.ext_iff]; omega
  let A := ∑ v ∈ S, v i₀ ^ 4
  let C := ∑ v ∈ S, v i₀ ^ 2 * v i₁ ^ 2
  have hpart1 : (∑ v ∈ S, ∑ i : Fin d, u i ^ 4 * v i ^ 4) = A * ∑ i : Fin d, u i ^ 4 := by
    rw [Finset.sum_comm]
    have hcoord : ∀ i : Fin d, (∑ v ∈ S, u i ^ 4 * v i ^ 4) = A * u i ^ 4 := fun i => by
      rw [← Finset.mul_sum, sum_coord_pow_eq hperm 4 i i₀]; ring
    simp_rw [hcoord, ← Finset.mul_sum]
  have hpart2 : (∑ v ∈ S, (∑ i : Fin d, u i ^ 2 * v i ^ 2) ^ 2) =
      A * (∑ i : Fin d, u i ^ 4) +
        2 * C * (∑ i : Fin d, ∑ j : Fin d, if i < j then u i ^ 2 * u j ^ 2 else 0) := by
    have hexp : ∀ v : EuclideanSpace ℝ (Fin d),
        (∑ i : Fin d, u i ^ 2 * v i ^ 2) ^ 2 =
          (∑ i : Fin d, u i ^ 4 * v i ^ 4) +
            ∑ i : Fin d, ∑ j : Fin d, if i < j then
              2 * (u i ^ 2 * u j ^ 2) * (v i ^ 2 * v j ^ 2) else 0 := fun v => by
      have hlt := sum_lt_symm_eq (fun i j => u i ^ 2 * v i ^ 2 * (u j ^ 2 * v j ^ 2))
        (fun i j => by ring)
      have hsq : (∑ i : Fin d, u i ^ 2 * v i ^ 2) ^ 2 =
          ∑ i : Fin d, ∑ j : Fin d, u i ^ 2 * v i ^ 2 * (u j ^ 2 * v j ^ 2) := by
        rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      have hdiag : (∑ i : Fin d, u i ^ 2 * v i ^ 2 * (u i ^ 2 * v i ^ 2)) =
          ∑ i : Fin d, u i ^ 4 * v i ^ 4 := Finset.sum_congr rfl fun i _ => by ring
      have h2sum : 2 * (∑ i : Fin d, ∑ j : Fin d,
          if i < j then u i ^ 2 * v i ^ 2 * (u j ^ 2 * v j ^ 2) else 0) =
          ∑ i : Fin d, ∑ j : Fin d,
            if i < j then 2 * (u i ^ 2 * u j ^ 2) * (v i ^ 2 * v j ^ 2) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      linarith
    simp_rw [hexp, Finset.sum_add_distrib, hpart1]
    congr 1
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte, ← Finset.mul_sum, sum_coord_pair_sq_eq hperm hij.ne h10]; ring
    · simp only [hij, ↓reduceIte, Finset.sum_const_zero, mul_zero]
  rw [hmain u, hpart1, hpart2]
  ring

theorem sum_inner_four_of_fullSign_perm {d : ℕ} (hd : 2 ≤ d)
    {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hperm : ∀ π : Equiv.Perm (Fin d), ∀ v ∈ S, permVec π v ∈ S)
    (hsign : ∀ σ : Fin d → Bool, ∀ v ∈ S, flipSignVec σ v ∈ S)
    (u : EuclideanSpace ℝ (Fin d)) :
    (∑ v ∈ S, inner ℝ u v ^ 4) =
      (∑ v ∈ S, v ⟨0, by omega⟩ ^ 4) * (∑ i : Fin d, u i ^ 4) +
        6 * (∑ v ∈ S, v ⟨0, by omega⟩ ^ 2 * v ⟨1, by omega⟩ ^ 2) *
          (∑ i : Fin d, ∑ j : Fin d, if i < j then u i ^ 2 * u j ^ 2 else 0) := by
  refine sum_inner_four_of_rad_and_perm hd hperm (fun w => ?_) u
  have havg : (2 : ℝ) ^ d * ∑ v ∈ S, inner ℝ w v ^ 4 =
      ∑ v ∈ S, ∑ σ : Fin d → Bool, inner ℝ w (flipSignVec σ v) ^ 4 := by
    have hswap : ∀ σ : Fin d → Bool,
        (∑ v ∈ S, inner ℝ w (flipSignVec σ v) ^ 4) = ∑ v ∈ S, inner ℝ w v ^ 4 := fun σ =>
      Finset.sum_bij (fun v _ => flipSignVec σ v) (fun v hv => hsign σ v hv)
        (fun _ _ _ _ h => by
          simpa only [flipSignVec_involutive] using congrArg (flipSignVec σ) h)
        (fun v hv => ⟨flipSignVec σ v, hsign σ v hv, flipSignVec_involutive σ v⟩)
        (fun _ _ => rfl)
    rw [Finset.sum_comm]
    simp_rw [hswap, Finset.sum_const, nsmul_eq_mul, card_bool_fun_real]
  have hrad : ∀ v : EuclideanSpace ℝ (Fin d),
      (∑ σ : Fin d → Bool, inner ℝ w (flipSignVec σ v) ^ 4) =
        (2 : ℝ) ^ d * (3 * (∑ i : Fin d, w i ^ 2 * v i ^ 2) ^ 2 -
          2 * (∑ i : Fin d, w i ^ 4 * v i ^ 4)) := fun v => by
    have hin : ∀ σ : Fin d → Bool,
        inner ℝ w (flipSignVec σ v) = ∑ k : Fin d, rademacherSign (σ k) * (w k * v k) := fun σ => by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, flipSignVec]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hin, rademacher_moment_four d (fun k => w k * v k)]
    congr 1; simp_rw [mul_pow]
  rw [Finset.sum_congr rfl (fun v _ => hrad v), ← Finset.mul_sum] at havg
  have h2d : (2 : ℝ) ^ d ≠ 0 := by positivity
  have := mul_left_cancel₀ h2d havg
  rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

private theorem sum_inner_pow_of_evenSign_rad {d p : ℕ} (hd : p < d)
    {S : Finset (EuclideanSpace ℝ (Fin d))}
    (heven : ∀ σ : Fin d → Bool, (Finset.univ.filter fun k => σ k).card % 2 = 0 →
      ∀ v ∈ S, flipSignVec σ v ∈ S)
    {M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hrad : ∀ w v : EuclideanSpace ℝ (Fin d),
      (∑ σ : Fin d → Bool, (∑ k : Fin d, rademacherSign (σ k) * (w k * v k)) ^ p) =
        (2 : ℝ) ^ d * M w v)
    (w : EuclideanSpace ℝ (Fin d)) :
    (∑ v ∈ S, inner ℝ w v ^ p) = ∑ v ∈ S, M w v := by
  let E : Finset (Fin d → Bool) :=
    Finset.univ.filter fun σ => (Finset.univ.filter fun k => σ k).card % 2 = 0
  have havg : (E.card : ℝ) * ∑ v ∈ S, inner ℝ w v ^ p =
      ∑ v ∈ S, ∑ σ ∈ E, inner ℝ w (flipSignVec σ v) ^ p := by
    have hswap : ∀ σ ∈ E,
        (∑ v ∈ S, inner ℝ w (flipSignVec σ v) ^ p) = ∑ v ∈ S, inner ℝ w v ^ p := fun σ hσ =>
      Finset.sum_bij (fun v _ => flipSignVec σ v)
        (fun v hv => heven σ (Finset.mem_filter.1 hσ).2 v hv)
        (fun _ _ _ _ h => by
          simpa only [flipSignVec_involutive] using congrArg (flipSignVec σ) h)
        (fun v hv => ⟨flipSignVec σ v, heven σ (Finset.mem_filter.1 hσ).2 v hv,
          flipSignVec_involutive σ v⟩)
        (fun _ _ => rfl)
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_congr rfl hswap, Finset.sum_const, nsmul_eq_mul]
  have hcardE : (E.card : ℝ) = (1 / 2 : ℝ) * (2 : ℝ) ^ d := card_evenSign_bool_real d (by omega)
  have hrad_sum : ∀ v : EuclideanSpace ℝ (Fin d),
      (∑ σ ∈ E, inner ℝ w (flipSignVec σ v) ^ p) = (E.card : ℝ) * M w v := fun v => by
    have hin : ∀ σ : Fin d → Bool,
        inner ℝ w (flipSignVec σ v) = ∑ k : Fin d, rademacherSign (σ k) * (w k * v k) := fun σ => by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, flipSignVec]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hin]
    rw [sum_evenSign_rademacher_eq hd, hrad w v, hcardE]
    ring
  rw [Finset.sum_congr rfl (fun v _ => hrad_sum v), ← Finset.mul_sum] at havg
  have hEne : (E.card : ℝ) ≠ 0 := by rw [hcardE]; positivity
  exact mul_left_cancel₀ hEne havg

theorem sum_inner_four_of_evenSign_perm {d : ℕ} (hd : 4 < d)
    {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hperm : ∀ π : Equiv.Perm (Fin d), ∀ v ∈ S, permVec π v ∈ S)
    (heven : ∀ σ : Fin d → Bool, (Finset.univ.filter fun k => σ k).card % 2 = 0 →
      ∀ v ∈ S, flipSignVec σ v ∈ S)
    (u : EuclideanSpace ℝ (Fin d)) :
    (∑ v ∈ S, inner ℝ u v ^ 4) =
      (∑ v ∈ S, v ⟨0, by omega⟩ ^ 4) * (∑ i : Fin d, u i ^ 4) +
        6 * (∑ v ∈ S, v ⟨0, by omega⟩ ^ 2 * v ⟨1, by omega⟩ ^ 2) *
          (∑ i : Fin d, ∑ j : Fin d, if i < j then u i ^ 2 * u j ^ 2 else 0) := by
  refine sum_inner_four_of_rad_and_perm (by omega) hperm (fun w => ?_) u
  have hrad : ∀ w v : EuclideanSpace ℝ (Fin d),
      (∑ σ : Fin d → Bool, (∑ k : Fin d, rademacherSign (σ k) * (w k * v k)) ^ 4) =
        (2 : ℝ) ^ d *
          (3 * (∑ i : Fin d, w i ^ 2 * v i ^ 2) ^ 2 - 2 * ∑ i : Fin d, w i ^ 4 * v i ^ 4) := by
    intro w v
    rw [rademacher_moment_four d]
    simp_rw [mul_pow]
  have h := sum_inner_pow_of_evenSign_rad hd heven hrad w
  rw [h, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

private theorem sum_inner_six_hp1 {d : ℕ} (hd : 0 < d) {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hperm : ∀ π : Equiv.Perm (Fin d), ∀ v ∈ S, permVec π v ∈ S)
    (u : EuclideanSpace ℝ (Fin d)) :
    (∑ v ∈ S, ∑ i : Fin d, u i ^ 6 * v i ^ 6) =
      (∑ v ∈ S, v ⟨0, hd⟩ ^ 6) * (∑ i : Fin d, u i ^ 6) := by
  rw [Finset.sum_comm]
  have hc : ∀ i : Fin d,
      (∑ v ∈ S, u i ^ 6 * v i ^ 6) = (∑ v ∈ S, v ⟨0, hd⟩ ^ 6) * u i ^ 6 := fun i => by
    rw [← Finset.mul_sum, sum_coord_pow_eq hperm 6 i ⟨0, hd⟩]; ring
  simp_rw [hc, ← Finset.mul_sum]

private theorem sum_inner_six_hp2_cross {d : ℕ} (hd : 2 ≤ d)
    {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hperm : ∀ π : Equiv.Perm (Fin d), ∀ v ∈ S, permVec π v ∈ S)
    (u : EuclideanSpace ℝ (Fin d)) :
    (∑ v ∈ S, ∑ i : Fin d, ∑ j : Fin d,
        if i ≠ j then (u i ^ 4 * u j ^ 2) * (v i ^ 4 * v j ^ 2) else 0) =
      (∑ v ∈ S, v ⟨0, by omega⟩ ^ 4 * v ⟨1, by omega⟩ ^ 2) *
        ((∑ i : Fin d, u i ^ 4) * (∑ i : Fin d, u i ^ 2) - (∑ i : Fin d, u i ^ 6)) := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp only [i₀, i₁, ne_eq, Fin.ext_iff]; omega
  rw [Finset.sum_comm]
  have hmul : (∑ i : Fin d, ∑ v ∈ S, ∑ j : Fin d,
      if i ≠ j then (u i ^ 4 * u j ^ 2) * (v i ^ 4 * v j ^ 2) else 0) =
      (∑ v ∈ S, v i₀ ^ 4 * v i₁ ^ 2) *
        ∑ i : Fin d, ∑ j : Fin d, if i ≠ j then u i ^ 4 * u j ^ 2 else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i ≠ j
    · simp only [ne_eq, hij, not_false_eq_true, ↓reduceIte]
      rw [← Finset.mul_sum, sum_coord_pow_pair_eq hperm 4 2 hij h01]
      ring
    · simp only [hij, ↓reduceIte, Finset.sum_const_zero, mul_zero]
  rw [hmul, sum_ne_pair_eq (fun i => u i ^ 4) (fun j => u j ^ 2)]
  congr 2
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem sum_inner_six_hp2 {d : ℕ} (hd : 2 ≤ d) {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hperm : ∀ π : Equiv.Perm (Fin d), ∀ v ∈ S, permVec π v ∈ S)
    (u : EuclideanSpace ℝ (Fin d)) :
    (∑ v ∈ S, (∑ i : Fin d, u i ^ 4 * v i ^ 4) * (∑ j : Fin d, u j ^ 2 * v j ^ 2)) =
      (∑ v ∈ S, v ⟨0, by omega⟩ ^ 6) * (∑ i : Fin d, u i ^ 6) +
        (∑ v ∈ S, v ⟨0, by omega⟩ ^ 4 * v ⟨1, by omega⟩ ^ 2) *
          ((∑ i : Fin d, u i ^ 4) * (∑ i : Fin d, u i ^ 2) - (∑ i : Fin d, u i ^ 6)) := by
  have hexp : ∀ v : EuclideanSpace ℝ (Fin d),
      (∑ i : Fin d, u i ^ 4 * v i ^ 4) * (∑ j : Fin d, u j ^ 2 * v j ^ 2) =
        (∑ i : Fin d, u i ^ 6 * v i ^ 6) +
          ∑ i : Fin d, ∑ j : Fin d,
            if i ≠ j then (u i ^ 4 * u j ^ 2) * (v i ^ 4 * v j ^ 2) else 0 := fun v => by
    have hne := sum_ne_pair_eq (fun i => u i ^ 4 * v i ^ 4) (fun j => u j ^ 2 * v j ^ 2)
    have hdiag : (∑ i : Fin d, (u i ^ 4 * v i ^ 4) * (u i ^ 2 * v i ^ 2)) =
        ∑ i : Fin d, u i ^ 6 * v i ^ 6 := Finset.sum_congr rfl fun i _ => by ring
    have hrw : (∑ i : Fin d, ∑ j : Fin d,
        if i ≠ j then (u i ^ 4 * v i ^ 4) * (u j ^ 2 * v j ^ 2) else 0) =
        ∑ i : Fin d, ∑ j : Fin d,
          if i ≠ j then (u i ^ 4 * u j ^ 2) * (v i ^ 4 * v j ^ 2) else 0 :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    linarith
  simp_rw [hexp, Finset.sum_add_distrib, sum_inner_six_hp1 (by omega) hperm u,
    sum_inner_six_hp2_cross hd hperm u]

private theorem sum_inner_six_hp3_triple {d : ℕ} (hd : 3 ≤ d)
    {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hperm : ∀ π : Equiv.Perm (Fin d), ∀ v ∈ S, permVec π v ∈ S)
    (u : EuclideanSpace ℝ (Fin d)) :
    (∑ v ∈ S, ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
        if i ≠ j ∧ i ≠ k ∧ j ≠ k then
          (u i ^ 2 * u j ^ 2 * u k ^ 2) * (v i ^ 2 * v j ^ 2 * v k ^ 2) else 0) =
      (∑ v ∈ S, v ⟨0, by omega⟩ ^ 2 * v ⟨1, by omega⟩ ^ 2 * v ⟨2, by omega⟩ ^ 2) *
        ((∑ i : Fin d, u i ^ 2) ^ 3 - 3 * (∑ i : Fin d, u i ^ 4) * (∑ i : Fin d, u i ^ 2) +
          2 * (∑ i : Fin d, u i ^ 6)) := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  let i₂ : Fin d := ⟨2, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp only [i₀, i₁, ne_eq, Fin.ext_iff]; omega
  have h02 : i₀ ≠ i₂ := by simp only [i₀, i₂, ne_eq, Fin.ext_iff]; omega
  have h12 : i₁ ≠ i₂ := by simp only [i₁, i₂, ne_eq, Fin.ext_iff]; omega
  rw [Finset.sum_comm]
  have hmul : (∑ i : Fin d, ∑ v ∈ S, ∑ j : Fin d, ∑ k : Fin d,
      if i ≠ j ∧ i ≠ k ∧ j ≠ k then
        (u i ^ 2 * u j ^ 2 * u k ^ 2) * (v i ^ 2 * v j ^ 2 * v k ^ 2) else 0) =
      (∑ v ∈ S, v i₀ ^ 2 * v i₁ ^ 2 * v i₂ ^ 2) *
        ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
          if i ≠ j ∧ i ≠ k ∧ j ≠ k then u i ^ 2 * u j ^ 2 * u k ^ 2 else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hijk : i ≠ j ∧ i ≠ k ∧ j ≠ k
    · simp only [ne_eq, hijk.1, hijk.2.1, hijk.2.2, not_false_eq_true, and_self, ↓reduceIte]
      rw [← Finset.mul_sum, sum_coord_triple_sq_eq hperm hijk ⟨h01, h02, h12⟩]
      ring
    · simp only [hijk, ↓reduceIte, Finset.sum_const_zero, mul_zero]
  have hcu := sum_cube_eq_split (fun i => u i ^ 2)
  have hsq : (∑ i : Fin d, (u i ^ 2) ^ 3) = ∑ i : Fin d, u i ^ 6 :=
    Finset.sum_congr rfl fun i _ => by ring
  have hne : (∑ i : Fin d, ∑ j : Fin d, if i ≠ j then (u i ^ 2) ^ 2 * u j ^ 2 else 0) =
      (∑ i : Fin d, u i ^ 4) * (∑ i : Fin d, u i ^ 2) - (∑ i : Fin d, u i ^ 6) := by
    have h := sum_ne_pair_eq (fun i => u i ^ 4) (fun j => u j ^ 2)
    have h6 : (∑ i : Fin d, u i ^ 4 * u i ^ 2) = ∑ i : Fin d, u i ^ 6 :=
      Finset.sum_congr rfl fun i _ => by ring
    have h42 : (∑ i : Fin d, ∑ j : Fin d, if i ≠ j then (u i ^ 2) ^ 2 * u j ^ 2 else 0) =
        ∑ i : Fin d, ∑ j : Fin d, if i ≠ j then u i ^ 4 * u j ^ 2 else 0 :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [h42, h, h6]
  have h3sum : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
      if i ≠ j ∧ i ≠ k ∧ j ≠ k then u i ^ 2 * u j ^ 2 * u k ^ 2 else 0) =
      (∑ i : Fin d, u i ^ 2) ^ 3 - 3 * (∑ i : Fin d, u i ^ 4) * (∑ i : Fin d, u i ^ 2) +
        2 * (∑ i : Fin d, u i ^ 6) := by linarith
  rw [hmul, h3sum]

private theorem sum_inner_six_hp3 {d : ℕ} (hd : 3 ≤ d) {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hperm : ∀ π : Equiv.Perm (Fin d), ∀ v ∈ S, permVec π v ∈ S)
    (u : EuclideanSpace ℝ (Fin d)) :
    (∑ v ∈ S, (∑ i : Fin d, u i ^ 2 * v i ^ 2) ^ 3) =
      (∑ v ∈ S, v ⟨0, by omega⟩ ^ 6) * (∑ i : Fin d, u i ^ 6) +
        3 * (∑ v ∈ S, v ⟨0, by omega⟩ ^ 4 * v ⟨1, by omega⟩ ^ 2) *
          ((∑ i : Fin d, u i ^ 4) * (∑ i : Fin d, u i ^ 2) - (∑ i : Fin d, u i ^ 6)) +
        (∑ v ∈ S, v ⟨0, by omega⟩ ^ 2 * v ⟨1, by omega⟩ ^ 2 * v ⟨2, by omega⟩ ^ 2) *
          ((∑ i : Fin d, u i ^ 2) ^ 3 - 3 * (∑ i : Fin d, u i ^ 4) * (∑ i : Fin d, u i ^ 2) +
            2 * (∑ i : Fin d, u i ^ 6)) := by
  have hcub : ∀ v : EuclideanSpace ℝ (Fin d),
      (∑ i : Fin d, u i ^ 2 * v i ^ 2) ^ 3 =
        (∑ i : Fin d, u i ^ 6 * v i ^ 6) +
          3 * (∑ i : Fin d, ∑ j : Fin d,
            if i ≠ j then (u i ^ 4 * u j ^ 2) * (v i ^ 4 * v j ^ 2) else 0) +
          (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
            if i ≠ j ∧ i ≠ k ∧ j ≠ k then
              (u i ^ 2 * u j ^ 2 * u k ^ 2) * (v i ^ 2 * v j ^ 2 * v k ^ 2) else 0) :=
    fun v => by
      rw [sum_cube_eq_split (fun i => u i ^ 2 * v i ^ 2)]
      have h1 : (∑ i : Fin d, (u i ^ 2 * v i ^ 2) ^ 3) = ∑ i : Fin d, u i ^ 6 * v i ^ 6 :=
        Finset.sum_congr rfl fun i _ => by ring
      have h2 : (∑ i : Fin d, ∑ j : Fin d,
          if i ≠ j then (u i ^ 2 * v i ^ 2) ^ 2 * (u j ^ 2 * v j ^ 2) else 0) =
          ∑ i : Fin d, ∑ j : Fin d,
            if i ≠ j then (u i ^ 4 * u j ^ 2) * (v i ^ 4 * v j ^ 2) else 0 :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      have h3 : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
          if i ≠ j ∧ i ≠ k ∧ j ≠ k then
            (u i ^ 2 * v i ^ 2) * (u j ^ 2 * v j ^ 2) * (u k ^ 2 * v k ^ 2) else 0) =
          ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
            if i ≠ j ∧ i ≠ k ∧ j ≠ k then
              (u i ^ 2 * u j ^ 2 * u k ^ 2) * (v i ^ 2 * v j ^ 2 * v k ^ 2) else 0 :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
      rw [h1, h2, h3]
  simp_rw [hcub, Finset.sum_add_distrib, ← Finset.mul_sum, sum_inner_six_hp1 (by omega) hperm u,
    sum_inner_six_hp2_cross (by omega) hperm u, sum_inner_six_hp3_triple hd hperm u]
  ring

private theorem sum_inner_six_of_rad_and_perm {d : ℕ} (hd : 3 ≤ d)
    {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hperm : ∀ π : Equiv.Perm (Fin d), ∀ v ∈ S, permVec π v ∈ S)
    (hmain : ∀ u : EuclideanSpace ℝ (Fin d), (∑ v ∈ S, inner ℝ u v ^ 6) =
      16 * (∑ v ∈ S, ∑ i : Fin d, u i ^ 6 * v i ^ 6) -
        30 * (∑ v ∈ S, (∑ i : Fin d, u i ^ 4 * v i ^ 4) * (∑ j : Fin d, u j ^ 2 * v j ^ 2)) +
        15 * (∑ v ∈ S, (∑ i : Fin d, u i ^ 2 * v i ^ 2) ^ 3))
    (u : EuclideanSpace ℝ (Fin d)) :
    (∑ v ∈ S, inner ℝ u v ^ 6) =
      let D := ∑ v ∈ S, v ⟨0, by omega⟩ ^ 6
      let E := ∑ v ∈ S, v ⟨0, by omega⟩ ^ 4 * v ⟨1, by omega⟩ ^ 2
      let G := ∑ v ∈ S, v ⟨0, by omega⟩ ^ 2 * v ⟨1, by omega⟩ ^ 2 * v ⟨2, by omega⟩ ^ 2
      let p2 := ∑ i : Fin d, u i ^ 2
      let p4 := ∑ i : Fin d, u i ^ 4
      let p6 := ∑ i : Fin d, u i ^ 6
      (D - 15 * E + 30 * G) * p6 + (15 * E - 45 * G) * p4 * p2 + 15 * G * p2 ^ 3 := by
  rw [hmain u, sum_inner_six_hp1 (by omega) hperm u, sum_inner_six_hp2 (by omega) hperm u,
    sum_inner_six_hp3 hd hperm u]
  ring

theorem sum_inner_six_of_evenSign_perm {d : ℕ} (hd : 6 < d)
    {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hperm : ∀ π : Equiv.Perm (Fin d), ∀ v ∈ S, permVec π v ∈ S)
    (heven : ∀ σ : Fin d → Bool, (Finset.univ.filter fun k => σ k).card % 2 = 0 →
      ∀ v ∈ S, flipSignVec σ v ∈ S)
    (u : EuclideanSpace ℝ (Fin d)) :
    (∑ v ∈ S, inner ℝ u v ^ 6) =
      let D := ∑ v ∈ S, v ⟨0, by omega⟩ ^ 6
      let E := ∑ v ∈ S, v ⟨0, by omega⟩ ^ 4 * v ⟨1, by omega⟩ ^ 2
      let G := ∑ v ∈ S, v ⟨0, by omega⟩ ^ 2 * v ⟨1, by omega⟩ ^ 2 * v ⟨2, by omega⟩ ^ 2
      let p2 := ∑ i : Fin d, u i ^ 2
      let p4 := ∑ i : Fin d, u i ^ 4
      let p6 := ∑ i : Fin d, u i ^ 6
      (D - 15 * E + 30 * G) * p6 + (15 * E - 45 * G) * p4 * p2 + 15 * G * p2 ^ 3 := by
  refine sum_inner_six_of_rad_and_perm (by omega) hperm (fun w => ?_) u
  have hrad : ∀ w v : EuclideanSpace ℝ (Fin d),
      (∑ σ : Fin d → Bool, (∑ k : Fin d, rademacherSign (σ k) * (w k * v k)) ^ 6) =
        (2 : ℝ) ^ d * (16 * (∑ i : Fin d, w i ^ 6 * v i ^ 6) -
          30 * (∑ i : Fin d, w i ^ 4 * v i ^ 4) * (∑ i : Fin d, w i ^ 2 * v i ^ 2) +
          15 * (∑ i : Fin d, w i ^ 2 * v i ^ 2) ^ 3) := by
    intro w v
    rw [rademacher_moment_six d]
    simp_rw [mul_pow]
  have h := sum_inner_pow_of_evenSign_rad hd heven hrad w
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]

end ShellSymmetry

end Cslib.ForMathlib.ZLattice
