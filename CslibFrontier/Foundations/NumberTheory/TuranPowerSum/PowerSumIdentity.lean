/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Sym.Card
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric Polynomial Identities, Power-Sum Recurrences, and Coefficient Norms

Algebraic and combinatorial foundations for Turán's power-sum method
([Turan1984]; [Montgomery1994]):

* `Cslib.NumberTheory.TuranPowerSum.coeffL1Norm`: the $\ell^1$ sum of norms of a polynomial's
  coefficients, submultiplicativity (`coeffL1Norm_mul_le`), and
  `norm_sum_eval_le_coeffL1Norm_mul_sup`.
* `Cslib.NumberTheory.TuranPowerSum.truncInvProd` and `prod_one_sub_mul_truncInvProd`: the
  truncated power-series inverse of `∏ j ∈ range n, (1 - w j * X)` in terms of Mathlib's
  complete homogeneous symmetric polynomials `MvPolynomial.hsymm`, and Turán's telescoping
  remainder identity.
* `Cslib.NumberTheory.TuranPowerSum.newton_esymm_powerSum` and
  `prod_X_sub_annihilates_powerSum`: Newton–Girard and Cayley–Hamilton annihilation identities for
  generalized power sums `∑ j, b j * z j ^ ν`.
* `Cslib.NumberTheory.TuranPowerSum.sum_choose_mul_two_pow_le` and `turan_firstMain_const_le`:
  the hockey-stick bound `∑ j ∈ range n, (m + j).choose j * 2 ^ j ≤ (2 * e * (m + n) / n) ^ n`.

## References

* [H. L. Montgomery, *Ten Lectures on the Interface Between Analytic Number Theory and Harmonic
  Analysis*][Montgomery1994]
* [P. Turán, *On a New Method of Analysis and Its Applications*][Turan1984]
-/

public section

namespace Cslib.NumberTheory.TuranPowerSum

open scoped BigOperators Polynomial
open Finset Polynomial

/-! ### Polynomial coefficient L1 norm -/

/-- The $\ell^1$ sum of norms of the coefficients of a polynomial `p`. -/
noncomputable def coeffL1Norm {R : Type*} [Semiring R] [Norm R] (p : R[X]) : ℝ :=
  ∑ i ∈ p.support, ‖p.coeff i‖

theorem coeffL1Norm_nonneg {R : Type*} [SeminormedRing R] (p : R[X]) :
    0 ≤ coeffL1Norm p :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

@[simp]
theorem coeffL1Norm_zero {R : Type*} [Semiring R] [Norm R] :
    coeffL1Norm (0 : R[X]) = 0 := by
  simp [coeffL1Norm]

theorem coeffL1Norm_eq_sum_range {R : Type*} [SeminormedRing R]
    (p : R[X]) {N : ℕ} (hN : ∀ i ∈ p.support, i < N) :
    coeffL1Norm p = ∑ i ∈ range N, ‖p.coeff i‖ := by
  rw [coeffL1Norm]
  refine Finset.sum_subset (fun i hi => mem_range.mpr (hN i hi)) fun i _ hi => ?_
  rw [Polynomial.notMem_support_iff.mp hi, norm_zero]

theorem coeffL1Norm_C {R : Type*} [SeminormedRing R] (a : R) :
    coeffL1Norm (C a) = ‖a‖ := by
  by_cases ha : a = 0
  · subst ha; simp
  · rw [coeffL1Norm, Polynomial.support_C ha, Finset.sum_singleton, Polynomial.coeff_C_zero]

@[simp]
theorem coeffL1Norm_one {R : Type*} [NormedRing R] [NormOneClass R] :
    coeffL1Norm (1 : R[X]) = 1 := by
  simpa [norm_one] using coeffL1Norm_C (1 : R)

theorem coeffL1Norm_X_pow {R : Type*} [NormedRing R] [NormOneClass R] [Nontrivial R] (k : ℕ) :
    coeffL1Norm (X ^ k : R[X]) = 1 := by
  rw [coeffL1Norm, Polynomial.support_X_pow, Finset.sum_singleton, Polynomial.coeff_X_pow_self,
    norm_one]

theorem coeffL1Norm_X_sub_C_le {R : Type*} [NormedRing R] [NormOneClass R] (a : R) :
    coeffL1Norm (X - C a) ≤ 1 + ‖a‖ := by
  have hsub : ∀ i ∈ (X - C a : R[X]).support, i < 2 := fun i hi => by
    have hne : (X - C a : R[X]).coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
    have hle : i ≤ (X - C a : R[X]).natDegree := Polynomial.le_natDegree_of_ne_zero hne
    have hnat : (X - C a : R[X]).natDegree ≤ 1 := by
      calc (X - C a : R[X]).natDegree ≤ max (X : R[X]).natDegree (C a : R[X]).natDegree :=
            Polynomial.natDegree_sub_le _ _
        _ ≤ 1 := by simp [Polynomial.natDegree_X_le, Polynomial.natDegree_C]
    omega
  rw [coeffL1Norm_eq_sum_range _ hsub, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub,
    norm_neg, Polynomial.coeff_X_one, Polynomial.coeff_C_succ, sub_zero, norm_one]
  linarith

theorem coeffL1Norm_add_le {R : Type*} [SeminormedRing R] (p q : R[X]) :
    coeffL1Norm (p + q) ≤ coeffL1Norm p + coeffL1Norm q := by
  let N := max p.natDegree q.natDegree + 1
  have hp : ∀ i ∈ p.support, i < N := fun i hi =>
    Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_ne_zero
      (Polynomial.mem_support_iff.mp hi)).trans (le_max_left _ _))
  have hq : ∀ i ∈ q.support, i < N := fun i hi =>
    Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_ne_zero
      (Polynomial.mem_support_iff.mp hi)).trans (le_max_right _ _))
  have hpq : ∀ i ∈ (p + q).support, i < N := fun i hi =>
    Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_ne_zero
      (Polynomial.mem_support_iff.mp hi)).trans (Polynomial.natDegree_add_le p q))
  rw [coeffL1Norm_eq_sum_range p hp, coeffL1Norm_eq_sum_range q hq,
    coeffL1Norm_eq_sum_range (p + q) hpq, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Polynomial.coeff_add]
  exact norm_add_le _ _

theorem coeffL1Norm_sum_le {ι R : Type*} [SeminormedRing R]
    (s : Finset ι) (f : ι → R[X]) :
    coeffL1Norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffL1Norm (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (coeffL1Norm_add_le _ _).trans (by gcongr)

theorem coeffL1Norm_C_mul_le {R : Type*} [NormedRing R] (a : R) (p : R[X]) :
    coeffL1Norm (C a * p) ≤ ‖a‖ * coeffL1Norm p := by
  rw [coeffL1Norm, coeffL1Norm, Finset.mul_sum]
  have hsub : (C a * p).support ⊆ p.support := fun i hi => by
    rw [Polynomial.mem_support_iff, Polynomial.coeff_C_mul] at hi
    exact Polynomial.mem_support_iff.mpr fun h0 => hi (by simp [h0])
  calc ∑ i ∈ (C a * p).support, ‖(C a * p).coeff i‖
      = ∑ i ∈ p.support, ‖(C a * p).coeff i‖ :=
        Finset.sum_subset hsub fun i _ hi => by
          rw [Polynomial.notMem_support_iff.mp hi, norm_zero]
    _ ≤ ∑ i ∈ p.support, ‖a‖ * ‖p.coeff i‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Polynomial.coeff_C_mul]
        exact norm_mul_le a (p.coeff i)

theorem coeffL1Norm_mul_le {R : Type*} [NormedRing R] (p q : R[X]) :
    coeffL1Norm (p * q) ≤ coeffL1Norm p * coeffL1Norm q := by
  let N := (p * q).natDegree + 1
  have hpq : ∀ i ∈ (p * q).support, i < N := fun i hi =>
    Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hi))
  rw [coeffL1Norm_eq_sum_range (p * q) hpq]
  have hterm : ∀ i ∈ range N, ‖(p * q).coeff i‖ ≤
      ∑ ab ∈ Finset.antidiagonal i, ‖p.coeff ab.1‖ * ‖q.coeff ab.2‖ := fun i _ => by
    rw [Polynomial.coeff_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun ab _ => norm_mul_le _ _)
  refine (Finset.sum_le_sum hterm).trans ?_
  let M := max (p.natDegree + 1) (max (q.natDegree + 1) N)
  have hsum_anti : ∑ i ∈ range N, ∑ ab ∈ Finset.antidiagonal i, ‖p.coeff ab.1‖ * ‖q.coeff ab.2‖ ≤
      (∑ a ∈ range M, ‖p.coeff a‖) * (∑ b ∈ range M, ‖q.coeff b‖) := by
    have hfib : ∑ i ∈ range N, ∑ ab ∈ Finset.antidiagonal i, ‖p.coeff ab.1‖ * ‖q.coeff ab.2‖ =
        ∑ ab ∈ (range M ×ˢ range M).filter (fun ab => ab.1 + ab.2 < N),
          ‖p.coeff ab.1‖ * ‖q.coeff ab.2‖ := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun ab : ℕ × ℕ => ab.1 + ab.2)
        (t := range N) (fun ab hab => mem_range.mpr (mem_filter.mp hab).2)]
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr ?_ fun _ _ => rfl
      have hiN : i < N := mem_range.mp hi
      ext ⟨a, b⟩
      simp only [mem_antidiagonal, mem_filter, mem_product, mem_range]
      have hNM : N ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
      constructor
      · intro hab
        exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, hab⟩
      · rintro ⟨_, hab⟩; exact hab
    rw [hfib, Finset.sum_mul_sum, ← Finset.sum_product']
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  refine hsum_anti.trans (le_of_eq ?_)
  have hMN : N ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hMp : p.natDegree + 1 ≤ M := le_max_left _ _
  have hMq : q.natDegree + 1 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hpM : ∀ i ∈ p.support, i < M := fun i hi =>
    (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hi)).trans_lt hMp
  have hqM : ∀ i ∈ q.support, i < M := fun i hi =>
    (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hi)).trans_lt hMq
  rw [coeffL1Norm_eq_sum_range p hpM, coeffL1Norm_eq_sum_range q hqM]

theorem coeffL1Norm_prod_le {ι R : Type*} [NormedCommRing R] [NormOneClass R]
    (s : Finset ι) (f : ι → R[X]) :
    coeffL1Norm (∏ i ∈ s, f i) ≤ ∏ i ∈ s, coeffL1Norm (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact (coeffL1Norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left ih (coeffL1Norm_nonneg _))

/-- If a polynomial `p` is supported on `[m + 1, m + n]`, then `‖∑ j, b j * p.eval (z j)‖` is
bounded by `coeffL1Norm p` times the maximum of `‖∑ j, b j * z j ^ ν‖` over `ν ∈ [m + 1, m + n]`. -/
theorem norm_sum_eval_le_coeffL1Norm_mul_sup {n : ℕ} (hn : 1 ≤ n) (m : ℕ)
    (b z : Fin n → ℂ) (p : ℂ[X])
    (hsupp : ∀ ν ∈ p.support, ν ∈ Finset.Icc (m + 1) (m + n)) :
    ‖∑ j, b j * p.eval (z j)‖ ≤
      coeffL1Norm p *
        (Finset.Icc (m + 1) (m + n)).sup' ⟨m + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
          (fun ν => ‖∑ j, b j * z j ^ ν‖) := by
  have hne : (Finset.Icc (m + 1) (m + n)).Nonempty :=
    ⟨m + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hid : ∑ j, b j * p.eval (z j) =
      ∑ ν ∈ p.support, p.coeff ν * ∑ j, b j * z j ^ ν := by
    simp_rw [Polynomial.eval_eq_sum, Finset.mul_sum, Polynomial.sum_def]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hid]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ ν ∈ p.support, ‖p.coeff ν * ∑ j, b j * z j ^ ν‖
      = ∑ ν ∈ p.support, ‖p.coeff ν‖ * ‖∑ j, b j * z j ^ ν‖ := by
        refine Finset.sum_congr rfl fun ν _ => norm_mul _ _
    _ ≤ ∑ ν ∈ p.support, ‖p.coeff ν‖ *
          (Finset.Icc (m + 1) (m + n)).sup' hne (fun ν => ‖∑ j, b j * z j ^ ν‖) := by
        refine Finset.sum_le_sum fun ν hν => ?_
        exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun ν => ‖∑ j, b j * z j ^ ν‖)
          (hsupp ν hν)) (norm_nonneg _)
    _ = coeffL1Norm p *
          (Finset.Icc (m + 1) (m + n)).sup' hne (fun ν => ‖∑ j, b j * z j ^ ν‖) := by
        rw [← Finset.sum_mul, coeffL1Norm]

/-! ### Complete homogeneous symmetric polynomials and Turán's truncation identity -/

private def equivFinSuccSplit (k : ℕ) :
    Fin (k + 1) ≃ Option (Fin k) where
  toFun i := if h : i.val < k then some ⟨i.val, h⟩ else none
  invFun
    | some i => i.castSucc
    | none => Fin.last k
  left_inv i := by
    by_cases h : i.val < k
    · simp [h]
    · have hi : i = Fin.last k :=
        Fin.ext (by simp only [Fin.val_last]; have := i.isLt; omega)
      simp [hi]
  right_inv := fun x => match x with
    | some i => by simp [i.isLt]
    | none => by simp

/-- Recurrence for Mathlib's `MvPolynomial.hsymm` upon adjoining one variable:
`h_{r+1}(w_0, …, w_k) = h_{r+1}(w_0, …, w_{k-1}) + w_k * h_r(w_0, …, w_k)`. -/
theorem aeval_hsymm_fin_succ {R : Type*} [CommRing R] (w : ℕ → R) (k r : ℕ) :
    MvPolynomial.aeval (fun i : Fin (k + 1) => w i) (MvPolynomial.hsymm (Fin (k + 1)) R (r + 1)) =
      MvPolynomial.aeval (fun i : Fin k => w i) (MvPolynomial.hsymm (Fin k) R (r + 1)) +
        w k * MvPolynomial.aeval (fun i : Fin (k + 1) => w i)
          (MvPolynomial.hsymm (Fin (k + 1)) R r) := by
  have heq : ∀ {n m : ℕ},
      MvPolynomial.aeval (fun i : Fin n => w i) (MvPolynomial.hsymm (Fin n) R m) =
        ∑ s : Sym (Fin n) m, (s.val.map (fun i : Fin n => w i.val)).prod := fun {n m} => by
    simp only [MvPolynomial.hsymm, map_sum, ← Multiset.prod_hom', MvPolynomial.aeval_X]
  rw [heq, heq, heq]
  let eInv : Sym (Option (Fin k)) r ⊕ Sym (Fin k) (r + 1) ≃
      Sym (Fin (k + 1)) (r + 1) :=
    (symOptionSuccEquiv (α := Fin k) (n := r)).symm.trans
      (Sym.equivCongr (equivFinSuccSplit k).symm)
  let f : Sym (Option (Fin k)) r ⊕ Sym (Fin k) (r + 1) → R := fun x => match x with
    | Sum.inl s =>
        w k * ((s.map (equivFinSuccSplit k).symm).val.map (fun i => w i.val)).prod
    | Sum.inr s => (s.val.map (fun i : Fin k => w i.val)).prod
  have hmatch : ∀ x, f x = ((eInv x).val.map (fun i : Fin (k + 1) => w i.val)).prod := by
    intro x
    cases x with
    | inl s =>
        change f (Sum.inl s) =
          (((none ::ₛ s).map (equivFinSuccSplit k).symm).val.map (fun i => w i.val)).prod
        dsimp only [f]
        simp [Sym.coe_map, Sym.coe_cons, equivFinSuccSplit]
    | inr s =>
        change f (Sum.inr s) =
          (((s.map Function.Embedding.some).map (equivFinSuccSplit k).symm).val.map
            (fun i => w i.val)).prod
        dsimp only [f]
        simp [Sym.coe_map, equivFinSuccSplit]
  rw [← Fintype.sum_equiv eInv f _ hmatch, Fintype.sum_sum_type, add_comm]
  congr 1
  rw [← Finset.mul_sum]
  congr 1
  exact Fintype.sum_equiv (Sym.equivCongr (equivFinSuccSplit k).symm) _ _ fun _ => rfl

theorem aeval_hsymm_fin_zero_zero {R : Type*} [CommRing R] (w : ℕ → R) :
    MvPolynomial.aeval (fun i : Fin 0 => w i) (MvPolynomial.hsymm (Fin 0) R 0) = 1 := by
  simp

@[simp]
theorem aeval_hsymm_fin_zero_succ {R : Type*} [CommRing R] (w : ℕ → R) (r : ℕ) :
    MvPolynomial.aeval (fun i : Fin 0 => w i) (MvPolynomial.hsymm (Fin 0) R (r + 1)) = 0 := by
  simp only [MvPolynomial.hsymm, map_sum]
  rw [Finset.sum_eq_zero]
  intro s _
  exfalso
  obtain ⟨a, _⟩ := Multiset.card_pos_iff_exists_mem.mp (by rw [s.prop]; omega)
  exact Fin.elim0 a

private lemma norm_multiset_prod_le_one (m : Multiset ℂ) (hm : ∀ x ∈ m, ‖x‖ ≤ 1) :
    ‖m.prod‖ ≤ 1 := by
  induction m using Multiset.induction with
  | empty => simp
  | cons a m ih =>
      rw [Multiset.prod_cons]
      have ha : ‖a‖ ≤ 1 := hm a (Multiset.mem_cons_self a m)
      have hm' : ‖m.prod‖ ≤ 1 := ih fun x hx => hm x (Multiset.mem_cons_of_mem hx)
      calc ‖a * m.prod‖ ≤ ‖a‖ * ‖m.prod‖ := norm_mul_le a m.prod
        _ ≤ 1 * 1 := mul_le_mul ha hm' (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1

theorem norm_aeval_hsymm_fin_le (w : ℕ → ℂ) (k r : ℕ) (hw : ∀ i < k, ‖w i‖ ≤ 1) :
    ‖MvPolynomial.aeval (fun i : Fin k => w i) (MvPolynomial.hsymm (Fin k) ℂ r)‖ ≤
      ((k + r - 1).choose r : ℝ) := by
  simp only [MvPolynomial.hsymm, map_sum, ← Multiset.prod_hom', MvPolynomial.aeval_X]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ s ∈ (Finset.univ : Finset (Sym (Fin k) r)),
      ‖(s.val.map (fun i : Fin k => w i)).prod‖ ≤ (1 : ℝ) := fun s _ =>
    norm_multiset_prod_le_one _ fun x hx => by
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
      exact hw i i.isLt
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Sym.card_sym_eq_choose,
    Fintype.card_fin]

/-- Truncated power-series inverse of `∏ j ∈ range k, (1 - w j * X)` up to degree `m`. -/
noncomputable def truncInvProd {R : Type*} [CommRing R] (w : ℕ → R) (k m : ℕ) : R[X] :=
  ∑ r ∈ range (m + 1),
    C (MvPolynomial.aeval (fun i : Fin k => w i) (MvPolynomial.hsymm (Fin k) R r)) * X ^ r

@[simp]
theorem truncInvProd_zero {R : Type*} [CommRing R] (w : ℕ → R) (m : ℕ) :
    truncInvProd w 0 m = 1 := by
  rw [truncInvProd, Finset.sum_range_succ']
  simp [aeval_hsymm_fin_zero_succ]

theorem one_sub_C_mul_X_mul_truncInvProd {R : Type*} [CommRing R] (w : ℕ → R) (k m : ℕ) :
    (1 - C (w k) * X) * truncInvProd w (k + 1) m =
      truncInvProd w k m -
        C (w k * MvPolynomial.aeval (fun i : Fin (k + 1) => w i)
          (MvPolynomial.hsymm (Fin (k + 1)) R m)) * X ^ (m + 1) := by
  let h : ℕ → ℕ → R := fun j r =>
    MvPolynomial.aeval (fun i : Fin j => w i) (MvPolynomial.hsymm (Fin j) R r)
  have h0 : ∀ j, h j 0 = 1 := fun j => by simp [h]
  change (1 - C (w k) * X) * ∑ r ∈ range (m + 1), C (h (k + 1) r) * X ^ r =
    (∑ r ∈ range (m + 1), C (h k r) * X ^ r) - C (w k * h (k + 1) m) * X ^ (m + 1)
  rw [sub_mul, one_mul, Finset.mul_sum]
  have hshift : ∑ r ∈ range (m + 1), C (w k) * X * (C (h (k + 1) r) * X ^ r) =
      ∑ r ∈ range (m + 1), C (w k * h (k + 1) r) * X ^ (r + 1) := by
    refine Finset.sum_congr rfl fun r _ => by rw [map_mul]; ring
  rw [hshift]
  rw [Finset.sum_range_succ (fun r => C (w k * h (k + 1) r) * X ^ (r + 1)) m,
    Finset.sum_range_succ' (fun r => C (h (k + 1) r) * X ^ r) m]
  have hsplit : ∑ r ∈ range m, C (h (k + 1) (r + 1)) * X ^ (r + 1) -
      ∑ r ∈ range m, C (w k * h (k + 1) r) * X ^ (r + 1) =
      ∑ r ∈ range m, C (h k (r + 1)) * X ^ (r + 1) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hrec : h (k + 1) (r + 1) = h k (r + 1) + w k * h (k + 1) r :=
      aeval_hsymm_fin_succ w k r
    rw [hrec, map_add]; ring
  have hlast : ∑ r ∈ range (m + 1), C (h k r) * X ^ r =
      ∑ r ∈ range m, C (h k (r + 1)) * X ^ (r + 1) + C (h k 0) * X ^ 0 :=
    Finset.sum_range_succ' _ _
  rw [hlast, h0 (k + 1), h0 k]
  linear_combination hsplit

/-- Turán's exact telescoping polynomial identity:
`(∏ j ∈ range n, (1 - w j * X)) * truncInvProd w n m` equals `1` minus an `X ^ (m + 1)` multiple
with explicit homogeneous symmetric coefficients. -/
theorem prod_one_sub_mul_truncInvProd {R : Type*} [CommRing R] (w : ℕ → R) (n m : ℕ) :
    (∏ j ∈ range n, (1 - C (w j) * X)) * truncInvProd w n m =
      1 - X ^ (m + 1) * ∑ k ∈ range n,
        C (w k * MvPolynomial.aeval (fun i : Fin (k + 1) => w i)
          (MvPolynomial.hsymm (Fin (k + 1)) R m)) *
          ∏ j ∈ range k, (1 - C (w j) * X) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.prod_range_succ, mul_assoc]
      rw [one_sub_C_mul_X_mul_truncInvProd]
      rw [mul_sub, ih, Finset.sum_range_succ, mul_add]
      ring

/-! ### Newton–Girard identities and annihilation for generalized power sums -/

/-- Newton–Girard identity for generalized power sums of `z : Fin n → R`:
`k * e_k(z) = (-1)^(k+1) * ∑_{a+b=k, a < k} (-1)^a e_a(z) ∑_j z_j^b`. -/
theorem newton_esymm_powerSum {R : Type*} [CommRing R] (n k : ℕ) (z : Fin n → R) :
    (k : R) * (Finset.univ.val.map z).esymm k =
      (-1 : R) ^ (k + 1) *
        ∑ a ∈ (Finset.antidiagonal k).filter (fun a => a.1 < k),
          (-1 : R) ^ a.1 * (Finset.univ.val.map z).esymm a.1 * ∑ j : Fin n, z j ^ a.2 := by
  have hid := congrArg (MvPolynomial.aeval z) (MvPolynomial.mul_esymm_eq_sum (Fin n) R k)
  simpa [MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.psum, map_sum, map_mul,
    map_pow, map_neg, map_one, map_natCast] using hid

/-- Cayley–Hamilton / Newton annihilation for generalized power sums:
the monic polynomial `P(X) = ∏ j : Fin n, (X - C (z j))` annihilates `ν ↦ ∑ j, b j * z j ^ ν`. -/
theorem prod_X_sub_annihilates_powerSum {R : Type*} [CommRing R] (n : ℕ)
    (b z : Fin n → R) (ν : ℕ) :
    ∑ k ∈ range (n + 1),
        (∏ j : Fin n, (X - C (z j))).coeff k * (∑ j : Fin n, b j * z j ^ (ν + k)) = 0 := by
  let P : R[X] := ∏ j : Fin n, (X - C (z j))
  have hdeg : P.natDegree ≤ n := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have hle : ∀ j ∈ (Finset.univ : Finset (Fin n)), (X - C (z j)).natDegree ≤ 1 := fun j _ =>
      (Polynomial.natDegree_sub_le _ _).trans (by
        simp [Polynomial.natDegree_X_le, Polynomial.natDegree_C])
    exact (Finset.sum_le_sum hle).trans (by simp)
  have hstep : ∀ j : Fin n,
      ∑ k ∈ range (n + 1), P.coeff k * z j ^ k = P.eval (z j) := fun j =>
    (Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) (z j)).symm
  have hzero : ∀ j : Fin n, P.eval (z j) = 0 := fun j => by
    simp [P, Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ j)]
  have hswap : ∑ k ∈ range (n + 1), P.coeff k * ∑ j : Fin n, b j * z j ^ (ν + k) =
      ∑ j : Fin n, b j * z j ^ ν * ∑ k ∈ range (n + 1), P.coeff k * z j ^ k := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [pow_add]; ring
  rw [hswap]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [hstep j, hzero j, mul_zero]

/-! ### Elementary combinatorial and analytic constant bounds -/

/-- `(1 + x / m) ^ m ≤ Real.exp x` for `0 < m` and `0 ≤ 1 + x / m` (for `x ≥ 0` in particular). -/
theorem one_add_div_pow_le_exp {x : ℝ} {m : ℕ} (hm : 0 < m) (hnn : 0 ≤ 1 + x / m) :
    (1 + x / m) ^ m ≤ Real.exp x := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have h1 : 1 + x / m ≤ Real.exp (x / m) := by linarith [Real.add_one_le_exp (x / m)]
  have hpow := pow_le_pow_left₀ hnn h1 m
  rwa [← Real.exp_natCast_mul, mul_div_cancel₀ x hm0] at hpow

/-- Sharp binomial bound
`∑ j ∈ range n, (m + j).choose j * 2 ^ j ≤ 2 ^ (n - 1) * (m + n).choose (n - 1)`. -/
theorem sum_choose_mul_two_pow_le (m n : ℕ) (hn : 1 ≤ n) :
    (∑ j ∈ range n, ((m + j).choose j : ℝ) * (2 : ℝ) ^ j) ≤
      (2 : ℝ) ^ (n - 1) * ((m + n).choose (n - 1) : ℝ) := by
  have hpow : ∀ j ∈ range n, ((m + j).choose j : ℝ) * (2 : ℝ) ^ j ≤
      ((m + j).choose j : ℝ) * (2 : ℝ) ^ (n - 1) := fun j hj => by
    have hjlt : j ≤ n - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hj)
    gcongr
    norm_num
  refine (Finset.sum_le_sum hpow).trans ?_
  rw [← Finset.sum_mul, mul_comm _ ((2 : ℝ) ^ (n - 1))]
  have hnat : ∑ j ∈ range n, (m + j).choose j = (m + n).choose (n - 1) := by
    have hsum := Nat.sum_range_add_choose (n - 1) m
    have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
    rw [hn1, Nat.add_comm (n - 1) m, add_assoc, hn1] at hsum
    have hsym : (m + n).choose (m + 1) = (m + n).choose (n - 1) := by
      have h := Nat.choose_symm (by omega : m + 1 ≤ m + n)
      rw [show m + n - (m + 1) = n - 1 by omega] at h
      exact h.symm
    rw [hsym] at hsum
    have hcongr : ∑ j ∈ range n, (m + j).choose j = ∑ i ∈ range n, (i + m).choose m := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.add_comm m j, Nat.choose_symm_add]
    exact hcongr.trans hsum
  have hreal : (∑ j ∈ range n, ((m + j).choose j : ℝ)) ≤ ((m + n).choose (n - 1) : ℝ) := by
    exact_mod_cast hnat.le
  exact mul_le_mul_of_nonneg_left hreal (by positivity)

/-- Turán's First Main Theorem constant bound:
`∑ j ∈ range n, (m + j).choose j * 2 ^ j ≤ (2 * Real.exp 1 * (m + n) / n) ^ n`. -/
theorem turan_firstMain_const_le (m n : ℕ) (hn : 1 ≤ n) :
    (∑ j ∈ range n, ((m + j).choose j : ℝ) * (2 : ℝ) ^ j) ≤
      (2 * Real.exp 1 * (m + n : ℝ) / n) ^ n := by
  refine (sum_choose_mul_two_pow_le m n hn).trans ?_
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmn_pos : (0 : ℝ) < m + n := by positivity
  have hchoose_le : ((m + n).choose (n - 1) : ℝ) ≤
      (m + n : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))]
    have h1 : (m + n).choose (n - 1) * (n - 1).factorial ≤ (m + n) ^ (n - 1) := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose (m + n) (n - 1)]
      exact Nat.descFactorial_le_pow (m + n) (n - 1)
    exact_mod_cast h1
  have hfact : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp (n : ℝ) :=
    Real.pow_div_factorial_le_exp (x := (n : ℝ)) (by positivity) n
  have hexp : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ (Real.exp 1) ^ n := by
    simpa [← Real.exp_natCast_mul] using hfact
  have hinv_fact : (1 : ℝ) / ((n - 1).factorial : ℝ) ≤
      (n : ℝ) ^ (1 - (n : ℤ)) * (Real.exp 1) ^ n := by
    have hn_fac : (n.factorial : ℝ) = n * ((n - 1).factorial : ℝ) := by
      have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
      have hn1' : ((n - 1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast hn1
      conv_lhs => rw [← hn1, Nat.factorial_succ]
      push_cast
      rw [hn1']
    have hexp' : (1 : ℝ) / (n.factorial : ℝ) ≤ (Real.exp 1) ^ n / (n : ℝ) ^ n := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))] at hexp
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n)) (pow_pos hn_pos n)]
      linarith [hexp]
    calc (1 : ℝ) / ((n - 1).factorial : ℝ)
        = (n : ℝ) * (1 / (n.factorial : ℝ)) := by rw [hn_fac]; field_simp
      _ ≤ (n : ℝ) * ((Real.exp 1) ^ n / (n : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left hexp' hn_pos.le
      _ = (n : ℝ) ^ (1 - (n : ℤ)) * (Real.exp 1) ^ n := by
          rw [zpow_sub₀ hn_pos.ne', zpow_one, zpow_natCast]; ring
  have h2pow : (2 : ℝ) ^ (n - 1) ≤ (2 : ℝ) ^ n :=
    pow_le_pow_right₀ (by norm_num) (Nat.sub_le n 1)
  calc (2 : ℝ) ^ (n - 1) * ((m + n).choose (n - 1) : ℝ)
      ≤ (2 : ℝ) ^ n * ((m + n : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ)) :=
        mul_le_mul h2pow hchoose_le (by positivity) (by positivity)
    _ ≤ (2 : ℝ) ^ n * ((m + n : ℝ) ^ (n - 1) *
          ((n : ℝ) ^ (1 - (n : ℤ)) * (Real.exp 1) ^ n)) := by
        gcongr
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv_fact (by positivity)
    _ = (2 * Real.exp 1 * (m + n : ℝ) / n) ^ n * ((n : ℝ) / (m + n : ℝ)) := by
        have hmn0 : (m + n : ℝ) ≠ 0 := hmn_pos.ne'
        have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
        rw [div_pow, mul_pow, mul_pow, zpow_sub₀ hn0, zpow_one, zpow_natCast]
        have hpow_mn : (m + n : ℝ) ^ n = (m + n : ℝ) ^ (n - 1) * (m + n : ℝ) := by
          rw [← pow_succ, Nat.sub_add_cancel hn]
        rw [hpow_mn]
        field_simp
    _ ≤ (2 * Real.exp 1 * (m + n : ℝ) / n) ^ n * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_one hmn_pos]
        linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    _ = (2 * Real.exp 1 * (m + n : ℝ) / n) ^ n := mul_one _

/-- Any nonzero coefficient of `X ^ (m + 1) * Q` with `Q.natDegree ≤ n - 1` (`1 ≤ n`) lies in
`Finset.Icc (m + 1) (m + n)`. -/
theorem support_X_pow_mul_subset_Icc {n m : ℕ} (hn : 1 ≤ n) (Q : ℂ[X])
    (hQdeg : Q.natDegree ≤ n - 1) :
    ∀ ν ∈ (X ^ (m + 1) * Q).support, ν ∈ Finset.Icc (m + 1) (m + n) := by
  intro ν hν
  have hne : (X ^ (m + 1) * Q).coeff ν ≠ 0 := Polynomial.mem_support_iff.mp hν
  rw [Finset.mem_Icc]
  refine ⟨?_, ?_⟩
  · by_contra! hlt
    have hzero : (X ^ (m + 1) * Q).coeff ν = 0 := by
      rw [Polynomial.coeff_X_pow_mul']
      simp only [show ¬ m + 1 ≤ ν by omega, ↓reduceIte]
    exact hne hzero
  · have hle := Polynomial.le_natDegree_of_ne_zero hne
    have hdeg : (X ^ (m + 1) * Q).natDegree ≤ m + n := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      have hx : (X ^ (m + 1) : ℂ[X]).natDegree ≤ m + 1 := Polynomial.natDegree_X_pow_le (m + 1)
      omega
    omega

end Cslib.NumberTheory.TuranPowerSum
