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
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import CslibFrontier.Tactic.NatDegree
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric Polynomial Identities, Power-Sum Recurrences, and Coefficient Bounds

Algebraic and combinatorial foundations for Turán's power-sum method
([Turan1984]; [Montgomery1994]):

## Main definitions

* `Cslib.NumberTheory.TuranPowerSum.truncInvProd`: the truncated power-series inverse of
  `∏ j ∈ range k, (1 - w j * X)` up to degree `m`, built from Mathlib's `MvPolynomial.hsymm`.

## Main results

* `Cslib.NumberTheory.TuranPowerSum.norm_sum_eval_le_sum_norm_mul_sup`: polynomial coefficient
  `ℓ¹` bound for `‖∑ j, b j * p.eval (z j)‖` when `p` is supported on `[m + 1, m + n]`.
* `Cslib.NumberTheory.TuranPowerSum.norm_aeval_hsymm_fin_le`: binomial bound for evaluated
  complete homogeneous symmetric polynomials on bounded inputs.
* `Cslib.NumberTheory.TuranPowerSum.truncInvProd_def`,
  `Cslib.NumberTheory.TuranPowerSum.coeff_truncInvProd`,
  `Cslib.NumberTheory.TuranPowerSum.truncInvProd_zero`: defining equation, coefficient
  specification, and `k = 0` specialization for `truncInvProd`.
* `Cslib.NumberTheory.TuranPowerSum.prod_one_sub_mul_truncInvProd`: Turán's exact telescoping
  remainder identity for `(∏ j ∈ range n, (1 - C (w j) * X)) * truncInvProd w n m`.
* `Cslib.NumberTheory.TuranPowerSum.prod_X_sub_annihilates_powerSum`: Cayley–Hamilton
  annihilation identity for generalized power sums `∑ j, b j * z j ^ ν`.
* `Cslib.NumberTheory.TuranPowerSum.turan_firstMain_const_le`: the analytical constant bound
  `∑ j ∈ range n, (m + j).choose j * 2 ^ j ≤ (2 * Real.exp 1 * (m + n) / n) ^ n`.
* `Cslib.NumberTheory.TuranPowerSum.support_X_pow_mul_subset_Icc`: support localization for
  `X ^ (m + 1) * Q` with `Q.natDegree ≤ n - 1`.

## References

* [H. L. Montgomery, *Ten Lectures on the Interface Between Analytic Number Theory and Harmonic
  Analysis*][Montgomery1994]
* [P. Turán, *On a New Method of Analysis and Its Applications*][Turan1984]
-/

public section

namespace Cslib.NumberTheory.TuranPowerSum

open scoped BigOperators Polynomial
open Finset Polynomial

/-! ### Weighted coefficient-sum evaluation bound -/

/-- If a polynomial `p` over a seminormed commutative ring `R` is supported on `[m + 1, m + n]`,
then `‖∑ j, b j * p.eval (z j)‖` is bounded by `(p.sum fun _ a => ‖a‖)` times the maximum of
`‖∑ j, b j * z j ^ ν‖` over `ν ∈ [m + 1, m + n]`. -/
theorem norm_sum_eval_le_sum_norm_mul_sup {R : Type*} [SeminormedCommRing R]
    {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (b z : Fin n → R) (p : R[X])
    (hsupp : ∀ ν ∈ p.support, ν ∈ Finset.Icc (m + 1) (m + n)) :
    ‖∑ j, b j * p.eval (z j)‖ ≤
      (p.sum fun _ a => ‖a‖) *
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
      ≤ ∑ ν ∈ p.support, ‖p.coeff ν‖ * ‖∑ j, b j * z j ^ ν‖ :=
        Finset.sum_le_sum fun ν _ => norm_mul_le _ _
    _ ≤ ∑ ν ∈ p.support, ‖p.coeff ν‖ *
          (Finset.Icc (m + 1) (m + n)).sup' hne (fun ν => ‖∑ j, b j * z j ^ ν‖) :=
        Finset.sum_le_sum fun ν hν => mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun ν => ‖∑ j, b j * z j ^ ν‖) (hsupp ν hν)) (norm_nonneg _)
    _ = (p.sum fun _ a => ‖a‖) *
          (Finset.Icc (m + 1) (m + n)).sup' hne (fun ν => ‖∑ j, b j * z j ^ ν‖) := by
        rw [← Finset.sum_mul, Polynomial.sum_def]

/-! ### Complete homogeneous symmetric polynomials and Turán's truncation identity -/

private lemma aeval_hsymm_fin_succ {R : Type*} [CommRing R] (w : ℕ → R) (k r : ℕ) :
    MvPolynomial.aeval (fun i : Fin (k + 1) => w i) (MvPolynomial.hsymm (Fin (k + 1)) R (r + 1)) =
      MvPolynomial.aeval (fun i : Fin k => w i) (MvPolynomial.hsymm (Fin k) R (r + 1)) +
        w k * MvPolynomial.aeval (fun i : Fin (k + 1) => w i)
          (MvPolynomial.hsymm (Fin (k + 1)) R r) := by
  have heq : ∀ {n m : ℕ},
      MvPolynomial.aeval (fun i : Fin n => w i) (MvPolynomial.hsymm (Fin n) R m) =
        ∑ s : Sym (Fin n) m, (s.val.map (fun i : Fin n => w i.val)).prod := fun {n m} => by
    simp only [MvPolynomial.hsymm, map_sum, ← Multiset.prod_hom', MvPolynomial.aeval_X]
  rw [heq, heq, heq]
  let eInv : Sym (Option (Fin k)) r ⊕ Sym (Fin k) (r + 1) ≃ Sym (Fin (k + 1)) (r + 1) :=
    (symOptionSuccEquiv (α := Fin k) (n := r)).symm.trans
      (Sym.equivCongr finSuccEquivLast.symm)
  let f : Sym (Option (Fin k)) r ⊕ Sym (Fin k) (r + 1) → R := fun x => match x with
    | Sum.inl s =>
        w k * ((s.map finSuccEquivLast.symm).val.map (fun i => w i.val)).prod
    | Sum.inr s => (s.val.map (fun i : Fin k => w i.val)).prod
  have hmatch : ∀ x, f x = ((eInv x).val.map (fun i : Fin (k + 1) => w i.val)).prod := by
    intro x
    cases x with
    | inl s =>
        change f (Sum.inl s) =
          (((none ::ₛ s).map finSuccEquivLast.symm).val.map (fun i => w i.val)).prod
        dsimp only [f]
        simp [Sym.coe_map, Sym.coe_cons]
    | inr s =>
        change f (Sum.inr s) =
          (((s.map Function.Embedding.some).map finSuccEquivLast.symm).val.map
            (fun i => w i.val)).prod
        dsimp only [f]
        simp [Sym.coe_map]
  rw [← Fintype.sum_equiv eInv f _ hmatch, Fintype.sum_sum_type, add_comm]
  congr 1
  rw [← Finset.mul_sum]
  congr 1
  exact Fintype.sum_equiv (Sym.equivCongr finSuccEquivLast.symm) _ _ fun _ => rfl

private lemma aeval_hsymm_fin_zero_succ {R : Type*} [CommRing R] (w : ℕ → R) (r : ℕ) :
    MvPolynomial.aeval (fun i : Fin 0 => w i) (MvPolynomial.hsymm (Fin 0) R (r + 1)) = 0 := by
  simp only [MvPolynomial.hsymm, map_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  exfalso
  obtain ⟨a, _⟩ := Multiset.card_pos_iff_exists_mem.mp (by rw [s.prop]; omega)
  exact Fin.elim0 a

private lemma norm_multiset_prod_le_one {R : Type*} [SeminormedCommRing R] [NormOneClass R]
    (m : Multiset R) (hm : ∀ x ∈ m, ‖x‖ ≤ 1) :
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

/-- Upper bound `‖h_r(w_0, …, w_{k-1})‖ ≤ (k + r - 1).choose r` whenever `‖w_i‖ ≤ 1`. -/
theorem norm_aeval_hsymm_fin_le {R : Type*} [SeminormedCommRing R] [NormOneClass R]
    (w : ℕ → R) (k r : ℕ) (hw : ∀ i < k, ‖w i‖ ≤ 1) :
    ‖MvPolynomial.aeval (fun i : Fin k => w i) (MvPolynomial.hsymm (Fin k) R r)‖ ≤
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

/-- Defining formula for `truncInvProd`. -/
theorem truncInvProd_def {R : Type*} [CommRing R] (w : ℕ → R) (k m : ℕ) :
    truncInvProd w k m = ∑ r ∈ range (m + 1),
      C (MvPolynomial.aeval (fun i : Fin k => w i) (MvPolynomial.hsymm (Fin k) R r)) * X ^ r := by
  unfold truncInvProd
  rfl

/-- Coefficient specification for `truncInvProd`. -/
theorem coeff_truncInvProd {R : Type*} [CommRing R] (w : ℕ → R) (k m r : ℕ) :
    (truncInvProd w k m).coeff r =
      if r ≤ m then
        MvPolynomial.aeval (fun i : Fin k => w i) (MvPolynomial.hsymm (Fin k) R r)
      else 0 := by
  unfold truncInvProd
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  by_cases hr : r ≤ m <;> simp [hr]

/-- Empty-product specialization of `truncInvProd`. -/
@[simp]
theorem truncInvProd_zero {R : Type*} [CommRing R] (w : ℕ → R) (m : ℕ) :
    truncInvProd w 0 m = 1 := by
  unfold truncInvProd
  rw [Finset.sum_range_succ']
  simp [aeval_hsymm_fin_zero_succ]

private lemma one_sub_C_mul_X_mul_truncInvProd {R : Type*} [CommRing R] (w : ℕ → R) (k m : ℕ) :
    (1 - C (w k) * X) * truncInvProd w (k + 1) m =
      truncInvProd w k m -
        C (w k * MvPolynomial.aeval (fun i : Fin (k + 1) => w i)
          (MvPolynomial.hsymm (Fin (k + 1)) R m)) * X ^ (m + 1) := by
  let h : ℕ → ℕ → R := fun j r =>
    MvPolynomial.aeval (fun i : Fin j => w i) (MvPolynomial.hsymm (Fin j) R r)
  have h0 : ∀ j, h j 0 = 1 := fun j => by simp [h]
  unfold truncInvProd
  change (1 - C (w k) * X) * ∑ r ∈ range (m + 1), C (h (k + 1) r) * X ^ r =
    (∑ r ∈ range (m + 1), C (h k r) * X ^ r) - C (w k * h (k + 1) m) * X ^ (m + 1)
  rw [sub_mul, one_mul, Finset.mul_sum]
  have hshift : ∑ r ∈ range (m + 1), C (w k) * X * (C (h (k + 1) r) * X ^ r) =
      ∑ r ∈ range (m + 1), C (w k * h (k + 1) r) * X ^ (r + 1) :=
    Finset.sum_congr rfl fun r _ => by rw [map_mul]; ring
  rw [hshift, Finset.sum_range_succ (fun r => C (w k * h (k + 1) r) * X ^ (r + 1)) m,
    Finset.sum_range_succ' (fun r => C (h (k + 1) r) * X ^ r) m]
  have hsplit : ∑ r ∈ range m, C (h (k + 1) (r + 1)) * X ^ (r + 1) -
      ∑ r ∈ range m, C (w k * h (k + 1) r) * X ^ (r + 1) =
      ∑ r ∈ range m, C (h k (r + 1)) * X ^ (r + 1) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [h]
    rw [aeval_hsymm_fin_succ w k r, map_add]
    ring
  rw [Finset.sum_range_succ' (fun r => C (h k r) * X ^ r) m, h0 (k + 1), h0 k]
  linear_combination hsplit

/-- Turán's exact telescoping polynomial identity:
`(∏ j ∈ range n, (1 - C (w j) * X)) * truncInvProd w n m` equals `1` minus an `X ^ (m + 1)`
multiple with explicit homogeneous symmetric coefficients. -/
theorem prod_one_sub_mul_truncInvProd {R : Type*} [CommRing R] (w : ℕ → R) (n m : ℕ) :
    (∏ j ∈ range n, (1 - C (w j) * X)) * truncInvProd w n m =
      1 - X ^ (m + 1) * ∑ k ∈ range n,
        C (w k * MvPolynomial.aeval (fun i : Fin (k + 1) => w i)
          (MvPolynomial.hsymm (Fin (k + 1)) R m)) *
          ∏ j ∈ range k, (1 - C (w j) * X) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.prod_range_succ, mul_assoc, one_sub_C_mul_X_mul_truncInvProd, mul_sub, ih,
        Finset.sum_range_succ, mul_add]
      ring

private example :
    (truncInvProd (fun _ : ℕ => (2 : ℚ)) 1 1).coeff 0 = 1 ∧
      (truncInvProd (fun _ : ℕ => (2 : ℚ)) 1 1).coeff 1 = 2 ∧
      (truncInvProd (fun _ : ℕ => (2 : ℚ)) 1 1).coeff 2 = 0 := by
  simp [coeff_truncInvProd, MvPolynomial.hsymm_one]

/-! ### Cayley–Hamilton annihilation for generalized power sums -/

/-- Cayley–Hamilton / Newton annihilation for generalized power sums:
the monic polynomial `P(X) = ∏ j : Fin n, (X - C (z j))` annihilates `ν ↦ ∑ j, b j * z j ^ ν`. -/
theorem prod_X_sub_annihilates_powerSum {R : Type*} [CommRing R] (n : ℕ)
    (b z : Fin n → R) (ν : ℕ) :
    ∑ k ∈ range (n + 1),
        (∏ j : Fin n, (X - C (z j))).coeff k * (∑ j : Fin n, b j * z j ^ (ν + k)) = 0 := by
  let P : R[X] := ∏ j : Fin n, (X - C (z j))
  have hdeg : P.natDegree ≤ n := by
    dsimp only [P]
    nat_degree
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
    rw [pow_add]
    ring
  rw [hswap]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [hstep j, hzero j, mul_zero]

/-! ### Elementary combinatorial and analytic constant bounds -/

private lemma sum_choose_mul_two_pow_le (m n : ℕ) (hn : 1 ≤ n) :
    (∑ j ∈ range n, ((m + j).choose j : ℝ) * (2 : ℝ) ^ j) ≤
      (2 : ℝ) ^ (n - 1) * ((m + n).choose (n - 1) : ℝ) := by
  refine (Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (pow_le_pow_right₀
    (by norm_num) (Nat.le_sub_one_of_lt (Finset.mem_range.mp hj))) (by positivity)).trans ?_
  rw [← Finset.sum_mul, mul_comm _ ((2 : ℝ) ^ (n - 1))]
  have hsum := Nat.sum_range_add_choose (n - 1) m
  have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
  rw [hn1, Nat.add_comm (n - 1) m, add_assoc, hn1,
    Nat.choose_symm_of_eq_add (by omega : m + n = (m + 1) + (n - 1))] at hsum
  have hcongr : ∑ j ∈ range n, (m + j).choose j = ∑ i ∈ range n, (i + m).choose m :=
    Finset.sum_congr rfl fun j _ => by rw [Nat.add_comm m j, Nat.choose_symm_add]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (hcongr.trans hsum).le) (by positivity)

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
    exact_mod_cast (by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose (m + n) (n - 1)]
      exact Nat.descFactorial_le_pow (m + n) (n - 1))
  have hexp : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ (Real.exp 1) ^ n := by
    simpa [← Real.exp_natCast_mul] using
      Real.pow_div_factorial_le_exp (x := (n : ℝ)) (by positivity) n
  have hn_fac : (n.factorial : ℝ) = n * ((n - 1).factorial : ℝ) := by
    have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
    conv_lhs => rw [← hn1, Nat.factorial_succ]
    push_cast
    rw [show ((n - 1 : ℕ) : ℝ) + 1 = n by exact_mod_cast hn1]
  have hinv_fact : (1 : ℝ) / ((n - 1).factorial : ℝ) ≤
      (n : ℝ) * ((Real.exp 1) ^ n / (n : ℝ) ^ n) := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (n - 1)))]
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n)), hn_fac] at hexp
    have : ((n : ℝ) ^ n / (n : ℝ) ^ n) = 1 := div_self (pow_ne_zero n hn_pos.ne')
    calc (1 : ℝ) = ((n : ℝ) ^ n) / (n : ℝ) ^ n := this.symm
      _ ≤ (Real.exp 1) ^ n * (n * ((n - 1).factorial : ℝ)) / (n : ℝ) ^ n :=
          div_le_div_of_nonneg_right hexp (by positivity)
      _ = (n : ℝ) * ((Real.exp 1) ^ n / (n : ℝ) ^ n) * ((n - 1).factorial : ℝ) := by ring
  have hkey : (2 : ℝ) ^ (n - 1) * ((m + n).choose (n - 1) : ℝ) ≤
      (2 * Real.exp 1 * (m + n : ℝ) / n) ^ n * ((n : ℝ) / (m + n : ℝ)) := by
    have h1 : (2 : ℝ) ^ (n - 1) * ((m + n).choose (n - 1) : ℝ) ≤
        (2 : ℝ) ^ n * ((m + n : ℝ) ^ (n - 1) * ((n : ℝ) * ((Real.exp 1) ^ n / (n : ℝ) ^ n))) := by
      refine mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.sub_le n 1))
        (hchoose_le.trans (by simpa [div_eq_mul_inv] using
          mul_le_mul_of_nonneg_left hinv_fact (by positivity))) (by positivity) (by positivity)
    refine h1.trans_eq ?_
    have hmn0 : (m + n : ℝ) ≠ 0 := hmn_pos.ne'
    have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hpow_mn : (m + n : ℝ) ^ n = (m + n : ℝ) ^ (n - 1) * (m + n : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    rw [div_pow, mul_pow, mul_pow, hpow_mn]
    field_simp
  refine hkey.trans ((mul_le_mul_of_nonneg_left ((div_le_one hmn_pos).mpr ?_)
    (by positivity)).trans_eq (mul_one _))
  linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- Any nonzero coefficient of `X ^ (m + 1) * Q` with `Q.natDegree ≤ n - 1` (`1 ≤ n`) lies in
`Finset.Icc (m + 1) (m + n)`. -/
theorem support_X_pow_mul_subset_Icc {R : Type*} [Semiring R] {n m : ℕ} (hn : 1 ≤ n) (Q : R[X])
    (hQdeg : Q.natDegree ≤ n - 1) :
    ∀ ν ∈ (X ^ (m + 1) * Q).support, ν ∈ Finset.Icc (m + 1) (m + n) := by
  intro ν hν
  have hne : (X ^ (m + 1) * Q).coeff ν ≠ 0 := Polynomial.mem_support_iff.mp hν
  rw [Finset.mem_Icc]
  refine ⟨?_, ?_⟩
  · by_contra! hlt
    exact hne (by rw [Polynomial.coeff_X_pow_mul']; simp [show ¬ m + 1 ≤ ν by omega])
  · have hle := Polynomial.le_natDegree_of_ne_zero hne
    have hdeg : (X ^ (m + 1) * Q).natDegree ≤ m + n := by nat_degree
    omega

end Cslib.NumberTheory.TuranPowerSum
