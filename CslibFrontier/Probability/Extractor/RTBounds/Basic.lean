/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.UnitInterval
import CslibFrontier.Foundations.BooleanAnalysis.KhintchineKahane
import CslibFrontier.Probability.Divergence.Pi
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformBridge
import CslibFrontier.Probability.Product.Estimator
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Bernoulli, KL, and binomial bounds for Radhakrishnan–Ta-Shma

Supporting discrete probability and binomial estimates used by
`CslibFrontier.Probability.Extractor.RTBounds` to formalize [RadhakrishnanTaShma2000]:

* Expectation of weighted `bitVal` sums under independent biased coins (`sum_pi_coin_bitVal_mean`),
  via `Cslib.Probability.PMF.sum_pi_mul_sum`.
* KL upper bound for coordinate-tilted fair coins (`kl_pi_coin_uniform`), via
  `Cslib.Probability.PMF.sum_mul_log_div_pi`.
* Symmetrized Bernoulli Khintchine lower bound (`symmetrize_bernoulli_khintchine`), via
  `Cslib.BitString.sum_sq_le_two_mul_expect_abs_sum_mul_signVal_sq`, and heavy/light square-root
  lower bound (`heavy_light_sqrt_lower`).
* Exponential upper bound on the hypergeometric binomial ratio `C(M, t) / C(M - D, t)`
  (`choose_div_choose_le_exp`).

## Main results

* `Cslib.Probability.RTBounds.sum_pi_coin_bitVal_mean`,
  `Cslib.Probability.RTBounds.kl_pi_coin_uniform`: biased-coin expectation and tilted-coin KL
  divergence.
* `Cslib.Probability.RTBounds.symmetrize_bernoulli_khintchine`,
  `Cslib.Probability.RTBounds.heavy_light_sqrt_lower`: Bernoulli deviation lower bounds.
* `Cslib.Probability.RTBounds.choose_div_choose_le_exp`: exponential bound on
  `C(M, t) / C(M - D, t)`.

## References

* [J. Radhakrishnan, A. Ta-Shma, *Bounds for Dispersers, Extractors, and Depth-Two
  Superconcentrators*, SIAM J. Discrete Math. 13(1), 2–24, 2000][RadhakrishnanTaShma2000]
-/

public section

namespace Cslib.Probability.RTBounds

open Cslib.BitString Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators

section ProductBernoulli

/-- Mean of a weighted sum of `bitVal` indicators under `PMF.pi fun _ => PMF.coin q`. -/
lemma sum_pi_coin_bitVal_mean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (w : ι → ℝ) :
    ∑ x : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
        (∑ i, w i * bitVal ℝ (x i)) =
      (q : ℝ) * ∑ i, w i := by
  rw [sum_pi_mul_sum (fun _ => PMF.coin q) (fun i b => w i * bitVal ℝ b), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  simp only [PMF.coin_apply_toReal, bitVal_true, bitVal_false, mul_one, mul_zero, add_zero,
    Bool.false_eq_true, ↓reduceIte]

private lemma sum_pi_coin_bitVal_var {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (w : ι → ℝ) :
    ∑ x : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
        (∑ i, w i * (bitVal ℝ (x i) - (q : ℝ))) ^ 2 =
      (q : ℝ) * (1 - (q : ℝ)) * ∑ i, (w i) ^ 2 := by
  have hf (i : ι) : ∑ b : Bool, (PMF.coin q b).toReal * (w i * (bitVal ℝ b - (q : ℝ))) = 0 := by
    rw [Fintype.sum_bool]
    simp only [PMF.coin_apply_toReal, bitVal_true, bitVal_false, Bool.false_eq_true, ↓reduceIte]
    ring
  rw [sum_pi_mul_sq_sum (fun _ => PMF.coin q) (fun i b => w i * (bitVal ℝ b - (q : ℝ))) hf,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  simp only [PMF.coin_apply_toReal, bitVal_true, bitVal_false, Bool.false_eq_true, ↓reduceIte]
  ring

private lemma sum_pi_cylinder_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (A C : Finset ι)
    (hdisj : Disjoint A C) (x : ι → Bool) :
    ∏ i, (if i ∈ A then (if x i then (1 : ℝ) else 0)
      else if i ∈ C then (if x i then 0 else 1) else 1) =
      if (∀ i ∈ A, x i = true) ∧ (∀ i ∈ C, x i = false) then (1 : ℝ) else 0 := by
  by_cases h : (∀ i ∈ A, x i = true) ∧ (∀ i ∈ C, x i = false)
  · rw [ite_eq_left h]
    refine Finset.prod_eq_one fun i _ => ?_
    by_cases hiA : i ∈ A
    · simp only [hiA, ↓reduceIte, h.1 i hiA]
    · by_cases hiC : i ∈ C
      · simp only [hiA, hiC, ↓reduceIte, h.2 i hiC, Bool.false_eq_true]
      · simp only [hiA, hiC, ↓reduceIte]
  · rw [ite_eq_right h]
    rcases not_and_or.mp h with hA | hC
    · push Not at hA
      obtain ⟨i, hiA, hxi⟩ := hA
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (by simp only [hiA, ↓reduceIte, Bool.eq_false_iff.mpr hxi, Bool.false_eq_true])
    · push Not at hC
      obtain ⟨i, hiC, hxi⟩ := hC
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (by simp only [Finset.disjoint_right.mp hdisj hiC, hiC, ↓reduceIte, hxi])

private lemma sum_pi_cylinder {ι : Type*} [Fintype ι] [DecidableEq ι] (q : unitInterval)
    (A C : Finset ι) (hdisj : Disjoint A C) :
    ∑ x : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
        (if (∀ i ∈ A, x i = true) ∧ (∀ i ∈ C, x i = false) then (1 : ℝ) else 0) =
      (q : ℝ) ^ A.card * (1 - q : ℝ) ^ C.card := by
  let g : ι → Bool → ℝ := fun i b =>
    if i ∈ A then (if b then 1 else 0) else if i ∈ C then (if b then 0 else 1) else 1
  have hfactor (i : ι) : ∑ b : Bool, (PMF.coin q b).toReal * g i b =
      if i ∈ A then (q : ℝ) else if i ∈ C then 1 - (q : ℝ) else 1 := by
    rw [Fintype.sum_bool]
    by_cases hiA : i ∈ A
    · simp only [g, hiA, ↓reduceIte, PMF.coin_apply_toReal, Bool.false_eq_true, mul_one, mul_zero,
        add_zero]
    · by_cases hiC : i ∈ C <;>
        simp only [g, hiA, hiC, ↓reduceIte, PMF.coin_apply_toReal, Bool.false_eq_true, mul_one,
          mul_zero, zero_add, add_sub_cancel]
  have hprod : ∑ x : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
        (if (∀ i ∈ A, x i = true) ∧ (∀ i ∈ C, x i = false) then (1 : ℝ) else 0) =
      ∏ i, (if i ∈ A then (q : ℝ) else if i ∈ C then 1 - (q : ℝ) else 1) := by
    have h1 (x : ι → Bool) :
        ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
          (if (∀ i ∈ A, x i = true) ∧ (∀ i ∈ C, x i = false) then (1 : ℝ) else 0) =
        ((PMF.pi fun _ : ι => PMF.coin q) x).toReal * ∏ i, g i (x i) := by
      rw [sum_pi_cylinder_prod A C hdisj x]
    simp_rw [h1, sum_pi_mul_prod, hfactor]
  rw [hprod, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ A)]
  have h1 : ∏ x ∈ Finset.univ.filter (· ∈ A),
      (if x ∈ A then (q : ℝ) else if x ∈ C then 1 - (q : ℝ) else 1) = (q : ℝ) ^ A.card := by
    rw [show Finset.univ.filter (· ∈ A) = A by ext; simp,
      Finset.prod_congr rfl fun i hi => ite_eq_left hi, Finset.prod_const]
  have h2 : ∏ x ∈ Finset.univ.filter (fun i => ¬i ∈ A),
      (if x ∈ A then (q : ℝ) else if x ∈ C then 1 - (q : ℝ) else 1) =
        (1 - (q : ℝ)) ^ C.card := by
    rw [Finset.prod_congr rfl fun x hx => ite_eq_right (Finset.mem_filter.mp hx).2,
      Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    congr 2; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    exact fun hxC => Finset.disjoint_right.mp hdisj hxC
  rw [h1, h2]

end ProductBernoulli

section CoinKL

/-- KL divergence of a product of `S`-tilted `Bern(1/2 - δ)` coins against uniform is at most
`4 * |S| * δ ^ 2`. -/
lemma kl_pi_coin_uniform {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) :
    let q : ι → unitInterval := fun i =>
      ⟨if i ∈ S then 1 / 2 - δ else 1 / 2, by split_ifs <;> constructor <;> linarith⟩
    ∑ r : ι → Bool, ((PMF.pi fun i => PMF.coin (q i)) r).toReal *
        Real.log (((PMF.pi fun i => PMF.coin (q i)) r).toReal /
          ((PMF.uniformOfFintype (ι → Bool)) r).toReal) ≤
      4 * S.card * δ ^ 2 := by
  intro q
  have hsupp (i : ι) : (PMF.coin (q i)).support ⊆ (PMF.uniformOfFintype Bool).support :=
    fun b _ => PMF.mem_support_uniformOfFintype b
  rw [← pi_uniformOfFintype, sum_mul_log_div_pi hsupp]
  have hcoord (i : ι) :
      ∑ b : Bool, (PMF.coin (q i) b).toReal *
          Real.log ((PMF.coin (q i) b).toReal / ((PMF.uniformOfFintype Bool) b).toReal) ≤
        if i ∈ S then 4 * δ ^ 2 else 0 := by
    rw [Fintype.sum_bool]
    have hu : ((PMF.uniformOfFintype Bool) true).toReal = 1 / 2 ∧
        ((PMF.uniformOfFintype Bool) false).toReal = 1 / 2 := by
      simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
        ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div, and_self]
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte, PMF.coin_apply_toReal, Bool.false_eq_true, hu.1, hu.2, q]
      have h1 : (1 / 2 - δ) / (1 / 2 : ℝ) = 1 - 2 * δ := by ring
      have h2 : (1 - (1 / 2 - δ)) / (1 / 2 : ℝ) = 1 + 2 * δ := by ring
      rw [h1, h2]
      have hl1 : Real.log (1 - 2 * δ) ≤ -(2 * δ) := by
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 - 2 * δ by linarith)]
      have hl2 : Real.log (1 + 2 * δ) ≤ 2 * δ := by
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 2 * δ by linarith)]
      have hm1 := mul_le_mul_of_nonneg_left hl1 (show (0 : ℝ) ≤ 1 / 2 - δ by linarith)
      have hm2 := mul_le_mul_of_nonneg_left hl2 (show (0 : ℝ) ≤ 1 - (1 / 2 - δ) by linarith)
      linarith
    · simp only [hi, ↓reduceIte, PMF.coin_apply_toReal, Bool.false_eq_true, hu.1, hu.2, q,
        sub_half, div_self (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.log_one, mul_zero, add_zero,
        le_refl]
  calc ∑ i, ∑ b : Bool, (PMF.coin (q i) b).toReal *
          Real.log ((PMF.coin (q i) b).toReal / ((PMF.uniformOfFintype Bool) b).toReal)
      ≤ ∑ i, (if i ∈ S then 4 * δ ^ 2 else 0) := Finset.sum_le_sum fun i _ => hcoord i
    _ = 4 * S.card * δ ^ 2 := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          show Finset.univ.filter (· ∈ S) = S by ext; simp]
        ring

end CoinKL

section SymmetrizationAndKhintchine

private lemma xor_coin_distrib (q : unitInterval) :
    let q2 : unitInterval := ⟨2 * (q : ℝ) * (1 - (q : ℝ)), by
      have h0 := q.property.1; have h1 := q.property.2; constructor <;> nlinarith⟩
    ∀ c : Bool,
      (∑ a : Bool, ∑ b : Bool,
        if xor a b = c then (PMF.coin q a).toReal * (PMF.coin q b).toReal else 0) =
        (PMF.coin q2 c).toReal := by
  intro q2 c
  cases c <;> simp only [Fintype.sum_bool, Bool.xor_true, Bool.xor_false, Bool.false_eq_true,
    ↓reduceIte, Bool.true_eq_false, Bool.not_true, Bool.not_false, PMF.coin_apply_toReal,
    q2] <;> ring

private lemma pi_xor_fiber_prod {ι : Type*} [Fintype ι] (q : unitInterval)
    (z x y : ι → Bool) :
    (if (fun i => xor (x i) (y i)) = z then
      ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
        ((PMF.pi fun _ : ι => PMF.coin q) y).toReal else 0) =
      ∏ i, (if xor (x i) (y i) = z i then
        (PMF.coin q (x i)).toReal * (PMF.coin q (y i)).toReal else 0) := by
  by_cases h : (fun i => xor (x i) (y i)) = z
  · rw [ite_eq_left h, PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => (ite_eq_left (congrFun h i)).symm
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ : ∃ i, xor (x i) (y i) ≠ z i := by
      by_contra hall; push Not at hall; exact h (funext hall)
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm

private lemma pi_xor_fiber_mass {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (z : ι → Bool) :
    let q2 : unitInterval := ⟨2 * (q : ℝ) * (1 - (q : ℝ)), by
      have h0 := q.property.1; have h1 := q.property.2; constructor <;> nlinarith⟩
    (∑ x : ι → Bool, ∑ y : ι → Bool,
      if (fun i => xor (x i) (y i)) = z then
        ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
          ((PMF.pi fun _ : ι => PMF.coin q) y).toReal else 0) =
      ((PMF.pi fun _ : ι => PMF.coin q2) z).toReal := by
  intro q2
  let e : (ι → Bool × Bool) ≃ (ι → Bool) × (ι → Bool) :=
    { toFun := fun f => (fun i => (f i).1, fun i => (f i).2)
      invFun := fun p i => (p.1 i, p.2 i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [PMF.pi_apply, ENNReal.toReal_prod]
  simp_rw [pi_xor_fiber_prod]
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e]
  change (∑ f : ι → Bool × Bool, ∏ i, if xor (f i).1 (f i).2 = z i then
    (PMF.coin q (f i).1).toReal * (PMF.coin q (f i).2).toReal else 0) = _
  rw [(Fintype.prod_sum fun i (ab : Bool × Bool) =>
    if xor ab.1 ab.2 = z i then (PMF.coin q ab.1).toReal * (PMF.coin q ab.2).toReal else 0).symm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  exact xor_coin_distrib q (z i)

private lemma sum_pi_xor_pushforward {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (F : (ι → Bool) → ℝ) :
    let q2 : unitInterval := ⟨2 * (q : ℝ) * (1 - (q : ℝ)), by
      have h0 := q.property.1; have h1 := q.property.2; constructor <;> nlinarith⟩
    ∑ x : ι → Bool, ∑ y : ι → Bool,
        ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
          ((PMF.pi fun _ : ι => PMF.coin q) y).toReal * F (fun i => xor (x i) (y i)) =
      ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q2) z).toReal * F z := by
  intro q2
  calc ∑ x : ι → Bool, ∑ y : ι → Bool,
          ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
            ((PMF.pi fun _ : ι => PMF.coin q) y).toReal * F (fun i => xor (x i) (y i))
      = ∑ x : ι → Bool, ∑ y : ι → Bool, ∑ z : ι → Bool,
          (if (fun i => xor (x i) (y i)) = z then
            ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
              ((PMF.pi fun _ : ι => PMF.coin q) y).toReal else 0) * F z :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
          simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    _ = ∑ x : ι → Bool, ∑ z : ι → Bool, ∑ y : ι → Bool,
          (if (fun i => xor (x i) (y i)) = z then
            ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
              ((PMF.pi fun _ : ι => PMF.coin q) y).toReal else 0) * F z :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ z : ι → Bool, (∑ x : ι → Bool, ∑ y : ι → Bool,
          if (fun i => xor (x i) (y i)) = z then
            ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
              ((PMF.pi fun _ : ι => PMF.coin q) y).toReal else 0) * F z := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun z _ => by simp_rw [Finset.sum_mul]
    _ = ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q2) z).toReal * F z :=
        Finset.sum_congr rfl fun z _ => by rw [pi_xor_fiber_mass q z]

private lemma paired_bernoulli_sign_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (c : ι → ℝ) (r : ι → Bool) :
    let π := PMF.pi fun _ : ι => PMF.coin q
    ∑ x : ι → Bool, ∑ y : ι → Bool,
        (π x).toReal * (π y).toReal * |∑ i, c i * (bitVal ℝ (x i) - bitVal ℝ (y i))| =
      ∑ x : ι → Bool, ∑ y : ι → Bool, (π x).toReal * (π y).toReal *
        |∑ i, (c i * (bitVal ℝ (x i) - bitVal ℝ (y i))) * signVal (r i)| := by
  intro π
  let sw : (ι → Bool) × (ι → Bool) → (ι → Bool) × (ι → Bool) := fun p =>
    (fun i => if r i then p.2 i else p.1 i, fun i => if r i then p.1 i else p.2 i)
  have hinv : Function.Involutive sw := fun ⟨x, y⟩ => by
    ext i <;> by_cases hr : r i <;> simp only [sw, hr, ↓reduceIte, Bool.false_eq_true]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Equiv.sum_comp hinv.toPerm]
  refine Finset.sum_congr rfl fun ⟨x, y⟩ _ => ?_
  have hprob : (π (sw (x, y)).1).toReal * (π (sw (x, y)).2).toReal =
      (π x).toReal * (π y).toReal := by
    simp only [π, PMF.pi_apply, ENNReal.toReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases hr : r i <;> simp only [sw, hr, ↓reduceIte, Bool.false_eq_true, mul_comm]
  have hsum_eq : ∑ i, c i * (bitVal ℝ ((sw (x, y)).1 i) - bitVal ℝ ((sw (x, y)).2 i)) =
      ∑ i, (c i * (bitVal ℝ (x i) - bitVal ℝ (y i))) * signVal (r i) :=
    Finset.sum_congr rfl fun i _ => by
      cases hr : r i
      · simp only [sw, hr, Bool.false_eq_true, ↓reduceIte, signVal_false, mul_one]
      · simp only [sw, hr, ↓reduceIte, signVal_true, mul_neg, mul_one]; ring
  change (π (sw (x, y)).1).toReal * (π (sw (x, y)).2).toReal *
      |∑ i, c i * (bitVal ℝ ((sw (x, y)).1 i) - bitVal ℝ ((sw (x, y)).2 i))| = _
  rw [hprob, hsum_eq]

private lemma paired_bernoulli_triangle {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (c : ι → ℝ) :
    let π := PMF.pi fun _ : ι => PMF.coin q
    ∑ x : ι → Bool, ∑ y : ι → Bool,
        (π x).toReal * (π y).toReal * |∑ i, c i * (bitVal ℝ (x i) - bitVal ℝ (y i))| ≤
      2 * ∑ x : ι → Bool, (π x).toReal * |∑ i, c i * bitVal ℝ (x i)| := by
  intro π
  have hpt (x y : ι → Bool) : |∑ i, c i * (bitVal ℝ (x i) - bitVal ℝ (y i))| ≤
      |∑ i, c i * bitVal ℝ (x i)| + |∑ i, c i * bitVal ℝ (y i)| := by
    rw [show ∑ i, c i * (bitVal ℝ (x i) - bitVal ℝ (y i)) =
      (∑ i, c i * bitVal ℝ (x i)) - ∑ i, c i * bitVal ℝ (y i) by
      simp_rw [mul_sub, Finset.sum_sub_distrib]]
    exact abs_sub _ _
  calc ∑ x, ∑ y, (π x).toReal * (π y).toReal * |∑ i, c i * (bitVal ℝ (x i) - bitVal ℝ (y i))|
      ≤ ∑ x, ∑ y, (π x).toReal * (π y).toReal *
          (|∑ i, c i * bitVal ℝ (x i)| + |∑ i, c i * bitVal ℝ (y i)|) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (hpt x y)
            (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    _ = 2 * ∑ x, (π x).toReal * |∑ i, c i * bitVal ℝ (x i)| := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        have h1 : ∑ x, ∑ y, (π x).toReal * (π y).toReal * |∑ i, c i * bitVal ℝ (x i)| =
            ∑ x, (π x).toReal * |∑ i, c i * bitVal ℝ (x i)| := Finset.sum_congr rfl fun x _ => by
          have hrw (y : ι → Bool) : (π x).toReal * (π y).toReal * |∑ i, c i * bitVal ℝ (x i)| =
              (π y).toReal * ((π x).toReal * |∑ i, c i * bitVal ℝ (x i)|) := by ring
          simp_rw [hrw, ← Finset.sum_mul, sum_toReal, one_mul]
        have h2 : ∑ x, ∑ y, (π x).toReal * (π y).toReal * |∑ i, c i * bitVal ℝ (y i)| =
            ∑ y, (π y).toReal * |∑ i, c i * bitVal ℝ (y i)| := by
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sum_toReal, one_mul]
        rw [h1, h2]; ring

private lemma paired_bernoulli_khintchine {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (c : ι → ℝ) :
    let π := PMF.pi fun _ : ι => PMF.coin q
    (1 / Real.sqrt 2) *
        ∑ x : ι → Bool, ∑ y : ι → Bool, (π x).toReal * (π y).toReal *
          Real.sqrt (∑ i, (c i) ^ 2 * bitVal ℝ (xor (x i) (y i))) ≤
      ∑ x : ι → Bool, ∑ y : ι → Bool,
        (π x).toReal * (π y).toReal * |∑ i, c i * (bitVal ℝ (x i) - bitVal ℝ (y i))| := by
  intro π
  have havg : ∑ x, ∑ y, (π x).toReal * (π y).toReal *
        |∑ i, c i * (bitVal ℝ (x i) - bitVal ℝ (y i))| =
      ∑ x, ∑ y, (π x).toReal * (π y).toReal *
        (∑ r : ι → Bool, ((PMF.uniformOfFintype (ι → Bool)) r).toReal *
          |∑ i, (c i * (bitVal ℝ (x i) - bitVal ℝ (y i))) * signVal (r i)|) := by
    have hcongr : ∑ r : ι → Bool, ((PMF.uniformOfFintype (ι → Bool)) r).toReal *
        (∑ x, ∑ y, (π x).toReal * (π y).toReal *
          |∑ i, (c i * (bitVal ℝ (x i) - bitVal ℝ (y i))) * signVal (r i)|) =
        ∑ r : ι → Bool, ((PMF.uniformOfFintype (ι → Bool)) r).toReal *
          (∑ x, ∑ y, (π x).toReal * (π y).toReal *
            |∑ i, c i * (bitVal ℝ (x i) - bitVal ℝ (y i))|) :=
      Finset.sum_congr rfl fun r _ => by rw [← paired_bernoulli_sign_inv q c r]
    calc ∑ x, ∑ y, (π x).toReal * (π y).toReal * |∑ i, c i * (bitVal ℝ (x i) - bitVal ℝ (y i))|
        = ∑ r : ι → Bool, ((PMF.uniformOfFintype (ι → Bool)) r).toReal *
            (∑ x, ∑ y, (π x).toReal * (π y).toReal *
              |∑ i, (c i * (bitVal ℝ (x i) - bitVal ℝ (y i))) * signVal (r i)|) := by
          rw [hcongr, ← Finset.sum_mul, sum_toReal, one_mul]
      _ = _ := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun r _ => by ring
  rw [havg, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have hsq_eq : ∑ i, (c i * (bitVal ℝ (x i) - bitVal ℝ (y i))) ^ 2 =
      ∑ i, (c i) ^ 2 * bitVal ℝ (xor (x i) (y i)) :=
    Finset.sum_congr rfl fun i _ => by
      cases x i <;> cases y i <;> simp only [bitVal_true, bitVal_false, Bool.xor_true,
        Bool.xor_false, Bool.not_true, Bool.not_false, sub_self, mul_zero,
        zero_pow (by norm_num : 2 ≠ 0), sub_zero, zero_sub, mul_one, neg_sq, mul_neg]
  have hk_sq := sum_sq_le_two_mul_expect_abs_sum_mul_signVal_sq
    (fun i => c i * (bitVal ℝ (x i) - bitVal ℝ (y i)))
  rw [hsq_eq, ← sum_uniformOfFintype_toReal_mul] at hk_sq
  set L := ∑ r : ι → Bool, ((PMF.uniformOfFintype (ι → Bool)) r).toReal *
    |∑ i, c i * (bitVal ℝ (x i) - bitVal ℝ (y i)) * signVal (r i)|
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)
  have hk : (1 / Real.sqrt 2) * Real.sqrt (∑ i, (c i) ^ 2 * bitVal ℝ (xor (x i) (y i))) ≤ L := by
    have hsq := (Real.sqrt_le_sqrt hk_sq).trans_eq
      (by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hL])
    rw [one_div, inv_mul_eq_div, div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    linarith
  have hnn : 0 ≤ (π x).toReal * (π y).toReal :=
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  calc (1 / Real.sqrt 2) * ((π x).toReal * (π y).toReal *
        Real.sqrt (∑ i, (c i) ^ 2 * bitVal ℝ (xor (x i) (y i))))
      = (π x).toReal * (π y).toReal *
          ((1 / Real.sqrt 2) * Real.sqrt (∑ i, (c i) ^ 2 * bitVal ℝ (xor (x i) (y i)))) := by ring
    _ ≤ (π x).toReal * (π y).toReal * L := mul_le_mul_of_nonneg_left hk hnn

/-- **Symmetrization + Khintchine** for i.i.d. Bernoulli sums:
`E[|∑ c_i I_i|] ≥ (1 / (2 √2)) E_{B ~ Bern(2q(1-q))}[√(∑ c_i^2 B_i)]`. -/
lemma symmetrize_bernoulli_khintchine {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (c : ι → ℝ) :
    let q2 : unitInterval := ⟨2 * (q : ℝ) * (1 - (q : ℝ)), by
      have h0 := q.property.1; have h1 := q.property.2; constructor <;> nlinarith⟩
    (1 / (2 * Real.sqrt 2)) *
        ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q2) z).toReal *
          Real.sqrt (∑ i, (c i) ^ 2 * bitVal ℝ (z i)) ≤
      ∑ x : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
        |∑ i, c i * bitVal ℝ (x i)| := by
  intro q2
  have htri := paired_bernoulli_triangle q c
  have hkh := paired_bernoulli_khintchine q c
  dsimp only at htri hkh
  have hpush := sum_pi_xor_pushforward q (fun z => Real.sqrt (∑ i, (c i) ^ 2 * bitVal ℝ (z i)))
  dsimp only [q2] at hpush ⊢
  rw [← hpush]
  have h12 : (1 / (2 * Real.sqrt 2)) *
      ∑ x, ∑ y, ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
        ((PMF.pi fun _ : ι => PMF.coin q) y).toReal *
        Real.sqrt (∑ i, (c i) ^ 2 * bitVal ℝ (xor (x i) (y i))) =
      ((1 / Real.sqrt 2) *
        ∑ x, ∑ y, ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
          ((PMF.pi fun _ : ι => PMF.coin q) y).toReal *
          Real.sqrt (∑ i, (c i) ^ 2 * bitVal ℝ (xor (x i) (y i)))) / 2 := by ring
  linarith

end SymmetrizationAndKhintchine

section HeavyLightSqrt

private lemma sum_sq_cube_le_sum_sq_mul_fourth {α : Type*} [Fintype α] (p : PMF α)
    (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    (∑ a, (p a).toReal * f a ^ 2) ^ 3 ≤
      (∑ a, (p a).toReal * f a) ^ 2 * (∑ a, (p a).toReal * f a ^ 4) := by
  have hcs1 : (∑ a, (p a).toReal * f a ^ 2) ^ 2 ≤
      (∑ a, (p a).toReal * f a) * (∑ a, (p a).toReal * f a ^ 3) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun a => Real.sqrt ((p a).toReal * f a)) (fun a => Real.sqrt ((p a).toReal * f a ^ 3))
    have hl (a : α) : Real.sqrt ((p a).toReal * f a) * Real.sqrt ((p a).toReal * f a ^ 3) =
        (p a).toReal * f a ^ 2 := by
      have hp := ENNReal.toReal_nonneg (a := p a); have ha := hf a
      rw [← Real.sqrt_mul (by positivity),
        show (p a).toReal * f a * ((p a).toReal * f a ^ 3) = ((p a).toReal * f a ^ 2) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    simp_rw [hl, Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg (hf _)),
      Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (hf _) 3))] at h
    exact h
  have hcs2 : (∑ a, (p a).toReal * f a ^ 3) ^ 2 ≤
      (∑ a, (p a).toReal * f a ^ 2) * (∑ a, (p a).toReal * f a ^ 4) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun a => Real.sqrt ((p a).toReal * f a ^ 2)) (fun a => Real.sqrt ((p a).toReal * f a ^ 4))
    have hl (a : α) : Real.sqrt ((p a).toReal * f a ^ 2) * Real.sqrt ((p a).toReal * f a ^ 4) =
        (p a).toReal * f a ^ 3 := by
      have hp := ENNReal.toReal_nonneg (a := p a); have ha := hf a
      rw [← Real.sqrt_mul (by positivity),
        show (p a).toReal * f a ^ 2 * ((p a).toReal * f a ^ 4) =
          ((p a).toReal * f a ^ 3) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    simp_rw [hl, Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (hf _) 2)),
      Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (hf _) 4))] at h
    exact h
  set m1 := ∑ a, (p a).toReal * f a
  set m2 := ∑ a, (p a).toReal * f a ^ 2
  set m3 := ∑ a, (p a).toReal * f a ^ 3
  set m4 := ∑ a, (p a).toReal * f a ^ 4
  have hm2 : 0 ≤ m2 := Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hm4 : 0 ≤ m4 :=
    Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (hf a) 4)
  rcases hm2.eq_or_lt with h0 | hpos
  · rw [← h0, zero_pow (by norm_num)]; positivity
  · have h4 : m2 ^ 4 ≤ m1 ^ 2 * m2 * m4 := by
      calc m2 ^ 4 = (m2 ^ 2) ^ 2 := by ring
        _ ≤ (m1 * m3) ^ 2 := pow_le_pow_left₀ (by positivity) hcs1 2
        _ = m1 ^ 2 * m3 ^ 2 := by ring
        _ ≤ m1 ^ 2 * (m2 * m4) := mul_le_mul_of_nonneg_left hcs2 (sq_nonneg m1)
        _ = m1 ^ 2 * m2 * m4 := by ring
    exact le_of_mul_le_mul_right (by linarith : m2 ^ 3 * m2 ≤ m1 ^ 2 * m4 * m2) hpos

private lemma pi_coin_hit_prob_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (H : Finset ι) (hqH : (1 / 2 : ℝ) ≤ (q : ℝ) * H.card) :
    (1 / 3 : ℝ) ≤ ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
      (if ∃ i ∈ H, z i = true then (1 : ℝ) else 0) := by
  have hcompl : ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
      (if ∀ i ∈ H, z i = false then (1 : ℝ) else 0) = (1 - (q : ℝ)) ^ H.card := by
    simpa only [Finset.notMem_empty, false_imp_iff, implies_true, true_and, Finset.card_empty,
      pow_zero, one_mul] using sum_pi_cylinder q ∅ H (Finset.disjoint_empty_left H)
  have hpow : (1 - (q : ℝ)) ^ H.card ≤ 2 / 3 := by
    have h1 : (1 - (q : ℝ)) ^ H.card ≤ Real.exp (-(1 / 2 : ℝ)) := by
      calc (1 - (q : ℝ)) ^ H.card
          ≤ (Real.exp (-(q : ℝ))) ^ H.card :=
            pow_le_pow_left₀ (sub_nonneg.mpr q.property.2)
              (by linarith [Real.add_one_le_exp (-(q : ℝ))]) _
        _ = Real.exp (-((q : ℝ) * H.card)) := by rw [← Real.exp_natCast_mul]; congr 1; ring
        _ ≤ Real.exp (-(1 / 2 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    exact h1.trans h2
  have hpart (z : ι → Bool) :
      (if ∃ i ∈ H, z i = true then (1 : ℝ) else 0) +
        (if ∀ i ∈ H, z i = false then (1 : ℝ) else 0) = 1 := by
    by_cases h : ∃ i ∈ H, z i = true
    · obtain ⟨i, hi, hzi⟩ := h
      rw [ite_eq_left ⟨i, hi, hzi⟩, ite_eq_right fun hall => by simpa [hzi] using hall i hi]; ring
    · have hall : ∀ i ∈ H, z i = false := fun i hi => by
        cases hzi : z i with | false => rfl | true => exact absurd ⟨i, hi, hzi⟩ h
      rw [ite_eq_right h, ite_eq_left hall]; ring
  have htot : ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
        (if ∃ i ∈ H, z i = true then (1 : ℝ) else 0) +
      ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
        (if ∀ i ∈ H, z i = false then (1 : ℝ) else 0) = 1 := by
    rw [← Finset.sum_add_distrib]
    simp_rw [← mul_add, hpart, mul_one, sum_toReal]
  linarith

private lemma sq_le_sum_sq_mul_bitVal {ι : Type*} [Fintype ι] (d : ι → ℕ) (z : ι → Bool)
    {i : ι} (hi : z i = true) :
    (d i : ℝ) ^ 2 ≤ ∑ j, (d j : ℝ) ^ 2 * bitVal ℝ (z j) := by
  simpa only [bitVal_true, hi, mul_one] using
    Finset.single_le_sum (f := fun j => (d j : ℝ) ^ 2 * bitVal ℝ (z j))
      (fun j _ => mul_nonneg (sq_nonneg _) (by cases z j <;> simp)) (Finset.mem_univ i)

private lemma heavy_sqrt_lower_dense {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (d : ι → ℕ)
    (hqH : (1 / 2 : ℝ) ≤ (q : ℝ) *
      (Finset.univ.filter (fun i => Real.sqrt (∑ j, (q : ℝ) * (d j : ℝ)) < (d i : ℝ))).card) :
    (1 / 4 : ℝ) * min (∑ i, (q : ℝ) * (d i : ℝ)) (Real.sqrt (∑ i, (q : ℝ) * (d i : ℝ))) ≤
      ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
        Real.sqrt (∑ i, (d i : ℝ) ^ 2 * bitVal ℝ (z i)) := by
  set s := ∑ i, (q : ℝ) * (d i : ℝ)
  set H := Finset.univ.filter (fun i => Real.sqrt s < (d i : ℝ))
  have hprob_hit := pi_coin_hit_prob_ge q H hqH
  have hpt (z : ι → Bool) :
      Real.sqrt s * (if ∃ i ∈ H, z i = true then (1 : ℝ) else 0) ≤
        Real.sqrt (∑ i, (d i : ℝ) ^ 2 * bitVal ℝ (z i)) := by
    by_cases h : ∃ i ∈ H, z i = true
    · rw [ite_eq_left h, mul_one]; obtain ⟨i, hiH, hzi⟩ := h
      calc Real.sqrt s ≤ (d i : ℝ) := (Finset.mem_filter.mp hiH).2.le
        _ = Real.sqrt ((d i : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
        _ ≤ Real.sqrt (∑ j, (d j : ℝ) ^ 2 * bitVal ℝ (z j)) :=
            Real.sqrt_le_sqrt (sq_le_sum_sq_mul_bitVal d z hzi)
    · rw [ite_eq_right h, mul_zero]; exact Real.sqrt_nonneg _
  have hlb : (1 / 3 : ℝ) * Real.sqrt s ≤
      ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
        Real.sqrt (∑ i, (d i : ℝ) ^ 2 * bitVal ℝ (z i)) := by
    calc (1 / 3 : ℝ) * Real.sqrt s
        ≤ (∑ z, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
            (if ∃ i ∈ H, z i = true then (1 : ℝ) else 0)) * Real.sqrt s :=
          mul_le_mul_of_nonneg_right hprob_hit (Real.sqrt_nonneg s)
      _ = ∑ z, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
            (Real.sqrt s * (if ∃ i ∈ H, z i = true then (1 : ℝ) else 0)) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun z _ => by ring
      _ ≤ _ := Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpt z) ENNReal.toReal_nonneg
  have hmin : min s (Real.sqrt s) ≤ Real.sqrt s := min_le_right _ _
  linarith [Real.sqrt_nonneg s]

private lemma heavy_sparse_pointwise {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℕ) (H : Finset ι) (z : ι → Bool) :
    ∑ i ∈ H, (d i : ℝ) * (if z i = true ∧ ∀ j ∈ H.erase i, z j = false then (1 : ℝ) else 0) ≤
      Real.sqrt (∑ j, (d j : ℝ) ^ 2 * bitVal ℝ (z j)) := by
  by_cases hex : ∃ i ∈ H, z i = true ∧ ∀ j ∈ H.erase i, z j = false
  · obtain ⟨i₀, hi₀H, hzi₀, hrest⟩ := hex
    rw [Finset.sum_eq_single i₀]
    · rw [ite_eq_left ⟨hzi₀, hrest⟩, mul_one]
      calc (d i₀ : ℝ) = Real.sqrt ((d i₀ : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
        _ ≤ Real.sqrt (∑ j, (d j : ℝ) ^ 2 * bitVal ℝ (z j)) :=
            Real.sqrt_le_sqrt (sq_le_sum_sq_mul_bitVal d z hzi₀)
    · intro j hjH hji₀
      have hzj : z j = false := hrest j (Finset.mem_erase.mpr ⟨hji₀, hjH⟩)
      simp only [hzj, Bool.false_eq_true, false_and, ↓reduceIte, mul_zero]
    · intro hni; exact absurd hi₀H hni
  · push Not at hex
    have hzero : ∑ i ∈ H, (d i : ℝ) *
        (if z i = true ∧ ∀ j ∈ H.erase i, z j = false then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun i hiH => by
        rw [ite_eq_right fun ⟨h1, h2⟩ => (hex i hiH h1).elim fun j hj => hj.2 (h2 j hj.1),
          mul_zero]
    rw [hzero]; exact Real.sqrt_nonneg _

private lemma heavy_sqrt_lower_sparse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (d : ι → ℕ)
    (hH_half : (∑ i, (q : ℝ) * (d i : ℝ)) / 2 ≤
      ∑ i ∈ Finset.univ.filter (fun i => Real.sqrt (∑ j, (q : ℝ) * (d j : ℝ)) < (d i : ℝ)),
        (q : ℝ) * (d i : ℝ))
    (hqH : (q : ℝ) *
      (Finset.univ.filter (fun i => Real.sqrt (∑ j, (q : ℝ) * (d j : ℝ)) < (d i : ℝ))).card <
      1 / 2) :
    (1 / 4 : ℝ) * min (∑ i, (q : ℝ) * (d i : ℝ)) (Real.sqrt (∑ i, (q : ℝ) * (d i : ℝ))) ≤
      ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
        Real.sqrt (∑ i, (d i : ℝ) ^ 2 * bitVal ℝ (z i)) := by
  set s := ∑ i, (q : ℝ) * (d i : ℝ)
  set H := Finset.univ.filter (fun i => Real.sqrt s < (d i : ℝ))
  have hber : (1 / 2 : ℝ) ≤ (1 - (q : ℝ)) ^ (H.card - 1) := by
    have h1 := one_add_mul_le_pow (a := -(q : ℝ)) (by linarith [q.property.2]) (H.card - 1)
    rw [← sub_eq_add_neg] at h1
    have hsub : H.card - 1 ≤ H.card := Nat.sub_le H.card 1
    cast_nlinarith [q.property.1]
  have hcyl (i : ι) (hiH : i ∈ H) :
      ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
          (if z i = true ∧ ∀ j ∈ H.erase i, z j = false then (1 : ℝ) else 0) =
        (q : ℝ) * (1 - (q : ℝ)) ^ (H.card - 1) := by
    have hdisj : Disjoint ({i} : Finset ι) (H.erase i) := by simp
    simpa only [Finset.mem_singleton, forall_eq, Finset.card_singleton, pow_one,
      Finset.card_erase_of_mem hiH] using sum_pi_cylinder q {i} (H.erase i) hdisj
  have hlb : (1 / 4 : ℝ) * s ≤
      ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
        Real.sqrt (∑ j, (d j : ℝ) ^ 2 * bitVal ℝ (z j)) := by
    calc (1 / 4 : ℝ) * s
        ≤ (1 / 2 : ℝ) * ∑ i ∈ H, (q : ℝ) * (d i : ℝ) := by linarith
      _ ≤ (1 - (q : ℝ)) ^ (H.card - 1) * ∑ i ∈ H, (q : ℝ) * (d i : ℝ) :=
          mul_le_mul_of_nonneg_right hber
            (Finset.sum_nonneg fun _ _ => mul_nonneg q.property.1 (Nat.cast_nonneg _))
      _ = ∑ i ∈ H, (d i : ℝ) * ((q : ℝ) * (1 - (q : ℝ)) ^ (H.card - 1)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i ∈ H, (d i : ℝ) * ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
            (if z i = true ∧ ∀ j ∈ H.erase i, z j = false then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun i hi => by rw [hcyl i hi]
      _ = ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
            ∑ i ∈ H, (d i : ℝ) *
              (if z i = true ∧ ∀ j ∈ H.erase i, z j = false then (1 : ℝ) else 0) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun i _ => by ring
      _ ≤ _ := Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_left (heavy_sparse_pointwise d H z) ENNReal.toReal_nonneg
  have hmin : min s (Real.sqrt s) ≤ s := min_le_left _ _
  linarith

private lemma light_mean_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (d : ι → ℕ) (L : Finset ι) :
    ∑ i ∈ L, (q : ℝ) * (d i : ℝ) ≤
      ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
        (∑ i, (if i ∈ L then (d i : ℝ) ^ 2 else 0) * bitVal ℝ (z i)) := by
  let w : ι → ℝ := fun i => if i ∈ L then (d i : ℝ) ^ 2 else 0
  rw [sum_pi_coin_bitVal_mean q w, Finset.mul_sum]
  have h1 : ∑ i ∈ L, (q : ℝ) * (d i : ℝ) ≤ ∑ i ∈ L, (q : ℝ) * (d i : ℝ) ^ 2 :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (by simpa [sq] using (Nat.cast_le (α := ℝ)).mpr (Nat.le_mul_self (d i))) q.property.1
  have h2 : ∑ i ∈ L, (q : ℝ) * (d i : ℝ) ^ 2 = ∑ i, (q : ℝ) * w i := by
    have : ∀ i, (q : ℝ) * w i = if i ∈ L then (q : ℝ) * (d i : ℝ) ^ 2 else 0 := fun i => by
      dsimp [w]; split_ifs <;> ring
    simp_rw [this, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  linarith

private lemma light_second_moment_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (d : ι → ℕ)
    (hs_pos : 0 < ∑ i, (q : ℝ) * (d i : ℝ))
    (hL_half : (∑ i, (q : ℝ) * (d i : ℝ)) / 2 ≤
      ∑ i ∈ Finset.univ.filter (fun i => (d i : ℝ) ≤ Real.sqrt (∑ j, (q : ℝ) * (d j : ℝ))),
        (q : ℝ) * (d i : ℝ)) :
    let s := ∑ i, (q : ℝ) * (d i : ℝ)
    let L := Finset.univ.filter (fun i => (d i : ℝ) ≤ Real.sqrt s)
    let W : (ι → Bool) → ℝ := fun z => ∑ i, (if i ∈ L then (d i : ℝ) ^ 2 else 0) * bitVal ℝ (z i)
    let μ := PMF.pi fun _ : ι => PMF.coin q
    s / 2 ≤ (∑ z, (μ z).toReal * W z) ∧
      ∑ z, (μ z).toReal * (W z) ^ 2 ≤ 3 * (∑ z, (μ z).toReal * W z) ^ 2 := by
  intro s L W μ
  let w : ι → ℝ := fun i => if i ∈ L then (d i : ℝ) ^ 2 else 0
  have hE_eq : ∑ z, (μ z).toReal * W z = (q : ℝ) * ∑ i, w i := sum_pi_coin_bitVal_mean q w
  have hE_ge : s / 2 ≤ ∑ z, (μ z).toReal * W z := hL_half.trans (light_mean_ge q d L)
  refine ⟨hE_ge, ?_⟩
  set E := ∑ z, (μ z).toReal * W z
  have hE_pos : 0 < E := by linarith
  have hVar : ∑ z, (μ z).toReal * (W z - E) ^ 2 = (q : ℝ) * (1 - (q : ℝ)) * ∑ i, (w i) ^ 2 := by
    have hdiff (z : ι → Bool) : W z - E = ∑ i, w i * (bitVal ℝ (z i) - (q : ℝ)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hE_eq]; dsimp [E, W]; ring
    simp_rw [hdiff]; exact sum_pi_coin_bitVal_var q w
  have hw2 (i : ι) : (w i) ^ 2 ≤ s * w i := by
    dsimp [w]
    by_cases hi : i ∈ L
    · simp only [hi, ↓reduceIte]
      have hdi2 : (d i : ℝ) ^ 2 ≤ s :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (Finset.mem_filter.mp hi).2 2).trans_eq
          (Real.sq_sqrt hs_pos.le)
      nlinarith [sq_nonneg (d i : ℝ)]
    · simp only [hi, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, le_refl]
  have hsum_w2 : (q : ℝ) * ∑ i, (w i) ^ 2 ≤ s * E := by
    rw [hE_eq]
    calc (q : ℝ) * ∑ i, (w i) ^ 2 ≤ (q : ℝ) * ∑ i, s * w i :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hw2 i) q.property.1
      _ = s * ((q : ℝ) * ∑ i, w i) := by rw [← Finset.mul_sum]; ring
  have hVar_le : ∑ z, (μ z).toReal * (W z - E) ^ 2 ≤ 2 * E ^ 2 := by
    rw [hVar]
    have hnn : 0 ≤ (q : ℝ) * ∑ i, (w i) ^ 2 :=
      mul_nonneg q.property.1 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    calc (q : ℝ) * (1 - (q : ℝ)) * ∑ i, (w i) ^ 2
        = (1 - (q : ℝ)) * ((q : ℝ) * ∑ i, (w i) ^ 2) := by ring
      _ ≤ 1 * ((q : ℝ) * ∑ i, (w i) ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith [q.property.1]) hnn
      _ ≤ s * E := by linarith
      _ ≤ (2 * E) * E := mul_le_mul_of_nonneg_right (by linarith) hE_pos.le
      _ = 2 * E ^ 2 := by ring
  have hexp : ∑ z, (μ z).toReal * (W z - E) ^ 2 = (∑ z, (μ z).toReal * (W z) ^ 2) - E ^ 2 := by
    have hpt (z : ι → Bool) : (μ z).toReal * (W z - E) ^ 2 =
        (μ z).toReal * (W z) ^ 2 - 2 * E * ((μ z).toReal * W z) + (μ z).toReal * E ^ 2 := by
      ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, sum_toReal, one_mul]
    change _ - 2 * E * E + E ^ 2 = _; ring
  linarith

private lemma light_sqrt_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (d : ι → ℕ)
    (hs_pos : 0 < ∑ i, (q : ℝ) * (d i : ℝ))
    (hL_half : (∑ i, (q : ℝ) * (d i : ℝ)) / 2 ≤
      ∑ i ∈ Finset.univ.filter (fun i => (d i : ℝ) ≤ Real.sqrt (∑ j, (q : ℝ) * (d j : ℝ))),
        (q : ℝ) * (d i : ℝ)) :
    (1 / 4 : ℝ) * min (∑ i, (q : ℝ) * (d i : ℝ)) (Real.sqrt (∑ i, (q : ℝ) * (d i : ℝ))) ≤
      ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
        Real.sqrt (∑ i, (d i : ℝ) ^ 2 * bitVal ℝ (z i)) := by
  set s := ∑ i, (q : ℝ) * (d i : ℝ)
  set L := Finset.univ.filter (fun i => (d i : ℝ) ≤ Real.sqrt s)
  set μ := PMF.pi fun _ : ι => PMF.coin q
  let W : (ι → Bool) → ℝ := fun z => ∑ i, (if i ∈ L then (d i : ℝ) ^ 2 else 0) * bitVal ℝ (z i)
  have hW_nn (z : ι → Bool) : 0 ≤ W z := Finset.sum_nonneg fun i _ =>
    mul_nonneg (by split_ifs <;> positivity) (by cases z i <;> simp)
  obtain ⟨hE_ge, hE2_le⟩ := light_second_moment_le q d hs_pos hL_half
  set E := ∑ z, (μ z).toReal * W z
  have hE_pos : 0 < E := by linarith
  have hcs := sum_sq_cube_le_sum_sq_mul_fourth μ (fun z => Real.sqrt (W z))
    (fun z => Real.sqrt_nonneg _)
  have h4eq (z : ι → Bool) : Real.sqrt (W z) ^ 4 = (W z) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (hW_nn z)]
  simp_rw [Real.sq_sqrt (hW_nn _), h4eq] at hcs
  set A := ∑ z, (μ z).toReal * Real.sqrt (W z)
  have hA_nn : 0 ≤ A :=
    Finset.sum_nonneg fun z _ => mul_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _)
  have hA2 : E ≤ 3 * A ^ 2 := by
    have hcomb : E ^ 3 ≤ A ^ 2 * (3 * E ^ 2) :=
      hcs.trans (mul_le_mul_of_nonneg_left hE2_le (sq_nonneg A))
    have hE2_pos : 0 < E ^ 2 := sq_pos_of_pos hE_pos
    nlinarith
  have hA_ge : (1 / 4 : ℝ) * Real.sqrt s ≤ A := by
    have h1 := Real.sqrt_le_sqrt (show ((1 / 4 : ℝ) * Real.sqrt s) ^ 2 ≤ A ^ 2 by
      rw [mul_pow, Real.sq_sqrt hs_pos.le]; linarith)
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq hA_nn] at h1
  have hmono : A ≤ ∑ z, (μ z).toReal * Real.sqrt (∑ i, (d i : ℝ) ^ 2 * bitVal ℝ (z i)) := by
    refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)) ENNReal.toReal_nonneg
    split_ifs
    · exact le_rfl
    · simp only [zero_mul]; exact mul_nonneg (sq_nonneg _) (by cases z i <;> simp)
  have hmin : min s (Real.sqrt s) ≤ Real.sqrt s := min_le_right _ _
  linarith [Real.sqrt_nonneg s]

/-- **Heavy/light square-root lower bound** for integer-weighted i.i.d. Bernoulli sums:
`E[√(∑ d_i^2 B_i)] ≥ (1 / 4) * min s (√s)` where `s = ∑ q * d_i`. -/
lemma heavy_light_sqrt_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (d : ι → ℕ) :
    (1 / 4 : ℝ) * min (∑ i, (q : ℝ) * (d i : ℝ)) (Real.sqrt (∑ i, (q : ℝ) * (d i : ℝ))) ≤
      ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
        Real.sqrt (∑ i, (d i : ℝ) ^ 2 * bitVal ℝ (z i)) := by
  set s := ∑ i, (q : ℝ) * (d i : ℝ)
  have hs_nn : 0 ≤ s := Finset.sum_nonneg fun i _ => mul_nonneg q.property.1 (Nat.cast_nonneg _)
  rcases hs_nn.eq_or_lt with h0 | hs_pos
  · rw [← h0, Real.sqrt_zero, min_self, mul_zero]
    exact Finset.sum_nonneg fun z _ => mul_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _)
  · have hsplit :
        (∑ i ∈ Finset.univ.filter (fun i => Real.sqrt s < (d i : ℝ)), (q : ℝ) * (d i : ℝ)) +
        (∑ i ∈ Finset.univ.filter (fun i => (d i : ℝ) ≤ Real.sqrt s), (q : ℝ) * (d i : ℝ)) = s := by
      have hnot : Finset.univ.filter (fun i => (d i : ℝ) ≤ Real.sqrt s) =
          Finset.univ.filter (fun i => ¬(Real.sqrt s < (d i : ℝ))) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      rw [hnot, Finset.sum_filter_add_sum_filter_not]
    by_cases hH : s / 2 ≤
        ∑ i ∈ Finset.univ.filter (fun i => Real.sqrt s < (d i : ℝ)), (q : ℝ) * (d i : ℝ)
    · by_cases hqH : (1 / 2 : ℝ) ≤ (q : ℝ) *
          (Finset.univ.filter (fun i => Real.sqrt s < (d i : ℝ))).card
      · exact heavy_sqrt_lower_dense q d hqH
      · exact heavy_sqrt_lower_sparse q d hH (not_le.mp hqH)
    · exact light_sqrt_lower q d hs_pos (by linarith)

end HeavyLightSqrt

section BinomialRatio

private theorem choose_div_choose_le_exp_small {M D t : ℕ} (ht : 1 ≤ t)
    (hsmall : 4 * (D + t) ≤ 3 * M) :
    (Nat.choose M t : ℝ) / (Nat.choose (M - D) t : ℝ) ≤
      Real.exp (4 * (D : ℝ) * t / M) := by
  have hMpos : (0 : ℝ) < M := by cast_linarith
  have htfac_pos : (0 : ℝ) < Nat.factorial t := by exact_mod_cast Nat.factorial_pos t
  have hdesc (n : ℕ) (hn : t ≤ n) :
      (Nat.factorial t : ℝ) * Nat.choose n t = ∏ i ∈ Finset.range t, ((n : ℝ) - i) := by
    rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    exact Finset.prod_congr rfl fun i hi => Nat.cast_sub (by have := Finset.mem_range.mp hi; omega)
  have hratio : (Nat.choose M t : ℝ) / (Nat.choose (M - D) t : ℝ) =
      ∏ i ∈ Finset.range t, ((M - i : ℝ) / (M - D - i : ℝ)) := by
    have h2 : (Nat.factorial t : ℝ) * Nat.choose (M - D) t =
        ∏ i ∈ Finset.range t, (M - D - i : ℝ) := by
      rw [hdesc (M - D) (by omega), Nat.cast_sub (by omega : D ≤ M)]
    rw [Finset.prod_div_distrib, ← hdesc M (by omega), ← h2]
    exact (mul_div_mul_left _ _ htfac_pos.ne').symm
  rw [hratio]
  have hterm (i : ℕ) (hi : i ∈ Finset.range t) :
      (M - i : ℝ) / (M - D - i : ℝ) ≤ Real.exp (4 * (D : ℝ) / M) := by
    have hi' : i < t := Finset.mem_range.mp hi
    have hden_ge : (M : ℝ) / 4 ≤ (M : ℝ) - D - i := by cast_linarith
    have hden_pos : 0 < (M : ℝ) - D - i := by linarith
    have hsplit : (M - i : ℝ) / (M - D - i : ℝ) = 1 + (D : ℝ) / (M - D - i : ℝ) := by
      field_simp [hden_pos.ne']; ring
    rw [hsplit]
    have hfrac : (D : ℝ) / (M - D - i : ℝ) ≤ 4 * (D : ℝ) / M := by
      calc (D : ℝ) / (M - D - i : ℝ) ≤ (D : ℝ) / ((M : ℝ) / 4) := by gcongr
        _ = 4 * (D : ℝ) / M := by ring
    linarith [Real.add_one_le_exp (4 * (D : ℝ) / M)]
  calc ∏ i ∈ Finset.range t, ((M - i : ℝ) / (M - D - i : ℝ))
      ≤ ∏ _i ∈ Finset.range t, Real.exp (4 * (D : ℝ) / M) :=
        Finset.prod_le_prod₀ (fun i hi => by
          have hi' := Finset.mem_range.mp hi
          exact div_nonneg (by cast_linarith) (by cast_linarith)) hterm
    _ = Real.exp (4 * (D : ℝ) * t / M) := by
        rw [Finset.prod_const, Finset.card_range, ← Real.exp_natCast_mul]; congr 1; ring

/-- Ratio of binomial coefficients bounded exponentially under `2 * D ≤ M` and `2 * t ≤ M`. -/
lemma choose_div_choose_le_exp {M D t : ℕ} (ht : 1 ≤ t) (hDM : 2 * D ≤ M) (htM : 2 * t ≤ M) :
    (Nat.choose M t : ℝ) / (Nat.choose (M - D) t : ℝ) ≤
      Real.exp (16 * (D : ℝ) * t / M) := by
  have hMposR : (0 : ℝ) < M := by cast_linarith
  by_cases hsmall : 4 * (D + t) ≤ 3 * M
  · refine (choose_div_choose_le_exp_small ht hsmall).trans (Real.exp_le_exp.mpr ?_)
    have hnn : (0 : ℝ) ≤ (D : ℝ) * t / M := by positivity
    linarith [show 4 * (D : ℝ) * t / M = 4 * ((D : ℝ) * t / M) by ring,
      show 16 * (D : ℝ) * t / M = 16 * ((D : ℝ) * t / M) by ring]
  · have hden_ge1 : (1 : ℝ) ≤ Nat.choose (M - D) t := by
      exact_mod_cast Nat.choose_pos (by omega : t ≤ M - D)
    have hch_le : (Nat.choose M t : ℝ) ≤ (2 : ℝ) ^ M := by exact_mod_cast Nat.choose_le_two_pow M t
    calc (Nat.choose M t : ℝ) / (Nat.choose (M - D) t : ℝ)
        ≤ (Nat.choose M t : ℝ) / 1 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_ge1
      _ ≤ (2 : ℝ) ^ M := (div_one _).trans_le hch_le
      _ ≤ (Real.exp 1) ^ M :=
          pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) M
      _ = Real.exp M := by rw [← Real.exp_natCast_mul, mul_one]
      _ ≤ Real.exp (16 * (D : ℝ) * t / M) :=
          Real.exp_le_exp.mpr ((le_div_iff₀ hMposR).mpr (by cast_nlinarith))

end BinomialRatio

end Cslib.Probability.RTBounds
