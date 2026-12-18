/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Totient

import CslibFrontier.Foundations.NumberTheory.Mertens
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.ZetaValues

/-!
# Elementary Prime-Factor Density Bounds for Composite Moduli

This module proves the two elementary analytic number theory estimates used in the analysis of
composite-modulus LWE normal form ([BrakerskiLangloisPeikertRegevStehle2013], Claim 2.13, p. 9):

* `prod_primeFactors_one_sub_sq_inv_ge`: for every `q : ℕ`,
  `6 / Real.pi ^ 2 ≤ ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹ ^ 2)`, via the Euler product for
  `ζ(2) = π² / 6`, and `three_fifths_lt_six_div_pi_sq` showing `(3 / 5 : ℝ) < 6 / Real.pi ^ 2`.
* `inv_four_log_log_le_totient_div`: for every `q ≥ 25`,
  `1 / (4 * Real.log (Real.log (q : ℝ))) ≤ (Nat.totient q : ℝ) / q`.

## References

* [BrakerskiLangloisPeikertRegevStehle2013], Claim 2.13 (p. 9).
-/

public section

noncomputable section

namespace Cslib.Crypto.LWE.CompositeNormalForm

open scoped BigOperators

section EulerProductBound

private def invSqHom : ℕ →*₀ ℝ where
  toFun n := ((n : ℝ)⁻¹) ^ 2
  map_zero' := by simp
  map_one' := by simp
  map_mul' m n := by push_cast; ring

private lemma invSqHom_apply (n : ℕ) : (invSqHom : ℕ →* ℝ) n = ((n : ℝ)⁻¹) ^ 2 := rfl

/-- For every `q : ℕ`, `∏ p ∈ q.primeFactors, (1 - p⁻²) ≥ 6 / π²` (the Euler product of
`ζ(2)⁻¹`, [BrakerskiLangloisPeikertRegevStehle2013], Claim 2.13, p. 9). -/
theorem prod_primeFactors_one_sub_sq_inv_ge (q : ℕ) :
    6 / Real.pi ^ 2 ≤ ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹ ^ 2) := by
  have hfactor_pos (p : ℕ) (hp : p ∈ q.primeFactors) : 0 < 1 - (p : ℝ)⁻¹ ^ 2 := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hinv : (p : ℝ)⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
    nlinarith [inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ p)]
  have hprod_pos : 0 < ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹ ^ 2) :=
    Finset.prod_pos hfactor_pos
  have hsub : q.primeFactors ⊆ (q + 1).primesBelow := fun p hp ↦ by
    have hq_pos : 0 < q := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hp
    exact Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hq_pos
      (Nat.dvd_of_mem_primeFactors hp)), Nat.prime_of_mem_primeFactors hp⟩
  have hinv_ge_one (p : ℕ) (hp : p ∈ (q + 1).primesBelow) :
      1 ≤ (1 - (p : ℝ)⁻¹ ^ 2)⁻¹ := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).two_le
    have hinv : (p : ℝ)⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have hlt : ((p : ℝ)⁻¹) ^ 2 < 1 := by nlinarith [inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ p)]
    exact (one_le_inv₀ (by linarith)).mpr (by linarith [sq_nonneg ((p : ℝ)⁻¹)])
  have hprod_le :
      (∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹ ^ 2))⁻¹ ≤
        ∏ p ∈ (q + 1).primesBelow, (1 - (p : ℝ)⁻¹ ^ 2)⁻¹ := by
    rw [← Finset.prod_inv_distrib, ← Finset.prod_sdiff hsub]
    have hrest : 1 ≤ ∏ p ∈ (q + 1).primesBelow \ q.primeFactors, (1 - (p : ℝ)⁻¹ ^ 2)⁻¹ :=
      Finset.prod_induction _ (fun x : ℝ ↦ (1 : ℝ) ≤ x)
        (fun a b ha hb ↦ by nlinarith) le_rfl
        (fun p hp ↦ hinv_ge_one p (Finset.mem_sdiff.mp hp).1)
    have hleft_nn : 0 ≤ ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹ ^ 2)⁻¹ :=
      Finset.prod_nonneg fun p hp ↦ inv_nonneg.mpr (hfactor_pos p hp).le
    calc
      ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹ ^ 2)⁻¹
          = 1 * ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹ ^ 2)⁻¹ := (one_mul _).symm
      _ ≤ (∏ p ∈ (q + 1).primesBelow \ q.primeFactors, (1 - (p : ℝ)⁻¹ ^ 2)⁻¹) *
            ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹ ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right hrest hleft_nn
  have htsum_le :
      ∏ p ∈ (q + 1).primesBelow, (1 - (p : ℝ)⁻¹ ^ 2)⁻¹ ≤ Real.pi ^ 2 / 6 := by
    have hnorm : ∀ {p : ℕ}, p.Prime → ‖(invSqHom : ℕ →* ℝ) p‖ < 1 := fun {p} hp ↦ by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have hinv : (p : ℝ)⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
      rw [invSqHom_apply, Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ p)]
    have heq := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
      hnorm (q + 1)).2.tsum_eq.symm
    have hsum_nn : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) := hasSum_zeta_two.summable
    have hlhs : ∏ p ∈ (q + 1).primesBelow, (1 - (p : ℝ)⁻¹ ^ 2)⁻¹ =
        ∏ p ∈ (q + 1).primesBelow, (1 - (invSqHom : ℕ →* ℝ) p)⁻¹ := by
      simp_rw [invSqHom_apply]
    rw [hlhs, heq]
    have hrhs : (∑' m : (q + 1).smoothNumbers, (invSqHom : ℕ →* ℝ) m) =
        ∑' m : (q + 1).smoothNumbers, (1 : ℝ) / (m : ℝ) ^ 2 := by
      refine tsum_congr fun m ↦ ?_
      simp [invSqHom_apply, inv_pow, one_div]
    rw [hrhs]
    calc
      ∑' m : (q + 1).smoothNumbers, (1 : ℝ) / (m : ℝ) ^ 2
          ≤ ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 :=
        (hsum_nn.subtype _).tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
          (fun _ _ ↦ by positivity) (fun _ ↦ le_rfl) hsum_nn
      _ = Real.pi ^ 2 / 6 := hasSum_zeta_two.tsum_eq
  have hpi_pos : (0 : ℝ) < 6 / Real.pi ^ 2 := by positivity
  rw [← inv_le_inv₀ hprod_pos hpi_pos]
  refine (hprod_le.trans htsum_le).trans_eq ?_
  field_simp

/-- Explicit rational comparison `3 / 5 < 6 / π²`. -/
theorem three_fifths_lt_six_div_pi_sq : (3 / 5 : ℝ) < 6 / Real.pi ^ 2 := by
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_sq : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_pos]
  rw [lt_div_iff₀ (sq_pos_of_pos Real.pi_pos)]
  linarith

end EulerProductBound

section TotientDensityBound

private lemma totient_real_eq_mul_prod_factors (q : ℕ) :
    (Nat.totient q : ℝ) = (q : ℝ) * ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) := by
  simpa using congrArg ((↑) : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors q)

private lemma exp_nat_eq_pow (n : ℕ) : Real.exp (n : ℝ) = Real.exp 1 ^ n := by
  have hn : (n : ℝ) = (n : ℕ) * (1 : ℝ) := by ring
  rw [hn, Real.exp_natCast_mul]

/-- For `q ≥ 25`, `0 < Real.log (Real.log q)`. -/
theorem log_log_pos_of_ge_25 {q : ℕ} (hq : 25 ≤ q) :
    0 < Real.log (Real.log (q : ℝ)) := by
  have hq_real : (25 : ℝ) ≤ q := by exact_mod_cast hq
  have hexp1 : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
  have hexp3 : Real.exp 3 < 25 := by
    calc Real.exp 3 = Real.exp 1 ^ 3 := exp_nat_eq_pow 3
      _ < 2.72 ^ 3 := by gcongr
      _ < 25 := by norm_num
  have hlog_gt_3 : (3 : ℝ) < Real.log (q : ℝ) :=
    (Real.lt_log_iff_exp_lt (by linarith)).mpr (hexp3.trans_le hq_real)
  exact Real.log_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])

private lemma log_log_ge_of_exp_le {q : ℕ} (hq : 0 < q) {m : ℝ}
    (hm_pos : 0 < m) (hm_le : Real.exp m ≤ (q : ℝ)) {r : ℕ}
    (hr : Real.exp (r : ℝ) ≤ m ^ 4) :
    (r : ℝ) / 4 ≤ Real.log (Real.log (q : ℝ)) := by
  have hm_log : m ≤ Real.log (q : ℝ) := (Real.le_log_iff_exp_le (by exact_mod_cast hq)).mpr hm_le
  have hpow : Real.exp (r : ℝ) ≤ Real.log (q : ℝ) ^ 4 :=
    hr.trans (pow_le_pow_left₀ hm_pos.le hm_log 4)
  have h4log : (r : ℝ) ≤ 4 * Real.log (Real.log (q : ℝ)) := by
    have hlogq : 0 < Real.log (q : ℝ) := hm_pos.trans_le hm_log
    have hlog4 := (Real.le_log_iff_exp_le (pow_pos hlogq 4)).mpr hpow
    rwa [Real.log_pow] at hlog4
  linarith

private lemma card_primeFactors_gt_le {n : ℕ} (hn : 0 < n) {y : ℝ} (hy : 1 < y) :
    ((n.primeFactors.filter fun p : ℕ ↦ ¬ ((p : ℝ) ≤ y)).card : ℝ) ≤ Real.log n / Real.log y := by
  classical
  set S₂ : Finset ℕ := n.primeFactors.filter fun p : ℕ ↦ ¬ ((p : ℝ) ≤ y)
  have hdvd : (∏ p ∈ S₂, p) ∣ n := by
    have hdvd_pf : (∏ p ∈ S₂, p) ∣ ∏ p ∈ n.primeFactors, p := by
      rw [← Finset.prod_sdiff (Finset.filter_subset (fun p : ℕ ↦ ¬ ((p : ℝ) ≤ y)) n.primeFactors)]
      exact dvd_mul_left _ _
    exact hdvd_pf.trans (Nat.prod_primeFactors_dvd n)
  have hprod_le : (∏ p ∈ S₂, (p : ℝ)) ≤ n := by
    rw [← Nat.cast_prod]
    exact Nat.cast_le.mpr (Nat.le_of_dvd hn hdvd)
  have hpow_le : y ^ S₂.card ≤ n := by
    calc
      y ^ S₂.card = ∏ _ ∈ S₂, y := by simp
      _ ≤ ∏ p ∈ S₂, (p : ℝ) := by
        gcongr with p hp
        exact (lt_of_not_ge (Finset.mem_filter.mp hp).2).le
      _ ≤ n := hprod_le
  have hlog_pow : (S₂.card : ℝ) * Real.log y ≤ Real.log (n : ℝ) := by real_log [hpow_le]
  exact (le_div_iff₀ (Real.log_pos hy)).mpr hlog_pow

private lemma prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := hf a (Finset.mem_insert_self a s)
    have hfg_a := hfg a (Finset.mem_insert_self a s)
    have hs_nn : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hfg_a (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))) hs_nn (ha0.trans hfg_a)

private lemma prod_gt_log_ge_eight_ninths {q : ℕ} (hq : 25 ≤ q)
    (h9 : 9 ≤ Real.log (Real.log (q : ℝ))) :
    (8 / 9 : ℝ) ≤ ∏ p ∈ q.primeFactors.filter fun p : ℕ ↦ ¬ ((p : ℝ) ≤ Real.log (q : ℝ)),
      (1 - (p : ℝ)⁻¹) := by
  classical
  have hq_pos : 0 < q := by omega
  set y : ℝ := Real.log (q : ℝ)
  set S₂ : Finset ℕ := q.primeFactors.filter fun p : ℕ ↦ ¬ ((p : ℝ) ≤ y)
  have hloglog : 0 < Real.log y := log_log_pos_of_ge_25 hq
  have hy_gt_one : 1 < y := (Real.log_pos_iff (by positivity)).mp hloglog
  have hcard := card_primeFactors_gt_le hq_pos hy_gt_one
  have hterm : (1 - y⁻¹) ^ S₂.card ≤ ∏ p ∈ S₂, (1 - (p : ℝ)⁻¹) := by
    calc
      (1 - y⁻¹) ^ S₂.card = ∏ _ ∈ S₂, (1 - y⁻¹) := by simp
      _ ≤ ∏ p ∈ S₂, (1 - (p : ℝ)⁻¹) := by
        refine prod_le_prod_real S₂ _ _
          (fun _ _ ↦ sub_nonneg.mpr (inv_le_one_of_one_le₀ hy_gt_one.le))
          fun p hp ↦ ?_
        have hpy : y < (p : ℝ) := lt_of_not_ge (Finset.mem_filter.mp hp).2
        have hy_pos : 0 < y := by linarith
        exact sub_le_sub_left (inv_anti₀ hy_pos hpy.le) 1
  have hy_inv_le : y⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hy_gt_one.le
  have hbern : 1 - (S₂.card : ℝ) * y⁻¹ ≤ (1 - y⁻¹) ^ S₂.card := by
    simpa [sub_eq_add_neg, mul_neg] using
      one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -y⁻¹) S₂.card
  have hsub : (S₂.card : ℝ) * y⁻¹ ≤ 1 / 9 := by
    calc
      (S₂.card : ℝ) * y⁻¹ ≤ (y / Real.log y) * y⁻¹ := by gcongr
      _ = (Real.log y)⁻¹ := by field_simp [show y ≠ 0 by linarith]
      _ ≤ 1 / 9 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by positivity) h9
  calc
    (8 / 9 : ℝ) ≤ 1 - (S₂.card : ℝ) * y⁻¹ := by linarith [hsub]
    _ ≤ (1 - y⁻¹) ^ S₂.card := hbern
    _ ≤ ∏ p ∈ S₂, (1 - (p : ℝ)⁻¹) := hterm

private lemma exp_neg_eleven_ninths_ge : (9 / 32 : ℝ) ≤ Real.exp (-11 / 9) := by
  have hexp1 : Real.exp 1 < 2.718281829 := Real.exp_one_lt_d9.trans (by norm_num)
  have hexp11 : Real.exp 11 < (32 / 9 : ℝ) ^ 9 := by
    calc Real.exp 11 = Real.exp 1 ^ 11 := by simp
      _ < 2.718281829 ^ 11 := by gcongr
      _ < (32 / 9 : ℝ) ^ 9 := by norm_num
  have hpow : Real.exp (-11 / 9) ^ 9 = (Real.exp 11)⁻¹ := by
    have hmul : (9 : ℕ) * (-11 / 9 : ℝ) = -(11 : ℝ) := by norm_num
    rw [← Real.exp_natCast_mul, hmul, Real.exp_neg]
  rw [← pow_le_pow_iff_left₀ (by positivity) (Real.exp_pos _).le (by norm_num : 9 ≠ 0), hpow,
    show (9 / 32 : ℝ) ^ 9 = ((32 / 9 : ℝ) ^ 9)⁻¹ by ring]
  exact inv_anti₀ (Real.exp_pos 11) hexp11.le

private lemma totient_div_ge_of_nine_le_log_log {q : ℕ} (hq : 25 ≤ q)
    (h9 : 9 ≤ Real.log (Real.log (q : ℝ))) :
    1 / (4 * Real.log (Real.log (q : ℝ))) ≤ (Nat.totient q : ℝ) / q := by
  classical
  have hq_pos : 0 < q := by omega
  set y : ℝ := Real.log (q : ℝ)
  have hloglog : 0 < Real.log y := log_log_pos_of_ge_25 hq
  have hy_gt_one : 1 < y := (Real.log_pos_iff (by positivity)).mp hloglog
  have hy_ge_exp9 : Real.exp 9 ≤ y := (Real.le_log_iff_exp_le (by linarith)).mp h9
  have hy_ge_two : 2 ≤ y :=
    (by linarith [Real.add_one_le_exp (9 : ℝ)] : (2 : ℝ) ≤ Real.exp 9).trans hy_ge_exp9
  set S₁ : Finset ℕ := q.primeFactors.filter fun p : ℕ ↦ (p : ℝ) ≤ y
  set S₂ : Finset ℕ := q.primeFactors.filter fun p : ℕ ↦ ¬ ((p : ℝ) ≤ y)
  have hsplit : (∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)) =
      (∏ p ∈ S₁, (1 - (p : ℝ)⁻¹)) * (∏ p ∈ S₂, (1 - (p : ℝ)⁻¹)) := by
    simpa [S₁, S₂] using (Finset.prod_filter_mul_prod_filter_not q.primeFactors
      (fun p : ℕ ↦ (p : ℝ) ≤ y) (fun p : ℕ ↦ 1 - (p : ℝ)⁻¹)).symm
  have hS₁_sub : S₁ ⊆ Nat.primesLE ⌊y⌋₊ := fun p hp ↦ by
    rw [Finset.mem_filter] at hp
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hp.2, Nat.prime_of_mem_primeFactors hp.1⟩
  have hmert := Cslib.ForMathlib.NumberTheory.Mertens.mertens_third_log hy_ge_two
  have hP_pos : 0 < ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - (p : ℝ)⁻¹) := Finset.prod_pos fun p hp ↦ by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
    linarith [inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < p)]
  have hP_lb : Real.exp (-11 / 9) / Real.log y ≤ ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - (p : ℝ)⁻¹) := by
    have hlog_ge : -(Real.log (Real.log y) + Real.eulerMascheroniConstant + 5 / Real.log y) ≤
        Real.log (∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - (p : ℝ)⁻¹)) := by
      have := (abs_le.mp hmert).1; linarith
    have hgamma := Real.eulerMascheroniConstant_lt_two_thirds
    have herr : 5 / Real.log y ≤ 5 / 9 := div_le_div_of_nonneg_left (by norm_num) (by positivity) h9
    have hexp_le := Real.exp_le_exp.mpr (by linarith :
      -11 / 9 - Real.log (Real.log y) ≤ Real.log (∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - (p : ℝ)⁻¹)))
    rw [Real.exp_log hP_pos, Real.exp_sub, Real.exp_log (by linarith)] at hexp_le
    exact hexp_le
  have hS₁_lb : Real.exp (-11 / 9) / Real.log y ≤ ∏ p ∈ S₁, (1 - (p : ℝ)⁻¹) :=
    hP_lb.trans <| Finset.prod_le_prod_of_subset_of_le_one₀ hS₁_sub
      (fun p hp ↦ sub_nonneg.mpr (inv_le_one_of_one_le₀
        (by exact_mod_cast (Nat.one_lt_of_mem_primesLE hp).le)))
      (fun _ _ _ ↦ sub_le_self (1 : ℝ) (by positivity))
  have hS₁_nonneg : 0 ≤ ∏ p ∈ S₁, (1 - (p : ℝ)⁻¹) := Finset.prod_nonneg fun p hp ↦
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast (Nat.prime_of_mem_primeFactors
      (Finset.mem_filter.mp hp).1).pos))
  rw [totient_real_eq_mul_prod_factors, mul_div_cancel_left₀ _ (by positivity), hsplit]
  calc
    1 / (4 * Real.log y) = ((9 / 32 : ℝ) / Real.log y) * (8 / 9) := by ring
    _ ≤ (Real.exp (-11 / 9) / Real.log y) * (8 / 9) := by gcongr; exact exp_neg_eleven_ninths_ge
    _ ≤ (∏ p ∈ S₁, (1 - (p : ℝ)⁻¹)) * (∏ p ∈ S₂, (1 - (p : ℝ)⁻¹)) :=
      mul_le_mul hS₁_lb (prod_gt_log_ge_eight_ninths hq h9) (by positivity) hS₁_nonneg

private lemma prod_one_sub_ge_one_sub_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ 1 := hf1 a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hf1 i (Finset.mem_insert_of_mem hi))
    have hprod_ge : (1 - f a) * (1 - ∑ i ∈ s, f i) ≤ (1 - f a) * ∏ i ∈ s, (1 - f i) :=
      mul_le_mul_of_nonneg_left ih' (by linarith)
    have hsum_nn : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)
    nlinarith [mul_nonneg ha0 hsum_nn]

private lemma factorial_add_one_le_of_primeFactors_card {q : ℕ} (hq : 0 < q) :
    Nat.factorial (q.primeFactors.card + 1) ≤ q := by
  set k := q.primeFactors.card
  let l := q.primeFactors.sort (· ≤ ·)
  have hl_len : l.length = k := Finset.length_sort (· ≤ ·)
  have hl_sorted : l.Pairwise (· ≤ ·) := q.primeFactors.pairwise_sort (· ≤ ·)
  have hl_nodup : l.Nodup := q.primeFactors.sort_nodup (· ≤ ·)
  have hl_ge (i : ℕ) (hi : i < l.length) : i + 2 ≤ l[i] := by
    induction i with
    | zero =>
      have hmem : l[0] ∈ q.primeFactors := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
      exact (Nat.prime_of_mem_primeFactors hmem).two_le
    | succ m ihm =>
      have hm : m < l.length := by omega
      have hle : l[m] ≤ l[m + 1] :=
        List.pairwise_iff_getElem.mp hl_sorted m (m + 1) hm hi (by omega)
      have hne : l[m] ≠ l[m + 1] := fun h ↦ by
        have hlt : m ≠ m + 1 := by omega
        exact absurd ((hl_nodup.getElem_inj_iff).mp h) hlt
      have := ihm hm
      omega
  have hlist_prod : ∏ i : Fin k, l[i.val]'(by rw [hl_len]; exact i.isLt) = l.prod := by
    have hofFn : List.ofFn (fun i : Fin k ↦ l[i.val]'(by rw [hl_len]; exact i.isLt)) = l :=
      List.ext_getElem (by simp [hl_len]) fun i h1 h2 ↦ by simp
    calc
      ∏ i : Fin k, l[i.val]'(by rw [hl_len]; exact i.isLt)
          = (List.ofFn fun i : Fin k ↦ l[i.val]'(by rw [hl_len]; exact i.isLt)).prod :=
        (List.prod_ofFn).symm
      _ = l.prod := by rw [hofFn]
  have htofin : l.toFinset = q.primeFactors := Finset.sort_toFinset q.primeFactors (· ≤ ·)
  have hprod_eq : l.prod = ∏ p ∈ q.primeFactors, p := by
    have hmap : l.prod = (l.map id).prod := by simp
    rw [hmap, ← List.prod_toFinset id hl_nodup, htofin]
    simp
  have hprod_ge : (k + 1).factorial ≤ ∏ p ∈ q.primeFactors, p := by
    calc
      (k + 1).factorial = ∏ i ∈ Finset.range k, (i + 2) := by
        induction k with
        | zero => simp
        | succ m hm =>
          rw [Finset.prod_range_succ, ← hm, show m + 1 + 1 = m + 2 by ring,
            Nat.factorial_succ, mul_comm]
      _ = ∏ i : Fin k, (i.val + 2) := (Fin.prod_univ_eq_prod_range (fun i ↦ i + 2) k).symm
      _ ≤ ∏ i : Fin k, l[i.val]'(by rw [hl_len]; exact i.isLt) := by
        gcongr with i
        exact hl_ge i.val (by rw [hl_len]; exact i.isLt)
      _ = l.prod := hlist_prod
      _ = ∏ p ∈ q.primeFactors, p := hprod_eq
  exact hprod_ge.trans (Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q))

private lemma sort_getElem_lt {s : Finset ℕ} {a b : ℕ}
    (ha : a < (s.sort (· ≤ ·)).length) (hb : b < (s.sort (· ≤ ·)).length) (hab : a < b) :
    (s.sort (· ≤ ·))[a] < (s.sort (· ≤ ·))[b] := by
  have hle := List.pairwise_iff_getElem.mp (s.pairwise_sort (· ≤ ·)) a b ha hb hab
  have hne : (s.sort (· ≤ ·))[a] ≠ (s.sort (· ≤ ·))[b] := fun h ↦ by
    have hlt : a ≠ b := hab.ne
    exact absurd (((s.sort_nodup (· ≤ ·)).getElem_inj_iff).mp h) hlt
  omega

private lemma sort_le_of_primesLE {q N : ℕ}
    (hk : q.primeFactors.card ≤ Nat.primeCounting N) (i : ℕ) (hi : i < q.primeFactors.card) :
    ((Nat.primesLE N).sort (· ≤ ·))[i]'(by
      rw [Finset.length_sort, Nat.primesLE_card_eq_primeCounting]; omega) ≤
      (q.primeFactors.sort (· ≤ ·))[i]'(by rw [Finset.length_sort]; exact hi) := by
  set P := Nat.primesLE N
  set lq := q.primeFactors.sort (· ≤ ·)
  set lp := P.sort (· ≤ ·)
  have hq_len : lq.length = q.primeFactors.card := Finset.length_sort (· ≤ ·)
  have hp_len : lp.length = Nat.primeCounting N :=
    (Finset.length_sort (· ≤ ·)).trans (Nat.primesLE_card_eq_primeCounting N)
  have hi_q : i < lq.length := by rw [hq_len]; exact hi
  have hi_p : i < lp.length := by rw [hp_len]; exact Nat.lt_of_lt_of_le hi hk
  set x := lq[i]'hi_q
  change lp[i]'hi_p ≤ x
  by_cases hxN : N < x
  · have hxmem : lp[i]'hi_p ∈ P := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    exact (Nat.le_of_mem_primesLE hxmem).trans hxN.le
  · push Not at hxN
    let f : Fin (i + 1) → ℕ := fun j ↦
      lq[j.val]'(by rw [hq_len]; exact lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt hi))
    have hf_inj : Function.Injective f := fun a b hab ↦
      Fin.ext (by
        have hlt_a : a.val < lq.length := by
          rw [hq_len]; exact lt_of_lt_of_le a.isLt (Nat.succ_le_of_lt hi)
        have hlt_b : b.val < lq.length := by
          rw [hq_len]; exact lt_of_lt_of_le b.isLt (Nat.succ_le_of_lt hi)
        exact ((q.primeFactors.sort_nodup (· ≤ ·)).getElem_inj_iff).mp hab)
    have hsub : Finset.image f Finset.univ ⊆ P.filter (· ≤ x) := by
      intro p hp
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
      have hj_le : f j ≤ x := by
        rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp j.isLt) with hjeq | hjlt
        · simp [f, x, hjeq]
        · exact (sort_getElem_lt (s := q.primeFactors)
            (by rw [hq_len]; exact lt_trans hjlt hi) hi_q hjlt).le
      have hj_prime : (f j).Prime :=
        Nat.prime_of_mem_primeFactors ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))
      exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hj_le.trans hxN, hj_prime⟩, hj_le⟩
    have hcard_ge : i + 1 ≤ (P.filter (· ≤ x)).card := by
      calc
        i + 1 = (Finset.univ : Finset (Fin (i + 1))).card := by simp
        _ = (Finset.image f Finset.univ).card := (Finset.card_image_of_injective _ hf_inj).symm
        _ ≤ (P.filter (· ≤ x)).card := Finset.card_le_card hsub
    by_contra hgt
    push Not at hgt
    have hfilter_sub : P.filter (· ≤ x) ⊆
        Finset.image (fun j : Fin i ↦ lp[j.val]'(lt_trans j.isLt hi_p)) Finset.univ := by
      intro p hp
      rw [Finset.mem_filter] at hp
      obtain ⟨m, hm_lt, rfl⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hp.1)
      have hmlt : m < i := by
        by_contra hmi
        push Not at hmi
        rcases Nat.eq_or_lt_of_le hmi with rfl | hlt_m
        · exact absurd hp.2 (not_le_of_gt hgt)
        · exact absurd (lt_trans hgt ((sort_getElem_lt (s := P) hi_p hm_lt hlt_m).trans_le hp.2))
            (lt_irrefl _)
      exact Finset.mem_image.mpr ⟨⟨m, hmlt⟩, Finset.mem_univ _, rfl⟩
    have hcard_le : (P.filter (· ≤ x)).card ≤ i :=
      (Finset.card_le_card hfilter_sub).trans (Finset.card_image_le.trans (by simp))
    omega

private lemma prod_one_sub_inv_ge_of_card_le_primeCounting {q N : ℕ}
    (hk : q.primeFactors.card ≤ Nat.primeCounting N) :
    ∏ p ∈ Nat.primesLE N, (1 - (p : ℝ)⁻¹) ≤ ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) := by
  set k := q.primeFactors.card
  set P := Nat.primesLE N
  let lq := q.primeFactors.sort (· ≤ ·)
  let lp := P.sort (· ≤ ·)
  have hq_len : lq.length = k := Finset.length_sort (· ≤ ·)
  have hp_len : lp.length = Nat.primeCounting N :=
    (Finset.length_sort (· ≤ ·)).trans (Nat.primesLE_card_eq_primeCounting N)
  let fp : Fin k → ℕ := fun j ↦ lp[j.val]'(by rw [hp_len]; exact lt_of_lt_of_le j.isLt hk)
  let fq : Fin k → ℕ := fun j ↦ lq[j.val]'(by rw [hq_len]; exact j.isLt)
  have hinj_p : Function.Injective fp := fun a b hab ↦
    Fin.ext (((P.sort_nodup (· ≤ ·)).getElem_inj_iff).mp hab)
  have hinj_q : Function.Injective fq := fun a b hab ↦
    Fin.ext (((q.primeFactors.sort_nodup (· ≤ ·)).getElem_inj_iff).mp hab)
  have hPk_sub : Finset.image fp Finset.univ ⊆ P := fun p hp ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
    exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  have hQk_eq : q.primeFactors = Finset.image fq Finset.univ := by
    ext p
    rw [Finset.mem_image]
    exact ⟨fun hp ↦ by
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hp)
      exact ⟨⟨m, by rw [← hq_len]; exact hm⟩, Finset.mem_univ _, rfl⟩,
      fun ⟨j, _, hj⟩ ↦ hj ▸ (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)⟩
  have hprod_Pk : ∏ p ∈ P, (1 - (p : ℝ)⁻¹) ≤ ∏ p ∈ Finset.image fp Finset.univ, (1 - (p : ℝ)⁻¹) :=
    Finset.prod_le_prod_of_subset_of_le_one₀ hPk_sub
      (fun p hp ↦ sub_nonneg.mpr (inv_le_one_of_one_le₀
        (by exact_mod_cast (Nat.one_lt_of_mem_primesLE hp).le)))
      (fun _ _ _ ↦ sub_le_self (1 : ℝ) (by positivity))
  have hfp_mem : ∀ j : Fin k, fp j ∈ P := fun j ↦
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  refine hprod_Pk.trans ?_
  rw [Finset.prod_image (fun a _ b _ h ↦ hinj_p h), hQk_eq,
    Finset.prod_image (fun a _ b _ h ↦ hinj_q h)]
  refine prod_le_prod_real Finset.univ _ _ (fun j _ ↦ sub_nonneg.mpr (inv_le_one_of_one_le₀
      (by exact_mod_cast (Nat.one_lt_of_mem_primesLE (hfp_mem j)).le)))
    fun j _ ↦ ?_
  refine sub_le_sub_left ?_ 1
  exact inv_anti₀ (by exact_mod_cast (Nat.prime_of_mem_primesLE (hfp_mem j)).pos)
    (by exact_mod_cast sort_le_of_primesLE hk j.val j.isLt)

private def primes209List : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
    89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179,
    181, 191, 193, 197, 199]

private def prime209Cand (p : ℕ) : Bool :=
  p == 2 || p == 3 || p == 5 || p == 7 || p == 11 || p == 13 ||
    (17 ≤ p && p % 2 != 0 && p % 3 != 0 && p % 5 != 0 &&
      p % 7 != 0 && p % 11 != 0 && p % 13 != 0)

private lemma prime_of_lt_25 {n : ℕ} (h2 : 2 ≤ n) (hlt : n < 25)
    (hm2 : n % 2 ≠ 0) (hm3 : n % 3 ≠ 0) : n.Prime := by
  by_contra hnp
  have hm_le : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hm_p : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hm_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hm_lt : n.minFac < 5 := by nlinarith
  have hm_ge : 2 ≤ n.minFac := hm_p.two_le
  have hn4 : n.minFac ≠ 4 := fun h ↦
    Nat.not_prime_mul (by norm_num) (by norm_num) (show Nat.Prime (2 * 2) by simpa [h] using hm_p)
  have h23 : n.minFac = 2 ∨ n.minFac = 3 := by omega
  rcases h23 with h | h
  · exact hm2 (Nat.mod_eq_zero_of_dvd (h ▸ hm_dvd))
  · exact hm3 (Nat.mod_eq_zero_of_dvd (h ▸ hm_dvd))

private lemma prime209Cand_iff_prime {p : ℕ} (hp : p < 210) :
    prime209Cand p = true ↔ p.Prime := by
  have notPrimeEq : ∀ {p a b : ℕ}, 1 < a → 1 < b → p = a * b → ¬ Nat.Prime p :=
    fun ha hb h ↦ h ▸ Nat.not_prime_mul ha.ne' hb.ne'
  constructor
  · intro hc
    simp only [prime209Cand, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      bne_iff_ne, ne_eq] at hc
    rcases hc with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) |
        ⟨⟨⟨⟨⟨⟨h17, h2⟩, h3⟩, h5⟩, h7⟩, h11⟩, h13⟩
    · exact Nat.prime_two
    · exact Nat.prime_three
    · exact Nat.prime_five
    · exact prime_of_lt_25 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact prime_of_lt_25 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact prime_of_lt_25 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · by_contra hnp
      have hm_le : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
      have hm_p : p.minFac.Prime := Nat.minFac_prime (by omega)
      have hm_dvd : p.minFac ∣ p := Nat.minFac_dvd p
      have hm_lt : p.minFac < 15 := by nlinarith
      have hm_ge : 2 ≤ p.minFac := hm_p.two_le
      have hn4 : p.minFac ≠ 4 := fun h ↦
        notPrimeEq (by norm_num) (by norm_num) (show p.minFac = 2 * 2 by omega) hm_p
      have hn6 : p.minFac ≠ 6 := fun h ↦
        notPrimeEq (by norm_num) (by norm_num) (show p.minFac = 2 * 3 by omega) hm_p
      have hn8 : p.minFac ≠ 8 := fun h ↦
        notPrimeEq (by norm_num) (by norm_num) (show p.minFac = 2 * 4 by omega) hm_p
      have hn9 : p.minFac ≠ 9 := fun h ↦
        notPrimeEq (by norm_num) (by norm_num) (show p.minFac = 3 * 3 by omega) hm_p
      have hn10 : p.minFac ≠ 10 := fun h ↦
        notPrimeEq (by norm_num) (by norm_num) (show p.minFac = 2 * 5 by omega) hm_p
      have hn12 : p.minFac ≠ 12 := fun h ↦
        notPrimeEq (by norm_num) (by norm_num) (show p.minFac = 2 * 6 by omega) hm_p
      have hn14 : p.minFac ≠ 14 := fun h ↦
        notPrimeEq (by norm_num) (by norm_num) (show p.minFac = 2 * 7 by omega) hm_p
      have hm_cases : p.minFac = 2 ∨ p.minFac = 3 ∨ p.minFac = 5 ∨ p.minFac = 7 ∨
          p.minFac = 11 ∨ p.minFac = 13 := by omega
      rcases hm_cases with h | h | h | h | h | h
      · exact h2 (Nat.mod_eq_zero_of_dvd (h ▸ hm_dvd))
      · exact h3 (Nat.mod_eq_zero_of_dvd (h ▸ hm_dvd))
      · exact h5 (Nat.mod_eq_zero_of_dvd (h ▸ hm_dvd))
      · exact h7 (Nat.mod_eq_zero_of_dvd (h ▸ hm_dvd))
      · exact h11 (Nat.mod_eq_zero_of_dvd (h ▸ hm_dvd))
      · exact h13 (Nat.mod_eq_zero_of_dvd (h ▸ hm_dvd))
  · intro hprime
    by_cases h2 : p = 2; · subst h2; rfl
    by_cases h3 : p = 3; · subst h3; rfl
    by_cases h5 : p = 5; · subst h5; rfl
    by_cases h7 : p = 7; · subst h7; rfl
    by_cases h11 : p = 11; · subst h11; rfl
    by_cases h13 : p = 13; · subst h13; rfl
    have nd (k : ℕ) (hk1 : k ≠ 1) (hkp : k ≠ p) : p % k ≠ 0 := fun hmod ↦ by
      rcases hprime.eq_one_or_self_of_dvd k (Nat.dvd_of_mod_eq_zero hmod) with h | h
      · exact hk1 h
      · exact hkp h
    have h17 : 17 ≤ p := by
      have hp2 := hprime.two_le
      have hn4 : p ≠ 4 := fun h ↦
        notPrimeEq (by norm_num) (by norm_num) (show p = 2 * 2 by omega) hprime
      have hn6 : p ≠ 6 := fun h ↦
        notPrimeEq (by norm_num) (by norm_num) (show p = 2 * 3 by omega) hprime
      have hn8 : p ≠ 8 := fun h ↦
        notPrimeEq (by norm_num) (by norm_num) (show p = 2 * 4 by omega) hprime
      have hn9 : p ≠ 9 := fun h ↦
        notPrimeEq (by norm_num) (by norm_num) (show p = 3 * 3 by omega) hprime
      have hn10 : p ≠ 10 := fun h ↦
        notPrimeEq (by norm_num) (by norm_num) (show p = 2 * 5 by omega) hprime
      have hn12 : p ≠ 12 := fun h ↦
        notPrimeEq (by norm_num) (by norm_num) (show p = 2 * 6 by omega) hprime
      have hn14 : p ≠ 14 := fun h ↦
        notPrimeEq (by norm_num) (by norm_num) (show p = 2 * 7 by omega) hprime
      have hn15 : p ≠ 15 := fun h ↦
        notPrimeEq (by norm_num) (by norm_num) (show p = 3 * 5 by omega) hprime
      have hn16 : p ≠ 16 := fun h ↦
        notPrimeEq (by norm_num) (by norm_num) (show p = 2 * 8 by omega) hprime
      omega
    simp only [prime209Cand, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      bne_iff_ne, ne_eq]
    right
    exact ⟨⟨⟨⟨⟨⟨h17, nd 2 (by norm_num) (Ne.symm h2)⟩, nd 3 (by norm_num) (Ne.symm h3)⟩,
      nd 5 (by norm_num) (Ne.symm h5)⟩, nd 7 (by norm_num) (Ne.symm h7)⟩,
      nd 11 (by norm_num) (Ne.symm h11)⟩, nd 13 (by norm_num) (Ne.symm h13)⟩

private lemma primesLE_209_eq : Nat.primesLE 209 = primes209List.toFinset := by
  have hb1 : (List.range' 0 35).all (fun p ↦ prime209Cand p == primes209List.elem p) = true := by
    decide
  have hb2 : (List.range' 35 35).all (fun p ↦ prime209Cand p == primes209List.elem p) = true := by
    decide
  have hb3 : (List.range' 70 35).all (fun p ↦ prime209Cand p == primes209List.elem p) = true := by
    decide
  have hb4 :
      (List.range' 105 35).all (fun p ↦ prime209Cand p == primes209List.elem p) = true := by
    decide
  have hb5 :
      (List.range' 140 35).all (fun p ↦ prime209Cand p == primes209List.elem p) = true := by
    decide
  have hb6 :
      (List.range' 175 35).all (fun p ↦ prime209Cand p == primes209List.elem p) = true := by
    decide
  have hmax : ∀ p ∈ primes209List, p < 210 := by decide
  have hall : ∀ p < 210, (prime209Cand p == primes209List.elem p) = true := by
    intro p hp
    rcases lt_or_ge p 35 with h1 | h1
    · exact List.all_eq_true.mp hb1 p (List.mem_range'.mpr ⟨p, h1, by omega⟩)
    · rcases lt_or_ge p 70 with h2 | h2
      · exact List.all_eq_true.mp hb2 p (List.mem_range'.mpr ⟨p - 35, by omega, by omega⟩)
      · rcases lt_or_ge p 105 with h3 | h3
        · exact List.all_eq_true.mp hb3 p (List.mem_range'.mpr ⟨p - 70, by omega, by omega⟩)
        · rcases lt_or_ge p 140 with h4 | h4
          · exact List.all_eq_true.mp hb4 p (List.mem_range'.mpr ⟨p - 105, by omega, by omega⟩)
          · rcases lt_or_ge p 175 with h5 | h5
            · exact List.all_eq_true.mp hb5 p (List.mem_range'.mpr ⟨p - 140, by omega, by omega⟩)
            · exact List.all_eq_true.mp hb6 p (List.mem_range'.mpr ⟨p - 175, by omega, by omega⟩)
  ext p
  rw [Nat.mem_primesLE, List.mem_toFinset]
  constructor
  · rintro ⟨hp_le, hp⟩
    have hbe := hall p (by omega)
    rw [beq_iff_eq, (prime209Cand_iff_prime (by omega)).mpr hp] at hbe
    exact List.elem_iff.mp hbe.symm
  · intro hp
    have hlt := hmax p hp
    have hbe := hall p hlt
    rw [beq_iff_eq, List.elem_iff.mpr hp] at hbe
    exact ⟨by omega, (prime209Cand_iff_prime hlt).mp hbe⟩

private lemma prod_primesLE_209_ge :
    (10389 / 100000 : ℝ) ≤ ∏ p ∈ Nat.primesLE 209, (1 - (p : ℝ)⁻¹) := by
  have hnodup : primes209List.Nodup := by decide
  have hrat : (10389 / 100000 : ℚ) ≤ ∏ p ∈ primes209List.toFinset, (1 - (p : ℚ)⁻¹) := by
    rw [List.prod_toFinset (fun p : ℕ ↦ 1 - (p : ℚ)⁻¹) hnodup]
    norm_num [primes209List]
  have hcastL : ((10389 / 100000 : ℚ) : ℝ) = (10389 / 100000 : ℝ) := by norm_num
  have hcastR : ((∏ p ∈ primes209List.toFinset, (1 - (p : ℚ)⁻¹) : ℚ) : ℝ) =
      ∏ p ∈ primes209List.toFinset, (1 - (p : ℝ)⁻¹) := by push_cast; rfl
  rw [primesLE_209_eq, ← hcastL, ← hcastR]
  exact Rat.cast_le.mpr hrat

private def R210 : Finset ℕ := (Finset.Ico 1 210).filter (fun r ↦ Nat.Coprime r 210)

private lemma R210_card : R210.card = 48 := by
  have h210 : R210 = (Finset.range 210).filter (fun r ↦ Nat.Coprime 210 r) := by
    ext r
    simp only [R210, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range, Nat.coprime_comm]
    constructor
    · rintro ⟨⟨_, hr⟩, hc⟩; exact ⟨hr, hc⟩
    · rintro ⟨hr, hc⟩
      have hr0 : r ≠ 0 := fun h ↦ by subst h; norm_num at hc
      exact ⟨⟨Nat.pos_of_ne_zero hr0, hr⟩, hc⟩
  rw [h210, ← Nat.totient_eq_card_coprime]
  have hmul : Nat.totient 210 = Nat.totient 2 * Nat.totient 3 * Nat.totient 5 * Nat.totient 7 := by
    have h1 : Nat.Coprime 2 (3 * 5 * 7) := by decide
    have h2 : Nat.Coprime 3 (5 * 7) := by decide
    have h3 : Nat.Coprime 5 7 := by decide
    rw [show (210 : ℕ) = 2 * (3 * (5 * 7)) by norm_num,
      Nat.totient_mul h1, Nat.totient_mul h2, Nat.totient_mul h3]
    ring
  rw [hmul, Nat.totient_prime (by decide), Nat.totient_prime (by decide),
    Nat.totient_prime (by decide), Nat.totient_prime (by decide)]

private lemma R210_sub_mem {r : ℕ} (hr : r ∈ R210) : 210 - r ∈ R210 := by
  rw [R210, Finset.mem_filter, Finset.mem_Ico] at hr ⊢
  refine ⟨by omega, Nat.coprime_iff_gcd_eq_one.mpr ?_⟩
  have hdvd1 := Nat.gcd_dvd_left (210 - r) 210
  have hdvd2 := Nat.gcd_dvd_right (210 - r) 210
  have hsub : 210 - (210 - r) = r := by omega
  have hdiv : Nat.gcd (210 - r) 210 ∣ 210 - (210 - r) := Nat.dvd_sub hdvd2 hdvd1
  have hdvd_r : Nat.gcd (210 - r) 210 ∣ r := by rwa [hsub] at hdiv
  exact Nat.eq_one_of_dvd_coprimes hr.2 hdvd_r hdvd2

private lemma R210_pair_sum_le (b : ℕ) (hb : 1 ≤ b) (r : ℕ) (hr : r ∈ R210) :
    (210 * (b : ℝ) + r)⁻¹ + (210 * (b : ℝ) + (210 - r : ℕ))⁻¹ ≤
      (2 * (b : ℝ) + 1) / (210 * b * (b + 1)) := by
  rw [R210, Finset.mem_filter, Finset.mem_Ico] at hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr.1.1
  have hr209 : (r : ℝ) ≤ 209 := by exact_mod_cast Nat.le_pred_of_lt hr.1.2
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hcast : ((210 - r : ℕ) : ℝ) = 210 - (r : ℝ) := by
    rw [Nat.cast_sub (by omega)]; norm_num
  rw [hcast]
  have hpos1 : (0 : ℝ) < 210 * b + r := by positivity
  have hpos2 : (0 : ℝ) < 210 * b + (210 - r) := by linarith
  have hsum : (210 * (b : ℝ) + r)⁻¹ + (210 * (b : ℝ) + (210 - r))⁻¹ =
      (210 * (2 * b + 1)) / ((210 * b + r) * (210 * b + (210 - r))) := by
    field_simp; ring
  have hden : 210 ^ 2 * (b : ℝ) * (b + 1) ≤ (210 * b + r) * (210 * b + (210 - r)) := by
    have hsq : ((105 : ℝ) - r) ^ 2 ≤ 104 ^ 2 := by
      have : |(105 : ℝ) - r| ≤ 104 := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith [sq_abs ((105 : ℝ) - r)]
    nlinarith
  rw [hsum, div_le_div_iff₀ (mul_pos hpos1 hpos2) (by positivity)]
  calc
    210 * (2 * (b : ℝ) + 1) * (210 * b * (b + 1))
        = (2 * (b : ℝ) + 1) * (210 ^ 2 * b * (b + 1)) := by ring
    _ ≤ (2 * (b : ℝ) + 1) * ((210 * b + r) * (210 * b + (210 - r))) := by
      gcongr

private lemma R210_sum_inv_le (b : ℕ) (hb : 1 ≤ b) :
    ∑ r ∈ R210, (210 * (b : ℝ) + r)⁻¹ ≤ 4 * (2 * b + 1) / (35 * b * (b + 1)) := by
  have hreidx : ∑ r ∈ R210, (210 * (b : ℝ) + (210 - r : ℕ))⁻¹ =
      ∑ r ∈ R210, (210 * (b : ℝ) + r)⁻¹ :=
    Finset.sum_bij (fun r _ ↦ 210 - r) (fun _ hr ↦ R210_sub_mem hr)
      (fun r₁ hr₁ r₂ hr₂ h ↦ by
        rw [R210, Finset.mem_filter, Finset.mem_Ico] at hr₁ hr₂
        omega)
      (fun r hr ↦ ⟨210 - r, R210_sub_mem hr, by
        rw [R210, Finset.mem_filter, Finset.mem_Ico] at hr
        omega⟩)
      (fun _ _ ↦ rfl)
  have hdouble :
      2 * ∑ r ∈ R210, (210 * (b : ℝ) + r)⁻¹ ≤
        ∑ _r ∈ R210, (2 * (b : ℝ) + 1) / (210 * b * (b + 1)) := by
    calc
      2 * ∑ r ∈ R210, (210 * (b : ℝ) + r)⁻¹
          = (∑ r ∈ R210, (210 * (b : ℝ) + r)⁻¹) +
              (∑ r ∈ R210, (210 * (b : ℝ) + (210 - r : ℕ))⁻¹) := by rw [hreidx, two_mul]
      _ = ∑ r ∈ R210, ((210 * (b : ℝ) + r)⁻¹ + (210 * (b : ℝ) + (210 - r : ℕ))⁻¹) :=
        (Finset.sum_add_distrib).symm
      _ ≤ ∑ _r ∈ R210, (2 * (b : ℝ) + 1) / (210 * b * (b + 1)) :=
        Finset.sum_le_sum fun r hr ↦ R210_pair_sum_le b hb r hr
  rw [Finset.sum_const, R210_card, nsmul_eq_mul] at hdouble
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have hb1 : (b : ℝ) + 1 ≠ 0 := by positivity
  calc
    ∑ r ∈ R210, (210 * (b : ℝ) + r)⁻¹
        = (2 * ∑ r ∈ R210, (210 * (b : ℝ) + r)⁻¹) / 2 := by ring
    _ ≤ (48 * ((2 * (b : ℝ) + 1) / (210 * b * (b + 1)))) / 2 :=
      div_le_div_of_nonneg_right hdouble (by norm_num)
    _ = 4 * (2 * b + 1) / (35 * b * (b + 1)) := by field_simp; ring

private lemma block_primes_prod_ge (b : ℕ) (hb : 1 ≤ b) :
    1 - 4 * (2 * (b : ℝ) + 1) / (35 * b * (b + 1)) ≤
      ∏ p ∈ (Nat.primesLE (210 * (b + 1) - 1)).filter (210 * b < ·), (1 - (p : ℝ)⁻¹) := by
  set Bset := (Nat.primesLE (210 * (b + 1) - 1)).filter (210 * b < ·)
  let f : ℕ → ℕ := fun p ↦ p - 210 * b
  have hf_mem (p : ℕ) (hp : p ∈ Bset) : f p ∈ R210 := by
    rw [Finset.mem_filter, Nat.mem_primesLE] at hp
    have hp_prime := hp.1.2
    have hgt : 210 < p := by omega
    have hcop : Nat.Coprime p 210 := hp_prime.coprime_iff_not_dvd.mpr fun hdvd ↦ by
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    have hcop_sub : Nat.Coprime (p - 210 * b) 210 := by
      have hadd : p - 210 * b + b * 210 = p := by omega
      rwa [← Nat.coprime_add_mul_right_left (p - 210 * b) 210 b, hadd]
    have hp_lt_end : p ≤ 210 * b + 209 := by
      have hp_ub := hp.1.1
      rw [Nat.mul_add, Nat.mul_one] at hp_ub
      omega
    rw [R210, Finset.mem_filter, Finset.mem_Ico]
    dsimp [f]
    exact ⟨⟨by omega, by omega⟩, hcop_sub⟩
  have hf_inj : Set.InjOn f Bset := fun p₁ hp₁ p₂ hp₂ h ↦ by
    have h1 : 210 * b < p₁ := (Finset.mem_filter.mp hp₁).2
    have h2 : 210 * b < p₂ := (Finset.mem_filter.mp hp₂).2
    dsimp [f] at h
    omega
  have hprod_ge : ∏ r ∈ R210, (1 - (210 * (b : ℝ) + r)⁻¹) ≤
      ∏ p ∈ Bset, (1 - (p : ℝ)⁻¹) := by
    calc
      ∏ r ∈ R210, (1 - (210 * (b : ℝ) + r)⁻¹)
          ≤ ∏ r ∈ Bset.image f, (1 - (210 * (b : ℝ) + r)⁻¹) :=
        Finset.prod_le_prod_of_subset_of_le_one₀
          (Finset.image_subset_iff.mpr hf_mem)
          (fun r hr ↦ by
            rw [R210, Finset.mem_filter, Finset.mem_Ico] at hr
            have : (1 : ℝ) ≤ 210 * b + r := by exact_mod_cast (by omega : 1 ≤ 210 * b + r)
            exact sub_nonneg.mpr (inv_le_one_of_one_le₀ this))
          (fun _ _ _ ↦ sub_le_self (1 : ℝ) (by positivity))
      _ = ∏ p ∈ Bset, (1 - (p : ℝ)⁻¹) := by
        rw [Finset.prod_image hf_inj]
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hgt : 210 * b < p := (Finset.mem_filter.mp hp).2
        have heq : (210 : ℝ) * b + ((p - 210 * b : ℕ) : ℝ) = p := by
          norm_cast; omega
        rw [heq]
  refine (by linarith [R210_sum_inv_le b hb] :
    1 - 4 * (2 * (b : ℝ) + 1) / (35 * b * (b + 1)) ≤ 1 - ∑ r ∈ R210, (210 * (b : ℝ) + r)⁻¹).trans
    ((prod_one_sub_ge_one_sub_sum R210 (fun r ↦ (210 * (b : ℝ) + r)⁻¹)
      (fun _ _ ↦ by positivity) (fun r hr ↦ by
        rw [R210, Finset.mem_filter, Finset.mem_Ico] at hr
        exact inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ 210 * b + r)))).trans
      hprod_ge)

private lemma block_pow_four_ge (b : ℕ) (hb : 2 ≤ b) :
    (b : ℝ) / (b + 1) ≤ (1 - 4 * (2 * (b : ℝ) + 1) / (35 * b * (b + 1))) ^ 4 := by
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  set t : ℝ := (b : ℝ) - 2
  have ht : 0 ≤ t := sub_nonneg.mpr hb2
  have hden_pos : (0 : ℝ) < 35 * b * (b + 1) := by positivity
  rw [show 1 - 4 * (2 * (b : ℝ) + 1) / (35 * b * (b + 1)) =
      (35 * b * (b + 1) - 4 * (2 * b + 1)) / (35 * b * (b + 1)) by field_simp]
  rw [div_pow, div_le_div_iff₀ (by positivity) (pow_pos hden_pos 4)]
  have hpoly :
      (35 * (b : ℝ) * (b + 1) - 4 * (2 * b + 1)) ^ 4 * (b + 1) -
        b * (35 * b * (b + 1)) ^ 4 =
      20010000 + 138436000 * t + 302334200 * t ^ 2 + 329830040 * t ^ 3 +
        208220193 * t ^ 4 + 79875356 * t ^ 5 + 18428270 * t ^ 6 + 2356900 * t ^ 7 +
        128625 * t ^ 8 := by
    have hb_eq : (b : ℝ) = t + 2 := by simp [t]
    rw [hb_eq]
    ring
  linarith [show (0 : ℝ) ≤ 20010000 + 138436000 * t + 302334200 * t ^ 2 +
    329830040 * t ^ 3 + 208220193 * t ^ 4 + 79875356 * t ^ 5 + 18428270 * t ^ 6 +
    2356900 * t ^ 7 + 128625 * t ^ 8 by positivity]

private lemma prod_primesLE_split (B : ℕ) :
    ∏ p ∈ Nat.primesLE (210 * (B + 1) - 1), (1 - (p : ℝ)⁻¹) =
      (∏ p ∈ Nat.primesLE 209, (1 - (p : ℝ)⁻¹)) *
        ∏ b ∈ Finset.Icc 1 B,
          ∏ p ∈ (Nat.primesLE (210 * (b + 1) - 1)).filter (210 * b < ·), (1 - (p : ℝ)⁻¹) := by
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 B : Set ℕ)
      (fun b ↦ (Nat.primesLE (210 * (b + 1) - 1)).filter (210 * b < ·)) := by
    intro b₁ _ b₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rw [Finset.mem_filter, Nat.mem_primesLE] at hp₁ hp₂
    rcases lt_or_gt_of_ne hne with h | h <;> omega
  have hunion : Nat.primesLE (210 * (B + 1) - 1) =
      Nat.primesLE 209 ∪ (Finset.Icc 1 B).biUnion
        (fun b ↦ (Nat.primesLE (210 * (b + 1) - 1)).filter (210 * b < ·)) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter,
      Nat.mem_primesLE]
    constructor
    · rintro ⟨hp_le, hp⟩
      by_cases hp209 : p ≤ 209
      · exact Or.inl ⟨hp209, hp⟩
      · right
        have hmul_le : 210 * (p / 210) ≤ p := Nat.mul_div_le p 210
        have hlt_succ : p < 210 * (p / 210 + 1) :=
          Nat.lt_mul_div_succ p (by norm_num : 0 < 210)
        have hp210 : p ≠ 210 := fun h ↦
          Nat.not_prime_mul (by norm_num : 2 ≠ 1) (by norm_num : 105 ≠ 1)
            (show Nat.Prime (2 * 105) by simpa [h] using hp)
        have hmod_ne : p % 210 ≠ 0 := fun hmod ↦ by
          have hdvd : 210 ∣ p := Nat.dvd_of_mod_eq_zero hmod
          rcases Nat.Prime.eq_one_or_self_of_dvd hp 210 hdvd with h | h <;> omega
        have hb_pos : 1 ≤ p / 210 := Nat.div_pos (by omega) (by norm_num)
        have hlt_b : p < (B + 1) * 210 := by
          have hcomm : 210 * (B + 1) = (B + 1) * 210 := Nat.mul_comm _ _
          omega
        have hb_le : p / 210 ≤ B :=
          Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by norm_num)).mpr hlt_b)
        refine ⟨p / 210, ⟨hb_pos, hb_le⟩, ⟨?_, hp⟩, ?_⟩
        · have hle1 : p ≤ 210 * (p / 210 + 1) - 1 := by omega
          exact hle1
        · have hrem : p = 210 * (p / 210) + p % 210 := (Nat.div_add_mod p 210).symm
          have hm_pos : 1 ≤ p % 210 := Nat.pos_of_ne_zero hmod_ne
          omega
    · rintro (⟨hp_le, hp⟩ | ⟨b, ⟨_, hbB⟩, ⟨hp_le, hp⟩, _⟩)
      · exact ⟨by omega, hp⟩
      · have : 210 * (b + 1) ≤ 210 * (B + 1) :=
          Nat.mul_le_mul_left 210 (Nat.add_le_add_right hbB 1)
        exact ⟨by omega, hp⟩
  have hdisj0 : Disjoint (Nat.primesLE 209)
      ((Finset.Icc 1 B).biUnion
        (fun b ↦ (Nat.primesLE (210 * (b + 1) - 1)).filter (210 * b < ·))) := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rw [Nat.mem_primesLE] at hp₁
    rcases Finset.mem_biUnion.mp hp₂ with ⟨b, hbmem, hpf⟩
    have hb : 1 ≤ b := (Finset.mem_Icc.mp hbmem).1
    rw [Finset.mem_filter] at hpf
    have : 210 ≤ 210 * b := Nat.le_mul_of_pos_right 210 hb
    omega
  rw [hunion, Finset.prod_union hdisj0, Finset.prod_biUnion hdisj]

private lemma wheel_primesLE_one_ge :
    (301281 / 3500000 : ℝ) ≤ ∏ p ∈ Nat.primesLE 419, (1 - (p : ℝ)⁻¹) := by
  have heq := prod_primesLE_split 1
  rw [show 210 * (1 + 1) - 1 = 419 by norm_num, Finset.Icc_self, Finset.prod_singleton] at heq
  rw [heq]
  have hb1 : (29 / 35 : ℝ) ≤
      ∏ p ∈ (Nat.primesLE (210 * (1 + 1) - 1)).filter (210 * 1 < ·), (1 - (p : ℝ)⁻¹) := by
    have h := block_primes_prod_ge 1 le_rfl
    have heq' : 1 - 4 * (2 * ((1 : ℕ) : ℝ) + 1) / (35 * (1 : ℕ) * ((1 : ℕ) + 1)) = 29 / 35 := by
      norm_num
    exact heq' ▸ h
  calc
    (301281 / 3500000 : ℝ) = (10389 / 100000) * (29 / 35) := by norm_num
    _ ≤ (∏ p ∈ Nat.primesLE 209, (1 - (p : ℝ)⁻¹)) *
        ∏ p ∈ (Nat.primesLE (210 * (1 + 1) - 1)).filter (210 * 1 < ·), (1 - (p : ℝ)⁻¹) :=
      mul_le_mul prod_primesLE_209_ge hb1 (by positivity)
        (Finset.prod_nonneg fun p hp ↦ sub_nonneg.mpr (inv_le_one_of_one_le₀
          (by exact_mod_cast (Nat.one_lt_of_mem_primesLE hp).le)))

private lemma tele_Icc (B : ℕ) (hB : 2 ≤ B) :
    (2 : ℝ) / ((B : ℝ) + 1) = ∏ b ∈ Finset.Icc 2 B, ((b : ℝ) / (b + 1)) := by
  induction B, hB using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ← ih]
    push_cast
    have hm0 : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp

private lemma wheel_primesLE_pow_four_ge (B : ℕ) (hB : 2 ≤ B) :
    (301281 / 3500000 : ℝ) ^ 4 * (2 / ((B : ℝ) + 1)) ≤
      (∏ p ∈ Nat.primesLE (210 * (B + 1) - 1), (1 - (p : ℝ)⁻¹)) ^ 4 := by
  have hsplit := prod_primesLE_split B
  have hsplit_icc : Finset.Icc 1 B = insert 1 (Finset.Icc 2 B) := by
    ext b; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit_icc, Finset.prod_insert (by simp)] at hsplit
  have hprod_ge :
      (301281 / 3500000 : ℝ) ≤
        (∏ p ∈ Nat.primesLE 209, (1 - (p : ℝ)⁻¹)) *
          (∏ p ∈ (Nat.primesLE (210 * (1 + 1) - 1)).filter (210 * 1 < ·), (1 - (p : ℝ)⁻¹)) := by
    have h1 := wheel_primesLE_one_ge
    have hsplit1 := prod_primesLE_split 1
    rw [show 210 * (1 + 1) - 1 = 419 by norm_num, Finset.Icc_self, Finset.prod_singleton] at hsplit1
    rwa [hsplit1] at h1
  have htail_ge : (2 / ((B : ℝ) + 1)) ≤
      (∏ b ∈ Finset.Icc 2 B,
        ∏ p ∈ (Nat.primesLE (210 * (b + 1) - 1)).filter (210 * b < ·), (1 - (p : ℝ)⁻¹)) ^ 4 := by
    rw [← Finset.prod_pow, tele_Icc B hB]
    gcongr with b hb
    have hb2 : 2 ≤ b := (Finset.mem_Icc.mp hb).1
    refine (block_pow_four_ge b hb2).trans
      (pow_le_pow_left₀ ?_ (block_primes_prod_ge b (by omega)) 4)
    have hb_real : (2 : ℝ) ≤ b := by exact_mod_cast hb2
    rw [sub_nonneg, div_le_one (by positivity)]
    nlinarith
  rw [hsplit, ← mul_assoc, mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hprod_ge 4) htail_ge
    (by positivity) (by positivity)

private lemma factorial_interval_pow_le (a b : ℕ) (hab : a ≤ b) :
    a ^ (b - a + 1) ≤ ∏ i ∈ Finset.Icc a b, i := by
  calc
    a ^ (b - a + 1) = ∏ _ ∈ Finset.Icc a b, a := by
      rw [Finset.prod_const, Nat.card_Icc, show b + 1 - a = b - a + 1 by omega]
    _ ≤ ∏ i ∈ Finset.Icc a b, i := by
      gcongr with i hi
      exact (Finset.mem_Icc.mp hi).1

private lemma prod_Icc_one_eq_factorial (n : ℕ) :
    ∏ i ∈ Finset.Icc 1 n, i = Nat.factorial n := by
  rw [Nat.factorial_eq_prod_range_add_one, ← Finset.Ico_succ_right_eq_Icc, Finset.range_eq_Ico]
  simp

private lemma primeCounting_ge_of_le_two_pow {N m : ℕ} (hN4 : 4 ≤ N) (hN2 : N ≤ 2 ^ m)
    (hm : 0 < m) :
    N / m ≤ Nat.primeCounting N := by
  have hpi := Chebyshev.pi_ge_of_four_le hN4
  have hlog_le : Real.log (N : ℝ) ≤ m * Real.log 2 := by
    have h1 : (N : ℝ) ≤ 2 ^ m := by exact_mod_cast hN2
    calc
      Real.log (N : ℝ) ≤ Real.log ((2 : ℝ) ^ m) := Real.log_le_log (by positivity) h1
      _ = m * Real.log 2 := Real.log_pow 2 m
  have hdiv : ((N / m : ℕ) : ℝ) ≤ N * Real.log 2 / Real.log N := by
    have hdiv_nat : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / m := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self N m
    have hfrac : (N : ℝ) / m ≤ N * Real.log 2 / Real.log N := by
      rw [div_le_div_iff₀ (by positivity) (Real.log_pos (by exact_mod_cast (by omega : 1 < N)))]
      nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    exact hdiv_nat.trans hfrac
  exact Nat.cast_le.mp (hdiv.trans hpi)

private lemma exp_small_bases :
    Real.exp 3 < 21 ∧ Real.exp 4 < 55 ∧ Real.exp 5 < 149 ∧
      Real.exp 6 < 404 ∧ Real.exp 9 < 8104 := by
  have hexp1 : Real.exp 1 < 2.718281829 := Real.exp_one_lt_d9.trans (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc Real.exp 3 = Real.exp 1 ^ 3 := exp_nat_eq_pow 3
      _ < 2.718281829 ^ 3 := by gcongr
      _ < 21 := by norm_num
  · calc Real.exp 4 = Real.exp 1 ^ 4 := exp_nat_eq_pow 4
      _ < 2.718281829 ^ 4 := by gcongr
      _ < 55 := by norm_num
  · calc Real.exp 5 = Real.exp 1 ^ 5 := exp_nat_eq_pow 5
      _ < 2.718281829 ^ 5 := by gcongr
      _ < 149 := by norm_num
  · calc Real.exp 6 = Real.exp 1 ^ 6 := exp_nat_eq_pow 6
      _ < 2.718281829 ^ 6 := by gcongr
      _ < 404 := by norm_num
  · calc Real.exp 9 = Real.exp 1 ^ 9 := exp_nat_eq_pow 9
      _ < 2.718281829 ^ 9 := by gcongr
      _ < 8104 := by norm_num

private lemma totient_div_ge_card_le_3 {q : ℕ} (hq : 25 ≤ q) (hk : q.primeFactors.card ≤ 3) :
    1 / (4 * Real.log (Real.log (q : ℝ))) ≤ (Nat.totient q : ℝ) / q := by
  have hq_pos : 0 < q := by omega
  have hloglog : 0 < Real.log (Real.log (q : ℝ)) := log_log_pos_of_ge_25 hq
  rw [totient_real_eq_mul_prod_factors, mul_div_cancel_left₀ _ (by positivity)]
  have hpi3 : Nat.primeCounting 5 = 3 := by decide
  have hprimes5 : Nat.primesLE 5 = ({2, 3, 5} : Finset ℕ) := by decide
  have hprod : (4 / 15 : ℝ) ≤ ∏ p ∈ Nat.primesLE 5, (1 - (p : ℝ)⁻¹) := by
    have hrat : (4 / 15 : ℚ) ≤ ∏ p ∈ ({2, 3, 5} : Finset ℕ), (1 - (p : ℚ)⁻¹) := by norm_num
    have hcastL : ((4 / 15 : ℚ) : ℝ) = (4 / 15 : ℝ) := by norm_num
    have hcast : ((∏ p ∈ ({2, 3, 5} : Finset ℕ), (1 - (p : ℚ)⁻¹) : ℚ) : ℝ) =
        ∏ p ∈ ({2, 3, 5} : Finset ℕ), (1 - (p : ℝ)⁻¹) := by push_cast; rfl
    rw [hprimes5, ← hcastL, ← hcast]
    exact Rat.cast_le.mpr hrat
  have h1 := hprod.trans (prod_one_sub_inv_ge_of_card_le_primeCounting (hpi3 ▸ hk))
  have h3_le : Real.exp 3 ≤ (q : ℝ) :=
    exp_small_bases.1.le.trans (by exact_mod_cast (by omega : 21 ≤ q))
  have hexp4_le : Real.exp 4 ≤ (3 : ℝ) ^ 4 :=
    exp_small_bases.2.1.le.trans (by norm_num)
  have hll := log_log_ge_of_exp_le hq_pos (m := 3) (by positivity) h3_le (r := 4) hexp4_le
  have hlog1 : 1 ≤ Real.log (Real.log (q : ℝ)) := by linarith
  have hinv : 1 / (4 * Real.log (Real.log (q : ℝ))) ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

private lemma totient_div_ge_card_4_7 {q : ℕ} (hq : 25 ≤ q) (hk1 : 4 ≤ q.primeFactors.card)
    (hk2 : q.primeFactors.card ≤ 7) :
    1 / (4 * Real.log (Real.log (q : ℝ))) ≤ (Nat.totient q : ℝ) / q := by
  have hq_pos : 0 < q := by omega
  have hloglog : 0 < Real.log (Real.log (q : ℝ)) := log_log_pos_of_ge_25 hq
  rw [totient_real_eq_mul_prod_factors, mul_div_cancel_left₀ _ (by positivity)]
  have hpi7 : Nat.primeCounting 17 = 7 := by decide
  have hprimes17 : Nat.primesLE 17 = ({2, 3, 5, 7, 11, 13, 17} : Finset ℕ) := by decide
  have hprod : (1805 / 10000 : ℝ) ≤ ∏ p ∈ Nat.primesLE 17, (1 - (p : ℝ)⁻¹) := by
    have hrat : (1805 / 10000 : ℚ) ≤
        ∏ p ∈ ({2, 3, 5, 7, 11, 13, 17} : Finset ℕ), (1 - (p : ℚ)⁻¹) := by norm_num
    have hcastL : ((1805 / 10000 : ℚ) : ℝ) = (1805 / 10000 : ℝ) := by norm_num
    have hcast : ((∏ p ∈ ({2, 3, 5, 7, 11, 13, 17} : Finset ℕ), (1 - (p : ℚ)⁻¹) : ℚ) : ℝ) =
        ∏ p ∈ ({2, 3, 5, 7, 11, 13, 17} : Finset ℕ), (1 - (p : ℝ)⁻¹) := by push_cast; rfl
    rw [hprimes17, ← hcastL, ← hcast]
    exact Rat.cast_le.mpr hrat
  have h1 := hprod.trans (prod_one_sub_inv_ge_of_card_le_primeCounting (hpi7 ▸ hk2))
  have hfac : Nat.factorial 5 ≤ q :=
    (Nat.factorial_le (by omega)).trans (factorial_add_one_le_of_primeFactors_card hq_pos)
  have h120_nat : 120 ≤ q := (by decide : 120 ≤ Nat.factorial 5).trans hfac
  have h120 : (120 : ℝ) ≤ q := by exact_mod_cast h120_nat
  have hexp45 : Real.exp 4.5 ≤ 120 := by
    have h9 : Real.exp 9 ≤ (120 : ℝ) ^ 2 :=
      exp_small_bases.2.2.2.2.le.trans (by norm_num)
    have hsq : (Real.exp 4.5) ^ 2 = Real.exp 9 := by
      have h9eq : (9 : ℝ) = (2 : ℕ) * 4.5 := by norm_num
      rw [h9eq, Real.exp_natCast_mul]
    rw [← pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num : 2 ≠ 0), hsq]
    exact h9
  have hm : 4.5 ≤ Real.log (q : ℝ) :=
    (Real.le_log_iff_exp_le (by exact_mod_cast hq_pos)).mpr (hexp45.trans h120)
  have hexp15 : Real.exp 1.5 ≤ 4.5 := by
    have h3 : Real.exp 3 ≤ (4.5 : ℝ) ^ 2 := by
      have hlt : Real.exp 3 < (4.5 : ℝ) ^ 2 := by
        calc Real.exp 3 = Real.exp 1 ^ 3 := exp_nat_eq_pow 3
          _ < 2.718281829 ^ 3 := by gcongr; exact Real.exp_one_lt_d9.trans (by norm_num)
          _ < (4.5 : ℝ) ^ 2 := by norm_num
      exact hlt.le
    have hsq : (Real.exp 1.5) ^ 2 = Real.exp 3 := by
      have h3eq : (3 : ℝ) = (2 : ℕ) * 1.5 := by norm_num
      rw [h3eq, Real.exp_natCast_mul]
    rw [← pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num : 2 ≠ 0), hsq]
    exact h3
  have hlog : 1.5 ≤ Real.log (Real.log (q : ℝ)) :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (hexp15.trans hm)
  have hinv : 1 / (4 * Real.log (Real.log (q : ℝ))) ≤ 1 / 6 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

private lemma totient_div_ge_card_8_10 {q : ℕ} (hq : 25 ≤ q) (hk1 : 8 ≤ q.primeFactors.card)
    (hk2 : q.primeFactors.card ≤ 10) :
    1 / (4 * Real.log (Real.log (q : ℝ))) ≤ (Nat.totient q : ℝ) / q := by
  have hq_pos : 0 < q := by omega
  have hloglog : 0 < Real.log (Real.log (q : ℝ)) := log_log_pos_of_ge_25 hq
  rw [totient_real_eq_mul_prod_factors, mul_div_cancel_left₀ _ (by positivity)]
  have hpi10 : Nat.primeCounting 29 = 10 := by decide
  have hprimes29 : Nat.primesLE 29 = ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ) := by decide
  have hprod : (1579 / 10000 : ℝ) ≤ ∏ p ∈ Nat.primesLE 29, (1 - (p : ℝ)⁻¹) := by
    have hrat : (1579 / 10000 : ℚ) ≤
        ∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ), (1 - (p : ℚ)⁻¹) := by norm_num
    have hcastL : ((1579 / 10000 : ℚ) : ℝ) = (1579 / 10000 : ℝ) := by norm_num
    have hcast : ((∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ),
        (1 - (p : ℚ)⁻¹) : ℚ) : ℝ) =
        ∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ), (1 - (p : ℝ)⁻¹) := by
      push_cast; rfl
    rw [hprimes29, ← hcastL, ← hcast]
    exact Rat.cast_le.mpr hrat
  have h1 := hprod.trans (prod_one_sub_inv_ge_of_card_le_primeCounting (hpi10 ▸ hk2))
  have hfac : Nat.factorial 9 ≤ q :=
    (Nat.factorial_le (by omega)).trans (factorial_add_one_le_of_primeFactors_card hq_pos)
  have h9!_nat : 362880 ≤ q := (by decide : 362880 ≤ Nat.factorial 9).trans hfac
  have h9! : (362880 : ℝ) ≤ q := by exact_mod_cast h9!_nat
  have hexp12 : Real.exp 12 ≤ (q : ℝ) := by
    have h12 : Real.exp 12 ≤ 362880 := by
      calc Real.exp 12 = Real.exp 6 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
        _ ≤ 404 ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le exp_small_bases.2.2.2.1.le 2
        _ ≤ 362880 := by norm_num
    exact h12.trans h9!
  have hlog : 2 ≤ Real.log (Real.log (q : ℝ)) := by
    have := log_log_ge_of_exp_le hq_pos (m := 12) (by norm_num) hexp12 (r := 8)
      (by calc Real.exp 8 = Real.exp 4 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
        _ ≤ 55 ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le exp_small_bases.2.1.le 2
        _ ≤ 12 ^ 4 := by norm_num)
    linarith
  have hinv : 1 / (4 * Real.log (Real.log (q : ℝ))) ≤ 1 / 8 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

private lemma totient_div_ge_of_wheel_interval {q B m : ℕ} (hq : 25 ≤ q)
    (hB2 : 2 ≤ B) (hm : 0 < m) (hN2 : 210 * (B + 1) - 1 ≤ 2 ^ m)
    (hk_hi : q.primeFactors.card ≤ (210 * (B + 1) - 1) / m)
    (hlog_lb : (1 : ℝ) ≤ (301281 / 3500000 : ℝ) ^ 4 * (2 / ((B : ℝ) + 1)) *
      (4 * Real.log (Real.log (q : ℝ))) ^ 4) :
    1 / (4 * Real.log (Real.log (q : ℝ))) ≤ (Nat.totient q : ℝ) / q := by
  have hloglog : 0 < Real.log (Real.log (q : ℝ)) := log_log_pos_of_ge_25 hq
  rw [totient_real_eq_mul_prod_factors, mul_div_cancel_left₀ _ (by positivity)]
  have hN4 : 4 ≤ 210 * (B + 1) - 1 := by omega
  have hpi := primeCounting_ge_of_le_two_pow hN4 hN2 hm
  have hwheel := wheel_primesLE_pow_four_ge B hB2
  have hprod_le := prod_one_sub_inv_ge_of_card_le_primeCounting (hk_hi.trans hpi)
  have hprod_nn : 0 ≤ ∏ p ∈ Nat.primesLE (210 * (B + 1) - 1), (1 - (p : ℝ)⁻¹) :=
    Finset.prod_nonneg fun p hp ↦ sub_nonneg.mpr (inv_le_one_of_one_le₀
      (by exact_mod_cast (Nat.one_lt_of_mem_primesLE hp).le))
  have hpow4 : (1 / (4 * Real.log (Real.log (q : ℝ)))) ^ 4 ≤
      (∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)) ^ 4 := by
    calc
      (1 / (4 * Real.log (Real.log (q : ℝ)))) ^ 4
          = 1 / (4 * Real.log (Real.log (q : ℝ))) ^ 4 := one_div_pow _ 4
      _ ≤ ((301281 / 3500000 : ℝ) ^ 4 * (2 / ((B : ℝ) + 1)) *
            (4 * Real.log (Real.log (q : ℝ))) ^ 4) / (4 * Real.log (Real.log (q : ℝ))) ^ 4 :=
          div_le_div_of_nonneg_right hlog_lb (by positivity)
      _ = (301281 / 3500000 : ℝ) ^ 4 * (2 / ((B : ℝ) + 1)) := by field_simp
      _ ≤ (∏ p ∈ Nat.primesLE (210 * (B + 1) - 1), (1 - (p : ℝ)⁻¹)) ^ 4 := hwheel
      _ ≤ (∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)) ^ 4 :=
        pow_le_pow_left₀ hprod_nn hprod_le 4
  exact (pow_le_pow_iff_left₀ (by positivity) (Finset.prod_nonneg fun p hp ↦
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast
      (Nat.prime_of_mem_primeFactors hp).pos))) (by norm_num : 4 ≠ 0)).mp hpow4

private lemma factorial_47_ge_exp_81 : Real.exp 81 ≤ (Nat.factorial 47 : ℝ) := by
  have hfac : 21 ^ 27 ≤ Nat.factorial 47 := by
    rw [← prod_Icc_one_eq_factorial]
    have hsub : Finset.Icc 21 47 ⊆ Finset.Icc 1 47 := fun i hi ↦ by
      simp only [Finset.mem_Icc] at hi ⊢; omega
    exact (factorial_interval_pow_le 21 47 (by norm_num)).trans
      (Finset.prod_le_prod_of_subset_of_one_le hsub fun i hi _ ↦ by
        have := (Finset.mem_Icc.mp hi).1; omega)
  calc
    Real.exp 81 = Real.exp 3 ^ 27 := by
      have h81 : (81 : ℝ) = (27 : ℕ) * 3 := by norm_num
      rw [h81, Real.exp_natCast_mul]
    _ ≤ 21 ^ 27 := pow_le_pow_left₀ (Real.exp_pos _).le exp_small_bases.1.le 27
    _ ≤ (Nat.factorial 47 : ℝ) := by exact_mod_cast hfac

private lemma factorial_172_ge_exp_574 : Real.exp 574 ≤ (Nat.factorial 172 : ℝ) := by
  have hfac : 21 ^ 34 * 55 ^ 118 ≤ Nat.factorial 172 := by
    rw [← prod_Icc_one_eq_factorial]
    have hsub : Finset.Icc 21 54 ∪ Finset.Icc 55 172 ⊆ Finset.Icc 1 172 := fun i hi ↦ by
      simp only [Finset.mem_union, Finset.mem_Icc] at hi ⊢; omega
    have hdisj : Disjoint (Finset.Icc 21 54) (Finset.Icc 55 172) :=
      Finset.disjoint_left.mpr fun i h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
    calc
      21 ^ 34 * 55 ^ 118
          ≤ (∏ i ∈ Finset.Icc 21 54, i) * (∏ i ∈ Finset.Icc 55 172, i) :=
        Nat.mul_le_mul (factorial_interval_pow_le 21 54 (by norm_num))
          (factorial_interval_pow_le 55 172 (by norm_num))
      _ = ∏ i ∈ Finset.Icc 21 54 ∪ Finset.Icc 55 172, i := (Finset.prod_union hdisj).symm
      _ ≤ ∏ i ∈ Finset.Icc 1 172, i := Finset.prod_le_prod_of_subset_of_one_le hsub
        (fun i hi _ ↦ by have := (Finset.mem_Icc.mp hi).1; omega)
  have h574 : (574 : ℝ) = (34 : ℕ) * 3 + (118 : ℕ) * 4 := by norm_num
  calc
    Real.exp 574 = Real.exp 3 ^ 34 * Real.exp 4 ^ 118 := by
      rw [h574, Real.exp_add, Real.exp_natCast_mul, Real.exp_natCast_mul]
    _ ≤ 21 ^ 34 * 55 ^ 118 := mul_le_mul
      (pow_le_pow_left₀ (Real.exp_pos _).le exp_small_bases.1.le 34)
      (pow_le_pow_left₀ (Real.exp_pos _).le exp_small_bases.2.1.le 118)
      (by positivity) (by positivity)
    _ ≤ (Nat.factorial 172 : ℝ) := by exact_mod_cast hfac

private lemma factorial_630_ge_exp_2410 : Real.exp 2410 ≤ (Nat.factorial 630 : ℝ) := by
  have hm : 482 = 630 - 149 + 1 := by norm_num
  have hfac : (149 : ℕ) ^ (630 - 149 + 1) ≤ Nat.factorial 630 := by
    rw [← prod_Icc_one_eq_factorial]
    exact (factorial_interval_pow_le 149 630 (by norm_num)).trans
      (Finset.prod_le_prod_of_subset_of_one_le (fun i hi ↦ by
        simp only [Finset.mem_Icc] at hi ⊢; omega)
        (fun i hi _ ↦ by have := (Finset.mem_Icc.mp hi).1; omega))
  have hfac' : ((149 : ℝ) ^ (482 : ℕ)) ≤ (Nat.factorial 630 : ℝ) := by
    rw [hm]
    exact_mod_cast hfac
  have h2410 : (2410 : ℝ) = (482 : ℕ) * 5 := by norm_num
  calc
    Real.exp 2410 = Real.exp 5 ^ (482 : ℕ) := by rw [h2410, Real.exp_natCast_mul]
    _ ≤ (149 : ℝ) ^ (482 : ℕ) := pow_le_pow_left₀ (Real.exp_pos _).le exp_small_bases.2.2.1.le _
    _ ≤ (Nat.factorial 630 : ℝ) := hfac'

private lemma factorial_1170_ge_exp_6355 : Real.exp 6355 ≤ (Nat.factorial 1170 : ℝ) := by
  have hdisj1 : Disjoint (Finset.Icc 21 54) (Finset.Icc 55 148) :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
  have hdisj2 : Disjoint (Finset.Icc 21 54 ∪ Finset.Icc 55 148) (Finset.Icc 149 403) :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      simp only [Finset.mem_union, Finset.mem_Icc] at h1 h2; omega
  have hdisj3 : Disjoint (Finset.Icc 21 54 ∪ Finset.Icc 55 148 ∪ Finset.Icc 149 403)
      (Finset.Icc 404 1170) := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    simp only [Finset.mem_union, Finset.mem_Icc] at h1 h2; omega
  have hsub : Finset.Icc 21 54 ∪ Finset.Icc 55 148 ∪ Finset.Icc 149 403 ∪ Finset.Icc 404 1170 ⊆
      Finset.Icc 1 1170 := fun i hi ↦ by
    simp only [Finset.mem_union, Finset.mem_Icc] at hi ⊢; omega
  have hfac : 21 ^ (54 - 21 + 1) * 55 ^ (148 - 55 + 1) * 149 ^ (403 - 149 + 1) *
      404 ^ (1170 - 404 + 1) ≤ Nat.factorial 1170 := by
    rw [← prod_Icc_one_eq_factorial]
    calc
      21 ^ (54 - 21 + 1) * 55 ^ (148 - 55 + 1) * 149 ^ (403 - 149 + 1) * 404 ^ (1170 - 404 + 1)
          ≤ (∏ i ∈ Finset.Icc 21 54, i) * (∏ i ∈ Finset.Icc 55 148, i) *
              (∏ i ∈ Finset.Icc 149 403, i) * (∏ i ∈ Finset.Icc 404 1170, i) := by
        gcongr
        · exact factorial_interval_pow_le 21 54 (by norm_num)
        · exact factorial_interval_pow_le 55 148 (by norm_num)
        · exact factorial_interval_pow_le 149 403 (by norm_num)
        · exact factorial_interval_pow_le 404 1170 (by norm_num)
      _ = ∏ i ∈ Finset.Icc 21 54 ∪ Finset.Icc 55 148 ∪ Finset.Icc 149 403 ∪
          Finset.Icc 404 1170, i := by
        rw [Finset.prod_union hdisj3, Finset.prod_union hdisj2, Finset.prod_union hdisj1]
      _ ≤ ∏ i ∈ Finset.Icc 1 1170, i := Finset.prod_le_prod_of_subset_of_one_le hsub
        (fun i hi _ ↦ by have := (Finset.mem_Icc.mp hi).1; omega)
  have hfac' : (21 : ℝ) ^ (34 : ℕ) * 55 ^ (94 : ℕ) * 149 ^ (255 : ℕ) * 404 ^ (767 : ℕ) ≤
      (Nat.factorial 1170 : ℝ) := by
    have h1 : 34 = 54 - 21 + 1 := by norm_num
    have h2 : 94 = 148 - 55 + 1 := by norm_num
    have h3 : 255 = 403 - 149 + 1 := by norm_num
    have h4 : 767 = 1170 - 404 + 1 := by norm_num
    rw [h1, h2, h3, h4]
    exact_mod_cast hfac
  have h6355 : (6355 : ℝ) = (34 : ℕ) * 3 + (94 : ℕ) * 4 + (255 : ℕ) * 5 + (767 : ℕ) * 6 := by
    norm_num
  calc
    Real.exp 6355 = Real.exp 3 ^ (34 : ℕ) * Real.exp 4 ^ (94 : ℕ) * Real.exp 5 ^ (255 : ℕ) *
        Real.exp 6 ^ (767 : ℕ) := by
      rw [h6355, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_natCast_mul,
        Real.exp_natCast_mul, Real.exp_natCast_mul, Real.exp_natCast_mul]
    _ ≤ (21 : ℝ) ^ (34 : ℕ) * 55 ^ (94 : ℕ) * 149 ^ (255 : ℕ) * 404 ^ (767 : ℕ) := by
      gcongr
      · exact exp_small_bases.1.le
      · exact exp_small_bases.2.1.le
      · exact exp_small_bases.2.2.1.le
      · exact exp_small_bases.2.2.2.1.le
    _ ≤ (Nat.factorial 1170 : ℝ) := hfac'

private lemma primeFactors_card_lt_of_log_log_lt_9 {q : ℕ} (hq : 25 ≤ q)
    (hlt9 : Real.log (Real.log (q : ℝ)) < 9) : q.primeFactors.card ≤ 2183 := by
  by_contra hbig
  push Not at hbig
  have hq_pos : 0 < q := by omega
  have hfac : Nat.factorial 1800 ≤ q :=
    (Nat.factorial_le (by omega)).trans (factorial_add_one_le_of_primeFactors_card hq_pos)
  have hpow : 404 ^ (1800 - 404 + 1) ≤ Nat.factorial 1800 := by
    rw [← prod_Icc_one_eq_factorial]
    exact (factorial_interval_pow_le 404 1800 (by norm_num)).trans
      (Finset.prod_le_prod_of_subset_of_one_le (fun i hi ↦ by
        simp only [Finset.mem_Icc] at hi ⊢; omega)
        (fun i hi _ ↦ by have := (Finset.mem_Icc.mp hi).1; omega))
  have hpow' : (404 : ℝ) ^ (1397 : ℕ) ≤ (Nat.factorial 1800 : ℝ) := by
    rw [show (1397 : ℕ) = 1800 - 404 + 1 by norm_num]
    exact_mod_cast hpow
  have h8382 : (8382 : ℝ) = (1397 : ℕ) * 6 := by norm_num
  have hexp : Real.exp 8382 ≤ (q : ℝ) := by
    calc Real.exp 8382 = Real.exp 6 ^ (1397 : ℕ) := by rw [h8382, Real.exp_natCast_mul]
      _ ≤ (404 : ℝ) ^ (1397 : ℕ) :=
        pow_le_pow_left₀ (Real.exp_pos _).le exp_small_bases.2.2.2.1.le _
      _ ≤ (Nat.factorial 1800 : ℝ) := hpow'
      _ ≤ (q : ℝ) := by exact_mod_cast hfac
  have hlog : Real.exp 9 < Real.log (q : ℝ) := by
    have := (Real.le_log_iff_exp_le (by exact_mod_cast hq_pos)).mpr hexp
    have := exp_small_bases.2.2.2.2
    linarith
  have := (Real.lt_log_iff_exp_lt (by linarith [Real.exp_pos (9 : ℝ)])).mpr hlog
  linarith

private lemma totient_div_ge_11_46 {q : ℕ} (hq : 25 ≤ q) (hk1 : 11 ≤ q.primeFactors.card)
    (hk2 : q.primeFactors.card ≤ 46) :
    1 / (4 * Real.log (Real.log (q : ℝ))) ≤ (Nat.totient q : ℝ) / q := by
  have hq_pos : 0 < q := by omega
  have hloglog : 0 < Real.log (Real.log (q : ℝ)) := log_log_pos_of_ge_25 hq
  rw [totient_real_eq_mul_prod_factors, mul_div_cancel_left₀ _ (by positivity)]
  have hpi209 : Nat.primeCounting 209 = 46 := by
    rw [← Nat.primesLE_card_eq_primeCounting, primesLE_209_eq]
    decide
  have hprod := prod_primesLE_209_ge.trans
    (prod_one_sub_inv_ge_of_card_le_primeCounting (hpi209 ▸ hk2))
  have hfac : Nat.factorial 12 ≤ q :=
    (Nat.factorial_le (by omega)).trans (factorial_add_one_le_of_primeFactors_card hq_pos)
  have hexp19 : Real.exp 19 ≤ (q : ℝ) := by
    have h12! : (Nat.factorial 12 : ℝ) = 479001600 := by norm_num [Nat.factorial]
    have h19 : Real.exp 19 < 479001600 := by
      calc Real.exp 19 = Real.exp 1 ^ 19 := exp_nat_eq_pow 19
        _ < 2.718281829 ^ 19 := by gcongr; exact Real.exp_one_lt_d9.trans (by norm_num)
        _ < 479001600 := by norm_num
    exact h19.le.trans (h12! ▸ by exact_mod_cast hfac)
  have hlog_ge : (5 / 2 : ℝ) ≤ Real.log (Real.log (q : ℝ)) := by
    have hm := (Real.le_log_iff_exp_le (by exact_mod_cast hq_pos)).mpr hexp19
    have hexp5 : Real.exp 5 ≤ (361 : ℝ) := exp_small_bases.2.2.1.le.trans (by norm_num)
    have hexp25 : Real.exp (5 / 2 : ℝ) ≤ 19 := by
      rw [← pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num : 2 ≠ 0),
        show (Real.exp (5 / 2 : ℝ)) ^ 2 = Real.exp 5 by rw [← Real.exp_natCast_mul]; norm_num]
      exact hexp5.trans (by norm_num)
    exact (Real.le_log_iff_exp_le (by linarith)).mpr (hexp25.trans hm)
  have hinv : 1 / (4 * Real.log (Real.log (q : ℝ))) ≤ 1 / 10 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

private lemma totient_div_ge_47_171 {q : ℕ} (hq : 25 ≤ q) (hk1 : 47 ≤ q.primeFactors.card)
    (hk2 : q.primeFactors.card ≤ 171) :
    1 / (4 * Real.log (Real.log (q : ℝ))) ≤ (Nat.totient q : ℝ) / q := by
  have hq_pos : 0 < q := by omega
  refine totient_div_ge_of_wheel_interval (B := 8) (m := 11) hq
    (by norm_num) (by norm_num) (by norm_num) (by omega) ?_
  have hfac : Nat.factorial 47 ≤ q :=
    (Nat.factorial_le (by omega)).trans (factorial_add_one_le_of_primeFactors_card hq_pos)
  have hexp17 : Real.exp 17 ≤ (81 : ℝ) ^ 4 := by
    have h17 : (17 : ℝ) = (3 : ℕ) * 5 + (2 : ℕ) * 1 := by norm_num
    rw [h17, Real.exp_add, Real.exp_natCast_mul, Real.exp_natCast_mul]
    calc Real.exp 5 ^ 3 * Real.exp 1 ^ 2
        ≤ 149 ^ 3 * 2.718281829 ^ 2 := mul_le_mul
          (pow_le_pow_left₀ (Real.exp_pos _).le exp_small_bases.2.2.1.le 3)
          (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_d9.trans (by norm_num)).le 2)
          (by positivity) (by positivity)
      _ ≤ 81 ^ 4 := by norm_num
  have hll := log_log_ge_of_exp_le hq_pos (m := 81) (by norm_num)
    (factorial_47_ge_exp_81.trans (by exact_mod_cast hfac)) (r := 17) hexp17
  have h4ll : (17 : ℝ) ≤ 4 * Real.log (Real.log (q : ℝ)) := by linarith
  calc (1 : ℝ) ≤ (301281 / 3500000 : ℝ) ^ 4 * (2 / ((8 : ℝ) + 1)) * (17 : ℝ) ^ 4 := by norm_num
    _ ≤ (301281 / 3500000 : ℝ) ^ 4 * (2 / ((8 : ℝ) + 1)) *
        (4 * Real.log (Real.log (q : ℝ))) ^ 4 := by gcongr

private lemma totient_div_ge_172_629 {q : ℕ} (hq : 25 ≤ q) (hk1 : 172 ≤ q.primeFactors.card)
    (hk2 : q.primeFactors.card ≤ 629) :
    1 / (4 * Real.log (Real.log (q : ℝ))) ≤ (Nat.totient q : ℝ) / q := by
  have hq_pos : 0 < q := by omega
  refine totient_div_ge_of_wheel_interval (B := 38) (m := 13) hq
    (by norm_num) (by norm_num) (by norm_num) (by omega) ?_
  have hfac : Nat.factorial 172 ≤ q :=
    (Nat.factorial_le (by omega)).trans (factorial_add_one_le_of_primeFactors_card hq_pos)
  have hexp25 : Real.exp 25 ≤ (574 : ℝ) ^ 4 := by
    have h25 : (25 : ℝ) = (4 : ℕ) * 6 + 1 := by norm_num
    rw [h25, Real.exp_add, Real.exp_natCast_mul]
    calc Real.exp 6 ^ 4 * Real.exp 1
        ≤ 404 ^ 4 * 2.718281829 := mul_le_mul
          (pow_le_pow_left₀ (Real.exp_pos _).le exp_small_bases.2.2.2.1.le 4)
          (Real.exp_one_lt_d9.trans (by norm_num)).le (Real.exp_pos _).le (by positivity)
      _ ≤ 574 ^ 4 := by norm_num
  have hll := log_log_ge_of_exp_le hq_pos (m := 574) (by norm_num)
    (factorial_172_ge_exp_574.trans (by exact_mod_cast hfac)) (r := 25) hexp25
  have h4ll : (25 : ℝ) ≤ 4 * Real.log (Real.log (q : ℝ)) := by linarith
  calc (1 : ℝ) ≤ (301281 / 3500000 : ℝ) ^ 4 * (2 / ((38 : ℝ) + 1)) * (25 : ℝ) ^ 4 := by norm_num
    _ ≤ (301281 / 3500000 : ℝ) ^ 4 * (2 / ((38 : ℝ) + 1)) *
        (4 * Real.log (Real.log (q : ℝ))) ^ 4 := by gcongr

private lemma totient_div_ge_630_1169 {q : ℕ} (hq : 25 ≤ q) (hk1 : 630 ≤ q.primeFactors.card)
    (hk2 : q.primeFactors.card ≤ 1169) :
    1 / (4 * Real.log (Real.log (q : ℝ))) ≤ (Nat.totient q : ℝ) / q := by
  have hq_pos : 0 < q := by omega
  refine totient_div_ge_of_wheel_interval (B := 77) (m := 14) hq
    (by norm_num) (by norm_num) (by norm_num) (by omega) ?_
  have hfac : Nat.factorial 630 ≤ q :=
    (Nat.factorial_le (by omega)).trans (factorial_add_one_le_of_primeFactors_card hq_pos)
  have hexp31 : Real.exp 31 ≤ (2410 : ℝ) ^ 4 := by
    have h31 : (31 : ℝ) = (5 : ℕ) * 6 + 1 := by norm_num
    rw [h31, Real.exp_add, Real.exp_natCast_mul]
    calc Real.exp 6 ^ 5 * Real.exp 1
        ≤ 404 ^ 5 * 2.718281829 := mul_le_mul
          (pow_le_pow_left₀ (Real.exp_pos _).le exp_small_bases.2.2.2.1.le 5)
          (Real.exp_one_lt_d9.trans (by norm_num)).le (Real.exp_pos _).le (by positivity)
      _ ≤ 2410 ^ 4 := by norm_num
  have hll := log_log_ge_of_exp_le hq_pos (m := 2410) (by norm_num)
    (factorial_630_ge_exp_2410.trans (by exact_mod_cast hfac)) (r := 31) hexp31
  have h4ll : (31 : ℝ) ≤ 4 * Real.log (Real.log (q : ℝ)) := by linarith
  calc (1 : ℝ) ≤ (301281 / 3500000 : ℝ) ^ 4 * (2 / ((77 : ℝ) + 1)) * (31 : ℝ) ^ 4 := by norm_num
    _ ≤ (301281 / 3500000 : ℝ) ^ 4 * (2 / ((77 : ℝ) + 1)) *
        (4 * Real.log (Real.log (q : ℝ))) ^ 4 := by gcongr

private lemma totient_div_ge_1170_2183 {q : ℕ} (hq : 25 ≤ q) (hk1 : 1170 ≤ q.primeFactors.card)
    (hk2 : q.primeFactors.card ≤ 2183) :
    1 / (4 * Real.log (Real.log (q : ℝ))) ≤ (Nat.totient q : ℝ) / q := by
  have hq_pos : 0 < q := by omega
  refine totient_div_ge_of_wheel_interval (B := 155) (m := 15) hq
    (by norm_num) (by norm_num) (by norm_num) (by omega) ?_
  have hfac : Nat.factorial 1170 ≤ q :=
    (Nat.factorial_le (by omega)).trans (factorial_add_one_le_of_primeFactors_card hq_pos)
  have hexp35 : Real.exp 35 ≤ (6355 : ℝ) ^ 4 := by
    have h35 : (35 : ℝ) = (5 : ℕ) * 6 + 5 := by norm_num
    rw [h35, Real.exp_add, Real.exp_natCast_mul]
    calc Real.exp 6 ^ 5 * Real.exp 5
        ≤ 404 ^ 5 * 149 := mul_le_mul
          (pow_le_pow_left₀ (Real.exp_pos _).le exp_small_bases.2.2.2.1.le 5)
          exp_small_bases.2.2.1.le (Real.exp_pos _).le (by positivity)
      _ ≤ 6355 ^ 4 := by norm_num
  have hll := log_log_ge_of_exp_le hq_pos (m := 6355) (by norm_num)
    (factorial_1170_ge_exp_6355.trans (by exact_mod_cast hfac)) (r := 35) hexp35
  have h4ll : (35 : ℝ) ≤ 4 * Real.log (Real.log (q : ℝ)) := by linarith
  calc (1 : ℝ) ≤ (301281 / 3500000 : ℝ) ^ 4 * (2 / ((155 : ℝ) + 1)) * (35 : ℝ) ^ 4 := by norm_num
    _ ≤ (301281 / 3500000 : ℝ) ^ 4 * (2 / ((155 : ℝ) + 1)) *
        (4 * Real.log (Real.log (q : ℝ))) ^ 4 := by gcongr

/-- Explicit totient density lower bound for all `q ≥ 25`:
`φ(q) / q ≥ 1 / (4 ln ln q)` ([BrakerskiLangloisPeikertRegevStehle2013], Claim 2.13, p. 9). -/
theorem inv_four_log_log_le_totient_div {q : ℕ} (hq : 25 ≤ q) :
    1 / (4 * Real.log (Real.log (q : ℝ))) ≤ (Nat.totient q : ℝ) / q := by
  by_cases h9 : 9 ≤ Real.log (Real.log (q : ℝ))
  · exact totient_div_ge_of_nine_le_log_log hq h9
  · push Not at h9
    have hk_le := primeFactors_card_lt_of_log_log_lt_9 hq h9
    by_cases hk3 : q.primeFactors.card ≤ 3
    · exact totient_div_ge_card_le_3 hq hk3
    · by_cases hk7 : q.primeFactors.card ≤ 7
      · exact totient_div_ge_card_4_7 hq (by omega) hk7
      · by_cases hk10 : q.primeFactors.card ≤ 10
        · exact totient_div_ge_card_8_10 hq (by omega) hk10
        · by_cases hk46 : q.primeFactors.card ≤ 46
          · exact totient_div_ge_11_46 hq (by omega) hk46
          · by_cases hk171 : q.primeFactors.card ≤ 171
            · exact totient_div_ge_47_171 hq (by omega) hk171
            · by_cases hk629 : q.primeFactors.card ≤ 629
              · exact totient_div_ge_172_629 hq (by omega) hk629
              · by_cases hk1169 : q.primeFactors.card ≤ 1169
                · exact totient_div_ge_630_1169 hq (by omega) hk1169
                · exact totient_div_ge_1170_2183 hq (by omega) hk_le

end TotientDensityBound

end Cslib.Crypto.LWE.CompositeNormalForm
