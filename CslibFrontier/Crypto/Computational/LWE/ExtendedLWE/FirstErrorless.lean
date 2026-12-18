/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Probability.Gaussian.RegevSample
public import CslibFrontier.Crypto.Computational.LWE.ModulusSwitch
public import CslibFrontier.Probability.PMF
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Group.AddCircle
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

import CslibFrontier.Foundations.LinearAlgebra.Matrix.SmithNormalForm
import CslibFrontier.Probability.PMF.ToMeasure
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First-is-errorless LWE and its reduction from standard LWE

Formalizes Section 4.1 (Definition 4.2 and Lemma 4.3, pp. 13–14) of
[BrakerskiLangloisPeikertRegevStehle2013]:

1. **Torus embedding `zmodToCircle` and coprime-gcd bounds:**
   `vecGcd` computes the coordinatewise nonnegative gcd of `a' : Fin n → ZMod q`. Under a uniform
   choice of `a'`, the non-coprime bad event `{a' | ¬ Nat.Coprime (vecGcd a') q}` has probability
   at most `∑ p ∈ q.primeFactors, (p : ℝ)⁻¹ ^ n` (`badVec_prob_le_primeFactors`), bounded for
   `2 ≤ n` by `(2 : ℝ) ^ (-(n : ℤ) + 2)` via integral comparison
   (`sum_primeFactors_inv_pow_le`).
2. **Modular column extension (`exists_unitDet_firstCol_eq`):**
   Whenever `1 ≤ n` and `Nat.Coprime (vecGcd a') q`, `a'` extends to the leftmost column of an
   invertible matrix `U : Matrix (Fin n) (Fin n) (ZMod q)` (`IsUnit U.det`), built from
   `Cslib.Matrix.SmithNormalForm.span_range_eq_top_iff_exists_gl_col`.
3. **First-is-errorless LWE (`Definition 4.2` and `Lemma 4.3`):**
   `firstErrorlessUnif` and `firstErrorlessRealAvg` model the ideal uniform and secret-bearing
   first-is-errorless LWE scenarios (one errorless sample followed by `m` noisy samples from
   `torusLWELaw q s φ`), together with the `Fin m` packed versions `firstErrorlessUnifVec` and
   `firstErrorlessRealVec` (`[NeZero m]`) consumed by Section 4.2. Given any measurable
   `[0, 1]`-valued distinguisher `A`, the transformation reduction `firstErrorlessReduceDist` from
   `k`-dimensional LWE to `(k + 1)`-dimensional first-is-errorless LWE preserves both scenarios
   identically conditioned on every coprime `a'`, yielding advantage loss at most
   `∑ p ∈ q.primeFactors, (p : ℝ)⁻¹ ^ (k + 1)` (`firstErrorless_advantage_le`) and at most
   `(2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ) + 2)` for `1 ≤ k` (`firstErrorless_advantage_le_two_pow`).

## Main definitions

* `Cslib.Crypto.LWE.ExtendedLWE.zmodToCircle`: canonical additive embedding
  `ZMod q →+ UnitAddCircle`.
* `Cslib.Crypto.LWE.ExtendedLWE.vecGcd`: gcd of the canonical representatives of
  `a : Fin n → ZMod q`.
* `Cslib.Crypto.LWE.ExtendedLWE.torusLWELaw`: single-sample continuous LWE measure for arbitrary
  torus error law `φ : Measure UnitAddCircle`.
* `Cslib.Crypto.LWE.ExtendedLWE.firstErrorlessUnif`, `firstErrorlessReal`,
  `firstErrorlessRealAvg`, `firstErrorlessUnifVec`, `firstErrorlessRealVec`: Definition 4.2
  first-is-errorless LWE distributions.
* `Cslib.Crypto.LWE.ExtendedLWE.firstErrorlessTransform`, `firstErrorlessRedKernel`,
  `firstErrorlessReduceDist`: Lemma 4.3 reduction transformation and reduced distinguisher.

## Main results

* `Cslib.Crypto.LWE.ExtendedLWE.badVec_prob_le_primeFactors`,
  `Cslib.Crypto.LWE.ExtendedLWE.sum_primeFactors_inv_pow_le`: prime-factor and `2 ^ (-n + 2)`
  bounds on the non-coprime-gcd bad event.
* `Cslib.Crypto.LWE.ExtendedLWE.exists_unitDet_firstCol_eq`: invertible mod-`q` matrix completion
  with given coprime leftmost column.
* `Cslib.Crypto.LWE.ExtendedLWE.firstErrorless_cond_unif_eq`,
  `Cslib.Crypto.LWE.ExtendedLWE.firstErrorless_cond_real_eq`: exact distributional preservation
  conditioned on coprime `a'`.
* `Cslib.Crypto.LWE.ExtendedLWE.firstErrorless_advantage_le`,
  `Cslib.Crypto.LWE.ExtendedLWE.firstErrorless_advantage_le_two_pow`: Lemma 4.3 advantage-loss
  bounds.

## References

* [Z. Brakerski, A. Langlois, C. Peikert, O. Regev, and D. Stehlé, *Classical Hardness of
  Learning with Errors*][BrakerskiLangloisPeikertRegevStehle2013], Section 4.1 (Definition 4.2,
  Lemma 4.3, pp. 13–14 of ePrint 2013/069).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory _root_.Matrix Cslib.Probability
open Cslib.Crypto.LWE.ModulusSwitch
open scoped _root_.Matrix BigOperators ENNReal NNReal Cslib.Probability.PMF

namespace Cslib.Crypto.LWE.ExtendedLWE

private instance instDiscreteMeasurableSpaceZMod (q : ℕ) : DiscreteMeasurableSpace (ZMod q) :=
  ⟨fun _ => trivial⟩

private instance instMeasurableSingletonClassUnitAddCircle :
    MeasurableSingletonClass UnitAddCircle :=
  inferInstance

private theorem isProbabilityMeasure_volume_unitAddCircle :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) := by
  have _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  exact ⟨by simp [AddCircle.measure_univ]⟩

/-! ### 1. Canonical embedding `ZMod q →+ UnitAddCircle` -/

section ZModCircle

private theorem zmod_val_add_div_eq (q : ℕ) [NeZero q] (x y : ZMod q) :
    (x.val : ℝ) / (q : ℝ) + (y.val : ℝ) / (q : ℝ) =
      ((x + y).val : ℝ) / (q : ℝ) + ((((x.val + y.val) / q : ℕ) : ℤ) : ℝ) := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hval : (x + y).val = (x.val + y.val) % q := ZMod.val_add x y
  have hdiv : q * ((x.val + y.val) / q) + (x + y).val = x.val + y.val := by
    rw [hval]
    exact Nat.div_add_mod (x.val + y.val) q
  have hdivR : (q : ℝ) * (((x.val + y.val) / q : ℕ) : ℝ) + ((x + y).val : ℝ) =
      (x.val : ℝ) + (y.val : ℝ) := by exact_mod_cast hdiv
  rw [Int.cast_natCast]
  field_simp [hq]
  linarith

private theorem unitAddCircle_coe_add_intCast (r : ℝ) (k : ℤ) :
    ((r + (k : ℝ) : ℝ) : UnitAddCircle) = (r : UnitAddCircle) := by
  rw [QuotientAddGroup.eq]
  refine AddSubgroup.mem_zmultiples_iff.mpr ⟨-k, ?_⟩
  rw [zsmul_eq_mul, mul_one, Int.cast_neg]
  ring

/-- Canonical additive group homomorphism `ZMod q →+ UnitAddCircle` sending `x` to `x.val / q`
modulo `1`. -/
@[expose] noncomputable def zmodToCircle (q : ℕ) [NeZero q] : ZMod q →+ UnitAddCircle where
  toFun x := (((x.val : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle)
  map_zero' := by simp
  map_add' x y := by
    change (((x + y).val : ℝ) / (q : ℝ) : UnitAddCircle) =
      (((x.val : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle) +
        (((y.val : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle)
    rw [← QuotientAddGroup.mk_add, zmod_val_add_div_eq q x y, unitAddCircle_coe_add_intCast]

/-- On integer casts, `zmodToCircle q (k : ZMod q)` is `(k : ℝ) / q` modulo `1`. -/
theorem zmodToCircle_intCast (q : ℕ) [NeZero q] (k : ℤ) :
    zmodToCircle q (k : ZMod q) = (((k : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle) := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hmod : ((k : ZMod q).val : ℤ) = k % q := ZMod.val_intCast k
  have hdiv : (q : ℤ) * (k / q) + ((k : ZMod q).val : ℤ) = k := by
    rw [hmod]
    exact Int.mul_ediv_add_emod k q
  have hdivR : (q : ℝ) * ((k / q : ℤ) : ℝ) + ((k : ZMod q).val : ℝ) = (k : ℝ) := by
    exact_mod_cast hdiv
  have heq : (k : ℝ) / (q : ℝ) = ((k : ZMod q).val : ℝ) / (q : ℝ) + ((k / q : ℤ) : ℝ) := by
    field_simp [hq]
    linarith
  change (((k : ZMod q).val : ℝ) / (q : ℝ) : UnitAddCircle) = _
  rw [heq, unitAddCircle_coe_add_intCast]

/-- On a dot product `a ⬝ᵥ s : ZMod q`, `zmodToCircle q (a ⬝ᵥ s)` agrees with
`(∑ i, (a i).val * (s i).val) / q` modulo `1`. -/
theorem zmodToCircle_dotProduct {ι : Type*} [Fintype ι] (q : ℕ) [NeZero q] (a s : ι → ZMod q) :
    zmodToCircle q (a ⬝ᵥ s) =
      ((((∑ i, (a i).val * (s i).val : ℕ) : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle) := by
  have hcast : a ⬝ᵥ s = (((∑ i, (a i).val * (s i).val : ℕ) : ℤ) : ZMod q) := by
    simp [dotProduct]
  rw [hcast, zmodToCircle_intCast]
  push_cast
  rfl

/-- Canonical `[0, 1)` lift `(AddCircle.equivIco 1 0 (zmodToCircle q x)).val` recovers
`x.val / q`. -/
theorem equivIco_zmodToCircle (q : ℕ) [NeZero q] (x : ZMod q) :
    (AddCircle.equivIco (1 : ℝ) 0 (zmodToCircle q x)).val = (x.val : ℝ) / (q : ℝ) := by
  have hq : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hmem : (x.val : ℝ) / (q : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) hq.le, ?_⟩
    rw [zero_add, div_lt_one hq]
    exact_mod_cast ZMod.val_lt x
  have hcoe : (zmodToCircle q x : UnitAddCircle) =
      (((x.val : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle) := rfl
  rw [hcoe]
  exact AddCircle.equivIco_coe_of_mem (p := (1 : ℝ)) (a := (0 : ℝ)) hmem

end ZModCircle

/-! ### 2. Non-coprime-gcd probability and tail bounds -/

section BadEventBounds

/-- Greatest common divisor of the canonical `{0, ..., q - 1}` coordinates of
`a : Fin n → ZMod q`. -/
@[expose] def vecGcd {n q : ℕ} (a : Fin n → ZMod q) : ℕ :=
  Finset.univ.gcd fun i => (a i).val

private theorem dvd_vecGcd_iff {n q p : ℕ} (a : Fin n → ZMod q) :
    p ∣ vecGcd a ↔ ∀ i : Fin n, p ∣ (a i).val := by
  simp [vecGcd, Finset.dvd_gcd_iff]

private theorem not_coprime_vecGcd_iff {n q : ℕ} [NeZero q] (a : Fin n → ZMod q) :
    ¬ Nat.Coprime (vecGcd a) q ↔ ∃ p ∈ q.primeFactors, p ∣ vecGcd a := by
  constructor
  · intro hnot
    have hg : Nat.gcd (vecGcd a) q ≠ 1 := fun h => hnot h
    obtain ⟨p, hp_prime, hpg⟩ := Nat.exists_prime_and_dvd hg
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp_prime, (Nat.dvd_gcd_iff.mp hpg).2, NeZero.ne q⟩,
      (Nat.dvd_gcd_iff.mp hpg).1⟩
  · rintro ⟨p, hp, hpa⟩
    obtain ⟨hp_prime, hpq, _⟩ := Nat.mem_primeFactors.mp hp
    intro hcop
    have hpdvd : p ∣ Nat.gcd (vecGcd a) q := Nat.dvd_gcd hpa hpq
    rw [hcop] at hpdvd
    exact hp_prime.not_dvd_one hpdvd

private theorem card_filter_dvd_vecGcd {n q p : ℕ} [NeZero q] (hp : p.Prime) (hpq : p ∣ q) :
    (Finset.univ.filter fun a : Fin n → ZMod q => p ∣ vecGcd a).card = (q / p) ^ n := by
  let S := Finset.univ.filter fun a : Fin n → ZMod q => p ∣ vecGcd a
  have hmul : p * (q / p) = q := Nat.mul_div_cancel' hpq
  let fwd : S → (Fin n → Fin (q / p)) := fun a i =>
    ⟨(a.val i).val / p, Nat.div_lt_of_lt_mul (by rw [hmul]; exact ZMod.val_lt _)⟩
  let bwd : (Fin n → Fin (q / p)) → S := fun k =>
    ⟨fun i => ((p * (k i).val : ℕ) : ZMod q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      refine (dvd_vecGcd_iff _).mpr fun i => ?_
      have hlt : p * (k i).val < q := by
        calc p * (k i).val < p * (q / p) := Nat.mul_lt_mul_of_pos_left (k i).isLt hp.pos
          _ = q := hmul
      rw [ZMod.val_natCast_of_lt hlt]
      exact dvd_mul_right p _⟩⟩
  have heq : S ≃ (Fin n → Fin (q / p)) :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun a => Subtype.ext (funext fun i => by
        have hmem := (Finset.mem_filter.mp a.property).2
        have hdvd : p ∣ (a.val i).val := (dvd_vecGcd_iff a.val).mp hmem i
        simp only [bwd, fwd, Nat.mul_div_cancel' hdvd, ZMod.natCast_zmod_val])
      right_inv := fun k => funext fun i => Fin.ext (by
        have hlt : p * (k i).val < q := by
          calc p * (k i).val < p * (q / p) := Nat.mul_lt_mul_of_pos_left (k i).isLt hp.pos
            _ = q := hmul
        simp only [fwd, bwd, ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel_left _ hp.pos]) }
  rw [← Fintype.card_coe, Fintype.card_congr heq, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]

/-- Under a uniform `a' : Fin n → ZMod q`, the probability that `vecGcd a'` is not coprime to `q`
is at most `∑ p ∈ q.primeFactors, (p : ℝ)⁻¹ ^ n`
([BrakerskiLangloisPeikertRegevStehle2013], Lemma 4.3 proof). -/
theorem badVec_prob_le_primeFactors (n q : ℕ) [NeZero q] :
    ((PMF.uniformOfFintype (Fin n → ZMod q)).toOuterMeasure
        {a : Fin n → ZMod q | ¬ Nat.Coprime (vecGcd a) q}).toReal ≤
      ∑ p ∈ q.primeFactors, (p : ℝ)⁻¹ ^ n := by
  let S_bad : Finset (Fin n → ZMod q) :=
    Finset.univ.filter fun a => ¬ Nat.Coprime (vecGcd a) q
  have hsub : S_bad ⊆ q.primeFactors.biUnion fun p =>
      Finset.univ.filter fun a : Fin n → ZMod q => p ∣ vecGcd a := by
    intro a ha
    obtain ⟨p, hp, hpa⟩ := (not_coprime_vecGcd_iff a).mp (Finset.mem_filter.mp ha).2
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpa⟩⟩
  have hcard_le : (S_bad.card : ℝ) ≤
      ∑ p ∈ q.primeFactors, ((q / p : ℕ) : ℝ) ^ n := by
    calc (S_bad.card : ℝ)
        ≤ ((q.primeFactors.biUnion fun p =>
              Finset.univ.filter fun a : Fin n → ZMod q => p ∣ vecGcd a).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
      _ ≤ (∑ p ∈ q.primeFactors,
            (Finset.univ.filter fun a : Fin n → ZMod q => p ∣ vecGcd a).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
      _ = ∑ p ∈ q.primeFactors, ((q / p : ℕ) : ℝ) ^ n := by
            refine Finset.sum_congr rfl fun p hp => ?_
            obtain ⟨hp_prime, hpq, _⟩ := Nat.mem_primeFactors.mp hp
            rw [card_filter_dvd_vecGcd hp_prime hpq]
            push_cast
            rfl
  have hprob : ((PMF.uniformOfFintype (Fin n → ZMod q)).toOuterMeasure
      {a : Fin n → ZMod q | ¬ Nat.Coprime (vecGcd a) q}).toReal =
      (S_bad.card : ℝ) / (q : ℝ) ^ n := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ => ne_top_of_le_ne_top (PMF.apply_ne_top _ _)
        (Set.indicator_le_self _ _ _))]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, apply_ite ENNReal.toReal,
      ENNReal.toReal_zero, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin,
      ZMod.card, ENNReal.toReal_inv, Nat.cast_pow,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    simp [S_bad, div_eq_mul_inv]
  rw [hprob, div_le_iff₀ (pow_pos (Nat.cast_pos.mpr (NeZero.pos q)) n)]
  refine hcard_le.trans_eq ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hp_prime, hpq, _⟩ := Nat.mem_primeFactors.mp hp
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  rw [← mul_pow, inv_mul_eq_div, Nat.cast_div hpq hpR]

private theorem sum_Icc_three_inv_pow_le (n M : ℕ) (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Icc 3 M, (k : ℝ)⁻¹ ^ n ≤ (2 : ℝ) ^ (1 - (n : ℤ)) := by
  rcases lt_or_ge M 3 with hM | hM
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    positivity
  have hbound (k : ℕ) (hk : k ∈ Finset.Icc 3 M) :
      (k : ℝ)⁻¹ ^ n ≤ ∫ x in ((k - 1 : ℕ) : ℝ)..(k : ℝ), x ^ (-(n : ℤ)) := by
    have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
    have hhi : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : k - 1 ≤ k)
    have hlo : (2 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k - 1)
    have hmono : ∀ x ∈ Set.Icc ((k - 1 : ℕ) : ℝ) (k : ℝ),
        (k : ℝ)⁻¹ ^ n ≤ x ^ (-(n : ℤ)) := fun x hx => by
      have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) (hlo.trans hx.1)
      rw [_root_.zpow_neg, zpow_natCast, inv_pow]
      exact inv_anti₀ (pow_pos hx_pos _) (pow_le_pow_left₀ hx_pos.le hx.2 _)
    have h0not : (0 : ℝ) ∉ Set.uIcc ((k - 1 : ℕ) : ℝ) (k : ℝ) := by
      rw [Set.uIcc_of_le hhi]
      intro h0
      linarith [h0.1]
    have hint : IntervalIntegrable (fun x : ℝ => x ^ (-(n : ℤ))) volume
        ((k - 1 : ℕ) : ℝ) (k : ℝ) :=
      intervalIntegral.intervalIntegrable_zpow (Or.inr h0not)
    have hconst : (k : ℝ)⁻¹ ^ n = ∫ _ in ((k - 1 : ℕ) : ℝ)..(k : ℝ), ((k : ℝ)⁻¹ ^ n) := by
      simp only [intervalIntegral.integral_const, smul_eq_mul]
      have hlen : (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 := by
        have hk1 : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : k = k - 1 + 1)
        linarith
      rw [hlen, one_mul]
    rw [hconst]
    exact intervalIntegral.integral_mono_on hhi intervalIntegrable_const hint hmono
  have hsum_int :
      (∑ k ∈ Finset.Icc 3 M, ∫ x in ((k - 1 : ℕ) : ℝ)..(k : ℝ), x ^ (-(n : ℤ))) =
        ∫ x in (2 : ℝ)..(M : ℝ), x ^ (-(n : ℤ)) := by
    let g : ℕ → ℝ := fun k => (k : ℝ)
    have hreindex : (Finset.Icc 3 M) = (Finset.Ico 2 M).image (· + 1) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_Ico]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨k - 1, ⟨by omega, by omega⟩, by omega⟩
      · rintro ⟨a, ⟨h1, h2⟩, rfl⟩
        omega
    rw [hreindex, Finset.sum_image fun _ _ _ _ => Nat.succ.inj]
    have heq : (∑ a ∈ Finset.Ico 2 M, ∫ x in ((a + 1 - 1 : ℕ) : ℝ)..((a + 1 : ℕ) : ℝ),
          x ^ (-(n : ℤ))) =
        ∑ a ∈ Finset.Ico 2 M, ∫ x in g a..g (a + 1), x ^ (-(n : ℤ)) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [g]
    rw [heq]
    have h2M : 2 ≤ M := by omega
    have hadj := intervalIntegral.sum_integral_adjacent_intervals_Ico h2M
      (f := fun x : ℝ => x ^ (-(n : ℤ))) (μ := volume) fun a ha => by
        refine intervalIntegral.intervalIntegrable_zpow (Or.inr ?_)
        have hhi : g a ≤ g (a + 1) := by
          dsimp only [g]
          exact_mod_cast Nat.le_succ a
        have ha2 : (2 : ℝ) ≤ g a := by
          dsimp only [g]
          exact_mod_cast ha.1
        rw [Set.uIcc_of_le hhi]
        intro h0
        linarith [h0.1]
    simpa [g] using hadj
  have h2M_le : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 2 ≤ M)
  have h0notM : (0 : ℝ) ∉ Set.uIcc (2 : ℝ) (M : ℝ) := by
    rw [Set.uIcc_of_le h2M_le]
    intro h0
    linarith [h0.1]
  have hne : -(n : ℤ) ≠ -1 := by
    intro heq
    have : n = 1 := by omega
    omega
  have hint_eval := integral_zpow (a := (2 : ℝ)) (b := (M : ℝ)) (n := -(n : ℤ))
    (Or.inr ⟨hne, h0notM⟩)
  have halg :
      ((M : ℝ) ^ (-(n : ℤ) + 1) - (2 : ℝ) ^ (-(n : ℤ) + 1)) / (((-(n : ℤ) : ℤ) : ℝ) + 1) =
        ((2 : ℝ) ^ (1 - (n : ℤ)) - (M : ℝ) ^ (1 - (n : ℤ))) / ((n : ℝ) - 1) := by
    rw [show (-(n : ℤ) + 1 : ℤ) = 1 - (n : ℤ) by ring]
    have hden : (((-(n : ℤ) : ℤ) : ℝ) + 1) = -((n : ℝ) - 1) := by push_cast; ring
    rw [hden, div_neg]
    ring
  have hn1_gt : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  calc ∑ k ∈ Finset.Icc 3 M, (k : ℝ)⁻¹ ^ n
      ≤ ∑ k ∈ Finset.Icc 3 M, ∫ x in ((k - 1 : ℕ) : ℝ)..(k : ℝ), x ^ (-(n : ℤ)) :=
        Finset.sum_le_sum hbound
    _ = ∫ x in (2 : ℝ)..(M : ℝ), x ^ (-(n : ℤ)) := hsum_int
    _ = ((2 : ℝ) ^ (1 - (n : ℤ)) - (M : ℝ) ^ (1 - (n : ℤ))) / ((n : ℝ) - 1) :=
        hint_eval.trans halg
    _ ≤ (2 : ℝ) ^ (1 - (n : ℤ)) / ((n : ℝ) - 1) := by
        have hm0 : (0 : ℝ) ≤ (M : ℝ) ^ (1 - (n : ℤ)) := by positivity
        gcongr
        linarith
    _ ≤ (2 : ℝ) ^ (1 - (n : ℤ)) := div_le_self (by positivity) (by linarith [hn2])

/-- Elementary tail bound for `2 ≤ n`: `∑ p ∈ q.primeFactors, (p : ℝ)⁻¹ ^ n ≤ 2 ^ (-n + 2)`
([BrakerskiLangloisPeikertRegevStehle2013], p. 14). -/
theorem sum_primeFactors_inv_pow_le (n q : ℕ) (hn : 2 ≤ n) :
    ∑ p ∈ q.primeFactors, (p : ℝ)⁻¹ ^ n ≤ (2 : ℝ) ^ (-(n : ℤ) + 2) := by
  let M := max q 2
  have hsub : q.primeFactors ⊆ Finset.Icc 2 M := fun p hp => by
    obtain ⟨hp_prime, hpq, hq0⟩ := Nat.mem_primeFactors.mp hp
    exact Finset.mem_Icc.mpr ⟨hp_prime.two_le,
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) hpq).trans (le_max_left q 2)⟩
  have hsplit : Finset.Icc 2 M = insert 2 (Finset.Icc 3 M) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : 2 ∉ Finset.Icc 3 M := by simp
  calc ∑ p ∈ q.primeFactors, (p : ℝ)⁻¹ ^ n
      ≤ ∑ k ∈ Finset.Icc 2 M, (k : ℝ)⁻¹ ^ n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = (2 : ℝ)⁻¹ ^ n + ∑ k ∈ Finset.Icc 3 M, (k : ℝ)⁻¹ ^ n := by
        rw [hsplit, Finset.sum_insert hnot]
        norm_num
    _ ≤ (2 : ℝ) ^ (-(n : ℤ)) + (2 : ℝ) ^ (1 - (n : ℤ)) := by
        refine add_le_add ?_ (sum_Icc_three_inv_pow_le n M hn)
        rw [inv_pow, ← zpow_natCast, ← _root_.zpow_neg]
    _ = (3 : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) := by
        rw [show (1 - (n : ℤ)) = -(n : ℤ) + 1 by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
          zpow_one]
        ring
    _ ≤ (4 : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) := by
        gcongr
        norm_num
    _ = (2 : ℝ) ^ (-(n : ℤ) + 2) := by
        rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num,
          mul_comm]

end BadEventBounds

/-! ### 3. Matrix completion modulo `q` from a coprime-gcd vector -/

section ModularExtension

private theorem ideal_span_div_gcd_eq_top {n : ℕ} (v : Fin n → ℕ) (r : ℕ)
    (hr : r = Finset.univ.gcd v) (hr0 : r ≠ 0) :
    Ideal.span (Set.range fun i : Fin n => ((v i / r : ℕ) : ℤ)) = ⊤ := by
  obtain ⟨d, hd⟩ := Submodule.IsPrincipal.principal
    (Ideal.span (Set.range fun i : Fin n => ((v i / r : ℕ) : ℤ)))
  have hd_dvd : ∀ i : Fin n, d ∣ ((v i / r : ℕ) : ℤ) := fun i => by
    have hmem : ((v i / r : ℕ) : ℤ) ∈ Ideal.span (Set.range fun j : Fin n => ((v j / r : ℕ) : ℤ)) :=
      Ideal.subset_span ⟨i, rfl⟩
    rw [hd] at hmem
    exact Ideal.mem_span_singleton.mp hmem
  have hd_nat : ∀ i : Fin n, d.natAbs * r ∣ v i := fun i => by
    have hdr : r ∣ v i := hr ▸ Finset.gcd_dvd (Finset.mem_univ i)
    have h1 : d.natAbs ∣ v i / r :=
      Int.ofNat_dvd.mp (Int.natAbs_dvd.mpr (hd_dvd i))
    simpa [Nat.div_mul_cancel hdr] using Nat.mul_dvd_mul_right h1 r
  have hgcd : d.natAbs * r ∣ r := by
    rw [hr]
    exact Finset.dvd_gcd fun i _ => hr ▸ hd_nat i
  have hunit_nat : d.natAbs = 1 := by
    have hpos : 0 < r := Nat.pos_of_ne_zero hr0
    rcases hgcd with ⟨k, hk⟩
    have h1 : d.natAbs * k = 1 := by
      apply Nat.eq_of_mul_eq_mul_left hpos
      nlinarith
    exact Nat.eq_one_of_mul_eq_one_right h1
  have hunit : IsUnit d := Int.natAbs_eq_iff.mp hunit_nat |>.elim
    (fun h => h ▸ isUnit_one) (fun h => h ▸ isUnit_one.neg)
  rw [hd, Ideal.span_singleton_eq_top]
  exact hunit

/-- Any vector `a' : Fin n → ZMod q` (`1 ≤ n`, `NeZero q`) whose coordinate gcd is coprime to `q`
extends to the leftmost column of an invertible matrix `U : Matrix (Fin n) (Fin n) (ZMod q)`
([BrakerskiLangloisPeikertRegevStehle2013], Lemma 4.3 proof). -/
theorem exists_unitDet_firstCol_eq {n q : ℕ} (hn : 1 ≤ n) [NeZero q] (a' : Fin n → ZMod q)
    (hcop : Nat.Coprime (vecGcd a') q) :
    ∃ U : Matrix (Fin n) (Fin n) (ZMod q), IsUnit U.det ∧ ∀ i : Fin n, U i ⟨0, hn⟩ = a' i := by
  by_cases hq1 : q = 1
  · subst hq1
    refine ⟨1, by simp, fun i => Subsingleton.elim _ _⟩
  have hr0 : vecGcd a' ≠ 0 := by
    intro h0
    rw [h0, Nat.coprime_zero_left] at hcop
    exact hq1 hcop
  let v : Fin n → ℤ := fun i => (((a' i).val / vecGcd a' : ℕ) : ℤ)
  have htop : Ideal.span (Set.range v) = ⊤ :=
    ideal_span_div_gcd_eq_top (fun i => (a' i).val) (vecGcd a') rfl hr0
  obtain ⟨M, hM, hcol⟩ :=
    Cslib.Matrix.SmithNormalForm.span_range_eq_top_iff_exists_gl_col hn v |>.mp htop
  let D : Matrix (Fin n) (Fin n) (ZMod q) :=
    Matrix.diagonal fun j : Fin n => if j.val = 0 then (vecGcd a' : ZMod q) else 1
  refine ⟨(M.map Int.cast) * D, ?_, fun i => ?_⟩
  · rw [Matrix.det_mul, show (M.map Int.cast).det = (M.det : ZMod q) from
      ((Int.castRingHom (ZMod q)).map_det M).symm]
    have hM_unit : IsUnit (M.det : ZMod q) := hM.map (Int.castRingHom (ZMod q))
    have hr_unit : IsUnit (vecGcd a' : ZMod q) := (ZMod.isUnit_iff_coprime _ q).mpr hcop
    have hD_det : D.det = (vecGcd a' : ZMod q) := by
      simp only [D, Matrix.det_diagonal]
      rw [Finset.prod_eq_single_of_mem ⟨0, hn⟩ (Finset.mem_univ _)]
      · simp
      · intro j _ hj
        simp [Fin.ext_iff.not.mp hj]
    exact hM_unit.mul (hD_det ▸ hr_unit)
  · simp only [D, Matrix.mul_diagonal, ↓reduceIte, Matrix.map_apply, hcol i, v]
    have hdvd : vecGcd a' ∣ (a' i).val := Finset.gcd_dvd (Finset.mem_univ i)
    norm_cast
    rw [Nat.div_mul_cancel hdvd, ZMod.natCast_zmod_val]

end ModularExtension

/-! ### 4. First-is-errorless LWE and Lemma 4.3 reduction -/

section FirstErrorlessLWE

/-- Single-sample continuous LWE measure on `(Fin n → ZMod q) × UnitAddCircle` with arbitrary
torus error distribution `φ : Measure UnitAddCircle`. -/
@[expose] noncomputable def torusLWELaw {n : ℕ} (q : ℕ) [NeZero q] (s : Fin n → ZMod q)
    (φ : Measure UnitAddCircle) : Measure ((Fin n → ZMod q) × UnitAddCircle) :=
  ((PMF.uniformOfFintype (Fin n → ZMod q)).toMeasure.prod φ).map
    fun p => (p.1, zmodToCircle q (p.1 ⬝ᵥ s) + p.2)

private theorem measurable_torusLWE_map {n : ℕ} (q : ℕ) [NeZero q] (s : Fin n → ZMod q) :
    Measurable fun p : (Fin n → ZMod q) × UnitAddCircle =>
      (p.1, zmodToCircle q (p.1 ⬝ᵥ s) + p.2) :=
  measurable_fst.prodMk
    (((measurable_of_countable fun a => zmodToCircle q (a ⬝ᵥ s)).comp measurable_fst).add
      measurable_snd)

instance isProbabilityMeasure_torusLWELaw {n : ℕ} (q : ℕ) [NeZero q] (s : Fin n → ZMod q)
    (φ : Measure UnitAddCircle) [IsProbabilityMeasure φ] :
    IsProbabilityMeasure (torusLWELaw q s φ) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_torusLWE_map q s).aemeasurable).mpr
    inferInstance

/-- `torusLWELaw q s (torusGaussian β)` coincides identically with `torusLWEMeasure q s β`. -/
theorem torusLWELaw_torusGaussian_eq {n : ℕ} (q : ℕ) [NeZero q] (s : Fin n → ZMod q) (β : ℝ) :
    torusLWELaw q s (torusGaussian β) = torusLWEMeasure q s β := by
  unfold torusLWELaw torusLWEMeasure
  have heq : (fun p : (Fin n → ZMod q) × UnitAddCircle =>
      (p.1, zmodToCircle q (p.1 ⬝ᵥ s) + p.2)) =
      (fun p : (Fin n → ZMod q) × UnitAddCircle =>
        (p.1, ((((∑ i, (p.1 i).val * (s i).val : ℕ) : ℝ) / q : ℝ) : UnitAddCircle) + p.2)) := by
    funext p
    simp [zmodToCircle_dotProduct]
  rw [heq]

/-- Uniform distribution on the errorless first sample `T_q^n × T_q`. -/
@[expose] noncomputable def firstErrorlessFirstUnif (n q : ℕ) [NeZero q] :
    Measure ((Fin n → ZMod q) × UnitAddCircle) :=
  (PMF.uniformOfFintype (Fin n → ZMod q)).toMeasure.prod
    ((PMF.uniformOfFintype (ZMod q)).toMeasure.map (zmodToCircle q))

instance isProbabilityMeasure_firstErrorlessFirstUnif (n q : ℕ) [NeZero q] :
    IsProbabilityMeasure (firstErrorlessFirstUnif n q) := by
  unfold firstErrorlessFirstUnif
  have _ : IsProbabilityMeasure
      ((PMF.uniformOfFintype (ZMod q)).toMeasure.map (zmodToCircle q)) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_of_countable (zmodToCircle q)).aemeasurable).mpr inferInstance
  infer_instance

/-- **Definition 4.2** ([BrakerskiLangloisPeikertRegevStehle2013], p. 13), uniform scenario:
one uniform sample in `T_q^n × T_q` paired with `m` independent uniform samples in `T_q^n × T`. -/
@[expose] noncomputable def firstErrorlessUnif (n m q : ℕ) [NeZero q] :
    Measure (((Fin n → ZMod q) × UnitAddCircle) × (Fin m → (Fin n → ZMod q) × UnitAddCircle)) :=
  (firstErrorlessFirstUnif n q).prod (Measure.pi fun _ : Fin m => unifTorusMeasure n q)

instance isProbabilityMeasure_firstErrorlessUnif (n m q : ℕ) [NeZero q] :
    IsProbabilityMeasure (firstErrorlessUnif n m q) := by
  have _ := isProbabilityMeasure_volume_unitAddCircle
  unfold firstErrorlessUnif
  infer_instance

/-- **Definition 4.2** ([BrakerskiLangloisPeikertRegevStehle2013], p. 13), fixed-secret scenario:
one errorless sample from `torusLWELaw q s (Measure.dirac 0)` paired with `m` independent noisy
samples from `torusLWELaw q s φ`. -/
@[expose] noncomputable def firstErrorlessReal {n : ℕ} (m q : ℕ) [NeZero q]
    (s : Fin n → ZMod q) (φ : Measure UnitAddCircle) :
    Measure (((Fin n → ZMod q) × UnitAddCircle) × (Fin m → (Fin n → ZMod q) × UnitAddCircle)) :=
  (torusLWELaw q s (Measure.dirac 0)).prod (Measure.pi fun _ : Fin m => torusLWELaw q s φ)

instance isProbabilityMeasure_firstErrorlessReal {n : ℕ} (m q : ℕ) [NeZero q]
    (s : Fin n → ZMod q) (φ : Measure UnitAddCircle) [IsProbabilityMeasure φ] :
    IsProbabilityMeasure (firstErrorlessReal m q s φ) := by
  unfold firstErrorlessReal
  infer_instance

/-- **Definition 4.2** ([BrakerskiLangloisPeikertRegevStehle2013], p. 13), average-secret real
scenario: first-is-errorless LWE with uniformly random secret `s ← Uniform(Fin n → ZMod q)`. -/
@[expose] noncomputable def firstErrorlessRealAvg (n m q : ℕ) [NeZero q]
    (φ : Measure UnitAddCircle) :
    Measure (((Fin n → ZMod q) × UnitAddCircle) × (Fin m → (Fin n → ZMod q) × UnitAddCircle)) :=
  (PMF.uniformOfFintype (Fin n → ZMod q)).toMeasure.bind fun s => firstErrorlessReal m q s φ

/-- `m`-sample LWE uniform baseline on `Fin m → (Fin k → ZMod q) × UnitAddCircle`. -/
@[expose] noncomputable def lweUnif (k m q : ℕ) [NeZero q] :
    Measure (Fin m → (Fin k → ZMod q) × UnitAddCircle) :=
  Measure.pi fun _ : Fin m => unifTorusMeasure k q

instance isProbabilityMeasure_lweUnif (k m q : ℕ) [NeZero q] :
    IsProbabilityMeasure (lweUnif k m q) := by
  have _ := isProbabilityMeasure_volume_unitAddCircle
  unfold lweUnif
  infer_instance

/-- `m`-sample LWE real distribution with uniformly random secret `s ← Uniform(Fin k → ZMod q)`. -/
@[expose] noncomputable def lweRealAvg (k m q : ℕ) [NeZero q] (φ : Measure UnitAddCircle) :
    Measure (Fin m → (Fin k → ZMod q) × UnitAddCircle) :=
  (PMF.uniformOfFintype (Fin k → ZMod q)).toMeasure.bind fun s =>
    Measure.pi fun _ : Fin m => torusLWELaw q s φ

/-- Packed `Fin m`-tuple uniform first-is-errorless LWE distribution (`1 ≤ m`): coordinate `0` lies
in `T_q^n × T_q` and coordinates `1..m-1` lie in `T_q^n × T`. -/
@[expose] noncomputable def firstErrorlessUnifVec (n m q : ℕ) [NeZero q] [NeZero m] :
    Measure (Fin m → (Fin n → ZMod q) × UnitAddCircle) :=
  (firstErrorlessUnif n (m - 1) q).map fun p =>
    fun j => if hj : j.val = 0 then p.fst else p.snd ⟨j.val - 1, by
      have hm := Nat.pos_of_ne_zero (NeZero.ne m)
      omega⟩

/-- Packed `Fin m`-tuple fixed-secret first-is-errorless LWE distribution (`1 ≤ m`): coordinate `0`
is errorless and coordinates `1..m-1` carry error `φ`. -/
@[expose] noncomputable def firstErrorlessRealVec {n : ℕ} (m q : ℕ) [NeZero q] [NeZero m]
    (s : Fin n → ZMod q) (φ : Measure UnitAddCircle) :
    Measure (Fin m → (Fin n → ZMod q) × UnitAddCircle) :=
  (firstErrorlessReal (m - 1) q s φ).map fun p =>
    fun j => if hj : j.val = 0 then p.fst else p.snd ⟨j.val - 1, by
      have hm := Nat.pos_of_ne_zero (NeZero.ne m)
      omega⟩

private theorem measurable_packFirstErrorless (n m q : ℕ) [NeZero m] :
    Measurable fun p : ((Fin n → ZMod q) × UnitAddCircle) ×
        (Fin (m - 1) → (Fin n → ZMod q) × UnitAddCircle) =>
      (fun j : Fin m => if hj : j.val = 0 then p.fst else p.snd ⟨j.val - 1, by
        have hm := Nat.pos_of_ne_zero (NeZero.ne m)
        omega⟩) := by
  refine Measurable.of_eval fun j => ?_
  by_cases hj : j.val = 0
  · simp only [hj, ↓reduceDIte]
    exact measurable_fst
  · simp only [hj, ↓reduceDIte]
    exact (measurable_pi_apply _).comp measurable_snd

instance isProbabilityMeasure_firstErrorlessUnifVec (n m q : ℕ) [NeZero q] [NeZero m] :
    IsProbabilityMeasure (firstErrorlessUnifVec n m q) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_packFirstErrorless n m q).aemeasurable).mpr inferInstance

instance isProbabilityMeasure_firstErrorlessRealVec {n : ℕ} (m q : ℕ) [NeZero q] [NeZero m]
    (s : Fin n → ZMod q) (φ : Measure UnitAddCircle) [IsProbabilityMeasure φ] :
    IsProbabilityMeasure (firstErrorlessRealVec m q s φ) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_packFirstErrorless n m q).aemeasurable).mpr inferInstance

/-- Conditional uniform first-is-errorless LWE distribution given first coefficient vector
`a'`. -/
@[expose] noncomputable def firstErrorlessUnifAt {k : ℕ} (m q : ℕ) [NeZero q]
    (a' : Fin (k + 1) → ZMod q) :
    Measure (((Fin (k + 1) → ZMod q) × UnitAddCircle) ×
      (Fin m → (Fin (k + 1) → ZMod q) × UnitAddCircle)) :=
  ((PMF.uniformOfFintype (ZMod q)).toMeasure.map (fun s₀ => (a', zmodToCircle q s₀))).prod
    (Measure.pi fun _ : Fin m => unifTorusMeasure (k + 1) q)

/-- Conditional real first-is-errorless LWE distribution given first coefficient vector `a'`. -/
@[expose] noncomputable def firstErrorlessRealAvgAt {k : ℕ} (m q : ℕ) [NeZero q]
    (φ : Measure UnitAddCircle) (a' : Fin (k + 1) → ZMod q) :
    Measure (((Fin (k + 1) → ZMod q) × UnitAddCircle) ×
      (Fin m → (Fin (k + 1) → ZMod q) × UnitAddCircle)) :=
  (PMF.uniformOfFintype (Fin (k + 1) → ZMod q)).toMeasure.bind fun s' =>
    (Measure.dirac (a', zmodToCircle q (a' ⬝ᵥ s'))).prod
      (Measure.pi fun _ : Fin m => torusLWELaw q s' φ)

private theorem isProbabilityMeasure_firstErrorlessUnifAt {k : ℕ} (m q : ℕ) [NeZero q]
    (a' : Fin (k + 1) → ZMod q) :
    IsProbabilityMeasure (firstErrorlessUnifAt m q a') := by
  have _ := isProbabilityMeasure_volume_unitAddCircle
  unfold firstErrorlessUnifAt
  have _ : IsProbabilityMeasure
      ((PMF.uniformOfFintype (ZMod q)).toMeasure.map (fun s₀ => (a', zmodToCircle q s₀))) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_of_countable (fun s₀ => (a', zmodToCircle q s₀))).aemeasurable).mpr inferInstance
  infer_instance

private theorem isProbabilityMeasure_firstErrorlessRealAvgAt {k : ℕ} (m q : ℕ) [NeZero q]
    (φ : Measure UnitAddCircle) [IsProbabilityMeasure φ] (a' : Fin (k + 1) → ZMod q) :
    IsProbabilityMeasure (firstErrorlessRealAvgAt m q φ a') := by
  have hm : Measurable fun s' : Fin (k + 1) → ZMod q =>
      (Measure.dirac (a', zmodToCircle q (a' ⬝ᵥ s'))).prod
        (Measure.pi fun _ : Fin m => torusLWELaw q s' φ) :=
    Measure.measurable_of_measurable_coe _ fun _ _ => measurable_of_countable _
  constructor
  rw [firstErrorlessRealAvgAt, Measure.bind_apply MeasurableSet.univ hm.aemeasurable]
  simp

/-- Lemma 4.3 deterministic sample transformation given invertible matrix `U` with first column
`a'`, scalar secret coordinate `s₀`, and random shift vector `d : Fin m → ZMod q`. -/
@[expose] noncomputable def firstErrorlessTransform {k m q : ℕ} [NeZero q]
    (U : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q)) (a' : Fin (k + 1) → ZMod q) (s₀ : ZMod q)
    (d : Fin m → ZMod q) (xs : Fin m → (Fin k → ZMod q) × UnitAddCircle) :
    ((Fin (k + 1) → ZMod q) × UnitAddCircle) ×
      (Fin m → (Fin (k + 1) → ZMod q) × UnitAddCircle) :=
  ((a', zmodToCircle q s₀), fun i => (U *ᵥ Fin.cons (d i) (xs i).1,
    (xs i).2 + zmodToCircle q (s₀ * d i)))

/-- Randomized transformation kernel given `U` and `a'`: draws `s₀ ← ZMod q` and
`d ← Fin m → ZMod q` uniformly and applies `firstErrorlessTransform U a' s₀ d`. -/
@[expose] noncomputable def firstErrorlessRedKernel {k m q : ℕ} [NeZero q]
    (U : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q)) (a' : Fin (k + 1) → ZMod q)
    (xs : Fin m → (Fin k → ZMod q) × UnitAddCircle) :
    Measure (((Fin (k + 1) → ZMod q) × UnitAddCircle) ×
      (Fin m → (Fin (k + 1) → ZMod q) × UnitAddCircle)) :=
  ((PMF.uniformOfFintype (ZMod q)).toMeasure.prod
      (PMF.uniformOfFintype (Fin m → ZMod q)).toMeasure).map
    fun sd => firstErrorlessTransform U a' sd.1 sd.2 xs

private theorem measurable_firstErrorlessTransform {k m q : ℕ} [NeZero q]
    (U : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q)) (a' : Fin (k + 1) → ZMod q) :
    Measurable fun p : (ZMod q × (Fin m → ZMod q)) ×
        (Fin m → (Fin k → ZMod q) × UnitAddCircle) =>
      firstErrorlessTransform U a' p.fst.fst p.fst.snd p.snd := by
  refine Measurable.prodMk ?_ (Measurable.of_eval fun i => ?_)
  · exact measurable_const.prodMk
      ((measurable_of_countable (zmodToCircle q)).comp (measurable_fst.comp measurable_fst))
  · let disc : (ZMod q × (Fin m → ZMod q)) × (Fin m → (Fin k → ZMod q) × UnitAddCircle) →
        ZMod q × ZMod q × (Fin k → ZMod q) :=
      fun p => (p.fst.fst, p.fst.snd i, (p.snd i).1)
    have hdisc : Measurable disc :=
      (measurable_fst.comp measurable_fst).prodMk
        (((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).prodMk
          (measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)))
    have h1 : (fun p : (ZMod q × (Fin m → ZMod q)) ×
          (Fin m → (Fin k → ZMod q) × UnitAddCircle) =>
        U *ᵥ Fin.cons (p.fst.snd i) (p.snd i).1) =
        (fun x : ZMod q × ZMod q × (Fin k → ZMod q) => U *ᵥ Fin.cons x.2.1 x.2.2) ∘ disc := rfl
    have h2 : (fun p : (ZMod q × (Fin m → ZMod q)) ×
          (Fin m → (Fin k → ZMod q) × UnitAddCircle) =>
        (p.snd i).2 + zmodToCircle q (p.fst.fst * p.fst.snd i)) = fun p =>
        (p.snd i).2 + ((fun x : ZMod q × ZMod q × (Fin k → ZMod q) =>
          zmodToCircle q (x.fst * x.snd.1)) (disc p)) := rfl
    refine Measurable.prodMk ?_ ?_
    · rw [h1]
      exact (measurable_of_countable _).comp hdisc
    · rw [h2]
      exact (measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd)).add
        ((measurable_of_countable fun x : ZMod q × ZMod q × (Fin k → ZMod q) =>
          zmodToCircle q (x.fst * x.snd.1)).comp hdisc)

private theorem measurable_firstErrorlessRedKernel {k m q : ℕ} [NeZero q]
    (U : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q)) (a' : Fin (k + 1) → ZMod q) :
    Measurable (firstErrorlessRedKernel U a' (k := k) (m := m)) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  let μsd : Measure (ZMod q × (Fin m → ZMod q)) :=
    (PMF.uniformOfFintype (ZMod q)).toMeasure.prod (PMF.uniformOfFintype (Fin m → ZMod q)).toMeasure
  have heq : (fun xs : Fin m → (Fin k → ZMod q) × UnitAddCircle =>
      firstErrorlessRedKernel U a' xs s) =
      fun xs => μsd {sd | firstErrorlessTransform U a' sd.1 sd.2 xs ∈ s} := by
    funext xs
    have hmt : Measurable fun sd : ZMod q × (Fin m → ZMod q) =>
        firstErrorlessTransform U a' sd.1 sd.2 xs :=
      (measurable_firstErrorlessTransform U a').comp (measurable_id.prodMk measurable_const)
    rw [firstErrorlessRedKernel, Measure.map_apply hmt hs]
    rfl
  rw [heq]
  exact measurable_measure_prodMk_right ((measurable_firstErrorlessTransform U a') hs)

private theorem isProbabilityMeasure_firstErrorlessRedKernel {k m q : ℕ} [NeZero q]
    (U : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q)) (a' : Fin (k + 1) → ZMod q)
    (xs : Fin m → (Fin k → ZMod q) × UnitAddCircle) :
    IsProbabilityMeasure (firstErrorlessRedKernel U a' xs) := by
  unfold firstErrorlessRedKernel
  have hmt : Measurable fun sd : ZMod q × (Fin m → ZMod q) =>
      firstErrorlessTransform U a' sd.1 sd.2 xs :=
    (measurable_firstErrorlessTransform U a').comp (measurable_id.prodMk measurable_const)
  exact (Measure.isProbabilityMeasure_map_iff hmt.aemeasurable).mpr inferInstance

private def consMulEquiv {k q : ℕ} (U : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q))
    (hU : IsUnit U.det) :
    (ZMod q × (Fin k → ZMod q)) ≃ (Fin (k + 1) → ZMod q) :=
  let e1 : (ZMod q × (Fin k → ZMod q)) ≃ (Fin (k + 1) → ZMod q) :=
    { toFun := fun p => Fin.cons p.fst p.snd
      invFun := fun v => (v 0, Fin.tail v)
      left_inv := fun ⟨_, _⟩ => Prod.ext rfl (by ext i; rfl)
      right_inv := fun v => Fin.cons_self_tail v }
  let e2 : (Fin (k + 1) → ZMod q) ≃ (Fin (k + 1) → ZMod q) :=
    { toFun := (U *ᵥ ·)
      invFun := (U⁻¹ *ᵥ ·)
      left_inv := fun x => by
        dsimp only
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul U hU, Matrix.one_mulVec]
      right_inv := fun x => by
        dsimp only
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv U hU, Matrix.one_mulVec] }
  e1.trans e2

private def secretEquiv {k q : ℕ} (U : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q))
    (hU : IsUnit U.det) :
    (ZMod q × (Fin k → ZMod q)) ≃ (Fin (k + 1) → ZMod q) :=
  let e1 : (ZMod q × (Fin k → ZMod q)) ≃ (Fin (k + 1) → ZMod q) :=
    { toFun := fun p => Fin.cons p.fst p.snd
      invFun := fun v => (v 0, Fin.tail v)
      left_inv := fun ⟨_, _⟩ => Prod.ext rfl (by ext i; rfl)
      right_inv := fun v => Fin.cons_self_tail v }
  let e2 : (Fin (k + 1) → ZMod q) ≃ (Fin (k + 1) → ZMod q) :=
    { toFun := (U⁻¹ᵀ *ᵥ ·)
      invFun := (Uᵀ *ᵥ ·)
      left_inv := fun x => by
        dsimp only
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul U hU,
          Matrix.transpose_one, Matrix.one_mulVec]
      right_inv := fun x => by
        dsimp only
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv U hU,
          Matrix.transpose_one, Matrix.one_mulVec] }
  e1.trans e2

private theorem transpose_mulVec_secretEquiv {k q : ℕ}
    (U : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q)) (hU : IsUnit U.det)
    (s₀ : ZMod q) (s : Fin k → ZMod q) :
    Uᵀ *ᵥ secretEquiv U hU (s₀, s) = Fin.cons s₀ s := by
  have h := (secretEquiv U hU).symm_apply_apply (s₀, s)
  change ((Uᵀ *ᵥ secretEquiv U hU (s₀, s)) 0,
    Fin.tail (Uᵀ *ᵥ secretEquiv U hU (s₀, s))) = (s₀, s) at h
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact congrArg Prod.fst h
  · exact congrFun (congrArg Prod.snd h) j

private theorem uniformOfFintype_prod_apply_cons {k q : ℕ} [NeZero q]
    (U : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q)) (hU : IsUnit U.det)
    (p : ZMod q × (Fin k → ZMod q)) :
    (PMF.uniformOfFintype (ZMod q)) p.fst * (PMF.uniformOfFintype (Fin k → ZMod q)) p.snd =
      (PMF.uniformOfFintype (Fin (k + 1) → ZMod q)) (consMulEquiv U hU p) := by
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    pow_succ, Nat.cast_mul]
  rw [ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)),
    mul_comm]

private theorem uniformOfFintype_prod_apply_secret {k q : ℕ} [NeZero q]
    (U : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q)) (hU : IsUnit U.det)
    (p : ZMod q × (Fin k → ZMod q)) :
    (PMF.uniformOfFintype (Fin k → ZMod q)) p.snd * (PMF.uniformOfFintype (ZMod q)) p.fst =
      (PMF.uniformOfFintype (Fin (k + 1) → ZMod q)) (secretEquiv U hU p) := by
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    pow_succ, Nat.cast_mul]
  rw [ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]

private theorem singleTransform_unif {k q : ℕ} [NeZero q]
    (U : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q)) (hU : IsUnit U.det) (s₀ : ZMod q) :
    ((PMF.uniformOfFintype (ZMod q)).toMeasure.prod (unifTorusMeasure k q)).map
      (fun p : ZMod q × ((Fin k → ZMod q) × UnitAddCircle) =>
        (U *ᵥ Fin.cons p.fst p.snd.1, p.snd.2 + zmodToCircle q (s₀ * p.fst))) =
      unifTorusMeasure (k + 1) q := by
  have _ := isProbabilityMeasure_volume_unitAddCircle
  have _ := isProbabilityMeasure_unifTorusMeasure (n := k) (q := q)
  have hm : Measurable fun p : ZMod q × ((Fin k → ZMod q) × UnitAddCircle) =>
      (U *ᵥ Fin.cons p.fst p.snd.1, p.snd.2 + zmodToCircle q (s₀ * p.fst)) :=
    ((measurable_of_countable fun x : ZMod q × (Fin k → ZMod q) => U *ᵥ Fin.cons x.fst x.snd).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      ((measurable_snd.comp measurable_snd).add
        ((measurable_of_countable fun d : ZMod q => zmodToCircle q (s₀ * d)).comp measurable_fst))
  ext s hs
  rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs),
    PMF.lintegral_toMeasure _ (measurable_measure_prodMk_left (hm hs)), tsum_fintype]
  have hrow (d : ZMod q) :
      (unifTorusMeasure k q) {p : (Fin k → ZMod q) × UnitAddCircle |
          (U *ᵥ Fin.cons d p.fst, p.snd + zmodToCircle q (s₀ * d)) ∈ s} =
        ∑ a : Fin k → ZMod q, (PMF.uniformOfFintype (Fin k → ZMod q)) a *
          (volume : Measure UnitAddCircle) {b | (U *ᵥ Fin.cons d a, b) ∈ s} := by
    have hm_slice : MeasurableSet {p : (Fin k → ZMod q) × UnitAddCircle |
        (U *ᵥ Fin.cons d p.fst, p.snd + zmodToCircle q (s₀ * d)) ∈ s} :=
      hm hs |>.preimage (measurable_const.prodMk measurable_id)
    rw [unifTorusMeasure, Measure.prod_apply hm_slice,
      PMF.lintegral_toMeasure _ (measurable_measure_prodMk_left hm_slice), tsum_fintype]
    refine Finset.sum_congr rfl fun a _ => congrArg _ ?_
    exact measure_preimage_add_right (volume : Measure UnitAddCircle)
      (zmodToCircle q (s₀ * d)) {b | (U *ᵥ Fin.cons d a, b) ∈ s}
  calc ∑ d : ZMod q, (PMF.uniformOfFintype (ZMod q)) d *
        (unifTorusMeasure k q) {p : (Fin k → ZMod q) × UnitAddCircle |
          (U *ᵥ Fin.cons d p.fst, p.snd + zmodToCircle q (s₀ * d)) ∈ s}
      = ∑ d : ZMod q, ∑ a : Fin k → ZMod q,
          ((PMF.uniformOfFintype (ZMod q)) d * (PMF.uniformOfFintype (Fin k → ZMod q)) a) *
            (volume : Measure UnitAddCircle) {b | (U *ᵥ Fin.cons d a, b) ∈ s} := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [hrow d, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => (mul_assoc _ _ _).symm
    _ = ∑ p : ZMod q × (Fin k → ZMod q),
        ((PMF.uniformOfFintype (ZMod q)) p.fst * (PMF.uniformOfFintype (Fin k → ZMod q)) p.snd) *
          (volume : Measure UnitAddCircle) {b | (consMulEquiv U hU p, b) ∈ s} := by
        exact (Fintype.sum_prod_type fun p : ZMod q × (Fin k → ZMod q) =>
          ((PMF.uniformOfFintype (ZMod q)) p.fst * (PMF.uniformOfFintype (Fin k → ZMod q)) p.snd) *
            (volume : Measure UnitAddCircle) {b | (consMulEquiv U hU p, b) ∈ s}).symm
    _ = ∑ a' : Fin (k + 1) → ZMod q, (PMF.uniformOfFintype (Fin (k + 1) → ZMod q)) a' *
        (volume : Measure UnitAddCircle) {b | (a', b) ∈ s} := by
        refine Fintype.sum_equiv (consMulEquiv U hU) _ _ fun p => ?_
        rw [uniformOfFintype_prod_apply_cons U hU p]
    _ = unifTorusMeasure (k + 1) q s := by
        rw [unifTorusMeasure, Measure.prod_apply hs,
          PMF.lintegral_toMeasure _ (measurable_measure_prodMk_left hs), tsum_fintype]
        rfl

private theorem singleTransform_real {k q : ℕ} [NeZero q]
    (U : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q)) (hU : IsUnit U.det)
    (φ : Measure UnitAddCircle) [IsProbabilityMeasure φ] (s₀ : ZMod q) (s : Fin k → ZMod q)
    (s' : Fin (k + 1) → ZMod q) (hs' : Uᵀ *ᵥ s' = Fin.cons s₀ s) :
    ((PMF.uniformOfFintype (ZMod q)).toMeasure.prod (torusLWELaw q s φ)).map
      (fun p : ZMod q × ((Fin k → ZMod q) × UnitAddCircle) =>
        (U *ᵥ Fin.cons p.fst p.snd.1, p.snd.2 + zmodToCircle q (s₀ * p.fst))) =
      torusLWELaw q s' φ := by
  have hm : Measurable fun p : ZMod q × ((Fin k → ZMod q) × UnitAddCircle) =>
      (U *ᵥ Fin.cons p.fst p.snd.1, p.snd.2 + zmodToCircle q (s₀ * p.fst)) :=
    ((measurable_of_countable fun x : ZMod q × (Fin k → ZMod q) => U *ᵥ Fin.cons x.fst x.snd).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      ((measurable_snd.comp measurable_snd).add
        ((measurable_of_countable fun d : ZMod q => zmodToCircle q (s₀ * d)).comp measurable_fst))
  have hdot (d : ZMod q) (a : Fin k → ZMod q) :
      zmodToCircle q (a ⬝ᵥ s) + zmodToCircle q (s₀ * d) =
        zmodToCircle q ((U *ᵥ Fin.cons d a) ⬝ᵥ s') := by
    rw [← map_add]
    congr 1
    have heq : (U *ᵥ Fin.cons d a) ⬝ᵥ s' = (Fin.cons d a) ⬝ᵥ (Uᵀ *ᵥ s') := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [heq, hs']
    simp only [dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    ring
  ext S hS
  rw [Measure.map_apply hm hS, Measure.prod_apply (hm hS),
    PMF.lintegral_toMeasure _ (measurable_measure_prodMk_left (hm hS)), tsum_fintype]
  have hrow (d : ZMod q) :
      (torusLWELaw q s φ) {p : (Fin k → ZMod q) × UnitAddCircle |
          (U *ᵥ Fin.cons d p.fst, p.snd + zmodToCircle q (s₀ * d)) ∈ S} =
        ∑ a : Fin k → ZMod q, (PMF.uniformOfFintype (Fin k → ZMod q)) a *
          φ {e | (U *ᵥ Fin.cons d a, zmodToCircle q ((U *ᵥ Fin.cons d a) ⬝ᵥ s') + e) ∈ S} := by
    let Tset : Set ((Fin k → ZMod q) × UnitAddCircle) :=
      {p | (U *ᵥ Fin.cons d p.fst, p.snd + zmodToCircle q (s₀ * d)) ∈ S}
    have hT : MeasurableSet Tset := hm hS |>.preimage (measurable_const.prodMk measurable_id)
    rw [torusLWELaw, Measure.map_apply (measurable_torusLWE_map q s) hT,
      Measure.prod_apply ((measurable_torusLWE_map q s) hT),
      PMF.lintegral_toMeasure _ (measurable_measure_prodMk_left ((measurable_torusLWE_map q s) hT)),
      tsum_fintype]
    refine Finset.sum_congr rfl fun a _ => congrArg _ (congrArg φ ?_)
    ext e
    change (U *ᵥ Fin.cons d a, (zmodToCircle q (a ⬝ᵥ s) + e) + zmodToCircle q (s₀ * d)) ∈ S ↔
      (U *ᵥ Fin.cons d a, zmodToCircle q ((U *ᵥ Fin.cons d a) ⬝ᵥ s') + e) ∈ S
    rw [add_right_comm, hdot d a]
  calc ∑ d : ZMod q, (PMF.uniformOfFintype (ZMod q)) d *
        (torusLWELaw q s φ) {p : (Fin k → ZMod q) × UnitAddCircle |
          (U *ᵥ Fin.cons d p.fst, p.snd + zmodToCircle q (s₀ * d)) ∈ S}
      = ∑ d : ZMod q, ∑ a : Fin k → ZMod q,
          ((PMF.uniformOfFintype (ZMod q)) d * (PMF.uniformOfFintype (Fin k → ZMod q)) a) *
            φ {e | (U *ᵥ Fin.cons d a, zmodToCircle q ((U *ᵥ Fin.cons d a) ⬝ᵥ s') + e) ∈ S} := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [hrow d, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => (mul_assoc _ _ _).symm
    _ = ∑ p : ZMod q × (Fin k → ZMod q),
        ((PMF.uniformOfFintype (ZMod q)) p.fst * (PMF.uniformOfFintype (Fin k → ZMod q)) p.snd) *
          φ {e | (consMulEquiv U hU p, zmodToCircle q (consMulEquiv U hU p ⬝ᵥ s') + e) ∈ S} := by
        exact (Fintype.sum_prod_type fun p : ZMod q × (Fin k → ZMod q) =>
          ((PMF.uniformOfFintype (ZMod q)) p.fst * (PMF.uniformOfFintype (Fin k → ZMod q)) p.snd) *
            φ {e | (consMulEquiv U hU p,
              zmodToCircle q (consMulEquiv U hU p ⬝ᵥ s') + e) ∈ S}).symm
    _ = ∑ a' : Fin (k + 1) → ZMod q, (PMF.uniformOfFintype (Fin (k + 1) → ZMod q)) a' *
        φ {e | (a', zmodToCircle q (a' ⬝ᵥ s') + e) ∈ S} := by
        refine Fintype.sum_equiv (consMulEquiv U hU) _ _ fun p => ?_
        rw [uniformOfFintype_prod_apply_cons U hU p]
    _ = torusLWELaw q s' φ S := by
        rw [torusLWELaw, Measure.map_apply (measurable_torusLWE_map q s') hS,
          Measure.prod_apply ((measurable_torusLWE_map q s') hS),
          PMF.lintegral_toMeasure _
            (measurable_measure_prodMk_left ((measurable_torusLWE_map q s') hS)),
          tsum_fintype]
        rfl

private theorem pi_prod_map_apply {m : ℕ} {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Fin m → Measure α) (ν : Fin m → Measure β)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (f : Fin m → α × β → γ) (hf : ∀ i, Measurable (f i)) :
    ((Measure.pi μ).prod (Measure.pi ν)).map (fun p i => f i (p.fst i, p.snd i)) =
      Measure.pi fun i => ((μ i).prod (ν i)).map (f i) := by
  let e : (Fin m → α × β) ≃ ((Fin m → α) × (Fin m → β)) :=
    (MeasurableEquiv.arrowProdEquivProdArrow α β (Fin m)).toEquiv
  have hm_e : Measurable e.symm :=
    (MeasurableEquiv.arrowProdEquivProdArrow α β (Fin m)).symm.measurable
  have hpi : ((Measure.pi μ).prod (Measure.pi ν)).map e.symm =
      Measure.pi fun i => (μ i).prod (ν i) :=
    (measurePreserving_arrowProdEquivProdArrow α β (Fin m) μ ν).symm.map_eq
  have hm_f : Measurable fun x : Fin m → α × β => fun i => f i (x i) :=
    Measurable.of_eval fun i => (hf i).comp (measurable_pi_apply i)
  have hcomp : (fun p : (Fin m → α) × (Fin m → β) => fun i => f i (p.fst i, p.snd i)) =
      (fun x i => f i (x i)) ∘ e.symm := rfl
  rw [hcomp, ← Measure.map_map hm_f hm_e, hpi, Measure.pi_map_pi fun i => (hf i).aemeasurable]

private theorem pi_uniform_eq {m : ℕ} {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] :
    (Measure.pi fun _ : Fin m => (PMF.uniformOfFintype α).toMeasure) =
      (PMF.uniformOfFintype (Fin m → α)).toMeasure := by
  rw [← PMF.pi_uniformOfFintype, PMF.toMeasure_pi]

private theorem finset_sum_measure_apply {ι X : Type*} [MeasurableSpace X]
    (s : Finset ι) (μ : ι → Measure X) (S : Set X) :
    (∑ i ∈ s, μ i) S = ∑ i ∈ s, μ i S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private theorem bind_redKernel_eq_sum {k m q : ℕ} [NeZero q]
    (μ : Measure (Fin m → (Fin k → ZMod q) × UnitAddCircle)) [IsProbabilityMeasure μ]
    (U : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q)) (a' : Fin (k + 1) → ZMod q) :
    μ.bind (firstErrorlessRedKernel U a') =
      ∑ s₀ : ZMod q, ((PMF.uniformOfFintype (ZMod q)) s₀) •
        (((PMF.uniformOfFintype (Fin m → ZMod q)).toMeasure.prod μ).map
          fun p => firstErrorlessTransform U a' s₀ p.fst p.snd) := by
  let μd := (PMF.uniformOfFintype (Fin m → ZMod q)).toMeasure
  have hm_all := measurable_firstErrorlessTransform (k := k) (m := m) U a'
  ext S hS
  rw [Measure.bind_apply hS (measurable_firstErrorlessRedKernel U a').aemeasurable]
  rw [finset_sum_measure_apply]
  have heq (xs : Fin m → (Fin k → ZMod q) × UnitAddCircle) :
      firstErrorlessRedKernel U a' xs S =
        ∑ s₀ : ZMod q, (PMF.uniformOfFintype (ZMod q)) s₀ *
          μd {d | firstErrorlessTransform U a' s₀ d xs ∈ S} := by
    have hm1 : Measurable fun p : ZMod q × (Fin m → ZMod q) =>
        firstErrorlessTransform U a' p.fst p.snd xs :=
      hm_all.comp (measurable_id.prodMk measurable_const)
    rw [firstErrorlessRedKernel, Measure.map_apply hm1 hS, Measure.prod_apply (hm1 hS),
      PMF.lintegral_toMeasure _ (measurable_measure_prodMk_left (hm1 hS)), tsum_fintype]
    rfl
  simp_rw [heq]
  have hlint_term (s₀ : ZMod q) : Measurable fun xs : Fin m → (Fin k → ZMod q) × UnitAddCircle =>
      (PMF.uniformOfFintype (ZMod q)) s₀ * μd {d | firstErrorlessTransform U a' s₀ d xs ∈ S} :=
    Measurable.mul measurable_const (measurable_measure_prodMk_right
      ((hm_all.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)) hS))
  rw [lintegral_finsetSum _ fun s₀ _ => hlint_term s₀]
  refine Finset.sum_congr rfl fun s₀ _ => ?_
  have hm_slice : Measurable fun xs : Fin m → (Fin k → ZMod q) × UnitAddCircle =>
      μd {d | firstErrorlessTransform U a' s₀ d xs ∈ S} :=
    measurable_measure_prodMk_right
      ((hm_all.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)) hS)
  rw [lintegral_const_mul _ hm_slice, smul_apply, smul_eq_mul]
  congr 1
  have hm2 : Measurable fun p : (Fin m → ZMod q) × (Fin m → (Fin k → ZMod q) × UnitAddCircle) =>
      firstErrorlessTransform U a' s₀ p.fst p.snd :=
    hm_all.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  rw [Measure.map_apply hm2 hS, Measure.prod_apply_symm (hm2 hS)]
  rfl

/-- **Lemma 4.3 (Uniform case conditioned on coprime `a'`)**: pushing `lweUnif k m q` through
`firstErrorlessRedKernel U a'` gives `firstErrorlessUnifAt m q a'` identically. -/
theorem firstErrorless_cond_unif_eq {k m q : ℕ} [NeZero q]
    (a' : Fin (k + 1) → ZMod q) (U : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q))
    (hU : IsUnit U.det) :
    (lweUnif k m q).bind (firstErrorlessRedKernel U a') = firstErrorlessUnifAt m q a' := by
  have _ := isProbabilityMeasure_volume_unitAddCircle
  have _ := isProbabilityMeasure_unifTorusMeasure (n := k) (q := q)
  rw [bind_redKernel_eq_sum]
  let ν := Measure.pi fun _ : Fin m => unifTorusMeasure (k + 1) q
  have hterm (s₀ : ZMod q) :
      (((PMF.uniformOfFintype (Fin m → ZMod q)).toMeasure.prod (lweUnif k m q)).map
        fun p => firstErrorlessTransform U a' s₀ p.fst p.snd) =
      (Measure.dirac (a', zmodToCircle q s₀)).prod ν := by
    let f : Fin m → ZMod q × ((Fin k → ZMod q) × UnitAddCircle) →
        (Fin (k + 1) → ZMod q) × UnitAddCircle :=
      fun _ p => (U *ᵥ Fin.cons p.fst p.snd.1, p.snd.2 + zmodToCircle q (s₀ * p.fst))
    have hf (i : Fin m) : Measurable (f i) :=
      ((measurable_of_countable fun x : ZMod q × (Fin k → ZMod q) => U *ᵥ Fin.cons x.fst x.snd).comp
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
        ((measurable_snd.comp measurable_snd).add
          ((measurable_of_countable fun d : ZMod q => zmodToCircle q (s₀ * d)).comp measurable_fst))
    have hpi := pi_prod_map_apply (fun _ : Fin m => (PMF.uniformOfFintype (ZMod q)).toMeasure)
      (fun _ : Fin m => unifTorusMeasure k q) f hf
    simp_rw [pi_uniform_eq] at hpi
    have hm_pi : Measurable fun p : (Fin m → ZMod q) ×
        (Fin m → (Fin k → ZMod q) × UnitAddCircle) => fun i => f i (p.fst i, p.snd i) :=
      Measurable.of_eval fun i => (hf i).comp
        (((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply i).comp measurable_snd))
    have hmap_comp :
        (((PMF.uniformOfFintype (Fin m → ZMod q)).toMeasure.prod
          (Measure.pi fun _ : Fin m => unifTorusMeasure k q)).map
          fun p => ((a', zmodToCircle q s₀), fun i => f i (p.fst i, p.snd i))) =
          ((((PMF.uniformOfFintype (Fin m → ZMod q)).toMeasure.prod
            (Measure.pi fun _ : Fin m => unifTorusMeasure k q)).map
            fun p i => f i (p.fst i, p.snd i))).map (fun y => ((a', zmodToCircle q s₀), y)) :=
      (Measure.map_map (measurable_const.prodMk measurable_id) hm_pi).symm
    change (((PMF.uniformOfFintype (Fin m → ZMod q)).toMeasure.prod (lweUnif k m q)).map
      fun p => ((a', zmodToCircle q s₀), fun i => f i (p.fst i, p.snd i))) = _
    unfold lweUnif
    rw [hmap_comp, hpi, show (Measure.pi fun i : Fin m =>
        ((PMF.uniformOfFintype (ZMod q)).toMeasure.prod (unifTorusMeasure k q)).map (f i)) = ν from
        congrArg Measure.pi (funext fun _ => singleTransform_unif U hU s₀),
      Measure.dirac_prod]
  simp_rw [hterm]
  ext S hS
  rw [finset_sum_measure_apply]
  rw [firstErrorlessUnifAt, Measure.prod_apply hS,
    lintegral_map (measurable_measure_prodMk_left hS) (measurable_of_countable _),
    PMF.lintegral_toMeasure _ (measurable_of_countable _), tsum_fintype]
  refine Finset.sum_congr rfl fun s₀ _ => ?_
  rw [smul_apply, smul_eq_mul, Measure.prod_apply hS, lintegral_dirac]

/-- **Lemma 4.3 (Real case conditioned on coprime `a'`)**: pushing `lweRealAvg k m q φ` through
`firstErrorlessRedKernel U a'` gives `firstErrorlessRealAvgAt m q φ a'` identically when column `0`
of `U` equals `a'`. -/
theorem firstErrorless_cond_real_eq {k m q : ℕ} [NeZero q]
    (a' : Fin (k + 1) → ZMod q) (U : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q))
    (hU : IsUnit U.det) (hcol : ∀ i : Fin (k + 1), U i 0 = a' i)
    (φ : Measure UnitAddCircle) [IsProbabilityMeasure φ] :
    (lweRealAvg k m q φ).bind (firstErrorlessRedKernel U a') =
      firstErrorlessRealAvgAt m q φ a' := by
  have hm_bind : Measurable fun s : Fin k → ZMod q =>
      Measure.pi fun _ : Fin m => torusLWELaw q s φ :=
    Measure.measurable_of_measurable_coe _ fun _ _ => measurable_of_countable _
  have hm_real : Measurable fun s' : Fin (k + 1) → ZMod q =>
      (Measure.dirac (a', zmodToCircle q (a' ⬝ᵥ s'))).prod
        (Measure.pi fun _ : Fin m => torusLWELaw q s' φ) :=
    Measure.measurable_of_measurable_coe _ fun _ _ => measurable_of_countable _
  ext S hS
  rw [Measure.bind_apply hS (measurable_firstErrorlessRedKernel U a').aemeasurable,
    lweRealAvg]
  have hbind_eq :
      (∫⁻ xs, firstErrorlessRedKernel U a' xs S ∂
        ((PMF.uniformOfFintype (Fin k → ZMod q)).toMeasure.bind fun s =>
          Measure.pi fun _ : Fin m => torusLWELaw q s φ)) =
        ∫⁻ s, ∫⁻ xs, firstErrorlessRedKernel U a' xs S ∂
          (Measure.pi fun _ : Fin m => torusLWELaw q s φ) ∂
          (PMF.uniformOfFintype (Fin k → ZMod q)).toMeasure :=
    Measure.lintegral_bind hm_bind.aemeasurable
      ((Measure.measurable_coe hS).comp (measurable_firstErrorlessRedKernel U a')).aemeasurable
  rw [hbind_eq, PMF.lintegral_toMeasure _ (measurable_of_countable _), tsum_fintype]
  have hinner (s : Fin k → ZMod q) :
      ∫⁻ xs, firstErrorlessRedKernel U a' xs S ∂(Measure.pi fun _ : Fin m => torusLWELaw q s φ) =
        ∑ s₀ : ZMod q, (PMF.uniformOfFintype (ZMod q)) s₀ *
          ((Measure.dirac (a', zmodToCircle q (a' ⬝ᵥ secretEquiv U hU (s₀, s)))).prod
            (Measure.pi fun _ : Fin m => torusLWELaw q (secretEquiv U hU (s₀, s)) φ)) S := by
    have hb := congrArg (fun ν => ν S)
      (bind_redKernel_eq_sum (Measure.pi fun _ : Fin m => torusLWELaw q s φ) U a')
    rw [Measure.bind_apply hS (measurable_firstErrorlessRedKernel U a').aemeasurable] at hb
    rw [finset_sum_measure_apply] at hb
    rw [hb]
    refine Finset.sum_congr rfl fun s₀ _ => ?_
    rw [smul_apply, smul_eq_mul]
    congr 1
    let s' := secretEquiv U hU (s₀, s)
    have hs'_eq : Uᵀ *ᵥ s' = Fin.cons s₀ s := transpose_mulVec_secretEquiv U hU s₀ s
    have hadot : a' ⬝ᵥ s' = s₀ := by
      have ha' : a' = Uᵀ 0 := funext fun i => (hcol i).symm
      rw [ha', show Uᵀ 0 ⬝ᵥ s' = (Uᵀ *ᵥ s') 0 from rfl, hs'_eq, Fin.cons_zero]
    let f : Fin m → ZMod q × ((Fin k → ZMod q) × UnitAddCircle) →
        (Fin (k + 1) → ZMod q) × UnitAddCircle :=
      fun _ p => (U *ᵥ Fin.cons p.fst p.snd.1, p.snd.2 + zmodToCircle q (s₀ * p.fst))
    have hf (i : Fin m) : Measurable (f i) :=
      ((measurable_of_countable fun x : ZMod q × (Fin k → ZMod q) => U *ᵥ Fin.cons x.fst x.snd).comp
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
        ((measurable_snd.comp measurable_snd).add
          ((measurable_of_countable fun d : ZMod q => zmodToCircle q (s₀ * d)).comp measurable_fst))
    have hpi := pi_prod_map_apply (fun _ : Fin m => (PMF.uniformOfFintype (ZMod q)).toMeasure)
      (fun _ : Fin m => torusLWELaw q s φ) f hf
    simp_rw [pi_uniform_eq] at hpi
    have hm_pi : Measurable fun p : (Fin m → ZMod q) ×
        (Fin m → (Fin k → ZMod q) × UnitAddCircle) => fun i => f i (p.fst i, p.snd i) :=
      Measurable.of_eval fun i => (hf i).comp
        (((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply i).comp measurable_snd))
    have hmap_eq : (((PMF.uniformOfFintype (Fin m → ZMod q)).toMeasure.prod
          (Measure.pi fun _ : Fin m => torusLWELaw q s φ)).map
        fun p => firstErrorlessTransform U a' s₀ p.fst p.snd) =
        (Measure.dirac (a', zmodToCircle q s₀)).prod
          (Measure.pi fun _ : Fin m => torusLWELaw q s' φ) := by
      have hcomp : (((PMF.uniformOfFintype (Fin m → ZMod q)).toMeasure.prod
            (Measure.pi fun _ : Fin m => torusLWELaw q s φ)).map
          fun p => ((a', zmodToCircle q s₀), fun i => f i (p.fst i, p.snd i))) =
          ((((PMF.uniformOfFintype (Fin m → ZMod q)).toMeasure.prod
            (Measure.pi fun _ : Fin m => torusLWELaw q s φ)).map
              fun p i => f i (p.fst i, p.snd i))).map
            (fun y => ((a', zmodToCircle q s₀), y)) :=
        (Measure.map_map (measurable_const.prodMk measurable_id) hm_pi).symm
      change (((PMF.uniformOfFintype (Fin m → ZMod q)).toMeasure.prod
          (Measure.pi fun _ : Fin m => torusLWELaw q s φ)).map
        fun p => ((a', zmodToCircle q s₀), fun i => f i (p.fst i, p.snd i))) = _
      rw [hcomp, hpi, show (Measure.pi fun i : Fin m =>
          ((PMF.uniformOfFintype (ZMod q)).toMeasure.prod (torusLWELaw q s φ)).map (f i)) =
          Measure.pi fun _ : Fin m => torusLWELaw q s' φ from
          congrArg Measure.pi (funext fun _ => singleTransform_real U hU φ s₀ s s' hs'_eq),
        Measure.dirac_prod]
    rw [hmap_eq, hadot]
  simp_rw [hinner, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  have hequiv :
      (∑ p : ZMod q × (Fin k → ZMod q),
        ((PMF.uniformOfFintype (Fin k → ZMod q)) p.snd * (PMF.uniformOfFintype (ZMod q)) p.fst) *
          ((Measure.dirac (a', zmodToCircle q (a' ⬝ᵥ secretEquiv U hU p))).prod
            (Measure.pi fun _ : Fin m => torusLWELaw q (secretEquiv U hU p) φ)) S) =
      ∑ s' : Fin (k + 1) → ZMod q, (PMF.uniformOfFintype (Fin (k + 1) → ZMod q)) s' *
        ((Measure.dirac (a', zmodToCircle q (a' ⬝ᵥ s'))).prod
          (Measure.pi fun _ : Fin m => torusLWELaw q s' φ)) S := by
    refine Fintype.sum_equiv (secretEquiv U hU) _ _ fun p => ?_
    rw [uniformOfFintype_prod_apply_secret U hU p]
  rw [hequiv, firstErrorlessRealAvgAt, Measure.bind_apply hS hm_real.aemeasurable,
    PMF.lintegral_toMeasure _ (measurable_of_countable _), tsum_fintype]

private theorem firstErrorlessUnif_eq_sum {k m q : ℕ} [NeZero q] :
    firstErrorlessUnif (k + 1) m q =
      ∑ a' : Fin (k + 1) → ZMod q,
        (PMF.uniformOfFintype (Fin (k + 1) → ZMod q)) a' • firstErrorlessUnifAt m q a' := by
  have _ := isProbabilityMeasure_volume_unitAddCircle
  ext S hS
  rw [firstErrorlessUnif, firstErrorlessFirstUnif, Measure.prod_apply hS, finset_sum_measure_apply]
  have hm_prod : Measurable fun x : (Fin (k + 1) → ZMod q) × UnitAddCircle =>
      (Measure.pi fun _ : Fin m => unifTorusMeasure (k + 1) q) (Prod.mk x ⁻¹' S) :=
    measurable_measure_prodMk_left hS
  rw [MeasureTheory.lintegral_prod _ hm_prod.aemeasurable,
    PMF.lintegral_toMeasure _ (measurable_of_countable _), tsum_fintype]
  refine Finset.sum_congr rfl fun a' _ => ?_
  have hm_y : Measurable fun y : UnitAddCircle =>
      (Measure.pi fun _ : Fin m => unifTorusMeasure (k + 1) q) (Prod.mk (a', y) ⁻¹' S) :=
    (measurable_measure_prodMk_left hS).comp (measurable_const.prodMk measurable_id)
  rw [smul_apply, smul_eq_mul, lintegral_map hm_y (measurable_of_countable _),
    PMF.lintegral_toMeasure _ (measurable_of_countable _), tsum_fintype,
    firstErrorlessUnifAt, Measure.prod_apply hS,
    lintegral_map (measurable_measure_prodMk_left hS) (measurable_of_countable _),
    PMF.lintegral_toMeasure _ (measurable_of_countable _), tsum_fintype]

private theorem firstErrorlessRealAvg_eq_sum {k m q : ℕ} [NeZero q] (φ : Measure UnitAddCircle)
    [IsProbabilityMeasure φ] :
    firstErrorlessRealAvg (k + 1) m q φ =
      ∑ a' : Fin (k + 1) → ZMod q,
        (PMF.uniformOfFintype (Fin (k + 1) → ZMod q)) a' • firstErrorlessRealAvgAt m q φ a' := by
  have hm_real : Measurable fun s' : Fin (k + 1) → ZMod q => firstErrorlessReal m q s' φ :=
    Measure.measurable_of_measurable_coe _ fun _ _ => measurable_of_countable _
  ext S hS
  rw [firstErrorlessRealAvg, Measure.bind_apply hS hm_real.aemeasurable,
    PMF.lintegral_toMeasure _ (measurable_of_countable _), tsum_fintype, finset_sum_measure_apply]
  have hterm (s' : Fin (k + 1) → ZMod q) :
      firstErrorlessReal m q s' φ S =
        ∑ a' : Fin (k + 1) → ZMod q, (PMF.uniformOfFintype (Fin (k + 1) → ZMod q)) a' *
          ((Measure.dirac (a', zmodToCircle q (a' ⬝ᵥ s'))).prod
            (Measure.pi fun _ : Fin m => torusLWELaw q s' φ)) S := by
    rw [firstErrorlessReal, Measure.prod_apply hS, torusLWELaw,
      lintegral_map (measurable_measure_prodMk_left hS) (measurable_torusLWE_map q s')]
    have hm_inner : Measurable fun p : (Fin (k + 1) → ZMod q) × UnitAddCircle =>
        (Measure.pi fun _ : Fin m => torusLWELaw q s' φ)
          (Prod.mk (p.fst, zmodToCircle q (p.fst ⬝ᵥ s') + p.snd) ⁻¹' S) :=
      (measurable_measure_prodMk_left hS).comp (measurable_torusLWE_map q s')
    rw [MeasureTheory.lintegral_prod _ hm_inner.aemeasurable,
      PMF.lintegral_toMeasure _ (measurable_of_countable _), tsum_fintype]
    refine Finset.sum_congr rfl fun a' _ => congrArg _ ?_
    rw [lintegral_dirac, add_zero, Measure.prod_apply hS, lintegral_dirac]
  simp_rw [hterm, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [smul_apply, smul_eq_mul, firstErrorlessRealAvgAt,
    Measure.bind_apply hS (Measure.measurable_of_measurable_coe _ fun _ _ =>
      measurable_of_countable _).aemeasurable,
    PMF.lintegral_toMeasure _ (measurable_of_countable _), tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s' _ => ?_
  ring

/-- Lemma 4.3 reduced distinguisher acting on `m` samples from `LWE_{k, m, q, φ}`: averages over
uniform `a' : Fin (k + 1) → ZMod q`, runs `A` through `firstErrorlessRedKernel` when
`Nat.Coprime (vecGcd a') q`, and aborts (`0`) otherwise. -/
@[expose] noncomputable def firstErrorlessReduceDist {k m q : ℕ} [NeZero q]
    (Ufn : ∀ a' : Fin (k + 1) → ZMod q, Nat.Coprime (vecGcd a') q →
      Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q))
    (A : ((Fin (k + 1) → ZMod q) × UnitAddCircle) ×
      (Fin m → (Fin (k + 1) → ZMod q) × UnitAddCircle) → ℝ)
    (xs : Fin m → (Fin k → ZMod q) × UnitAddCircle) : ℝ :=
  ∑ a' : Fin (k + 1) → ZMod q,
    ((PMF.uniformOfFintype (Fin (k + 1) → ZMod q)) a').toReal *
      if h : Nat.Coprime (vecGcd a') q then
        ∫ y, A y ∂(firstErrorlessRedKernel (Ufn a' h) a' xs)
      else 0

private theorem redKernel_integral_eq_sum {k m q : ℕ} [NeZero q]
    (U : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q)) (a' : Fin (k + 1) → ZMod q)
    {A : ((Fin (k + 1) → ZMod q) × UnitAddCircle) ×
      (Fin m → (Fin (k + 1) → ZMod q) × UnitAddCircle) → ℝ}
    (hA_meas : Measurable A) (hA_bd : ∀ y, A y ∈ Set.Icc 0 1)
    (xs : Fin m → (Fin k → ZMod q) × UnitAddCircle) :
    ∫ y, A y ∂(firstErrorlessRedKernel U a' xs) =
      ∑ sd : ZMod q × (Fin m → ZMod q),
        ((PMF.uniformOfFintype (ZMod q)) sd.fst *
          (PMF.uniformOfFintype (Fin m → ZMod q)) sd.snd).toReal *
          A (firstErrorlessTransform U a' sd.fst sd.snd xs) := by
  let μsd : PMF (ZMod q × (Fin m → ZMod q)) :=
    (PMF.uniformOfFintype (ZMod q)).bind fun s₀ =>
      (PMF.uniformOfFintype (Fin m → ZMod q)).map fun d => (s₀, d)
  have hmt : Measurable fun sd : ZMod q × (Fin m → ZMod q) =>
      firstErrorlessTransform U a' sd.fst sd.snd xs :=
    (measurable_firstErrorlessTransform U a').comp (measurable_id.prodMk measurable_const)
  have hμeq : ((PMF.uniformOfFintype (ZMod q)).toMeasure.prod
      (PMF.uniformOfFintype (Fin m → ZMod q)).toMeasure) = μsd.toMeasure :=
    (PMF.toMeasure_bind_pair (PMF.uniformOfFintype (ZMod q))
      (PMF.uniformOfFintype (Fin m → ZMod q))).symm
  have hbd : ∀ sd : ZMod q × (Fin m → ZMod q),
      ‖A (firstErrorlessTransform U a' sd.fst sd.snd xs)‖ ≤ 1 := fun sd => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hA_bd _).1]
    exact (hA_bd _).2
  rw [firstErrorlessRedKernel, hμeq,
    integral_map hmt.aemeasurable hA_meas.aestronglyMeasurable,
    MeasureTheory.integral_fintype .of_finite]
  refine Finset.sum_congr rfl fun sd _ => ?_
  rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), smul_eq_mul]
  congr 2
  dsimp only [μsd]
  rw [PMF.bind_apply, tsum_fintype]
  rw [Finset.sum_eq_single sd.fst]
  · simp only [PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply,
      Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow]
    congr 1
    rw [Finset.sum_eq_single sd.snd]
    · simp
    · intro d _ hd
      exact ite_eq_right (fun heq => hd (congrArg Prod.snd heq).symm)
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · intro x _ hx
    simp only [PMF.map_apply, tsum_fintype, mul_eq_zero]
    right
    exact Finset.sum_eq_zero fun d _ => ite_eq_right (fun heq => hx (congrArg Prod.fst heq).symm)
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private theorem measurable_integral_redKernel {k m q : ℕ} [NeZero q]
    (U : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q)) (a' : Fin (k + 1) → ZMod q)
    {A : ((Fin (k + 1) → ZMod q) × UnitAddCircle) ×
      (Fin m → (Fin (k + 1) → ZMod q) × UnitAddCircle) → ℝ}
    (hA_meas : Measurable A) (hA_bd : ∀ y, A y ∈ Set.Icc 0 1) :
    Measurable fun xs : Fin m → (Fin k → ZMod q) × UnitAddCircle =>
      ∫ y, A y ∂(firstErrorlessRedKernel U a' xs) := by
  simp_rw [redKernel_integral_eq_sum U a' hA_meas hA_bd]
  refine Finset.measurable_sum _ fun sd _ => Measurable.mul measurable_const ?_
  exact hA_meas.comp ((measurable_firstErrorlessTransform U a').comp
    (measurable_const.prodMk measurable_id))

/-- `firstErrorlessReduceDist` preserves `[0, 1]`-boundedness and measurability of `A`. -/
theorem firstErrorlessReduceDist_mem_Icc {k m q : ℕ} [NeZero q]
    (Ufn : ∀ a' : Fin (k + 1) → ZMod q, Nat.Coprime (vecGcd a') q →
      Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q))
    {A : ((Fin (k + 1) → ZMod q) × UnitAddCircle) ×
      (Fin m → (Fin (k + 1) → ZMod q) × UnitAddCircle) → ℝ}
    (hA_bd : ∀ y, A y ∈ Set.Icc 0 1)
    (xs : Fin m → (Fin k → ZMod q) × UnitAddCircle) :
    firstErrorlessReduceDist Ufn A xs ∈ Set.Icc 0 1 := by
  have hterm (a' : Fin (k + 1) → ZMod q) :
      (if h : Nat.Coprime (vecGcd a') q then
        ∫ y, A y ∂(firstErrorlessRedKernel (Ufn a' h) a' xs) else 0) ∈ Set.Icc 0 1 := by
    by_cases h : Nat.Coprime (vecGcd a') q
    · rw [dite_eq_left h]
      have _ := isProbabilityMeasure_firstErrorlessRedKernel (Ufn a' h) a' xs
      exact ⟨integral_nonneg fun y => (hA_bd y).1,
        (integral_mono_of_nonneg (.of_forall fun y => (hA_bd y).1) (integrable_const 1)
          (.of_forall fun y => (hA_bd y).2)).trans_eq (by simp)⟩
    · rw [dite_eq_right h]
      norm_num
  have hwsum : ∑ a' : Fin (k + 1) → ZMod q,
      ((PMF.uniformOfFintype (Fin (k + 1) → ZMod q)) a').toReal = 1 := by
    simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  refine ⟨Finset.sum_nonneg fun a' _ => mul_nonneg ENNReal.toReal_nonneg (hterm a').1, ?_⟩
  calc firstErrorlessReduceDist Ufn A xs
      ≤ ∑ a' : Fin (k + 1) → ZMod q,
          ((PMF.uniformOfFintype (Fin (k + 1) → ZMod q)) a').toReal * 1 :=
        Finset.sum_le_sum fun a' _ => mul_le_mul_of_nonneg_left (hterm a').2 ENNReal.toReal_nonneg
    _ = 1 := by simpa only [mul_one] using hwsum

private theorem integrable_finsetSum_smul_measure {ι X : Type*} [MeasurableSpace X]
    (s : Finset ι) (w : ι → ℝ≥0∞) (hw : ∀ i ∈ s, w i ≠ ⊤) (μ : ι → Measure X)
    {A : X → ℝ} (hA : ∀ i ∈ s, Integrable A (μ i)) :
    Integrable A (∑ i ∈ s, w i • μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact ((hA a (Finset.mem_insert_self a t)).smul_measure
      (hw a (Finset.mem_insert_self a t))).add_measure
      (ih (fun i hi => hw i (Finset.mem_insert_of_mem hi))
        (fun i hi => hA i (Finset.mem_insert_of_mem hi)))

private theorem integral_finsetSum_smul_measure {ι X : Type*} [MeasurableSpace X]
    (s : Finset ι) (w : ι → ℝ≥0∞) (hw : ∀ i ∈ s, w i ≠ ⊤) (μ : ι → Measure X)
    {A : X → ℝ} (hA : ∀ i ∈ s, Integrable A (μ i)) :
    ∫ y, A y ∂(∑ i ∈ s, w i • μ i) = ∑ i ∈ s, (w i).toReal * ∫ y, A y ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hat : ∀ i ∈ t, Integrable A (μ i) := fun i hi => hA i (Finset.mem_insert_of_mem hi)
    have hwt : ∀ i ∈ t, w i ≠ ⊤ := fun i hi => hw i (Finset.mem_insert_of_mem hi)
    have ha_int : Integrable A (w a • μ a) :=
      (hA a (Finset.mem_insert_self a t)).smul_measure (hw a (Finset.mem_insert_self a t))
    have ht_int : Integrable A (∑ i ∈ t, w i • μ i) :=
      integrable_finsetSum_smul_measure t w hwt μ hat
    rw [Finset.sum_insert ha, integral_add_measure ha_int ht_int,
      integral_smul_measure, smul_eq_mul, ih hwt hat, Finset.sum_insert ha]

private theorem integral_uniform_prod {ι Ω : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : ι × Ω → ℝ)
    (hf : Integrable f ((PMF.uniformOfFintype ι).toMeasure.prod μ)) :
    ∫ p, f p ∂((PMF.uniformOfFintype ι).toMeasure.prod μ) =
      ∑ i : ι, ((PMF.uniformOfFintype ι) i).toReal * ∫ x, f (i, x) ∂μ := by
  rw [MeasureTheory.integral_prod _ hf, MeasureTheory.integral_fintype .of_finite]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), smul_eq_mul]

private theorem integral_bind_redKernel_lhs {k m q : ℕ} [NeZero q]
    (μ : Measure (Fin m → (Fin k → ZMod q) × UnitAddCircle)) [IsProbabilityMeasure μ]
    (U : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q)) (a' : Fin (k + 1) → ZMod q)
    {A : ((Fin (k + 1) → ZMod q) × UnitAddCircle) ×
      (Fin m → (Fin (k + 1) → ZMod q) × UnitAddCircle) → ℝ}
    (hA_meas : Measurable A) (hA_bd : ∀ y, A y ∈ Set.Icc 0 1) :
    ∫ xs, ∫ y, A y ∂(firstErrorlessRedKernel U a' xs) ∂μ =
      ∑ s₀ : ZMod q, ∑ d : Fin m → ZMod q,
        ((PMF.uniformOfFintype (ZMod q)) s₀).toReal *
          ((PMF.uniformOfFintype (Fin m → ZMod q)) d).toReal *
            ∫ xs, A (firstErrorlessTransform U a' s₀ d xs) ∂μ := by
  have hm_all := measurable_firstErrorlessTransform (k := k) (m := m) U a'
  have hbd : ∀ y, ‖A y‖ ≤ 1 := fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hA_bd y).1]
    exact (hA_bd y).2
  have h_xs (s₀ : ZMod q) (d : Fin m → ZMod q) :
      Integrable (fun xs => A (firstErrorlessTransform U a' s₀ d xs)) μ :=
    Integrable.of_bound (hA_meas.comp (hm_all.comp
      ((measurable_const.prodMk measurable_const).prodMk measurable_id))).aestronglyMeasurable
      1 (.of_forall fun _ => hbd _)
  simp_rw [redKernel_integral_eq_sum U a' hA_meas hA_bd]
  rw [integral_finsetSum Finset.univ fun sd _ => (h_xs sd.fst sd.snd).const_mul _]
  simp_rw [integral_const_mul, ENNReal.toReal_mul]
  rw [Fintype.sum_prod_type]

private theorem integral_pmf_bind_map {ι κ Ω Γ : Type*}
    [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [MeasurableSpace Ω] [MeasurableSpace Γ]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : ι → κ → Ω → Γ) (hT : ∀ i, Measurable fun p : κ × Ω => T i p.fst p.snd)
    (A : Γ → ℝ) (hA_meas : Measurable A) (hA_bd : ∀ y, A y ∈ Set.Icc 0 1) :
    ∫ y, A y ∂(∑ i : ι, (PMF.uniformOfFintype ι i) •
        (((PMF.uniformOfFintype κ).toMeasure.prod μ).map fun p => T i p.fst p.snd)) =
      ∑ i : ι, ∑ k : κ, ((PMF.uniformOfFintype ι i).toReal *
        (PMF.uniformOfFintype κ k).toReal) * ∫ x, A (T i k x) ∂μ := by
  have hbd : ∀ y, ‖A y‖ ≤ 1 := fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hA_bd y).1]
    exact (hA_bd y).2
  have hmap_int (i : ι) :
      Integrable A (((PMF.uniformOfFintype κ).toMeasure.prod μ).map
        fun p => T i p.fst p.snd) := by
    have _ : IsProbabilityMeasure (((PMF.uniformOfFintype κ).toMeasure.prod μ).map
        fun p => T i p.fst p.snd) :=
      (Measure.isProbabilityMeasure_map_iff (hT i).aemeasurable).mpr inferInstance
    exact Integrable.of_bound hA_meas.aestronglyMeasurable 1 (.of_forall hbd)
  have hprod_int (i : ι) :
      Integrable (fun p : κ × Ω => A (T i p.fst p.snd))
        ((PMF.uniformOfFintype κ).toMeasure.prod μ) :=
    Integrable.of_bound (hA_meas.comp (hT i)).aestronglyMeasurable 1 (.of_forall fun _ => hbd _)
  rw [integral_finsetSum_smul_measure Finset.univ
    (fun i => (PMF.uniformOfFintype ι) i) (fun i _ => PMF.apply_ne_top _ _)
    (fun i => ((PMF.uniformOfFintype κ).toMeasure.prod μ).map fun p => T i p.fst p.snd)
    (fun i _ => hmap_int i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_map (hT i).aemeasurable hA_meas.aestronglyMeasurable,
    integral_uniform_prod μ _ (hprod_int i), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm

private theorem integral_bind_redKernel_rhs {k m q : ℕ} [NeZero q]
    (μ : Measure (Fin m → (Fin k → ZMod q) × UnitAddCircle)) [IsProbabilityMeasure μ]
    (U : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q)) (a' : Fin (k + 1) → ZMod q)
    {A : ((Fin (k + 1) → ZMod q) × UnitAddCircle) ×
      (Fin m → (Fin (k + 1) → ZMod q) × UnitAddCircle) → ℝ}
    (hA_meas : Measurable A) (hA_bd : ∀ y, A y ∈ Set.Icc 0 1) :
    ∫ y, A y ∂(μ.bind (firstErrorlessRedKernel U a')) =
      ∑ s₀ : ZMod q, ∑ d : Fin m → ZMod q,
        ((PMF.uniformOfFintype (ZMod q)) s₀).toReal *
          ((PMF.uniformOfFintype (Fin m → ZMod q)) d).toReal *
            ∫ xs, A (firstErrorlessTransform U a' s₀ d xs) ∂μ := by
  have hm_all := measurable_firstErrorlessTransform (k := k) (m := m) U a'
  have hm2 (s₀ : ZMod q) : Measurable fun p : (Fin m → ZMod q) ×
      (Fin m → (Fin k → ZMod q) × UnitAddCircle) =>
      firstErrorlessTransform U a' s₀ p.fst p.snd :=
    hm_all.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  rw [bind_redKernel_eq_sum μ U a']
  exact integral_pmf_bind_map μ (fun s₀ d xs => firstErrorlessTransform U a' s₀ d xs)
    hm2 A hA_meas hA_bd

private theorem integral_bind_redKernel {k m q : ℕ} [NeZero q]
    (μ : Measure (Fin m → (Fin k → ZMod q) × UnitAddCircle)) [IsProbabilityMeasure μ]
    (U : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q)) (a' : Fin (k + 1) → ZMod q)
    {A : ((Fin (k + 1) → ZMod q) × UnitAddCircle) ×
      (Fin m → (Fin (k + 1) → ZMod q) × UnitAddCircle) → ℝ}
    (hA_meas : Measurable A) (hA_bd : ∀ y, A y ∈ Set.Icc 0 1) :
    ∫ xs, ∫ y, A y ∂(firstErrorlessRedKernel U a' xs) ∂μ =
      ∫ y, A y ∂(μ.bind (firstErrorlessRedKernel U a')) :=
  (integral_bind_redKernel_lhs μ U a' hA_meas hA_bd).trans
    (integral_bind_redKernel_rhs μ U a' hA_meas hA_bd).symm

/-- **Lemma 4.3** ([BrakerskiLangloisPeikertRegevStehle2013], pp. 13–14): reduction from
`k`-dimensional LWE to `(k + 1)`-dimensional first-is-errorless LWE loses distinguishing advantage
at most
`∑ p ∈ q.primeFactors, (p : ℝ)⁻¹ ^ (k + 1)`. -/
theorem firstErrorless_advantage_le {k m q : ℕ} [NeZero q]
    (Ufn : ∀ a' : Fin (k + 1) → ZMod q, Nat.Coprime (vecGcd a') q →
      Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q))
    (hU_unit : ∀ a' h, IsUnit (Ufn a' h).det)
    (hU_col : ∀ a' h i, (Ufn a' h) i 0 = a' i)
    (φ : Measure UnitAddCircle) [IsProbabilityMeasure φ]
    {A : ((Fin (k + 1) → ZMod q) × UnitAddCircle) ×
      (Fin m → (Fin (k + 1) → ZMod q) × UnitAddCircle) → ℝ}
    (hA_meas : Measurable A) (hA_bd : ∀ y, A y ∈ Set.Icc 0 1) :
    |∫ y, A y ∂(firstErrorlessRealAvg (k + 1) m q φ) -
        ∫ y, A y ∂(firstErrorlessUnif (k + 1) m q)| ≤
      |∫ xs, firstErrorlessReduceDist Ufn A xs ∂(lweRealAvg k m q φ) -
          ∫ xs, firstErrorlessReduceDist Ufn A xs ∂(lweUnif k m q)| +
        ∑ p ∈ q.primeFactors, (p : ℝ)⁻¹ ^ (k + 1) := by
  have _ : IsProbabilityMeasure (lweRealAvg k m q φ) := by
    unfold lweRealAvg
    have hm : Measurable fun s : Fin k → ZMod q =>
        Measure.pi fun _ : Fin m => torusLWELaw q s φ :=
      Measure.measurable_of_measurable_coe _ fun _ _ => measurable_of_countable _
    constructor
    rw [Measure.bind_apply MeasurableSet.univ hm.aemeasurable]
    simp
  let w : (Fin (k + 1) → ZMod q) → ℝ := fun a' =>
    ((PMF.uniformOfFintype (Fin (k + 1) → ZMod q)) a').toReal
  have int_bd (μ : Measure (Fin m → (Fin k → ZMod q) × UnitAddCircle))
      [IsProbabilityMeasure μ] :
      ∫ xs, firstErrorlessReduceDist Ufn A xs ∂μ =
        ∑ a' : Fin (k + 1) → ZMod q, w a' *
          if h : Nat.Coprime (vecGcd a') q then
            ∫ y, A y ∂(μ.bind (firstErrorlessRedKernel (Ufn a' h) a'))
          else 0 := by
    have hint_term (a' : Fin (k + 1) → ZMod q) :
        Integrable (fun xs => w a' * if h : Nat.Coprime (vecGcd a') q then
          ∫ y, A y ∂(firstErrorlessRedKernel (Ufn a' h) a' xs) else 0) μ := by
      by_cases h : Nat.Coprime (vecGcd a') q
      · simp only [dite_eq_left h]
        refine Integrable.of_bound
          ((measurable_const.mul
            (measurable_integral_redKernel _ _ hA_meas hA_bd)).aestronglyMeasurable)
          (w a') (.of_forall fun xs => ?_)
        have _ := isProbabilityMeasure_firstErrorlessRedKernel (Ufn a' h) a' xs
        have hi : (∫ y, A y ∂(firstErrorlessRedKernel (Ufn a' h) a' xs)) ∈ Set.Icc 0 1 :=
          ⟨integral_nonneg fun y => (hA_bd y).1,
            (integral_mono_of_nonneg (.of_forall fun y => (hA_bd y).1) (integrable_const 1)
              (.of_forall fun y => (hA_bd y).2)).trans_eq (by simp)⟩
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg hi.1]
        exact mul_le_of_le_one_right ENNReal.toReal_nonneg hi.2
      · simp only [dite_eq_right h, mul_zero]
        exact integrable_zero _ _ _
    change (∫ xs, ∑ a', w a' * (if h : Nat.Coprime (vecGcd a') q then
      ∫ y, A y ∂(firstErrorlessRedKernel (Ufn a' h) a' xs) else 0) ∂μ) = _
    rw [integral_finsetSum Finset.univ fun a' _ => hint_term a']
    refine Finset.sum_congr rfl fun a' _ => ?_
    by_cases h : Nat.Coprime (vecGcd a') q
    · simp only [dite_eq_left h, integral_const_mul]
      exact congrArg (w a' * ·) (integral_bind_redKernel μ (Ufn a' h) a' hA_meas hA_bd)
    · simp only [dite_eq_right h, mul_zero, integral_zero]
  have hr_eq :
      ∫ y, A y ∂(firstErrorlessRealAvg (k + 1) m q φ) =
        ∑ a' : Fin (k + 1) → ZMod q, w a' *
          ∫ y, A y ∂(firstErrorlessRealAvgAt m q φ a') := by
    rw [firstErrorlessRealAvg_eq_sum φ]
    exact integral_finsetSum_smul_measure Finset.univ _ (fun a' _ => PMF.apply_ne_top _ _) _
      fun a' _ => by
        have _ := isProbabilityMeasure_firstErrorlessRealAvgAt m q φ a'
        exact Integrable.of_bound hA_meas.aestronglyMeasurable 1 (.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hA_bd y).1]; exact (hA_bd y).2)
  have hu_eq :
      ∫ y, A y ∂(firstErrorlessUnif (k + 1) m q) =
        ∑ a' : Fin (k + 1) → ZMod q, w a' *
          ∫ y, A y ∂(firstErrorlessUnifAt m q a') := by
    rw [firstErrorlessUnif_eq_sum]
    exact integral_finsetSum_smul_measure Finset.univ _ (fun a' _ => PMF.apply_ne_top _ _) _
      fun a' _ => by
        have _ := isProbabilityMeasure_firstErrorlessUnifAt m q a'
        exact Integrable.of_bound hA_meas.aestronglyMeasurable 1 (.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hA_bd y).1]; exact (hA_bd y).2)
  have hdiff_split :
      (∫ y, A y ∂(firstErrorlessRealAvg (k + 1) m q φ) -
          ∫ y, A y ∂(firstErrorlessUnif (k + 1) m q)) =
        (∫ xs, firstErrorlessReduceDist Ufn A xs ∂(lweRealAvg k m q φ) -
            ∫ xs, firstErrorlessReduceDist Ufn A xs ∂(lweUnif k m q)) +
          ∑ a' : Fin (k + 1) → ZMod q, if Nat.Coprime (vecGcd a') q then 0 else
            w a' * (∫ y, A y ∂(firstErrorlessRealAvgAt m q φ a') -
              ∫ y, A y ∂(firstErrorlessUnifAt m q a')) := by
    rw [hr_eq, hu_eq, int_bd (lweRealAvg k m q φ), int_bd (lweUnif k m q),
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a' _ => ?_
    by_cases h : Nat.Coprime (vecGcd a') q
    · simp only [dite_eq_left h, ite_eq_left h]
      rw [firstErrorless_cond_real_eq a' (Ufn a' h) (hU_unit a' h) (hU_col a' h) φ,
        firstErrorless_cond_unif_eq a' (Ufn a' h) (hU_unit a' h)]
      ring
    · simp only [dite_eq_right h, ite_eq_right h]
      ring
  have hbad_abs (a' : Fin (k + 1) → ZMod q) :
      |∫ y, A y ∂(firstErrorlessRealAvgAt m q φ a') -
          ∫ y, A y ∂(firstErrorlessUnifAt m q a')| ≤ 1 := by
    have _ := isProbabilityMeasure_firstErrorlessRealAvgAt m q φ a'
    have _ := isProbabilityMeasure_firstErrorlessUnifAt m q a'
    have hi1 : (∫ y, A y ∂(firstErrorlessRealAvgAt m q φ a')) ∈ Set.Icc 0 1 :=
      ⟨integral_nonneg fun y => (hA_bd y).1,
        (integral_mono_of_nonneg (.of_forall fun y => (hA_bd y).1) (integrable_const 1)
          (.of_forall fun y => (hA_bd y).2)).trans_eq (by simp)⟩
    have hi2 : (∫ y, A y ∂(firstErrorlessUnifAt m q a')) ∈ Set.Icc 0 1 :=
      ⟨integral_nonneg fun y => (hA_bd y).1,
        (integral_mono_of_nonneg (.of_forall fun y => (hA_bd y).1) (integrable_const 1)
          (.of_forall fun y => (hA_bd y).2)).trans_eq (by simp)⟩
    rw [abs_le]
    constructor <;> linarith [hi1.1, hi1.2, hi2.1, hi2.2]
  have hbad_sum :
      |∑ a' : Fin (k + 1) → ZMod q, if Nat.Coprime (vecGcd a') q then 0 else
          w a' * (∫ y, A y ∂(firstErrorlessRealAvgAt m q φ a') -
            ∫ y, A y ∂(firstErrorlessUnifAt m q a'))| ≤
        ∑ p ∈ q.primeFactors, (p : ℝ)⁻¹ ^ (k + 1) := by
    calc |∑ a', _|
        ≤ ∑ a' : Fin (k + 1) → ZMod q, |if Nat.Coprime (vecGcd a') q then 0 else
            w a' * (∫ y, A y ∂(firstErrorlessRealAvgAt m q φ a') -
              ∫ y, A y ∂(firstErrorlessUnifAt m q a'))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a' : Fin (k + 1) → ZMod q,
            if ¬ Nat.Coprime (vecGcd a') q then w a' else 0 := by
          refine Finset.sum_le_sum fun a' _ => ?_
          by_cases h : Nat.Coprime (vecGcd a') q
          · simp [h]
          · simp only [h, ↓reduceIte, not_false_eq_true, abs_mul]
            rw [abs_of_nonneg ENNReal.toReal_nonneg]
            exact mul_le_of_le_one_right ENNReal.toReal_nonneg (hbad_abs a')
      _ = ((PMF.uniformOfFintype (Fin (k + 1) → ZMod q)).toOuterMeasure
            {a' | ¬ Nat.Coprime (vecGcd a') q}).toReal := by
          rw [PMF.toOuterMeasure_apply_fintype,
            ENNReal.toReal_sum (fun a' _ =>
              ne_top_of_le_ne_top (PMF.apply_ne_top _ _) (Set.indicator_le_self _ _ _))]
          refine Finset.sum_congr rfl fun a' _ => ?_
          by_cases h : ¬ Nat.Coprime (vecGcd a') q <;> simp [h, w]
      _ ≤ ∑ p ∈ q.primeFactors, (p : ℝ)⁻¹ ^ (k + 1) := badVec_prob_le_primeFactors (k + 1) q
  rw [hdiff_split]
  exact (abs_add_le _ _).trans (add_le_add le_rfl hbad_sum)

/-- **Lemma 4.3 (Exponential tail form)** ([BrakerskiLangloisPeikertRegevStehle2013], pp. 13–14):
for `1 ≤ k` (`2 ≤ k + 1`), the reduction advantage loss is at most
`(2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ) + 2)`. -/
theorem firstErrorless_advantage_le_two_pow {k m q : ℕ} (hk : 1 ≤ k) [NeZero q]
    (Ufn : ∀ a' : Fin (k + 1) → ZMod q, Nat.Coprime (vecGcd a') q →
      Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q))
    (hU_unit : ∀ a' h, IsUnit (Ufn a' h).det)
    (hU_col : ∀ a' h i, (Ufn a' h) i 0 = a' i)
    (φ : Measure UnitAddCircle) [IsProbabilityMeasure φ]
    {A : ((Fin (k + 1) → ZMod q) × UnitAddCircle) ×
      (Fin m → (Fin (k + 1) → ZMod q) × UnitAddCircle) → ℝ}
    (hA_meas : Measurable A) (hA_bd : ∀ y, A y ∈ Set.Icc 0 1) :
    |∫ y, A y ∂(firstErrorlessRealAvg (k + 1) m q φ) -
        ∫ y, A y ∂(firstErrorlessUnif (k + 1) m q)| ≤
      |∫ xs, firstErrorlessReduceDist Ufn A xs ∂(lweRealAvg k m q φ) -
          ∫ xs, firstErrorlessReduceDist Ufn A xs ∂(lweUnif k m q)| +
        (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ) + 2) :=
  (firstErrorless_advantage_le Ufn hU_unit hU_col φ hA_meas hA_bd).trans
    (add_le_add le_rfl (sum_primeFactors_inv_pow_le (k + 1) q (by omega)))

end FirstErrorlessLWE

end Cslib.Crypto.LWE.ExtendedLWE
