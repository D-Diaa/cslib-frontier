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
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Polynomial Characterization for Quantum Signal Processing

This module formalizes the polynomial algebra, parity/conjugation predicates, and constructive
factorization theorems underlying `SU(2)` Quantum Signal Processing
([GilyenSuLowWiebe2019], §3.1, Theorems 4–5 and Lemma 6, pp. 10–12):

1. **Parity, conjugation, and real/imaginary decomposition (`HasParity`, `starPoly`, `rePoly`,
   `imPoly`):** coefficient parity `i ≡ p (mod 2)` (`0` has every parity), coefficientwise
   conjugation `P^*`, and `P(x) = (rePoly P)(x) + I * (imPoly P)(x)` on `ℝ`.
2. **Single-polynomial QSP completion (`exists_Q_of_P`, `exists_P_of_Q`,
   `exists_Q_iff_of_P`, `exists_P_iff_of_Q`):** exact characterization of complex QSP polynomials
   `P` and `Q` satisfying the Theorem 3 unitarity identity `|P(x)|^2 + (1 - x^2)|Q(x)|^2 = 1`
   ([GilyenSuLowWiebe2019], Theorem 4, p. 10).
3. **Even nonnegative polynomial SOS decomposition (`even_nonneg_eq_sq_add_one_sub_sq`):**
   every even real polynomial `A` of degree `≤ 2k` with `A(x) ≥ 0` on `[-1, 1]` decomposes as
   `B^2 + (1 - X^2) C^2` with `deg B ≤ k`, `deg C < k`, and opposite parities
   ([GilyenSuLowWiebe2019], Lemma 6, pp. 11–12).
4. **Real-part QSP completion (`exists_complex_qsp_of_real`,
   `exists_complex_qsp_of_real_iff`):** every real pair `(P_R, Q_R)` satisfying the parity,
   degree, and `P_R(x)^2 + (1 - x^2) Q_R(x)^2 ≤ 1` bounds lifts to a full complex QSP pair
   `(P, Q)` with `rePoly P = P_R` and `rePoly Q = Q_R` ([GilyenSuLowWiebe2019], Theorem 5, p. 11).

## References

* [A. Gilyén, Y. Su, G. H. Low, N. Wiebe, *Quantum singular value transformation and beyond:
  exponential improvements for quantum matrix arithmetics*][GilyenSuLowWiebe2019], §3.1.
-/

public section

namespace Cslib.Quantum.QSVT

open Polynomial Finset
open scoped BigOperators ComplexOrder

/-! ### Parity, Conjugation, and Real/Imaginary Parts -/

section ParityAndConjugation

/-- Parity predicate on polynomials: `HasParity P p` holds iff every coefficient of index
`i ≢ p (mod 2)` vanishes. Note `0` satisfies `HasParity 0 p` for every `p`. -/
@[expose] def HasParity {R : Type*} [Semiring R] (P : Polynomial R) (p : ℕ) : Prop :=
  ∀ i : ℕ, i % 2 ≠ p % 2 → P.coeff i = 0

/-- Polynomial obtained by conjugating every coefficient (`P^*` in [GilyenSuLowWiebe2019]). -/
@[expose] noncomputable def starPoly (P : Polynomial ℂ) : Polynomial ℂ :=
  P.map (starRingEnd ℂ)

/-- Polynomial obtained by taking the real part of every coefficient (`P_ℝ`). -/
@[expose] noncomputable def rePoly (P : Polynomial ℂ) : Polynomial ℝ :=
  P.sum fun e a => C a.re * X ^ e

/-- Polynomial obtained by taking the imaginary part of every coefficient (`Im(P)`). -/
@[expose] noncomputable def imPoly (P : Polynomial ℂ) : Polynomial ℝ :=
  P.sum fun e a => C a.im * X ^ e

private lemma coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → Polynomial R)
    (n : ℕ) : (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s h ih => rw [Finset.sum_cons, Finset.sum_cons, Polynomial.coeff_add, ih]

private lemma eq_zero_of_degree_lt_zero {R : Type*} [Semiring R] {Q : Polynomial R}
    (hQ : Q.degree < ((0 : ℕ) : WithBot ℕ)) : Q = 0 := by
  ext m
  exact (Polynomial.degree_lt_iff_coeff_zero Q 0).mp hQ m (Nat.zero_le m)

private lemma natDegree_le_of_coeff_zero {R : Type*} [Semiring R] {P : Polynomial R} {n : ℕ}
    (h : ∀ m, n < m → P.coeff m = 0) : P.natDegree ≤ n :=
  Polynomial.natDegree_le_iff_degree_le.mpr
    ((Polynomial.degree_le_iff_coeff_zero P n).mpr fun m hm => h m (by exact_mod_cast hm))

@[simp]
theorem starPoly_coeff (P : Polynomial ℂ) (i : ℕ) :
    (starPoly P).coeff i = star (P.coeff i) :=
  Polynomial.coeff_map _ i

@[simp]
theorem starPoly_eval (P : Polynomial ℂ) (z : ℂ) :
    (starPoly P).eval z = star (P.eval (star z)) := by
  rw [starPoly, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.eval_eq_sum,
    Polynomial.sum_def, Polynomial.sum_def, Complex.star_def, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

theorem starPoly_eval_ofReal (P : Polynomial ℂ) (x : ℝ) :
    (starPoly P).eval (x : ℂ) = star (P.eval (x : ℂ)) := by
  simp [starPoly_eval]

@[simp]
theorem starPoly_zero : starPoly 0 = 0 := by
  rw [starPoly, Polynomial.map_zero]

@[simp]
theorem starPoly_one : starPoly 1 = 1 := by
  rw [starPoly, Polynomial.map_one]

@[simp]
theorem starPoly_X : starPoly X = X := by
  rw [starPoly, Polynomial.map_X]

@[simp]
theorem starPoly_C (c : ℂ) : starPoly (C c) = C (star c) := by
  rw [starPoly, Polynomial.map_C]
  rfl

@[simp]
theorem starPoly_add (P Q : Polynomial ℂ) : starPoly (P + Q) = starPoly P + starPoly Q := by
  rw [starPoly, Polynomial.map_add]; rfl

@[simp]
theorem starPoly_sub (P Q : Polynomial ℂ) : starPoly (P - Q) = starPoly P - starPoly Q := by
  rw [starPoly, Polynomial.map_sub]; rfl

@[simp]
theorem starPoly_mul (P Q : Polynomial ℂ) : starPoly (P * Q) = starPoly P * starPoly Q := by
  rw [starPoly, Polynomial.map_mul]; rfl

@[simp]
theorem starPoly_pow (P : Polynomial ℂ) (n : ℕ) : starPoly (P ^ n) = starPoly P ^ n := by
  rw [starPoly, Polynomial.map_pow]; rfl

@[simp]
theorem starPoly_starPoly (P : Polynomial ℂ) : starPoly (starPoly P) = P := by
  ext i
  simp

@[simp]
theorem starPoly_degree (P : Polynomial ℂ) : (starPoly P).degree = P.degree :=
  Polynomial.degree_map_eq_of_injective (starRingEnd ℂ).injective P

@[simp]
theorem starPoly_natDegree (P : Polynomial ℂ) : (starPoly P).natDegree = P.natDegree :=
  Polynomial.natDegree_map_eq_of_injective (starRingEnd ℂ).injective P

@[simp]
theorem rePoly_coeff (P : Polynomial ℂ) (i : ℕ) : (rePoly P).coeff i = (P.coeff i).re := by
  rw [rePoly, Polynomial.sum_def, coeff_finset_sum]
  by_cases hi : i ∈ P.support
  · rw [Finset.sum_eq_single i (fun b _ hb => by simp [coeff_C_mul, coeff_X_pow, Ne.symm hb])
      (fun hni => absurd hi hni)]
    simp [coeff_C_mul, coeff_X_pow]
  · rw [Finset.sum_eq_zero fun b hb => by
        have hne : b ≠ i := fun h => hi (h ▸ hb)
        simp [coeff_C_mul, coeff_X_pow, Ne.symm hne],
      Polynomial.notMem_support_iff.mp hi, Complex.zero_re]

@[simp]
theorem imPoly_coeff (P : Polynomial ℂ) (i : ℕ) : (imPoly P).coeff i = (P.coeff i).im := by
  rw [imPoly, Polynomial.sum_def, coeff_finset_sum]
  by_cases hi : i ∈ P.support
  · rw [Finset.sum_eq_single i (fun b _ hb => by simp [coeff_C_mul, coeff_X_pow, Ne.symm hb])
      (fun hni => absurd hi hni)]
    simp [coeff_C_mul, coeff_X_pow]
  · rw [Finset.sum_eq_zero fun b hb => by
        have hne : b ≠ i := fun h => hi (h ▸ hb)
        simp [coeff_C_mul, coeff_X_pow, Ne.symm hne],
      Polynomial.notMem_support_iff.mp hi, Complex.zero_im]

private lemma eval_map_ofRealHom (F : Polynomial ℝ) (x : ℝ) :
    (F.map Complex.ofRealHom).eval (x : ℂ) = ((F.eval x : ℝ) : ℂ) := by
  rw [Polynomial.eval_map, ← Complex.ofRealHom_eq_coe, Polynomial.eval₂_hom,
    Complex.ofRealHom_eq_coe]

/-- Evaluation decomposition `P(x) = (rePoly P)(x) + I * (imPoly P)(x)` at real `x`. -/
theorem eval_ofReal_eq_rePoly_add_I_imPoly (P : Polynomial ℂ) (x : ℝ) :
    P.eval (x : ℂ) = (((rePoly P).eval x : ℝ) : ℂ) + Complex.I * (((imPoly P).eval x : ℝ) : ℂ) := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
      have hre : rePoly (P₁ + P₂) = rePoly P₁ + rePoly P₂ := by ext i; simp
      have him : imPoly (P₁ + P₂) = imPoly P₁ + imPoly P₂ := by ext i; simp
      rw [eval_add, hre, him, eval_add, eval_add, ih₁, ih₂]
      push_cast; ring
  | monomial n a =>
      have hre : rePoly (monomial n a) = C a.re * X ^ n := by
        ext i
        simp only [rePoly_coeff, coeff_monomial, coeff_C_mul, coeff_X_pow]
        split_ifs with h <;> simp [h]
      have him : imPoly (monomial n a) = C a.im * X ^ n := by
        ext i
        simp only [imPoly_coeff, coeff_monomial, coeff_C_mul, coeff_X_pow]
        split_ifs with h <;> simp [h]
      rw [hre, him, ← C_mul_X_pow_eq_monomial]
      simp only [eval_mul, eval_C, eval_pow, eval_X]
      have hc : a = (a.re : ℂ) + Complex.I * (a.im : ℂ) := by apply Complex.ext <;> simp
      conv_lhs => rw [hc]
      push_cast; ring

theorem rePoly_eq_iff_re_eval {P : Polynomial ℂ} {P_R : Polynomial ℝ} :
    rePoly P = P_R ↔ ∀ x : ℝ, (P.eval (x : ℂ)).re = P_R.eval x := by
  constructor
  · rintro rfl x
    rw [eval_ofReal_eq_rePoly_add_I_imPoly]
    simp
  · intro h
    have hmap : (rePoly P).map Complex.ofRealHom = P_R.map Complex.ofRealHom := by
      apply Polynomial.eq_of_infinite_eval_eq
      have hinf : (Complex.ofReal '' Set.Icc (-1 : ℝ) 1).Infinite :=
        (Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)).image Complex.ofReal_injective.injOn
      refine hinf.mono ?_
      rintro z ⟨x, _, rfl⟩
      have hre : (rePoly P).eval x = (P.eval (x : ℂ)).re := by
        rw [eval_ofReal_eq_rePoly_add_I_imPoly]; simp
      have hEq : (rePoly P).eval x = P_R.eval x := hre.trans (h x)
      change (Polynomial.map Complex.ofRealHom (rePoly P)).eval (x : ℂ) =
        (Polynomial.map Complex.ofRealHom P_R).eval (x : ℂ)
      rw [eval_map_ofRealHom, eval_map_ofRealHom, hEq]
    ext i
    have hi := congrArg (fun Q : Polynomial ℂ => (Q.coeff i).re) hmap
    simpa [Polynomial.coeff_map] using hi

lemma HasParity.zero {R : Type*} [Semiring R] (p : ℕ) : HasParity (0 : Polynomial R) p :=
  fun _ _ => rfl

lemma HasParity.const {R : Type*} [Semiring R] (c : R) : HasParity (C c) 0 := by
  intro i hi
  cases i with
  | zero => exact absurd rfl hi
  | succ i => simp

lemma HasParity.one {R : Type*} [Semiring R] : HasParity (1 : Polynomial R) 0 := by
  rw [← C_1]
  exact HasParity.const 1

lemma HasParity.X {R : Type*} [Semiring R] : HasParity (Polynomial.X : Polynomial R) 1 := by
  intro i hi
  rcases i with _ | _ | i <;> simp [coeff_X] at hi ⊢

lemma HasParity.add {R : Type*} [Semiring R] {P Q : Polynomial R} {p : ℕ}
    (hP : HasParity P p) (hQ : HasParity Q p) : HasParity (P + Q) p := by
  intro i hi
  simp [hP i hi, hQ i hi]

lemma HasParity.sub {R : Type*} [Ring R] {P Q : Polynomial R} {p : ℕ}
    (hP : HasParity P p) (hQ : HasParity Q p) : HasParity (P - Q) p := by
  intro i hi
  simp [hP i hi, hQ i hi]

lemma HasParity.C_mul {R : Type*} [Semiring R] (c : R) {P : Polynomial R} {p : ℕ}
    (hP : HasParity P p) : HasParity (C c * P) p := by
  intro i hi
  simp [hP i hi]

lemma HasParity.mod_two {R : Type*} [Semiring R] {P : Polynomial R} {p q : ℕ}
    (hpq : p % 2 = q % 2) (hP : HasParity P p) : HasParity P q := by
  intro i hi
  exact hP i (hpq ▸ hi)

lemma HasParity.mul {R : Type*} [Semiring R] {P Q : Polynomial R} {p q : ℕ}
    (hP : HasParity P p) (hQ : HasParity Q q) : HasParity (P * Q) (p + q) := by
  intro i hi
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun ab hab => ?_
  rw [Finset.mem_antidiagonal] at hab
  by_cases ha : ab.1 % 2 = p % 2
  · have hb : ab.2 % 2 ≠ q % 2 := by omega
    rw [hQ ab.2 hb, mul_zero]
  · rw [hP ab.1 ha, zero_mul]

lemma HasParity.pow {R : Type*} [Semiring R] {P : Polynomial R} {p : ℕ}
    (hP : HasParity P p) (n : ℕ) : HasParity (P ^ n) (p * n) := by
  induction n with
  | zero => simpa using HasParity.one
  | succ n ih =>
      rw [pow_succ, Nat.mul_succ]
      exact ih.mul hP

lemma hasParity_X_sq {R : Type*} [Semiring R] :
    HasParity (Polynomial.X ^ 2 : Polynomial R) 0 := by
  rw [sq]
  exact (HasParity.X.mul HasParity.X).mod_two (by decide)

lemma HasParity.starPoly {P : Polynomial ℂ} {p : ℕ} (hP : HasParity P p) :
    HasParity (starPoly P) p := by
  intro i hi
  simp [hP i hi]

lemma HasParity.rePoly {P : Polynomial ℂ} {p : ℕ} (hP : HasParity P p) :
    HasParity (rePoly P) p := by
  intro i hi
  simp [hP i hi]

lemma HasParity.map_ofReal {P : Polynomial ℝ} {p : ℕ} (hP : HasParity P p) :
    HasParity (P.map Complex.ofRealHom) p := by
  intro i hi
  simp [Polynomial.coeff_map, hP i hi]

lemma HasParity.eval_neg {R : Type*} [CommRing R] {P : Polynomial R} {p : ℕ}
    (hP : HasParity P p) (x : R) :
    P.eval (-x) = (if p % 2 = 0 then 1 else -1) * P.eval x := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hip : i % 2 = p % 2
  · rw [neg_pow]
    obtain ⟨m, hm⟩ : ∃ m, i = 2 * m + i % 2 := ⟨i / 2, by omega⟩
    have hpow : (-1 : R) ^ i = if p % 2 = 0 then 1 else -1 := by
      rcases Nat.mod_two_eq_zero_or_one p with hp | hp <;>
        rcases Nat.mod_two_eq_zero_or_one i with hi2 | hi2
      · have hev : Even i := ⟨m, by omega⟩
        rw [hp, hev.neg_one_pow]; rfl
      · omega
      · omega
      · have hodd : Odd i := ⟨m, by omega⟩
        rw [hp, hodd.neg_one_pow]; simp
    rw [hpow]
    ring
  · have hz := hP i hip
    simp [hz]

lemma hasParity_comp_X_sq {R : Type*} [CommSemiring R] (Q : Polynomial R) :
    HasParity (Q.comp (X ^ 2)) 0 := by
  rw [Polynomial.comp_eq_sum_left]
  intro i hi
  rw [Polynomial.sum_def, coeff_finset_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  simp only [Polynomial.coeff_C_mul, ← pow_mul, mul_comm 2 k, Polynomial.coeff_X_pow]
  split_ifs with hk
  · subst hk; omega
  · simp

lemma natDegree_comp_X_sq_le {R : Type*} [CommSemiring R] (Q : Polynomial R) :
    (Q.comp (X ^ 2)).natDegree ≤ 2 * Q.natDegree := by
  refine natDegree_le_of_coeff_zero fun n hn => ?_
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, coeff_finset_sum]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hle : k ≤ Q.natDegree := Polynomial.le_natDegree_of_mem_supp k hk
  simp only [Polynomial.coeff_C_mul, ← pow_mul, mul_comm 2 k, Polynomial.coeff_X_pow]
  split_ifs with hnk
  · omega
  · simp

private lemma rePoly_map_ofReal_mul (Q : Polynomial ℝ) (H : Polynomial ℂ) :
    rePoly (Q.map Complex.ofRealHom * H) = Q * rePoly H := by
  ext i
  rw [rePoly_coeff, Polynomial.coeff_mul, Polynomial.coeff_mul,
    show ((∑ x ∈ antidiagonal i, (Q.map Complex.ofRealHom).coeff x.1 * H.coeff x.2).re) =
      ∑ x ∈ antidiagonal i, ((Q.map Complex.ofRealHom).coeff x.1 * H.coeff x.2).re from
      map_sum Complex.reAddGroupHom _ _]
  refine Finset.sum_congr rfl fun ab _ => ?_
  simp [Polynomial.coeff_map]

private lemma rePoly_map_ofReal (F : Polynomial ℝ) :
    rePoly (F.map Complex.ofRealHom) = F := by
  ext i
  simp [Polynomial.coeff_map]

private lemma starPoly_eq_self_of_real {P : Polynomial ℂ} (h : starPoly P = P) :
    (rePoly P).map Complex.ofRealHom = P := by
  ext i
  have hi := congrArg (fun Q : Polynomial ℂ => Q.coeff i) h
  rw [starPoly_coeff, Complex.star_def] at hi
  apply Complex.ext
  · simp [Polynomial.coeff_map]
  · have him := congrArg Complex.im hi
    simp only [Complex.conj_im] at him
    have : (P.coeff i).im = 0 := by linarith
    simp [Polynomial.coeff_map, this]

private noncomputable def halveEven {R : Type*} [Semiring R] (A : Polynomial R) : Polynomial R :=
  ∑ i ∈ Finset.range (A.natDegree / 2 + 1), C (A.coeff (2 * i)) * X ^ i

private lemma halveEven_comp_X_sq {R : Type*} [CommSemiring R] {A : Polynomial R}
    (hA : HasParity A 0) : (halveEven A).comp (X ^ 2) = A := by
  ext n
  simp only [halveEven, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.X_pow_comp, coeff_finset_sum]
  by_cases hn : n % 2 = 0
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    by_cases hk : k ∈ Finset.range (A.natDegree / 2 + 1)
    · rw [Finset.sum_eq_single k]
      · rw [coeff_C_mul, ← pow_mul, coeff_X_pow]
        simp only [ite_true, mul_one]
      · intro b _ hb
        have hne : 2 * k ≠ 2 * b := by omega
        rw [coeff_C_mul, ← pow_mul, coeff_X_pow]
        simp only [hne, ite_false, mul_zero]
      · intro hnk
        exact absurd hk hnk
    · rw [Finset.sum_eq_zero]
      · symm
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        rw [Finset.mem_range] at hk
        omega
      · intro b hb
        rw [Finset.mem_range] at hk hb
        have hne : 2 * k ≠ 2 * b := by omega
        rw [coeff_C_mul, ← pow_mul, coeff_X_pow]
        simp only [hne, ite_false, mul_zero]
  · rw [hA n (by simp [hn]), Finset.sum_eq_zero]
    intro b _
    have hne : n ≠ 2 * b := by omega
    rw [coeff_C_mul, ← pow_mul, coeff_X_pow]
    simp only [hne, ite_false, mul_zero]

private lemma halveEven_natDegree_le {R : Type*} [Semiring R] (A : Polynomial R) :
    (halveEven A).natDegree ≤ A.natDegree / 2 := by
  refine natDegree_le_of_coeff_zero fun n hn => ?_
  simp only [halveEven, coeff_finset_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  refine Finset.sum_eq_zero fun b hb => ?_
  rw [Finset.mem_range] at hb
  have hne : n ≠ b := by omega
  simp [hne]

private lemma isRoot_quot_of_nonneg_on_Ioo {F Q : Polynomial ℝ} {a r b : ℝ}
    (har : a < r) (hrb : r < b) (hF : ∀ y ∈ Set.Ioo a b, 0 ≤ F.eval y)
    (heq : F = (X - C r) * Q) : Q.IsRoot r := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp Q.continuous.continuousAt
      (-Q.eval r / 2) (by linarith)
    set ε := min (δ / 2) ((b - r) / 2)
    have hεpos : 0 < ε := lt_min (by linarith) (by linarith)
    set y := r + ε
    have hy_mem : y ∈ Set.Ioo a b := ⟨by linarith, by linarith [min_le_right (δ / 2) ((b - r) / 2)]⟩
    have hy_dist : dist y r < δ := by
      rw [Real.dist_eq, show y - r = ε by ring, abs_of_pos hεpos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hQy : Q.eval y < 0 := by linarith [(abs_lt.mp (hδ hy_dist)).2]
    have hFy : F.eval y < 0 := by
      rw [heq, eval_mul, eval_sub, eval_X, eval_C]
      exact mul_neg_of_pos_of_neg (by linarith) hQy
    exact absurd (hF y hy_mem) (not_le.mpr hFy)
  · obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp Q.continuous.continuousAt
      (Q.eval r / 2) (by linarith)
    set ε := min (δ / 2) ((r - a) / 2)
    have hεpos : 0 < ε := lt_min (by linarith) (by linarith)
    set y := r - ε
    have hy_mem : y ∈ Set.Ioo a b := ⟨by linarith [min_le_right (δ / 2) ((r - a) / 2)], by linarith⟩
    have hy_dist : dist y r < δ := by
      rw [Real.dist_eq, show y - r = -ε by ring, abs_neg, abs_of_pos hεpos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hQy : 0 < Q.eval y := by linarith [(abs_lt.mp (hδ hy_dist)).1]
    have hFy : F.eval y < 0 := by
      rw [heq, eval_mul, eval_sub, eval_X, eval_C]
      exact mul_neg_of_neg_of_pos (by linarith) hQy
    exact absurd (hF y hy_mem) (not_le.mpr hFy)

private lemma eval_nonneg_of_punctured_Ioo {Q : Polynomial ℝ} {a r b : ℝ}
    (hab : a < b) (hr : r ∈ Set.Icc a b) (hQ : ∀ y ∈ Set.Ioo a b, y ≠ r → 0 ≤ Q.eval y) :
    0 ≤ Q.eval r := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp Q.continuous.continuousAt
    (-Q.eval r / 2) (by linarith)
  have hmid : ∃ y ∈ Set.Ioo a b, y ≠ r ∧ dist y r < δ := by
    by_cases hr_lt : r < b
    · set ε := min (δ / 2) ((b - r) / 2)
      have hε : 0 < ε := lt_min (by linarith) (by linarith)
      refine ⟨r + ε, ⟨lt_of_le_of_lt hr.1 (by linarith),
        by linarith [min_le_right (δ / 2) ((b - r) / 2)]⟩, by linarith, ?_⟩
      rw [Real.dist_eq, show r + ε - r = ε by ring, abs_of_pos hε]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    · have hrb : r = b := le_antisymm hr.2 (le_of_not_gt hr_lt)
      set ε := min (δ / 2) ((r - a) / 2)
      have hε : 0 < ε := lt_min (by linarith) (by linarith [sub_pos.mpr (by linarith : a < r)])
      refine ⟨r - ε, ⟨by linarith [min_le_right (δ / 2) ((r - a) / 2)],
        by linarith⟩, by linarith, ?_⟩
      rw [Real.dist_eq, show r - ε - r = -ε by ring, abs_neg, abs_of_pos hε]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  obtain ⟨y, hy_mem, hy_ne, hy_dist⟩ := hmid
  have hQy : Q.eval y < 0 := by linarith [(abs_lt.mp (hδ hy_dist)).2]
  exact absurd (hQ y hy_mem hy_ne) (not_le.mpr hQy)

private lemma realPoly_dvd_quadratic_of_complex_root {F : Polynomial ℝ} {z : ℂ}
    (hz : (F.map Complex.ofRealHom).IsRoot z) (hzim : z.im ≠ 0) :
    ∃ F₁ : Polynomial ℝ,
      let Q₂ : Polynomial ℝ := X ^ 2 - C (2 * z.re) * X + C (z.re ^ 2 + z.im ^ 2)
      F = Q₂ * F₁ ∧ Q₂.map Complex.ofRealHom = (X - C z) * (X - C (star z)) := by
  obtain ⟨G, hG⟩ := Polynomial.dvd_iff_isRoot.mpr hz
  have hG_root : G.IsRoot (star z) := by
    have hzconj : (F.map Complex.ofRealHom).eval (star z) = 0 := by
      have hev : (F.map Complex.ofRealHom).eval (star z) =
          star ((F.map Complex.ofRealHom).eval z) := by
        have hs : starPoly (F.map Complex.ofRealHom) = F.map Complex.ofRealHom := by
          ext i; simp [Polynomial.coeff_map]
        conv_lhs => rw [← hs]
        rw [starPoly_eval, star_star]
      rw [hev, hz, star_zero]
    have hne_root : star z - z ≠ 0 := by
      intro heq
      have him := congrArg Complex.im heq
      rw [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.zero_im] at him
      exact hzim (by linarith)
    rw [hG, eval_mul, eval_sub, eval_X, eval_C] at hzconj
    exact (mul_eq_zero.mp hzconj).resolve_left hne_root
  obtain ⟨H, hH⟩ := Polynomial.dvd_iff_isRoot.mpr hG_root
  set Q₂ : Polynomial ℝ := X ^ 2 - C (2 * z.re) * X + C (z.re ^ 2 + z.im ^ 2)
  have hQ₂_map : Q₂.map Complex.ofRealHom = (X - C z) * (X - C (star z)) := by
    have hz_add : C z + C (star z) = C ((2 * z.re : ℝ) : ℂ) := by
      rw [← map_add]; congr 1
      apply Complex.ext
      · rw [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.ofReal_re]; ring
      · rw [Complex.add_im, Complex.star_def, Complex.conj_im, Complex.ofReal_im]; ring
    have hz_mul : C z * C (star z) = C ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) := by
      rw [← map_mul]; congr 1
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_apply]
      push_cast; ring
    calc Q₂.map Complex.ofRealHom
        = X ^ 2 - C ((2 * z.re : ℝ) : ℂ) * X + C ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) := by
          simp [Q₂]
      _ = X ^ 2 - (C z + C (star z)) * X + C z * C (star z) := by rw [hz_add, hz_mul]
      _ = (X - C z) * (X - C (star z)) := by ring
  have hFH : F.map Complex.ofRealHom = Q₂.map Complex.ofRealHom * H := by
    rw [hG, hH, hQ₂_map]; ring
  refine ⟨rePoly H, ?_, hQ₂_map⟩
  calc F = rePoly (F.map Complex.ofRealHom) := (rePoly_map_ofReal F).symm
    _ = rePoly (Q₂.map Complex.ofRealHom * H) := by rw [hFH]
    _ = Q₂ * rePoly H := rePoly_map_ofReal_mul Q₂ H

private lemma quadratic_natDegree_eq_two (a c : ℝ) :
    (X ^ 2 - C a * X + C c : Polynomial ℝ).natDegree = 2 := by
  have hsub_deg : (C a * X - C c : Polynomial ℝ).degree < (X ^ 2 : Polynomial ℝ).degree := by
    compute_degree!
  have hlt : (C a * X - C c : Polynomial ℝ).natDegree < (X ^ 2 : Polynomial ℝ).natDegree := by
    by_cases h0 : C a * X - C c = 0
    · simp [h0]
    · exact Polynomial.natDegree_lt_natDegree h0 hsub_deg
  rw [show X ^ 2 - C a * X + C c = X ^ 2 - (C a * X - C c) by ring,
    Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt]
  simp

/-- Real polynomial `F` nonnegative on all `ℝ` factors over `ℂ[X]` as `W * starPoly W` with
`2 * W.natDegree ≤ F.natDegree`. -/
private lemma nonneg_dvd_sq_sub_C {F : Polynomial ℝ} {r : ℝ}
    (hF : ∀ y : ℝ, 0 ≤ F.eval y) (hr : F.IsRoot r) :
    ∃ F₁ : Polynomial ℝ, F = (X - C r) ^ 2 * F₁ ∧ ∀ y : ℝ, 0 ≤ F₁.eval y := by
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hr
  have hQ_root : Q.IsRoot r :=
    isRoot_quot_of_nonneg_on_Ioo (a := r - 1) (b := r + 1) (by linarith) (by linarith)
      (fun y _ => hF y) hQ
  obtain ⟨F₁, hF₁⟩ := Polynomial.dvd_iff_isRoot.mpr hQ_root
  have hF_eq : F = (X - C r) ^ 2 * F₁ := by rw [hQ, hF₁]; ring
  refine ⟨F₁, hF_eq, fun y => ?_⟩
  have hne : ∀ t : ℝ, t ≠ r → 0 ≤ F₁.eval t := fun t htr => by
    have hval := hF t
    rw [hF_eq, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at hval
    exact nonneg_of_mul_nonneg_right hval (sq_pos_of_ne_zero (sub_ne_zero.mpr htr))
  by_cases hyr : y = r
  · subst hyr
    exact eval_nonneg_of_punctured_Ioo (a := y - 1) (b := y + 1) (by linarith)
      ⟨by linarith, by linarith⟩ fun t _ htr => hne t htr
  · exact hne y hyr

/-- Real polynomial `F` nonnegative on all `ℝ` factors over `ℂ[X]` as `W * starPoly W` with
`2 * W.natDegree ≤ F.natDegree`. -/
private lemma nonneg_realPoly_eq_mul_star :
    ∀ (n : ℕ) (F : Polynomial ℝ), F.natDegree ≤ n → (∀ y : ℝ, 0 ≤ F.eval y) →
      ∃ W : Polynomial ℂ, 2 * W.natDegree ≤ F.natDegree ∧
        F.map Complex.ofRealHom = W * starPoly W
  | 0, F, hn, hF => by
      set c := F.coeff 0
      have hC : F = C c := Polynomial.eq_C_of_natDegree_le_zero hn
      have hc : 0 ≤ c := by
        have h0 := hF 0
        rwa [hC, Polynomial.eval_C] at h0
      refine ⟨C (Real.sqrt c : ℂ), by simp, ?_⟩
      rw [hC, Polynomial.map_C, starPoly_C, ← map_mul]
      congr 1
      rw [Complex.star_def, Complex.ofRealHom_eq_coe, Complex.conj_ofReal,
        ← Complex.ofReal_mul, Real.mul_self_sqrt hc]
  | n + 1, F, hn, hF => by
      by_cases hdeg : F.natDegree ≤ n
      · exact nonneg_realPoly_eq_mul_star n F hdeg hF
      have hF_deg : F.natDegree = n + 1 := by omega
      have hF_ne : F ≠ 0 := fun h => by simp [h] at hF_deg
      have hdeg_pos : 0 < (F.map Complex.ofRealHom).degree := by
        rw [Polynomial.degree_map_eq_of_injective Complex.ofRealHom.injective,
          Polynomial.degree_eq_natDegree hF_ne, hF_deg]
        exact_mod_cast Nat.succ_pos n
      obtain ⟨z, hz⟩ := Complex.exists_root hdeg_pos
      by_cases hzim : z.im = 0
      · set r := z.re
        have hr_eq : (r : ℂ) = z := by apply Complex.ext <;> simp [hzim, r]
        have hr_root : F.IsRoot r := by
          have hz' := hz
          rw [Polynomial.IsRoot, ← hr_eq, eval_map_ofRealHom] at hz'
          exact Complex.ofReal_injective hz'
        obtain ⟨F₁, hF_eq, hF₁_nonneg⟩ := nonneg_dvd_sq_sub_C hF hr_root
        have hF₁_ne : F₁ ≠ 0 := fun h => by rw [h, mul_zero] at hF_eq; exact hF_ne hF_eq
        have hsq_deg : ((X - C r : Polynomial ℝ) ^ 2).natDegree = 2 := by
          rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
        have hF₁_deg : F.natDegree = 2 + F₁.natDegree := by
          rw [hF_eq, Polynomial.natDegree_mul (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero r)) hF₁_ne,
            hsq_deg]
        obtain ⟨W₁, hW₁_deg, hW₁⟩ := nonneg_realPoly_eq_mul_star n F₁ (by omega) hF₁_nonneg
        refine ⟨(X - C (r : ℂ)) * W₁, ?_, ?_⟩
        · have h1 : ((X - C (r : ℂ)) * W₁).natDegree ≤ 1 + W₁.natDegree :=
            (Polynomial.natDegree_mul_le).trans (by simp)
          omega
        · rw [hF_eq, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
            Polynomial.map_C, Complex.ofRealHom_eq_coe, hW₁, starPoly_mul, starPoly_sub,
            starPoly_X, starPoly_C]
          have hstar : star (r : ℂ) = (r : ℂ) := by simp
          rw [hstar]
          ring
      · obtain ⟨F₁, hF_eq, hQ₂_map⟩ := realPoly_dvd_quadratic_of_complex_root hz hzim
        set Q₂ : Polynomial ℝ := X ^ 2 - C (2 * z.re) * X + C (z.re ^ 2 + z.im ^ 2)
        have hQ₂_pos : ∀ y : ℝ, 0 < Q₂.eval y := fun y => by
          have hsq : Q₂.eval y = (y - z.re) ^ 2 + z.im ^ 2 := by simp [Q₂]; ring
          rw [hsq]
          exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hzim)
        have hF₁_ne : F₁ ≠ 0 := fun h => by rw [h, mul_zero] at hF_eq; exact hF_ne hF_eq
        have hF₁_nonneg : ∀ y : ℝ, 0 ≤ F₁.eval y := fun y => by
          have hval := hF y
          rw [hF_eq, eval_mul] at hval
          exact nonneg_of_mul_nonneg_right hval (hQ₂_pos y)
        have hQ₂_deg : Q₂.natDegree = 2 :=
          quadratic_natDegree_eq_two (2 * z.re) (z.re ^ 2 + z.im ^ 2)
        have hQ₂_ne : Q₂ ≠ 0 := fun h => by simp [h] at hQ₂_deg
        have hF₁_deg : F.natDegree = 2 + F₁.natDegree := by
          rw [hF_eq, Polynomial.natDegree_mul hQ₂_ne hF₁_ne, hQ₂_deg]
        obtain ⟨W₁, hW₁_deg, hW₁⟩ := nonneg_realPoly_eq_mul_star n F₁ (by omega) hF₁_nonneg
        refine ⟨(X - C z) * W₁, ?_, ?_⟩
        · have h1 : ((X - C z) * W₁).natDegree ≤ 1 + W₁.natDegree :=
            (Polynomial.natDegree_mul_le).trans (by simp)
          omega
        · rw [hF_eq, Polynomial.map_mul, hQ₂_map, hW₁, starPoly_mul, starPoly_sub, starPoly_X,
            starPoly_C]
          ring

private lemma eval_X_sq {R : Type*} [Semiring R] (x : R) :
    (X ^ 2 : Polynomial R).eval x = x ^ 2 := by
  rw [Polynomial.eval_X_pow]

private lemma starPoly_comp_X_sq (W : Polynomial ℂ) :
    starPoly (W.comp (X ^ 2)) = (starPoly W).comp (X ^ 2) := by
  rw [starPoly, Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X]
  rfl

private lemma rePoly_natDegree_le (P : Polynomial ℂ) :
    (rePoly P).natDegree ≤ P.natDegree :=
  natDegree_le_of_coeff_zero fun n hn => by
    rw [rePoly_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hn, Complex.zero_re]

private lemma rePoly_degree_le (P : Polynomial ℂ) :
    (rePoly P).degree ≤ P.degree := by
  rw [Polynomial.degree_le_iff_coeff_zero]
  intro m hm
  rw [rePoly_coeff, Polynomial.coeff_eq_zero_of_degree_lt hm, Complex.zero_re]

private lemma degree_lt_of_natDegree_le_pred {R : Type*} [Semiring R] {Q : Polynomial R}
    {k : ℕ} (hk : 1 ≤ k) (h : Q.natDegree ≤ k - 1) : Q.degree < (k : WithBot ℕ) :=
  lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast Nat.lt_of_le_pred hk h)

private lemma natDegree_le_pred_of_degree_lt {R : Type*} [Semiring R] {Q : Polynomial R}
    {k : ℕ} (hk : 1 ≤ k) (h : Q.degree < (k : WithBot ℕ)) : Q.natDegree ≤ k - 1 := by
  by_cases hQ : Q = 0
  · simp [hQ]
  · rw [Polynomial.degree_eq_natDegree hQ] at h
    have hlt : Q.natDegree < k := by exact_mod_cast h
    omega

private lemma eval_mul_star_ofReal (P : Polynomial ℂ) (x : ℝ) :
    P.eval (x : ℂ) * (starPoly P).eval (x : ℂ) = ((‖P.eval (x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
  rw [starPoly_eval_ofReal, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow]

private lemma eval_mul_star_I_mul {P : Polynomial ℂ} {p : ℕ} (hP : HasParity P p) (x : ℝ) :
    P.eval (Complex.I * (x : ℂ)) * (starPoly P).eval (Complex.I * (x : ℂ)) =
      (if p % 2 = 0 then 1 else -1) * ((‖P.eval (Complex.I * (x : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
  rw [starPoly_eval]
  have hstar : star (Complex.I * (x : ℂ)) = -(Complex.I * (x : ℂ)) := by
    rw [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
  rw [hstar, hP.eval_neg (Complex.I * (x : ℂ))]
  split_ifs with hp
  · rw [one_mul, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow, one_mul]
  · rw [neg_one_mul, star_neg, mul_neg, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    ring

private lemma coeff_comp_neg_X {R : Type*} [CommRing R] (P : Polynomial R) (n : ℕ) :
    (P.comp (-X)).coeff n = (-1 : R) ^ n * P.coeff n := by
  induction P using Polynomial.induction_on' generalizing n with
  | add P₁ P₂ ih₁ ih₂ =>
      rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ih₁, ih₂, mul_add]
  | monomial k a =>
      rw [← C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
        Polynomial.X_comp, neg_eq_neg_one_mul, mul_pow, ← C_1, ← C_neg, ← C_pow,
        mul_left_comm (C a), ← mul_assoc, ← C_mul, coeff_C_mul, coeff_C_mul, coeff_X_pow]
      split_ifs with hkn
      · subst hkn; ring
      · simp

private lemma hasParity_zero_iff_comp_neg_X {P : Polynomial ℝ} :
    HasParity P 0 ↔ P.comp (-X) = P := by
  constructor
  · intro hP
    ext n
    rw [coeff_comp_neg_X]
    by_cases hn : n % 2 = 0
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      rw [pow_mul, neg_one_sq, one_pow, one_mul]
    · rw [hP n (by simp [hn]), mul_zero]
  · intro hcomp n hn
    have hcoeff := congrArg (fun Q : Polynomial ℝ => Q.coeff n) hcomp
    rw [coeff_comp_neg_X] at hcoeff
    obtain ⟨m, hm⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
    have hodd : (-1 : ℝ) ^ n = -1 := by rw [hm, pow_add, pow_mul]; norm_num
    rw [hodd] at hcoeff
    linarith

private lemma hasParity_zero_of_mul_left {K G : Polynomial ℝ} (hKG : HasParity (K * G) 0)
    (hK : HasParity K 0) (hK_ne : K ≠ 0) : HasParity G 0 := by
  rw [hasParity_zero_iff_comp_neg_X]
  have h1 : (K * G).comp (-X) = K * G := hasParity_zero_iff_comp_neg_X.mp hKG
  rw [Polynomial.mul_comp, hasParity_zero_iff_comp_neg_X.mp hK] at h1
  exact mul_left_cancel₀ hK_ne h1

end ParityAndConjugation

/-! ### Theorem 4: Single-Polynomial QSP Completion -/

section Theorem4

private lemma halveEven_map_comp_X_sq {A : Polynomial ℝ} {A_C : Polynomial ℂ}
    (hA_par : HasParity A 0) (hA_map : A.map Complex.ofRealHom = A_C) :
    ((halveEven A).map Complex.ofRealHom).comp (X ^ 2) = A_C := by
  rw [← Polynomial.map_X (f := Complex.ofRealHom), ← Polynomial.map_pow, ← Polynomial.map_comp,
    halveEven_comp_X_sq hA_par, hA_map]

private lemma halveEven_eval_nonneg {A : Polynomial ℝ} {A_C : Polynomial ℂ}
    (hA_par : HasParity A 0) (hA_map : A.map Complex.ofRealHom = A_C)
    {y : ℝ} (hy : 0 ≤ y) :
    (((halveEven A).eval y : ℝ) : ℂ) = A_C.eval ((Real.sqrt y : ℝ) : ℂ) := by
  rw [← eval_map_ofRealHom]
  conv_lhs => rw [← Real.sq_sqrt hy]
  rw [Complex.ofReal_pow, ← eval_X_sq ((Real.sqrt y : ℝ) : ℂ), ← Polynomial.eval_comp,
    halveEven_map_comp_X_sq hA_par hA_map]

private lemma halveEven_eval_nonpos {A : Polynomial ℝ} {A_C : Polynomial ℂ}
    (hA_par : HasParity A 0) (hA_map : A.map Complex.ofRealHom = A_C)
    {y : ℝ} (hy : y ≤ 0) :
    (((halveEven A).eval y : ℝ) : ℂ) = A_C.eval (Complex.I * (Real.sqrt (-y) : ℂ)) := by
  have hx2 : (Complex.I * (Real.sqrt (-y) : ℂ)) ^ 2 = (y : ℂ) := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
    push_cast
    ring
  rw [← eval_map_ofRealHom, ← hx2, ← eval_X_sq (Complex.I * (Real.sqrt (-y) : ℂ)),
    ← Polynomial.eval_comp, halveEven_map_comp_X_sq hA_par hA_map]

private lemma halveEven_one_sub {k : ℕ} {R : Polynomial ℂ} (hR_star : starPoly R = R)
    (hR_par : HasParity R 0) (hR_deg : R.natDegree ≤ 2 * k) :
    let A_C : Polynomial ℂ := 1 - R
    let A : Polynomial ℝ := rePoly A_C
    let Ahalf : Polynomial ℝ := halveEven A
    A.map Complex.ofRealHom = A_C ∧ HasParity A 0 ∧ Ahalf.comp (X ^ 2) = A ∧
      (Ahalf.map Complex.ofRealHom).comp (X ^ 2) = A_C ∧ Ahalf.natDegree ≤ k := by
  intro A_C A Ahalf
  have hAC_star : starPoly A_C = A_C := by rw [starPoly_sub, starPoly_one, hR_star]
  have hA_map : A.map Complex.ofRealHom = A_C := starPoly_eq_self_of_real hAC_star
  have hA_par : HasParity A 0 := (HasParity.one.sub hR_par).rePoly
  have hAC_deg : A_C.natDegree ≤ 2 * k :=
    (Polynomial.natDegree_sub_le _ _).trans (by simpa using hR_deg)
  have hA_deg : A.natDegree ≤ 2 * k := (rePoly_natDegree_le A_C).trans hAC_deg
  exact ⟨hA_map, hA_par, halveEven_comp_X_sq hA_par, halveEven_map_comp_X_sq hA_par hA_map,
    (halveEven_natDegree_le A).trans (by omega)⟩

private lemma exists_dvd_X_nonneg {H : Polynomial ℝ} (hroot0 : H.IsRoot 0)
    (hpos : ∀ y : ℝ, 0 < y → 0 ≤ H.eval y) (hneg : ∀ y : ℝ, y < 0 → H.eval y ≤ 0) :
    ∃ F : Polynomial ℝ, H = X * F ∧ ∀ y : ℝ, 0 ≤ F.eval y := by
  obtain ⟨F, hF⟩ := Polynomial.dvd_iff_isRoot.mpr hroot0
  have hHF : H = X * F := by simpa using hF
  refine ⟨F, hHF, fun y => ?_⟩
  have hne : ∀ t : ℝ, t ≠ 0 → 0 ≤ F.eval t := fun t ht0 => by
    rcases lt_or_gt_of_ne ht0 with ht | ht
    · have hv := hneg t ht
      rw [hHF, eval_mul, eval_X] at hv
      exact nonneg_of_mul_nonpos_right hv ht
    · have hv := hpos t ht
      rw [hHF, eval_mul, eval_X] at hv
      exact nonneg_of_mul_nonneg_right hv ht
  by_cases hy0 : y = 0
  · subst hy0
    exact eval_nonneg_of_punctured_Ioo (a := -1) (b := 1) (by norm_num)
      ⟨by norm_num, by norm_num⟩ fun t _ htn => hne t htn
  · exact hne y hy0

/-- If `P ∈ ℂ[X]` has degree `≤ k`, parity `k mod 2`, `|P(x)| ≤ 1` on `[-1, 1]`, `|P(x)| ≥ 1`
for `|x| ≥ 1`, and `1 ≤ |P(ix)|` on `ℝ` when `k` is even, then there exists `Q ∈ ℂ[X]` completing
`(P, Q)` to a Theorem 3 QSP pair ([GilyenSuLowWiebe2019], Theorem 4, first part). -/
theorem exists_Q_of_P (k : ℕ) (P : Polynomial ℂ) (hP_deg : P.natDegree ≤ k)
    (hP_par : HasParity P k) (hP_le : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖P.eval (x : ℂ)‖ ≤ 1)
    (hP_ge : ∀ x : ℝ, 1 ≤ |x| → 1 ≤ ‖P.eval (x : ℂ)‖)
    (hP_imag : Even k → ∀ x : ℝ, 1 ≤ ‖P.eval (Complex.I * (x : ℂ))‖) :
    ∃ Q : Polynomial ℂ,
      Q.degree < (k : WithBot ℕ) ∧ HasParity Q (k + 1) ∧
        P * starPoly P + (1 - X ^ 2) * (Q * starPoly Q) = 1 := by
  by_cases hk0 : k = 0
  · subst hk0
    have hPc : P = C (P.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hP_deg
    have hnorm1 : ‖P.coeff 0‖ = 1 := by
      have h1 := hP_le 1 ⟨by norm_num, by norm_num⟩
      have h2 := hP_ge 1 (by norm_num)
      rw [hPc, Polynomial.eval_C] at h1 h2
      exact le_antisymm h1 h2
    refine ⟨0, WithBot.bot_lt_coe 0, HasParity.zero 1, ?_⟩
    rw [hPc, starPoly_C, starPoly_zero, mul_zero, mul_zero, add_zero, ← map_mul,
      Complex.star_def, Complex.mul_conj', hnorm1]
    simp
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk0
  set R : Polynomial ℂ := P * starPoly P
  have hR_star : starPoly R = R := by rw [starPoly_mul, starPoly_starPoly, mul_comm]
  have hR_par : HasParity R 0 := (hP_par.mul hP_par.starPoly).mod_two (by omega)
  have hR_deg : R.natDegree ≤ 2 * k :=
    (Polynomial.natDegree_mul_le).trans <| by
      rw [starPoly_natDegree]
      omega
  obtain ⟨hA_map, hA_par, hAhalf_comp, hcomp_map, _⟩ := halveEven_one_sub hR_star hR_par hR_deg
  set A_C : Polynomial ℂ := 1 - R
  set A : Polynomial ℝ := rePoly A_C
  set Ahalf : Polynomial ℝ := halveEven A
  have hAhalf_01 : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ Ahalf.eval y := fun y hy => by
    have hev := halveEven_eval_nonneg hA_par hA_map hy.1
    simp only [A_C, R, eval_sub, eval_one, eval_mul, eval_mul_star_ofReal] at hev
    norm_cast at hev
    have hx : Real.sqrt y ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by linarith [Real.sqrt_nonneg y], by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hy.2⟩
    nlinarith [hP_le _ hx, norm_nonneg (P.eval ((Real.sqrt y : ℝ) : ℂ))]
  have hAhalf_ge1 : ∀ y : ℝ, 1 ≤ y → Ahalf.eval y ≤ 0 := fun y hy => by
    have hev := halveEven_eval_nonneg hA_par hA_map (by linarith)
    simp only [A_C, R, eval_sub, eval_one, eval_mul, eval_mul_star_ofReal] at hev
    norm_cast at hev
    have hx : 1 ≤ |Real.sqrt y| := by
      rw [abs_of_nonneg (Real.sqrt_nonneg y), ← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hy
    nlinarith [hP_ge _ hx, norm_nonneg (P.eval ((Real.sqrt y : ℝ) : ℂ))]
  have hAhalf_le0_even : Even k → ∀ y : ℝ, y ≤ 0 → Ahalf.eval y ≤ 0 := fun hk_ev y hy => by
    have hev := halveEven_eval_nonpos hA_par hA_map hy
    simp only [A_C, R, eval_sub, eval_one, eval_mul, eval_mul_star_I_mul hP_par,
      Nat.even_iff.mp hk_ev, ↓reduceIte, one_mul] at hev
    norm_cast at hev
    nlinarith [hP_imag hk_ev (Real.sqrt (-y)),
      norm_nonneg (P.eval (Complex.I * (Real.sqrt (-y) : ℂ)))]
  have hAhalf_le0_odd : Odd k → ∀ y : ℝ, y ≤ 0 → 0 ≤ Ahalf.eval y := fun hk_odd y hy => by
    have hmod : k % 2 ≠ 0 := by
      obtain ⟨m, rfl⟩ := hk_odd
      omega
    have hev := halveEven_eval_nonpos hA_par hA_map hy
    simp only [A_C, R, eval_sub, eval_one, eval_mul, eval_mul_star_I_mul hP_par,
      ite_eq_right_iff.mpr (fun h => absurd h hmod), neg_one_mul] at hev
    norm_cast at hev
    nlinarith [sq_nonneg ‖P.eval (Complex.I * (Real.sqrt (-y) : ℂ))‖]
  have hroot1 : Ahalf.IsRoot 1 :=
    le_antisymm (hAhalf_ge1 1 le_rfl) (hAhalf_01 1 ⟨by norm_num, by norm_num⟩)
  obtain ⟨G, hG⟩ := Polynomial.dvd_iff_isRoot.mpr hroot1
  set G₁ : Polynomial ℝ := -G
  have hAhalf_G₁ : Ahalf = (1 - X) * G₁ := by
    rw [hG, Polynomial.C_1]
    ring
  have h0_deg : Ahalf = 0 →
      ∃ Q : Polynomial ℂ, Q.degree < (k : WithBot ℕ) ∧ HasParity Q (k + 1) ∧
        R + (1 - X ^ 2) * (Q * starPoly Q) = 1 :=
    fun hAh0 => by
      refine ⟨0, WithBot.bot_lt_coe k, HasParity.zero (k + 1), ?_⟩
      have hA0 : A = 0 := by rw [← hAhalf_comp, hAh0, Polynomial.zero_comp]
      have hAC0 : A_C = 0 := by rw [← hA_map, hA0, Polynomial.map_zero]
      rw [starPoly_zero, mul_zero, mul_zero, add_zero]
      exact (sub_eq_zero.mp hAC0).symm
  rcases Nat.even_or_odd k with hk_ev | hk_odd
  · have hG₁0 : G₁.IsRoot 0 := by
      have h0 := le_antisymm (hAhalf_le0_even hk_ev 0 le_rfl) (hAhalf_01 0 ⟨le_rfl, by norm_num⟩)
      simpa [Polynomial.IsRoot, hAhalf_G₁] using h0
    have hG₁_pos : ∀ y : ℝ, 0 < y → 0 ≤ G₁.eval y := fun y hy => by
      have hne : ∀ t : ℝ, 0 < t → t ≠ 1 → 0 ≤ G₁.eval t := fun t ht0 ht1 => by
        rcases lt_or_gt_of_ne ht1 with hlt | hgt
        · have hv := hAhalf_01 t ⟨ht0.le, hlt.le⟩
          rw [hAhalf_G₁, eval_mul, eval_sub, eval_one, eval_X] at hv
          exact nonneg_of_mul_nonneg_right hv (by linarith)
        · have hv := hAhalf_ge1 t hgt.le
          rw [hAhalf_G₁, eval_mul, eval_sub, eval_one, eval_X] at hv
          exact nonneg_of_mul_nonpos_right hv (by linarith)
      by_cases hy1 : y = 1
      · subst hy1
        exact eval_nonneg_of_punctured_Ioo (a := 0) (b := 2) (by norm_num)
          ⟨by norm_num, by norm_num⟩ fun t ht htn => hne t ht.1 htn
      · exact hne y hy hy1
    have hG₁_neg : ∀ y : ℝ, y < 0 → G₁.eval y ≤ 0 := fun y hy => by
      have hv := hAhalf_le0_even hk_ev y hy.le
      rw [hAhalf_G₁, eval_mul, eval_sub, eval_one, eval_X] at hv
      exact nonpos_of_mul_nonpos_right hv (by linarith)
    obtain ⟨F, hG₁_eq, hF_nonneg⟩ := exists_dvd_X_nonneg hG₁0 hG₁_pos hG₁_neg
    have hAhalf_eq : Ahalf = (1 - X) * X * F := by
      rw [hAhalf_G₁, hG₁_eq]
      ring
    by_cases hF0 : F = 0
    · exact h0_deg (by rw [hAhalf_eq, hF0, mul_zero])
    have hk2 : 2 ≤ k := by
      obtain ⟨m, rfl⟩ := hk_ev
      omega
    have hdeg_1subX : ((1 - X : Polynomial ℝ) * X).natDegree = 2 := by
      rw [show (1 - X : Polynomial ℝ) * X = -X ^ 2 + X by ring]
      compute_degree!
    have hmul_ne : (1 - X : Polynomial ℝ) * X ≠ 0 := fun h => by
      have := congrArg (fun p : Polynomial ℝ => p.eval (1 / 2)) h
      norm_num at this
    have hAh_deg : Ahalf.natDegree = 2 + F.natDegree := by
      rw [hAhalf_eq, Polynomial.natDegree_mul hmul_ne hF0, hdeg_1subX]
    obtain ⟨W, hW_deg, hW⟩ := nonneg_realPoly_eq_mul_star F.natDegree F le_rfl hF_nonneg
    refine ⟨X * W.comp (X ^ 2), ?_, ?_, ?_⟩
    · by_cases hW0 : W = 0
      · simp [hW0]
      · refine degree_lt_of_natDegree_le_pred hk_pos ?_
        have h1 : (X * W.comp (X ^ 2)).natDegree ≤ 1 + (W.comp (X ^ 2)).natDegree :=
          (Polynomial.natDegree_mul_le).trans (by simp)
        have h2 := natDegree_comp_X_sq_le W
        omega
    · have h2 : HasParity (X * W.comp (X ^ 2)) 1 :=
        (HasParity.X.mul (hasParity_comp_X_sq W)).mod_two (by decide)
      exact h2.mod_two (by
        obtain ⟨m, rfl⟩ := hk_ev
        omega)
    · have hAC_eq : (1 - X ^ 2) * ((X * W.comp (X ^ 2)) * starPoly (X * W.comp (X ^ 2))) = A_C := by
        rw [starPoly_mul, starPoly_X, starPoly_comp_X_sq, ← hcomp_map, hAhalf_eq,
          Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one,
          Polynomial.map_X, hW, Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.sub_comp,
          Polynomial.one_comp, Polynomial.X_comp, Polynomial.mul_comp W (starPoly W) (X ^ 2)]
        ring
      rw [hAC_eq]
      exact add_sub_cancel _ _
  · by_cases hF0 : G₁ = 0
    · exact h0_deg (by rw [hAhalf_G₁, hF0, mul_zero])
    have hF_nonneg : ∀ y : ℝ, 0 ≤ G₁.eval y := fun y => by
      have hne : ∀ t : ℝ, t ≠ 1 → 0 ≤ G₁.eval t := fun t ht1 => by
        rcases lt_or_gt_of_ne ht1 with htlt | htgt
        · have hv : 0 ≤ Ahalf.eval t :=
            if ht0 : t ≤ 0 then hAhalf_le0_odd hk_odd t ht0
            else hAhalf_01 t ⟨by linarith, htlt.le⟩
          rw [hAhalf_G₁, eval_mul, eval_sub, eval_one, eval_X] at hv
          exact nonneg_of_mul_nonneg_right hv (by linarith)
        · have hv := hAhalf_ge1 t htgt.le
          rw [hAhalf_G₁, eval_mul, eval_sub, eval_one, eval_X] at hv
          exact nonneg_of_mul_nonpos_right hv (by linarith)
      by_cases hy1 : y = 1
      · subst hy1
        exact eval_nonneg_of_punctured_Ioo (a := 0) (b := 2) (by norm_num)
          ⟨by norm_num, by norm_num⟩ fun t _ htn => hne t htn
      · exact hne y hy1
    have h1subX_deg : (1 - X : Polynomial ℝ).natDegree = 1 := by
      rw [show (1 - X : Polynomial ℝ) = -X + C 1 by
        rw [Polynomial.C_1]
        ring]
      compute_degree!
    have h1subX_ne : (1 - X : Polynomial ℝ) ≠ 0 := fun h => by
      have := congrArg (fun p : Polynomial ℝ => p.eval 0) h
      norm_num at this
    have hAh_deg : Ahalf.natDegree = 1 + G₁.natDegree := by
      rw [hAhalf_G₁, Polynomial.natDegree_mul h1subX_ne hF0, h1subX_deg]
    obtain ⟨W, hW_deg, hW⟩ := nonneg_realPoly_eq_mul_star G₁.natDegree G₁ le_rfl hF_nonneg
    refine ⟨W.comp (X ^ 2), ?_, ?_, ?_⟩
    · refine degree_lt_of_natDegree_le_pred hk_pos ?_
      have h2 := natDegree_comp_X_sq_le W
      omega
    · have hmod : (k + 1) % 2 = 0 := by
        obtain ⟨m, rfl⟩ := hk_odd
        omega
      exact (hasParity_comp_X_sq W).mod_two (by simp [hmod])
    · have hAC_eq : (1 - X ^ 2) * (W.comp (X ^ 2) * starPoly (W.comp (X ^ 2))) = A_C := by
        rw [starPoly_comp_X_sq, ← hcomp_map, hAhalf_G₁, Polynomial.map_mul, Polynomial.map_sub,
          Polynomial.map_one, Polynomial.map_X, hW, Polynomial.mul_comp, Polynomial.sub_comp,
          Polynomial.one_comp, Polynomial.X_comp, Polynomial.mul_comp W (starPoly W) (X ^ 2)]
      rw [hAC_eq]
      exact add_sub_cancel _ _

/-- Characterization of complex QSP polynomials `P` ([GilyenSuLowWiebe2019], Theorem 4,
first equivalence). -/
theorem exists_Q_iff_of_P (k : ℕ) (P : Polynomial ℂ) :
    (P.natDegree ≤ k ∧ HasParity P k ∧
      ∃ Q : Polynomial ℂ, Q.degree < (k : WithBot ℕ) ∧ HasParity Q (k + 1) ∧
        P * starPoly P + (1 - X ^ 2) * (Q * starPoly Q) = 1) ↔
      P.natDegree ≤ k ∧ HasParity P k ∧
        (∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖P.eval (x : ℂ)‖ ≤ 1) ∧
        (∀ x : ℝ, 1 ≤ |x| → 1 ≤ ‖P.eval (x : ℂ)‖) ∧
        (Even k → ∀ x : ℝ, 1 ≤ ‖P.eval (Complex.I * (x : ℂ))‖) := by
  constructor
  · rintro ⟨hP_deg, hP_par, Q, _, hQ_par, hid⟩
    refine ⟨hP_deg, hP_par, ?_, ?_, ?_⟩
    · intro x hx
      have hev := congrArg (Polynomial.eval (x : ℂ)) hid
      simp only [eval_add, eval_mul, eval_sub, eval_one, eval_pow, eval_X,
        eval_mul_star_ofReal] at hev
      norm_cast at hev
      have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      have hq : 0 ≤ (1 - x ^ 2) * ‖Q.eval (x : ℂ)‖ ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      have hsq : ‖P.eval (x : ℂ)‖ ^ 2 ≤ 1 := by linarith
      nlinarith [norm_nonneg (P.eval (x : ℂ))]
    · intro x hx
      have hev := congrArg (Polynomial.eval (x : ℂ)) hid
      simp only [eval_add, eval_mul, eval_sub, eval_one, eval_pow, eval_X,
        eval_mul_star_ofReal] at hev
      norm_cast at hev
      have hx2 : 1 ≤ x ^ 2 := by nlinarith [sq_abs x]
      have hq : (1 - x ^ 2) * ‖Q.eval (x : ℂ)‖ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
      have hsq : 1 ≤ ‖P.eval (x : ℂ)‖ ^ 2 := by linarith
      nlinarith [norm_nonneg (P.eval (x : ℂ))]
    · intro hk_ev x
      have hev := congrArg (Polynomial.eval (Complex.I * (x : ℂ))) hid
      have hmod_P : k % 2 = 0 := Nat.even_iff.mp hk_ev
      have hmod_Q : (k + 1) % 2 ≠ 0 := by omega
      have hI2 : (Complex.I * (x : ℂ)) ^ 2 = -((x ^ 2 : ℝ) : ℂ) := by
        rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow]; ring
      simp only [eval_add, eval_mul, eval_sub, eval_one, eval_pow, eval_X,
        eval_mul_star_I_mul hP_par, eval_mul_star_I_mul hQ_par, hmod_P, ↓reduceIte,
        ite_eq_right_iff.mpr (fun h => absurd h hmod_Q), one_mul, neg_one_mul, hI2] at hev
      norm_cast at hev
      have hq : 0 ≤ (1 + x ^ 2) * ‖Q.eval (Complex.I * (x : ℂ))‖ ^ 2 :=
        mul_nonneg (by positivity) (sq_nonneg _)
      have hsq : 1 ≤ ‖P.eval (Complex.I * (x : ℂ))‖ ^ 2 := by linarith
      nlinarith [norm_nonneg (P.eval (Complex.I * (x : ℂ)))]
  · rintro ⟨hP_deg, hP_par, hP_le, hP_ge, hP_imag⟩
    exact ⟨hP_deg, hP_par, exists_Q_of_P k P hP_deg hP_par hP_le hP_ge hP_imag⟩

/-- If `Q ∈ ℂ[X]` has degree `< k`, parity `(k + 1) mod 2`, `√(1 - x^2) |Q(x)| ≤ 1` on `[-1, 1]`,
and `1 ≤ (1 + x^2) |Q(ix)|^2` on `ℝ` when `k` is odd, then there exists `P ∈ ℂ[X]` completing
`(P, Q)` to a Theorem 3 QSP pair ([GilyenSuLowWiebe2019], Theorem 4, second part). -/
theorem exists_P_of_Q (k : ℕ) (Q : Polynomial ℂ) (hQ_deg : Q.degree < (k : WithBot ℕ))
    (hQ_par : HasParity Q (k + 1))
    (hQ_le : ∀ x ∈ Set.Icc (-1 : ℝ) 1, Real.sqrt (1 - x ^ 2) * ‖Q.eval (x : ℂ)‖ ≤ 1)
    (hQ_imag : Odd k → ∀ x : ℝ, 1 ≤ (1 + x ^ 2) * ‖Q.eval (Complex.I * (x : ℂ))‖ ^ 2) :
    ∃ P : Polynomial ℂ,
      P.natDegree ≤ k ∧ HasParity P k ∧
        P * starPoly P + (1 - X ^ 2) * (Q * starPoly Q) = 1 := by
  by_cases hk0 : k = 0
  · subst hk0
    have hQ0 : Q = 0 := eq_zero_of_degree_lt_zero hQ_deg
    refine ⟨1, by simp, HasParity.one.mod_two (by decide), ?_⟩
    simp [hQ0]
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk0
  have hQ_nat : Q.natDegree ≤ k - 1 := natDegree_le_pred_of_degree_lt hk_pos hQ_deg
  set R : Polynomial ℂ := (1 - X ^ 2) * (Q * starPoly Q)
  have hR_star : starPoly R = R := by
    rw [starPoly_mul, starPoly_sub, starPoly_one, starPoly_pow, starPoly_X, starPoly_mul,
      starPoly_starPoly, mul_comm (starPoly Q) Q]
  have hR_par : HasParity R 0 :=
    ((HasParity.one.sub hasParity_X_sq).mul (hQ_par.mul hQ_par.starPoly)).mod_two (by omega)
  have hR_deg : R.natDegree ≤ 2 * k := by
    have h1x : (1 - X ^ 2 : Polynomial ℂ).natDegree ≤ 2 := by compute_degree!
    have hmul : (Q * starPoly Q).natDegree ≤ 2 * (k - 1) :=
      (Polynomial.natDegree_mul_le).trans (by simp; omega)
    exact (Polynomial.natDegree_mul_le).trans (by omega)
  obtain ⟨hA_map, hA_par, hAhalf_comp, hcomp_map, hAhalf_deg⟩ :=
    halveEven_one_sub hR_star hR_par hR_deg
  set A_C : Polynomial ℂ := 1 - R
  set A : Polynomial ℝ := rePoly A_C
  set Ahalf : Polynomial ℝ := halveEven A
  have hAhalf_01 : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ Ahalf.eval y := fun y hy => by
    have hev := halveEven_eval_nonneg hA_par hA_map hy.1
    simp only [A_C, R, eval_sub, eval_one, eval_mul, eval_pow, eval_X, eval_mul_star_ofReal] at hev
    rw [← Complex.ofReal_pow, Real.sq_sqrt hy.1] at hev
    norm_cast at hev
    have hx_mem : Real.sqrt y ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by linarith [Real.sqrt_nonneg y], by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hy.2⟩
    have hnonneg : 0 ≤ Real.sqrt (1 - Real.sqrt y ^ 2) * ‖Q.eval ((Real.sqrt y : ℝ) : ℂ)‖ :=
      mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    have hsq : (Real.sqrt (1 - Real.sqrt y ^ 2) * ‖Q.eval ((Real.sqrt y : ℝ) : ℂ)‖) ^ 2 ≤ 1 := by
      nlinarith [hnonneg, hQ_le _ hx_mem]
    rw [mul_pow, Real.sq_sqrt (by linarith [Real.sq_sqrt hy.1, hy.2]), Real.sq_sqrt hy.1] at hsq
    linarith
  have hAhalf_ge1 : ∀ y : ℝ, 1 ≤ y → 0 ≤ Ahalf.eval y := fun y hy => by
    have hev := halveEven_eval_nonneg hA_par hA_map (by linarith)
    simp only [A_C, R, eval_sub, eval_one, eval_mul, eval_pow, eval_X, eval_mul_star_ofReal] at hev
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)] at hev
    norm_cast at hev
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (by linarith : 1 - y ≤ 0)
      (sq_nonneg ‖Q.eval ((Real.sqrt y : ℝ) : ℂ)‖)]
  have hx_sq (y : ℝ) :
      (1 : ℂ) - (Complex.I * (Real.sqrt (-y) : ℂ)) ^ 2 = ((1 + Real.sqrt (-y) ^ 2 : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow]
    push_cast
    ring
  have hAhalf_le0_even : Even k → ∀ y : ℝ, y ≤ 0 → 0 ≤ Ahalf.eval y := fun hk_ev y hy => by
    have hmod : (k + 1) % 2 ≠ 0 := by obtain ⟨m, rfl⟩ := hk_ev; omega
    have hev := halveEven_eval_nonpos hA_par hA_map hy
    simp only [A_C, R, eval_sub, eval_one, eval_mul, eval_pow, eval_X,
      eval_mul_star_I_mul hQ_par, ite_eq_right_iff.mpr (fun h => absurd h hmod),
      neg_one_mul, hx_sq] at hev
    norm_cast at hev
    nlinarith [mul_nonneg (by positivity : 0 ≤ 1 + Real.sqrt (-y) ^ 2)
      (sq_nonneg ‖Q.eval (Complex.I * (Real.sqrt (-y) : ℂ))‖)]
  have hAhalf_le0_odd : Odd k → ∀ y : ℝ, y ≤ 0 → Ahalf.eval y ≤ 0 := fun hk_odd y hy => by
    have hmod : (k + 1) % 2 = 0 := by obtain ⟨m, rfl⟩ := hk_odd; omega
    have hev := halveEven_eval_nonpos hA_par hA_map hy
    simp only [A_C, R, eval_sub, eval_one, eval_mul, eval_pow, eval_X,
      eval_mul_star_I_mul hQ_par, hmod, ↓reduceIte, one_mul, hx_sq] at hev
    norm_cast at hev
    linarith [hQ_imag hk_odd (Real.sqrt (-y))]
  rcases Nat.even_or_odd k with hk_ev | hk_odd
  · have hAhalf_nonneg : ∀ y : ℝ, 0 ≤ Ahalf.eval y := fun y =>
      if hy0 : y ≤ 0 then hAhalf_le0_even hk_ev y hy0
      else if hy1 : y ≤ 1 then hAhalf_01 y ⟨by linarith, hy1⟩ else hAhalf_ge1 y (by linarith)
    obtain ⟨W, hW_deg, hW⟩ := nonneg_realPoly_eq_mul_star Ahalf.natDegree Ahalf le_rfl hAhalf_nonneg
    refine ⟨W.comp (X ^ 2), ?_, ?_, ?_⟩
    · have h2 := natDegree_comp_X_sq_le W
      omega
    · exact (hasParity_comp_X_sq W).mod_two (by obtain ⟨m, rfl⟩ := hk_ev; omega)
    · have hPQ : W.comp (X ^ 2) * starPoly (W.comp (X ^ 2)) = A_C := by
        rw [starPoly_comp_X_sq, ← Polynomial.mul_comp, ← hW, hcomp_map]
      rw [hPQ]
      exact sub_add_cancel _ _
  · have hroot0 : Ahalf.IsRoot 0 :=
      le_antisymm (hAhalf_le0_odd hk_odd 0 le_rfl) (hAhalf_01 0 ⟨le_rfl, by norm_num⟩)
    obtain ⟨F, hAhalf_eq, hF_nonneg⟩ := exists_dvd_X_nonneg hroot0
      (fun y hy => if hy1 : y ≤ 1 then hAhalf_01 y ⟨hy.le, hy1⟩ else hAhalf_ge1 y (by linarith))
      (fun y hy => hAhalf_le0_odd hk_odd y hy.le)
    by_cases hF0 : F = 0
    · refine ⟨0, by simp, HasParity.zero k, ?_⟩
      have hAh0 : Ahalf = 0 := by rw [hAhalf_eq, hF0, mul_zero]
      have hA0 : A = 0 := by rw [← hAhalf_comp, hAh0, Polynomial.zero_comp]
      have hAC0 : A_C = 0 := by rw [← hA_map, hA0, Polynomial.map_zero]
      have h1 : R = 1 := (sub_eq_zero.mp hAC0).symm
      rw [starPoly_zero, mul_zero, zero_add, h1]
    have hAh_deg : Ahalf.natDegree = 1 + F.natDegree := by
      rw [hAhalf_eq, Polynomial.natDegree_mul Polynomial.X_ne_zero hF0, Polynomial.natDegree_X]
    obtain ⟨W, hW_deg, hW⟩ := nonneg_realPoly_eq_mul_star F.natDegree F le_rfl hF_nonneg
    refine ⟨X * W.comp (X ^ 2), ?_, ?_, ?_⟩
    · have h1 : (X * W.comp (X ^ 2)).natDegree ≤ 1 + (W.comp (X ^ 2)).natDegree :=
        (Polynomial.natDegree_mul_le).trans (by simp)
      have h2 := natDegree_comp_X_sq_le W
      omega
    · have hmod : k % 2 = 1 := by obtain ⟨m, rfl⟩ := hk_odd; omega
      exact (HasParity.X.mul (hasParity_comp_X_sq W)).mod_two (by simp [hmod])
    · have hPQ : (X * W.comp (X ^ 2)) * starPoly (X * W.comp (X ^ 2)) = A_C := by
        rw [starPoly_mul, starPoly_X, starPoly_comp_X_sq]
        have heq : (X * W.comp (X ^ 2)) * (X * (starPoly W).comp (X ^ 2)) =
            (X * (W * starPoly W)).comp (X ^ 2) := by
          rw [Polynomial.mul_comp, Polynomial.X_comp, Polynomial.mul_comp]
          ring
        rw [heq, ← hW]
        nth_rw 1 [← Polynomial.map_X Complex.ofRealHom]
        rw [← Polynomial.map_mul, ← hAhalf_eq, hcomp_map]
      rw [hPQ]
      exact sub_add_cancel _ _

/-- Characterization of complex QSP complementary polynomials `Q` ([GilyenSuLowWiebe2019],
Theorem 4, second equivalence). -/
theorem exists_P_iff_of_Q (k : ℕ) (Q : Polynomial ℂ) :
    (Q.degree < (k : WithBot ℕ) ∧ HasParity Q (k + 1) ∧
      ∃ P : Polynomial ℂ, P.natDegree ≤ k ∧ HasParity P k ∧
        P * starPoly P + (1 - X ^ 2) * (Q * starPoly Q) = 1) ↔
      Q.degree < (k : WithBot ℕ) ∧ HasParity Q (k + 1) ∧
        (∀ x ∈ Set.Icc (-1 : ℝ) 1, Real.sqrt (1 - x ^ 2) * ‖Q.eval (x : ℂ)‖ ≤ 1) ∧
        (Odd k → ∀ x : ℝ, 1 ≤ (1 + x ^ 2) * ‖Q.eval (Complex.I * (x : ℂ))‖ ^ 2) := by
  constructor
  · rintro ⟨hQ_deg, hQ_par, P, _, hP_par, hid⟩
    refine ⟨hQ_deg, hQ_par, ?_, ?_⟩
    · intro x hx
      have hev := congrArg (Polynomial.eval (x : ℂ)) hid
      simp only [eval_add, eval_mul, eval_sub, eval_one, eval_pow, eval_X,
        eval_mul_star_ofReal] at hev
      norm_cast at hev
      have hx2 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hsq : (Real.sqrt (1 - x ^ 2) * ‖Q.eval (x : ℂ)‖) ^ 2 ≤ 1 := by
        rw [mul_pow, Real.sq_sqrt hx2]
        nlinarith [sq_nonneg ‖P.eval (x : ℂ)‖]
      nlinarith [Real.sqrt_nonneg (1 - x ^ 2), norm_nonneg (Q.eval (x : ℂ))]
    · intro hk_odd x
      have hev := congrArg (Polynomial.eval (Complex.I * (x : ℂ))) hid
      have hmod_P : k % 2 ≠ 0 := by obtain ⟨m, rfl⟩ := hk_odd; omega
      have hmod_Q : (k + 1) % 2 = 0 := by obtain ⟨m, rfl⟩ := hk_odd; omega
      have hI2 : (Complex.I * (x : ℂ)) ^ 2 = -((x ^ 2 : ℝ) : ℂ) := by
        rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow]; ring
      simp only [eval_add, eval_mul, eval_sub, eval_one, eval_pow, eval_X,
        eval_mul_star_I_mul hP_par, eval_mul_star_I_mul hQ_par,
        ite_eq_right_iff.mpr (fun h => absurd h hmod_P), hmod_Q, ↓reduceIte, neg_one_mul,
        one_mul, hI2] at hev
      norm_cast at hev
      nlinarith [sq_nonneg ‖P.eval (Complex.I * (x : ℂ))‖]
  · rintro ⟨hQ_deg, hQ_par, hQ_le, hQ_imag⟩
    exact ⟨hQ_deg, hQ_par, exists_P_of_Q k Q hQ_deg hQ_par hQ_le hQ_imag⟩

end Theorem4

/-! ### Lemma 6 and Theorem 5: Real-Part QSP Completion -/

section Lemma6AndTheorem5

private lemma poly_dvd_X_sq_of_even_isRoot_zero {G : Polynomial ℝ}
    (hG_ev : HasParity G 0) (h0 : G.IsRoot 0) :
    ∃ G₁ : Polynomial ℝ, G = X ^ 2 * G₁ := by
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr h0
  rw [Polynomial.C_0, sub_zero] at hQ
  have hQ0 : Q.IsRoot 0 := by
    have h1 := hG_ev 1 (by decide)
    rw [Polynomial.IsRoot, ← Polynomial.coeff_zero_eq_eval_zero]
    rw [hQ, show (1 : ℕ) = 0 + 1 from rfl, Polynomial.coeff_X_mul] at h1
    exact h1
  obtain ⟨G₁, hG₁⟩ := Polynomial.dvd_iff_isRoot.mpr hQ0
  rw [Polynomial.C_0, sub_zero] at hG₁
  exact ⟨G₁, by rw [hQ, hG₁, sq, mul_assoc]⟩

private lemma even_nonneg_step_real_nonzero {G : Polynomial ℝ}
    (hG_ev : HasParity G 0) (hG_nonneg : ∀ t : ℝ, 0 ≤ G.eval t) {r : ℝ} (hr0 : r ≠ 0)
    (hr : G.IsRoot r) :
    ∃ G₁ : Polynomial ℝ, G = (X ^ 2 - C (r ^ 2)) ^ 2 * G₁ ∧
      HasParity G₁ 0 ∧ (∀ t : ℝ, 0 ≤ G₁.eval t) := by
  obtain ⟨R₁, hR₁, hR₁_nonneg⟩ := nonneg_dvd_sq_sub_C hG_nonneg hr
  have h_neg_r : G.IsRoot (-r) := by
    rw [Polynomial.IsRoot, hG_ev.eval_neg]
    simp [Polynomial.IsRoot.def.mp hr]
  have hR₁_root : R₁.IsRoot (-r) := by
    have hval := h_neg_r
    rw [Polynomial.IsRoot, hR₁, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at hval
    have hne : (-r - r) ^ 2 ≠ 0 := pow_ne_zero 2 (fun h => hr0 (by linarith))
    exact (mul_eq_zero.mp hval).resolve_left hne
  obtain ⟨G₁, hG₁, hG₁_nonneg⟩ := nonneg_dvd_sq_sub_C hR₁_nonneg hR₁_root
  have hK : ((X - C r : Polynomial ℝ) ^ 2 * (X - C (-r)) ^ 2) = (X ^ 2 - C (r ^ 2)) ^ 2 := by
    rw [Polynomial.C_neg, Polynomial.C_pow]
    ring
  have hG_eq : G = (X ^ 2 - C (r ^ 2)) ^ 2 * G₁ := by
    rw [hR₁, hG₁, ← mul_assoc, hK]
  have hK_ev : HasParity ((X ^ 2 - C (r ^ 2) : Polynomial ℝ) ^ 2) 0 := by
    have hbase : HasParity (X ^ 2 - C (r ^ 2) : Polynomial ℝ) 0 :=
      hasParity_X_sq.sub (HasParity.const (r ^ 2))
    rw [sq]
    exact (hbase.mul hbase).mod_two (by decide)
  have hK_ne : (X ^ 2 - C (r ^ 2) : Polynomial ℝ) ^ 2 ≠ 0 := fun h => by
    have := congrArg (fun P : Polynomial ℝ => P.eval (|r| + 1)) h
    rw [eval_pow, eval_sub, eval_pow, eval_X, eval_C, eval_zero, sq_eq_zero_iff] at this
    nlinarith [abs_nonneg r, sq_abs r]
  refine ⟨G₁, hG_eq, hasParity_zero_of_mul_left (hG_eq ▸ hG_ev) hK_ev hK_ne, hG₁_nonneg⟩

private lemma even_nonneg_step_complex {G : Polynomial ℝ}
    (hG_ev : HasParity G 0) (hG_nonneg : ∀ t : ℝ, 0 ≤ G.eval t) {z : ℂ}
    (hz : (G.map Complex.ofRealHom).IsRoot z) (hzre : z.re ≠ 0) (hzim : z.im ≠ 0) :
    ∃ G₁ : Polynomial ℝ,
      let A₀ : Polynomial ℝ := X ^ 2 - C (z.re ^ 2 + z.im ^ 2)
      let B₀ : Polynomial ℝ := C (2 * z.im) * X
      G = (A₀ ^ 2 + B₀ ^ 2) * G₁ ∧
        (A₀ ^ 2 + B₀ ^ 2).natDegree = 4 ∧
        HasParity G₁ 0 ∧ (∀ t : ℝ, 0 ≤ G₁.eval t) := by
  obtain ⟨R₁, hR₁, _⟩ := realPoly_dvd_quadratic_of_complex_root hz hzim
  set Q₂ : Polynomial ℝ := X ^ 2 - C (2 * z.re) * X + C (z.re ^ 2 + z.im ^ 2)
  have hG_neg_z : (G.map Complex.ofRealHom).IsRoot (-z) := by
    have hmap_ev : HasParity (G.map Complex.ofRealHom) 0 := hG_ev.map_ofReal
    rw [Polynomial.IsRoot, hmap_ev.eval_neg, ite_eq_left_iff.mpr (fun h => absurd rfl h), one_mul]
    exact hz
  have hQ₂_neg_z : (Q₂.map Complex.ofRealHom).eval (-z) ≠ 0 := by
    have hval : (Q₂.map Complex.ofRealHom).eval (-z) = 4 * z * (z.re : ℂ) := by
      have hz_im_sq : ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) = 2 * (z.re : ℂ) * z - z ^ 2 := by
        apply Complex.ext
        · simp [sq]; ring
        · simp [sq]; ring
      simp only [Q₂, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C, Complex.ofRealHom_eq_coe, eval_add, eval_sub,
        eval_mul, eval_pow, eval_X, eval_C]
      rw [hz_im_sq]
      push_cast
      ring
    rw [hval]
    have hzne : z ≠ 0 := fun h => hzre (by simp [h])
    exact mul_ne_zero (mul_ne_zero (by norm_num) hzne) (Complex.ofReal_ne_zero.mpr hzre)
  have hR₁_neg_z : (R₁.map Complex.ofRealHom).IsRoot (-z) := by
    rw [Polynomial.IsRoot]
    have hgz := hG_neg_z
    rw [Polynomial.IsRoot, hR₁, Polynomial.map_mul, eval_mul] at hgz
    exact (mul_eq_zero.mp hgz).resolve_left hQ₂_neg_z
  have hnegz_im : (-z).im ≠ 0 := by simp [hzim]
  obtain ⟨G₁, hG₁, _⟩ := realPoly_dvd_quadratic_of_complex_root hR₁_neg_z hnegz_im
  set Q₂' : Polynomial ℝ := X ^ 2 - C (2 * (-z).re) * X + C ((-z).re ^ 2 + (-z).im ^ 2)
  have hQ₂'_eq : Q₂' = X ^ 2 + C (2 * z.re) * X + C (z.re ^ 2 + z.im ^ 2) := by
    simp only [Q₂', Complex.neg_re, Complex.neg_im, mul_neg, neg_sq, C_neg, neg_mul, sub_neg_eq_add]
  set A₀ : Polynomial ℝ := X ^ 2 - C (z.re ^ 2 + z.im ^ 2)
  set B₀ : Polynomial ℝ := C (2 * z.im) * X
  have hprod_eq : Q₂ * Q₂' = A₀ ^ 2 + B₀ ^ 2 := by
    have hc1 : C (2 * z.re) = 2 * C z.re := by rw [Polynomial.C_mul, Polynomial.C_ofNat]
    have hc2 : C (z.re ^ 2 + z.im ^ 2) = C z.re ^ 2 + C z.im ^ 2 := by
      rw [Polynomial.C_add, Polynomial.C_pow, Polynomial.C_pow]
    have hc3 : C (2 * z.im) = 2 * C z.im := by rw [Polynomial.C_mul, Polynomial.C_ofNat]
    rw [hQ₂'_eq]
    simp only [Q₂, A₀, B₀, hc1, hc2, hc3]
    ring
  have hG_eq : G = (A₀ ^ 2 + B₀ ^ 2) * G₁ := by
    rw [hR₁, hG₁, ← mul_assoc, hprod_eq]
  have hQ₂_deg : Q₂.natDegree = 2 :=
    quadratic_natDegree_eq_two (2 * z.re) (z.re ^ 2 + z.im ^ 2)
  have hQ₂'_deg : Q₂'.natDegree = 2 := by
    rw [hQ₂'_eq, show X ^ 2 + C (2 * z.re) * X + C (z.re ^ 2 + z.im ^ 2) =
      X ^ 2 - C (-(2 * z.re)) * X + C (z.re ^ 2 + z.im ^ 2) by simp [C_neg]]
    exact quadratic_natDegree_eq_two (-(2 * z.re)) (z.re ^ 2 + z.im ^ 2)
  have hQ₂_ne : Q₂ ≠ 0 := fun h => by
    rw [h, Polynomial.natDegree_zero] at hQ₂_deg; exact absurd hQ₂_deg (by decide)
  have hQ₂'_ne : Q₂' ≠ 0 := fun h => by
    rw [h, Polynomial.natDegree_zero] at hQ₂'_deg; exact absurd hQ₂'_deg (by decide)
  have hK_deg : (A₀ ^ 2 + B₀ ^ 2).natDegree = 4 := by
    rw [← hprod_eq, Polynomial.natDegree_mul hQ₂_ne hQ₂'_ne, hQ₂_deg, hQ₂'_deg]
  have hK_ne : A₀ ^ 2 + B₀ ^ 2 ≠ 0 := fun h => by
    rw [h, Polynomial.natDegree_zero] at hK_deg; exact absurd hK_deg (by decide)
  have hA₀_ev : HasParity A₀ 0 := hasParity_X_sq.sub (HasParity.const _)
  have hB₀_odd : HasParity B₀ 1 :=
    (HasParity.X.C_mul (2 * z.im)).mod_two (by decide)
  have hK_ev : HasParity (A₀ ^ 2 + B₀ ^ 2) 0 := by
    rw [sq, sq]
    exact ((hA₀_ev.mul hA₀_ev).mod_two (by decide)).add
      ((hB₀_odd.mul hB₀_odd).mod_two (by decide))
  have hK_pos : ∀ t : ℝ, 0 < (A₀ ^ 2 + B₀ ^ 2).eval t := fun t => by
    rw [← hprod_eq, eval_mul]
    have hp1 : Q₂.eval t = (t - z.re) ^ 2 + z.im ^ 2 := by simp [Q₂]; ring
    have hp2 : Q₂'.eval t = (t + z.re) ^ 2 + z.im ^ 2 := by rw [hQ₂'_eq]; simp; ring
    rw [hp1, hp2]
    exact mul_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hzim))
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hzim))
  have hG₁_nonneg : ∀ t : ℝ, 0 ≤ G₁.eval t := fun t => by
    have hv := hG_nonneg t
    rw [hG_eq, eval_mul] at hv
    exact nonneg_of_mul_nonneg_right hv (hK_pos t)
  exact ⟨G₁, hG_eq, hK_deg, hasParity_zero_of_mul_left (hG_eq ▸ hG_ev) hK_ev hK_ne, hG₁_nonneg⟩

/-- Every even real polynomial nonnegative on all of `ℝ` is a sum `P₁^2 + P₂^2` of squares
of an even polynomial `P₁` and an odd polynomial `P₂` with `2 * deg Pᵢ ≤ deg G`. -/
private lemma even_nonneg_sq_add_odd_sq :
    ∀ (n : ℕ) (G : Polynomial ℝ), G.natDegree ≤ n → HasParity G 0 → (∀ t : ℝ, 0 ≤ G.eval t) →
      ∃ P₁ P₂ : Polynomial ℝ, G = P₁ ^ 2 + P₂ ^ 2 ∧
        HasParity P₁ 0 ∧ HasParity P₂ 1 ∧
        2 * P₁.natDegree ≤ G.natDegree ∧ 2 * P₂.natDegree ≤ G.natDegree
  | 0, G, hn, _, hG_nonneg => by
      set c := G.coeff 0
      have hC : G = C c := Polynomial.eq_C_of_natDegree_le_zero hn
      have hc : 0 ≤ c := by
        have h0 := hG_nonneg 0
        rwa [hC, Polynomial.eval_C] at h0
      refine ⟨C (Real.sqrt c), 0, ?_, HasParity.const _, HasParity.zero 1, by simp, by simp⟩
      rw [hC, zero_pow two_ne_zero, add_zero, ← C_pow, Real.sq_sqrt hc]
  | n + 1, G, hn, hG_ev, hG_nonneg => by
      by_cases hdeg : G.natDegree ≤ n
      · exact even_nonneg_sq_add_odd_sq n G hdeg hG_ev hG_nonneg
      have hG_deg : G.natDegree = n + 1 := by omega
      have hG_ne : G ≠ 0 := fun h => by
        rw [h, Polynomial.natDegree_zero] at hG_deg
        exact absurd hG_deg (by omega)
      have hdeg_pos : 0 < (G.map Complex.ofRealHom).degree := by
        rw [Polynomial.degree_map_eq_of_injective Complex.ofRealHom.injective,
          Polynomial.degree_eq_natDegree hG_ne, hG_deg]
        exact_mod_cast Nat.succ_pos n
      obtain ⟨z, hz⟩ := Complex.exists_root hdeg_pos
      by_cases hz0 : z = 0
      · subst hz0
        have h0 : G.IsRoot 0 := by
          have hz' := hz
          rw [Polynomial.IsRoot, show (0 : ℂ) = ((0 : ℝ) : ℂ) by rfl, eval_map_ofRealHom] at hz'
          exact Complex.ofReal_injective hz'
        obtain ⟨G₁, hG_eq⟩ := poly_dvd_X_sq_of_even_isRoot_zero hG_ev h0
        have hG₁_ne : G₁ ≠ 0 := fun h => by
          rw [h, mul_zero] at hG_eq
          exact hG_ne hG_eq
        have hG₁_ev : HasParity G₁ 0 :=
          hasParity_zero_of_mul_left (hG_eq ▸ hG_ev) hasParity_X_sq
            (pow_ne_zero 2 Polynomial.X_ne_zero)
        have hG₁_nonneg : ∀ t : ℝ, 0 ≤ G₁.eval t := fun t => by
          have hne : ∀ u : ℝ, u ≠ 0 → 0 ≤ G₁.eval u := fun u hu => by
            have hv := hG_nonneg u
            rw [hG_eq, eval_mul, eval_pow, eval_X] at hv
            exact nonneg_of_mul_nonneg_right hv (sq_pos_of_ne_zero hu)
          by_cases ht0 : t = 0
          · subst ht0
            exact eval_nonneg_of_punctured_Ioo (a := -1) (b := 1) (by norm_num)
              ⟨by norm_num, by norm_num⟩ fun u _ hu => hne u hu
          · exact hne t ht0
        have hG₁_deg : G.natDegree = 2 + G₁.natDegree := by
          rw [hG_eq, Polynomial.natDegree_mul (pow_ne_zero 2 Polynomial.X_ne_zero) hG₁_ne,
            Polynomial.natDegree_X_pow]
        obtain ⟨Q₁, Q₂, hQ_eq, hQ₁_ev, hQ₂_odd, hQ₁_deg, hQ₂_deg⟩ :=
          even_nonneg_sq_add_odd_sq n G₁ (by omega) hG₁_ev hG₁_nonneg
        refine ⟨X * Q₂, X * Q₁, ?_, (HasParity.X.mul hQ₂_odd).mod_two (by decide),
          (HasParity.X.mul hQ₁_ev).mod_two (by decide), ?_, ?_⟩
        · rw [hG_eq, hQ_eq]
          ring
        · have h1 : (X * Q₂).natDegree ≤ 1 + Q₂.natDegree :=
            (Polynomial.natDegree_mul_le).trans (by simp)
          omega
        · have h1 : (X * Q₁).natDegree ≤ 1 + Q₁.natDegree :=
            (Polynomial.natDegree_mul_le).trans (by simp)
          omega
      · by_cases hzim : z.im = 0
        · set r := z.re
          have hr_ne : r ≠ 0 := fun h => hz0 (Complex.ext h hzim)
          have hr_eq : (r : ℂ) = z := Complex.ext rfl hzim.symm
          have hr_root : G.IsRoot r := by
            have hz' := hz
            rw [Polynomial.IsRoot, ← hr_eq, eval_map_ofRealHom] at hz'
            exact Complex.ofReal_injective hz'
          obtain ⟨G₁, hG_eq, hG₁_ev, hG₁_nonneg⟩ :=
            even_nonneg_step_real_nonzero hG_ev hG_nonneg hr_ne hr_root
          have hG₁_ne : G₁ ≠ 0 := fun h => by
            rw [h, mul_zero] at hG_eq
            exact hG_ne hG_eq
          have hK0_deg : (X ^ 2 - C (r ^ 2) : Polynomial ℝ).natDegree = 2 := by
            rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]
          have hK0_ne : (X ^ 2 - C (r ^ 2) : Polynomial ℝ) ≠ 0 := fun h => by
            rw [h, Polynomial.natDegree_zero] at hK0_deg
            exact absurd hK0_deg (by decide)
          have hK_deg : ((X ^ 2 - C (r ^ 2) : Polynomial ℝ) ^ 2).natDegree = 4 := by
            rw [sq, Polynomial.natDegree_mul hK0_ne hK0_ne, hK0_deg]
          have hK_ne : (X ^ 2 - C (r ^ 2) : Polynomial ℝ) ^ 2 ≠ 0 := fun h => by
            rw [h, Polynomial.natDegree_zero] at hK_deg
            exact absurd hK_deg (by decide)
          have hG₁_deg : G.natDegree = 4 + G₁.natDegree := by
            rw [hG_eq, Polynomial.natDegree_mul hK_ne hG₁_ne, hK_deg]
          obtain ⟨Q₁, Q₂, hQ_eq, hQ₁_ev, hQ₂_odd, hQ₁_deg, hQ₂_deg⟩ :=
            even_nonneg_sq_add_odd_sq n G₁ (by omega) hG₁_ev hG₁_nonneg
          set K₀ : Polynomial ℝ := X ^ 2 - C (r ^ 2)
          have hK₀_ev : HasParity K₀ 0 := hasParity_X_sq.sub (HasParity.const _)
          have hK₀_deg : K₀.natDegree ≤ 2 := hK0_deg.le
          refine ⟨K₀ * Q₁, K₀ * Q₂, ?_, (hK₀_ev.mul hQ₁_ev).mod_two (by decide),
            (hK₀_ev.mul hQ₂_odd).mod_two (by decide), ?_, ?_⟩
          · rw [hG_eq, hQ_eq]
            ring
          · have h1 := (Polynomial.natDegree_mul_le (p := K₀) (q := Q₁)).trans
              (Nat.add_le_add hK₀_deg le_rfl)
            omega
          · have h1 := (Polynomial.natDegree_mul_le (p := K₀) (q := Q₂)).trans
              (Nat.add_le_add hK₀_deg le_rfl)
            omega
        · by_cases hzre : z.re = 0
          · obtain ⟨G₁, hG_eq, _⟩ := realPoly_dvd_quadratic_of_complex_root hz hzim
            set b := z.im
            have hQ₂_eq : X ^ 2 - C (2 * z.re) * X + C (z.re ^ 2 + z.im ^ 2) =
                X ^ 2 + C (b ^ 2) := by
              simp [hzre, b]
            rw [hQ₂_eq] at hG_eq
            have hQ₂_deg : (X ^ 2 + C (b ^ 2) : Polynomial ℝ).natDegree = 2 := by
              rw [Polynomial.natDegree_add_C, Polynomial.natDegree_X_pow]
            have hQ₂_ne : (X ^ 2 + C (b ^ 2) : Polynomial ℝ) ≠ 0 := fun h => by
              rw [h, Polynomial.natDegree_zero] at hQ₂_deg
              exact absurd hQ₂_deg (by decide)
            have hQ₂_ev : HasParity (X ^ 2 + C (b ^ 2) : Polynomial ℝ) 0 :=
              hasParity_X_sq.add (HasParity.const _)
            have hG₁_ne : G₁ ≠ 0 := fun h => by
              rw [h, mul_zero] at hG_eq
              exact hG_ne hG_eq
            have hG₁_ev : HasParity G₁ 0 :=
              hasParity_zero_of_mul_left (hG_eq ▸ hG_ev) hQ₂_ev hQ₂_ne
            have hG₁_nonneg : ∀ t : ℝ, 0 ≤ G₁.eval t := fun t => by
              have hv := hG_nonneg t
              rw [hG_eq, eval_mul, eval_add, eval_pow, eval_X, eval_C] at hv
              exact nonneg_of_mul_nonneg_right hv
                (add_pos_of_nonneg_of_pos (sq_nonneg t) (sq_pos_of_ne_zero hzim))
            have hG₁_deg : G.natDegree = 2 + G₁.natDegree := by
              rw [hG_eq, Polynomial.natDegree_mul hQ₂_ne hG₁_ne, hQ₂_deg]
            obtain ⟨Q₁, Q₂, hQ_eq, hQ₁_ev, hQ₂_odd, hQ₁_deg, hQ₂_deg_r⟩ :=
              even_nonneg_sq_add_odd_sq n G₁ (by omega) hG₁_ev hG₁_nonneg
            refine ⟨C b * Q₁ - X * Q₂, C b * Q₂ + X * Q₁, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hG_eq, hQ_eq, Polynomial.C_pow]
              ring
            · exact (((HasParity.const b).mul hQ₁_ev).mod_two (by decide)).sub
                ((HasParity.X.mul hQ₂_odd).mod_two (by decide))
            · exact (((HasParity.const b).mul hQ₂_odd).mod_two (by decide)).add
                ((HasParity.X.mul hQ₁_ev).mod_two (by decide))
            · have h1 := Polynomial.natDegree_C_mul_le b Q₁
              have h2 : (X * Q₂).natDegree ≤ 1 + Q₂.natDegree :=
                (Polynomial.natDegree_mul_le).trans (by simp)
              have h3 := (Polynomial.natDegree_sub_le (C b * Q₁) (X * Q₂)).trans (max_le_max h1 h2)
              omega
            · have h1 := Polynomial.natDegree_C_mul_le b Q₂
              have h2 : (X * Q₁).natDegree ≤ 1 + Q₁.natDegree :=
                (Polynomial.natDegree_mul_le).trans (by simp)
              have h3 := (Polynomial.natDegree_add_le (C b * Q₂) (X * Q₁)).trans (max_le_max h1 h2)
              omega
          · obtain ⟨G₁, hG_eq, hK_deg, hG₁_ev, hG₁_nonneg⟩ :=
              even_nonneg_step_complex hG_ev hG_nonneg hz hzre hzim
            set A₀ : Polynomial ℝ := X ^ 2 - C (z.re ^ 2 + z.im ^ 2)
            set B₀ : Polynomial ℝ := C (2 * z.im) * X
            have hK_ne : A₀ ^ 2 + B₀ ^ 2 ≠ 0 := fun h => by
              rw [h, Polynomial.natDegree_zero] at hK_deg
              exact absurd hK_deg (by decide)
            have hG₁_ne : G₁ ≠ 0 := fun h => by
              rw [h, mul_zero] at hG_eq
              exact hG_ne hG_eq
            have hG₁_deg : G.natDegree = 4 + G₁.natDegree := by
              rw [hG_eq, Polynomial.natDegree_mul hK_ne hG₁_ne, hK_deg]
            obtain ⟨Q₁, Q₂, hQ_eq, hQ₁_ev, hQ₂_odd, hQ₁_deg, hQ₂_deg⟩ :=
              even_nonneg_sq_add_odd_sq n G₁ (by omega) hG₁_ev hG₁_nonneg
            have hA₀_ev : HasParity A₀ 0 := hasParity_X_sq.sub (HasParity.const _)
            have hB₀_odd : HasParity B₀ 1 :=
              (HasParity.X.C_mul (2 * z.im)).mod_two (by decide)
            have hA₀_deg : A₀.natDegree ≤ 2 := by
              rw [show A₀ = X ^ 2 - C (z.re ^ 2 + z.im ^ 2) by rfl,
                Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]
            have hB₀_deg : B₀.natDegree ≤ 1 :=
              (Polynomial.natDegree_C_mul_le (2 * z.im) X).trans (by simp)
            refine ⟨A₀ * Q₁ - B₀ * Q₂, A₀ * Q₂ + B₀ * Q₁, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hG_eq, hQ_eq]
              ring
            · exact ((hA₀_ev.mul hQ₁_ev).mod_two (by decide)).sub
                ((hB₀_odd.mul hQ₂_odd).mod_two (by decide))
            · exact ((hA₀_ev.mul hQ₂_odd).mod_two (by decide)).add
                ((hB₀_odd.mul hQ₁_ev).mod_two (by decide))
            · have h1 := (Polynomial.natDegree_mul_le (p := A₀) (q := Q₁)).trans
                (Nat.add_le_add hA₀_deg le_rfl)
              have h2 := (Polynomial.natDegree_mul_le (p := B₀) (q := Q₂)).trans
                (Nat.add_le_add hB₀_deg le_rfl)
              have h3 := (Polynomial.natDegree_sub_le (A₀ * Q₁) (B₀ * Q₂)).trans (max_le_max h1 h2)
              omega
            · have h1 := (Polynomial.natDegree_mul_le (p := A₀) (q := Q₂)).trans
                (Nat.add_le_add hA₀_deg le_rfl)
              have h2 := (Polynomial.natDegree_mul_le (p := B₀) (q := Q₁)).trans
                (Nat.add_le_add hB₀_deg le_rfl)
              have h3 := (Polynomial.natDegree_add_le (A₀ * Q₂) (B₀ * Q₁)).trans (max_le_max h1 h2)
              omega

private lemma odd_poly_eq_X_mul_halve {P : Polynomial ℝ} (hP : HasParity P 1) :
    ∃ Q : Polynomial ℝ, P = X * Q.comp (X ^ 2) ∧
      (P = 0 → Q = 0) ∧ (P ≠ 0 → 2 * Q.natDegree ≤ P.natDegree - 1) := by
  by_cases hP0 : P = 0
  · refine ⟨0, by simp [hP0], fun _ => rfl, fun h => absurd hP0 h⟩
  have h0 : P.IsRoot 0 := by
    rw [Polynomial.IsRoot, ← Polynomial.coeff_zero_eq_eval_zero]
    exact hP 0 (by decide)
  obtain ⟨R, hR⟩ := Polynomial.dvd_iff_isRoot.mpr h0
  rw [Polynomial.C_0, sub_zero] at hR
  have hR_ev : HasParity R 0 := fun i hi => by
    have hmod : (i + 1) % 2 ≠ 1 := by omega
    have hci := hP (i + 1) hmod
    rwa [hR, Polynomial.coeff_X_mul] at hci
  have hR_ne : R ≠ 0 := fun h => by rw [h, mul_zero] at hR; exact hP0 hR
  have hP_deg : P.natDegree = 1 + R.natDegree := by
    rw [hR, Polynomial.natDegree_mul Polynomial.X_ne_zero hR_ne, Polynomial.natDegree_X]
  refine ⟨halveEven R, by rw [halveEven_comp_X_sq hR_ev, hR], fun h => absurd h hP0, fun _ => ?_⟩
  have h1 := halveEven_natDegree_le R
  omega

private noncomputable def mobiusHomog (m : ℕ) (Q : Polynomial ℝ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (m + 1), C (Q.coeff i) * X ^ i * (1 - X) ^ (m - i)

private lemma mobiusHomog_natDegree_le (m : ℕ) (Q : Polynomial ℝ) :
    (mobiusHomog m Q).natDegree ≤ m := by
  refine natDegree_le_of_coeff_zero fun n hn => ?_
  simp only [mobiusHomog, coeff_finset_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Finset.mem_range] at hi
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  have h1x : (1 - X : Polynomial ℝ).natDegree ≤ 1 := by
    rw [show (1 - X : Polynomial ℝ) = -X + C 1 by rw [Polynomial.C_1]; ring,
      Polynomial.natDegree_add_C, Polynomial.natDegree_neg, Polynomial.natDegree_X]
  have hpow : ((1 - X : Polynomial ℝ) ^ (m - i)).natDegree ≤ m - i :=
    (Polynomial.natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left (m - i) h1x)
  have hcx : (C (Q.coeff i) * X ^ i).natDegree ≤ i :=
    (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have htot : (C (Q.coeff i) * X ^ i * (1 - X) ^ (m - i)).natDegree ≤ m :=
    (Polynomial.natDegree_mul_le).trans (by omega)
  exact lt_of_le_of_lt htot hn

private lemma mobiusHomog_eval {m : ℕ} {Q : Polynomial ℝ} (hdeg : Q.natDegree ≤ m)
    {y : ℝ} (hy1 : y ≠ 1) :
    (mobiusHomog m Q).eval y = (1 - y) ^ m * Q.eval (y / (1 - y)) := by
  have hne : 1 - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  rw [mobiusHomog, Polynomial.eval_finsetSum]
  have hQ_sum : Q.eval (y / (1 - y)) =
      ∑ i ∈ Finset.range (m + 1), Q.coeff i * (y / (1 - y)) ^ i :=
    Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hdeg (Nat.lt_succ_self m)) (y / (1 - y))
  rw [hQ_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  simp only [eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one]
  have hsplit : (1 - y) ^ m = (1 - y) ^ i * (1 - y) ^ (m - i) := by
    rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp hi)]
  rw [mul_left_comm ((1 - y) ^ m), hsplit, div_pow]
  field_simp [hne]

/-- Real-polynomial SOS decomposition on `[-1, 1]` ([GilyenSuLowWiebe2019], Lemma 6): every even
polynomial `A ∈ ℝ[X]` of degree `≤ 2k` with `0 ≤ A(x)` on `[-1, 1]` decomposes as
`B^2 + (1 - X^2) C^2` with `deg B ≤ k`, `deg C < k`, `HasParity B k`, and
`HasParity C (k + 1)`. -/
theorem even_nonneg_eq_sq_add_one_sub_sq (k : ℕ) (A : Polynomial ℝ) (hA_ev : HasParity A 0)
    (hA_deg : A.natDegree ≤ 2 * k) (hA_nonneg : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ A.eval x) :
    ∃ B C : Polynomial ℝ,
      A = B ^ 2 + (1 - X ^ 2) * C ^ 2 ∧
        B.natDegree ≤ k ∧ C.degree < (k : WithBot ℕ) ∧
        HasParity B k ∧ HasParity C (k + 1) := by
  by_cases hk0 : k = 0
  · subst hk0
    set c := A.coeff 0
    have hA_c : A = C c := Polynomial.eq_C_of_natDegree_le_zero (by simpa using hA_deg)
    have hc : 0 ≤ c := by
      have h0 := hA_nonneg 0 ⟨by norm_num, by norm_num⟩
      rwa [hA_c, Polynomial.eval_C] at h0
    refine ⟨C (Real.sqrt c), 0, ?_, by simp, WithBot.bot_lt_coe 0,
      HasParity.const _, HasParity.zero 1⟩
    rw [hA_c, zero_pow two_ne_zero, mul_zero, add_zero, ← C_pow, Real.sq_sqrt hc]
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk0
  set Ahalf := halveEven A
  have hAh_comp : Ahalf.comp (X ^ 2) = A := halveEven_comp_X_sq hA_ev
  have hAh_deg : Ahalf.natDegree ≤ k := (halveEven_natDegree_le A).trans (by omega)
  have hAh_01 : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ Ahalf.eval y := fun y hy => by
    set x := Real.sqrt y
    have hx_mem : x ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by linarith [Real.sqrt_nonneg y], by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hy.2⟩
    have hv := hA_nonneg x hx_mem
    rwa [← hAh_comp, Polynomial.eval_comp, eval_pow, eval_X, Real.sq_sqrt hy.1] at hv
  set G : Polynomial ℝ :=
    ∑ i ∈ Finset.range (k + 1), C (Ahalf.coeff i) * (X ^ 2) ^ i * (1 + X ^ 2) ^ (k - i)
  have hG_ev : HasParity G 0 := by
    refine fun n hn => ?_
    rw [coeff_finset_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 : HasParity (C (Ahalf.coeff i) * (X ^ 2) ^ i) 0 :=
      ((HasParity.const (Ahalf.coeff i)).mul (hasParity_X_sq.pow i)).mod_two (by simp)
    have h2 : HasParity ((1 + X ^ 2 : Polynomial ℝ) ^ (k - i)) 0 :=
      ((HasParity.one.add hasParity_X_sq).pow (k - i)).mod_two (by simp)
    exact h1.mul h2 n (by simpa using hn)
  have hG_deg : G.natDegree ≤ 2 * k := by
    refine natDegree_le_of_coeff_zero fun n hn => ?_
    rw [coeff_finset_sum]
    refine Finset.sum_eq_zero fun i hi => Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    rw [Finset.mem_range] at hi
    have hx2 : (X ^ 2 : Polynomial ℝ).natDegree ≤ 2 := by compute_degree!
    have h1x2 : (1 + X ^ 2 : Polynomial ℝ).natDegree ≤ 2 := by compute_degree!
    have hp1 : ((X ^ 2 : Polynomial ℝ) ^ i).natDegree ≤ 2 * i :=
      (Polynomial.natDegree_pow_le).trans ((Nat.mul_le_mul_left i hx2).trans_eq (mul_comm i 2))
    have hp2 : ((1 + X ^ 2 : Polynomial ℝ) ^ (k - i)).natDegree ≤ 2 * (k - i) :=
      (Polynomial.natDegree_pow_le).trans
        ((Nat.mul_le_mul_left (k - i) h1x2).trans_eq (mul_comm (k - i) 2))
    have htot := (Polynomial.natDegree_mul_le (p := C (Ahalf.coeff i) * (X ^ 2) ^ i)
      (q := (1 + X ^ 2) ^ (k - i))).trans
      (Nat.add_le_add ((Polynomial.natDegree_C_mul_le _ _).trans hp1) hp2)
    omega
  have hG_eval : ∀ t : ℝ, G.eval t = (1 + t ^ 2) ^ k * Ahalf.eval (t ^ 2 / (1 + t ^ 2)) :=
    fun t => by
      have hpos : 0 < 1 + t ^ 2 := by positivity
      have hAh_sum : Ahalf.eval (t ^ 2 / (1 + t ^ 2)) =
          ∑ i ∈ Finset.range (k + 1), Ahalf.coeff i * (t ^ 2 / (1 + t ^ 2)) ^ i :=
        Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hAh_deg (Nat.lt_succ_self k)) _
      rw [hAh_sum, Polynomial.eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      simp only [eval_mul, eval_C, eval_pow, eval_X, eval_add, eval_one]
      have hsplit : (1 + t ^ 2) ^ k = (1 + t ^ 2) ^ i * (1 + t ^ 2) ^ (k - i) := by
        rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp hi)]
      rw [mul_left_comm ((1 + t ^ 2) ^ k), hsplit, div_pow]
      field_simp [hpos.ne']
  have hG_nonneg : ∀ t : ℝ, 0 ≤ G.eval t := fun t => by
    rw [hG_eval]
    have hu_mem : t ^ 2 / (1 + t ^ 2) ∈ Set.Icc (0 : ℝ) 1 := by
      have hpos : 0 < 1 + t ^ 2 := by positivity
      exact ⟨div_nonneg (sq_nonneg t) hpos.le, (div_le_one hpos).mpr (by linarith)⟩
    exact mul_nonneg (by positivity) (hAh_01 _ hu_mem)
  obtain ⟨P₁, P₂, hG_eq, hP₁_ev, hP₂_odd, hP₁_deg, hP₂_deg⟩ :=
    even_nonneg_sq_add_odd_sq (2 * k) G hG_deg hG_ev hG_nonneg
  set Q₁ := halveEven P₁
  have hQ₁_comp : Q₁.comp (X ^ 2) = P₁ := halveEven_comp_X_sq hP₁_ev
  have hQ₁_deg : Q₁.natDegree ≤ k / 2 :=
    (halveEven_natDegree_le P₁).trans (Nat.div_le_div_right (by omega))
  obtain ⟨Q₂, hQ₂_comp, hQ₂_zero, hQ₂_deg⟩ := odd_poly_eq_X_mul_halve hP₂_odd
  have hQ₂_le : Q₂.natDegree ≤ (k - 1) / 2 := by
    by_cases hP₂0 : P₂ = 0
    · simp [hQ₂_zero hP₂0]
    · have hP₂_le : P₂.natDegree ≤ k := by omega
      have hQ₂_nat := (hQ₂_deg hP₂0).trans (Nat.sub_le_sub_right hP₂_le 1)
      exact (Nat.le_div_iff_mul_le zero_lt_two).mpr (by omega)
  have hAh_pointwise : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      Ahalf.eval y = (1 - y) ^ k *
        (Q₁.eval (y / (1 - y)) ^ 2 + (y / (1 - y)) * Q₂.eval (y / (1 - y)) ^ 2) :=
    fun y hy => by
      have hy1 : 1 - y ≠ 0 := by linarith [hy.2]
      set t := Real.sqrt (y / (1 - y))
      have ht2 : t ^ 2 = y / (1 - y) := Real.sq_sqrt (div_nonneg hy.1.le (by linarith [hy.2]))
      have ht_1add : 1 + t ^ 2 = (1 - y)⁻¹ := by
        rw [ht2]
        field_simp [hy1]
        ring
      have ht_u : t ^ 2 / (1 + t ^ 2) = y := by
        rw [ht_1add, ht2]
        field_simp [hy1]
      have hGt := congrArg (Polynomial.eval t) hG_eq
      rw [hG_eval t, ht_u, ht_1add, inv_pow] at hGt
      have hP₁t : P₁.eval t = Q₁.eval (y / (1 - y)) := by
        rw [← hQ₁_comp, Polynomial.eval_comp, eval_pow, eval_X, ht2]
      have hP₂t : P₂.eval t ^ 2 = (y / (1 - y)) * (Q₂.eval (y / (1 - y))) ^ 2 := by
        rw [hQ₂_comp, eval_mul, eval_X, Polynomial.eval_comp, eval_pow, eval_X, mul_pow, ht2]
      rw [eval_add, eval_pow, eval_pow, hP₁t, hP₂t] at hGt
      have hmul := congrArg ((1 - y) ^ k * ·) hGt
      rwa [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hy1), one_mul] at hmul
  have hinf : (Set.Ioo (0 : ℝ) 1).Infinite := Set.Ioo_infinite zero_lt_one
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hm_eq : k = 2 * m := by omega
    subst hm_eq
    have hm_pos : 1 ≤ m := by omega
    set B₀ := mobiusHomog m Q₁
    set C₀ := mobiusHomog (m - 1) Q₂
    have hAh_eq : Ahalf = B₀ ^ 2 + X * (1 - X) * C₀ ^ 2 := by
      refine Polynomial.eq_of_infinite_eval_eq Ahalf (B₀ ^ 2 + X * (1 - X) * C₀ ^ 2)
        (hinf.mono fun y hy => ?_)
      change Ahalf.eval y = (B₀ ^ 2 + X * (1 - X) * C₀ ^ 2).eval y
      have hy1 : 1 - y ≠ 0 := by linarith [hy.2]
      have hQ₁_m : Q₁.natDegree ≤ m := hQ₁_deg.trans_eq (by omega)
      have hQ₂_m : Q₂.natDegree ≤ m - 1 := hQ₂_le.trans_eq (by omega)
      simp only [eval_add, eval_pow, eval_mul, eval_X, eval_sub, eval_one, hAh_pointwise y hy,
        B₀, C₀, mobiusHomog_eval hQ₁_m hy.2.ne, mobiusHomog_eval hQ₂_m hy.2.ne, mul_pow,
        ← pow_mul, mul_comm m 2, mul_comm (m - 1) 2]
      have hp : (1 - y) ^ (2 * m) = (1 - y) ^ 2 * (1 - y) ^ (2 * (m - 1)) := by
        rw [← pow_add, show 2 + 2 * (m - 1) = 2 * m by omega]
      rw [mul_add]
      nth_rw 2 [hp]
      field_simp [hy1]
    refine ⟨B₀.comp (X ^ 2), X * C₀.comp (X ^ 2), ?_, ?_, ?_,
      (hasParity_comp_X_sq B₀).mod_two (by simp), ?_⟩
    · rw [← hAh_comp, hAh_eq, Polynomial.add_comp, Polynomial.pow_comp, Polynomial.mul_comp,
        Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp,
        Polynomial.pow_comp]
      ring
    · exact (natDegree_comp_X_sq_le B₀).trans
        (Nat.mul_le_mul_left 2 (mobiusHomog_natDegree_le m Q₁))
    · refine degree_lt_of_natDegree_le_pred hk_pos ?_
      have h1 : (X * C₀.comp (X ^ 2)).natDegree ≤ 1 + (C₀.comp (X ^ 2)).natDegree :=
        (Polynomial.natDegree_mul_le).trans (by simp)
      have h2 := (natDegree_comp_X_sq_le C₀).trans
        (Nat.mul_le_mul_left 2 (mobiusHomog_natDegree_le (m - 1) Q₂))
      omega
    · have h1 :=
        (HasParity.X.mul (hasParity_comp_X_sq C₀)).mod_two (by decide : (1 + 0) % 2 = 1 % 2)
      exact h1.mod_two (by omega)
  · have hm_eq : k = 2 * m + 1 := by omega
    subst hm_eq
    set C₀ := mobiusHomog m Q₁
    set B₀ := mobiusHomog m Q₂
    have hAh_eq : Ahalf = X * B₀ ^ 2 + (1 - X) * C₀ ^ 2 := by
      refine Polynomial.eq_of_infinite_eval_eq Ahalf (X * B₀ ^ 2 + (1 - X) * C₀ ^ 2)
        (hinf.mono fun y hy => ?_)
      change Ahalf.eval y = (X * B₀ ^ 2 + (1 - X) * C₀ ^ 2).eval y
      have hy1 : 1 - y ≠ 0 := by linarith [hy.2]
      have hQ₁_m : Q₁.natDegree ≤ m := hQ₁_deg.trans_eq (by omega)
      have hQ₂_m : Q₂.natDegree ≤ m := hQ₂_le.trans_eq (by omega)
      simp only [eval_add, eval_mul, eval_X, eval_pow, eval_sub, eval_one, hAh_pointwise y hy,
        B₀, C₀, mobiusHomog_eval hQ₂_m hy.2.ne, mobiusHomog_eval hQ₁_m hy.2.ne, mul_pow,
        ← pow_mul, mul_comm m 2]
      have hp : (1 - y) ^ (2 * m + 1) = (1 - y) * (1 - y) ^ (2 * m) := by
        rw [add_comm, pow_add, pow_one]
      rw [hp]
      field_simp [hy1]
      ring
    refine ⟨X * B₀.comp (X ^ 2), C₀.comp (X ^ 2), ?_, ?_, ?_, ?_,
      (hasParity_comp_X_sq C₀).mod_two (by omega)⟩
    · rw [← hAh_comp, hAh_eq, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp,
        Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp,
        Polynomial.pow_comp]
      ring
    · have h1 : (X * B₀.comp (X ^ 2)).natDegree ≤ 1 + (B₀.comp (X ^ 2)).natDegree :=
        (Polynomial.natDegree_mul_le).trans (by simp)
      have h2 := (natDegree_comp_X_sq_le B₀).trans
        (Nat.mul_le_mul_left 2 (mobiusHomog_natDegree_le m Q₂))
      omega
    · exact degree_lt_of_natDegree_le_pred hk_pos
        ((natDegree_comp_X_sq_le C₀).trans
          (Nat.mul_le_mul_left 2 (mobiusHomog_natDegree_le m Q₁)))
    · exact (HasParity.X.mul (hasParity_comp_X_sq B₀)).mod_two (by omega)

private lemma mul_star_real_add_I_imag (A B : Polynomial ℝ) :
    (A.map Complex.ofRealHom + C Complex.I * B.map Complex.ofRealHom) *
      starPoly (A.map Complex.ofRealHom + C Complex.I * B.map Complex.ofRealHom) =
      (A ^ 2 + B ^ 2).map Complex.ofRealHom := by
  have hstar_map : ∀ F : Polynomial ℝ,
      starPoly (F.map Complex.ofRealHom) = F.map Complex.ofRealHom := fun F => by
    ext i; simp [Polynomial.coeff_map]
  have hIstar : star Complex.I = -Complex.I := by simp
  have hIsq : (C Complex.I : Polynomial ℂ) * C (-Complex.I) = 1 := by
    rw [← C_mul]; simp
  rw [starPoly_add, starPoly_mul, starPoly_C, hstar_map, hstar_map, hIstar, Polynomial.map_add,
    Polynomial.map_pow, Polynomial.map_pow]
  calc (A.map Complex.ofRealHom + C Complex.I * B.map Complex.ofRealHom) *
          (A.map Complex.ofRealHom + C (-Complex.I) * B.map Complex.ofRealHom)
      = (A.map Complex.ofRealHom) ^ 2 +
          (C Complex.I + C (-Complex.I)) * (A.map Complex.ofRealHom * B.map Complex.ofRealHom) +
          (C Complex.I * C (-Complex.I)) * (B.map Complex.ofRealHom) ^ 2 := by ring
    _ = (A.map Complex.ofRealHom) ^ 2 + (B.map Complex.ofRealHom) ^ 2 := by
        rw [← C_add, add_neg_cancel, C_0, zero_mul, add_zero, hIsq, one_mul]

/-- Real-part QSP completion ([GilyenSuLowWiebe2019], Theorem 5): given real polynomials `P_R, Q_R`
with `deg P_R ≤ k`, `deg Q_R < k`, parities `k mod 2` and `(k + 1) mod 2`, and
`P_R(x)^2 + (1 - x^2) Q_R(x)^2 ≤ 1` on `[-1, 1]`, there exists a Theorem 3 complex QSP pair
`(P, Q)` with `rePoly P = P_R` and `rePoly Q = Q_R`. -/
theorem exists_complex_qsp_of_real (k : ℕ) (P_R Q_R : Polynomial ℝ) (hP_deg : P_R.natDegree ≤ k)
    (hQ_deg : Q_R.degree < (k : WithBot ℕ)) (hP_par : HasParity P_R k)
    (hQ_par : HasParity Q_R (k + 1))
    (hle : ∀ x ∈ Set.Icc (-1 : ℝ) 1, P_R.eval x ^ 2 + (1 - x ^ 2) * Q_R.eval x ^ 2 ≤ 1) :
    ∃ P Q : Polynomial ℂ,
      P.natDegree ≤ k ∧ Q.degree < (k : WithBot ℕ) ∧
        HasParity P k ∧ HasParity Q (k + 1) ∧
        P * starPoly P + (1 - X ^ 2) * (Q * starPoly Q) = 1 ∧
        rePoly P = P_R ∧ rePoly Q = Q_R := by
  set A : Polynomial ℝ := 1 - P_R ^ 2 - (1 - X ^ 2) * Q_R ^ 2
  have hA_ev : HasParity A 0 := by
    have hp2 : HasParity (P_R ^ 2) 0 := by
      rw [sq]
      exact (hP_par.mul hP_par).mod_two (by omega)
    have hq2 : HasParity ((1 - X ^ 2) * Q_R ^ 2) 0 := by
      rw [sq Q_R]
      exact ((HasParity.one.sub hasParity_X_sq).mul
        ((hQ_par.mul hQ_par).mod_two (by omega : (k + 1 + (k + 1)) % 2 = 0 % 2))).mod_two
        (by decide)
    exact (HasParity.one.sub hp2).sub hq2
  have hA_deg : A.natDegree ≤ 2 * k := by
    have hp2 : (P_R ^ 2).natDegree ≤ 2 * k := (Polynomial.natDegree_pow_le).trans (by omega)
    have hq2 : ((1 - X ^ 2) * Q_R ^ 2).natDegree ≤ 2 * k := by
      by_cases hk0 : k = 0
      · subst hk0
        simp [eq_zero_of_degree_lt_zero hQ_deg]
      · have hQ_nat := natDegree_le_pred_of_degree_lt (Nat.pos_of_ne_zero hk0) hQ_deg
        have h1x : (1 - X ^ 2 : Polynomial ℝ).natDegree ≤ 2 :=
          (Polynomial.natDegree_sub_le _ _).trans (by simp)
        have hqpow : (Q_R ^ 2).natDegree ≤ 2 * (k - 1) :=
          (Polynomial.natDegree_pow_le).trans (by omega)
        exact (Polynomial.natDegree_mul_le).trans (by omega)
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le ((Polynomial.natDegree_sub_le _ _).trans (by simpa using hp2)) hq2)
  have hA_nonneg : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ A.eval x := fun x hx => by
    have h := hle x hx
    simp only [A, eval_sub, eval_one, eval_pow, eval_mul, eval_X]
    linarith
  obtain ⟨B, C_poly, hA_eq, hB_deg, hC_deg, hB_par, hC_par⟩ :=
    even_nonneg_eq_sq_add_one_sub_sq k A hA_ev hA_deg hA_nonneg
  set P : Polynomial ℂ := P_R.map Complex.ofRealHom + C Complex.I * B.map Complex.ofRealHom
  set Q : Polynomial ℂ := Q_R.map Complex.ofRealHom + C Complex.I * C_poly.map Complex.ofRealHom
  refine ⟨P, Q, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : (P_R.map Complex.ofRealHom).natDegree ≤ k :=
      (Polynomial.natDegree_map_le).trans hP_deg
    have h2 : (C Complex.I * B.map Complex.ofRealHom).natDegree ≤ k :=
      (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_map_le).trans hB_deg)
    exact (Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)
  · by_cases hk0 : k = 0
    · subst hk0
      simp [Q, eq_zero_of_degree_lt_zero hQ_deg, eq_zero_of_degree_lt_zero hC_deg]
    · have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk0
      refine degree_lt_of_natDegree_le_pred hk_pos ?_
      have h1 : (Q_R.map Complex.ofRealHom).natDegree ≤ k - 1 :=
        (Polynomial.natDegree_map_le).trans (natDegree_le_pred_of_degree_lt hk_pos hQ_deg)
      have h2 : (C Complex.I * C_poly.map Complex.ofRealHom).natDegree ≤ k - 1 :=
        (Polynomial.natDegree_C_mul_le _ _).trans
          ((Polynomial.natDegree_map_le).trans (natDegree_le_pred_of_degree_lt hk_pos hC_deg))
      exact (Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)
  · exact hP_par.map_ofReal.add (hB_par.map_ofReal.C_mul Complex.I)
  · exact hQ_par.map_ofReal.add (hC_par.map_ofReal.C_mul Complex.I)
  · have hsum : P_R ^ 2 + B ^ 2 + (1 - X ^ 2) * (Q_R ^ 2 + C_poly ^ 2) = 1 := by
      have hA_def : A = 1 - P_R ^ 2 - (1 - X ^ 2) * Q_R ^ 2 := rfl
      rw [hA_eq] at hA_def
      linear_combination hA_def
    have h1x : (1 - X ^ 2 : Polynomial ℝ).map Complex.ofRealHom = 1 - X ^ 2 := by
      simp [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X]
    rw [mul_star_real_add_I_imag P_R B, mul_star_real_add_I_imag Q_R C_poly, ← h1x,
      ← Polynomial.map_mul, ← Polynomial.map_add, hsum, Polynomial.map_one]
  · ext i
    simp [P, Polynomial.coeff_map, Polynomial.coeff_C_mul]
  · ext i
    simp [Q, Polynomial.coeff_map, Polynomial.coeff_C_mul]

/-- Equivalence characterizing real-part QSP pairs `(P_R, Q_R)` ([GilyenSuLowWiebe2019],
Theorem 5). -/
theorem exists_complex_qsp_of_real_iff (k : ℕ) (P_R Q_R : Polynomial ℝ) :
    (∃ P Q : Polynomial ℂ,
      P.natDegree ≤ k ∧ Q.degree < (k : WithBot ℕ) ∧
        HasParity P k ∧ HasParity Q (k + 1) ∧
        P * starPoly P + (1 - X ^ 2) * (Q * starPoly Q) = 1 ∧
        rePoly P = P_R ∧ rePoly Q = Q_R) ↔
      P_R.natDegree ≤ k ∧ Q_R.degree < (k : WithBot ℕ) ∧
        HasParity P_R k ∧ HasParity Q_R (k + 1) ∧
        ∀ x ∈ Set.Icc (-1 : ℝ) 1, P_R.eval x ^ 2 + (1 - x ^ 2) * Q_R.eval x ^ 2 ≤ 1 := by
  constructor
  · rintro ⟨P, Q, hP_deg, hQ_deg, hP_par, hQ_par, hid, rfl, rfl⟩
    refine ⟨(rePoly_natDegree_le P).trans hP_deg, lt_of_le_of_lt (rePoly_degree_le Q) hQ_deg,
      hP_par.rePoly, hQ_par.rePoly, fun x hx => ?_⟩
    have hev := congrArg (Polynomial.eval (x : ℂ)) hid
    simp only [eval_add, eval_mul, eval_sub, eval_one, eval_pow, eval_X,
      eval_mul_star_ofReal] at hev
    norm_cast at hev
    have hPx : (rePoly P).eval x ^ 2 ≤ ‖P.eval (x : ℂ)‖ ^ 2 := by
      rw [eval_ofReal_eq_rePoly_add_I_imPoly P x, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, zero_mul, sub_self, add_zero, Complex.add_im, Complex.mul_im, one_mul,
        zero_add]
      linarith [sq_nonneg ((imPoly P).eval x)]
    have hQx : (rePoly Q).eval x ^ 2 ≤ ‖Q.eval (x : ℂ)‖ ^ 2 := by
      rw [eval_ofReal_eq_rePoly_add_I_imPoly Q x, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, zero_mul, sub_self, add_zero, Complex.add_im, Complex.mul_im, one_mul,
        zero_add]
      linarith [sq_nonneg ((imPoly Q).eval x)]
    have hx1 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    nlinarith [mul_le_mul_of_nonneg_left hQx hx1]
  · rintro ⟨hP_deg, hQ_deg, hP_par, hQ_par, hle⟩
    exact exists_complex_qsp_of_real k P_R Q_R hP_deg hQ_deg hP_par hQ_par hle

end Lemma6AndTheorem5

end Cslib.Quantum.QSVT
