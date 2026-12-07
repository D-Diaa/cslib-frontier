/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.RingTheory.Derivation.Wronskian
public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Subadditive
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Topology.Order.IntermediateValue

/-!
# Descartes' rule of signs, univariate SPS root bounds, superadditivity, and Wronskian–Rolle

This module formalizes classical real-root bounds for univariate sum-of-products-of-sparse
polynomials (`SPSUnivariate k m r`, corresponding to $\Sigma^k \Pi^m \Sigma^r$), together with
exact `k = 1` root laws, sign-change superadditivity and Fekete capacity, positive-weight
tropical bounds, and the Koiran–Portier–Tavenas Wronskian–Rolle theorem for bounded distinct sparse
factors.

## Main definitions

* `Polynomial.SPS.SPSUnivariate`: univariate real polynomials represented as sums of `k` products of
  `m` factors, each with monomial support cardinality at most `r`.
* `Polynomial.SPS.posRoots`, `Polynomial.SPS.posRootsCard`, `Polynomial.SPS.realRootsCard`:
  distinct strictly positive and distinct real roots of a polynomial in `ℝ[X]`.
* `Polynomial.SPS.HasPosSignChanges`: strict sign alternations on `(0, ∞)`.
* `Polynomial.SPS.spsMaxPosRoots`, `Polynomial.SPS.spsMaxRealRoots`,
  `Polynomial.SPS.spsMaxPosSignChanges`: worst-case root and sign-change counts over
  `SPSUnivariate k m r`.
* `Polynomial.SPS.spsPerSummandCapacity`: the asymptotic per-summand sign-change capacity
  $\Lambda(m, r) = \lim_{k \to \infty} (S_{\max}^+(k, m, r) + 1) / k$.

## Main results

* `Polynomial.SPS.posRootsCard_le_support_card_sub_one`: Descartes-type support bound
  `|Z_{(0, ∞)}(f)| ≤ f.support.card - 1` for every nonzero `f : ℝ[X]`.
* `Polynomial.SPS.sps_posRootsCard_le`, `Polynomial.SPS.sps_realRoots_le_two_mul_pow`: expanded
  Descartes ceilings `≤ k * r ^ m - 1` and `≤ 2 * k * r ^ m - 1`.
* `Polynomial.SPS.spsMaxRealRoots_eq_two_mul_pos_add_one`: universal reflection-zero identity
  `spsMaxRealRoots k m r = 2 * spsMaxPosRoots k m r + 1`.
* `Polynomial.SPS.spsMaxRealRoots_one`: exact `k = 1` formula
  `spsMaxRealRoots 1 m r = 2 * m * (r - 1) + 1`.
* `Polynomial.SPS.spsMaxPosSignChanges_superadditive`,
  `Polynomial.SPS.spsPerSummandCapacity_tendsto`: superadditivity of `S_max^+` and Fekete capacity
  convergence in `[m * (r - 1) + 1, r ^ m]`.
* `Polynomial.SPS.tropicalWinnerTransitions_le`, `Polynomial.SPS.tropicalSignAlternations_le`:
  positive-weight tropical transition upper bound `≤ k * m * (r - 1) + k - 1` and the sharper
  sign-alternation ceiling `≤ 2 * (k / 2) * (m * (r - 1) + 1)` (strictly smaller for odd
  `k ≥ 1`, `m ≥ 1`, `r ≥ 2`).
* `Polynomial.SPS.posRootsCard_linearComb_le_of_wronskian`: Koiran–Portier–Tavenas Theorem 8
  Wronskian–Rolle positive root bound `≤ k * (1 + ∑ s, Z_+(W_s)) - 1`.
* `Polynomial.SPS.realRoots_le_of_boundedDistinctSparseFactors`: unconditional exponent-free
  real-root bound for sums of `k` power products of `u` distinct `r`-sparse base polynomials
  (polynomial in `r` for every fixed `(k, u)`, independent of the exponents `α`).

## References

* [R. Descartes, *La Géométrie*][Descartes1637] (support-cardinality bound formalized in
  `posRootsCard_le_support_card_sub_one`).
* [M. Fekete, *Über die Verteilung der Wurzeln bei gewissen algebraischen Gleichungen mit
  ganzzahligen Koeffizienten*][Fekete1923] (applied via Mathlib's `Subadditive.tendsto_lim` in
  `spsPerSummandCapacity_tendsto`).
* [P. Koiran, *Shallow Circuits with High-Powered Inputs*][Koiran2011] (univariate SPS model
  formalized in `SPSUnivariate`).
* [P. Koiran, N. Portier, S. Tavenas, *A Wronskian Approach to the Real
  $\tau$-Conjecture*][KoiranPortierTavenas2015] (Theorem 8 and the bounded distinct sparse factor
  bound formalized below).
-/

@[expose] public section

namespace Polynomial.SPS

open Polynomial Finset Filter Topology

/-! ### Support cardinality arithmetic for univariate polynomials -/

section SupportArithmetic

/-- The constant polynomial `1` has support cardinality at most `1`. -/
theorem support_one_card_le {R : Type*} [Semiring R] :
    (1 : R[X]).support.card ≤ 1 := by
  have hsub : (1 : R[X]).support ⊆ {0} := by
    intro n hn
    rw [Polynomial.mem_support_iff, Polynomial.coeff_one] at hn
    split_ifs at hn with h0
    · exact Finset.mem_singleton.2 h0
    · exact (hn rfl).elim
  exact (Finset.card_le_card hsub).trans (by simp)

/-- The support of a sum of two polynomials is bounded by the sum of their support sizes. -/
theorem support_add_card_le {R : Type*} [Semiring R] (p q : R[X]) :
    (p + q).support.card ≤ p.support.card + q.support.card := by
  calc
    (p + q).support.card ≤ (p.support ∪ q.support).card :=
      Finset.card_le_card Polynomial.support_add
    _ ≤ p.support.card + q.support.card := Finset.card_union_le _ _

/-- The support of a finite sum of polynomials is bounded by the sum of their support sizes. -/
theorem support_sum_card_le {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι) (f : ι → R[X]) :
    (∑ i ∈ s, f i).support.card ≤ ∑ i ∈ s, (f i).support.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (support_add_card_le _ _).trans (Nat.add_le_add_left ih _)

/-- The support size of a finite product of polynomials is at most the product of their support
sizes. -/
theorem support_prod_card_le {R : Type*} [CommSemiring R] {ι : Type*} (s : Finset ι)
    (f : ι → R[X]) :
    (∏ i ∈ s, f i).support.card ≤ ∏ i ∈ s, (f i).support.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    exact support_one_card_le
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (Polynomial.card_support_mul_le).trans (Nat.mul_le_mul_left _ ih)

/-- The support size of `p ^ n` is at most `p.support.card ^ n`. -/
theorem support_pow_card_le {R : Type*} [CommSemiring R] (p : R[X]) (n : ℕ) :
    (p ^ n).support.card ≤ p.support.card ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact support_one_card_le
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (Polynomial.card_support_mul_le).trans (Nat.mul_le_mul_right _ ih)

/-- Multiplying by a scalar cannot increase polynomial support cardinality. -/
theorem support_C_mul_card_le {R : Type*} [Semiring R] (c : R) (p : R[X]) :
    (C c * p).support.card ≤ p.support.card := by
  refine Finset.card_le_card fun n hn => ?_
  rw [Polynomial.mem_support_iff, Polynomial.coeff_C_mul] at hn
  exact Polynomial.mem_support_iff.2 (right_ne_zero_of_mul hn)

/-- Multiplying by `X ^ d` preserves polynomial support cardinality. -/
theorem support_X_pow_mul_card_le {R : Type*} [Semiring R] (d : ℕ) (p : R[X]) :
    (X ^ d * p).support.card ≤ p.support.card := by
  have hsub : (X ^ d * p).support ⊆ p.support.image (· + d) := by
    intro n hn
    rw [Polynomial.mem_support_iff, Polynomial.coeff_X_pow_mul'] at hn
    split_ifs at hn with hdn
    · exact Finset.mem_image.2 ⟨n - d, Polynomial.mem_support_iff.2 hn, Nat.sub_add_cancel hdn⟩
    · exact (hn rfl).elim
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Coefficient of `p.comp (C a * X)` at degree `n`. -/
private lemma coeff_comp_C_mul_X {R : Type*} [CommSemiring R] (a : R) (p : R[X]) (n : ℕ) :
    (p.comp (C a * X)).coeff n = p.coeff n * a ^ n := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def]
  change (Polynomial.lcoeff R n) (∑ k ∈ p.support, C (p.coeff k) * (C a * X) ^ k) =
    p.coeff n * a ^ n
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, mul_pow, ← C_pow, ← mul_assoc, ← C_mul,
    Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.1 h, zero_mul]

/-- Substituting `C a * X` into a polynomial cannot increase its support cardinality. -/
theorem support_comp_C_mul_X_card_le {R : Type*} [CommSemiring R] (a : R) (p : R[X]) :
    (p.comp (C a * X)).support.card ≤ p.support.card := by
  refine Finset.card_le_card fun n hn => ?_
  rw [Polynomial.mem_support_iff, coeff_comp_C_mul_X] at hn
  exact Polynomial.mem_support_iff.2 (left_ne_zero_of_mul hn)

/-- Substituting `X ^ 2` into a polynomial cannot increase its support cardinality. -/
theorem support_comp_X_sq_card_le {R : Type*} [CommSemiring R] (p : R[X]) :
    (p.comp (X ^ 2)).support.card ≤ p.support.card := by
  have hsub : (p.comp (X ^ 2)).support ⊆ p.support.image (2 * ·) := by
    intro n hn
    rw [Polynomial.mem_support_iff, Polynomial.comp_eq_sum_left, Polynomial.sum_def] at hn
    change (Polynomial.lcoeff R n) (∑ k ∈ p.support, C (p.coeff k) * (X ^ 2) ^ k) ≠ 0 at hn
    rw [map_sum] at hn
    obtain ⟨k, hk, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    rw [Polynomial.lcoeff_apply, ← pow_mul, Polynomial.coeff_C_mul_X_pow] at hne
    split_ifs at hne with hkn
    · exact Finset.mem_image.2 ⟨k, hk, hkn.symm⟩
    · exact (hne rfl).elim
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Substituting `-X` into a polynomial cannot increase its support cardinality. -/
theorem support_comp_neg_X_card_le {R : Type*} [CommRing R] (p : R[X]) :
    (p.comp (-X)).support.card ≤ p.support.card := by
  have h : (-X : R[X]) = C (-1) * X := by simp
  rw [h]
  exact support_comp_C_mul_X_card_le (-1) p

/-- Differentiating a polynomial cannot increase its support cardinality. -/
theorem support_derivative_card_le {R : Type*} [Semiring R] (p : R[X]) :
    p.derivative.support.card ≤ p.support.card := by
  have hsub : p.derivative.support.image (· + 1) ⊆ p.support := by
    intro n hn
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hn
    rw [Polynomial.mem_support_iff, Polynomial.coeff_derivative] at hk
    exact Polynomial.mem_support_iff.2 (left_ne_zero_of_mul hk)
  calc
    p.derivative.support.card = (p.derivative.support.image (· + 1)).card :=
      (Finset.card_image_of_injective _ Nat.succ_injective).symm
    _ ≤ p.support.card := Finset.card_le_card hsub

end SupportArithmetic

/-! ### Univariate SPS polynomials and root/sign-change counters -/

/-- Univariate real polynomials representable as a sum of `k` products of `m` factors, each with
monomial support cardinality at most `r` ($\Sigma^k \Pi^m \Sigma^r$). -/
def SPSUnivariate (k m r : ℕ) : Set ℝ[X] :=
  {f | ∃ g : Fin k → Fin m → ℝ[X],
    (∀ i j, (g i j).support.card ≤ r) ∧ f = ∑ i, ∏ j, g i j}

/-- The finite set of distinct strictly positive real roots of `f : ℝ[X]`. -/
noncomputable def posRoots (f : ℝ[X]) : Finset ℝ :=
  f.roots.toFinset.filter (0 < ·)

/-- The number of distinct strictly positive real roots of `f : ℝ[X]`. -/
noncomputable def posRootsCard (f : ℝ[X]) : ℕ :=
  (posRoots f).card

/-- The number of distinct real roots of `f : ℝ[X]`. -/
noncomputable def realRootsCard (f : ℝ[X]) : ℕ :=
  f.roots.toFinset.card

/-- `f` exhibits at least `n` strict sign changes on `(0, ∞)`. -/
def HasPosSignChanges (f : ℝ[X]) (n : ℕ) : Prop :=
  ∃ x : Fin (n + 1) → ℝ, StrictMono x ∧ (∀ i, 0 < x i) ∧
    (∀ i, f.eval (x i) ≠ 0) ∧
    (∀ i : Fin n, f.eval (x i.castSucc) * f.eval (x i.succ) < 0)

/-- Worst-case number of distinct strictly positive roots over nonzero `f ∈ SPSUnivariate k m r`. -/
noncomputable def spsMaxPosRoots (k m r : ℕ) : ℕ :=
  sSup {n : ℕ | ∃ f ∈ SPSUnivariate k m r, f ≠ 0 ∧ posRootsCard f = n}

/-- Worst-case number of distinct real roots over nonzero `f ∈ SPSUnivariate k m r`. -/
noncomputable def spsMaxRealRoots (k m r : ℕ) : ℕ :=
  sSup {n : ℕ | ∃ f ∈ SPSUnivariate k m r, f ≠ 0 ∧ realRootsCard f = n}

/-- Worst-case number of strict positive sign changes over nonzero `f ∈ SPSUnivariate k m r`. -/
noncomputable def spsMaxPosSignChanges (k m r : ℕ) : ℕ :=
  sSup {n : ℕ | ∃ f ∈ SPSUnivariate k m r, f ≠ 0 ∧ HasPosSignChanges f n}

section BasicRootLemmas

/-- Membership characterization for `posRoots f`. -/
theorem mem_posRoots {f : ℝ[X]} (hf : f ≠ 0) {x : ℝ} :
    x ∈ posRoots f ↔ 0 < x ∧ f.eval x = 0 := by
  simp only [posRoots, Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hf,
    Polynomial.IsRoot.def, and_comm]

/-- Zero polynomial has no positive roots. -/
@[simp] theorem posRootsCard_zero : posRootsCard 0 = 0 := by
  simp [posRootsCard, posRoots]

/-- Every nonzero constant has no positive roots. -/
theorem posRootsCard_C (c : ℝ) : posRootsCard (C c) = 0 := by
  by_cases hc : c = 0
  · subst hc; simp
  · simp [posRootsCard, posRoots, Polynomial.roots_C]

/-- Closure of `SPSUnivariate` under addition of top fan-ins. -/
theorem spsUnivariate_add {k₁ k₂ m r : ℕ} {f₁ f₂ : ℝ[X]}
    (h₁ : f₁ ∈ SPSUnivariate k₁ m r) (h₂ : f₂ ∈ SPSUnivariate k₂ m r) :
    f₁ + f₂ ∈ SPSUnivariate (k₁ + k₂) m r := by
  rcases h₁ with ⟨g₁, hg₁, rfl⟩
  rcases h₂ with ⟨g₂, hg₂, rfl⟩
  refine ⟨Fin.addCases g₁ g₂, fun i j => ?_, ?_⟩
  · refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simpa using hg₁ a j
    · simpa using hg₂ b j
  · rw [Fin.sum_univ_add]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => by simp

/-- Closure of `SPSUnivariate` under scalar multiplication (for `1 ≤ m`). -/
theorem spsUnivariate_C_mul {k m r : ℕ} (hm : 1 ≤ m) (c : ℝ) {f : ℝ[X]}
    (hf : f ∈ SPSUnivariate k m r) :
    C c * f ∈ SPSUnivariate k m r := by
  rcases hf with ⟨g, hg, rfl⟩
  let j0 : Fin m := ⟨0, hm⟩
  refine ⟨fun i j => if j = j0 then C c * g i j else g i j, fun i j => ?_, ?_⟩
  · by_cases hj : j = j0
    · simp only [hj, ↓reduceIte]
      exact (support_C_mul_card_le c (g i j0)).trans (hg i j0)
    · simp only [hj, ↓reduceIte]
      exact hg i j
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ (fun j => if j = j0 then C c * g i j else g i j)
      (Finset.mem_univ j0),
      ← Finset.mul_prod_erase Finset.univ (fun j => g i j) (Finset.mem_univ j0)]
    simp only [↓reduceIte, mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun j hj => ?_
    have hne : j ≠ j0 := Finset.ne_of_mem_erase hj
    simp only [hne, ↓reduceIte]

/-- Closure of `SPSUnivariate` under multiplying by `X ^ d` (for `1 ≤ m`). -/
theorem spsUnivariate_X_pow_mul {k m r : ℕ} (hm : 1 ≤ m) (d : ℕ) {f : ℝ[X]}
    (hf : f ∈ SPSUnivariate k m r) :
    X ^ d * f ∈ SPSUnivariate k m r := by
  rcases hf with ⟨g, hg, rfl⟩
  let j0 : Fin m := ⟨0, hm⟩
  refine ⟨fun i j => if j = j0 then X ^ d * g i j else g i j, fun i j => ?_, ?_⟩
  · by_cases hj : j = j0
    · simp only [hj, ↓reduceIte]
      exact (support_X_pow_mul_card_le d (g i j0)).trans (hg i j0)
    · simp only [hj, ↓reduceIte]
      exact hg i j
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ (fun j => if j = j0 then X ^ d * g i j else g i j)
      (Finset.mem_univ j0),
      ← Finset.mul_prod_erase Finset.univ (fun j => g i j) (Finset.mem_univ j0)]
    simp only [↓reduceIte, mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun j hj => ?_
    have hne : j ≠ j0 := Finset.ne_of_mem_erase hj
    simp only [hne, ↓reduceIte]

/-- Closure of `SPSUnivariate` under linear rescaling `f(a * X)`. -/
theorem spsUnivariate_comp_C_mul_X {k m r : ℕ} (a : ℝ) {f : ℝ[X]}
    (hf : f ∈ SPSUnivariate k m r) :
    f.comp (C a * X) ∈ SPSUnivariate k m r := by
  rcases hf with ⟨g, hg, rfl⟩
  refine ⟨fun i j => (g i j).comp (C a * X), fun i j =>
    (support_comp_C_mul_X_card_le a (g i j)).trans (hg i j), ?_⟩
  simp [Polynomial.sum_comp, Polynomial.prod_comp]

/-- Closure of `SPSUnivariate` under reflection `f(-X)`. -/
theorem spsUnivariate_comp_neg_X {k m r : ℕ} {f : ℝ[X]} (hf : f ∈ SPSUnivariate k m r) :
    f.comp (-X) ∈ SPSUnivariate k m r := by
  have h : (-X : ℝ[X]) = C (-1) * X := by simp
  rw [h]
  exact spsUnivariate_comp_C_mul_X (-1) hf

/-- Closure of `SPSUnivariate` under `X * f(X ^ 2)` (for `1 ≤ m`). -/
theorem spsUnivariate_X_mul_comp_X_sq {k m r : ℕ} (hm : 1 ≤ m) {f : ℝ[X]}
    (hf : f ∈ SPSUnivariate k m r) :
    X * f.comp (X ^ 2) ∈ SPSUnivariate k m r := by
  rcases hf with ⟨g, hg, rfl⟩
  have hsq : (∑ i, ∏ j, g i j).comp (X ^ 2) ∈ SPSUnivariate k m r := by
    refine ⟨fun i j => (g i j).comp (X ^ 2), fun i j =>
      (support_comp_X_sq_card_le (g i j)).trans (hg i j), ?_⟩
    simp [Polynomial.sum_comp, Polynomial.prod_comp]
  simpa [pow_one] using spsUnivariate_X_pow_mul hm 1 hsq

/-- The constant polynomial `1` belongs to `SPSUnivariate k m r` for `1 ≤ k`, `1 ≤ m`, `1 ≤ r`. -/
theorem one_mem_SPSUnivariate {k m r : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hr : 1 ≤ r) :
    (1 : ℝ[X]) ∈ SPSUnivariate k m r := by
  let i0 : Fin k := ⟨0, hk⟩
  refine ⟨fun i _ => if i = i0 then 1 else 0, fun i _ => ?_, ?_⟩
  · by_cases hi : i = i0
    · simp only [hi, ↓reduceIte]
      exact support_one_card_le.trans hr
    · simp only [hi, ↓reduceIte, Polynomial.support_zero, Finset.card_empty]
      exact Nat.zero_le _
  · rw [Finset.sum_eq_single i0]
    · simp
    · intro i _ hi
      have hne : m ≠ 0 := by omega
      simp [hi, zero_pow hne]
    · intro h; exact (h (Finset.mem_univ i0)).elim

/-- Expanded support size bound for `SPSUnivariate k m r`. -/
theorem spsUnivariate_support_card_le {k m r : ℕ} {f : ℝ[X]} (hf : f ∈ SPSUnivariate k m r) :
    f.support.card ≤ k * r ^ m := by
  rcases hf with ⟨g, hg, rfl⟩
  calc
    (∑ i : Fin k, ∏ j : Fin m, g i j).support.card
        ≤ ∑ i : Fin k, (∏ j : Fin m, g i j).support.card := support_sum_card_le _ _
    _ ≤ ∑ i : Fin k, ∏ j : Fin m, (g i j).support.card :=
      Finset.sum_le_sum fun i _ => support_prod_card_le _ _
    _ ≤ ∑ _i : Fin k, ∏ _j : Fin m, r :=
      Finset.sum_le_sum fun i _ => Finset.prod_le_prod fun j _ => hg i j
    _ = k * r ^ m := by simp

end BasicRootLemmas

/-! ### Descartes' rule of signs (support bound) via Rolle induction -/

section Descartes

/-- Rolle's theorem on strictly positive roots: `posRootsCard p ≤ posRootsCard p.derivative + 1`. -/
theorem posRootsCard_le_derivative (p : ℝ[X]) :
    posRootsCard p ≤ posRootsCard p.derivative + 1 := by
  rcases eq_or_ne p.derivative 0 with hp' | hp'
  · rw [Polynomial.eq_C_of_derivative_eq_zero hp', posRootsCard_C]
    exact Nat.zero_le _
  have hp : p ≠ 0 := ne_of_apply_ne Polynomial.derivative (by rwa [Polynomial.derivative_zero])
  have hle : (posRoots p).card ≤ (posRoots p.derivative \ posRoots p).card + 1 := by
    refine Finset.card_le_sdiff_of_interleaved fun x hx y hy hxy _ => ?_
    rw [mem_posRoots hp] at hx hy
    obtain ⟨z, hzIoo, hzderiv⟩ := exists_deriv_eq_zero hxy p.continuousOn (hx.2.trans hy.2.symm)
    refine ⟨z, ?_, hzIoo⟩
    rw [mem_posRoots hp']
    refine ⟨lt_trans hx.1 hzIoo.1, ?_⟩
    rwa [← p.deriv]
  exact hle.trans (Nat.add_le_add_right (Finset.card_le_card Finset.sdiff_subset) 1)

/-- Shifting a polynomial down by its minimum support exponent factors out `X ^ e` while
preserving support size and positive roots. -/
private lemma factor_min_support {f : ℝ[X]} (hf : f ≠ 0) :
    ∃ (e : ℕ) (q : ℝ[X]),
      f = X ^ e * q ∧ q ≠ 0 ∧ 0 ∈ q.support ∧
      q.support.card = f.support.card ∧ posRoots f = posRoots q := by
  have hne : f.support.Nonempty := Polynomial.support_nonempty.2 hf
  let e : ℕ := f.support.min' hne
  let q : ℝ[X] := ∑ k ∈ f.support, Polynomial.monomial (k - e) (f.coeff k)
  have he_le : ∀ k ∈ f.support, e ≤ k := fun k hk => Finset.min'_le _ _ hk
  have hf_eq : f = X ^ e * q := by
    calc
      f = ∑ k ∈ f.support, Polynomial.monomial k (f.coeff k) := f.as_sum_support
      _ = ∑ k ∈ f.support, X ^ e * Polynomial.monomial (k - e) (f.coeff k) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Polynomial.X_pow_mul_monomial, Nat.sub_add_cancel (he_le k hk)]
      _ = X ^ e * q := by rw [Finset.mul_sum]
  have hq_ne : q ≠ 0 := fun h0 => hf (by rw [hf_eq, h0, mul_zero])
  have hq_coeff : ∀ n, q.coeff n = f.coeff (n + e) := by
    intro n
    have hmul : (X ^ e * q).coeff (e + n) = q.coeff n := by
      rw [Polynomial.coeff_X_pow_mul', ite_eq_left (by omega)]
      simp
    rw [add_comm n e, ← hmul, ← hf_eq]
  have hq_zero : 0 ∈ q.support := by
    rw [Polynomial.mem_support_iff, hq_coeff, zero_add]
    exact Polynomial.mem_support_iff.1 (Finset.min'_mem _ hne)
  have hq_supp : q.support = f.support.image (· - e) := by
    ext n
    simp only [Finset.mem_image]
    constructor
    · intro hn
      rw [Polynomial.mem_support_iff, hq_coeff] at hn
      exact ⟨n + e, Polynomial.mem_support_iff.2 hn, Nat.add_sub_cancel n e⟩
    · rintro ⟨k, hk, rfl⟩
      rw [Polynomial.mem_support_iff, hq_coeff, Nat.sub_add_cancel (he_le k hk)]
      exact Polynomial.mem_support_iff.1 hk
  have hinj : Set.InjOn (· - e) f.support := by
    intro a ha b hb hab
    have hae : e ≤ a := he_le a ha
    have hbe : e ≤ b := he_le b hb
    dsimp only at hab
    omega
  have hq_card : q.support.card = f.support.card := by
    rw [hq_supp, Finset.card_image_of_injOn hinj]
  have hroots : posRoots f = posRoots q := by
    ext x
    rw [mem_posRoots hf, mem_posRoots hq_ne, hf_eq, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X]
    constructor
    · rintro ⟨hx, hmul⟩
      refine ⟨hx, (mul_eq_zero.1 hmul).resolve_left (pow_ne_zero _ hx.ne')⟩
    · rintro ⟨hx, hq0⟩
      exact ⟨hx, by rw [hq0, mul_zero]⟩
  exact ⟨e, q, hf_eq, hq_ne, hq_zero, hq_card, hroots⟩

/-- Descartes' rule of signs (support-cardinality form): every nonzero real polynomial `f` has at
most `f.support.card - 1` distinct strictly positive real roots. -/
theorem posRootsCard_le_support_card_sub_one {f : ℝ[X]} (hf : f ≠ 0) :
    posRootsCard f ≤ f.support.card - 1 := by
  suffices h : ∀ n : ℕ, ∀ f : ℝ[X], f ≠ 0 → f.support.card = n → posRootsCard f ≤ n - 1 from
    h f.support.card f hf rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f hf hcard
    rcases n with _ | n
    · exact ((Polynomial.support_nonempty.2 hf).card_pos.ne' hcard).elim
    · rcases n with _ | n
      · obtain ⟨e, q, _, hq_ne, hq0, hq_card, hroots⟩ := factor_min_support hf
        have hq_supp : q.support = {0} := by
          refine Finset.eq_singleton_iff_unique_mem.2 ⟨hq0, fun k hk => ?_⟩
          have hcard1 : q.support.card = 1 := hq_card.trans hcard
          exact Finset.card_le_one.1 hcard1.le k hk 0 hq0
        have hq_eq : q = C (q.coeff 0) := by
          calc
            q = ∑ k ∈ q.support, Polynomial.monomial k (q.coeff k) := q.as_sum_support
            _ = C (q.coeff 0) := by
              rw [hq_supp, Finset.sum_singleton, Polynomial.monomial_zero_left]
        rw [posRootsCard, hroots, ← posRootsCard, hq_eq, posRootsCard_C]
      · obtain ⟨e, q, _, hq_ne, hq0, hq_card, hroots⟩ := factor_min_support hf
        have hq_card' : q.support.card = n + 2 := hq_card.trans hcard
        have hq'_ne : q.derivative ≠ 0 := by
          have hex : ∃ k ∈ q.support, k ≠ 0 := by
            by_contra hall
            push Not at hall
            have hsub : q.support ⊆ {0} := fun k hk => Finset.mem_singleton.2 (hall k hk)
            have hle : q.support.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
            omega
          obtain ⟨k, hk, hk0⟩ := hex
          intro h0
          have hc : q.derivative.coeff (k - 1) = 0 := by rw [h0, Polynomial.coeff_zero]
          rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)] at hc
          have hknz : (((k - 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
          exact Polynomial.mem_support_iff.1 hk ((mul_eq_zero.1 hc).resolve_right hknz)
        have hq'_card_le : q.derivative.support.card ≤ n + 1 := by
          have hsub : q.derivative.support.image (· + 1) ⊆ q.support.erase 0 := by
            intro m hm
            obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hm
            rw [Finset.mem_erase]
            refine ⟨Nat.succ_ne_zero k, ?_⟩
            rw [Polynomial.mem_support_iff, Polynomial.coeff_derivative] at hk
            exact Polynomial.mem_support_iff.2 (left_ne_zero_of_mul hk)
          calc
            q.derivative.support.card = (q.derivative.support.image (· + 1)).card :=
              (Finset.card_image_of_injective _ Nat.succ_injective).symm
            _ ≤ (q.support.erase 0).card := Finset.card_le_card hsub
            _ = n + 1 := by rw [Finset.card_erase_of_mem hq0, hq_card']; omega
        have hq'_pos : 1 ≤ q.derivative.support.card :=
          (Polynomial.support_nonempty.2 hq'_ne).card_pos
        have hih : posRootsCard q.derivative ≤ q.derivative.support.card - 1 :=
          ih q.derivative.support.card (by omega) q.derivative hq'_ne rfl
        have hrolle : posRootsCard q ≤ posRootsCard q.derivative + 1 :=
          posRootsCard_le_derivative q
        rw [posRootsCard, hroots, ← posRootsCard]
        omega

/-- Composing a nonzero polynomial with `-X` remains nonzero. -/
private lemma comp_neg_X_ne_zero {f : ℝ[X]} (hf : f ≠ 0) : f.comp (-X) ≠ 0 := by
  intro h0
  have hcomp : (f.comp (-X)).comp (-X) = f := by rw [Polynomial.comp_assoc]; simp
  rw [h0, Polynomial.zero_comp] at hcomp
  exact hf hcomp.symm

/-- Counting real roots by splitting into positive, negative (via `f(-X)`), and zero. -/
theorem realRootsCard_le_pos_add_neg_add_one {f : ℝ[X]} (hf : f ≠ 0) :
    realRootsCard f ≤ posRootsCard f + posRootsCard (f.comp (-X)) + 1 := by
  have hfneg : f.comp (-X) ≠ 0 := comp_neg_X_ne_zero hf
  have hsub : f.roots.toFinset ⊆
      posRoots f ∪ (posRoots (f.comp (-X))).image (fun x => -x) ∪ {0} := by
    intro x hx
    have hroot : f.eval x = 0 := (Polynomial.mem_roots hf).1 (Multiset.mem_toFinset.1 hx)
    rcases lt_trichotomy x 0 with hxneg | rfl | hxpos
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      refine Finset.mem_image.2 ⟨-x, ?_, neg_neg x⟩
      rw [mem_posRoots hfneg, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X,
        neg_neg]
      exact ⟨neg_pos.2 hxneg, hroot⟩
    · exact Finset.mem_union_right _ (Finset.mem_singleton_self 0)
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
      exact (mem_posRoots hf).2 ⟨hxpos, hroot⟩
  have himg_le : ((posRoots (f.comp (-X))).image (fun x => -x)).card ≤
      posRootsCard (f.comp (-X)) := Finset.card_image_le
  calc
    realRootsCard f ≤ (posRoots f ∪ (posRoots (f.comp (-X))).image (fun x => -x) ∪ {0}).card :=
      Finset.card_le_card hsub
    _ ≤ (posRoots f ∪ (posRoots (f.comp (-X))).image (fun x => -x)).card + ({0} : Finset ℝ).card :=
      Finset.card_union_le _ _
    _ ≤ (posRoots f).card + ((posRoots (f.comp (-X))).image (fun x => -x)).card + 1 := by
      simpa using Nat.add_le_add_right (Finset.card_union_le _ _) 1
    _ ≤ posRootsCard f + posRootsCard (f.comp (-X)) + 1 := by
      exact Nat.add_le_add_right (Nat.add_le_add_left himg_le _) 1

/-- Expanded Descartes ceiling for positive roots of `f ∈ SPSUnivariate k m r`. -/
theorem sps_posRootsCard_le {k m r : ℕ} {f : ℝ[X]} (hf_mem : f ∈ SPSUnivariate k m r)
    (hf : f ≠ 0) :
    posRootsCard f ≤ k * r ^ m - 1 := by
  exact (posRootsCard_le_support_card_sub_one hf).trans
    (Nat.sub_le_sub_right (spsUnivariate_support_card_le hf_mem) 1)

/-- Expanded Descartes ceiling for distinct real roots of `f ∈ SPSUnivariate k m r`. -/
theorem sps_realRoots_le_two_mul_pow {k m r : ℕ} {f : ℝ[X]} (hf_mem : f ∈ SPSUnivariate k m r)
    (hf : f ≠ 0) :
    realRootsCard f ≤ 2 * k * r ^ m - 1 := by
  have hfneg : f.comp (-X) ≠ 0 := comp_neg_X_ne_zero hf
  have hpos1 := sps_posRootsCard_le hf_mem hf
  have hpos2 := sps_posRootsCard_le (spsUnivariate_comp_neg_X hf_mem) hfneg
  have hkrm : 1 ≤ k * r ^ m :=
    Nat.le_trans (Polynomial.support_nonempty.2 hf).card_pos (spsUnivariate_support_card_le hf_mem)
  have htot := realRootsCard_le_pos_add_neg_add_one hf
  have hmul : 2 * k * r ^ m = 2 * (k * r ^ m) := by ring
  omega

end Descartes

/-! ### Universal reflection-zero identity (`R_max = 2 R_max^+ + 1`) and exact `k = 1` law -/

section ExactKOneAndReflection

/-- Strict positive sign changes imply at least as many distinct strictly positive roots via IVT. -/
theorem le_posRootsCard_of_hasPosSignChanges {f : ℝ[X]} {n : ℕ} (h : HasPosSignChanges f n) :
    n ≤ posRootsCard f := by
  rcases h with ⟨x, hxmono, hxpos, hxne, hxsign⟩
  have hf : f ≠ 0 := by
    intro h0
    exact hxne 0 (by simp [h0])
  have hex : ∀ i : Fin n, ∃ r ∈ Set.Ioo (x i.castSucc) (x i.succ), f.eval r = 0 := by
    intro i
    have hlt : x i.castSucc < x i.succ := hxmono i.castSucc_lt_succ
    have hcont : ContinuousOn (fun t => f.eval t) (Set.Icc (x i.castSucc) (x i.succ)) :=
      f.continuous.continuousOn
    rcases lt_or_gt_of_ne (hxne i.castSucc) with h1 | h1
    · have h2 : 0 < f.eval (x i.succ) := by
        have := hxsign i
        nlinarith
      exact intermediate_value_Ioo hlt.le hcont ⟨h1, h2⟩
    · have h2 : f.eval (x i.succ) < 0 := by
        have := hxsign i
        nlinarith
      exact intermediate_value_Ioo' hlt.le hcont ⟨h2, h1⟩
  choose r hrIoo hreval using hex
  have hr_inj : Function.Injective r := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : x i.succ ≤ x j.castSucc := hxmono.monotone (by
        change i.val + 1 ≤ j.val
        exact Nat.succ_le_of_lt hlt)
      linarith [(hrIoo i).2, (hrIoo j).1]
    · have hle : x j.succ ≤ x i.castSucc := hxmono.monotone (by
        change j.val + 1 ≤ i.val
        exact Nat.succ_le_of_lt hgt)
      linarith [(hrIoo j).2, (hrIoo i).1]
  have hr_mem : ∀ i : Fin n, r i ∈ posRoots f := fun i =>
    (mem_posRoots hf).2 ⟨lt_trans (hxpos i.castSucc) (hrIoo i).1, hreval i⟩
  calc
    n = (Finset.univ : Finset (Fin n)).card := by simp
    _ = ((Finset.univ : Finset (Fin n)).image r).card :=
      (Finset.card_image_of_injective _ hr_inj).symm
    _ ≤ (posRoots f).card := Finset.card_le_card fun y hy => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hy
      exact hr_mem i

/-- Every nonzero polynomial has `0` positive sign changes (base witness). -/
theorem hasPosSignChanges_zero {f : ℝ[X]} (hf : f ≠ 0) : HasPosSignChanges f 0 := by
  let S : Finset ℝ := insert 0 f.roots.toFinset
  let M : ℝ := S.max' (Finset.insert_nonempty 0 _)
  have hM0 : 0 ≤ M := Finset.le_max' S 0 (Finset.mem_insert_self 0 _)
  have hxne : f.eval (M + 1) ≠ 0 := by
    intro h0
    have hmem : M + 1 ∈ S := Finset.mem_insert_of_mem
      (Multiset.mem_toFinset.2 ((Polynomial.mem_roots hf).2 h0))
    have hle : M + 1 ≤ M := Finset.le_max' S (M + 1) hmem
    linarith
  refine ⟨fun _ => M + 1, ?_, fun _ => by linarith, fun _ => hxne, fun i => Fin.elim0 i⟩
  intro a b hab
  omega

/-- `spsMaxPosRoots k m r` is bounded above by `k * r ^ m - 1` and attained when `k, m, r ≥ 1`. -/
theorem exists_spsMaxPosRoots_witness {k m r : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hr : 1 ≤ r) :
    ∃ f ∈ SPSUnivariate k m r, f ≠ 0 ∧ posRootsCard f = spsMaxPosRoots k m r := by
  have hne : ({n : ℕ | ∃ f ∈ SPSUnivariate k m r, f ≠ 0 ∧ posRootsCard f = n}).Nonempty :=
    ⟨0, 1, one_mem_SPSUnivariate hk hm hr, one_ne_zero, by
      simpa using posRootsCard_C 1⟩
  have hbdd : BddAbove {n : ℕ | ∃ f ∈ SPSUnivariate k m r, f ≠ 0 ∧ posRootsCard f = n} :=
    ⟨k * r ^ m - 1, by
      rintro n ⟨f, hf_mem, hf_ne, rfl⟩
      exact sps_posRootsCard_le hf_mem hf_ne⟩
  exact Nat.sSup_mem hne hbdd

/-- Upper bound for `posRootsCard` of any nonzero `f ∈ SPSUnivariate k m r`. -/
theorem posRootsCard_le_spsMaxPosRoots {k m r : ℕ} {f : ℝ[X]} (hf_mem : f ∈ SPSUnivariate k m r)
    (hf : f ≠ 0) :
    posRootsCard f ≤ spsMaxPosRoots k m r := by
  refine le_csSup ⟨k * r ^ m - 1, ?_⟩ ⟨f, hf_mem, hf, rfl⟩
  rintro n ⟨g, hg_mem, hg_ne, rfl⟩
  exact sps_posRootsCard_le hg_mem hg_ne

/-- Upper bound for `realRootsCard` of any nonzero `f ∈ SPSUnivariate k m r`. -/
theorem realRootsCard_le_spsMaxRealRoots {k m r : ℕ} {f : ℝ[X]} (hf_mem : f ∈ SPSUnivariate k m r)
    (hf : f ≠ 0) :
    realRootsCard f ≤ spsMaxRealRoots k m r := by
  refine le_csSup ⟨2 * k * r ^ m - 1, ?_⟩ ⟨f, hf_mem, hf, rfl⟩
  rintro n ⟨g, hg_mem, hg_ne, rfl⟩
  exact sps_realRoots_le_two_mul_pow hg_mem hg_ne

/-- `spsMaxPosRoots k m r ≤ k * r ^ m - 1`. -/
theorem spsMaxPosRoots_le {k m r : ℕ} : spsMaxPosRoots k m r ≤ k * r ^ m - 1 := by
  by_cases hne : ({n : ℕ | ∃ f ∈ SPSUnivariate k m r, f ≠ 0 ∧ posRootsCard f = n}).Nonempty
  · refine csSup_le hne ?_
    rintro n ⟨f, hf_mem, hf_ne, rfl⟩
    exact sps_posRootsCard_le hf_mem hf_ne
  · rw [spsMaxPosRoots, Set.not_nonempty_iff_eq_empty.1 hne, sSup_empty]
    exact Nat.zero_le _

/-- `spsMaxPosSignChanges k m r ≤ spsMaxPosRoots k m r`. -/
theorem spsMaxPosSignChanges_le_spsMaxPosRoots {k m r : ℕ} :
    spsMaxPosSignChanges k m r ≤ spsMaxPosRoots k m r := by
  by_cases hne : ({n : ℕ | ∃ f ∈ SPSUnivariate k m r, f ≠ 0 ∧ HasPosSignChanges f n}).Nonempty
  · refine csSup_le hne ?_
    rintro n ⟨f, hf_mem, hf_ne, hsc⟩
    exact (le_posRootsCard_of_hasPosSignChanges hsc).trans
      (posRootsCard_le_spsMaxPosRoots hf_mem hf_ne)
  · rw [spsMaxPosSignChanges, Set.not_nonempty_iff_eq_empty.1 hne, sSup_empty]
    exact Nat.zero_le _

/-- `spsMaxPosSignChanges k m r` is attained when `1 ≤ k`, `1 ≤ m`, `1 ≤ r`. -/
theorem exists_spsMaxPosSignChanges_witness {k m r : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hr : 1 ≤ r) :
    ∃ f ∈ SPSUnivariate k m r, f ≠ 0 ∧ HasPosSignChanges f (spsMaxPosSignChanges k m r) := by
  have hne : ({n : ℕ | ∃ f ∈ SPSUnivariate k m r, f ≠ 0 ∧ HasPosSignChanges f n}).Nonempty :=
    ⟨0, 1, one_mem_SPSUnivariate hk hm hr, one_ne_zero, hasPosSignChanges_zero one_ne_zero⟩
  have hbdd : BddAbove {n : ℕ | ∃ f ∈ SPSUnivariate k m r, f ≠ 0 ∧ HasPosSignChanges f n} :=
    ⟨k * r ^ m - 1, by
      rintro n ⟨f, hf_mem, hf_ne, hsc⟩
      exact (le_posRootsCard_of_hasPosSignChanges hsc).trans (sps_posRootsCard_le hf_mem hf_ne)⟩
  exact Nat.sSup_mem hne hbdd

/-- Lower bound for `spsMaxPosSignChanges k m r` from a sign-change witness. -/
theorem le_spsMaxPosSignChanges {k m r n : ℕ} {f : ℝ[X]} (hf_mem : f ∈ SPSUnivariate k m r)
    (hf : f ≠ 0) (hsc : HasPosSignChanges f n) :
    n ≤ spsMaxPosSignChanges k m r := by
  refine le_csSup ⟨k * r ^ m - 1, ?_⟩ ⟨f, hf_mem, hf, hsc⟩
  rintro t ⟨g, hg_mem, hg_ne, hgt⟩
  exact (le_posRootsCard_of_hasPosSignChanges hgt).trans (sps_posRootsCard_le hg_mem hg_ne)

/-- For any nonzero `f : ℝ[X]`, the oddification `X * f.comp (X ^ 2)` has at least
`2 * posRootsCard f + 1` distinct real roots (`±√y` for each positive root `y` of `f`, plus `0`). -/
theorem two_mul_posRootsCard_add_one_le_realRootsCard_mul_comp_sq {f : ℝ[X]} (hf : f ≠ 0) :
    2 * posRootsCard f + 1 ≤ realRootsCard (X * f.comp (X ^ 2)) := by
  let g : ℝ[X] := X * f.comp (X ^ 2)
  have hg_ne : g ≠ 0 := by
    refine mul_ne_zero Polynomial.X_ne_zero ?_
    intro h0
    rcases Polynomial.comp_eq_zero_iff.1 h0 with rfl | ⟨_, h2⟩
    · exact hf rfl
    · have hdeg : (X ^ 2 : ℝ[X]).natDegree = 2 := by simp
      have hdeg0 : (X ^ 2 : ℝ[X]).natDegree = 0 := by
        rw [h2, Polynomial.natDegree_C]
      omega
  let posImg : Finset ℝ := (posRoots f).image Real.sqrt
  let negImg : Finset ℝ := (posRoots f).image (fun y => -Real.sqrt y)
  have hsub : posImg ∪ negImg ∪ {0} ⊆ g.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hg_ne, Polynomial.IsRoot.def]
    rcases Finset.mem_union.1 hx with hx12 | hx0
    · rcases Finset.mem_union.1 hx12 with hxpos | hxneg
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hxpos
        obtain ⟨hypos, hy0⟩ := (mem_posRoots hf).1 hy
        simp only [g, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
          Polynomial.eval_pow, Real.sq_sqrt hypos.le, hy0, mul_zero]
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hxneg
        obtain ⟨hypos, hy0⟩ := (mem_posRoots hf).1 hy
        simp only [g, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
          Polynomial.eval_pow, neg_sq, Real.sq_sqrt hypos.le, hy0, mul_zero]
    · rw [Finset.mem_singleton.1 hx0]
      simp [g]
  have hpos_gt : ∀ x ∈ posImg, 0 < x := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact Real.sqrt_pos.2 ((mem_posRoots hf).1 hy).1
  have hneg_lt : ∀ x ∈ negImg, x < 0 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact neg_lt_zero.2 (Real.sqrt_pos.2 ((mem_posRoots hf).1 hy).1)
  have hdisj12 : Disjoint posImg negImg :=
    Finset.disjoint_left.2 fun x hx1 hx2 => absurd (hpos_gt x hx1) (not_lt.2 (hneg_lt x hx2).le)
  have hdisj0 : Disjoint (posImg ∪ negImg) {0} := by
    refine Finset.disjoint_right.2 fun x hx0 hmem => ?_
    rw [Finset.mem_singleton.1 hx0] at hmem
    rcases Finset.mem_union.1 hmem with h1 | h2
    · exact (hpos_gt 0 h1).false
    · exact (hneg_lt 0 h2).false
  have hinj_pos : Set.InjOn Real.sqrt (posRoots f) := by
    intro a ha b hb hab
    have ha' := ((mem_posRoots hf).1 ha).1.le
    have hb' := ((mem_posRoots hf).1 hb).1.le
    have hsq := congrArg (· ^ 2) hab
    simpa [Real.sq_sqrt ha', Real.sq_sqrt hb'] using hsq
  have hinj_neg : Set.InjOn (fun y => -Real.sqrt y) (posRoots f) :=
    fun a ha b hb hab => hinj_pos ha hb (neg_injective hab)
  calc
    2 * posRootsCard f + 1 = posImg.card + negImg.card + ({0} : Finset ℝ).card := by
      rw [Finset.card_image_of_injOn hinj_pos, Finset.card_image_of_injOn hinj_neg,
        Finset.card_singleton, ← posRootsCard]
      ring
    _ = (posImg ∪ negImg ∪ {0}).card := by
      rw [Finset.card_union_of_disjoint hdisj0, Finset.card_union_of_disjoint hdisj12]
    _ ≤ realRootsCard g := Finset.card_le_card hsub

/-- Universal reflection-zero identity (elementary):
`spsMaxRealRoots k m r = 2 * spsMaxPosRoots k m r + 1` for all `k, m, r ≥ 1`. -/
theorem spsMaxRealRoots_eq_two_mul_pos_add_one {k m r : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hr : 1 ≤ r) :
    spsMaxRealRoots k m r = 2 * spsMaxPosRoots k m r + 1 := by
  apply le_antisymm
  · have hne : ({n : ℕ | ∃ f ∈ SPSUnivariate k m r, f ≠ 0 ∧ realRootsCard f = n}).Nonempty :=
      ⟨0, 1, one_mem_SPSUnivariate hk hm hr, one_ne_zero, by simp [realRootsCard]⟩
    refine csSup_le hne ?_
    rintro n ⟨f, hf_mem, hf_ne, rfl⟩
    have hfneg : f.comp (-X) ≠ 0 := comp_neg_X_ne_zero hf_ne
    have h1 := posRootsCard_le_spsMaxPosRoots hf_mem hf_ne
    have h2 := posRootsCard_le_spsMaxPosRoots (spsUnivariate_comp_neg_X hf_mem) hfneg
    have htot := realRootsCard_le_pos_add_neg_add_one hf_ne
    omega
  · obtain ⟨f, hf_mem, hf_ne, hf_card⟩ := exists_spsMaxPosRoots_witness hk hm hr
    let g : ℝ[X] := X * f.comp (X ^ 2)
    have hg_mem : g ∈ SPSUnivariate k m r := spsUnivariate_X_mul_comp_X_sq hm hf_mem
    have hcard_le : 2 * spsMaxPosRoots k m r + 1 ≤ realRootsCard g := by
      rw [← hf_card]
      exact two_mul_posRootsCard_add_one_le_realRootsCard_mul_comp_sq hf_ne
    have hg_ne : g ≠ 0 := by
      intro h0
      simp [g, h0, realRootsCard] at hcard_le
    exact hcard_le.trans (realRootsCard_le_spsMaxRealRoots hg_mem hg_ne)

/-- Exact `k = 1` positive sign-change lower witness: `∏_{j, s} (X - (j*(r-1) + s + 1))`. -/
theorem exists_sps_one_signChanges_witness {m r : ℕ} (hr : 1 ≤ r) :
    ∃ f ∈ SPSUnivariate 1 m r, f ≠ 0 ∧ HasPosSignChanges f (m * (r - 1)) := by
  let g : Fin m → ℝ[X] := fun j =>
    ∏ s : Fin (r - 1), (X - C (((j.val * (r - 1) + s.val + 1 : ℕ) : ℝ)))
  let f : ℝ[X] := ∏ j : Fin m, g j
  have hg_supp : ∀ j : Fin m, (g j).support.card ≤ r := by
    intro j
    have hdeg : (g j).natDegree ≤ r - 1 := by
      calc
        (g j).natDegree ≤ ∑ s : Fin (r - 1),
            (X - C (((j.val * (r - 1) + s.val + 1 : ℕ) : ℝ))).natDegree :=
          Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ _s : Fin (r - 1), 1 := by
          refine Finset.sum_le_sum fun s _ => ?_
          rw [Polynomial.natDegree_X_sub_C]
        _ = r - 1 := by simp
    have hsub : (g j).support ⊆ Finset.range r := by
      intro n hn
      rw [Finset.mem_range]
      have hle : n ≤ (g j).natDegree := Polynomial.le_natDegree_of_mem_supp n hn
      omega
    exact (Finset.card_le_card hsub).trans (by simp)
  have hf_mem : f ∈ SPSUnivariate 1 m r :=
    ⟨fun _ => g, fun _ j => hg_supp j, by simp [f]⟩
  have hf_monic : f.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ =>
      Polynomial.monic_prod_of_monic _ _ fun s _ => Polynomial.monic_X_sub_C _
  have hf_ne : f ≠ 0 := hf_monic.ne_zero
  have hf_eval : ∀ x : ℝ,
      f.eval x = ∏ t : Fin (m * (r - 1)), (x - ((t.val + 1 : ℕ) : ℝ)) := by
    intro x
    simp only [f, g, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    let e : Fin m × Fin (r - 1) ≃ Fin (m * (r - 1)) := finProdFinEquiv
    rw [← Fintype.prod_prod_type']
    exact Fintype.prod_equiv e _ _ fun ⟨j, s⟩ => by
      simp only [e, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
      congr 2
      ring
  let N : ℕ := m * (r - 1)
  let x : Fin (N + 1) → ℝ := fun q => (q.val : ℝ) + (1 / 2 : ℝ)
  have hx_mono : StrictMono x := by
    intro a b hab
    change (a.val : ℝ) + 1 / 2 < (b.val : ℝ) + 1 / 2
    have : (a.val : ℝ) < (b.val : ℝ) := Nat.cast_lt.2 hab
    linarith
  have hx_pos : ∀ q, 0 < x q := fun q => by
    dsimp [x]
    positivity
  have hx_ne : ∀ q, f.eval (x q) ≠ 0 := by
    intro q
    rw [hf_eval, Finset.prod_ne_zero_iff]
    intro t _
    dsimp [x]
    have hne : (q.val : ℝ) + 1 / 2 ≠ ((t.val + 1 : ℕ) : ℝ) := by
      intro heq
      have hcast : ((2 * q.val + 1 : ℕ) : ℝ) = ((2 * (t.val + 1) : ℕ) : ℝ) := by
        push_cast at heq ⊢
        linarith
      have h2 : 2 * q.val + 1 = 2 * (t.val + 1) := by exact_mod_cast hcast
      omega
    exact sub_ne_zero.2 hne
  have hx_sign : ∀ q : Fin N, f.eval (x q.castSucc) * f.eval (x q.succ) < 0 := by
    intro q
    rw [hf_eval, hf_eval, ← Finset.prod_mul_distrib]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q)]
    have hq_neg :
        (x q.castSucc - ((q.val + 1 : ℕ) : ℝ)) * (x q.succ - ((q.val + 1 : ℕ) : ℝ)) < 0 := by
      dsimp [x]
      push_cast
      norm_num
    have hrest_pos : 0 < ∏ t ∈ Finset.univ.erase q,
        ((x q.castSucc - ((t.val + 1 : ℕ) : ℝ)) * (x q.succ - ((t.val + 1 : ℕ) : ℝ))) := by
      refine Finset.prod_pos fun t ht => ?_
      have hne : t ≠ q := Finset.ne_of_mem_erase ht
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hle : (t.val + 1 : ℝ) ≤ (q.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        dsimp [x]
        push_cast
        have h1 : 0 < (q.val : ℝ) + 1 / 2 - ((t.val : ℝ) + 1) := by linarith
        have h2 : 0 < (q.val : ℝ) + 1 + 1 / 2 - ((t.val : ℝ) + 1) := by linarith
        exact mul_pos h1 h2
      · have hle : (q.val + 1 : ℝ) ≤ (t.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        dsimp [x]
        push_cast
        have h1 : (q.val : ℝ) + 1 / 2 - ((t.val : ℝ) + 1) < 0 := by linarith
        have h2 : (q.val : ℝ) + 1 + 1 / 2 - ((t.val : ℝ) + 1) < 0 := by linarith
        exact mul_pos_of_neg_of_neg h1 h2
    exact mul_neg_of_neg_of_pos hq_neg hrest_pos
  exact ⟨f, hf_mem, hf_ne, x, hx_mono, hx_pos, hx_ne, hx_sign⟩

/-- Exact `k = 1` positive root maximum: `spsMaxPosRoots 1 m r = m * (r - 1)`. -/
theorem spsMaxPosRoots_one {m r : ℕ} (hr : 1 ≤ r) :
    spsMaxPosRoots 1 m r = m * (r - 1) := by
  apply le_antisymm
  · by_cases hne : ({n : ℕ | ∃ f ∈ SPSUnivariate 1 m r, f ≠ 0 ∧ posRootsCard f = n}).Nonempty
    · refine csSup_le hne ?_
      rintro n ⟨f, ⟨g, hg, rfl⟩, hf_ne, rfl⟩
      simp only [Fin.sum_univ_one] at hf_ne ⊢
      have hgj_ne : ∀ j : Fin m, g 0 j ≠ 0 := fun j h0 =>
        hf_ne (Finset.prod_eq_zero (Finset.mem_univ j) h0)
      have hsub : posRoots (∏ j : Fin m, g 0 j) ⊆
          Finset.univ.biUnion (fun j => posRoots (g 0 j)) := by
        intro x hx
        obtain ⟨hxpos, hxeval⟩ := (mem_posRoots hf_ne).1 hx
        rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hxeval
        obtain ⟨j, _, hj0⟩ := hxeval
        exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j,
          (mem_posRoots (hgj_ne j)).2 ⟨hxpos, hj0⟩⟩
      calc
        posRootsCard (∏ j : Fin m, g 0 j)
            ≤ (Finset.univ.biUnion (fun j : Fin m => posRoots (g 0 j))).card :=
          Finset.card_le_card hsub
        _ ≤ ∑ j : Fin m, posRootsCard (g 0 j) := Finset.card_biUnion_le
        _ ≤ ∑ j : Fin m, ((g 0 j).support.card - 1) :=
          Finset.sum_le_sum fun j _ => posRootsCard_le_support_card_sub_one (hgj_ne j)
        _ ≤ ∑ _j : Fin m, (r - 1) :=
          Finset.sum_le_sum fun j _ => Nat.sub_le_sub_right (hg 0 j) 1
        _ = m * (r - 1) := by simp
    · rw [spsMaxPosRoots, Set.not_nonempty_iff_eq_empty.1 hne, sSup_empty]
      exact Nat.zero_le _
  · obtain ⟨f, hf_mem, hf_ne, hsc⟩ := exists_sps_one_signChanges_witness (m := m) hr
    exact (le_posRootsCard_of_hasPosSignChanges hsc).trans
      (posRootsCard_le_spsMaxPosRoots hf_mem hf_ne)

/-- Exact `k = 1` positive sign-change maximum: `spsMaxPosSignChanges 1 m r = m * (r - 1)`. -/
theorem spsMaxPosSignChanges_one {m r : ℕ} (hr : 1 ≤ r) :
    spsMaxPosSignChanges 1 m r = m * (r - 1) := by
  apply le_antisymm
  · exact spsMaxPosSignChanges_le_spsMaxPosRoots.trans (spsMaxPosRoots_one hr).le
  · obtain ⟨f, hf_mem, hf_ne, hsc⟩ := exists_sps_one_signChanges_witness (m := m) hr
    exact le_spsMaxPosSignChanges hf_mem hf_ne hsc

/-- Exact `k = 1` real root maximum (elementary):
`spsMaxRealRoots 1 m r = 2 * m * (r - 1) + 1`. -/
theorem spsMaxRealRoots_one {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    spsMaxRealRoots 1 m r = 2 * m * (r - 1) + 1 := by
  rw [spsMaxRealRoots_eq_two_mul_pos_add_one le_rfl hm hr, spsMaxPosRoots_one hr, mul_assoc]

end ExactKOneAndReflection

/-! ### `S_max^+` Superadditivity and Fekete Per-Summand Capacity -/

section SuperadditivityAndFekete

/-- If `|b| < |a|`, then `a + b` is nonzero and has the same sign as `a`. -/
private lemma mul_pos_of_abs_lt_abs {a b : ℝ} (h : |b| < |a|) : 0 < (a + b) * a := by
  rcases lt_or_gt_of_ne (abs_pos.1 (lt_of_le_of_lt (abs_nonneg b) h)) with ha | ha
  · have hb : b < -a := (abs_lt.1 (by rwa [abs_of_neg ha] at h)).2
    have hsum : a + b < 0 := by linarith
    exact mul_pos_of_neg_of_neg hsum ha
  · have hb : -a < b := (abs_lt.1 (by rwa [abs_of_pos ha] at h)).1
    have hsum : 0 < a + b := by linarith
    exact mul_pos hsum ha

/-- Bounding `|p.eval t|` on `[0, 1]` by the `ℓ₁` coefficient sum. -/
private lemma abs_eval_le_coeffNorm_of_le_one (p : ℝ[X]) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |p.eval t| ≤ ∑ e ∈ p.support, |p.coeff e| := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  calc
    |∑ e ∈ p.support, p.coeff e * t ^ e| ≤ ∑ e ∈ p.support, |p.coeff e * t ^ e| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ e ∈ p.support, |p.coeff e| * t ^ e := by
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [abs_mul, abs_of_nonneg (pow_nonneg ht0 e)]
    _ ≤ ∑ e ∈ p.support, |p.coeff e| * 1 := by
      refine Finset.sum_le_sum fun e _ => ?_
      gcongr
      exact pow_le_one₀ ht0 ht1
    _ = ∑ e ∈ p.support, |p.coeff e| := by simp

/-- Bounding `|p.eval u|` for `1 ≤ u` by `(∑ |coeff|) * u ^ p.natDegree`. -/
private lemma abs_eval_le_coeffNorm_mul_pow (p : ℝ[X]) {u : ℝ} (hu : 1 ≤ u) :
    |p.eval u| ≤ (∑ e ∈ p.support, |p.coeff e|) * u ^ p.natDegree := by
  have hu0 : 0 ≤ u := by linarith
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
  calc
    |∑ e ∈ p.support, p.coeff e * u ^ e| ≤ ∑ e ∈ p.support, |p.coeff e * u ^ e| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ e ∈ p.support, |p.coeff e| * u ^ e := by
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [abs_mul, abs_of_nonneg (pow_nonneg hu0 e)]
    _ ≤ ∑ e ∈ p.support, |p.coeff e| * u ^ p.natDegree := by
      refine Finset.sum_le_sum fun e he => ?_
      gcongr
      exact Polynomial.le_natDegree_of_mem_supp e he

/-- Combining two sign-alternating sequences on disjoint positive scales into `N₁ + N₂ + 1`
sign changes whenever `H` preserves the signs of `σ * F₁` on `lam * x` and of `G₂` on `z`. -/
private lemma hasPosSignChanges_glue {N₁ N₂ : ℕ} {H F₁ G₂ : ℝ[X]}
    {x : Fin (N₁ + 1) → ℝ} {z : Fin (N₂ + 1) → ℝ} {lam σ : ℝ}
    (hlam_pos : 0 < lam) (hlam_lt_one : lam < 1) (hσ_sq : σ * σ = 1)
    (hx_mono : StrictMono x) (hx_pos : ∀ q, 0 < x q) (hx_le_one : ∀ q, x q ≤ 1)
    (hx_sign : ∀ q : Fin N₁, F₁.eval (x q.castSucc) * F₁.eval (x q.succ) < 0)
    (hz_mono : StrictMono z) (hz_ge_two : ∀ q, 2 ≤ z q)
    (hz_sign : ∀ q : Fin N₂, G₂.eval (z q.castSucc) * G₂.eval (z q.succ) < 0)
    (hσ_cross : (σ * F₁.eval (x (Fin.last N₁))) * G₂.eval (z 0) < 0)
    (hleft : ∀ q : Fin (N₁ + 1), 0 < H.eval (lam * x q) * (σ * F₁.eval (x q)))
    (hright : ∀ q : Fin (N₂ + 1), 0 < H.eval (z q) * G₂.eval (z q)) :
    HasPosSignChanges H (N₁ + N₂ + 1) := by
  let w : Fin ((N₁ + N₂ + 1) + 1) → ℝ := fun i =>
    if h : i.val < N₁ + 1 then lam * x ⟨i.val, h⟩ else z ⟨i.val - (N₁ + 1), by omega⟩
  have hw_mono : StrictMono w := by
    intro a b hab
    dsimp [w]
    split_ifs with ha hb hb
    · exact mul_lt_mul_of_pos_left (hx_mono (Fin.mk_lt_mk.2 hab)) hlam_pos
    · have h1 : lam * x ⟨a.val, ha⟩ ≤ lam := by
        simpa using mul_le_mul_of_nonneg_left (hx_le_one ⟨a.val, ha⟩) hlam_pos.le
      have h2 : 2 ≤ z ⟨b.val - (N₁ + 1), by omega⟩ := hz_ge_two _
      linarith
    · omega
    · exact hz_mono (Fin.mk_lt_mk.2 (by omega))
  have hw_pos : ∀ i, 0 < w i := by
    intro i
    dsimp [w]
    split_ifs with h
    · exact mul_pos hlam_pos (hx_pos _)
    · linarith [hz_ge_two ⟨i.val - (N₁ + 1), by omega⟩]
  have hw_ne : ∀ i, H.eval (w i) ≠ 0 := by
    intro i
    dsimp [w]
    split_ifs with h
    · exact left_ne_zero_of_mul (hleft ⟨i.val, h⟩).ne'
    · exact left_ne_zero_of_mul (hright ⟨i.val - (N₁ + 1), by omega⟩).ne'
  have hmul_neg_of_same : ∀ {u v a b : ℝ},
      0 < u * a → 0 < v * b → a * b < 0 → u * v < 0 := by
    intro u v a b hua hvb hab
    have hprod : (u * v) * (a * b) = (u * a) * (v * b) := by ring
    have hpos : 0 < (u * v) * (a * b) := hprod.symm ▸ mul_pos hua hvb
    nlinarith
  have hw_sign : ∀ i : Fin (N₁ + N₂ + 1), H.eval (w i.castSucc) * H.eval (w i.succ) < 0 := by
    intro i
    dsimp [w]
    split_ifs with h1 h2 h2
    · have hq : i.val < N₁ := by omega
      have h1' : (⟨i.val, h1⟩ : Fin (N₁ + 1)) = (⟨i.val, hq⟩ : Fin N₁).castSucc := rfl
      have h2' : (⟨i.val + 1, h2⟩ : Fin (N₁ + 1)) = (⟨i.val, hq⟩ : Fin N₁).succ := rfl
      refine hmul_neg_of_same (hleft ⟨i.val, h1⟩) (hleft ⟨i.val + 1, h2⟩) ?_
      rw [h1', h2']
      have hbase := hx_sign ⟨i.val, hq⟩
      have heq : σ * F₁.eval (x (⟨i.val, hq⟩ : Fin N₁).castSucc) *
          (σ * F₁.eval (x (⟨i.val, hq⟩ : Fin N₁).succ)) =
          (σ * σ) * (F₁.eval (x (⟨i.val, hq⟩ : Fin N₁).castSucc) *
          F₁.eval (x (⟨i.val, hq⟩ : Fin N₁).succ)) := by ring
      rw [heq, hσ_sq, one_mul]
      exact hbase
    · have hi : i.val = N₁ := by omega
      have h1' : (⟨i.val, h1⟩ : Fin (N₁ + 1)) = Fin.last N₁ := Fin.ext hi
      have h2' : (⟨i.succ.val - (N₁ + 1), by
          rw [Fin.val_succ]; omega⟩ : Fin (N₂ + 1)) = 0 := by
        apply Fin.ext
        change i.succ.val - (N₁ + 1) = 0
        rw [Fin.val_succ]
        omega
      refine hmul_neg_of_same (hleft ⟨i.val, h1⟩)
        (hright ⟨i.succ.val - (N₁ + 1), by rw [Fin.val_succ]; omega⟩) ?_
      rw [h1', h2']
      exact hσ_cross
    · omega
    · have hq : i.val - (N₁ + 1) < N₂ := by omega
      have h1' : (⟨i.castSucc.val - (N₁ + 1), by
          rw [Fin.val_castSucc]; omega⟩ : Fin (N₂ + 1)) =
          (⟨i.val - (N₁ + 1), hq⟩ : Fin N₂).castSucc := rfl
      have h2' : (⟨i.succ.val - (N₁ + 1), by
          rw [Fin.val_succ]; omega⟩ : Fin (N₂ + 1)) =
          (⟨i.val - (N₁ + 1), hq⟩ : Fin N₂).succ := by
        apply Fin.ext
        change i.succ.val - (N₁ + 1) = i.val - (N₁ + 1) + 1
        rw [Fin.val_succ]
        omega
      refine hmul_neg_of_same
        (hright ⟨i.castSucc.val - (N₁ + 1), by rw [Fin.val_castSucc]; omega⟩)
        (hright ⟨i.succ.val - (N₁ + 1), by rw [Fin.val_succ]; omega⟩) ?_
      rw [h1', h2']
      exact hz_sign ⟨i.val - (N₁ + 1), hq⟩
  exact ⟨w, hw_mono, hw_pos, hw_ne, hw_sign⟩

/-- Sign-change superadditivity: for all `k₁, k₂, m, r ≥ 1`,
`spsMaxPosSignChanges k₁ m r + spsMaxPosSignChanges k₂ m r + 1` is at most
`spsMaxPosSignChanges (k₁ + k₂) m r`.
Stated for `S_max^+` (strict sign changes) so tangent even-multiplicity roots cannot vanish under
perturbation. -/
theorem spsMaxPosSignChanges_superadditive {k₁ k₂ m r : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hm : 1 ≤ m) (hr : 1 ≤ r) :
    spsMaxPosSignChanges k₁ m r + spsMaxPosSignChanges k₂ m r + 1 ≤
      spsMaxPosSignChanges (k₁ + k₂) m r := by
  set N₁ := spsMaxPosSignChanges k₁ m r
  set N₂ := spsMaxPosSignChanges k₂ m r
  obtain ⟨F₁₀, hF₁₀_mem, _, x₀, hx₀_mono, hx₀_pos, hx₀_ne, hx₀_sign⟩ :=
    exists_spsMaxPosSignChanges_witness hk₁ hm hr
  obtain ⟨F₂₀, hF₂₀_mem, _, z₀, hz₀_mono, hz₀_pos, hz₀_ne, hz₀_sign⟩ :=
    exists_spsMaxPosSignChanges_witness hk₂ hm hr
  let a₁ : ℝ := x₀ (Fin.last N₁)
  have ha₁_pos : 0 < a₁ := hx₀_pos (Fin.last N₁)
  let F₁ : ℝ[X] := F₁₀.comp (C a₁ * X)
  have hF₁_mem : F₁ ∈ SPSUnivariate k₁ m r := spsUnivariate_comp_C_mul_X a₁ hF₁₀_mem
  let x : Fin (N₁ + 1) → ℝ := fun q => x₀ q / a₁
  have hx_eval : ∀ q, F₁.eval (x q) = F₁₀.eval (x₀ q) := fun q => by
    simp [F₁, x, Polynomial.eval_comp, mul_div_cancel₀ _ ha₁_pos.ne']
  have hx_mono : StrictMono x := fun a b hab => div_lt_div_of_pos_right (hx₀_mono hab) ha₁_pos
  have hx_pos : ∀ q, 0 < x q := fun q => div_pos (hx₀_pos q) ha₁_pos
  have hx_le_one : ∀ q, x q ≤ 1 := fun q =>
    (div_le_one ha₁_pos).2 (hx₀_mono.monotone (Fin.le_last q))
  have hx_sign : ∀ q : Fin N₁, F₁.eval (x q.castSucc) * F₁.eval (x q.succ) < 0 := fun q => by
    rw [hx_eval, hx_eval]; exact hx₀_sign q
  let a₂ : ℝ := z₀ 0 / 2
  have ha₂_pos : 0 < a₂ := div_pos (hz₀_pos 0) two_pos
  let F₂ : ℝ[X] := F₂₀.comp (C a₂ * X)
  have hF₂_mem : F₂ ∈ SPSUnivariate k₂ m r := spsUnivariate_comp_C_mul_X a₂ hF₂₀_mem
  let z : Fin (N₂ + 1) → ℝ := fun q => z₀ q / a₂
  have hz_eval : ∀ q, F₂.eval (z q) = F₂₀.eval (z₀ q) := fun q => by
    simp [F₂, z, Polynomial.eval_comp, mul_div_cancel₀ _ ha₂_pos.ne']
  have hz_mono : StrictMono z := fun a b hab => div_lt_div_of_pos_right (hz₀_mono hab) ha₂_pos
  have hz_zero_eq : z 0 = 2 := by
    dsimp [z, a₂]
    field_simp [(hz₀_pos 0).ne']
  have hz_ge_two : ∀ q, 2 ≤ z q := fun q => by
    have hle : z 0 ≤ z q := hz_mono.monotone (Fin.zero_le q)
    linarith
  have hz_pos : ∀ q, 0 < z q := fun q => lt_of_lt_of_le two_pos (hz_ge_two q)
  let D₁ : ℕ := F₁.natDegree
  let G₂ : ℝ[X] := X ^ (D₁ + 1) * F₂
  have hG₂_mem : G₂ ∈ SPSUnivariate k₂ m r := spsUnivariate_X_pow_mul hm (D₁ + 1) hF₂_mem
  have hG₂_ne : ∀ q, G₂.eval (z q) ≠ 0 := fun q => by
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, hz_eval]
    exact mul_ne_zero (pow_ne_zero _ (hz_pos q).ne') (hz₀_ne q)
  have hG₂_sign : ∀ q : Fin N₂, G₂.eval (z q.castSucc) * G₂.eval (z q.succ) < 0 := fun q => by
    simp only [G₂, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, hz_eval]
    have hpos : 0 < z q.castSucc ^ (D₁ + 1) * z q.succ ^ (D₁ + 1) :=
      mul_pos (pow_pos (hz_pos _) _) (pow_pos (hz_pos _) _)
    have heq : z q.castSucc ^ (D₁ + 1) * F₂₀.eval (z₀ q.castSucc) *
        (z q.succ ^ (D₁ + 1) * F₂₀.eval (z₀ q.succ)) =
        (z q.castSucc ^ (D₁ + 1) * z q.succ ^ (D₁ + 1)) *
        (F₂₀.eval (z₀ q.castSucc) * F₂₀.eval (z₀ q.succ)) := by ring
    rw [heq]
    exact mul_neg_of_pos_of_neg hpos (hz₀_sign q)
  let C₁ : ℝ := (∑ e ∈ F₁.support, |F₁.coeff e|) + 1
  let C₂ : ℝ := (∑ e ∈ F₂.support, |F₂.coeff e|) + 1
  have hC₁_pos : 0 < C₁ := by
    have : 0 ≤ ∑ e ∈ F₁.support, |F₁.coeff e| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hC₂_pos : 0 < C₂ := by
    have : 0 ≤ ∑ e ∈ F₂.support, |F₂.coeff e| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  let η₁ : ℝ := Finset.inf' Finset.univ Finset.univ_nonempty (fun q => |F₁.eval (x q)|)
  let η₂ : ℝ := Finset.inf' Finset.univ Finset.univ_nonempty (fun q => |G₂.eval (z q)|)
  have hη₁_pos : 0 < η₁ := by
    rw [Finset.lt_inf'_iff]
    intro q _
    rw [hx_eval]
    exact abs_pos.2 (hx₀_ne q)
  have hη₂_pos : 0 < η₂ := by
    rw [Finset.lt_inf'_iff]
    intro q _
    exact abs_pos.2 (hG₂_ne q)
  let Z : ℝ := z (Fin.last N₂)
  have hZ_ge : 2 ≤ Z := hz_ge_two (Fin.last N₂)
  have hZ_pos : 0 < Z := lt_of_lt_of_le two_pos hZ_ge
  let δ : ℝ := (η₁ * η₂) / (6 * C₁ * C₂ * Z ^ D₁)
  have hδ_pos : 0 < δ := by positivity
  let lam : ℝ := min (1 / 2) δ
  have hlam_pos : 0 < lam := lt_min (by norm_num) hδ_pos
  have hlam_lt_one : lam < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hlam_le_δ : lam ≤ δ := min_le_right _ _
  let eps : ℝ := (η₂ / (3 * C₁)) * (lam / Z) ^ D₁
  have heps_pos : 0 < eps := by positivity
  let σ : ℝ := if F₁.eval (x (Fin.last N₁)) * G₂.eval (z 0) < 0 then 1 else -1
  have hσ_abs : |σ| = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have hσ_sq : σ * σ = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have hσ_cross : (σ * F₁.eval (x (Fin.last N₁))) * G₂.eval (z 0) < 0 := by
    dsimp [σ]
    split_ifs with hlt
    · simpa using hlt
    · have hne : F₁.eval (x (Fin.last N₁)) * G₂.eval (z 0) ≠ 0 := by
        rw [hx_eval]
        exact mul_ne_zero (hx₀_ne (Fin.last N₁)) (hG₂_ne 0)
      have hgt : 0 < F₁.eval (x (Fin.last N₁)) * G₂.eval (z 0) :=
        lt_of_le_of_ne (not_lt.1 hlt) hne.symm
      nlinarith
  let H : ℝ[X] := C (σ * eps) * F₁.comp (C lam⁻¹ * X) + G₂
  have hH_mem : H ∈ SPSUnivariate (k₁ + k₂) m r :=
    spsUnivariate_add
      (spsUnivariate_C_mul hm (σ * eps) (spsUnivariate_comp_C_mul_X lam⁻¹ hF₁_mem))
      hG₂_mem
  have hleft_same : ∀ q : Fin (N₁ + 1),
      0 < H.eval (lam * x q) * (σ * F₁.eval (x q)) := by
    intro q
    have hF1_eval : (C (σ * eps) * F₁.comp (C lam⁻¹ * X)).eval (lam * x q) =
        σ * eps * F₁.eval (x q) := by
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X]
      congr 2
      rw [← mul_assoc, inv_mul_cancel₀ hlam_pos.ne', one_mul]
    have hH_eq : H.eval (lam * x q) = σ * eps * F₁.eval (x q) + G₂.eval (lam * x q) := by
      simp only [H, Polynomial.eval_add, hF1_eval]
    have hdom : |G₂.eval (lam * x q)| < |σ * eps * F₁.eval (x q)| := by
      have hxq_pos : 0 < lam * x q := mul_pos hlam_pos (hx_pos q)
      have hxq_le_lam : lam * x q ≤ lam := by
        simpa using mul_le_mul_of_nonneg_left (hx_le_one q) hlam_pos.le
      have hxq_le_one : lam * x q ≤ 1 := hxq_le_lam.trans hlam_lt_one.le
      have hG2_bound : |G₂.eval (lam * x q)| ≤ C₂ * lam ^ (D₁ + 1) := by
        rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, abs_mul,
          abs_of_nonneg (pow_nonneg hxq_pos.le _)]
        have hF2_le : |F₂.eval (lam * x q)| ≤ C₂ :=
          (abs_eval_le_coeffNorm_of_le_one F₂ hxq_pos.le hxq_le_one).trans
            (by dsimp [C₂]; linarith)
        have hpow_le : (lam * x q) ^ (D₁ + 1) ≤ lam ^ (D₁ + 1) :=
          pow_le_pow_left₀ hxq_pos.le hxq_le_lam _
        calc
          (lam * x q) ^ (D₁ + 1) * |F₂.eval (lam * x q)|
              ≤ lam ^ (D₁ + 1) * C₂ :=
            mul_le_mul hpow_le hF2_le (abs_nonneg _) (pow_nonneg hlam_pos.le _)
          _ = C₂ * lam ^ (D₁ + 1) := mul_comm _ _
      have hF1_lb : η₁ ≤ |F₁.eval (x q)| := Finset.inf'_le _ (Finset.mem_univ q)
      have hmain_lb : eps * η₁ ≤ |σ * eps * F₁.eval (x q)| := by
        rw [abs_mul, abs_mul, hσ_abs, one_mul, abs_of_pos heps_pos]
        exact mul_le_mul_of_nonneg_left hF1_lb heps_pos.le
      have hstrict : C₂ * lam ^ (D₁ + 1) < eps * η₁ := by
        have hpow : lam ^ (D₁ + 1) = lam * lam ^ D₁ := by rw [pow_succ']
        have heps_eq : eps * η₁ = ((η₁ * η₂) / (3 * C₁ * Z ^ D₁)) * lam ^ D₁ := by
          dsimp [eps]
          rw [div_pow]
          field_simp [hC₁_pos.ne', (pow_pos hZ_pos D₁).ne']
        rw [hpow, heps_eq, ← mul_assoc]
        refine mul_lt_mul_of_pos_right ?_ (pow_pos hlam_pos D₁)
        have h1 : C₂ * lam ≤ C₂ * δ := mul_le_mul_of_nonneg_left hlam_le_δ hC₂_pos.le
        have h2 : C₂ * δ = (η₁ * η₂) / (6 * C₁ * Z ^ D₁) := by
          dsimp [δ]
          field_simp [hC₁_pos.ne', hC₂_pos.ne', (pow_pos hZ_pos D₁).ne']
        have h3 : (η₁ * η₂) / (6 * C₁ * Z ^ D₁) < (η₁ * η₂) / (3 * C₁ * Z ^ D₁) := by
          have hnum : 0 < η₁ * η₂ := mul_pos hη₁_pos hη₂_pos
          have hd1 : 0 < 3 * C₁ * Z ^ D₁ := by positivity
          have hd2 : 3 * C₁ * Z ^ D₁ < 6 * C₁ * Z ^ D₁ := by linarith
          exact div_lt_div_of_pos_left hnum hd1 hd2
        linarith
      exact lt_of_le_of_lt hG2_bound (lt_of_lt_of_le hstrict hmain_lb)
    have hpos_eps := mul_pos_of_abs_lt_abs hdom
    rw [← hH_eq] at hpos_eps
    have hrewrite : H.eval (lam * x q) * (σ * eps * F₁.eval (x q)) =
        eps * (H.eval (lam * x q) * (σ * F₁.eval (x q))) := by ring
    rw [hrewrite] at hpos_eps
    exact (mul_pos_iff_of_pos_left heps_pos).1 hpos_eps
  have hright_same : ∀ q : Fin (N₂ + 1), 0 < H.eval (z q) * G₂.eval (z q) := by
    intro q
    have hF1_eval : (C (σ * eps) * F₁.comp (C lam⁻¹ * X)).eval (z q) =
        σ * eps * F₁.eval (z q / lam) := by
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X,
        div_eq_inv_mul]
    have hH_eq : H.eval (z q) = G₂.eval (z q) + σ * eps * F₁.eval (z q / lam) := by
      dsimp only [H]
      rw [Polynomial.eval_add, hF1_eval, add_comm]
    have hdom : |σ * eps * F₁.eval (z q / lam)| < |G₂.eval (z q)| := by
      have hzlam_ge : 1 ≤ z q / lam := by
        rw [one_le_div hlam_pos]
        linarith [hz_ge_two q]
      have hzlam_le : z q / lam ≤ Z / lam :=
        div_le_div_of_nonneg_right (hz_mono.monotone (Fin.le_last q)) hlam_pos.le
      have hF1_ub : |F₁.eval (z q / lam)| ≤ C₁ * (Z / lam) ^ D₁ := by
        have h1 := abs_eval_le_coeffNorm_mul_pow F₁ hzlam_ge
        have h2 : ∑ e ∈ F₁.support, |F₁.coeff e| ≤ C₁ := by dsimp [C₁]; linarith
        have h3 : (z q / lam) ^ D₁ ≤ (Z / lam) ^ D₁ :=
          pow_le_pow_left₀ (by linarith) hzlam_le D₁
        calc
          |F₁.eval (z q / lam)| ≤ (∑ e ∈ F₁.support, |F₁.coeff e|) * (z q / lam) ^ D₁ := h1
          _ ≤ C₁ * (Z / lam) ^ D₁ :=
            mul_le_mul h2 h3 (pow_nonneg (by linarith) D₁) hC₁_pos.le
      have hbound : |σ * eps * F₁.eval (z q / lam)| ≤ η₂ / 3 := by
        rw [abs_mul, abs_mul, hσ_abs, one_mul, abs_of_pos heps_pos]
        calc
          eps * |F₁.eval (z q / lam)| ≤ eps * (C₁ * (Z / lam) ^ D₁) :=
            mul_le_mul_of_nonneg_left hF1_ub heps_pos.le
          _ = η₂ / 3 := by
            dsimp [eps]
            have hinv : (lam / Z) ^ D₁ * (Z / lam) ^ D₁ = 1 := by
              rw [← mul_pow]
              have : lam / Z * (Z / lam) = 1 := by field_simp [hlam_pos.ne', hZ_pos.ne']
              rw [this, one_pow]
            calc
              η₂ / (3 * C₁) * (lam / Z) ^ D₁ * (C₁ * (Z / lam) ^ D₁)
                  = (η₂ / (3 * C₁) * C₁) * ((lam / Z) ^ D₁ * (Z / lam) ^ D₁) := by ring
              _ = η₂ / 3 := by rw [hinv, mul_one]; field_simp [hC₁_pos.ne']
      have hG2_lb : η₂ ≤ |G₂.eval (z q)| := Finset.inf'_le _ (Finset.mem_univ q)
      linarith
    have hpos := mul_pos_of_abs_lt_abs hdom
    rwa [← hH_eq] at hpos
  have hsc : HasPosSignChanges H (N₁ + N₂ + 1) :=
    hasPosSignChanges_glue hlam_pos hlam_lt_one hσ_sq hx_mono hx_pos hx_le_one hx_sign
      hz_mono hz_ge_two hG₂_sign hσ_cross hleft_same hright_same
  have hH_ne : H ≠ 0 := by
    rcases hsc with ⟨w, _, _, hw_ne, _⟩
    exact fun h0 => hw_ne 0 (by simp [h0])
  exact le_spsMaxPosSignChanges hH_mem hH_ne hsc

/-- Auxiliary negated sequence `u(0) = 0`, `u(k) = -(S_max^+(k, m, r) + 1)` for `k ≥ 1`, which is
subadditive for Fekete's lemma. -/
private noncomputable def negSignChangeSeq (m r : ℕ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else -((spsMaxPosSignChanges k m r + 1 : ℕ) : ℝ)

private lemma negSignChangeSeq_subadditive {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    Subadditive (negSignChangeSeq m r) := by
  intro a b
  by_cases ha : a = 0
  · subst ha; simp [negSignChangeSeq]
  · by_cases hb : b = 0
    · subst hb; simp [negSignChangeSeq]
    · have hab : a + b ≠ 0 := by omega
      simp only [negSignChangeSeq, ha, hb, hab, ↓reduceIte]
      have hsup := spsMaxPosSignChanges_superadditive (Nat.pos_of_ne_zero ha)
        (Nat.pos_of_ne_zero hb) hm hr
      have hcast : ((spsMaxPosSignChanges a m r + spsMaxPosSignChanges b m r + 1 + 1 : ℕ) : ℝ) ≤
          ((spsMaxPosSignChanges (a + b) m r + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_le_add_right hsup 1
      push_cast at hcast ⊢
      linarith

private lemma negSignChangeSeq_bddBelow {m r : ℕ} (hr : 1 ≤ r) :
    BddBelow (Set.range fun k : ℕ => negSignChangeSeq m r k / (k : ℝ)) := by
  refine ⟨-((r ^ m : ℕ) : ℝ), ?_⟩
  rintro _ ⟨k, rfl⟩
  by_cases hk : k = 0
  · subst hk
    simp only [negSignChangeSeq, ↓reduceIte, CharP.cast_eq_zero, div_zero]
    have hnn : (0 : ℝ) ≤ ((r ^ m : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  · simp only [negSignChangeSeq, hk, ↓reduceIte]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
    have hrm_pos : 1 ≤ k * r ^ m :=
      Nat.mul_pos (Nat.pos_of_ne_zero hk) (pow_pos hr m)
    have hle_nat : spsMaxPosSignChanges k m r + 1 ≤ k * r ^ m := by
      have h1 := spsMaxPosSignChanges_le_spsMaxPosRoots (k := k) (m := m) (r := r)
      have h2 := spsMaxPosRoots_le (k := k) (m := m) (r := r)
      omega
    have hle_real : ((spsMaxPosSignChanges k m r + 1 : ℕ) : ℝ) ≤
        (k : ℝ) * ((r ^ m : ℕ) : ℝ) := by
      exact_mod_cast hle_nat
    rw [le_div_iff₀ hk_pos]
    linarith

/-- The asymptotic per-summand positive sign-change capacity
`Λ(m, r) = sup_{k ≥ 1} (S_max^+(k, m, r) + 1) / k`. -/
noncomputable def spsPerSummandCapacity (m r : ℕ) : ℝ :=
  sSup ((fun k : ℕ => ((spsMaxPosSignChanges k m r + 1 : ℕ) : ℝ) / (k : ℝ)) '' Set.Ici 1)

/-- Fekete per-summand capacity convergence: for all `m, r ≥ 1`,
`(S_max^+(k, m, r) + 1) / k → spsPerSummandCapacity m r` as `k → ∞`. -/
theorem spsPerSummandCapacity_tendsto {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    Tendsto (fun k : ℕ => ((spsMaxPosSignChanges k m r + 1 : ℕ) : ℝ) / (k : ℝ))
      atTop (𝓝 (spsPerSummandCapacity m r)) := by
  have hsub := negSignChangeSeq_subadditive hm hr
  have hbdd := negSignChangeSeq_bddBelow (m := m) hr
  have htend := hsub.tendsto_lim hbdd
  have hlim_eq : -hsub.lim = spsPerSummandCapacity m r := by
    rw [Subadditive.lim, spsPerSummandCapacity, ← Real.sSup_neg]
    congr 1
    ext y
    simp only [Set.mem_neg, Set.mem_image, Set.mem_Ici]
    constructor
    · rintro ⟨k, hk, hky⟩
      have hk0 : k ≠ 0 := by omega
      refine ⟨k, hk, ?_⟩
      simp only [negSignChangeSeq, hk0, ↓reduceIte, neg_div] at hky
      linarith
    · rintro ⟨k, hk, rfl⟩
      have hk0 : k ≠ 0 := by omega
      refine ⟨k, hk, ?_⟩
      simp only [negSignChangeSeq, hk0, ↓reduceIte, neg_div]
  have hneg := htend.neg
  rw [hlim_eq] at hneg
  refine hneg.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hk0 : k ≠ 0 := by omega
  simp only [negSignChangeSeq, hk0, ↓reduceIte, neg_div, neg_neg]

/-- Bounds on the Fekete per-summand capacity: `m * (r - 1) + 1 ≤ Λ(m, r) ≤ r ^ m`. -/
theorem spsPerSummandCapacity_mem_Icc {m r : ℕ} (hr : 1 ≤ r) :
    ((m * (r - 1) + 1 : ℕ) : ℝ) ≤ spsPerSummandCapacity m r ∧
      spsPerSummandCapacity m r ≤ ((r ^ m : ℕ) : ℝ) := by
  let S : Set ℝ :=
    (fun k : ℕ => ((spsMaxPosSignChanges k m r + 1 : ℕ) : ℝ) / (k : ℝ)) '' Set.Ici 1
  have hle_elem : ∀ y ∈ S, y ≤ ((r ^ m : ℕ) : ℝ) := by
    rintro _ ⟨k, hk, rfl⟩
    have hk1 : 1 ≤ k := hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
    have hrm_pos : 1 ≤ k * r ^ m := Nat.mul_pos (by omega) (pow_pos hr m)
    have hle_nat : spsMaxPosSignChanges k m r + 1 ≤ k * r ^ m := by
      have h1 := spsMaxPosSignChanges_le_spsMaxPosRoots (k := k) (m := m) (r := r)
      have h2 := spsMaxPosRoots_le (k := k) (m := m) (r := r)
      omega
    have hle_real : ((spsMaxPosSignChanges k m r + 1 : ℕ) : ℝ) ≤
        (k : ℝ) * ((r ^ m : ℕ) : ℝ) := by
      exact_mod_cast hle_nat
    rw [div_le_iff₀ hk_pos]
    linarith
  have hbdd : BddAbove S := ⟨((r ^ m : ℕ) : ℝ), hle_elem⟩
  have hne : S.Nonempty := ⟨_, 1, Set.mem_Ici.2 le_rfl, rfl⟩
  constructor
  · have hmem1 : ((m * (r - 1) + 1 : ℕ) : ℝ) ∈ S := by
      refine ⟨1, Set.mem_Ici.2 le_rfl, ?_⟩
      dsimp only
      rw [spsMaxPosSignChanges_one hr]
      simp
    exact le_csSup hbdd hmem1
  · exact csSup_le hne hle_elem

end SuperadditivityAndFekete

/-! ### Positive-Weight Tropical Upper Bound & Odd-`k` Parity Ceiling -/

section TropicalBounds

/-- Tropical branch function `L(γ, a)(τ) = ∑_{j : Fin m} max_{ℓ : Fin r} (γ j ℓ + a j ℓ * τ)`. -/
noncomputable def tropicalBranch {m r : ℕ} (hr : 1 ≤ r) (γ a : Fin m → Fin r → ℝ) (τ : ℝ) : ℝ :=
  ∑ j : Fin m, Finset.sup' Finset.univ ⟨⟨0, hr⟩, Finset.mem_univ _⟩ (fun ℓ => γ j ℓ + a j ℓ * τ)

/-- Each convex piecewise-linear branch `L_i` can strictly win and then lose and regain leadership
at most `m * (r - 1)` times, so any alternating strict-winner sequence visits each index `i` at
most `m * (r - 1) + 1` times. -/
private lemma card_visits_le_of_tropical {k m r N : ℕ} (hr : 1 ≤ r)
    (γ a : Fin k → Fin m → Fin r → ℝ)
    (τ : Fin N → ℝ) (hτ : StrictMono τ)
    (w : Fin N → Fin k)
    (hwin : ∀ q : Fin N, ∀ i ≠ w q,
      tropicalBranch hr (γ i) (a i) (τ q) < tropicalBranch hr (γ (w q)) (a (w q)) (τ q))
    (hdiff : ∀ q : Fin (N - 1),
      w ⟨q.val, by omega⟩ ≠ w ⟨q.val + 1, by omega⟩)
    (i : Fin k) :
    (Finset.univ.filter (fun q : Fin N => w q = i)).card ≤ m * (r - 1) + 1 := by
  have hmax : ∀ (j : Fin m) (q : Fin N), ∃ ℓ : Fin r,
      Finset.sup' Finset.univ ⟨⟨0, hr⟩, Finset.mem_univ _⟩ (fun ℓ' => γ i j ℓ' + a i j ℓ' * τ q) =
        γ i j ℓ + a i j ℓ * τ q := fun j q => by
    obtain ⟨ℓ, _, hℓ⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩
      (fun ℓ' => γ i j ℓ' + a i j ℓ' * τ q)
    exact ⟨ℓ, hℓ⟩
  choose ℓstar hℓstar using hmax
  have hslope_mono : ∀ (j : Fin m) {p q : Fin N}, p < q →
      a i j (ℓstar j p) ≤ a i j (ℓstar j q) := by
    intro j p q hpq
    let φ : ℝ → ℝ := fun t =>
      Finset.sup' Finset.univ ⟨⟨0, hr⟩, Finset.mem_univ _⟩ (fun ℓ' => γ i j ℓ' + a i j ℓ' * t)
    have h1 : γ i j (ℓstar j p) + a i j (ℓstar j p) * τ q ≤ φ (τ q) :=
      Finset.le_sup' (f := fun ℓ' => γ i j ℓ' + a i j ℓ' * τ q) (Finset.mem_univ _)
    have h2 : γ i j (ℓstar j q) + a i j (ℓstar j q) * τ p ≤ φ (τ p) :=
      Finset.le_sup' (f := fun ℓ' => γ i j ℓ' + a i j ℓ' * τ p) (Finset.mem_univ _)
    have hp_eq : φ (τ p) = γ i j (ℓstar j p) + a i j (ℓstar j p) * τ p := hℓstar j p
    have hq_eq : φ (τ q) = γ i j (ℓstar j q) + a i j (ℓstar j q) * τ q := hℓstar j q
    have hτlt : 0 < τ q - τ p := sub_pos.2 (hτ hpq)
    nlinarith
  have hslope_strict : ∀ {p q : Fin N}, p < q → w p = i → w q = i →
      ∑ j : Fin m, a i j (ℓstar j p) < ∑ j : Fin m, a i j (ℓstar j q) := by
    intro p q hpq hwp hwq
    have hp_lt_q : p.val < q.val := hpq
    have hp1_lt_N : p.val + 1 < N := by omega
    let r' : Fin N := ⟨p.val + 1, hp1_lt_N⟩
    have hr'_ne : w r' ≠ i := by
      have hd := hdiff ⟨p.val, by omega⟩
      rw [← hwp]
      exact Ne.symm hd
    have hp_lt_r' : p < r' := by
      change p.val < p.val + 1; omega
    have hr'_lt_q : r' < q := by
      by_contra hnot
      have hge : q.val ≤ p.val + 1 := not_lt.1 hnot
      have hr'_val : r'.val = p.val + 1 := rfl
      have hEq : q = r' := Fin.ext (by omega)
      exact hr'_ne (hEq ▸ hwq)
    let jwin : Fin k := w r'
    have hjwin_ne : jwin ≠ i := hr'_ne
    let Li := tropicalBranch hr (γ i) (a i)
    let Lj := tropicalBranch hr (γ jwin) (a jwin)
    have h_a : Lj (τ p) < Li (τ p) := by
      simpa [Li, Lj, hwp] using hwin p jwin (by rw [hwp]; exact hjwin_ne)
    have h_b : Li (τ r') < Lj (τ r') := by
      simpa [Li, Lj, jwin] using hwin r' i hjwin_ne.symm
    have h_c : Lj (τ q) < Li (τ q) := by
      simpa [Li, Lj, hwq] using hwin q jwin (by rw [hwq]; exact hjwin_ne)
    have hLi_left : (∑ j : Fin m, a i j (ℓstar j p)) * (τ r' - τ p) ≤ Li (τ r') - Li (τ p) := by
      simp only [Li, tropicalBranch, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have hle : γ i j (ℓstar j p) + a i j (ℓstar j p) * τ r' ≤
          Finset.sup' Finset.univ ⟨⟨0, hr⟩, Finset.mem_univ _⟩
            (fun ℓ' => γ i j ℓ' + a i j ℓ' * τ r') :=
        Finset.le_sup' (f := fun ℓ' => γ i j ℓ' + a i j ℓ' * τ r') (Finset.mem_univ _)
      rw [hℓstar j p]
      linarith
    have hLi_right : Li (τ q) - Li (τ r') ≤ (∑ j : Fin m, a i j (ℓstar j q)) * (τ q - τ r') := by
      simp only [Li, tropicalBranch, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have hle : γ i j (ℓstar j q) + a i j (ℓstar j q) * τ r' ≤
          Finset.sup' Finset.univ ⟨⟨0, hr⟩, Finset.mem_univ _⟩
            (fun ℓ' => γ i j ℓ' + a i j ℓ' * τ r') :=
        Finset.le_sup' (f := fun ℓ' => γ i j ℓ' + a i j ℓ' * τ r') (Finset.mem_univ _)
      rw [hℓstar j q]
      linarith
    have hLj_conv : (Lj (τ r') - Lj (τ p)) * (τ q - τ r') ≤
        (Lj (τ q) - Lj (τ r')) * (τ r' - τ p) := by
      have h1 : 0 < τ r' - τ p := sub_pos.2 (hτ hp_lt_r')
      have h2 : 0 < τ q - τ r' := sub_pos.2 (hτ hr'_lt_q)
      simp only [Lj, tropicalBranch, ← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      obtain ⟨ℓb, _, hℓb⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩
        (fun ℓ' => γ jwin j ℓ' + a jwin j ℓ' * τ r')
      have hle_p : γ jwin j ℓb + a jwin j ℓb * τ p ≤
          Finset.sup' Finset.univ ⟨⟨0, hr⟩, Finset.mem_univ _⟩
            (fun ℓ' => γ jwin j ℓ' + a jwin j ℓ' * τ p) :=
        Finset.le_sup' (f := fun ℓ' => γ jwin j ℓ' + a jwin j ℓ' * τ p) (Finset.mem_univ _)
      have hle_q : γ jwin j ℓb + a jwin j ℓb * τ q ≤
          Finset.sup' Finset.univ ⟨⟨0, hr⟩, Finset.mem_univ _⟩
            (fun ℓ' => γ jwin j ℓ' + a jwin j ℓ' * τ q) :=
        Finset.le_sup' (f := fun ℓ' => γ jwin j ℓ' + a jwin j ℓ' * τ q) (Finset.mem_univ _)
      rw [hℓb]
      nlinarith
    have hd1 : 0 < τ r' - τ p := sub_pos.2 (hτ hp_lt_r')
    have hd2 : 0 < τ q - τ r' := sub_pos.2 (hτ hr'_lt_q)
    have hchain1 : (∑ j : Fin m, a i j (ℓstar j p)) * (τ r' - τ p) * (τ q - τ r') <
        (Lj (τ r') - Lj (τ p)) * (τ q - τ r') := by
      have hlt : Li (τ r') - Li (τ p) < Lj (τ r') - Lj (τ p) := by linarith
      nlinarith
    have hchain2 : (Lj (τ q) - Lj (τ r')) * (τ r' - τ p) <
        (∑ j : Fin m, a i j (ℓstar j q)) * (τ q - τ r') * (τ r' - τ p) := by
      have hlt : Lj (τ q) - Lj (τ r') < Li (τ q) - Li (τ r') := by linarith
      nlinarith
    have hprod_lt : (∑ j : Fin m, a i j (ℓstar j p)) * ((τ r' - τ p) * (τ q - τ r')) <
        (∑ j : Fin m, a i j (ℓstar j q)) * ((τ r' - τ p) * (τ q - τ r')) := by
      nlinarith
    exact lt_of_mul_lt_mul_right hprod_lt (mul_pos hd1 hd2).le
  let S : Finset (Fin N) := Finset.univ.filter (fun q : Fin N => w q = i)
  change S.card ≤ m * (r - 1) + 1
  by_cases hScard : S.card = 0
  · omega
  let L : List (Fin N) := S.sort (· ≤ ·)
  have hL_len : L.length = S.card := Finset.length_sort _
  have hL_mem : ∀ q ∈ L, q ∈ S := fun q hq => (Finset.mem_sort _).1 hq
  have hL_le : L.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hL_nodup : L.Pairwise (· ≠ ·) := Finset.sort_nodup S (· ≤ ·)
  have hL_sorted : L.Pairwise (· < ·) :=
    (hL_le.and hL_nodup).imp fun h => lt_of_le_of_ne h.1 h.2
  have hL_mono_get : ∀ {a b : ℕ} (ha : a < L.length) (hb : b < L.length), a ≤ b →
      L[a]'ha ≤ L[b]'hb := by
    intro a b ha hb hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (List.pairwise_iff_getElem.1 hL_sorted a b ha hb hlt).le
  have hstep : ∀ t : Fin (S.card - 1), ∃ j : Fin m,
      a i j (ℓstar j (L[t.val]'(by omega))) < a i j (ℓstar j (L[t.val + 1]'(by omega))) := by
    intro t
    have hlt_q : L[t.val]'(by omega) < L[t.val + 1]'(by omega) :=
      List.pairwise_iff_getElem.1 hL_sorted t.val (t.val + 1) (by omega) (by omega) (by omega)
    have hp_mem : w (L[t.val]'(by omega)) = i :=
      (Finset.mem_filter.1 (hL_mem _ (List.getElem_mem _))).2
    have hq_mem : w (L[t.val + 1]'(by omega)) = i :=
      (Finset.mem_filter.1 (hL_mem _ (List.getElem_mem _))).2
    have hsum_lt := hslope_strict hlt_q hp_mem hq_mem
    by_contra hall
    push Not at hall
    have hsum_ge : ∑ j : Fin m, a i j (ℓstar j (L[t.val + 1]'(by omega))) ≤
        ∑ j : Fin m, a i j (ℓstar j (L[t.val]'(by omega))) :=
      Finset.sum_le_sum fun j _ => hall j
    linarith
  choose jstep hjstep using hstep
  have hcoord_le : ∀ j : Fin m,
      (Finset.univ.filter (fun t : Fin (S.card - 1) => jstep t = j)).card ≤ r - 1 := by
    intro j
    let Tj : Finset (Fin (S.card - 1)) :=
      Finset.univ.filter (fun t : Fin (S.card - 1) => jstep t = j)
    change Tj.card ≤ r - 1
    let fval : Fin (S.card - 1) → ℝ := fun t => a i j (ℓstar j (L[t.val]'(by omega)))
    have hslope_le : ∀ {u v : ℕ} (hu : u < L.length) (hv : v < L.length), u ≤ v →
        a i j (ℓstar j (L[u]'hu)) ≤ a i j (ℓstar j (L[v]'hv)) := by
      intro u v hu hv huv
      rcases eq_or_lt_of_le huv with rfl | hlt
      · exact le_rfl
      · exact hslope_mono j (List.pairwise_iff_getElem.1 hL_sorted u v hu hv hlt)
    have hinj : Set.InjOn fval Tj := by
      intro t₁ ht₁ t₂ ht₂ heq
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have h1 : fval t₁ < a i j (ℓstar j (L[t₁.val + 1]'(by omega))) := by
          have hj1 : jstep t₁ = j := (Finset.mem_filter.1 ht₁).2
          simpa [fval, hj1] using hjstep t₁
        have h2 : a i j (ℓstar j (L[t₁.val + 1]'(by omega))) ≤ fval t₂ :=
          hslope_le (by omega) (by omega) (by omega)
        linarith
      · have h1 : fval t₂ < a i j (ℓstar j (L[t₂.val + 1]'(by omega))) := by
          have hj2 : jstep t₂ = j := (Finset.mem_filter.1 ht₂).2
          simpa [fval, hj2] using hjstep t₂
        have h2 : a i j (ℓstar j (L[t₂.val + 1]'(by omega))) ≤ fval t₁ :=
          hslope_le (by omega) (by omega) (by omega)
        linarith
    let vlast : ℝ := a i j (ℓstar j (L[S.card - 1]'(by omega)))
    have hlt_last : ∀ t ∈ Tj, fval t < vlast := by
      intro t ht
      have hj : jstep t = j := (Finset.mem_filter.1 ht).2
      have h1 : fval t < a i j (ℓstar j (L[t.val + 1]'(by omega))) := by
        simpa [fval, hj] using hjstep t
      have h2 : a i j (ℓstar j (L[t.val + 1]'(by omega))) ≤ vlast :=
        hslope_le (by omega) (by omega) (by omega)
      linarith
    let V : Finset ℝ := Finset.univ.image (a i j)
    have hsub : insert vlast (Tj.image fval) ⊆ V := by
      intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv'
      · exact Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hv'
        exact Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩
    have hnotmem : vlast ∉ Tj.image fval := by
      intro hmem
      obtain ⟨t, ht, hteq⟩ := Finset.mem_image.1 hmem
      linarith [hlt_last t ht]
    have hV_le : V.card ≤ r := Finset.card_image_le.trans (by simp)
    have hcard : Tj.card + 1 ≤ r := by
      calc
        Tj.card + 1 = (Tj.image fval).card + 1 := by rw [Finset.card_image_of_injOn hinj]
        _ = (insert vlast (Tj.image fval)).card := (Finset.card_insert_of_notMem hnotmem).symm
        _ ≤ V.card := Finset.card_le_card hsub
        _ ≤ r := hV_le
    omega
  have htot : S.card - 1 ≤ m * (r - 1) := by
    calc
      S.card - 1 = (Finset.univ : Finset (Fin (S.card - 1))).card := by simp
      _ = ∑ j : Fin m, (Finset.univ.filter (fun t : Fin (S.card - 1) => jstep t = j)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext t; simp
        · intro j₁ _ j₂ _ hne
          exact Finset.disjoint_filter.2 fun t _ h1 h2 => hne (h1.symm.trans h2)
      _ ≤ ∑ _j : Fin m, (r - 1) := Finset.sum_le_sum fun j _ => hcoord_le j
      _ = m * (r - 1) := by simp
  omega

/-- Positive-weight tropical upper envelope transition bound (elementary): any sequence of `N`
strictly increasing points with adjacent-distinct strict tropical winners among `k` branches of
`m` factors of `r` terms has at most `k * m * (r - 1) + k - 1` transitions (`N - 1`). -/
theorem tropicalWinnerTransitions_le {k m r N : ℕ} (hr : 1 ≤ r)
    (γ a : Fin k → Fin m → Fin r → ℝ)
    (τ : Fin N → ℝ) (hτ : StrictMono τ)
    (w : Fin N → Fin k)
    (hwin : ∀ q : Fin N, ∀ i ≠ w q,
      tropicalBranch hr (γ i) (a i) (τ q) < tropicalBranch hr (γ (w q)) (a (w q)) (τ q))
    (hdiff : ∀ q : Fin (N - 1),
      w ⟨q.val, by omega⟩ ≠ w ⟨q.val + 1, by omega⟩) :
    N - 1 ≤ k * m * (r - 1) + k - 1 := by
  have hN : N ≤ k * (m * (r - 1) + 1) := by
    calc
      N = (Finset.univ : Finset (Fin N)).card := by simp
      _ = ∑ i : Fin k, (Finset.univ.filter (fun q : Fin N => w q = i)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext q; simp
        · intro i₁ _ i₂ _ hne
          exact Finset.disjoint_filter.2 fun q _ h1 h2 => hne (h1.symm.trans h2)
      _ ≤ ∑ _i : Fin k, (m * (r - 1) + 1) :=
        Finset.sum_le_sum fun i _ => card_visits_le_of_tropical hr γ a τ hτ w hwin hdiff i
      _ = k * (m * (r - 1) + 1) := by simp
  have hmul : k * (m * (r - 1) + 1) = k * m * (r - 1) + k := by ring
  omega

/-- Positive-weight tropical sign-alternation parity ceiling (elementary): when each
positive-weight tropical branch carries a fixed top sign `s : Fin k → Bool`, the number of
**sign-alternating** transitions `N - 1` is capped at `2 * (k / 2) * (m * (r - 1) + 1)`, which is
strictly smaller than `k * m * (r - 1) + k - 1` for every odd `k ≥ 1`, `m ≥ 1`, and `r ≥ 2`. -/
theorem tropicalSignAlternations_le {k m r N : ℕ} (hr : 1 ≤ r)
    (γ a : Fin k → Fin m → Fin r → ℝ) (s : Fin k → Bool)
    (τ : Fin N → ℝ) (hτ : StrictMono τ)
    (w : Fin N → Fin k)
    (hwin : ∀ q : Fin N, ∀ i ≠ w q,
      tropicalBranch hr (γ i) (a i) (τ q) < tropicalBranch hr (γ (w q)) (a (w q)) (τ q))
    (halt : ∀ q : Fin (N - 1),
      s (w ⟨q.val, by omega⟩) ≠ s (w ⟨q.val + 1, by omega⟩)) :
    N - 1 ≤ 2 * (k / 2) * (m * (r - 1) + 1) := by
  have hdiff : ∀ q : Fin (N - 1), w ⟨q.val, by omega⟩ ≠ w ⟨q.val + 1, by omega⟩ :=
    fun q h => halt q (congrArg s h)
  let S : Bool → Finset (Fin k) := fun b => Finset.univ.filter (fun i => s i = b)
  let T : Bool → Finset (Fin N) := fun b => Finset.univ.filter (fun q => s (w q) = b)
  have hPQ : (S true).card + (S false).card = k := by
    have hdisj : Disjoint (S true) (S false) :=
      Finset.disjoint_filter.2 fun _ _ h1 h2 => by simp [h1] at h2
    have hunion : S true ∪ S false = Finset.univ := by
      ext i; simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases s i <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hT_le : ∀ b : Bool, (T b).card ≤ (S b).card * (m * (r - 1) + 1) := fun b => by
    calc
      (T b).card = ∑ i ∈ S b, (Finset.univ.filter (fun q : Fin N => w q = i)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext q
          simp only [T, S, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
          exact ⟨fun h => ⟨w q, h, rfl⟩, fun ⟨_, hi, hwi⟩ => hwi ▸ hi⟩
        · intro i₁ _ i₂ _ hne
          exact Finset.disjoint_filter.2 fun q _ h1 h2 => hne (h1.symm.trans h2)
      _ ≤ ∑ _i ∈ S b, (m * (r - 1) + 1) :=
        Finset.sum_le_sum fun i _ => card_visits_le_of_tropical hr γ a τ hτ w hwin hdiff i
      _ = (S b).card * (m * (r - 1) + 1) := by simp
  have hN_le_two_T : ∀ b : Bool, N - 1 ≤ 2 * (T b).card := fun b => by
    have hex : ∀ t : Fin (N / 2), ∃ q : Fin N,
        (q.val = 2 * t.val ∨ q.val = 2 * t.val + 1) ∧ q ∈ T b := by
      intro t
      let q0 : Fin N := ⟨2 * t.val, by omega⟩
      let q1 : Fin N := ⟨2 * t.val + 1, by omega⟩
      have hne := halt ⟨2 * t.val, by omega⟩
      by_cases h0 : s (w q0) = b
      · exact ⟨q0, Or.inl rfl, Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩⟩
      · have h1 : s (w q1) = b := by
          cases hb : b <;> cases hq0 : s (w q0) <;> cases hq1 : s (w q1) <;> simp_all [q0, q1]
        exact ⟨q1, Or.inr rfl, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩⟩
    choose f hf_idx hf_mem using hex
    have hf_inj : Function.Injective f := by
      intro t₁ t₂ heq
      have h1 := hf_idx t₁
      have h2 := hf_idx t₂
      have hv : (f t₁).val = (f t₂).val := congrArg Fin.val heq
      exact Fin.ext (by omega)
    have hhalf : N / 2 ≤ (T b).card := by
      calc
        N / 2 = (Finset.univ : Finset (Fin (N / 2))).card := by simp
        _ = ((Finset.univ : Finset (Fin (N / 2))).image f).card :=
          (Finset.card_image_of_injOn (fun a _ b _ h => hf_inj h)).symm
        _ ≤ (T b).card := Finset.card_le_card fun q hq => by
          obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hq
          exact hf_mem t
    omega
  have hbound : ∀ b : Bool, (S b).card ≤ k / 2 → N - 1 ≤ 2 * (k / 2) * (m * (r - 1) + 1) :=
    fun b hSk => by
      calc
        N - 1 ≤ 2 * (T b).card := hN_le_two_T b
        _ ≤ 2 * ((S b).card * (m * (r - 1) + 1)) := Nat.mul_le_mul_left 2 (hT_le b)
        _ = 2 * (S b).card * (m * (r - 1) + 1) := by ring
        _ ≤ 2 * (k / 2) * (m * (r - 1) + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hSk)
  rcases le_total (S true).card (S false).card with hle | hle
  · exact hbound true (by omega)
  · exact hbound false (by omega)

/-- For every odd `k ≥ 1`, `m ≥ 1`, `r ≥ 2`, the positive-weight tropical sign-alternation ceiling
`2 * (k / 2) * (m * (r - 1) + 1)` is strictly smaller than `k * m * (r - 1) + k - 1`. -/
theorem tropicalSignAlternations_strictly_lt_of_odd {k m r : ℕ}
    (hk : Odd k) (hm : 1 ≤ m) (hr : 2 ≤ r) :
    2 * (k / 2) * (m * (r - 1) + 1) < k * m * (r - 1) + k - 1 := by
  rcases hk with ⟨p, rfl⟩
  have hdiv : (2 * p + 1) / 2 = p := by omega
  rw [hdiv]
  have hmr : 1 ≤ m * (r - 1) := Nat.mul_pos hm (by omega)
  have h1 : 2 * p * (m * (r - 1) + 1) = 2 * p * m * (r - 1) + 2 * p := by ring
  have h2 : (2 * p + 1) * m * (r - 1) + (2 * p + 1) =
      2 * p * m * (r - 1) + 2 * p + m * (r - 1) + 1 := by ring
  omega

/-- Positive-coefficient polynomial products at `k = 1` have zero positive roots (confirming the
`k = 1` obstruction to positive-weight tropical sharpness). -/
theorem posRootsCard_eq_zero_of_pos_coeffs {f : ℝ[X]} (hf : f ≠ 0)
    (hnn : ∀ n, 0 ≤ f.coeff n) :
    posRootsCard f = 0 := by
  rw [posRootsCard, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨hxpos, hxeval⟩ := (mem_posRoots hf).1 hx
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def] at hxeval
  have hne : f.support.Nonempty := Polynomial.support_nonempty.2 hf
  obtain ⟨e, he⟩ := hne
  have hpos : 0 < f.coeff e * x ^ e :=
    mul_pos (lt_of_le_of_ne (hnn e) (Ne.symm (Polynomial.mem_support_iff.1 he))) (pow_pos hxpos e)
  have hsum_pos : 0 < ∑ k ∈ f.support, f.coeff k * x ^ k :=
    Finset.sum_pos' (fun k _ => mul_nonneg (hnn k) (pow_nonneg hxpos.le k)) ⟨e, he, hpos⟩
  linarith

end TropicalBounds

/-! ### Koiran–Portier–Tavenas Wronskian–Rolle & Bounded-Factor Real-`τ` Bound -/

section WronskianRolle

/-- The polynomial Wronskian of `F : Fin k → ℝ[X]` via `Derivation.wronskian` on
`Polynomial.derivative'`. -/
noncomputable def polyWronskian {k : ℕ} (F : Fin k → ℝ[X]) : ℝ[X] :=
  (Polynomial.derivative' (R := ℝ)).wronskian F

/-- The `s`-th leading prefix Wronskian `W(F_0, ..., F_s)` of order `s.val + 1`. -/
noncomputable def prefixWronskian {k : ℕ} (F : Fin k → ℝ[X]) (s : Fin k) : ℝ[X] :=
  polyWronskian (fun i : Fin (s.val + 1) => F ⟨i.val, by omega⟩)

/-- Fraction-free constant-field characterization for `Polynomial.derivative'` over `ℝ[X]`. -/
private lemma derivative_const_field (a b : ℝ[X]) (hb : b ≠ 0)
    (h : b * Polynomial.derivative' a = a * Polynomial.derivative' b) :
    ∃ c : ℝ, a = c • b := by
  have hderiv : b * a.derivative = a * b.derivative := by
    simpa [Polynomial.derivative'_apply] using h
  by_cases ha : a = 0
  · exact ⟨0, by simp [ha]⟩
  by_cases hb' : b.derivative = 0
  · have ha' : a.derivative = 0 :=
      (mul_eq_zero.1 (by rwa [hb', mul_zero] at hderiv)).resolve_left hb
    have haC := Polynomial.eq_C_of_derivative_eq_zero ha'
    have hbC := Polynomial.eq_C_of_derivative_eq_zero hb'
    have hb0 : b.coeff 0 ≠ 0 := fun h0 => hb (by rw [hbC, h0, map_zero])
    refine ⟨a.coeff 0 / b.coeff 0, ?_⟩
    rw [Polynomial.smul_eq_C_mul]
    calc
      a = C (a.coeff 0) := haC
      _ = C (a.coeff 0 / b.coeff 0 * b.coeff 0) := by rw [div_mul_cancel₀ _ hb0]
      _ = C (a.coeff 0 / b.coeff 0) * C (b.coeff 0) := map_mul _ _ _
      _ = C (a.coeff 0 / b.coeff 0) * b := by rw [← hbC]
  have hdeg_eq : ∀ u : ℝ[X], u ≠ 0 → b * u.derivative = u * b.derivative →
      u.natDegree = b.natDegree := by
    intro u hu hbu
    have hu' : u.derivative ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hbu
      exact mul_ne_zero hu hb' hbu.symm
    have hbu_lc : (b * u.derivative).leadingCoeff = (u * b.derivative).leadingCoeff :=
      congrArg Polynomial.leadingCoeff hbu
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul] at hbu_lc
    have hu_deg_pos : 0 < u.natDegree := by
      by_contra h0
      have hdeg0 : u.natDegree = 0 := by omega
      exact hu' (by rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.derivative_C])
    have hb_deg_pos : 0 < b.natDegree := by
      by_contra h0
      have hdeg0 : b.natDegree = 0 := by omega
      exact hb' (by rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.derivative_C])
    have hlc_deriv : ∀ p : ℝ[X], 0 < p.natDegree →
        p.derivative.leadingCoeff = (p.natDegree : ℝ) * p.leadingCoeff := by
      intro p hp
      have hp' : p.derivative ≠ 0 := by
        intro h0
        have hC := Polynomial.eq_C_of_derivative_eq_zero h0
        have h0' : p.natDegree = 0 := by rw [hC, Polynomial.natDegree_C]
        omega
      have hnd : p.derivative.natDegree = p.natDegree - 1 := by
        apply le_antisymm (Polynomial.natDegree_derivative_le p)
        refine Polynomial.le_natDegree_of_ne_zero ?_
        rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hp]
        have hnz1 : p.coeff p.natDegree ≠ 0 :=
          Polynomial.leadingCoeff_ne_zero.2 (by
            intro h0; rw [h0, Polynomial.natDegree_zero] at hp; exact lt_irrefl 0 hp)
        have hnz2 : (((p.natDegree - 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
        exact mul_ne_zero hnz1 hnz2
      rw [Polynomial.leadingCoeff, hnd, Polynomial.coeff_derivative, Nat.sub_add_cancel hp,
        Polynomial.leadingCoeff, mul_comm]
      congr 1
      have hcast : ((p.natDegree - 1 : ℕ) : ℝ) + 1 = (p.natDegree : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hp
      exact hcast
    rw [hlc_deriv u hu_deg_pos, hlc_deriv b hb_deg_pos] at hbu_lc
    have hmul_ne : b.leadingCoeff * u.leadingCoeff ≠ 0 :=
      mul_ne_zero (Polynomial.leadingCoeff_ne_zero.2 hb) (Polynomial.leadingCoeff_ne_zero.2 hu)
    have hreal : (u.natDegree : ℝ) = (b.natDegree : ℝ) := by
      have hdiff : (b.leadingCoeff * u.leadingCoeff) *
          ((u.natDegree : ℝ) - (b.natDegree : ℝ)) = 0 := by linarith
      have hsub := (mul_eq_zero.1 hdiff).resolve_left hmul_ne
      linarith
    exact_mod_cast hreal
  have hab_deg : a.natDegree = b.natDegree := hdeg_eq a ha hderiv
  let c : ℝ := a.leadingCoeff / b.leadingCoeff
  let r : ℝ[X] := a - C c * b
  have hr_eq : b * r.derivative = r * b.derivative := by
    simp only [r, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add]
    linear_combination hderiv
  by_cases hr0 : r = 0
  · refine ⟨c, ?_⟩
    rw [Polynomial.smul_eq_C_mul]
    exact sub_eq_zero.1 hr0
  · exfalso
    have hr_deg : r.natDegree = b.natDegree := hdeg_eq r hr0 hr_eq
    have hr_coeff_top : r.coeff b.natDegree = 0 := by
      simp only [r, Polynomial.coeff_sub, Polynomial.coeff_C_mul, c]
      rw [← hab_deg, ← Polynomial.leadingCoeff, hab_deg, ← Polynomial.leadingCoeff,
        div_mul_cancel₀ _ (Polynomial.leadingCoeff_ne_zero.2 hb), sub_self]
    have hne : r.coeff r.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hr0
    rw [hr_deg] at hne
    exact hne hr_coeff_top

/-- Any `ℝ`-linearly independent family of real polynomials has nonzero polynomial Wronskian
(direct specialization of `Derivation.wronskian_ne_zero`). -/
theorem polyWronskian_ne_zero {k : ℕ} {F : Fin k → ℝ[X]} (hF : LinearIndependent ℝ F) :
    polyWronskian F ≠ 0 :=
  Derivation.wronskian_ne_zero (Polynomial.derivative' (R := ℝ)) derivative_const_field hF

/-- Every leading prefix Wronskian of an `ℝ`-linearly independent family is nonzero. -/
theorem prefixWronskian_ne_zero {k : ℕ} {F : Fin k → ℝ[X]} (hF : LinearIndependent ℝ F)
    (s : Fin k) :
    prefixWronskian F s ≠ 0 := by
  refine polyWronskian_ne_zero (hF.comp (fun i : Fin (s.val + 1) => ⟨i.val, by omega⟩) ?_)
  intro a b hab
  exact Fin.ext (by simpa using congrArg Fin.val hab)

/-- Analytic Wronskian of `k` real functions at `x : ℝ`. -/
private noncomputable def analyticWronskian {k : ℕ} (f : Fin k → ℝ → ℝ) (x : ℝ) : ℝ :=
  (Matrix.of fun i j : Fin k => iteratedDeriv i.val (f j) x).det

/-- Polynomial evaluation is smooth (`ContDiff ℝ (⊤ : ℕ∞)`). -/
private lemma polynomial_contDiff (p : ℝ[X]) : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => p.eval t) := by
  have heq : (fun t : ℝ => p.eval t) = fun t => ∑ e ∈ p.support, p.coeff e * t ^ e := by
    ext t; rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  rw [heq]
  exact ContDiff.sum fun e _ => contDiff_const.mul (contDiff_id.pow e)

/-- Iterated polynomial derivative evaluates to `iteratedDeriv`. -/
private lemma eval_iterate_derivative (p : ℝ[X]) (n : ℕ) (x : ℝ) :
    (((Polynomial.derivative' (R := ℝ))^[n] p)).eval x =
      iteratedDeriv n (fun t => p.eval t) x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Polynomial.derivative'_apply, iteratedDeriv_succ]
    have hfun : iteratedDeriv n (fun t => p.eval t) =
        fun t => (((Polynomial.derivative' (R := ℝ))^[n] p)).eval t :=
      _root_.funext fun t => (ih t).symm
    rw [hfun, ← Polynomial.deriv]

/-- Evaluating `polyWronskian F` at `x` yields `analyticWronskian` of the evaluated functions. -/
private lemma eval_polyWronskian {k : ℕ} (F : Fin k → ℝ[X]) (x : ℝ) :
    (polyWronskian F).eval x = analyticWronskian (fun j t => (F j).eval t) x := by
  change (Polynomial.evalRingHom x) ((Polynomial.derivative' (R := ℝ)).wronskian F) = _
  rw [Derivation.wronskian, RingHom.map_det]
  congr 1
  ext i j
  simp [Derivation.wronskianMatrix, eval_iterate_derivative]

/-- Scaling all columns of an analytic Wronskian by a smooth function `u` multiplies the Wronskian
by `(u x) ^ k` (via lower-triangular binomial matrix factorization). -/
private lemma analyticWronskian_mul_left {k : ℕ} {u : ℝ → ℝ} {h : Fin k → ℝ → ℝ} {x : ℝ}
    (hu : ContDiffAt ℝ k u x) (hh : ∀ j, ContDiffAt ℝ k (h j) x) :
    analyticWronskian (fun j t => u t * h j t) x = (u x) ^ k * analyticWronskian h x := by
  let L : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i m =>
    if m.val ≤ i.val then (i.val.choose m.val : ℝ) * iteratedDeriv (i.val - m.val) u x else 0
  let M : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun m j => iteratedDeriv m.val (h j) x
  have hLM : (Matrix.of fun i j : Fin k => iteratedDeriv i.val (fun t => u t * h j t) x) =
      L * M := by
    ext i j
    have hui : ContDiffAt ℝ i.val u x := hu.of_le (by exact_mod_cast i.isLt.le)
    have hhi : ContDiffAt ℝ i.val (h j) x := (hh j).of_le (by exact_mod_cast i.isLt.le)
    rw [Matrix.of_apply, iteratedDeriv_fun_mul hui hhi, Matrix.mul_apply]
    have hrange : (∑ m ∈ Finset.range (i.val + 1),
        (i.val.choose m : ℝ) * iteratedDeriv m u x * iteratedDeriv (i.val - m) (h j) x) =
        ∑ m ∈ Finset.range (i.val + 1),
        (i.val.choose m : ℝ) * iteratedDeriv (i.val - m) u x * iteratedDeriv m (h j) x := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmi : m ≤ i.val := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
      have hsub : i.val + 1 - 1 - m = i.val - m := by omega
      rw [hsub, Nat.choose_symm hmi, Nat.sub_sub_self hmi]
    rw [hrange]
    have hfin : (∑ m : Fin k, L i m * M m j) =
        ∑ m ∈ Finset.univ.filter (fun m : Fin k => m.val ≤ i.val),
          (i.val.choose m.val : ℝ) * iteratedDeriv (i.val - m.val) u x *
            iteratedDeriv m.val (h j) x := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun m : Fin k => m.val ≤ i.val)]
      have hzero : (∑ m ∈ Finset.univ.filter (fun m : Fin k => ¬m.val ≤ i.val), L i m * M m j) =
          0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        have hnot : ¬m.val ≤ i.val := (Finset.mem_filter.1 hm).2
        dsimp only [L]
        rw [Matrix.of_apply, ite_eq_right hnot, zero_mul]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hle : m.val ≤ i.val := (Finset.mem_filter.1 hm).2
      dsimp only [L, M]
      rw [Matrix.of_apply, Matrix.of_apply, ite_eq_left hle]
    rw [hfin]
    refine Finset.sum_bij (fun m hm => ⟨m, by
        have := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm); omega⟩) ?_ ?_ ?_ ?_
    · intro m hm
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)⟩
    · intro m₁ _ m₂ _ hEq
      exact congrArg Fin.val hEq
    · intro m hm
      have hle : m.val ≤ i.val := (Finset.mem_filter.1 hm).2
      exact ⟨m.val, Finset.mem_range.2 (by omega), Fin.ext rfl⟩
    · intro m _; rfl
  have hL_tri : L.IsLowerTriangular := by
    intro i m him
    have hnot : ¬m.val ≤ i.val := not_le.2 him
    dsimp only [L]
    rw [Matrix.of_apply, ite_eq_right hnot]
  have hL_det : L.det = (u x) ^ k := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    have hdiag : ∀ i : Fin k, L i i = u x := fun i => by
      dsimp only [L]
      rw [Matrix.of_apply, ite_eq_left le_rfl, Nat.choose_self, Nat.cast_one, one_mul,
        Nat.sub_self, iteratedDeriv_zero]
    simp [hdiag]
  rw [analyticWronskian, hLM, Matrix.det_mul, hL_det]
  rfl

/-- Prepending the constant function `1` reduces the analytic Wronskian to the Wronskian of
derivatives. -/
private lemma analyticWronskian_cons_one {k : ℕ} (h : Fin k → ℝ → ℝ) (x : ℝ) :
    analyticWronskian (Fin.cons (fun _ => (1 : ℝ)) h) x =
      analyticWronskian (fun j => deriv (h j)) x := by
  rw [analyticWronskian, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have hcol0 : ∀ i : Fin k,
      (Matrix.of fun i' j' : Fin (k + 1) =>
        iteratedDeriv i'.val ((Fin.cons (α := fun _ => ℝ → ℝ) (fun _ => (1 : ℝ)) h) j') x)
          i.succ 0 = 0 := fun i => by
    rw [Matrix.of_apply, Fin.cons_zero, Fin.val_succ, iteratedDeriv_succ']
    have h1 : deriv (fun _ : ℝ => (1 : ℝ)) = fun _ : ℝ => (0 : ℝ) :=
      _root_.funext fun _ => deriv_const _ _
    rw [h1]
    exact iteratedDeriv_const_zero
  have hrest : (∑ i : Fin k, (-1 : ℝ) ^ i.succ.val *
      (Matrix.of fun i' j' : Fin (k + 1) =>
        iteratedDeriv i'.val ((Fin.cons (α := fun _ => ℝ → ℝ) (fun _ => (1 : ℝ)) h) j') x)
          i.succ 0 *
      ((Matrix.of fun i' j' : Fin (k + 1) =>
        iteratedDeriv i'.val ((Fin.cons (α := fun _ => ℝ → ℝ) (fun _ => (1 : ℝ)) h) j') x).submatrix
          i.succ.succAbove Fin.succ).det) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hcol0 i, mul_zero, zero_mul]
  rw [hrest, add_zero]
  simp only [Fin.val_zero, pow_zero, one_mul, Matrix.of_apply, Fin.cons_zero, iteratedDeriv_zero,
    Fin.succAbove_zero]
  congr 1
  ext i j
  simp [Matrix.submatrix_apply, Fin.cons_succ, iteratedDeriv_succ']

/-- `deriv f` is `ContDiffOn ℝ (⊤ : ℕ∞)` on an open set `J` whenever `f` is. -/
private lemma contDiffOn_deriv_of_isOpen {f : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f J) :
    ContDiffOn ℝ (⊤ : ℕ∞) (deriv f) J := by
  have hfderiv : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ f) J :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen hJ).1 hf).2
  have happ : ContDiff ℝ (⊤ : ℕ∞) (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff
  have hcomp : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (fderiv ℝ f x) 1) J :=
    happ.comp_contDiffOn hfderiv
  refine hcomp.congr fun x _ => rfl

/-- Quotient-Wronskian identity on an open set `J` where `f 0` is nonvanishing:
`W(f_0, ..., f_{s+1})(x) = f_0(x)^{s+2} * W((f_1/f_0)', ..., (f_{s+1}/f_0)')(x)`. -/
private lemma analyticWronskian_quotient_reduction {k : ℕ} {J : Set ℝ} (hJ : IsOpen J)
    {f : Fin (k + 1) → ℝ → ℝ} (hf : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (f j) J)
    (hf0 : ∀ x ∈ J, f 0 x ≠ 0) (s : Fin k) {x : ℝ} (hx : x ∈ J) :
    analyticWronskian (fun i : Fin (s.val + 2) => f ⟨i.val, by omega⟩) x =
      (f 0 x) ^ (s.val + 2) *
        analyticWronskian (fun i : Fin (s.val + 1) =>
          deriv (fun t => f ⟨i.val + 1, by omega⟩ t / f 0 t)) x := by
  let q : Fin (s.val + 2) → ℝ → ℝ := fun i t => f ⟨i.val, by omega⟩ t / f 0 t
  have hnhds : J ∈ 𝓝 x := hJ.mem_nhds hx
  have hq_cd : ∀ i : Fin (s.val + 2), ContDiffAt ℝ (s.val + 2 : ℕ) (q i) x := fun i => by
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (q i) J := (hf ⟨i.val, by omega⟩).div (hf 0) hf0
    exact (h1.contDiffAt hnhds).of_le (WithTop.coe_le_coe.2 le_top)
  have hf0_cd : ContDiffAt ℝ (s.val + 2 : ℕ) (f 0) x :=
    ((hf 0).contDiffAt hnhds).of_le (WithTop.coe_le_coe.2 le_top)
  have hcongr : analyticWronskian (fun i : Fin (s.val + 2) => f ⟨i.val, by omega⟩) x =
      analyticWronskian (fun i : Fin (s.val + 2) => fun t => f 0 t * q i t) x := by
    rw [analyticWronskian, analyticWronskian]
    congr 1
    ext r j
    refine Filter.EventuallyEq.iteratedDeriv_eq r.val ?_
    filter_upwards [hnhds] with t ht
    dsimp [q]
    exact (mul_div_cancel₀ _ (hf0 t ht)).symm
  have hq_cons : analyticWronskian q x =
      analyticWronskian (Fin.cons (fun _ => (1 : ℝ))
        (fun i : Fin (s.val + 1) => fun t => f ⟨i.val + 1, by omega⟩ t / f 0 t)) x := by
    rw [analyticWronskian, analyticWronskian]
    congr 1
    ext r j
    refine Filter.EventuallyEq.iteratedDeriv_eq r.val ?_
    refine Fin.cases ?_ ?_ j
    · filter_upwards [hnhds] with t ht
      simp [q, div_self (hf0 t ht)]
    · intro j'
      filter_upwards [hnhds] with t _
      simp [q]
  rw [hcongr, analyticWronskian_mul_left hf0_cd hq_cd, hq_cons, analyticWronskian_cons_one]

/-- Pólya–Wronskian–Rolle theorem on an open interval `J`: if all leading prefix Wronskians of
smooth functions `f : Fin k → ℝ → ℝ` are nonvanishing on `J`, then any nontrivial linear
combination `∑ c_i f_i` has at most `k - 1` roots in `J`. -/
private lemma card_zeros_le_of_analyticWronskian_ne_zero :
    ∀ {k : ℕ} {J : Set ℝ}, IsOpen J → J.OrdConnected →
      ∀ (f : Fin k → ℝ → ℝ),
        (∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (f j) J) →
        (∀ s : Fin k, ∀ x ∈ J,
          analyticWronskian (fun i : Fin (s.val + 1) => f ⟨i.val, by omega⟩) x ≠ 0) →
        ∀ (c : Fin k → ℝ), (∃ i, c i ≠ 0) →
        ∀ Z : Finset ℝ, (∀ z ∈ Z, z ∈ J ∧ ∑ i, c i * f i z = 0) →
          Z.card + 1 ≤ k
  | 0, _, _, _, _, _, _, c, ⟨i, _⟩, _, _ => Fin.elim0 i
  | 1, J, _, _, f, _, hW, c, ⟨i0, hi0⟩, Z, hZ => by
    have hi0' : i0 = 0 := Subsingleton.elim i0 0
    subst hi0'
    have hZempty : Z = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.2 fun z hz => ?_
      obtain ⟨hzJ, hzeval⟩ := hZ z hz
      rw [Fin.sum_univ_one] at hzeval
      have hf0 : f 0 z ≠ 0 := by
        have hW0 := hW 0 z hzJ
        rw [analyticWronskian] at hW0
        have hdet : (Matrix.of fun i j : Fin 1 =>
            iteratedDeriv i.val (f ⟨j.val, by omega⟩) z).det = f 0 z := by
          rw [Matrix.det_fin_one, Matrix.of_apply]
          simp
        exact hdet ▸ hW0
      exact mul_ne_zero hi0 hf0 hzeval
    simp [hZempty]
  | k + 2, J, hJopen, hJconn, f, hf, hW, c, hc, Z, hZ => by
    have hf0 : ∀ x ∈ J, f 0 x ≠ 0 := fun x hx => by
      have hW0 := hW 0 x hx
      rw [analyticWronskian] at hW0
      have hdet : (Matrix.of fun i j : Fin 1 =>
          iteratedDeriv i.val (f ⟨j.val, by omega⟩) x).det = f 0 x := by
        rw [Matrix.det_fin_one, Matrix.of_apply]
        simp
      exact hdet ▸ hW0
    by_cases htail : ∃ j : Fin (k + 1), c j.succ ≠ 0
    · by_cases hZsmall : Z.card ≤ 1
      · omega
      let g : Fin (k + 1) → ℝ → ℝ := fun j => deriv (fun t => f j.succ t / f 0 t)
      have hg_cd : ∀ j : Fin (k + 1), ContDiffOn ℝ (⊤ : ℕ∞) (g j) J := fun j =>
        contDiffOn_deriv_of_isOpen hJopen ((hf j.succ).div (hf 0) hf0)
      have hg_W : ∀ s : Fin (k + 1), ∀ x ∈ J,
          analyticWronskian (fun i : Fin (s.val + 1) => g ⟨i.val, by omega⟩) x ≠ 0 := by
        intro s x hx
        have hred := analyticWronskian_quotient_reduction hJopen hf hf0 s hx
        have hWs : analyticWronskian
            (fun i : Fin (s.val + 2) => f ⟨i.val, by omega⟩) x ≠ 0 := hW s.succ x hx
        rw [hred] at hWs
        exact right_ne_zero_of_mul hWs
      let q : ℝ → ℝ := fun t => (∑ i : Fin (k + 2), c i * f i t) / f 0 t
      have hq_cd : ContDiffOn ℝ (⊤ : ℕ∞) q J := by
        refine (ContDiffOn.sum fun i _ => contDiffOn_const.mul (hf i)).div (hf 0) hf0
      have hq_deriv : ∀ x ∈ J, deriv q x = ∑ j : Fin (k + 1), c j.succ * g j x := by
        intro x hx
        have hnhds : J ∈ 𝓝 x := hJopen.mem_nhds hx
        have hq_eq : q =ᶠ[𝓝 x] fun t =>
            c 0 + ∑ j : Fin (k + 1), c j.succ * (f j.succ t / f 0 t) := by
          filter_upwards [hnhds] with t ht
          dsimp [q]
          rw [Fin.sum_univ_succ, add_div, mul_div_cancel_right₀ _ (hf0 t ht), div_eq_mul_inv,
            Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hq_eq.deriv_eq]
        have hdiff_term : ∀ j : Fin (k + 1),
            DifferentiableAt ℝ (fun t => c j.succ * (f j.succ t / f 0 t)) x := fun j =>
          (((hf j.succ).div (hf 0) hf0).differentiableOn (by simp) x hx).differentiableAt hnhds
            |>.const_mul (c j.succ)
        rw [deriv_const_add']
        have hsum_d : HasDerivAt
            (fun t => ∑ j : Fin (k + 1), c j.succ * (f j.succ t / f 0 t))
            (∑ j : Fin (k + 1), c j.succ * g j x) x := by
          have h1 : HasDerivAt
              (fun t => ∑ j : Fin (k + 1), c j.succ * (f j.succ t / f 0 t))
              (∑ j : Fin (k + 1), deriv (fun t => c j.succ * (f j.succ t / f 0 t)) x) x :=
            HasDerivAt.fun_sum fun j _ => (hdiff_term j).hasDerivAt
          convert h1 using 1
          refine Finset.sum_congr rfl fun j _ => ?_
          exact (deriv_const_mul _ (((hf j.succ).div (hf 0) hf0).differentiableOn
            (by simp) x hx |>.differentiableAt hnhds)).symm
        exact hsum_d.deriv
      let L : List ℝ := Z.sort (· ≤ ·)
      have hL_len : L.length = Z.card := Finset.length_sort _
      have hL_mem : ∀ z ∈ L, z ∈ Z := fun z hz => (Finset.mem_sort _).1 hz
      have hL_sorted : L.Pairwise (· < ·) :=
        ((Finset.pairwise_sort Z (· ≤ ·)).and (Finset.sort_nodup Z (· ≤ ·))).imp
          fun h => lt_of_le_of_ne h.1 h.2
      have hrolle : ∀ t : Fin (Z.card - 1),
          ∃ w ∈ Set.Ioo (L[t.val]'(by omega)) (L[t.val + 1]'(by omega)),
            w ∈ J ∧ ∑ j : Fin (k + 1), c j.succ * g j w = 0 := by
        intro t
        have hlt : L[t.val]'(by omega) < L[t.val + 1]'(by omega) :=
          List.pairwise_iff_getElem.1 hL_sorted t.val (t.val + 1) (by omega) (by omega) (by omega)
        have h1 : L[t.val]'(by omega) ∈ J ∧
            ∑ i : Fin (k + 2), c i * f i (L[t.val]'(by omega)) = 0 :=
          hZ _ (hL_mem _ (List.getElem_mem _))
        have h2 : L[t.val + 1]'(by omega) ∈ J ∧
            ∑ i : Fin (k + 2), c i * f i (L[t.val + 1]'(by omega)) = 0 :=
          hZ _ (hL_mem _ (List.getElem_mem _))
        have hIcc_sub : Set.Icc (L[t.val]'(by omega)) (L[t.val + 1]'(by omega)) ⊆ J :=
          hJconn.out h1.1 h2.1
        have hcont : ContinuousOn q (Set.Icc (L[t.val]'(by omega)) (L[t.val + 1]'(by omega))) :=
          (hq_cd.continuousOn).mono hIcc_sub
        have hqeq : q (L[t.val]'(by omega)) = q (L[t.val + 1]'(by omega)) := by
          simp [q, h1.2, h2.2]
        obtain ⟨w, hwIoo, hwderiv⟩ := exists_deriv_eq_zero hlt hcont hqeq
        have hwJ : w ∈ J := hIcc_sub (Set.Ioo_subset_Icc_self hwIoo)
        refine ⟨w, hwIoo, hwJ, ?_⟩
        rwa [← hq_deriv w hwJ]
      choose w hwIoo hwJ hwzero using hrolle
      have hw_inj : Function.Injective w := by
        intro t₁ t₂ heq
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have hle : L[t₁.val + 1]'(by omega) ≤ L[t₂.val]'(by omega) := by
            by_cases he : t₁.val + 1 = t₂.val
            · exact le_of_eq (by congr 1)
            · exact (List.pairwise_iff_getElem.1 hL_sorted
                (t₁.val + 1) t₂.val (by omega) (by omega) (by omega)).le
          linarith [(hwIoo t₁).2, (hwIoo t₂).1]
        · have hle : L[t₂.val + 1]'(by omega) ≤ L[t₁.val]'(by omega) := by
            by_cases he : t₂.val + 1 = t₁.val
            · exact le_of_eq (by congr 1)
            · exact (List.pairwise_iff_getElem.1 hL_sorted
                (t₂.val + 1) t₁.val (by omega) (by omega) (by omega)).le
          linarith [(hwIoo t₂).2, (hwIoo t₁).1]
      let W : Finset ℝ := Finset.univ.image w
      have hW_card : W.card = Z.card - 1 := by
        rw [Finset.card_image_of_injective _ hw_inj, Finset.card_univ, Fintype.card_fin]
      have hih := card_zeros_le_of_analyticWronskian_ne_zero hJopen hJconn g hg_cd hg_W
        (fun j => c j.succ) htail W (fun z hz => by
          obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hz
          exact ⟨hwJ t, hwzero t⟩)
      omega
    · push Not at htail
      have hc0 : c 0 ≠ 0 := by
        rcases hc with ⟨i, hi⟩
        refine Fin.cases (fun h => h) (fun j h => (h (htail j)).elim) i hi
      have hZempty : Z = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.2 fun z hz => ?_
        obtain ⟨hzJ, hzeval⟩ := hZ z hz
        rw [Fin.sum_univ_succ] at hzeval
        have htail0 : (∑ j : Fin (k + 1), c j.succ * f j.succ z) = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [htail j, zero_mul]
        rw [htail0, add_zero] at hzeval
        exact mul_ne_zero hc0 (hf0 z hzJ) hzeval
      simp [hZempty]

/-- Splitting `(0, ∞) \ S` into `S.card + 1` open intervals: if a nonzero polynomial `f` has at
most `b` roots in every open interval inside `Set.Ioi 0 \ S`, then
`posRootsCard f ≤ (S.card + 1) * b + S.card`. -/
private lemma posRootsCard_le_of_interval_bound {f : ℝ[X]} (hf : f ≠ 0)
    (S : Finset ℝ) (hSpos : ∀ y ∈ S, 0 < y) (b : ℕ)
    (hb : ∀ J : Set ℝ, IsOpen J → J.OrdConnected → J ⊆ Set.Ioi (0 : ℝ) →
      (∀ y ∈ S, y ∉ J) →
      ∀ Z : Finset ℝ, (∀ z ∈ Z, z ∈ J ∧ f.eval z = 0) → Z.card ≤ b) :
    posRootsCard f ≤ (S.card + 1) * b + S.card := by
  let L : List ℝ := S.sort (· ≤ ·)
  have hL_len : L.length = S.card := Finset.length_sort _
  have hL_mem : ∀ y ∈ L, y ∈ S := fun y hy => (Finset.mem_sort _).1 hy
  have hL_sorted : L.Pairwise (· < ·) :=
    ((Finset.pairwise_sort S (· ≤ ·)).and (Finset.sort_nodup S (· ≤ ·))).imp
      fun h => lt_of_le_of_ne h.1 h.2
  let R : Finset ℝ := posRoots f \ S
  let bucket : Fin (S.card + 1) → Finset ℝ := fun j =>
    R.filter (fun x => (S.filter (· < x)).card = j.val)
  have hbucket_le : ∀ j : Fin (S.card + 1), (bucket j).card ≤ b := by
    intro j
    let lo : ℝ := if h : 0 < j.val then L[j.val - 1]'(by omega) else 0
    have hlo_nonneg : 0 ≤ lo := by
      dsimp [lo]
      split_ifs with h
      · exact (hSpos _ (hL_mem _ (List.getElem_mem _))).le
      · exact le_rfl
    -- For x ∈ bucket j, every index t < j.val has L[t] < x, and every t ≥ j.val has x < L[t]
    have hlt_of_lt : ∀ x ∈ bucket j, ∀ t : ℕ, (ht : t < S.card) → t < j.val →
        L[t]'(by omega) < x := by
      intro x hx t ht htj
      have hcard : (S.filter (· < x)).card = j.val := (Finset.mem_filter.1 hx).2
      by_contra hge
      have hle : x ≤ L[t]'(by omega) := not_lt.1 hge
      have hsub : S.filter (· < x) ⊆
          (Finset.range t).image (fun u => if hu : u < S.card then L[u]'(by omega) else 0) := by
        intro y hy
        have hyS : y ∈ S := (Finset.mem_filter.1 hy).1
        have hyx : y < x := (Finset.mem_filter.1 hy).2
        obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).2 hyS)
        have hut : u < t := by
          by_contra hnot
          have htu : t ≤ u := not_lt.1 hnot
          have hLle : L[t]'(by omega) ≤ L[u]'hu := by
            rcases eq_or_lt_of_le htu with rfl | hlt'
            · exact le_rfl
            · exact (List.pairwise_iff_getElem.1 hL_sorted t u (by omega) hu hlt').le
          linarith
        refine Finset.mem_image.2 ⟨u, Finset.mem_range.2 hut, ?_⟩
        have huS : u < S.card := by omega
        simp only [huS, ↓reduceDIte]
        rfl
      have hle_card : (S.filter (· < x)).card ≤ t :=
        (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
      omega
    have hgt_of_ge : ∀ x ∈ bucket j, ∀ t : ℕ, (ht : t < S.card) → j.val ≤ t →
        x < L[t]'(by omega) := by
      intro x hx t ht hjt
      have hxR : x ∈ R := (Finset.mem_filter.1 hx).1
      have hxnotS : x ∉ S := (Finset.mem_sdiff.1 hxR).2
      have hcard : (S.filter (· < x)).card = j.val := (Finset.mem_filter.1 hx).2
      by_contra hge
      have hle : L[t]'(by omega) ≤ x := not_lt.1 hge
      have hne : L[t]'(by omega) ≠ x := fun heq => hxnotS (heq ▸ hL_mem _ (List.getElem_mem _))
      have hlt' : L[t]'(by omega) < x := lt_of_le_of_ne hle hne
      have hsub : (Finset.range (t + 1)).image
          (fun u => if hu : u < S.card then L[u]'(by omega) else 0) ⊆ S.filter (· < x) := by
        intro y hy
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hy
        have hut : u ≤ t := Nat.lt_succ_iff.1 (Finset.mem_range.1 hu)
        have huS : u < S.card := by omega
        simp only [huS, ↓reduceDIte]
        refine Finset.mem_filter.2 ⟨hL_mem _ (List.getElem_mem _), ?_⟩
        have hLle : L[u]'(by omega) ≤ L[t]'(by omega) := by
          rcases eq_or_lt_of_le hut with rfl | hlt''
          · exact le_rfl
          · exact (List.pairwise_iff_getElem.1 hL_sorted u t (by omega) (by omega) hlt'').le
        linarith
      have hinj : Set.InjOn
          (fun u => if hu : u < S.card then L[u]'(by omega) else 0) (Finset.range (t + 1)) := by
        intro u₁ hu₁ u₂ hu₂ heq
        have h1 : u₁ < S.card := by
          have := Nat.lt_succ_iff.1 (Finset.mem_range.1 hu₁); omega
        have h2 : u₂ < S.card := by
          have := Nat.lt_succ_iff.1 (Finset.mem_range.1 hu₂); omega
        simp only [h1, h2, ↓reduceDIte] at heq
        by_contra hne'
        rcases lt_or_gt_of_ne hne' with h12 | h21
        · exact (List.pairwise_iff_getElem.1 hL_sorted u₁ u₂ (by omega) (by omega) h12).ne heq
        · exact (List.pairwise_iff_getElem.1 hL_sorted u₂ u₁ (by omega) (by omega) h21).ne heq.symm
      have hge_card : t + 1 ≤ (S.filter (· < x)).card := by
        calc
          t + 1 = (Finset.range (t + 1)).card := by simp
          _ = ((Finset.range (t + 1)).image
                (fun u => if hu : u < S.card then L[u]'(by omega) else 0)).card :=
            (Finset.card_image_of_injOn hinj).symm
          _ ≤ (S.filter (· < x)).card := Finset.card_le_card hsub
      omega
    by_cases hj : j.val < S.card
    · let hi : ℝ := L[j.val]'(by omega)
      refine hb (Set.Ioo lo hi) isOpen_Ioo Set.ordConnected_Ioo
        (fun x hx => lt_of_le_of_lt hlo_nonneg hx.1) ?_ (bucket j) ?_
      · intro y hyS hyJ
        obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).2 hyS)
        by_cases huj : u < j.val
        · have hpos : 0 < j.val := by omega
          have hle : L[u]'hu ≤ lo := by
            dsimp [lo]
            simp only [hpos, ↓reduceDIte]
            rcases eq_or_lt_of_le (show u ≤ j.val - 1 by omega) with he | hlt'
            · exact le_of_eq (by congr 1)
            · exact (List.pairwise_iff_getElem.1 hL_sorted u (j.val - 1) hu (by omega) hlt').le
          linarith [hyJ.1]
        · have hle : hi ≤ L[u]'hu := by
            dsimp [hi]
            rcases eq_or_lt_of_le (show j.val ≤ u by omega) with he | hlt'
            · exact le_of_eq (by congr 1)
            · exact (List.pairwise_iff_getElem.1 hL_sorted j.val u (by omega) hu hlt').le
          linarith [hyJ.2]
      · intro x hx
        have hxpos : x ∈ posRoots f := (Finset.mem_sdiff.1 (Finset.mem_filter.1 hx).1).1
        obtain ⟨hx0, hxeval⟩ := (mem_posRoots hf).1 hxpos
        refine ⟨⟨?_, hgt_of_ge x hx j.val hj le_rfl⟩, hxeval⟩
        dsimp [lo]
        split_ifs with hpos
        · exact hlt_of_lt x hx (j.val - 1) (by omega) (by omega)
        · exact hx0
    · refine hb (Set.Ioi lo) isOpen_Ioi Set.ordConnected_Ioi
        (fun x hx => lt_of_le_of_lt hlo_nonneg hx) ?_ (bucket j) ?_
      · intro y hyS hyJ
        obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).2 hyS)
        have hu_lt : u < S.card := hL_len ▸ hu
        have hj_eq : j.val = S.card := by omega
        have hpos : 0 < j.val := by omega
        have hle : L[u]'hu ≤ lo := by
          dsimp [lo]
          simp only [hpos, ↓reduceDIte]
          rcases eq_or_lt_of_le (show u ≤ j.val - 1 by omega) with he | hlt'
          · exact le_of_eq (by congr 1)
          · exact (List.pairwise_iff_getElem.1 hL_sorted u (j.val - 1) hu (by omega) hlt').le
        linarith [Set.mem_Ioi.1 hyJ]
      · intro x hx
        have hxpos : x ∈ posRoots f := (Finset.mem_sdiff.1 (Finset.mem_filter.1 hx).1).1
        obtain ⟨hx0, hxeval⟩ := (mem_posRoots hf).1 hxpos
        refine ⟨?_, hxeval⟩
        dsimp [lo]
        split_ifs with hpos
        · exact hlt_of_lt x hx (j.val - 1) (by omega) (by omega)
        · exact hx0
  have hR_le : R.card ≤ (S.card + 1) * b := by
    calc
      R.card = (Finset.univ.biUnion bucket).card := by
        congr 1
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, bucket, Finset.mem_filter]
        constructor
        · intro hx
          have hle : (S.filter (· < x)).card ≤ S.card :=
            Finset.card_le_card (Finset.filter_subset _ _)
          exact ⟨⟨(S.filter (· < x)).card, Nat.lt_succ_of_le hle⟩, hx, rfl⟩
        · rintro ⟨_, hx, _⟩
          exact hx
      _ = ∑ j : Fin (S.card + 1), (bucket j).card := by
        rw [Finset.card_biUnion]
        intro j₁ _ j₂ _ hne
        exact Finset.disjoint_filter.2 fun x _ h1 h2 => hne (Fin.ext (h1.symm.trans h2))
      _ ≤ ∑ _j : Fin (S.card + 1), b := Finset.sum_le_sum fun j _ => hbucket_le j
      _ = (S.card + 1) * b := by simp
  have hsplit : posRoots f ⊆ R ∪ S := by
    intro x hx
    by_cases hxS : x ∈ S
    · exact Finset.mem_union_right _ hxS
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hx, hxS⟩)
  calc
    posRootsCard f ≤ (R ∪ S).card := Finset.card_le_card hsplit
    _ ≤ R.card + S.card := Finset.card_union_le R S
    _ ≤ (S.card + 1) * b + S.card := Nat.add_le_add_right hR_le S.card

/-- Internal form of KPT Theorem 8 parameterized directly by a finite set `S` covering all positive
roots of the prefix Wronskians. -/
private lemma posRootsCard_linearComb_le_of_wronskian_cover {k : ℕ} (hk : 1 ≤ k)
    (F : Fin k → ℝ[X]) (c : Fin k → ℝ)
    (hW : ∀ s : Fin k, prefixWronskian F s ≠ 0)
    (hc : ∃ i, c i ≠ 0)
    (S : Finset ℝ) (hSpos : ∀ y ∈ S, 0 < y)
    (hScover : ∀ s : Fin k, posRoots (prefixWronskian F s) ⊆ S) :
    posRootsCard (∑ i, C (c i) * F i) ≤ k * (1 + S.card) - 1 := by
  let f : ℝ[X] := ∑ i, C (c i) * F i
  by_cases hf : f = 0
  · simp [f, hf]
  have hbound := posRootsCard_le_of_interval_bound hf S hSpos (k - 1) (by
    intro J hJopen hJconn hJpos hJavoid Z hZ
    have hW_ne : ∀ s : Fin k, ∀ x ∈ J,
        analyticWronskian
          (fun i : Fin (s.val + 1) => fun t => (F ⟨i.val, by omega⟩).eval t) x ≠ 0 := by
      intro s x hxJ h0
      rw [← eval_polyWronskian] at h0
      have hxpos : 0 < x := hJpos hxJ
      have hxS : x ∈ S := hScover s ((mem_posRoots (hW s)).2 ⟨hxpos, h0⟩)
      exact hJavoid x hxS hxJ
    have hZ_eval : ∀ z ∈ Z, z ∈ J ∧ ∑ i : Fin k, c i * (F i).eval z = 0 := fun z hz => by
      obtain ⟨hzJ, hzeval⟩ := hZ z hz
      refine ⟨hzJ, ?_⟩
      change (Polynomial.evalRingHom z) f = 0 at hzeval
      simpa only [f, map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C] using hzeval
    have hle := card_zeros_le_of_analyticWronskian_ne_zero hJopen hJconn
      (fun j t => (F j).eval t) (fun j => (polynomial_contDiff (F j)).contDiffOn)
      hW_ne c hc Z hZ_eval
    omega)
  have hident : (S.card + 1) * (k - 1) + S.card = k * (1 + S.card) - 1 := by
    cases k with
    | zero => omega
    | succ k' =>
      have : (S.card + 1) * k' + S.card = (k' + 1) * (1 + S.card) - 1 := by
        have h1 : (k' + 1) * (1 + S.card) = (S.card + 1) * k' + S.card + 1 := by ring
        omega
      simpa using this
  exact hbound.trans_eq hident

/-- Koiran–Portier–Tavenas Theorem 8 (Wronskian–Rolle positive root bound):
if every leading prefix Wronskian `W_s = prefixWronskian F s` is nonzero, then every nontrivial
linear combination `∑ c_i F_i` satisfies
`posRootsCard (∑ i, C (c i) * F i) ≤ k * (1 + ∑ s, posRootsCard (prefixWronskian F s)) - 1`. -/
theorem posRootsCard_linearComb_le_of_wronskian {k : ℕ} (hk : 1 ≤ k)
    (F : Fin k → ℝ[X]) (c : Fin k → ℝ)
    (hW : ∀ s : Fin k, prefixWronskian F s ≠ 0)
    (hc : ∃ i, c i ≠ 0) :
    posRootsCard (∑ i, C (c i) * F i) ≤
      k * (1 + ∑ s : Fin k, posRootsCard (prefixWronskian F s)) - 1 := by
  let S : Finset ℝ := Finset.univ.biUnion fun s : Fin k => posRoots (prefixWronskian F s)
  have hSpos : ∀ y ∈ S, 0 < y := fun y hy => by
    obtain ⟨s, _, hys⟩ := Finset.mem_biUnion.1 hy
    exact ((mem_posRoots (hW s)).1 hys).1
  have hScover : ∀ s : Fin k, posRoots (prefixWronskian F s) ⊆ S :=
    fun s => Finset.subset_biUnion_of_mem (fun s : Fin k => posRoots (prefixWronskian F s))
      (Finset.mem_univ s)
  have hScard : S.card ≤ ∑ s : Fin k, posRootsCard (prefixWronskian F s) :=
    Finset.card_biUnion_le
  have hcore := posRootsCard_linearComb_le_of_wronskian_cover hk F c hW hc S hSpos hScover
  exact hcore.trans (Nat.sub_le_sub_right (Nat.mul_le_mul_left k (Nat.add_le_add_left hScard 1)) 1)

/-- Corollary of KPT Theorem 8 for `ℝ`-linearly independent families, obtaining nonvanishing prefix
Wronskians directly from `Derivation.wronskian_ne_zero`. -/
theorem posRootsCard_linearComb_le_of_linearIndependent {k : ℕ} (hk : 1 ≤ k)
    {F : Fin k → ℝ[X]} (hF : LinearIndependent ℝ F) (c : Fin k → ℝ) (hc : ∃ i, c i ≠ 0) :
    posRootsCard (∑ i, C (c i) * F i) ≤
      k * (1 + ∑ s : Fin k, posRootsCard (prefixWronskian F s)) - 1 :=
  posRootsCard_linearComb_le_of_wronskian hk F c (prefixWronskian_ne_zero hF) hc

/-! ### Bounded Distinct Sparse Factors Real-`τ` Bound -/

/-- Derivative of a finite product of polynomials (Leibniz product rule). -/
private lemma derivative_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (g : ι → ℝ[X]) :
    (∏ i ∈ s, g i).derivative = ∑ j ∈ s, (∏ i ∈ s.erase j, g i) * (g j).derivative := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.derivative_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum, mul_comm (g a).derivative]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have haj : a ≠ j := fun h => ha (h ▸ hj)
    rw [Finset.erase_insert_of_ne haj,
      Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
    ring

/-- Factoring powers out of the `i`-th derivative of a power product `∏ ν, h ν ^ α ν`,
with explicit exponent-independent support bound `≤ ((u + 1) * r ^ u) ^ i`. -/
private lemma iterate_derivative_prod_pow_factor {u r : ℕ} (hr : 1 ≤ r)
    (h : Fin u → ℝ[X]) (hh : ∀ ν, (h ν).support.card ≤ r) (α : Fin u → ℕ) :
    ∀ i : ℕ, ∃ Q : ℝ[X],
      (Polynomial.derivative' (R := ℝ))^[i] (∏ ν : Fin u, h ν ^ α ν) =
        (∏ ν : Fin u, h ν ^ (α ν - i)) * Q ∧
      Q.support.card ≤ ((u + 1) * r ^ u) ^ i
  | 0 => ⟨1, by simp, by simpa using support_one_card_le⟩
  | i + 1 => by
    obtain ⟨Q, hQ_eq, hQ_supp⟩ := iterate_derivative_prod_pow_factor hr h hh α i
    let e : Fin u → ℕ := fun ν => if i < α ν then 1 else 0
    have he_add : ∀ ν : Fin u, α ν - i = (α ν - (i + 1)) + e ν := fun ν => by
      dsimp [e]; split_ifs <;> omega
    have hpow_split : ∀ ν : Fin u, h ν ^ (α ν - i) = h ν ^ (α ν - (i + 1)) * h ν ^ e ν :=
      fun ν => by rw [he_add ν, pow_add]
    have hhe_supp : ∀ ν : Fin u, (h ν ^ e ν).support.card ≤ r := fun ν => by
      dsimp [e]
      split_ifs
      · simpa using hh ν
      · simpa using support_one_card_le.trans hr
    let Q1 : ℝ[X] := ∑ μ : Fin u,
      C (((α μ - i : ℕ) : ℝ)) * (∏ ν ∈ Finset.univ.erase μ, h ν ^ e ν) * (h μ).derivative * Q
    let Q2 : ℝ[X] := (∏ ν : Fin u, h ν ^ e ν) * Q.derivative
    refine ⟨Q1 + Q2, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', Polynomial.derivative'_apply, hQ_eq,
        Polynomial.derivative_mul, mul_add]
      congr 1
      · rw [derivative_finset_prod, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        by_cases hμ : i < α μ
        · have hsub : α μ - i = (α μ - (i + 1)) + 1 := by omega
          have hderiv_pow : (h μ ^ (α μ - i)).derivative =
              C (((α μ - i : ℕ) : ℝ)) * h μ ^ (α μ - (i + 1)) * (h μ).derivative := by
            rw [Polynomial.derivative_pow, show α μ - i - 1 = α μ - (i + 1) by omega]
          rw [hderiv_pow]
          have hprod_eq : (∏ ν ∈ Finset.univ.erase μ, h ν ^ (α ν - i)) =
              (∏ ν ∈ Finset.univ.erase μ, h ν ^ (α ν - (i + 1))) *
                (∏ ν ∈ Finset.univ.erase μ, h ν ^ e ν) := by
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun ν _ => hpow_split ν
          rw [hprod_eq,
            ← Finset.mul_prod_erase Finset.univ
              (fun ν => h ν ^ (α ν - (i + 1))) (Finset.mem_univ μ)]
          ring
        · have h0 : α μ - i = 0 := by omega
          simp [h0]
      · have hprod_all : (∏ ν : Fin u, h ν ^ (α ν - i)) =
            (∏ ν : Fin u, h ν ^ (α ν - (i + 1))) * (∏ ν : Fin u, h ν ^ e ν) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun ν _ => hpow_split ν
        rw [hprod_all, mul_assoc]
    · have hQ1_supp : Q1.support.card ≤ u * r ^ u * Q.support.card := by
        calc
          Q1.support.card ≤ ∑ μ : Fin u,
              (C (((α μ - i : ℕ) : ℝ)) * (∏ ν ∈ Finset.univ.erase μ, h ν ^ e ν) *
                (h μ).derivative * Q).support.card := support_sum_card_le _ _
          _ ≤ ∑ _μ : Fin u, (r ^ u * Q.support.card) := by
            refine Finset.sum_le_sum fun μ _ => ?_
            have h1 : (C (((α μ - i : ℕ) : ℝ)) * (∏ ν ∈ Finset.univ.erase μ, h ν ^ e ν) *
                (h μ).derivative * Q).support.card ≤
                ((C (((α μ - i : ℕ) : ℝ)) * (∏ ν ∈ Finset.univ.erase μ, h ν ^ e ν)) *
                  (h μ).derivative).support.card * Q.support.card :=
              Polynomial.card_support_mul_le
            have h2 : ((C (((α μ - i : ℕ) : ℝ)) * (∏ ν ∈ Finset.univ.erase μ, h ν ^ e ν)) *
                (h μ).derivative).support.card ≤
                (∏ ν ∈ Finset.univ.erase μ, h ν ^ e ν).support.card *
                  (h μ).derivative.support.card :=
              (Polynomial.card_support_mul_le).trans
                (Nat.mul_le_mul_right _ (support_C_mul_card_le _ _))
            have h3 : (∏ ν ∈ Finset.univ.erase μ, h ν ^ e ν).support.card ≤ r ^ (u - 1) := by
              calc
                (∏ ν ∈ Finset.univ.erase μ, h ν ^ e ν).support.card
                    ≤ ∏ ν ∈ Finset.univ.erase μ, (h ν ^ e ν).support.card :=
                  support_prod_card_le _ _
                _ ≤ ∏ _ν ∈ Finset.univ.erase μ, r :=
                  Finset.prod_le_prod fun ν _ => hhe_supp ν
                _ = r ^ (u - 1) := by simp
            have h4 : (h μ).derivative.support.card ≤ r :=
              (support_derivative_card_le (h μ)).trans (hh μ)
            have hu1 : 1 ≤ u := Nat.pos_of_ne_zero (Fin.pos μ).ne'
            have hrpow : r ^ (u - 1) * r = r ^ u := by
              rw [← pow_succ, Nat.sub_add_cancel hu1]
            have h234 : ((C (((α μ - i : ℕ) : ℝ)) * (∏ ν ∈ Finset.univ.erase μ, h ν ^ e ν)) *
                (h μ).derivative).support.card ≤ r ^ u := by
              calc
                _ ≤ r ^ (u - 1) * r := h2.trans (Nat.mul_le_mul h3 h4)
                _ = r ^ u := hrpow
            exact h1.trans (Nat.mul_le_mul_right _ h234)
          _ = u * (r ^ u * Q.support.card) := by simp
          _ = u * r ^ u * Q.support.card := by ring
      have hQ2_supp : Q2.support.card ≤ r ^ u * Q.support.card := by
        have h1 : (∏ ν : Fin u, h ν ^ e ν).support.card ≤ r ^ u := by
          calc
            (∏ ν : Fin u, h ν ^ e ν).support.card
                ≤ ∏ ν : Fin u, (h ν ^ e ν).support.card := support_prod_card_le _ _
            _ ≤ ∏ _ν : Fin u, r := Finset.prod_le_prod fun ν _ => hhe_supp ν
            _ = r ^ u := by simp
        exact (Polynomial.card_support_mul_le).trans
          (Nat.mul_le_mul h1 (support_derivative_card_le Q))
      calc
        (Q1 + Q2).support.card ≤ Q1.support.card + Q2.support.card := support_add_card_le Q1 Q2
        _ ≤ u * r ^ u * Q.support.card + r ^ u * Q.support.card := Nat.add_le_add hQ1_supp hQ2_supp
        _ = (u + 1) * r ^ u * Q.support.card := by ring
        _ ≤ (u + 1) * r ^ u * ((u + 1) * r ^ u) ^ i := Nat.mul_le_mul_left _ hQ_supp
        _ = ((u + 1) * r ^ u) ^ (i + 1) := by rw [pow_succ']

/-- Factoring common base-factor powers out of `polyWronskian` for `s` power products of `u`
distinct `r`-sparse polynomials, leaving a residual factor `R` whose support cardinality is
bounded solely in terms of `(s, u, r)` (independent of all exponents `α`). -/
private lemma polyWronskian_prod_pow_factor {s u r : ℕ} (hr : 1 ≤ r)
    (h : Fin u → ℝ[X]) (hh : ∀ ν, (h ν).support.card ≤ r) (α : Fin s → Fin u → ℕ) :
    ∃ R : ℝ[X],
      polyWronskian (fun j : Fin s => ∏ ν : Fin u, h ν ^ α j ν) =
        (∏ j : Fin s, ∏ ν : Fin u, h ν ^ (α j ν - (s - 1))) * R ∧
      R.support.card ≤
        s.factorial * (u + 1) ^ (s * (s - 1) / 2) * r ^ (u * s * (s - 1)) := by
  have hex : ∀ (i j : Fin s), ∃ Q : ℝ[X],
      (Polynomial.derivative' (R := ℝ))^[i.val] (∏ ν : Fin u, h ν ^ α j ν) =
        (∏ ν : Fin u, h ν ^ (α j ν - i.val)) * Q ∧
      Q.support.card ≤ ((u + 1) * r ^ u) ^ i.val := fun i j =>
    iterate_derivative_prod_pow_factor hr h hh (α j) i.val
  choose Q hQ_eq hQ_supp using hex
  let d : Fin s → Fin s → Fin u → ℕ := fun i j ν =>
    (α j ν - i.val) - (α j ν - (s - 1))
  let M : Matrix (Fin s) (Fin s) ℝ[X] := Matrix.of fun i j =>
    (∏ ν : Fin u, h ν ^ d i j ν) * Q i j
  let colFac : Fin s → ℝ[X] := fun j => ∏ ν : Fin u, h ν ^ (α j ν - (s - 1))
  have hW_eq : polyWronskian (fun j : Fin s => ∏ ν : Fin u, h ν ^ α j ν) =
      (∏ j : Fin s, colFac j) * M.det := by
    rw [polyWronskian, Derivation.wronskian]
    have hmat : (Polynomial.derivative' (R := ℝ)).wronskianMatrix
        (fun j : Fin s => ∏ ν : Fin u, h ν ^ α j ν) =
        Matrix.of (fun i j => colFac j * M i j) := by
      refine Matrix.ext fun i j => ?_
      simp only [Derivation.wronskianMatrix, Matrix.of_apply, hQ_eq i j, colFac, M]
      rw [← mul_assoc]
      refine congrArg (· * Q i j) ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ν _ => ?_
      rw [← pow_add]
      congr 1
      dsimp [d]
      have hi : i.val ≤ s - 1 := by omega
      omega
    rw [hmat, Matrix.det_mul_row]
  have hM_entry_supp : ∀ i j : Fin s,
      (M i j).support.card ≤ (u + 1) ^ i.val * r ^ (u * (s - 1)) := by
    intro i j
    have hd_le : ∀ ν : Fin u, d i j ν ≤ (s - 1) - i.val := fun ν => by
      dsimp [d]; omega
    have hprod_d : (∏ ν : Fin u, h ν ^ d i j ν).support.card ≤ r ^ (u * ((s - 1) - i.val)) := by
      calc
        (∏ ν : Fin u, h ν ^ d i j ν).support.card
            ≤ ∏ ν : Fin u, (h ν ^ d i j ν).support.card := support_prod_card_le _ _
        _ ≤ ∏ ν : Fin u, r ^ ((s - 1) - i.val) := by
          refine Finset.prod_le_prod fun ν _ => ?_
          exact (support_pow_card_le (h ν) _).trans
            ((Nat.pow_le_pow_left (hh ν) _).trans (Nat.pow_le_pow_right hr (hd_le ν)))
        _ = (r ^ ((s - 1) - i.val)) ^ u := by simp
        _ = r ^ (u * ((s - 1) - i.val)) := by rw [← pow_mul, mul_comm]
    have hQ_s : (Q i j).support.card ≤ (u + 1) ^ i.val * r ^ (u * i.val) := by
      simpa [mul_pow, pow_mul] using hQ_supp i j
    have hadd_exp : u * ((s - 1) - i.val) + u * i.val = u * (s - 1) := by
      have hi : i.val ≤ s - 1 := by omega
      have h1 : (s - 1) - i.val + i.val = s - 1 := Nat.sub_add_cancel hi
      calc
        u * ((s - 1) - i.val) + u * i.val = u * (((s - 1) - i.val) + i.val) := by ring
        _ = u * (s - 1) := by rw [h1]
    calc
      (M i j).support.card ≤ (∏ ν : Fin u, h ν ^ d i j ν).support.card * (Q i j).support.card :=
        Polynomial.card_support_mul_le
      _ ≤ r ^ (u * ((s - 1) - i.val)) * ((u + 1) ^ i.val * r ^ (u * i.val)) :=
        Nat.mul_le_mul hprod_d hQ_s
      _ = (u + 1) ^ i.val * (r ^ (u * ((s - 1) - i.val)) * r ^ (u * i.val)) := by ring
      _ = (u + 1) ^ i.val * r ^ (u * (s - 1)) := by rw [← pow_add, hadd_exp]
  have hsum_fin : (∑ i : Fin s, i.val) = s * (s - 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun x => x) s, Finset.sum_range_id]
  have hdet_supp : M.det.support.card ≤
      s.factorial * (u + 1) ^ (s * (s - 1) / 2) * r ^ (u * s * (s - 1)) := by
    rw [Matrix.det_apply']
    calc
      (∑ σ : Equiv.Perm (Fin s),
          (((Equiv.Perm.sign σ : ℤ) : ℝ[X]) * ∏ i : Fin s, M (σ i) i)).support.card
          ≤ ∑ σ : Equiv.Perm (Fin s),
              (((Equiv.Perm.sign σ : ℤ) : ℝ[X]) * ∏ i : Fin s, M (σ i) i).support.card :=
        support_sum_card_le _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin s),
          ((u + 1) ^ (s * (s - 1) / 2) * r ^ (u * s * (s - 1))) := by
        refine Finset.sum_le_sum fun σ _ => ?_
        have hsmul : (((Equiv.Perm.sign σ : ℤ) : ℝ[X]) * ∏ i : Fin s, M (σ i) i).support.card ≤
            (∏ i : Fin s, M (σ i) i).support.card := by
          have heq : (((Equiv.Perm.sign σ : ℤ) : ℝ[X]) * ∏ i : Fin s, M (σ i) i) =
              C ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin s, M (σ i) i := by
            simp
          rw [heq]
          exact support_C_mul_card_le _ _
        have hprod : (∏ i : Fin s, M (σ i) i).support.card ≤
            (u + 1) ^ (s * (s - 1) / 2) * r ^ (u * s * (s - 1)) := by
          calc
            (∏ i : Fin s, M (σ i) i).support.card
                ≤ ∏ i : Fin s, (M (σ i) i).support.card := support_prod_card_le _ _
            _ ≤ ∏ i : Fin s, ((u + 1) ^ (σ i).val * r ^ (u * (s - 1))) :=
              Finset.prod_le_prod fun i _ => hM_entry_supp (σ i) i
            _ = (∏ i : Fin s, (u + 1) ^ (σ i).val) * (∏ _i : Fin s, r ^ (u * (s - 1))) :=
              Finset.prod_mul_distrib
            _ = (u + 1) ^ (∑ i : Fin s, (σ i).val) * (r ^ (u * (s - 1))) ^ s := by
              rw [Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            _ = (u + 1) ^ (s * (s - 1) / 2) * r ^ (u * s * (s - 1)) := by
              rw [Equiv.sum_comp σ (fun i : Fin s => i.val), hsum_fin, ← pow_mul]
              congr 2; ring
        exact hsmul.trans hprod
      _ = Fintype.card (Equiv.Perm (Fin s)) *
          ((u + 1) ^ (s * (s - 1) / 2) * r ^ (u * s * (s - 1))) := by simp
      _ = s.factorial * (u + 1) ^ (s * (s - 1) / 2) * r ^ (u * s * (s - 1)) := by
        rw [Fintype.card_perm, Fintype.card_fin]; ring
  exact ⟨M.det, hW_eq, hdet_supp⟩

/-- Explicit exponent-independent upper bound on positive roots of a `k`-term linear combination of
power products of `u` distinct `r`-sparse polynomials. -/
def boundedFactorPosBound (k u r : ℕ) : ℕ :=
  k * (1 + u * (r - 1) +
    ∑ s ∈ Finset.Icc 1 k,
      (s.factorial * (u + 1) ^ (s * (s - 1) / 2) * r ^ (u * s * (s - 1)) - 1)) - 1

/-- Explicit exponent-independent upper bound on distinct real roots of a `k`-term linear
combination of power products of `u` distinct `r`-sparse polynomials. -/
def boundedFactorRealBound (k u r : ℕ) : ℕ :=
  2 * boundedFactorPosBound k u r + 1

/-- `boundedFactorPosBound` is monotone in the top fan-in `k`. -/
theorem boundedFactorPosBound_mono_k {k₁ k₂ u r : ℕ} (hk : k₁ ≤ k₂) :
    boundedFactorPosBound k₁ u r ≤ boundedFactorPosBound k₂ u r := by
  unfold boundedFactorPosBound
  have hsum : (∑ s ∈ Finset.Icc 1 k₁,
      (s.factorial * (u + 1) ^ (s * (s - 1) / 2) * r ^ (u * s * (s - 1)) - 1)) ≤
      ∑ s ∈ Finset.Icc 1 k₂,
      (s.factorial * (u + 1) ^ (s * (s - 1) / 2) * r ^ (u * s * (s - 1)) - 1) :=
    Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hk)
  exact Nat.sub_le_sub_right (Nat.mul_le_mul hk (Nat.add_le_add_left hsum _)) 1

/-- Extracting a minimal (hence `ℝ`-linearly independent) subcollection spanning a nonzero linear
combination `f = ∑ i, C (c i) * F i`. -/
private lemma exists_linearIndependent_subcomb {k : ℕ} (F : Fin k → ℝ[X]) (c : Fin k → ℝ)
    (hf : ∑ i : Fin k, C (c i) * F i ≠ 0) :
    ∃ (k' : ℕ) (ι : Fin k' → Fin k) (c' : Fin k' → ℝ),
      1 ≤ k' ∧ k' ≤ k ∧ LinearIndependent ℝ (F ∘ ι) ∧ (∃ j, c' j ≠ 0) ∧
      ∑ i : Fin k, C (c i) * F i = ∑ j : Fin k', C (c' j) * F (ι j) := by
  classical
  let f : ℝ[X] := ∑ i : Fin k, C (c i) * F i
  let P : ℕ → Prop := fun n => ∃ S : Finset (Fin k), S.card = n ∧
    ∃ d : Fin k → ℝ, f = ∑ i ∈ S, C (d i) * F i
  have hP : ∃ n, P n := ⟨k, Finset.univ, by simp, c, rfl⟩
  set m : ℕ := Nat.find hP
  obtain ⟨S, hScard, d, hfS⟩ := Nat.find_spec hP
  have hScard' : S.card = m := hScard
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hS0 : S = ∅ := Finset.card_eq_zero.1 (by omega)
    rw [hS0, Finset.sum_empty] at hfS
    exact hf hfS
  have hm_le : m ≤ k := by
    rw [← hScard']
    exact (Finset.card_le_univ S).trans (by simp)
  let e : Fin m ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard'])).symm
  let ι : Fin m → Fin k := fun j => (e j).val
  let c' : Fin m → ℝ := fun j => d (ι j)
  have hf_eq : f = ∑ j : Fin m, C (c' j) * F (ι j) := by
    rw [hfS]
    symm
    calc
      ∑ j : Fin m, C (c' j) * F (ι j)
          = ∑ x : S, C (d x.val) * F x.val :=
        Fintype.sum_equiv e _ (fun x : S => C (d x.val) * F x.val) fun j => rfl
      _ = ∑ i ∈ S, C (d i) * F i := Finset.sum_coe_sort S (fun i => C (d i) * F i)
  have hli : LinearIndependent ℝ (F ∘ ι) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hne
    have hex : ∃ j₀ : Fin m, g j₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne hall
    obtain ⟨j₀, hj₀⟩ := hex
    let i₀ : Fin k := ι j₀
    have hi₀_mem : i₀ ∈ S := (e j₀).property
    have hF_i₀ : F i₀ = ∑ j ∈ Finset.univ.erase j₀, C (-(g j / g j₀)) * F (ι j) := by
      have hsplit : g j₀ • F i₀ + ∑ j ∈ Finset.univ.erase j₀, g j • F (ι j) = 0 := by
        simpa only [Function.comp_apply, i₀] using
          (Finset.add_sum_erase Finset.univ (fun j => g j • (F ∘ ι) j) (Finset.mem_univ j₀)).trans
            hg
      have h1 : C (g j₀) * F i₀ = -(∑ j ∈ Finset.univ.erase j₀, C (g j) * F (ι j)) := by
        simp only [Polynomial.smul_eq_C_mul] at hsplit
        exact eq_neg_of_add_eq_zero_left hsplit
      calc
        F i₀ = C (g j₀)⁻¹ * (C (g j₀) * F i₀) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hj₀, map_one, one_mul]
        _ = C (g j₀)⁻¹ * -(∑ j ∈ Finset.univ.erase j₀, C (g j) * F (ι j)) := by rw [h1]
        _ = ∑ j ∈ Finset.univ.erase j₀, C (-(g j / g j₀)) * F (ι j) := by
          rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← mul_assoc, ← map_mul, ← neg_mul, ← map_neg]
          congr 2
          ring
    -- Substitute into f = ∑ j, C (c' j) * F (ι j) to get a representation over S.erase i₀
    let d' : Fin k → ℝ := fun i =>
      if h : i ∈ S then
        let j := e.symm ⟨i, h⟩
        c' j + c' j₀ * (-(g j / g j₀))
      else 0
    have hf_smaller : f = ∑ i ∈ S.erase i₀, C (d' i) * F i := by
      have h1 : f = C (c' j₀) * F i₀ + ∑ j ∈ Finset.univ.erase j₀, C (c' j) * F (ι j) := by
        rw [hf_eq, ← Finset.add_sum_erase Finset.univ (fun j => C (c' j) * F (ι j))
          (Finset.mem_univ j₀)]
      rw [h1, hF_i₀, Finset.mul_sum, ← Finset.sum_add_distrib]
      symm
      refine Finset.sum_bij (fun i hi => e.symm ⟨i, Finset.mem_of_mem_erase hi⟩) ?_ ?_ ?_ ?_
      · intro i hi
        refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩
        intro heq
        have hi_eq : (⟨i, Finset.mem_of_mem_erase hi⟩ : S) = e j₀ := by
          simpa using congrArg e heq
        exact (Finset.ne_of_mem_erase hi) (congrArg Subtype.val hi_eq)
      · intro i₁ hi₁ i₂ hi₂ heq
        have hsub : (⟨i₁, Finset.mem_of_mem_erase hi₁⟩ : S) = ⟨i₂, Finset.mem_of_mem_erase hi₂⟩ :=
          e.symm.injective heq
        exact congrArg Subtype.val hsub
      · intro j hj
        have hne_j : j ≠ j₀ := Finset.ne_of_mem_erase hj
        refine ⟨ι j, Finset.mem_erase.2 ⟨?_, (e j).property⟩, ?_⟩
        · intro heq
          exact hne_j (e.injective (Subtype.ext heq))
        · simp [ι]
      · intro i hi
        have hiS : i ∈ S := Finset.mem_of_mem_erase hi
        have hι : ι (e.symm ⟨i, hiS⟩) = i := by simp [ι]
        dsimp [d']
        simp only [hiS, ↓reduceDIte, hι, map_add, map_mul]
        ring
    have hlt_m : (S.erase i₀).card < m := by
      rw [Finset.card_erase_of_mem hi₀_mem, hScard]
      omega
    exact Nat.find_min hP hlt_m ⟨S.erase i₀, rfl, d', hf_smaller⟩
  have hc'_ne : ∃ j, c' j ≠ 0 := by
    by_contra hall
    push Not at hall
    have hf0 : f = 0 := by
      rw [hf_eq]
      exact Finset.sum_eq_zero fun j _ => by simp [hall j]
    exact hf hf0
  exact ⟨m, ι, c', hm_pos, hm_le, hli, hc'_ne, hf_eq⟩

/-- Koiran–Portier–Tavenas positive-root bound for bounded distinct sparse factors:
any nonzero linear combination `∑_{i=1}^k c_i ∏_{ν=1}^u h_ν^{α_{i,ν}}` with `r`-sparse base
factors `h_ν` has at most `boundedFactorPosBound k u r` distinct positive real roots,
**completely independent of the exponents `α`**. -/
theorem posRootsCard_le_of_boundedDistinctSparseFactors {k u r : ℕ} (hr : 1 ≤ r)
    (h : Fin u → ℝ[X]) (hh : ∀ ν, (h ν).support.card ≤ r)
    (α : Fin k → Fin u → ℕ) (c : Fin k → ℝ)
    (hf : ∑ i : Fin k, C (c i) * ∏ ν : Fin u, h ν ^ α i ν ≠ 0) :
    posRootsCard (∑ i : Fin k, C (c i) * ∏ ν : Fin u, h ν ^ α i ν) ≤
      boundedFactorPosBound k u r := by
  let F : Fin k → ℝ[X] := fun i => ∏ ν : Fin u, h ν ^ α i ν
  obtain ⟨k', ι, c', hk'_pos, hk'_le, hli, hc'_ne, hf_eq⟩ :=
    exists_linearIndependent_subcomb F c hf
  let F' : Fin k' → ℝ[X] := F ∘ ι
  have hW_ne : ∀ s : Fin k', prefixWronskian F' s ≠ 0 := prefixWronskian_ne_zero hli
  -- For each s : Fin k', factor prefixWronskian F' s = base powers * R_s
  have hfac : ∀ s : Fin k', ∃ R : ℝ[X],
      prefixWronskian F' s =
        (∏ j : Fin (s.val + 1), ∏ ν : Fin u, h ν ^ (α (ι ⟨j.val, by omega⟩) ν - s.val)) * R ∧
      R.support.card ≤
        (s.val + 1).factorial * (u + 1) ^ ((s.val + 1) * s.val / 2) *
          r ^ (u * (s.val + 1) * s.val) := fun s => by
    simpa [prefixWronskian, F', F] using
      polyWronskian_prod_pow_factor hr h hh (fun j : Fin (s.val + 1) => α (ι ⟨j.val, by omega⟩))
  choose R hR_eq hR_supp using hfac
  let S_h : Finset ℝ := Finset.univ.biUnion fun ν : Fin u => posRoots (h ν)
  let S_R : Finset ℝ := Finset.univ.biUnion fun s : Fin k' => posRoots (R s)
  let S : Finset ℝ := S_h ∪ S_R
  have hSpos : ∀ y ∈ S, 0 < y := fun y hy => by
    rcases Finset.mem_union.1 hy with hyh | hyR
    · obtain ⟨ν, _, hyν⟩ := Finset.mem_biUnion.1 hyh
      exact (Finset.mem_filter.1 hyν).2
    · obtain ⟨s, _, hys⟩ := Finset.mem_biUnion.1 hyR
      exact (Finset.mem_filter.1 hys).2
  have hScover : ∀ s : Fin k', posRoots (prefixWronskian F' s) ⊆ S := by
    intro s x hx
    obtain ⟨hxpos, hxeval⟩ := (mem_posRoots (hW_ne s)).1 hx
    have hRs_ne : R s ≠ 0 := right_ne_zero_of_mul (hR_eq s ▸ hW_ne s)
    rw [hR_eq s, Polynomial.eval_mul, mul_eq_zero] at hxeval
    rcases hxeval with hbase | hR0
    · refine Finset.mem_union_left _ ?_
      rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hbase
      obtain ⟨j, _, hj0⟩ := hbase
      rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hj0
      obtain ⟨ν, _, hν0⟩ := hj0
      rw [Polynomial.eval_pow, pow_eq_zero_iff'] at hν0
      have hν_ne : h ν ≠ 0 := by
        intro h0
        have hW0 : prefixWronskian F' s = 0 := by
          rw [hR_eq s]
          refine mul_eq_zero_of_left ?_ _
          refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
          refine Finset.prod_eq_zero (Finset.mem_univ ν) ?_
          rw [h0, zero_pow hν0.2]
        exact hW_ne s hW0
      exact Finset.mem_biUnion.2 ⟨ν, Finset.mem_univ ν, (mem_posRoots hν_ne).2 ⟨hxpos, hν0.1⟩⟩
    · exact Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨s, Finset.mem_univ s, (mem_posRoots hRs_ne).2 ⟨hxpos, hR0⟩⟩)
  have hSh_card : S_h.card ≤ u * (r - 1) := by
    calc
      S_h.card ≤ ∑ ν : Fin u, posRootsCard (h ν) := Finset.card_biUnion_le
      _ ≤ ∑ _ν : Fin u, (r - 1) := by
        refine Finset.sum_le_sum fun ν _ => ?_
        by_cases h0 : h ν = 0
        · simp [h0]
        · exact (posRootsCard_le_support_card_sub_one h0).trans (Nat.sub_le_sub_right (hh ν) 1)
      _ = u * (r - 1) := by simp
  have hSR_card : S_R.card ≤ ∑ s ∈ Finset.Icc 1 k',
      (s.factorial * (u + 1) ^ (s * (s - 1) / 2) * r ^ (u * s * (s - 1)) - 1) := by
    calc
      S_R.card ≤ ∑ s : Fin k', posRootsCard (R s) := Finset.card_biUnion_le
      _ ≤ ∑ s : Fin k', ((s.val + 1).factorial * (u + 1) ^ ((s.val + 1) * s.val / 2) *
            r ^ (u * (s.val + 1) * s.val) - 1) := by
        refine Finset.sum_le_sum fun s _ => ?_
        have hRs_ne : R s ≠ 0 := right_ne_zero_of_mul (hR_eq s ▸ hW_ne s)
        exact (posRootsCard_le_support_card_sub_one hRs_ne).trans
          (Nat.sub_le_sub_right (hR_supp s) 1)
      _ = ∑ s ∈ Finset.Icc 1 k',
            (s.factorial * (u + 1) ^ (s * (s - 1) / 2) * r ^ (u * s * (s - 1)) - 1) := by
        refine Finset.sum_bij (fun s _ => s.val + 1) ?_ ?_ ?_ ?_
        · intro s _; simp only [Finset.mem_Icc]; omega
        · intro s₁ _ s₂ _ heq; exact Fin.ext (by omega)
        · intro t ht
          simp only [Finset.mem_Icc] at ht
          exact ⟨⟨t - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
        · intro s _; simp
  have hS_card : S.card ≤ u * (r - 1) + ∑ s ∈ Finset.Icc 1 k',
      (s.factorial * (u + 1) ^ (s * (s - 1) / 2) * r ^ (u * s * (s - 1)) - 1) :=
    (Finset.card_union_le S_h S_R).trans (Nat.add_le_add hSh_card hSR_card)
  have hcore := posRootsCard_linearComb_le_of_wronskian_cover hk'_pos F' c' hW_ne hc'_ne S
    hSpos hScover
  have hle_k' : posRootsCard (∑ i : Fin k, C (c i) * F i) ≤ boundedFactorPosBound k' u r := by
    rw [hf_eq]
    refine hcore.trans ?_
    unfold boundedFactorPosBound
    have hmul : k' * (1 + S.card) ≤ k' * (1 + u * (r - 1) +
        ∑ s ∈ Finset.Icc 1 k',
          (s.factorial * (u + 1) ^ (s * (s - 1) / 2) * r ^ (u * s * (s - 1)) - 1)) := by
      refine Nat.mul_le_mul_left k' ?_
      omega
    exact Nat.sub_le_sub_right hmul 1
  exact hle_k'.trans (boundedFactorPosBound_mono_k hk'_le)

/-- Koiran–Portier–Tavenas real-root bound for bounded distinct sparse factors:
any nonzero linear combination `∑_{i=1}^k c_i ∏_{ν=1}^u h_ν^{α_{i,ν}}` with `r`-sparse base
factors `h_ν` has at most `boundedFactorRealBound k u r` distinct real roots,
**independent of the exponents `α`**. For every fixed `(k, u)`, this gives a polynomial-in-`r`
real-root bound independent of the exponents `α` (the bounded-`(k, u)` case of Koiran's real
`τ`-conjecture; dependence on `(k, u)` is superpolynomial). -/
theorem realRoots_le_of_boundedDistinctSparseFactors {k u r : ℕ} (hr : 1 ≤ r)
    (h : Fin u → ℝ[X]) (hh : ∀ ν, (h ν).support.card ≤ r)
    (α : Fin k → Fin u → ℕ) (c : Fin k → ℝ)
    (hf : ∑ i : Fin k, C (c i) * ∏ ν : Fin u, h ν ^ α i ν ≠ 0) :
    realRootsCard (∑ i : Fin k, C (c i) * ∏ ν : Fin u, h ν ^ α i ν) ≤
      boundedFactorRealBound k u r := by
  let f : ℝ[X] := ∑ i : Fin k, C (c i) * ∏ ν : Fin u, h ν ^ α i ν
  have hfneg : f.comp (-X) ≠ 0 := comp_neg_X_ne_zero hf
  have hcomp_eq : f.comp (-X) =
      ∑ i : Fin k, C (c i) * ∏ ν : Fin u, ((h ν).comp (-X)) ^ α i ν := by
    simp [f, Polynomial.sum_comp, Polynomial.prod_comp, Polynomial.mul_comp, Polynomial.pow_comp]
  have hpos1 : posRootsCard f ≤ boundedFactorPosBound k u r :=
    posRootsCard_le_of_boundedDistinctSparseFactors hr h hh α c hf
  have hpos2 : posRootsCard (f.comp (-X)) ≤ boundedFactorPosBound k u r := by
    rw [hcomp_eq] at hfneg ⊢
    exact posRootsCard_le_of_boundedDistinctSparseFactors hr
      (fun ν => (h ν).comp (-X)) (fun ν => (support_comp_neg_X_card_le (h ν)).trans (hh ν))
      α c hfneg
  have htot : realRootsCard f ≤ posRootsCard f + posRootsCard (f.comp (-X)) + 1 :=
    realRootsCard_le_pos_add_neg_add_one hf
  change realRootsCard f ≤ boundedFactorRealBound k u r
  unfold boundedFactorRealBound
  omega

end WronskianRolle

end Polynomial.SPS
