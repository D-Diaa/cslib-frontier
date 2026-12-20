/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.RamificationInertia.Inertia

import CslibFrontier.Foundations.NumberTheory.DedekindZeta.IdealNormSeries
import CslibFrontier.Foundations.NumberTheory.DedekindZeta.PrimeIdealFactorization
import CslibFrontier.Foundations.NumberTheory.DedekindZeta.WeightedIdealEulerProducts
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Logarithmic Derivative, `[K : ℚ]` Comparison, and `3-4-1` Engine for `dedekindZeta`

Defines the ideal von Mangoldt function `vonMangoldtIdeal` (`Λ_K`) on integral ideals of a number
field `K`, derives the logarithmic derivative `-ζ_K'(s) / ζ_K(s)` as an ideal Dirichlet series and
a double series over height-one prime ideals and prime powers for `1 < s.re`, establishes `[K : ℚ]`
comparison bounds against `riemannZeta` and `-ζ'/ζ`, proves both the real-part
logarithmic-derivative and magnitude `3-4-1` trigonometric positivity inequalities, and provides a
conditional boundary non-vanishing theorem on `s.re = 1` (`s ≠ 1`) for any holomorphic extension `Z`
of `NumberField.dedekindZeta K` with at most a simple pole at `s = 1`.

## Main definitions

* `Cslib.ForMathlib.NumberTheory.DedekindZeta.vonMangoldtIdeal`: ideal von Mangoldt function
  `Λ_K(I)`, equal to `Real.log (Ideal.absNorm P)` when `I = P ^ k` for a prime ideal `P` and
  `0 < k`, and `0` otherwise.

## Main results

* `Cslib.ForMathlib.NumberTheory.DedekindZeta.tsum_vonMangoldtIdeal_dvd`: divisor sum identity
  `∑' I : {I : Ideal (𝓞 K) // I ∣ J}, vonMangoldtIdeal K I = Real.log (Ideal.absNorm J)` for
  nonzero `J`.
* `Cslib.ForMathlib.NumberTheory.DedekindZeta.dedekindZeta_eq_exp_tsum_neg_log` and
  `Cslib.ForMathlib.NumberTheory.DedekindZeta.dedekindZeta_ne_zero_of_one_lt_re`: logarithmic Euler
  product and non-vanishing of `NumberField.dedekindZeta K s` on `1 < s.re`.
* `Cslib.ForMathlib.NumberTheory.DedekindZeta.logDeriv_dedekindZeta_eq_neg_tsum_vonMangoldtIdeal`
  and `Cslib.ForMathlib.NumberTheory.DedekindZeta.logDeriv_dedekindZeta_eq_neg_tsum_primePow`:
  ideal von Mangoldt and prime-power Dirichlet series for `ζ_K'(s) / ζ_K(s)` on `1 < s.re`
  (`[Landau1903]`, Part II, § 1 eq. (53) and § 2, pp. 667–668).
* `Cslib.ForMathlib.NumberTheory.DedekindZeta.norm_dedekindZeta_le_riemannZeta_pow` and
  `DedekindZeta.norm_logDeriv_dedekindZeta_le_neg_logDeriv_riemannZeta_mul`:
  domination by rational `ζ(s.re) ^ [K : ℚ]` and `(-ζ'/ζ(s.re)) * [K : ℚ]` for `1 < s.re`.
* `Cslib.ForMathlib.NumberTheory.DedekindZeta.re_neg_logDeriv_dedekindZeta_three_four_one_nonneg`
  and `Cslib.ForMathlib.NumberTheory.DedekindZeta.norm_dedekindZeta_three_four_one`: `3-4-1`
  trigonometric positivity for `-ζ_K'/ζ_K` (`[Kadiri2012]`, § 2.1.1, eqs. (2.3)–(2.6), pp. 4–5,
  with `κ = 0` and `2(1 + cos θ)^2 = 3 + 4 cos θ + cos(2θ)`) and for `‖ζ_K‖` (number-field
  counterpart of `[Landau1903]`, Part I, § 1, pp. 648–649).
* `Cslib.ForMathlib.NumberTheory.DedekindZeta.dedekindZeta_extension_ne_zero_of_re_eq_one`:
  conditional `s.re = 1`, `s ≠ 1` non-vanishing for any extension matching `dedekindZeta K` on
  `1 < s.re` with at most a simple pole at `s = 1` and differentiability on `{s.re = 1} \ {1}`.

## References

* E. Landau, *Neuer Beweis des Primzahlsatzes und Beweis des Primidealsatzes*, Math. Ann. 56
  (1903), 645–670 (`[Landau1903]`).
* H. Kadiri, *Explicit zero-free regions for Dedekind zeta functions*, Int. J. Number Theory 8
  (2012), 125–147 / `arXiv:1106.1868v1` (`[Kadiri2012]`).
-/

public section

namespace Cslib.ForMathlib.NumberTheory.DedekindZeta

open Filter Ideal IsDedekindDomain NumberField Topology
open scoped BigOperators

section VonMangoldtIdeal

private lemma one_lt_ideal_absNorm {K : Type*} [Field K] [NumberField K]
    (P : HeightOneSpectrum (𝓞 K)) : 1 < Ideal.absNorm P.asIdeal := by
  rw [Nat.one_lt_iff_ne_zero_and_ne_one, ne_eq, Ideal.absNorm_eq_zero_iff,
    ne_eq, Ideal.absNorm_eq_one_iff]
  exact ⟨P.ne_bot, P.isPrime.ne_top⟩

private lemma prime_ideal_eq_of_pow_eq_pow {R : Type*} [CommRing R] [IsDedekindDomain R]
    {P₁ P₂ : Ideal R} (hP₁ : Prime P₁) (hP₂ : Prime P₂) {k₁ k₂ : ℕ} (hk₁ : 0 < k₁)
    (heq : P₁ ^ k₁ = P₂ ^ k₂) : P₁ = P₂ := by
  have hm₁ : P₁.IsMaximal := (Ideal.isPrime_of_prime hP₁).isMaximal hP₁.ne_zero
  have hm₂ : P₂.IsMaximal := (Ideal.isPrime_of_prime hP₂).isMaximal hP₂.ne_zero
  have hle₁ : P₂ ^ k₂ ≤ P₁ := heq ▸ Ideal.pow_le_self hk₁.ne'
  have h12 : P₂ ≤ P₁ := (Ideal.isPrime_of_prime hP₁).le_of_pow_le hle₁
  exact (hm₂.eq_of_le hm₁.ne_top h12).symm

private lemma prime_and_exp_eq_of_pow_eq_pow {K : Type*} [Field K] [NumberField K]
    {P₁ P₂ : HeightOneSpectrum (𝓞 K)} {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (_hk₂ : 0 < k₂)
    (heq : P₁.asIdeal ^ k₁ = P₂.asIdeal ^ k₂) : P₁ = P₂ ∧ k₁ = k₂ := by
  have hP : P₁ = P₂ := HeightOneSpectrum.ext
    (prime_ideal_eq_of_pow_eq_pow P₁.prime P₂.prime hk₁ heq)
  subst hP
  refine ⟨rfl, ?_⟩
  have hnorm : (Ideal.absNorm P₁.asIdeal) ^ k₁ = (Ideal.absNorm P₁.asIdeal) ^ k₂ := by
    simpa only [map_pow] using congrArg Ideal.absNorm heq
  exact Nat.pow_right_injective (one_lt_ideal_absNorm P₁) hnorm

open Classical in
/-- The ideal von Mangoldt function `Λ_K(I)` on integral ideals `I : Ideal (𝓞 K)` of a number
field `K`: equals `Real.log (Ideal.absNorm P)` when `I = P ^ k` for a prime ideal `P` and `0 < k`,
and `0` otherwise. -/
noncomputable def vonMangoldtIdeal (K : Type*) [Field K] [NumberField K] (I : Ideal (𝓞 K)) :
    ℝ :=
  if h : IsPrimePow I then Real.log (Ideal.absNorm h.choose) else 0

@[simp]
theorem vonMangoldtIdeal_bot (K : Type*) [Field K] [NumberField K] :
    vonMangoldtIdeal K ⊥ = 0 := by
  classical
  rw [vonMangoldtIdeal]
  split_ifs with h
  · exact False.elim (not_isPrimePow_zero (R := Ideal (𝓞 K)) h)
  · rfl

@[simp]
theorem vonMangoldtIdeal_top (K : Type*) [Field K] [NumberField K] :
    vonMangoldtIdeal K ⊤ = 0 := by
  classical
  have h1 : ¬ IsPrimePow (1 : Ideal (𝓞 K)) := not_isPrimePow_one
  rw [Ideal.one_eq_top] at h1
  simp [vonMangoldtIdeal, h1]

theorem vonMangoldtIdeal_pow_of_prime (K : Type*) [Field K] [NumberField K]
    {P : Ideal (𝓞 K)} (hP : Prime P) {k : ℕ} (hk : 0 < k) :
    vonMangoldtIdeal K (P ^ k) = Real.log (Ideal.absNorm P) := by
  classical
  rw [vonMangoldtIdeal]
  split_ifs with h
  · obtain ⟨k', hP', hk', heq⟩ := h.choose_spec
    rw [prime_ideal_eq_of_pow_eq_pow hP' hP hk' heq]
  · exact False.elim (h ⟨P, k, hP, hk, rfl⟩)

@[simp]
theorem vonMangoldtIdeal_nonneg (K : Type*) [Field K] [NumberField K] (I : Ideal (𝓞 K)) :
    0 ≤ vonMangoldtIdeal K I := by
  classical
  rw [vonMangoldtIdeal]
  split_ifs with h
  · obtain ⟨_, hP', _, _⟩ := h.choose_spec
    have hpos : 0 < Ideal.absNorm h.choose := Ideal.absNorm_pos_of_nonZeroDivisors
      ⟨h.choose, mem_nonZeroDivisors_of_ne_zero hP'.ne_zero⟩
    exact Real.log_nonneg (Nat.one_le_cast.mpr hpos)
  · rfl

theorem vonMangoldtIdeal_eq_zero_iff (K : Type*) [Field K] [NumberField K] {I : Ideal (𝓞 K)} :
    vonMangoldtIdeal K I = 0 ↔ ¬ IsPrimePow I := by
  constructor
  · intro h hpp
    obtain ⟨P, k, hP, hk, rfl⟩ := hpp
    rw [vonMangoldtIdeal_pow_of_prime K hP hk] at h
    have hgt1 : 1 < Ideal.absNorm P := by
      rw [Nat.one_lt_iff_ne_zero_and_ne_one, ne_eq, Ideal.absNorm_eq_zero_iff,
        ne_eq, Ideal.absNorm_eq_one_iff]
      exact ⟨hP.ne_zero, Ideal.IsPrime.ne_top (Ideal.isPrime_of_prime hP)⟩
    have hlog : 0 < Real.log (Ideal.absNorm P) := Real.log_pos (Nat.one_lt_cast.mpr hgt1)
    linarith
  · intro h
    classical
    simp [vonMangoldtIdeal, h]

theorem vonMangoldtIdeal_le_log_absNorm (K : Type*) [Field K] [NumberField K]
    (I : Ideal (𝓞 K)) :
    vonMangoldtIdeal K I ≤ Real.log (Ideal.absNorm I) := by
  by_cases h : IsPrimePow I
  · obtain ⟨P, k, hP, hk, rfl⟩ := h
    rw [vonMangoldtIdeal_pow_of_prime K hP hk, map_pow]
    have hpos : 0 < Ideal.absNorm P := Ideal.absNorm_pos_of_nonZeroDivisors
      ⟨P, mem_nonZeroDivisors_of_ne_zero hP.ne_zero⟩
    refine Real.log_le_log (Nat.cast_pos.mpr hpos) ?_
    exact_mod_cast Nat.le_self_pow hk.ne' (Ideal.absNorm P)
  · rw [(vonMangoldtIdeal_eq_zero_iff K).mpr h]
    by_cases hI : I = ⊥
    · simp [hI]
    · have hpos : 0 < Ideal.absNorm I := Ideal.absNorm_pos_of_nonZeroDivisors
        ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩
      exact Real.log_nonneg (Nat.one_le_cast.mpr hpos)

open Classical in
private lemma idealPrimeFactors_pow_le_iff {R : Type*} [CommRing R] [IsDedekindDomain R]
    {J : {I : Ideal R // I ≠ ⊥}} (P : HeightOneSpectrum R) {k : ℕ} :
    P.asIdeal ^ k ∣ (J : Ideal R) ↔ k ≤ Multiset.count P (idealPrimeFactors J) := by
  have hPk : P.asIdeal ^ k ≠ ⊥ := pow_ne_zero k P.ne_bot
  let Pk : {I : Ideal R // I ≠ ⊥} := ⟨P.asIdeal ^ k, hPk⟩
  have hfac : idealPrimeFactors Pk = Multiset.replicate k P := by
    have hcoe : idealOfPrimeFactors (Multiset.replicate k P) = Pk := by
      apply Subtype.ext
      simp [Pk, idealOfPrimeFactors_coe]
    rw [← hcoe, idealPrimeFactors_idealOfPrimeFactors]
  constructor
  · intro hdvd
    obtain ⟨M, hM⟩ := hdvd
    have hM0 : M ≠ ⊥ := fun h ↦ J.property (by simp [hM, h])
    let M' : {I : Ideal R // I ≠ ⊥} := ⟨M, hM0⟩
    have hPk_coe : ((idealPrimeFactors Pk).map HeightOneSpectrum.asIdeal).prod = P.asIdeal ^ k := by
      rw [← idealOfPrimeFactors_coe]
      exact congrArg Subtype.val (idealOfPrimeFactors_idealPrimeFactors Pk)
    have hM'_coe : ((idealPrimeFactors M').map HeightOneSpectrum.asIdeal).prod = M := by
      rw [← idealOfPrimeFactors_coe]
      exact congrArg Subtype.val (idealOfPrimeFactors_idealPrimeFactors M')
    have hm : idealPrimeFactors J = idealPrimeFactors Pk + idealPrimeFactors M' := by
      have hmul : idealOfPrimeFactors (idealPrimeFactors Pk + idealPrimeFactors M') = J := by
        apply Subtype.ext
        rw [idealOfPrimeFactors_coe, Multiset.map_add, Multiset.prod_add, hPk_coe, hM'_coe]
        exact hM.symm
      rw [← hmul, idealPrimeFactors_idealOfPrimeFactors]
    rw [hm, hfac, Multiset.count_add, Multiset.count_replicate_self]
    exact Nat.le_add_right k _
  · intro hk
    have hle : Multiset.replicate k P ≤ idealPrimeFactors J := by
      refine Multiset.le_iff_count.mpr fun Q ↦ ?_
      by_cases hQ : Q = P
      · subst hQ
        simpa using hk
      · simp [Multiset.count_replicate, Ne.symm hQ]
    obtain ⟨m, hm⟩ := Multiset.le_iff_exists_add.mp hle
    refine ⟨(idealOfPrimeFactors m : Ideal R), ?_⟩
    have hJ_coe : (idealOfPrimeFactors (idealPrimeFactors J) : Ideal R) = J :=
      congrArg Subtype.val (idealOfPrimeFactors_idealPrimeFactors J)
    rw [← hJ_coe, hm, idealOfPrimeFactors_coe, Multiset.map_add, Multiset.prod_add,
      Multiset.map_replicate, Multiset.prod_replicate, ← idealOfPrimeFactors_coe]

open Classical in
private lemma absNorm_eq_prod_idealPrimeFactors {R : Type*} [CommRing R] [IsDedekindDomain R]
    (J : {I : Ideal R // I ≠ ⊥}) :
    Ideal.absNorm (J : Ideal R) =
      ∏ P ∈ (idealPrimeFactors J).toFinset,
        (Ideal.absNorm P.asIdeal) ^ (Multiset.count P (idealPrimeFactors J)) := by
  have hJ : (J : Ideal R) = ((idealPrimeFactors J).map HeightOneSpectrum.asIdeal).prod := by
    rw [← idealOfPrimeFactors_coe]
    exact (congrArg Subtype.val (idealOfPrimeFactors_idealPrimeFactors J)).symm
  conv_lhs => rw [hJ]
  rw [map_multiset_prod, Multiset.map_map, Finset.prod_multiset_map_count]
  rfl

/-- Divisor sum identity for the ideal von Mangoldt function: for every nonzero integral ideal
`J : Ideal (𝓞 K)`, `∑_{I ∣ J} Λ_K(I) = Real.log (Ideal.absNorm J)`. -/
theorem tsum_vonMangoldtIdeal_dvd (K : Type*) [Field K] [NumberField K]
    {J : Ideal (𝓞 K)} (hJ : J ≠ ⊥) :
    ∑' I : {I : Ideal (𝓞 K) // I ∣ J}, vonMangoldtIdeal K I = Real.log (Ideal.absNorm J) := by
  classical
  let : Fintype {I : Ideal (𝓞 K) // I ∣ J} := UniqueFactorizationMonoid.fintypeSubtypeDvd J hJ
  rw [tsum_fintype]
  let J' : {I : Ideal (𝓞 K) // I ≠ ⊥} := ⟨J, hJ⟩
  let dom := Sigma fun P : (idealPrimeFactors J').toFinset ↦
    Fin (Multiset.count P.val (idealPrimeFactors J'))
  let φ : dom → {I : Ideal (𝓞 K) // I ∣ J} := fun x ↦
    ⟨x.fst.val.asIdeal ^ (x.snd.val + 1),
      (idealPrimeFactors_pow_le_iff (J := J') x.fst.val).mpr (Nat.succ_le_of_lt x.snd.isLt)⟩
  have hφ_inj : Function.Injective φ := by
    rintro ⟨⟨P₁, hP₁⟩, ⟨k₁, hk₁⟩⟩ ⟨⟨P₂, hP₂⟩, ⟨k₂, hk₂⟩⟩ hxy
    have heq := congrArg Subtype.val hxy
    dsimp only [φ] at heq
    obtain ⟨hP, hk⟩ := prime_and_exp_eq_of_pow_eq_pow (Nat.succ_pos _) (Nat.succ_pos _) heq
    subst hP
    have hk' : k₁ = k₂ := Nat.succ.inj hk
    subst hk'
    rfl
  have hsupp : ∀ I : {I : Ideal (𝓞 K) // I ∣ J},
      I ∉ Finset.image φ Finset.univ → vonMangoldtIdeal K I = 0 := by
    intro I hI
    rw [vonMangoldtIdeal_eq_zero_iff]
    rintro ⟨P, k, hP, hk, hPk⟩
    apply hI
    let Q := HeightOneSpectrum.ofPrime hP
    have hQ_dvd : Q.asIdeal ^ k ∣ J := by simpa [Q, hPk] using I.property
    have hk_le : k ≤ Multiset.count Q (idealPrimeFactors J') :=
      (idealPrimeFactors_pow_le_iff (J := J') Q).mp hQ_dvd
    have hQ_mem : Q ∈ (idealPrimeFactors J').toFinset :=
      Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (lt_of_lt_of_le hk hk_le))
    have hk_lt : k - 1 < Multiset.count (⟨Q, hQ_mem⟩ : (idealPrimeFactors J').toFinset).val
        (idealPrimeFactors J') := lt_of_lt_of_le (Nat.sub_lt hk zero_lt_one) hk_le
    refine Finset.mem_image.mpr ⟨⟨⟨Q, hQ_mem⟩, ⟨k - 1, hk_lt⟩⟩,
      Finset.mem_univ _, Subtype.ext ?_⟩
    dsimp only [φ, Q]
    rw [Nat.sub_add_cancel hk]
    exact hPk
  have hsum_img : ∑ I : {I : Ideal (𝓞 K) // I ∣ J}, vonMangoldtIdeal K I =
      ∑ x : dom, vonMangoldtIdeal K (φ x) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.image φ Finset.univ))
      (fun I _ hI ↦ hsupp I hI)]
    exact Finset.sum_image (fun x _ y _ h ↦ hφ_inj h)
  rw [hsum_img]
  have hval : ∀ x : dom,
      vonMangoldtIdeal K (φ x) = Real.log (Ideal.absNorm x.fst.val.asIdeal) :=
    fun x ↦ vonMangoldtIdeal_pow_of_prime K x.fst.val.prime (Nat.succ_pos _)
  simp_rw [hval]
  dsimp only [dom]
  rw [Fintype.sum_sigma]
  simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.sum_coe_sort (idealPrimeFactors J').toFinset
    (fun P ↦ (Multiset.count P (idealPrimeFactors J') : ℝ) * Real.log (Ideal.absNorm P.asIdeal))]
  have hprod : Ideal.absNorm J =
      ∏ P ∈ (idealPrimeFactors J').toFinset,
        (Ideal.absNorm P.asIdeal) ^ (Multiset.count P (idealPrimeFactors J')) :=
    absNorm_eq_prod_idealPrimeFactors J'
  rw [hprod, Nat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [Nat.cast_pow, Real.log_pow]
  · intro P _
    exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (one_lt_ideal_absNorm P).bot_lt.ne')

private lemma abscissaOfAbsConv_idealNormCount_le_one (K : Type*) [Field K] [NumberField K] :
    LSeries.abscissaOfAbsConv (fun n ↦ (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)) ≤
      1 := by
  refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun σ hσ ↦ ?_
  have hσ1 : (1 : ℝ) < (σ : ℂ).re := by simpa using hσ
  exact lSeriesSummable_dedekindZeta K hσ1

/-- Absolute summability of `Λ_K(I) * (Ideal.absNorm I : ℂ) ^ (-s)` over all integral ideals
`I : Ideal (𝓞 K)` for `1 < s.re`. -/
theorem summable_norm_vonMangoldtIdeal_mul_cpow (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun I : Ideal (𝓞 K) ↦
      ‖(vonMangoldtIdeal K I : ℂ) * (Ideal.absNorm I : ℂ) ^ (-s)‖) := by
  let F : ℕ → ℂ := fun n ↦ (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)
  have hlog : LSeriesSummable (LSeries.logMul F) s :=
    LSeriesSummable_logMul_of_lt_re
      (lt_of_le_of_lt (abscissaOfAbsConv_idealNormCount_le_one K) (mod_cast hs))
  let (n : ℕ) : Fintype {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
    (Ring.HasFiniteQuotients.finite_absNorm_eq n).fintype
  let e := Equiv.sigmaFiberEquiv (Ideal.absNorm : Ideal (𝓞 K) → ℕ)
  rw [← e.summable_iff]
  refine (summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).mpr
    ⟨fun _ ↦ Summable.of_finite, ?_⟩
  refine hlog.norm.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [tsum_fintype]
  by_cases hn : n = 0
  · subst hn
    simp only [LSeries.term_zero, norm_zero]
    refine Finset.sum_nonpos fun I _ ↦ ?_
    have hbot : (I : Ideal (𝓞 K)) = ⊥ := Ideal.absNorm_eq_zero_iff.mp I.property
    rw [Equiv.sigmaFiberEquiv_apply]
    simp [hbot]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hle : ∀ I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
        ‖(vonMangoldtIdeal K I : ℂ) * (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s)‖ ≤
          Real.log n * ‖(n : ℂ) ^ (-s)‖ := by
      intro I
      rw [I.property, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (vonMangoldtIdeal_nonneg K I)]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      simpa [I.property] using vonMangoldtIdeal_le_log_absNorm K I
    refine (Finset.sum_le_sum fun I _ ↦ hle I).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
      LSeries.term_of_ne_zero hn, LSeries.logMul, norm_div, norm_mul,
      ← Complex.natCast_log, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn))),
      Complex.cpow_neg, norm_inv, div_eq_mul_inv]
    simp only [F, Complex.norm_natCast]
    exact le_of_eq (by ring)

end VonMangoldtIdeal

section LogDeriv

private lemma norm_idealPrime_cpow_lt_one {K : Type*} [Field K] [NumberField K]
    (P : HeightOneSpectrum (𝓞 K)) {s : ℂ} (hs : 1 < s.re) :
    ‖(Ideal.absNorm P.asIdeal : ℂ) ^ (-s)‖ < 1 := by
  have hgt : 1 < Ideal.absNorm P.asIdeal := one_lt_ideal_absNorm P
  have hpos : (0 : ℝ) < Ideal.absNorm P.asIdeal := by positivity
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (Nat.one_lt_cast.mpr hgt) (by linarith)

private lemma summable_neg_log_one_sub_idealAbsNorm_cpow (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun P : HeightOneSpectrum (𝓞 K) ↦
      -Complex.log (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))) := by
  have hnorm : Summable (fun P : HeightOneSpectrum (𝓞 K) ↦
      ‖(Ideal.absNorm P.asIdeal : ℂ) ^ (-s)‖) :=
    (summable_norm_idealAbsNorm_cpow K hs).comp_injective HeightOneSpectrum.asIdeal_injective
  exact hnorm.of_norm.clog_one_sub.neg

/-- **Logarithmic Euler Product for Dedekind Zeta**: for `1 < s.re`,
`NumberField.dedekindZeta K s = Complex.exp (∑' P, -Complex.log (1 - (Ideal.absNorm P) ^ (-s)))`. -/
theorem dedekindZeta_eq_exp_tsum_neg_log (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s = Complex.exp
      (∑' P : HeightOneSpectrum (𝓞 K),
        -Complex.log (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))) := by
  have hsum := summable_neg_log_one_sub_idealAbsNorm_cpow K hs
  have hexp : HasProd
      (fun P : HeightOneSpectrum (𝓞 K) ↦
        (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))⁻¹)
      (Complex.exp (∑' P : HeightOneSpectrum (𝓞 K),
        -Complex.log (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s)))) := by
    refine hsum.hasSum.cexp.congr_fun fun P ↦ ?_
    have hlt : ‖(Ideal.absNorm P.asIdeal : ℂ) ^ (-s)‖ < 1 := norm_idealPrime_cpow_lt_one P hs
    have hne : 1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s) ≠ 0 := by
      intro h0
      have h1 : (Ideal.absNorm P.asIdeal : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp h0).symm
      rw [h1, norm_one] at hlt
      exact lt_irrefl _ hlt
    simp only [Function.comp_apply, Complex.exp_neg, Complex.exp_log hne]
  exact (dedekindZeta_idealEulerProduct_hasProd K s hs).unique hexp

/-- Non-vanishing of `NumberField.dedekindZeta K s` on the half-plane `1 < s.re`. -/
theorem dedekindZeta_ne_zero_of_one_lt_re (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s ≠ 0 := by
  rw [dedekindZeta_eq_exp_tsum_neg_log K hs]
  exact Complex.exp_ne_zero _

private noncomputable def idealVonMangoldtCount (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    ℂ :=
  letI : Fintype {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
    (Ring.HasFiniteQuotients.finite_absNorm_eq n).fintype
  ∑ I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n}, (vonMangoldtIdeal K I : ℂ)

private lemma idealVonMangoldtCount_convolution_idealNormCount
    (K : Type*) [Field K] [NumberField K] :
    let F : ℕ → ℂ := fun n ↦ (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)
    LSeries.convolution (idealVonMangoldtCount K) F = LSeries.logMul F := by
  intro F
  ext n
  by_cases hn : n = 0
  · subst hn
    simp [LSeries.logMul]
  let (m : ℕ) : Fintype {I : Ideal (𝓞 K) // Ideal.absNorm I = m} :=
    (Ring.HasFiniteQuotients.finite_absNorm_eq m).fintype
  let (J : {J : Ideal (𝓞 K) // Ideal.absNorm J = n}) :
      Fintype {I : Ideal (𝓞 K) // I ∣ J.val} :=
    UniqueFactorizationMonoid.fintypeSubtypeDvd J.val (fun h ↦ hn (by simp [← J.property, h]))
  let S₁ := Sigma fun J : {J : Ideal (𝓞 K) // Ideal.absNorm J = n} ↦
    {I : Ideal (𝓞 K) // I ∣ J.val}
  let S₂ := Sigma fun p : n.divisorsAntidiagonal ↦
    {I : Ideal (𝓞 K) // Ideal.absNorm I = p.val.fst} ×
      {M : Ideal (𝓞 K) // Ideal.absNorm M = p.val.snd}
  have h_ext₁ : ∀ x y : S₁, x.fst.val = y.fst.val → x.snd.val = y.snd.val → x = y := by
    rintro ⟨⟨J₁, hJ₁⟩, ⟨I₁, hI₁⟩⟩ ⟨⟨J₂, hJ₂⟩, ⟨I₂, hI₂⟩⟩ rfl rfl
    rfl
  have h_ext₂ : ∀ x y : S₂,
      x.fst.val = y.fst.val → x.snd.fst.val = y.snd.fst.val →
        x.snd.snd.val = y.snd.snd.val → x = y := by
    rintro ⟨⟨p₁, hp₁⟩, ⟨I₁, hI₁⟩, ⟨M₁, hM₁⟩⟩ ⟨⟨p₂, hp₂⟩, ⟨I₂, hI₂⟩, ⟨M₂, hM₂⟩⟩ rfl rfl rfl
    rfl
  let e : S₁ ≃ S₂ :=
    { toFun := fun ⟨J, I⟩ ↦
        let M : Ideal (𝓞 K) := I.property.choose
        have hM : J.val = I.val * M := I.property.choose_spec
        have hnorm : Ideal.absNorm I.val * Ideal.absNorm M = n := by
          rw [← map_mul, ← hM, J.property]
        have hp : (Ideal.absNorm I.val, Ideal.absNorm M) ∈ n.divisorsAntidiagonal :=
          Nat.mem_divisorsAntidiagonal.mpr ⟨hnorm, hn⟩
        ⟨⟨(Ideal.absNorm I.val, Ideal.absNorm M), hp⟩, ⟨⟨I.val, rfl⟩, ⟨M, rfl⟩⟩⟩
      invFun := fun ⟨p, I, M⟩ ↦
        have hp := Nat.mem_divisorsAntidiagonal.mp p.property
        have hJ : Ideal.absNorm (I.val * M.val) = n := by
          rw [map_mul, I.property, M.property, hp.left]
        ⟨⟨I.val * M.val, hJ⟩, ⟨I.val, ⟨M.val, rfl⟩⟩⟩
      left_inv := by
        rintro ⟨J, I⟩
        exact h_ext₁ _ _ I.property.choose_spec.symm rfl
      right_inv := by
        rintro ⟨⟨⟨d, m⟩, hp⟩, ⟨I, hI⟩, ⟨M, hM⟩⟩
        dsimp only at hI hM
        have hdm := Nat.mem_divisorsAntidiagonal.mp hp
        have hd0 : d ≠ 0 := (Nat.ne_zero_of_mem_divisorsAntidiagonal hp).left
        have hI0 : I ≠ ⊥ := fun h ↦ hd0 (by rw [← hI, h, Ideal.absNorm_bot])
        have hM_eq : ∀ hdiv : I ∣ I * M, hdiv.choose = M :=
          fun hdiv ↦ mul_left_cancel₀ hI0 hdiv.choose_spec.symm
        exact h_ext₂ _ _ (Prod.ext hI (by
          dsimp only
          rw [hM_eq _, hM])) rfl (by
            dsimp only
            exact hM_eq _) }
  have hlog : LSeries.logMul F n =
      ∑ J : {J : Ideal (𝓞 K) // Ideal.absNorm J = n},
        ((Real.log (Ideal.absNorm J.val) : ℝ) : ℂ) := by
    rw [LSeries.logMul]
    have hconst : ∀ J : {J : Ideal (𝓞 K) // Ideal.absNorm J = n},
        ((Real.log (Ideal.absNorm J.val) : ℝ) : ℂ) = Complex.log (n : ℂ) := by
      intro J
      rw [J.property, Complex.natCast_log]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Nat.card_eq_fintype_card]
    ring
  rw [hlog, LSeries.convolution_def]
  have hdiv : ∀ J : {J : Ideal (𝓞 K) // Ideal.absNorm J = n},
      ((Real.log (Ideal.absNorm J.val) : ℝ) : ℂ) =
        ∑ I : {I : Ideal (𝓞 K) // I ∣ J.val}, (vonMangoldtIdeal K I : ℂ) := by
    intro J
    have hJ0 : J.val ≠ ⊥ := fun h ↦ hn (by simp [← J.property, h])
    rw [← tsum_vonMangoldtIdeal_dvd K hJ0, tsum_fintype, Complex.ofReal_sum]
  simp_rw [hdiv, ← Fintype.sum_sigma']
  symm
  refine (Fintype.sum_equiv e _ (fun x ↦ (vonMangoldtIdeal K x.snd.fst.val : ℂ))
    (fun _ ↦ rfl)).trans ?_
  dsimp only [S₂]
  have hsig :
      (∑ x : Σ p : n.divisorsAntidiagonal,
          {I : Ideal (𝓞 K) // Ideal.absNorm I = p.val.fst} ×
            {M : Ideal (𝓞 K) // Ideal.absNorm M = p.val.snd},
        (vonMangoldtIdeal K x.snd.fst.val : ℂ)) =
      ∑ p : n.divisorsAntidiagonal,
        ∑ y : {I : Ideal (𝓞 K) // Ideal.absNorm I = p.val.fst} ×
            {M : Ideal (𝓞 K) // Ideal.absNorm M = p.val.snd},
          (vonMangoldtIdeal K y.fst.val : ℂ) :=
    Fintype.sum_sigma (fun x : S₂ ↦ (vonMangoldtIdeal K x.snd.fst.val : ℂ))
  rw [hsig, ← Finset.sum_coe_sort n.divisorsAntidiagonal
    (fun p ↦ idealVonMangoldtCount K p.fst * F p.snd)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
    ← Finset.mul_sum]
  rw [mul_comm]
  rfl

private lemma summable_idealVonMangoldtCount (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (idealVonMangoldtCount K) s := by
  have hnorm := summable_norm_vonMangoldtIdeal_mul_cpow K hs
  let (n : ℕ) : Fintype {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
    (Ring.HasFiniteQuotients.finite_absNorm_eq n).fintype
  let e := Equiv.sigmaFiberEquiv (Ideal.absNorm : Ideal (𝓞 K) → ℕ)
  rw [← e.summable_iff] at hnorm
  have hsum_sig := ((summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).mp hnorm).2
  have hsum_n : Summable (fun n : ℕ ↦ ∑ I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
      ‖(vonMangoldtIdeal K I : ℂ) * (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s)‖) :=
    hsum_sig.congr fun n ↦ tsum_fintype _
  rw [LSeriesSummable, ← summable_norm_iff]
  refine hsum_n.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn
    simp only [LSeries.term_zero, norm_zero]
    exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  · rw [LSeries.term_of_ne_zero hn, idealVonMangoldtCount, Finset.sum_div]
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun I _ ↦ ?_
    rw [I.property, div_eq_mul_inv, ← Complex.cpow_neg]

/-- **Ideal von Mangoldt Logarithmic Derivative Identity**: for `1 < s.re`,
`deriv (NumberField.dedekindZeta K) s / NumberField.dedekindZeta K s` equals
`- ∑' I, Λ_K(I) * (Ideal.absNorm I) ^ (-s)` (`[Landau1903]`, Part II, § 2, p. 668,
written over integral ideals). -/
theorem logDeriv_dedekindZeta_eq_neg_tsum_vonMangoldtIdeal
    (K : Type*) [Field K] [NumberField K] {s : ℂ} (hs : 1 < s.re) :
    deriv (dedekindZeta K) s / dedekindZeta K s =
      - ∑' I : Ideal (𝓞 K), (vonMangoldtIdeal K I : ℂ) * (Ideal.absNorm I : ℂ) ^ (-s) := by
  let F : ℕ → ℂ := fun n ↦ (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)
  have hF_abs : LSeries.abscissaOfAbsConv F < s.re :=
    lt_of_le_of_lt (abscissaOfAbsConv_idealNormCount_le_one K) (mod_cast hs)
  have hderiv : deriv (dedekindZeta K) s = -LSeries (LSeries.logMul F) s :=
    LSeries_deriv hF_abs
  have hconv : LSeries (idealVonMangoldtCount K) s * dedekindZeta K s =
      LSeries (LSeries.logMul F) s := by
    change LSeries (idealVonMangoldtCount K) s * LSeries F s = LSeries (LSeries.logMul F) s
    rw [← LSeries_convolution' (summable_idealVonMangoldtCount K hs)
      (lSeriesSummable_dedekindZeta K hs),
      idealVonMangoldtCount_convolution_idealNormCount K]
  have htsum : LSeries (idealVonMangoldtCount K) s =
      ∑' I : Ideal (𝓞 K), (vonMangoldtIdeal K I : ℂ) * (Ideal.absNorm I : ℂ) ^ (-s) := by
    let (n : ℕ) : Fintype {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
      (Ring.HasFiniteQuotients.finite_absNorm_eq n).fintype
    let e := Equiv.sigmaFiberEquiv (Ideal.absNorm : Ideal (𝓞 K) → ℕ)
    have hsum : Summable (fun x : Σ n, {I : Ideal (𝓞 K) // Ideal.absNorm I = n} ↦
        (vonMangoldtIdeal K x.snd : ℂ) * (Ideal.absNorm (x.snd : Ideal (𝓞 K)) : ℂ) ^ (-s)) :=
      (summable_norm_vonMangoldtIdeal_mul_cpow K hs).of_norm.comp_injective e.injective
    have he_tsum :
        (∑' x : Σ n, {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
          (vonMangoldtIdeal K x.snd : ℂ) * (Ideal.absNorm (x.snd : Ideal (𝓞 K)) : ℂ) ^ (-s)) =
        ∑' I : Ideal (𝓞 K), (vonMangoldtIdeal K I : ℂ) * (Ideal.absNorm I : ℂ) ^ (-s) :=
      e.tsum_eq (fun I ↦ (vonMangoldtIdeal K I : ℂ) * (Ideal.absNorm I : ℂ) ^ (-s))
    rw [← he_tsum, hsum.tsum_sigma' fun _ ↦ Summable.of_finite]
    refine tsum_congr fun n ↦ ?_
    rw [tsum_fintype]
    by_cases hn : n = 0
    · subst hn
      simp only [LSeries.term_zero]
      symm
      refine Finset.sum_eq_zero fun I _ ↦ ?_
      have hbot : (I : Ideal (𝓞 K)) = ⊥ := Ideal.absNorm_eq_zero_iff.mp I.property
      simp [hbot]
    · rw [LSeries.term_of_ne_zero hn, idealVonMangoldtCount, Finset.sum_div]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [I.property, Complex.cpow_neg, div_eq_mul_inv]
  rw [hderiv, ← hconv, ← neg_mul, mul_div_cancel_right₀ _ (dedekindZeta_ne_zero_of_one_lt_re K hs),
    htsum]

/-- Expressing the ideal von Mangoldt Dirichlet series as a double sum over height-one prime
ideals and positive exponents `m = k + 1 ≥ 1` (`[Landau1903]`, Part II, § 1 eq. (53) and § 2,
pp. 667–668). -/
theorem tsum_vonMangoldtIdeal_mul_cpow_eq_primePow
    (K : Type*) [Field K] [NumberField K] {s : ℂ} (hs : 1 < s.re) :
    (∑' I : Ideal (𝓞 K), (vonMangoldtIdeal K I : ℂ) * (Ideal.absNorm I : ℂ) ^ (-s)) =
      ∑' P : HeightOneSpectrum (𝓞 K), ∑' k : ℕ,
        (Real.log (Ideal.absNorm P.asIdeal) : ℂ) *
          (Ideal.absNorm P.asIdeal : ℂ) ^ (-((k + 1 : ℕ) : ℂ) * s) := by
  let f : Ideal (𝓞 K) → ℂ :=
    fun I ↦ (vonMangoldtIdeal K I : ℂ) * (Ideal.absNorm I : ℂ) ^ (-s)
  let φ : HeightOneSpectrum (𝓞 K) × ℕ → Ideal (𝓞 K) := fun x ↦ x.1.asIdeal ^ (x.2 + 1)
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    obtain ⟨hP, hk⟩ := prime_and_exp_eq_of_pow_eq_pow (Nat.succ_pos _) (Nat.succ_pos _) hxy
    exact Prod.ext hP (Nat.succ.inj hk)
  have hsupp : Function.support f ⊆ Set.range φ := by
    intro I hI
    have hv : vonMangoldtIdeal K I ≠ 0 := by
      intro hv0
      exact hI (by simp [f, hv0])
    obtain ⟨P, k, hP, hk, rfl⟩ := (vonMangoldtIdeal_eq_zero_iff K).not_left.mp hv
    exact ⟨⟨HeightOneSpectrum.ofPrime hP, k - 1⟩, by simp [φ, Nat.sub_add_cancel hk]⟩
  have hf_sum : Summable f := (summable_norm_vonMangoldtIdeal_mul_cpow K hs).of_norm
  have hφ_sum : Summable (f ∘ φ) := hf_sum.comp_injective hφ_inj
  have hrange : ∑' I : Ideal (𝓞 K), f I = ∑' x : HeightOneSpectrum (𝓞 K) × ℕ, f (φ x) := by
    rw [← tsum_subtype_eq_of_support_subset hsupp]
    exact ((Equiv.ofInjective φ hφ_inj).tsum_eq (fun y : Set.range φ ↦ f y.val)).symm
  refine hrange.trans (hφ_sum.tsum_prod.trans ?_)
  refine tsum_congr fun P ↦ tsum_congr fun k ↦ ?_
  dsimp only [Function.comp_apply, f, φ]
  rw [vonMangoldtIdeal_pow_of_prime K P.prime (Nat.succ_pos _), map_pow, Nat.cast_pow,
    ← Complex.natCast_cpow_natCast_mul]
  congr 2
  ring

/-- **Prime-Power Logarithmic Derivative Identity**: for `1 < s.re`,
`deriv (NumberField.dedekindZeta K) s / NumberField.dedekindZeta K s` equals
`- ∑' P, ∑' k, log (N P) * (N P) ^ (-(k + 1) * s)`
(`[Landau1903]`, Part II, § 1 eq. (53) and § 2, pp. 667–668). -/
theorem logDeriv_dedekindZeta_eq_neg_tsum_primePow
    (K : Type*) [Field K] [NumberField K] {s : ℂ} (hs : 1 < s.re) :
    deriv (dedekindZeta K) s / dedekindZeta K s =
      - ∑' P : HeightOneSpectrum (𝓞 K), ∑' k : ℕ,
        (Real.log (Ideal.absNorm P.asIdeal) : ℂ) *
          (Ideal.absNorm P.asIdeal : ℂ) ^ (-((k + 1 : ℕ) : ℂ) * s) := by
  rw [logDeriv_dedekindZeta_eq_neg_tsum_vonMangoldtIdeal K hs,
    tsum_vonMangoldtIdeal_mul_cpow_eq_primePow K hs]

end LogDeriv

section Domination

private noncomputable def heightOneUnderPrime (K : Type*) [Field K] [NumberField K]
    (P : HeightOneSpectrum (𝓞 K)) : Nat.Primes :=
  ⟨Ideal.absNorm (P.asIdeal.under ℤ), by
    obtain ⟨p, n, _, hp_mem, hp_prime, _⟩ := Ideal.exists_prime_and_absNorm_eq_pow P.asIdeal
    have hp_max : (Ideal.span {(p : ℤ)}).IsMaximal :=
      ((Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp_prime.ne_zero)).mpr
        (Nat.prime_iff_prime_int.mp hp_prime)).isMaximal
        (by simpa [Ideal.span_singleton_eq_bot] using hp_prime.ne_zero)
    have hle : Ideal.span {(p : ℤ)} ≤ P.asIdeal.under ℤ := by
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_under]
      simpa using hp_mem
    have hunder : P.asIdeal.under ℤ = Ideal.span {(p : ℤ)} :=
      (hp_max.eq_of_le (P.isPrime.under ℤ).ne_top hle).symm
    simpa [hunder] using hp_prime⟩

private lemma liesOver_heightOneUnderPrime (K : Type*) [Field K] [NumberField K]
    (P : HeightOneSpectrum (𝓞 K)) :
    P.asIdeal.LiesOver (Ideal.span {((heightOneUnderPrime K P : ℕ) : ℤ)}) :=
  ⟨Int.ideal_span_absNorm_eq_self (P.asIdeal.under ℤ)⟩

private lemma idealAbsNorm_eq_underPrime_pow_inertiaDeg (K : Type*) [Field K] [NumberField K]
    (P : HeightOneSpectrum (𝓞 K)) :
    Ideal.absNorm P.asIdeal =
      (heightOneUnderPrime K P : ℕ) ^ P.asIdeal.inertiaDeg ℤ := by
  have : P.asIdeal.LiesOver (Ideal.span {((heightOneUnderPrime K P : ℕ) : ℤ)}) :=
    liesOver_heightOneUnderPrime K P
  exact (Ideal.pow_inertiaDeg (heightOneUnderPrime K P : ℕ) P.asIdeal).symm

private lemma span_primeNat_ne_bot (p : Nat.Primes) :
    (Ideal.span {((p : ℕ) : ℤ)}) ≠ ⊥ := by
  simpa [Ideal.span_singleton_eq_bot] using p.prop.ne_zero

private lemma span_primeNat_isMaximal (p : Nat.Primes) :
    (Ideal.span {((p : ℕ) : ℤ)}).IsMaximal :=
  have hp_prime : (Ideal.span {((p : ℕ) : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr p.prop.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp p.prop)
  hp_prime.isMaximal (span_primeNat_ne_bot p)

open Classical in
private noncomputable def fiberHeightOneEquivPrimesOver (K : Type*) [Field K] [NumberField K]
    (p : Nat.Primes) :
    {P : HeightOneSpectrum (𝓞 K) // heightOneUnderPrime K P = p} ≃
      {Q : Ideal (𝓞 K) //
        Q ∈ IsDedekindDomain.primesOverFinset (Ideal.span {((p : ℕ) : ℤ)}) (𝓞 K)} :=
  letI : (Ideal.span {((p : ℕ) : ℤ)}).IsMaximal := span_primeNat_isMaximal p
  let hp_bot : (Ideal.span {((p : ℕ) : ℤ)}) ≠ ⊥ := span_primeNat_ne_bot p
  { toFun := fun P ↦ ⟨P.val.asIdeal,
      (IsDedekindDomain.mem_primesOverFinset_iff (B := 𝓞 K) hp_bot).mpr ⟨P.val.isPrime, by
        have hL := liesOver_heightOneUnderPrime K P.val
        rw [P.property] at hL
        exact hL⟩⟩
    invFun := fun Q ↦
      have hQ_over : Q.val ∈ (Ideal.span {((p : ℕ) : ℤ)}).primesOver (𝓞 K) :=
        (IsDedekindDomain.mem_primesOverFinset_iff (B := 𝓞 K) hp_bot).mp Q.property
      have hQ_prime : Q.val.IsPrime := hQ_over.left
      have hQ_lies : Q.val.LiesOver (Ideal.span {((p : ℕ) : ℤ)}) := hQ_over.right
      have hQ_bot : Q.val ≠ ⊥ := by
        intro h0
        apply hp_bot
        rw [hQ_lies.over, h0]
        simp
      have hP_under : heightOneUnderPrime K ⟨Q.val, hQ_prime, hQ_bot⟩ = p := by
        apply Subtype.ext
        dsimp [heightOneUnderPrime]
        rw [← hQ_lies.over]
        simp [Ideal.absNorm_span_singleton]
      ⟨⟨Q.val, hQ_prime, hQ_bot⟩, hP_under⟩
    left_inv := fun _ ↦ Subtype.ext (HeightOneSpectrum.ext rfl)
    right_inv := fun _ ↦ Subtype.ext rfl }

/-- **Prime-Splitting Inertia Sum Bound**: for every rational prime `p`, the sum of inertia degrees
of prime ideals `P` of `𝓞 K` lying over `p` is at most `[K : ℚ]`. -/
theorem sum_inertiaDeg_primesOver_le_finrank (K : Type*) [Field K] [NumberField K]
    (p : Nat.Primes) :
    ∑ P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {((p : ℕ) : ℤ)}) (𝓞 K),
      P.inertiaDeg ℤ ≤ Module.finrank ℚ K := by
  classical
  let pℤ : Ideal ℤ := Ideal.span {((p : ℕ) : ℤ)}
  have hp_bot : pℤ ≠ ⊥ := span_primeNat_ne_bot p
  let : pℤ.IsMaximal := span_primeNat_isMaximal p
  rw [← Finset.sum_coe_sort (IsDedekindDomain.primesOverFinset pℤ (𝓞 K)) (fun P ↦ P.inertiaDeg ℤ)]
  have heq : (∑ P : IsDedekindDomain.primesOverFinset pℤ (𝓞 K), P.val.inertiaDeg ℤ) =
      ∑ P : pℤ.primesOver (𝓞 K), P.val.inertiaDeg ℤ := by
    let e : (IsDedekindDomain.primesOverFinset pℤ (𝓞 K) : Type _) ≃ pℤ.primesOver (𝓞 K) :=
      Equiv.subtypeEquivRight fun _ ↦ IsDedekindDomain.mem_primesOverFinset_iff (B := 𝓞 K) hp_bot
    exact Fintype.sum_equiv e _ (fun P : pℤ.primesOver (𝓞 K) ↦ P.val.inertiaDeg ℤ) fun _ ↦ rfl
  rw [heq]
  have hsum : ∑ P : pℤ.primesOver (𝓞 K), P.val.ramificationIdx ℤ * P.val.inertiaDeg ℤ =
      Module.finrank ℚ K := by
    rw [Ideal.sum_ramification_inertia_eq_finrank pℤ (𝓞 K), NumberField.RingOfIntegers.rank]
  rw [← hsum]
  refine Finset.sum_le_sum fun P _ ↦ ?_
  have : P.val.IsPrime := P.prop.left
  have hram : 1 ≤ P.val.ramificationIdx ℤ :=
    Nat.succ_le_of_lt (Ideal.ramificationIdx_pos ℤ (q := P.val))
  exact Nat.le_mul_of_pos_left _ hram

private lemma card_primesOver_le_finrank (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) :
    (IsDedekindDomain.primesOverFinset (Ideal.span {((p : ℕ) : ℤ)}) (𝓞 K)).card ≤
      Module.finrank ℚ K := by
  let pℤ : Ideal ℤ := Ideal.span {((p : ℕ) : ℤ)}
  let : pℤ.IsMaximal := span_primeNat_isMaximal p
  calc
    (IsDedekindDomain.primesOverFinset pℤ (𝓞 K)).card =
        ∑ _P ∈ IsDedekindDomain.primesOverFinset pℤ (𝓞 K), 1 := by simp
    _ ≤ ∑ P ∈ IsDedekindDomain.primesOverFinset pℤ (𝓞 K), P.inertiaDeg ℤ := by
      refine Finset.sum_le_sum fun P hP ↦ ?_
      have hPm := (IsDedekindDomain.mem_primesOverFinset_iff (B := 𝓞 K)
        (span_primeNat_ne_bot p)).mp hP
      have : P.IsPrime := hPm.left
      have : P.LiesOver pℤ := hPm.right
      exact Nat.succ_le_of_lt (Ideal.inertiaDeg_pos P ℤ)
    _ ≤ Module.finrank ℚ K := sum_inertiaDeg_primesOver_le_finrank K p

private lemma summable_and_tsum_weighted_heightOne_le
    (K : Type*) [Field K] [NumberField K]
    (w : Ideal (𝓞 K) → ℝ) (hw : ∀ P : HeightOneSpectrum (𝓞 K), 0 ≤ w P.asIdeal)
    {f : Nat.Primes → ℝ} (hf_nn : ∀ p, 0 ≤ f p) (hf_sum : Summable f)
    {C : ℝ} (_hC : 0 ≤ C)
    (hfib : ∀ p : Nat.Primes,
      ∑ Q ∈ IsDedekindDomain.primesOverFinset (Ideal.span {((p : ℕ) : ℤ)}) (𝓞 K), w Q ≤ C) :
    Summable (fun P : HeightOneSpectrum (𝓞 K) ↦ w P.asIdeal * f (heightOneUnderPrime K P)) ∧
      ∑' P : HeightOneSpectrum (𝓞 K), w P.asIdeal * f (heightOneUnderPrime K P) ≤
        C * ∑' p : Nat.Primes, f p := by
  let g : HeightOneSpectrum (𝓞 K) → ℝ := fun P ↦ w P.asIdeal * f (heightOneUnderPrime K P)
  have hg_nn : ∀ P, 0 ≤ g P := fun P ↦ mul_nonneg (hw P) (hf_nn _)
  let e := Equiv.sigmaFiberEquiv (heightOneUnderPrime K)
  have hfinite : ∀ p : Nat.Primes,
      Finite {P : HeightOneSpectrum (𝓞 K) // heightOneUnderPrime K P = p} :=
    fun p ↦ Finite.of_equiv _ (fiberHeightOneEquivPrimesOver K p).symm
  have hfib_sum : ∀ p : Nat.Primes,
      (∑' P : {P : HeightOneSpectrum (𝓞 K) // heightOneUnderPrime K P = p}, g P.val) ≤
        C * f p := by
    intro p
    let : Fintype {P : HeightOneSpectrum (𝓞 K) // heightOneUnderPrime K P = p} :=
      Fintype.ofEquiv _ (fiberHeightOneEquivPrimesOver K p).symm
    rw [tsum_fintype]
    have hrew : ∀ P : {P : HeightOneSpectrum (𝓞 K) // heightOneUnderPrime K P = p},
        g P.val = w P.val.asIdeal * f p := fun P ↦ by simp [g, P.property]
    simp_rw [hrew, ← Finset.sum_mul]
    have hw_eq :
        ∑ P : {P : HeightOneSpectrum (𝓞 K) // heightOneUnderPrime K P = p}, w P.val.asIdeal =
          ∑ Q ∈ IsDedekindDomain.primesOverFinset (Ideal.span {((p : ℕ) : ℤ)}) (𝓞 K), w Q := by
      refine (Fintype.sum_equiv (fiberHeightOneEquivPrimesOver K p) _
        (fun Q : {Q : Ideal (𝓞 K) //
          Q ∈ IsDedekindDomain.primesOverFinset (Ideal.span {((p : ℕ) : ℤ)}) (𝓞 K)} ↦ w Q.val)
        fun _ ↦ rfl).trans ?_
      exact Finset.sum_coe_sort
        (IsDedekindDomain.primesOverFinset (Ideal.span {((p : ℕ) : ℤ)}) (𝓞 K)) w
    rw [hw_eq]
    exact mul_le_mul_of_nonneg_right (hfib p) (hf_nn p)
  have hsum_sig : Summable (g ∘ e) := by
    refine (summable_sigma_of_nonneg fun _ ↦ hg_nn _).mpr ⟨fun _ ↦ Summable.of_finite, ?_⟩
    refine (hf_sum.mul_left C).of_nonneg_of_le (fun p ↦ tsum_nonneg fun _ ↦ hg_nn _) hfib_sum
  have hsum_g : Summable g := e.summable_iff.mp hsum_sig
  have houter := ((summable_sigma_of_nonneg fun _ ↦ hg_nn _).mp hsum_sig).right
  refine ⟨hsum_g, ?_⟩
  calc
    ∑' P : HeightOneSpectrum (𝓞 K), g P = ∑' x, g (e x) := (e.tsum_eq g).symm
    _ = ∑' p : Nat.Primes, ∑' P : {P : HeightOneSpectrum (𝓞 K) // heightOneUnderPrime K P = p},
        g P.val := hsum_sig.tsum_sigma' fun _ ↦ Summable.of_finite
    _ ≤ ∑' p : Nat.Primes, C * f p := houter.tsum_le_tsum hfib_sum (hf_sum.mul_left C)
    _ = C * ∑' p : Nat.Primes, f p := tsum_mul_left

private lemma re_neg_log_one_sub_le_real_neg_log {z : ℂ} (hz : ‖z‖ < 1) :
    (-Complex.log (1 - z)).re ≤ -Real.log (1 - ‖z‖) := by
  have hsum_z := Complex.hasSum_taylorSeries_neg_log hz
  have hnz : ‖(‖z‖ : ℂ)‖ < 1 := by simpa [Real.norm_of_nonneg (norm_nonneg z)] using hz
  have hsum_n := Complex.hasSum_taylorSeries_neg_log hnz
  have hlog_eq : (-Complex.log (1 - (‖z‖ : ℂ))).re = -Real.log (1 - ‖z‖) := by
    have h1 : (1 - (‖z‖ : ℂ)) = ((1 - ‖z‖ : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [h1, ← Complex.ofReal_log (sub_pos.mpr hz).le]
    simp
  rw [← hlog_eq]
  refine hasSum_le (fun n ↦ ?_) (Complex.hasSum_re hsum_z) (Complex.hasSum_re hsum_n)
  by_cases hn : n = 0
  · subst hn
    simp
  · rw [Complex.div_natCast_re, Complex.div_natCast_re]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    calc
      (z ^ n).re ≤ ‖z ^ n‖ := Complex.re_le_norm _
      _ = ‖z‖ ^ n := norm_pow z n
      _ = ((‖z‖ : ℂ) ^ n).re := by rw [← Complex.ofReal_pow, Complex.ofReal_re]

private lemma summable_neg_log_one_sub_prime_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun p : Nat.Primes ↦ -Real.log (1 - (p : ℝ) ^ (-σ))) := by
  have hr : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-σ)) :=
    Nat.Primes.summable_rpow.mpr (by linarith)
  have hC : Summable (fun p : Nat.Primes ↦ -Complex.log (1 - (((p : ℝ) ^ (-σ) : ℝ) : ℂ))) :=
    (Complex.summable_ofReal.mpr hr).clog_one_sub.neg
  refine (Complex.hasSum_re hC.hasSum).summable.congr fun p ↦ ?_
  have hlt : (p : ℝ) ^ (-σ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (Nat.one_lt_cast.mpr p.prop.one_lt) (by linarith)
  have hc : (1 - (((p : ℝ) ^ (-σ) : ℝ) : ℂ)) = ((1 - (p : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hc, ← Complex.ofReal_log (sub_pos.mpr hlt).le]
  simp

private lemma riemannZeta_real_eq_exp_tsum_neg_log {σ : ℝ} (hσ : 1 < σ) :
    (riemannZeta (σ : ℂ)).re =
      Real.exp (∑' p : Nat.Primes, -Real.log (1 - (p : ℝ) ^ (-σ))) := by
  have hC := riemannZeta_eulerProduct_exp_log (s := (σ : ℂ)) (by simpa using hσ)
  have hterm : ∀ p : Nat.Primes,
      -Complex.log (1 - (p : ℂ) ^ (-(σ : ℂ))) =
        ((-Real.log (1 - (p : ℝ) ^ (-σ)) : ℝ) : ℂ) := by
    intro p
    have hpos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr p.prop.pos
    have hlt : (p : ℝ) ^ (-σ) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (Nat.one_lt_cast.mpr p.prop.one_lt) (by linarith)
    have hc : 1 - (p : ℂ) ^ (-(σ : ℂ)) = ((1 - (p : ℝ) ^ (-σ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_cpow hpos.le]
      push_cast
      rfl
    rw [hc, ← Complex.ofReal_log (sub_pos.mpr hlt).le]
    simp
  rw [← hC]
  simp_rw [hterm, ← Complex.ofReal_tsum, ← Complex.ofReal_exp, Complex.ofReal_re]

/-- **Rational-Zeta Convexity Domination**: for every number field `K` and `s : ℂ` with `1 < s.re`,
`‖NumberField.dedekindZeta K s‖ ≤ (riemannZeta s.re).re ^ Module.finrank ℚ K`. -/
theorem norm_dedekindZeta_le_riemannZeta_pow (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (hs : 1 < s.re) :
    ‖dedekindZeta K s‖ ≤ (riemannZeta (s.re : ℂ)).re ^ Module.finrank ℚ K := by
  have hsumC := summable_neg_log_one_sub_idealAbsNorm_cpow K hs
  have hsumRe : Summable (fun P : HeightOneSpectrum (𝓞 K) ↦
      (-Complex.log (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))).re) :=
    (Complex.hasSum_re hsumC.hasSum).summable
  have hnorm_eq : ‖dedekindZeta K s‖ =
      Real.exp (∑' P : HeightOneSpectrum (𝓞 K),
        (-Complex.log (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))).re) := by
    rw [dedekindZeta_eq_exp_tsum_neg_log K hs, Complex.norm_exp, Complex.re_tsum hsumC]
  let f : Nat.Primes → ℝ := fun p ↦ -Real.log (1 - (p : ℝ) ^ (-s.re))
  have hf_nn : ∀ p, 0 ≤ f p := fun p ↦ by
    have hlt : (p : ℝ) ^ (-s.re) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (Nat.one_lt_cast.mpr p.prop.one_lt) (by linarith)
    exact neg_nonneg.mpr (Real.log_nonpos (sub_pos.mpr hlt).le (sub_le_self _ (by positivity)))
  have hbound_P : ∀ P : HeightOneSpectrum (𝓞 K),
      (-Complex.log (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))).re ≤
        1 * f (heightOneUnderPrime K P) := by
    intro P
    rw [one_mul]
    have hlt : ‖(Ideal.absNorm P.asIdeal : ℂ) ^ (-s)‖ < 1 := norm_idealPrime_cpow_lt_one P hs
    refine (re_neg_log_one_sub_le_real_neg_log hlt).trans ?_
    have hP_pos : (0 : ℝ) < Ideal.absNorm P.asIdeal := by
      exact_mod_cast (one_lt_ideal_absNorm P).bot_lt
    have hnorm_P : ‖(Ideal.absNorm P.asIdeal : ℂ) ^ (-s)‖ =
        (Ideal.absNorm P.asIdeal : ℝ) ^ (-s.re) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hP_pos, Complex.neg_re]
    rw [hnorm_P, neg_le_neg_iff]
    let p := heightOneUnderPrime K P
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr p.prop.pos
    have hle_norm : (p : ℕ) ≤ Ideal.absNorm P.asIdeal := by
      rw [idealAbsNorm_eq_underPrime_pow_inertiaDeg K P]
      have : P.asIdeal.LiesOver (Ideal.span {((p : ℕ) : ℤ)}) :=
        liesOver_heightOneUnderPrime K P
      have hdeg : 0 < P.asIdeal.inertiaDeg ℤ := Ideal.inertiaDeg_pos P.asIdeal ℤ
      exact Nat.le_self_pow hdeg.ne' _
    have hrpow_le : (Ideal.absNorm P.asIdeal : ℝ) ^ (-s.re) ≤ (p : ℝ) ^ (-s.re) := by
      rw [Real.rpow_neg hP_pos.le, Real.rpow_neg hp_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hp_pos _)
        (Real.rpow_le_rpow hp_pos.le (Nat.cast_le.mpr hle_norm) (by linarith))
    have hp_lt1 : (p : ℝ) ^ (-s.re) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (Nat.one_lt_cast.mpr p.prop.one_lt) (by linarith)
    exact Real.log_le_log (sub_pos.mpr hp_lt1) (sub_le_sub_left hrpow_le 1)
  have hfib : ∀ p : Nat.Primes,
      ∑ _P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {((p : ℕ) : ℤ)}) (𝓞 K),
        (1 : ℝ) ≤ Module.finrank ℚ K := by
    intro p
    simpa using Nat.cast_le (α := ℝ).mpr (card_primesOver_le_finrank K p)
  obtain ⟨hsum_maj, hmaj⟩ := summable_and_tsum_weighted_heightOne_le K (fun _ ↦ 1)
    (fun _ ↦ zero_le_one) hf_nn (summable_neg_log_one_sub_prime_rpow hs)
    (Nat.cast_nonneg _) hfib
  have htsum_le : (∑' P : HeightOneSpectrum (𝓞 K),
      (-Complex.log (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))).re) ≤
      (Module.finrank ℚ K : ℝ) * ∑' p : Nat.Primes, f p :=
    (hsumRe.tsum_le_tsum hbound_P hsum_maj).trans hmaj
  calc
    ‖dedekindZeta K s‖ = Real.exp (∑' P : HeightOneSpectrum (𝓞 K),
        (-Complex.log (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))).re) := hnorm_eq
    _ ≤ Real.exp ((Module.finrank ℚ K : ℝ) * ∑' p : Nat.Primes, f p) :=
      Real.exp_le_exp.mpr htsum_le
    _ = (Real.exp (∑' p : Nat.Primes, f p)) ^ Module.finrank ℚ K := by
      rw [Real.exp_natCast_mul]
    _ = (riemannZeta (s.re : ℂ)).re ^ Module.finrank ℚ K := by
      rw [riemannZeta_real_eq_exp_tsum_neg_log hs]

private lemma tsum_vonMangoldtIdeal_real_eq_neg_logDeriv_re (K : Type*) [Field K] [NumberField K]
    {σ : ℝ} (hσ : 1 < σ) :
    (∑' I : Ideal (𝓞 K), vonMangoldtIdeal K I * (Ideal.absNorm I : ℝ) ^ (-σ)) =
      -(deriv (dedekindZeta K) (σ : ℂ) / dedekindZeta K (σ : ℂ)).re := by
  have hσC : 1 < (σ : ℂ).re := by simpa using hσ
  have hlog := logDeriv_dedekindZeta_eq_neg_tsum_vonMangoldtIdeal K hσC
  have hterm : ∀ I : Ideal (𝓞 K),
      (vonMangoldtIdeal K I : ℂ) * (Ideal.absNorm I : ℂ) ^ (-(σ : ℂ)) =
        ((vonMangoldtIdeal K I * (Ideal.absNorm I : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    intro I
    by_cases hI : I = ⊥
    · subst hI
      simp
    · have hpos : (0 : ℝ) < Ideal.absNorm I := by
        exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_cpow hpos.le,
        Complex.ofReal_mul]
  have hsum_re : ((∑' I : Ideal (𝓞 K),
      vonMangoldtIdeal K I * (Ideal.absNorm I : ℝ) ^ (-σ) : ℝ) : ℂ) =
      -(deriv (dedekindZeta K) (σ : ℂ) / dedekindZeta K (σ : ℂ)) := by
    rw [hlog, neg_neg, Complex.ofReal_tsum]
    exact tsum_congr fun I ↦ (hterm I).symm
  simpa only [Complex.ofReal_re, Complex.neg_re] using congrArg Complex.re hsum_re

/-- **Real-Axis Majorization for `-ζ_K'/ζ_K`**: for `1 < s.re`,
`‖ζ_K'(s) / ζ_K(s)‖ ≤ -(ζ_K'(s.re) / ζ_K(s.re)).re` (`[Landau1903]`, Part II, § 1, eq. (53),
p. 667). -/
theorem norm_logDeriv_dedekindZeta_le_re (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (hs : 1 < s.re) :
    ‖deriv (dedekindZeta K) s / dedekindZeta K s‖ ≤
      -(deriv (dedekindZeta K) (s.re : ℂ) / dedekindZeta K (s.re : ℂ)).re := by
  rw [logDeriv_dedekindZeta_eq_neg_tsum_vonMangoldtIdeal K hs, norm_neg,
    ← tsum_vonMangoldtIdeal_real_eq_neg_logDeriv_re K hs]
  have hsum := summable_norm_vonMangoldtIdeal_mul_cpow K hs
  refine (norm_tsum_le_tsum_norm hsum).trans_eq (tsum_congr fun I ↦ ?_)
  by_cases hI : I = ⊥
  · subst hI
    simp
  · have hpos : (0 : ℝ) < Ideal.absNorm I := by
      exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (vonMangoldtIdeal_nonneg K I),
      ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re]

private lemma prime_pow_pair_injective :
    Function.Injective (fun x : Nat.Primes × ℕ ↦ (x.1 : ℕ) ^ (x.2 + 1)) := by
  rintro ⟨px, kx⟩ ⟨py, ky⟩ hxy
  dsimp only at hxy
  have hdiv : (px : ℕ) ∣ (py : ℕ) ^ (ky + 1) := by
    rw [← hxy]
    exact dvd_pow_self (px : ℕ) (Nat.succ_ne_zero kx)
  have hx : px.val = py.val := (Nat.prime_dvd_prime_iff_eq px.prop py.prop).mp
    (px.prop.dvd_of_dvd_pow hdiv)
  have h1 : px = py := Subtype.ext hx
  subst h1
  exact Prod.ext rfl (Nat.succ.inj (Nat.pow_right_injective px.prop.one_lt hxy))

private lemma summable_vonMangoldt_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ ↦ ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ)) := by
  have hL := (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (σ : ℂ))
    (by simpa using hσ)).norm
  refine hL.congr fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn
    simp
  · have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.ofReal_re,
      Real.rpow_neg hpos.le, div_eq_mul_inv]

private lemma summable_prime_log_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun x : Nat.Primes × ℕ ↦
      Real.log (x.1 : ℕ) * ((x.1 : ℕ) : ℝ) ^ (-((x.2 + 1 : ℕ) : ℝ) * σ)) := by
  refine ((summable_vonMangoldt_rpow hσ).comp_injective prime_pow_pair_injective).congr fun x ↦ ?_
  dsimp only [Function.comp_apply]
  rw [ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero _),
    ArithmeticFunction.vonMangoldt_apply_prime x.1.prop, Nat.cast_pow,
    ← Real.rpow_natCast ((x.1 : ℕ) : ℝ) (x.2 + 1), ← Real.rpow_mul (Nat.cast_nonneg _)]
  congr 2
  ring

private lemma tsum_prime_log_rpow_eq_neg_logDeriv_riemannZeta_re {σ : ℝ} (hσ : 1 < σ) :
    (∑' p : Nat.Primes, ∑' m : ℕ,
        Real.log (p : ℕ) * ((p : ℕ) : ℝ) ^ (-((m + 1 : ℕ) : ℝ) * σ)) =
      -(deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re := by
  have hσC : 1 < (σ : ℂ).re := by simpa using hσ
  have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hσC
  have hre_vm : (∑' n : ℕ, ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ)) =
      -(deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re := by
    have hc : ((∑' n : ℕ, ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) : ℝ) : ℂ) =
        -deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ) := by
      rw [← hL, LSeries, Complex.ofReal_tsum]
      refine tsum_congr fun n ↦ ?_
      by_cases hn : n = 0
      · subst hn
        simp
      · have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        rw [LSeries.term_of_ne_zero hn, Complex.ofReal_mul, ← Complex.ofReal_natCast,
          Complex.ofReal_cpow hpos.le, Complex.ofReal_neg, Complex.cpow_neg, div_eq_mul_inv]
    simpa [neg_div] using congrArg Complex.re hc
  rw [← hre_vm]
  let φ : Nat.Primes × ℕ → ℕ := fun x ↦ (x.1 : ℕ) ^ (x.2 + 1)
  have hsupp : Function.support (fun n : ℕ ↦ ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ)) ⊆
      Set.range φ := by
    intro n hn
    have hv : ArithmeticFunction.vonMangoldt n ≠ 0 := by
      intro hv0
      exact hn (by simp [hv0])
    obtain ⟨p, k, hp, hk, rfl⟩ := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hv
    exact ⟨⟨⟨p, Nat.prime_iff.mpr hp⟩, k - 1⟩, by simp [φ, Nat.sub_add_cancel hk]⟩
  have hrange : (∑' n : ℕ, ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ)) =
      ∑' x : Nat.Primes × ℕ,
        ArithmeticFunction.vonMangoldt (φ x) * ((φ x : ℕ) : ℝ) ^ (-σ) := by
    rw [← tsum_subtype_eq_of_support_subset hsupp]
    exact ((Equiv.ofInjective φ prime_pow_pair_injective).tsum_eq
      (fun y : Set.range φ ↦ ArithmeticFunction.vonMangoldt y.val * ((y.val : ℕ) : ℝ) ^ (-σ))).symm
  have hswap : (∑' x : Nat.Primes × ℕ,
      ArithmeticFunction.vonMangoldt (φ x) * ((φ x : ℕ) : ℝ) ^ (-σ)) =
      ∑' x : Nat.Primes × ℕ,
        Real.log (x.1 : ℕ) * ((x.1 : ℕ) : ℝ) ^ (-((x.2 + 1 : ℕ) : ℝ) * σ) := by
    refine tsum_congr fun x ↦ ?_
    dsimp only [φ]
    rw [ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero _),
      ArithmeticFunction.vonMangoldt_apply_prime x.1.prop, Nat.cast_pow,
      ← Real.rpow_natCast ((x.1 : ℕ) : ℝ) (x.2 + 1), ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 2
    ring
  rw [hrange, hswap, (summable_prime_log_rpow hσ).tsum_prod]

private lemma summable_primePow_real (K : Type*) [Field K] [NumberField K] {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun x : HeightOneSpectrum (𝓞 K) × ℕ ↦
      Real.log (Ideal.absNorm x.1.asIdeal) *
        (Ideal.absNorm x.1.asIdeal : ℝ) ^ (-((x.2 + 1 : ℕ) : ℝ) * σ)) := by
  have hσC : 1 < (σ : ℂ).re := by simpa using hσ
  have hvm := summable_norm_vonMangoldtIdeal_mul_cpow K hσC
  let φ : HeightOneSpectrum (𝓞 K) × ℕ → Ideal (𝓞 K) := fun x ↦ x.1.asIdeal ^ (x.2 + 1)
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    obtain ⟨hP, hk⟩ := prime_and_exp_eq_of_pow_eq_pow (Nat.succ_pos _) (Nat.succ_pos _) hxy
    exact Prod.ext hP (Nat.succ.inj hk)
  refine (hvm.comp_injective hφ_inj).congr fun x ↦ ?_
  dsimp only [Function.comp_apply, φ]
  have hpos : (0 : ℝ) < Ideal.absNorm x.1.asIdeal :=
    Nat.cast_pos.mpr (one_lt_ideal_absNorm x.1).bot_lt
  rw [vonMangoldtIdeal_pow_of_prime K x.1.prime (Nat.succ_pos _), map_pow, norm_mul,
    Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr (one_lt_ideal_absNorm x.1).le)),
    Nat.cast_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
    Complex.norm_cpow_eq_rpow_re_of_pos (pow_pos hpos _), Complex.neg_re, Complex.ofReal_re,
    ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
  congr 2
  ring

private lemma tsum_primePow_real_eq_neg_logDeriv_re (K : Type*) [Field K] [NumberField K]
    {σ : ℝ} (hσ : 1 < σ) :
    -(deriv (dedekindZeta K) (σ : ℂ) / dedekindZeta K (σ : ℂ)).re =
      ∑' P : HeightOneSpectrum (𝓞 K), ∑' k : ℕ,
        Real.log (Ideal.absNorm P.asIdeal) *
          (Ideal.absNorm P.asIdeal : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * σ) := by
  have hσC : 1 < (σ : ℂ).re := by simpa using hσ
  have hpp := logDeriv_dedekindZeta_eq_neg_tsum_primePow K hσC
  have h1 := congrArg (fun z : ℂ ↦ (-z).re) hpp
  simp only [neg_neg, Complex.neg_re] at h1
  rw [h1]
  have hsum_R := summable_primePow_real K hσ
  have hsum_C : Summable (fun P : HeightOneSpectrum (𝓞 K) ↦
      ((∑' k : ℕ, Real.log (Ideal.absNorm P.asIdeal) *
        (Ideal.absNorm P.asIdeal : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * σ) : ℝ) : ℂ)) :=
    Complex.summable_ofReal.mpr hsum_R.prod
  have hterm : ∀ P : HeightOneSpectrum (𝓞 K),
      (∑' k : ℕ, (Real.log (Ideal.absNorm P.asIdeal) : ℂ) *
        (Ideal.absNorm P.asIdeal : ℂ) ^ (-((k + 1 : ℕ) : ℂ) * (σ : ℂ))) =
      ((∑' k : ℕ, Real.log (Ideal.absNorm P.asIdeal) *
        (Ideal.absNorm P.asIdeal : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * σ) : ℝ) : ℂ) := by
    intro P
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun k ↦ ?_
    have hpos : (0 : ℝ) < Ideal.absNorm P.asIdeal :=
      Nat.cast_pos.mpr (one_lt_ideal_absNorm P).bot_lt
    rw [← Complex.ofReal_natCast (Ideal.absNorm P.asIdeal), ← Complex.ofReal_natCast (k + 1),
      ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_cpow hpos.le,
      Complex.ofReal_mul]
  simp_rw [hterm]
  rw [Complex.re_tsum hsum_C]
  simp

/-- **Rational Logarithmic-Derivative Domination**: for every number field `K` and `s : ℂ` with
`1 < s.re`, `‖ζ_K'(s) / ζ_K(s)‖ ≤ -(ζ'(s.re) / ζ(s.re)).re * Module.finrank ℚ K`. -/
theorem norm_logDeriv_dedekindZeta_le_neg_logDeriv_riemannZeta_mul
    (K : Type*) [Field K] [NumberField K] {s : ℂ} (hs : 1 < s.re) :
    ‖deriv (dedekindZeta K) s / dedekindZeta K s‖ ≤
      -(deriv riemannZeta (s.re : ℂ) / riemannZeta (s.re : ℂ)).re * Module.finrank ℚ K := by
  refine (norm_logDeriv_dedekindZeta_le_re K hs).trans ?_
  rw [tsum_primePow_real_eq_neg_logDeriv_re K hs]
  have hsum_prime_all := summable_prime_log_rpow hs
  have hsum_prime_inner : ∀ p : Nat.Primes,
      Summable (fun m : ℕ ↦ Real.log (p : ℕ) * ((p : ℕ) : ℝ) ^ (-((m + 1 : ℕ) : ℝ) * s.re)) :=
    fun p ↦ hsum_prime_all.prod_factor p
  let f : Nat.Primes → ℝ := fun p ↦
    ∑' m : ℕ, Real.log (p : ℕ) * ((p : ℕ) : ℝ) ^ (-((m + 1 : ℕ) : ℝ) * s.re)
  have hf_nn : ∀ p : Nat.Primes, 0 ≤ f p := fun p ↦
    tsum_nonneg fun _ ↦ mul_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr p.prop.one_lt.le))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hP_le : ∀ P : HeightOneSpectrum (𝓞 K),
      (∑' k : ℕ, Real.log (Ideal.absNorm P.asIdeal) *
        (Ideal.absNorm P.asIdeal : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * s.re)) ≤
      (P.asIdeal.inertiaDeg ℤ : ℝ) * f (heightOneUnderPrime K P) := by
    intro P
    let p := heightOneUnderPrime K P
    let fP := P.asIdeal.inertiaDeg ℤ
    have : P.asIdeal.LiesOver (Ideal.span {((p : ℕ) : ℤ)}) :=
      liesOver_heightOneUnderPrime K P
    have hfP : 1 ≤ fP := Nat.succ_le_of_lt (Ideal.inertiaDeg_pos P.asIdeal ℤ)
    have hnorm : Ideal.absNorm P.asIdeal = (p : ℕ) ^ fP :=
      idealAbsNorm_eq_underPrime_pow_inertiaDeg K P
    let g : ℕ → ℝ := fun m ↦ Real.log (p : ℕ) * ((p : ℕ) : ℝ) ^ (-((m + 1 : ℕ) : ℝ) * s.re)
    let ι : ℕ → ℕ := fun k ↦ (k + 1) * fP - 1
    have hι : Function.Injective ι := by
      intro k₁ k₂ h12
      have hsub₁ : ι k₁ + 1 = (k₁ + 1) * fP :=
        Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) hfP)
      have hsub₂ : ι k₂ + 1 = (k₂ + 1) * fP :=
        Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) hfP)
      have hmul : (k₁ + 1) * fP = (k₂ + 1) * fP := by rw [← hsub₁, ← hsub₂, h12]
      exact Nat.succ.inj (Nat.mul_right_cancel (Nat.lt_of_lt_of_le zero_lt_one hfP) hmul)
    have hrew : ∀ k : ℕ, Real.log (Ideal.absNorm P.asIdeal) *
        (Ideal.absNorm P.asIdeal : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * s.re) = (fP : ℝ) * g (ι k) := by
      intro k
      have hsub : ι k + 1 = (k + 1) * fP :=
        Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) hfP)
      dsimp only [g]
      rw [hnorm, Nat.cast_pow, Real.log_pow, ← Real.rpow_natCast ((p : ℕ) : ℝ) fP,
        ← Real.rpow_mul (Nat.cast_nonneg _), hsub, Nat.cast_mul, mul_assoc,
        show (fP : ℝ) * (-((k + 1 : ℕ) : ℝ) * s.re) =
          -(((k + 1 : ℕ) : ℝ) * (fP : ℝ)) * s.re by ring]
    simp_rw [hrew, tsum_mul_left]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg fP)
    exact ((hsum_prime_inner p).comp_injective hι).tsum_le_tsum_of_inj ι hι
      (fun _ _ ↦ mul_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr p.prop.one_lt.le))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (fun _ ↦ le_rfl) (hsum_prime_inner p)
  have hfib : ∀ p : Nat.Primes,
      ∑ Q ∈ IsDedekindDomain.primesOverFinset (Ideal.span {((p : ℕ) : ℤ)}) (𝓞 K),
        (Q.inertiaDeg ℤ : ℝ) ≤ Module.finrank ℚ K := by
    intro p
    simpa only [Nat.cast_sum] using
      Nat.cast_le (α := ℝ).mpr (sum_inertiaDeg_primesOver_le_finrank K p)
  obtain ⟨hsum_maj, hmaj⟩ := summable_and_tsum_weighted_heightOne_le K
    (fun Q ↦ (Q.inertiaDeg ℤ : ℝ)) (fun _ ↦ Nat.cast_nonneg _)
    hf_nn hsum_prime_all.prod (Nat.cast_nonneg _) hfib
  refine ((summable_primePow_real K hs).prod.tsum_le_tsum hP_le hsum_maj).trans ?_
  refine hmaj.trans_eq ?_
  rw [tsum_prime_log_rpow_eq_neg_logDeriv_riemannZeta_re hs, mul_comm]

end Domination

section TrigonometricPositivityAndNonvanishing

open Complex

private lemma re_ideal_absNorm_cpow {K : Type*} [Field K] [NumberField K]
    {J : Ideal (𝓞 K)} (hJ : J ≠ ⊥) (σ t : ℝ) :
    ((Ideal.absNorm J : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))).re =
      (Ideal.absNorm J : ℝ) ^ (-σ) * Real.cos (t * Real.log (Ideal.absNorm J)) := by
  have hJ_pos : 0 < Ideal.absNorm J :=
    Ideal.absNorm_pos_of_nonZeroDivisors ⟨J, mem_nonZeroDivisors_of_ne_zero hJ⟩
  have hpos : (0 : ℝ) < Ideal.absNorm J := by exact_mod_cast hJ_pos
  have harg : (-((σ : ℂ) + (t : ℂ) * I)) * Complex.log (Ideal.absNorm J : ℂ) =
      ((-σ * Real.log (Ideal.absNorm J) : ℝ) : ℂ) +
        ((-t * Real.log (Ideal.absNorm J) : ℝ) : ℂ) * I := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hpos.le]
    push_cast
    ring
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hJ_pos.ne'),
    mul_comm (Complex.log _), harg, Complex.exp_add_mul_I, ← Complex.ofReal_exp,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.ofReal_im,
    Complex.mul_im]
  simp only [zero_mul, sub_zero, mul_zero, add_zero, mul_one]
  have hcos : Real.cos (-t * Real.log (Ideal.absNorm J)) =
      Real.cos (t * Real.log (Ideal.absNorm J)) := by
    rw [neg_mul, Real.cos_neg]
  have hexp : Real.exp (-σ * Real.log (Ideal.absNorm J)) = (Ideal.absNorm J : ℝ) ^ (-σ) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log hpos]
  rw [hcos, hexp]

/-- **General Trigonometric Positivity for `-ζ_K'/ζ_K`** (`[Kadiri2012]`, § 2.1.1, eqs. (2.5)–(2.6),
p. 5, specialized to `κ = 0` so `f(σ, t) = -Re(ζ_K'/ζ_K(σ + it))`): for any trigonometric
polynomial `P(θ) = ∑ k ∈ range (n + 1), a k * cos (k * θ) ≥ 0`,
`0 ≤ ∑ k ∈ range (n + 1), a k * (-ζ_K'/ζ_K(σ + k * t * I)).re` for all `1 < σ` and `t : ℝ`. -/
theorem re_neg_logDeriv_dedekindZeta_trigPoly_nonneg
    (K : Type*) [Field K] [NumberField K]
    {n : ℕ} {a : ℕ → ℝ} (hP : ∀ θ : ℝ, 0 ≤ ∑ k ∈ Finset.range (n + 1), a k * Real.cos (k * θ))
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ ∑ k ∈ Finset.range (n + 1),
      a k * (-deriv (dedekindZeta K) ((σ : ℂ) + (k : ℂ) * (t : ℂ) * I) /
        dedekindZeta K ((σ : ℂ) + (k : ℂ) * (t : ℂ) * I)).re := by
  have hsum_k : ∀ k : ℕ, Summable (fun J : Ideal (𝓞 K) ↦
      vonMangoldtIdeal K J *
        ((Ideal.absNorm J : ℂ) ^ (-((σ : ℂ) + (k : ℂ) * (t : ℂ) * I))).re) := by
    intro k
    have hs : 1 < ((σ : ℂ) + (k : ℂ) * (t : ℂ) * I).re := by simpa using hσ
    have hC := (summable_norm_vonMangoldtIdeal_mul_cpow K hs).of_norm
    refine (Complex.hasSum_re hC.hasSum).summable.congr fun J ↦ ?_
    simp [Complex.mul_re]
  have hterm : ∀ k : ℕ,
      (-deriv (dedekindZeta K) ((σ : ℂ) + (k : ℂ) * (t : ℂ) * I) /
        dedekindZeta K ((σ : ℂ) + (k : ℂ) * (t : ℂ) * I)).re =
      ∑' J : Ideal (𝓞 K),
        vonMangoldtIdeal K J *
          ((Ideal.absNorm J : ℂ) ^ (-((σ : ℂ) + (k : ℂ) * (t : ℂ) * I))).re := by
    intro k
    have hs : 1 < ((σ : ℂ) + (k : ℂ) * (t : ℂ) * I).re := by simpa using hσ
    have hlog := logDeriv_dedekindZeta_eq_neg_tsum_vonMangoldtIdeal K hs
    rw [neg_div, hlog, neg_neg]
    have hC := (summable_norm_vonMangoldtIdeal_mul_cpow K hs).of_norm
    rw [Complex.re_tsum hC]
    refine tsum_congr fun J ↦ ?_
    simp [Complex.mul_re]
  simp_rw [hterm, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun k _ ↦ (hsum_k k).mul_left (a k))]
  refine tsum_nonneg fun J ↦ ?_
  by_cases hJ : J = ⊥
  · subst hJ
    simp
  · have hcos : ∀ k : ℕ,
        a k * (vonMangoldtIdeal K J *
          ((Ideal.absNorm J : ℂ) ^ (-((σ : ℂ) + (k : ℂ) * (t : ℂ) * I))).re) =
        (vonMangoldtIdeal K J * (Ideal.absNorm J : ℝ) ^ (-σ)) *
          (a k * Real.cos (k * (t * Real.log (Ideal.absNorm J)))) := by
      intro k
      have hre := re_ideal_absNorm_cpow (K := K) hJ σ (k * t)
      have hc : (k : ℂ) * (t : ℂ) * I = (((k : ℝ) * t : ℝ) : ℂ) * I := by
        push_cast
        ring
      rw [hc, hre, mul_assoc (k : ℝ) t]
      ring
    simp_rw [hcos, ← Finset.mul_sum]
    exact mul_nonneg
      (mul_nonneg (vonMangoldtIdeal_nonneg K J) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (hP (t * Real.log (Ideal.absNorm J)))

/-- **`3-4-1` Logarithmic-Derivative Positivity for `dedekindZeta K`**: for `1 < σ` and `t : ℝ`,
`0 ≤ 3 * (-ζ_K'/ζ_K)(σ).re + 4 * (-ζ_K'/ζ_K)(σ + t * I).re + (-ζ_K'/ζ_K)(σ + 2 * t * I).re`
(`[Kadiri2012]`, § 2.1.1, eqs. (2.3)–(2.6), pp. 4–5, with `κ = 0` and
`2(1 + cos θ)^2 = 3 + 4 cos θ + cos(2θ)`). -/
theorem re_neg_logDeriv_dedekindZeta_three_four_one_nonneg
    (K : Type*) [Field K] [NumberField K] {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-deriv (dedekindZeta K) (σ : ℂ) / dedekindZeta K (σ : ℂ)).re +
      4 * (-deriv (dedekindZeta K) ((σ : ℂ) + (t : ℂ) * I) /
        dedekindZeta K ((σ : ℂ) + (t : ℂ) * I)).re +
      (-deriv (dedekindZeta K) ((σ : ℂ) + 2 * (t : ℂ) * I) /
        dedekindZeta K ((σ : ℂ) + 2 * (t : ℂ) * I)).re := by
  let a : ℕ → ℝ := fun k ↦ match k with | 0 => 3 | 1 => 4 | 2 => 1 | _ => 0
  have hP : ∀ θ : ℝ, 0 ≤ ∑ k ∈ Finset.range 3, a k * Real.cos (k * θ) := by
    intro θ
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, a,
      Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, Nat.cast_one, one_mul, Nat.cast_ofNat]
    have hcos2 : Real.cos (2 * θ) = 2 * (Real.cos θ) ^ 2 - 1 := Real.cos_two_mul θ
    linarith [sq_nonneg (1 + Real.cos θ)]
  have hres := re_neg_logDeriv_dedekindZeta_trigPoly_nonneg K (n := 2) hP hσ t
  simpa [Finset.sum_range_succ, a] using hres

private lemma re_neg_log_comb_nonneg {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    0 ≤ 3 * (-Complex.log (1 - a)).re + 4 * (-Complex.log (1 - a * z)).re +
      (-Complex.log (1 - a * z ^ 2)).re := by
  have hac₀ : ‖(a : ℂ)‖ < 1 := by simp only [Complex.norm_of_nonneg ha₀, ha₁]
  have hac₁ : ‖a * z‖ < 1 := by rwa [norm_mul, Complex.norm_of_nonneg ha₀, hz, mul_one]
  have hac₂ : ‖a * z ^ 2‖ < 1 := by
    rwa [norm_mul, Complex.norm_of_nonneg ha₀, norm_pow, hz, one_pow, mul_one]
  rw [← (((Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log hac₀)).mul_left 3).add
    ((Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log hac₁)).mul_left 4) |>.add
    (Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log hac₂))).tsum_eq]
  refine tsum_nonneg fun n ↦ ?_
  simp only [← Complex.ofReal_pow, Complex.div_natCast_re, Complex.ofReal_re, mul_pow,
    Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · simp only [← mul_div_assoc, ← add_div]
    refine div_nonneg ?_ n.cast_nonneg
    rw [← pow_mul, pow_mul', sq, Complex.mul_re, ← sq, ← sq, ← Complex.sq_norm_sub_sq_re,
      norm_pow, hz]
    convert (show 0 ≤ 2 * a ^ n * ((z ^ n).re + 1) ^ 2 by positivity) using 1
    ring

/-- **`3-4-1` Magnitude Inequality for `dedekindZeta K`**: for `1 < σ` and `t : ℝ`,
`1 ≤ ‖ζ_K(σ)‖ ^ 3 * ‖ζ_K(σ + t * I)‖ ^ 4 * ‖ζ_K(σ + 2 * t * I)‖` (number-field counterpart of
`[Landau1903]`, Part I, § 1, pp. 648–649). -/
theorem norm_dedekindZeta_three_four_one (K : Type*) [Field K] [NumberField K]
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    1 ≤ ‖dedekindZeta K (σ : ℂ)‖ ^ 3 * ‖dedekindZeta K ((σ : ℂ) + (t : ℂ) * I)‖ ^ 4 *
      ‖dedekindZeta K ((σ : ℂ) + 2 * (t : ℂ) * I)‖ := by
  have h0 : 1 < (σ : ℂ).re := by simpa using hσ
  have h1 : 1 < ((σ : ℂ) + (t : ℂ) * I).re := by simpa using hσ
  have h2 : 1 < ((σ : ℂ) + 2 * (t : ℂ) * I).re := by simpa using hσ
  have H0 := summable_neg_log_one_sub_idealAbsNorm_cpow K h0
  have H1 := summable_neg_log_one_sub_idealAbsNorm_cpow K h1
  have H2 := summable_neg_log_one_sub_idealAbsNorm_cpow K h2
  have hs0 := (Complex.hasSum_re H0.hasSum).summable.mul_left 3
  have hs1 := (Complex.hasSum_re H1.hasSum).summable.mul_left 4
  have hs2 := (Complex.hasSum_re H2.hasSum).summable
  rw [dedekindZeta_eq_exp_tsum_neg_log K h0, dedekindZeta_eq_exp_tsum_neg_log K h1,
    dedekindZeta_eq_exp_tsum_neg_log K h2, Complex.norm_exp, Complex.norm_exp, Complex.norm_exp,
    ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add,
    Real.one_le_exp_iff, Complex.re_tsum H0, Complex.re_tsum H1, Complex.re_tsum H2,
    ← tsum_mul_left, ← tsum_mul_left]
  simp only [Nat.cast_ofNat]
  rw [← hs0.tsum_add hs1, ← (hs0.add hs1).tsum_add hs2]
  refine tsum_nonneg fun P ↦ ?_
  have hgt : 1 < Ideal.absNorm P.asIdeal := one_lt_ideal_absNorm P
  have hpos : (0 : ℝ) < Ideal.absNorm P.asIdeal := by positivity
  have ha1 : (Ideal.absNorm P.asIdeal : ℝ) ^ (-σ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (Nat.one_lt_cast.mpr hgt) (by linarith)
  have hz : ‖(Ideal.absNorm P.asIdeal : ℂ) ^ (-((t : ℂ) * I))‖ = 1 := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    simp
  have hP0 : (Ideal.absNorm P.asIdeal : ℂ) ^ (-(σ : ℂ)) =
      (((Ideal.absNorm P.asIdeal : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_cpow hpos.le]
  have hP1 : (Ideal.absNorm P.asIdeal : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) =
      ((Ideal.absNorm P.asIdeal : ℝ) ^ (-σ) : ℝ) *
        (Ideal.absNorm P.asIdeal : ℂ) ^ (-((t : ℂ) * I)) := by
    rw [neg_add,
      Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (one_lt_ideal_absNorm P).bot_lt.ne'), hP0]
  have hP2 : (Ideal.absNorm P.asIdeal : ℂ) ^ (-((σ : ℂ) + 2 * (t : ℂ) * I)) =
      ((Ideal.absNorm P.asIdeal : ℝ) ^ (-σ) : ℝ) *
        ((Ideal.absNorm P.asIdeal : ℂ) ^ (-((t : ℂ) * I))) ^ 2 := by
    have hexp2 : -(2 * (t : ℂ) * I) = (2 : ℕ) * (-((t : ℂ) * I)) := by
      push_cast
      ring
    rw [neg_add,
      Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (one_lt_ideal_absNorm P).bot_lt.ne'), hP0,
      hexp2, Complex.cpow_nat_mul]
  rw [hP0, hP1, hP2]
  exact re_neg_log_comb_nonneg (Real.rpow_nonneg hpos.le _) ha1 hz

/-- **Conditional Boundary Non-Vanishing on `Re(s) = 1`**: for any function `Z : ℂ → ℂ` that
agrees with `NumberField.dedekindZeta K` on `1 < s.re`, has at most a simple pole at `s = 1`
(meaning `(s - 1) * Z s` has a finite limit as `s → 1` along `𝓝[≠] 1`), and is complex
differentiable at every point of `{s | s.re = 1 ∧ s ≠ 1}`, we have `Z s ≠ 0` for all `s` with
`s.re = 1` and `s ≠ 1` (number-field counterpart of `[Landau1903]`, Part I, § 1 footnote `*`,
p. 649; see Part II, Introduction, fact 2, p. 666). -/
theorem dedekindZeta_extension_ne_zero_of_re_eq_one
    (K : Type*) [Field K] [NumberField K]
    {Z : ℂ → ℂ}
    (hZ_eq : ∀ s : ℂ, 1 < s.re → Z s = dedekindZeta K s)
    (hZ_pole : ∃ L : ℂ, Tendsto (fun s ↦ (s - 1) * Z s) (𝓝[≠] 1) (𝓝 L))
    (hZ_diff : ∀ s : ℂ, s.re = 1 → s ≠ 1 → DifferentiableAt ℂ Z s)
    {s : ℂ} (hs : s.re = 1) (hs1 : s ≠ 1) :
    Z s ≠ 0 := by
  intro hZs
  let t : ℝ := s.im
  have hs_eq : s = 1 + (t : ℂ) * I := by
    apply Complex.ext <;> simp [t, hs]
  have ht : t ≠ 0 := by
    intro ht0
    apply hs1
    simpa [t, ht0] using hs_eq
  have hs2_re : (1 + 2 * (t : ℂ) * I).re = 1 := by simp
  have hs2_ne1 : 1 + 2 * (t : ℂ) * I ≠ 1 := by
    intro h
    apply ht
    have him := congrArg Complex.im h
    simpa using him
  obtain ⟨L, hL⟩ := hZ_pole
  have h_pole_x : Tendsto (fun x : ℝ ↦ (x : ℂ) * Z (1 + (x : ℂ))) (𝓝[>] 0) (𝓝 L) := by
    have hmap : Tendsto (fun x : ℝ ↦ (1 : ℂ) + (x : ℂ)) (𝓝[>] 0) (𝓝[≠] 1) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous (fun x : ℝ ↦ (1 : ℂ) + (x : ℂ)) :=
          continuous_const.add Complex.continuous_ofReal
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        intro h1
        have hre := congrArg Complex.re h1
        simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, add_eq_left] at hre
        exact (ne_of_gt hx) hre
    refine (hL.comp hmap).congr fun x ↦ ?_
    simp
  have hO_pole : (fun x : ℝ ↦ Z (1 + (x : ℂ))) =O[𝓝[>] 0] fun x : ℝ ↦ (1 : ℂ) / x := by
    have hO1 : (fun x : ℝ ↦ (x : ℂ) * Z (1 + (x : ℂ))) =O[𝓝[>] 0] fun _ ↦ (1 : ℂ) :=
      h_pole_x.isBigO_one ℂ
    refine (Asymptotics.isBigO_mul_iff_isBigO_div ?_).mp hO1
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
  have hO_zero : (fun x : ℝ ↦ Z (1 + (x : ℂ) + (t : ℂ) * I)) =O[𝓝[>] 0]
      fun x : ℝ ↦ (x : ℂ) := by
    have hZ_diff_s := hZ_diff s hs hs1
    have hO_s : (fun w : ℂ ↦ Z w) =O[𝓝 s] fun w : ℂ ↦ w - s := by
      simpa [hZs] using hZ_diff_s.isBigO_sub
    have htend : Tendsto (fun x : ℝ ↦ (1 : ℂ) + (x : ℂ) + (t : ℂ) * I) (𝓝[>] 0) (𝓝 s) := by
      have hc : Continuous (fun x : ℝ ↦ (1 : ℂ) + (x : ℂ) + (t : ℂ) * I) := by fun_prop
      simpa [hs_eq] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact (hO_s.comp_tendsto htend).congr (fun _ ↦ rfl) fun x ↦ by
      dsimp only [Function.comp_apply]
      rw [hs_eq]
      ring
  have hO_two : (fun x : ℝ ↦ Z (1 + (x : ℂ) + 2 * (t : ℂ) * I)) =O[𝓝[>] 0]
      fun _ ↦ (1 : ℂ) := by
    have hc : ContinuousAt (fun x : ℝ ↦ Z (1 + (x : ℂ) + 2 * (t : ℂ) * I)) 0 := by
      have hcont : Continuous (fun x : ℝ ↦ (1 : ℂ) + (x : ℂ) + 2 * (t : ℂ) * I) := by fun_prop
      exact (hZ_diff _ hs2_re hs2_ne1).continuousAt.comp_of_eq hcont.continuousAt (by simp)
    exact (hc.tendsto.isBigO_one ℂ).mono nhdsWithin_le_nhds
  have hO_prod : (fun x : ℝ ↦ Z (1 + (x : ℂ)) ^ 3 * Z (1 + (x : ℂ) + (t : ℂ) * I) ^ 4 *
      Z (1 + (x : ℂ) + 2 * (t : ℂ) * I)) =O[𝓝[>] 0] fun x : ℝ ↦ (x : ℂ) := by
    have h1 := ((hO_pole.pow 3).mul (hO_zero.pow 4)).mul hO_two
    refine h1.congr' (EventuallyEq.rfl) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
    field_simp [hx0]
  have hO_lb : (fun _ : ℝ ↦ (1 : ℝ)) =O[𝓝[>] 0] fun x : ℝ ↦
      Z (1 + (x : ℂ)) ^ 3 * Z (1 + (x : ℂ) + (t : ℂ) * I) ^ 4 *
        Z (1 + (x : ℂ) + 2 * (t : ℂ) * I) := by
    refine Asymptotics.IsBigO.of_bound' <| eventually_nhdsWithin_of_forall fun x hx ↦ ?_
    have hx' : 1 < 1 + x := by linarith [Set.mem_Ioi.mp hx]
    have h341 := norm_dedekindZeta_three_four_one K hx' t
    have heq0 : Z (1 + (x : ℂ)) = dedekindZeta K ((1 + x : ℝ) : ℂ) := by
      rw [hZ_eq _ (by simpa using hx')]
      push_cast
      rfl
    have heq1 : Z (1 + (x : ℂ) + (t : ℂ) * I) =
        dedekindZeta K (((1 + x : ℝ) : ℂ) + (t : ℂ) * I) := by
      rw [hZ_eq _ (by simpa using hx')]
      push_cast
      rfl
    have heq2 : Z (1 + (x : ℂ) + 2 * (t : ℂ) * I) =
        dedekindZeta K (((1 + x : ℝ) : ℂ) + 2 * (t : ℂ) * I) := by
      rw [hZ_eq _ (by simpa using hx')]
      push_cast
      rfl
    rw [heq0, heq1, heq2, norm_mul, norm_mul, norm_pow, norm_pow, norm_one]
    exact h341
  have hcontra := (hO_lb.trans hO_prod).norm_right
  simp only [norm_real] at hcontra
  exact Asymptotics.isLittleO_irrefl (Filter.Frequently.of_forall fun _ ↦ one_ne_zero)
    (hcontra.of_norm_right.trans_isLittleO (Asymptotics.isLittleO_id_one.mono nhdsWithin_le_nhds))

end TrigonometricPositivityAndNonvanishing

section Examples

private lemma absNorm_map_ringOfIntegersEquiv (I : Ideal (𝓞 ℚ)) :
    Ideal.absNorm (I.map (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ)) = Ideal.absNorm I := by
  by_cases hI : I = ⊥
  · subst hI
    simp
  have hmap : I.map (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ) ≠ ⊥ := by
    intro h0
    apply hI
    have := congrArg (Ideal.map (Rat.ringOfIntegersEquiv.symm : ℤ →+* 𝓞 ℚ)) h0
    simpa [Ideal.map_map] using this
  rw [Ideal.absNorm_of_ne_bot hmap, Ideal.absNorm_of_ne_bot hI, Submodule.cardQuot_apply,
    Submodule.cardQuot_apply]
  let e : (𝓞 ℚ ⧸ I) ≃+* (ℤ ⧸ I.map (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ)) :=
    Ideal.quotientEquiv I (I.map (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ)) Rat.ringOfIntegersEquiv rfl
  exact (Nat.card_congr e.toEquiv).symm

private lemma dedekindZeta_rat_eq_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta ℚ s = riemannZeta s := by
  rw [← LSeries_one_eq_riemannZeta hs]
  refine LSeries_congr (fun {n} _ ↦ ?_) s
  have hcomp₁ :
      (Rat.ringOfIntegersEquiv.symm : ℤ →+* 𝓞 ℚ).comp (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ) =
        RingHom.id _ := by
    ext x
    simp
  have hcomp₂ :
      (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ).comp (Rat.ringOfIntegersEquiv.symm : ℤ →+* 𝓞 ℚ) =
        RingHom.id _ := by
    ext x
    simp
  have hcard : Nat.card {I : Ideal (𝓞 ℚ) // Ideal.absNorm I = n} = 1 := by
    let e : {I : Ideal (𝓞 ℚ) // Ideal.absNorm I = n} ≃ {J : Ideal ℤ // Ideal.absNorm J = n} :=
      { toFun := fun I ↦ ⟨I.val.map (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ),
          (absNorm_map_ringOfIntegersEquiv I.val).trans I.property⟩
        invFun := fun J ↦ ⟨J.val.map (Rat.ringOfIntegersEquiv.symm : ℤ →+* 𝓞 ℚ), by
          have h : (J.val.map (Rat.ringOfIntegersEquiv.symm : ℤ →+* 𝓞 ℚ)).map
              (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ) = J.val := by
            rw [Ideal.map_map, hcomp₂, Ideal.map_id]
          rw [← absNorm_map_ringOfIntegersEquiv, h]
          exact J.property⟩
        left_inv := fun I ↦ Subtype.ext (by
          dsimp only
          rw [Ideal.map_map, hcomp₁, Ideal.map_id])
        right_inv := fun J ↦ Subtype.ext (by
          dsimp only
          rw [Ideal.map_map, hcomp₂, Ideal.map_id]) }
    rw [Nat.card_congr e]
    have : Unique {J : Ideal ℤ // Ideal.absNorm J = n} :=
      { default := ⟨Ideal.span {(n : ℤ)}, by simp⟩
        uniq := fun J ↦ Subtype.ext <| by
          rw [← Int.ideal_span_absNorm_eq_self J.val, J.property] }
    exact Nat.card_unique
  simp [hcard]

-- Non-vacuity check on prime-power vs composite ideals of `𝓞 ℚ`, `[ℚ : ℚ]` bounds, `3-4-1`,
-- and conditional `Re(s) = 1` non-vanishing instantiated at `Z = riemannZeta`.
private example :
    let P2 : Ideal (𝓞 ℚ) := Ideal.span {(2 : 𝓞 ℚ)}
    let P6 : Ideal (𝓞 ℚ) := Ideal.span {(6 : 𝓞 ℚ)}
    Prime P2 ∧ vonMangoldtIdeal ℚ (P2 ^ 2) = Real.log 2 ∧ vonMangoldtIdeal ℚ P6 = 0 := by
  intro P2 P6
  have hP2_int : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)).mpr
      (Int.prime_iff_natAbs_prime.mpr (by simpa using Nat.prime_two))
  have hP2_prime : P2.IsPrime := by
    have hmap : Ideal.map (Rat.ringOfIntegersEquiv.symm : ℤ →+* 𝓞 ℚ) (Ideal.span {(2 : ℤ)}) =
        P2 := by
      rw [Ideal.map_span]
      simp [P2]
    rw [← hmap]
    exact Ideal.map_isPrime_of_surjective Rat.ringOfIntegersEquiv.symm.surjective (by
      intro x hx
      rw [RingHom.mem_ker] at hx
      have hx' : x = 0 :=
        Rat.ringOfIntegersEquiv.symm.injective (hx.trans Rat.ringOfIntegersEquiv.symm.map_zero.symm)
      rw [hx']
      exact Ideal.zero_mem _)
  have hP2_bot : P2 ≠ ⊥ := by
    intro h0
    have : (2 : 𝓞 ℚ) = 0 := Ideal.span_singleton_eq_bot.mp h0
    norm_num at this
  have hP2 : Prime P2 := Ideal.prime_of_isPrime hP2_bot hP2_prime
  refine ⟨hP2, ?_, ?_⟩
  · have hnorm : Ideal.absNorm P2 = 2 := by
      have hmap : P2.map (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ) = Ideal.span {(2 : ℤ)} := by
        rw [Ideal.map_span]
        simp [map_ofNat]
      rw [← absNorm_map_ringOfIntegersEquiv, hmap]
      simp
    rw [vonMangoldtIdeal_pow_of_prime ℚ hP2 (by norm_num), hnorm]
    norm_num
  · rw [vonMangoldtIdeal_eq_zero_iff]
    rintro ⟨Q, k, hQ, hk, hQk⟩
    have hQ6 : Ideal.absNorm (Q ^ k) = 6 := by
      have hmap : P6.map (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ) = Ideal.span {(6 : ℤ)} := by
        rw [Ideal.map_span]
        simp [map_ofNat]
      rw [hQk, ← absNorm_map_ringOfIntegersEquiv, hmap]
      simp
    rw [map_pow] at hQ6
    have : Q.IsPrime := Ideal.isPrime_of_prime hQ
    have hQ_map_prime : (Q.map (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ)).IsPrime :=
      Ideal.map_isPrime_of_surjective Rat.ringOfIntegersEquiv.surjective (by
        intro x hx
        rw [RingHom.mem_ker] at hx
        have hx' : x = 0 :=
          Rat.ringOfIntegersEquiv.injective (hx.trans Rat.ringOfIntegersEquiv.map_zero.symm)
        rw [hx']
        exact Ideal.zero_mem _)
    have hQ_map_bot : Q.map (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ) ≠ ⊥ := by
      intro h0
      apply hQ.ne_zero
      have := congrArg (Ideal.map (Rat.ringOfIntegersEquiv.symm : ℤ →+* 𝓞 ℚ)) h0
      simpa [Ideal.map_map] using this
    have hQ_prime : (Ideal.absNorm Q).Prime := by
      rw [← absNorm_map_ringOfIntegersEquiv]
      exact (Int.prime_absNorm _).mpr (Ideal.prime_of_isPrime hQ_map_bot hQ_map_prime)
    have hd2 : 2 ∣ Ideal.absNorm Q := Nat.prime_two.dvd_of_dvd_pow (by
      rw [hQ6]
      norm_num)
    have hd3 : 3 ∣ Ideal.absNorm Q := Nat.prime_three.dvd_of_dvd_pow (by
      rw [hQ6]
      norm_num)
    have h2eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hQ_prime).mp hd2
    have h3eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hQ_prime).mp hd3
    omega

private example :
    riemannZeta (1 + Complex.I) ≠ 0 ∧
      ‖dedekindZeta ℚ (2 + Complex.I)‖ ≤ (riemannZeta 2).re ^ Module.finrank ℚ ℚ ∧
      ‖deriv (dedekindZeta ℚ) (2 + Complex.I) / dedekindZeta ℚ (2 + Complex.I)‖ ≤
        -(deriv riemannZeta 2 / riemannZeta 2).re * Module.finrank ℚ ℚ ∧
      0 ≤ 3 * (-deriv (dedekindZeta ℚ) 2 / dedekindZeta ℚ 2).re +
        4 * (-deriv (dedekindZeta ℚ) (2 + Complex.I) / dedekindZeta ℚ (2 + Complex.I)).re +
        (-deriv (dedekindZeta ℚ) (2 + 2 * Complex.I) /
          dedekindZeta ℚ (2 + 2 * Complex.I)).re ∧
      1 ≤ ‖dedekindZeta ℚ 2‖ ^ 3 * ‖dedekindZeta ℚ (2 + Complex.I)‖ ^ 4 *
        ‖dedekindZeta ℚ (2 + 2 * Complex.I)‖ := by
  have hs : (1 : ℝ) < (2 + Complex.I).re := by norm_num
  have h2 : (1 : ℝ) < 2 := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact dedekindZeta_extension_ne_zero_of_re_eq_one ℚ (Z := riemannZeta)
      (fun _ hs' ↦ (dedekindZeta_rat_eq_riemannZeta hs').symm)
      ⟨1, riemannZeta_residue_one⟩
      (fun _ _ hs1 ↦ differentiableAt_riemannZeta hs1)
      (by simp) (by simp)
  · simpa using norm_dedekindZeta_le_riemannZeta_pow ℚ hs
  · simpa using norm_logDeriv_dedekindZeta_le_neg_logDeriv_riemannZeta_mul ℚ hs
  · simpa using re_neg_logDeriv_dedekindZeta_three_four_one_nonneg ℚ h2 1
  · simpa using norm_dedekindZeta_three_four_one ℚ h2 1

end Examples

end Cslib.ForMathlib.NumberTheory.DedekindZeta
