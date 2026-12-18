/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.AlgebraicGeometry.HilbertSamuel.AssociatedGraded
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Regular.IsSMulRegular

import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Regular-Element Dimension Drop and the Krull–Chevalley–Samuel Dimension Theorem

Pure-algebraic development (`assert_not_exists Real`, `assert_not_exists Complex`) of
Hilbert–Samuel dimension reduction modulo regular elements in the Jacobson radical and the
four-way Krull–Chevalley–Samuel dimension theorem for Noetherian local rings, together with
concrete `private example` witnesses.

## Main results

* `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.samuelDim_quot_nonZeroDivisor_eq`:
  dimension drop `d(M / xM) + 1 = d(M)` for non-zero-divisors `x ∈ q ⊆ Ring.jacobson R`.
* `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.krull_chevalley_samuel_dimension_theorem`:
  four-way equality `samuelDim R (m.stableFiltration ⊤) = m.height = ringKrullDim R = δ(R)` for
  any Noetherian local ring `(R, m)`.

## References

* M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra* [AtiyahMacdonald1969].
* H. Matsumura, *Commutative Ring Theory* [Matsumura1986].
-/

assert_not_exists Real
assert_not_exists Complex

public section

noncomputable section

namespace Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel

open scoped BigOperators DirectSum Pointwise

/-! ### 1. Regular-element dimension drop and Krull–Chevalley–Samuel dimension theorem -/

section KrullDimensionTheorem

private lemma samuelDim_pos_of_nonZeroDivisor {R M : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Nontrivial M]
    {q : Ideal R} [IsArtinianRing (R ⧸ q)] (hq_jac : q ≤ Ring.jacobson R)
    {x : R} (hxq : x ∈ q) (hxreg : IsSMulRegular M x) :
    1 ≤ samuelDim R (q.stableFiltration (⊤ : Submodule R M)) := by
  let F := q.stableFiltration (⊤ : Submodule R M)
  obtain ⟨hfin, hrat⟩ := assocGraded_poincareSeries_rational F (q.stableFiltration_stable ⊤)
  by_contra hlt
  obtain ⟨hspec, _⟩ := hilbertPoleOrder_spec hrat
  rw [(samuelDim_eq R F).symm.trans (Nat.eq_zero_of_not_pos hlt), pow_zero, one_mul] at hspec
  let N := (hilbertNumerator (assocGradedPoincareSeries R F)).natDegree + 1
  have : Subsingleton (AssocGradedSummand R F N) := Module.length_eq_zero_iff.mp
    ((ENat.toNat_eq_zero.mp (by
      rw [Module.length_eq_of_surjective (R := R ⧸ q) (S := R) Ideal.Quotient.mk_surjective,
        (assocGradedPieceEquivSummand R F N).length_eq, ← gradedLength_eq]
      exact_mod_cast (by
        rw [← poincareSeries_coeff, ← assocGradedPoincareSeries_eq, hspec, Polynomial.coeff_coe]
        exact_mod_cast Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _) :
        (gradedLength (R ⧸ q) (assocGradedPiece R F) N : ℤ) = 0))).resolve_right (hfin N))
  have hbot : F.N N = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson q (F.N N)
    (IsNoetherian.noetherian _) (fun v hv => by
      simpa only [F, Ideal.stableFiltration_N, pow_succ', mul_smul] using
        (Submodule.mem_comap.mp ((Submodule.Quotient.subsingleton_iff.mp
          (assocGradedSummandEquivQuot R F N).symm.injective.subsingleton) ▸ Submodule.mem_top :
            (⟨v, hv⟩ : F.N N) ∈ _) : v ∈ F.N (N + 1))) hq_jac
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  exact hm ((hxreg.pow N) (((Submodule.mem_bot R).mp (hbot ▸ (Submodule.smul_mem_smul
    (Ideal.pow_mem_pow hxq N) Submodule.mem_top : x ^ N • m ∈ F.N N))).trans (smul_zero _).symm))

private lemma poly_shift_sub_coeff_pred {P : Polynomial ℚ} (hd : 1 ≤ P.natDegree) :
    (P.comp (Polynomial.X + 1) - P).coeff (P.natDegree - 1) =
      (P.natDegree : ℚ) * P.leadingCoeff := by
  set d := P.natDegree
  nth_rw 1 2 [P.as_sum_range_C_mul_X_pow]
  simp_rw [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.pow_comp, Polynomial.X_comp, ← Finset.sum_sub_distrib, ← mul_sub]
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
    Polynomial.coeff_X_add_one_pow, Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single d (fun i hi hid => by
      rcases (by rw [Finset.mem_range] at hi; omega : i ≤ d - 1).eq_or_lt with rfl | hlt
      · simp
      · simp [Nat.choose_eq_zero_of_lt hlt, hlt.ne'])
    (fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) h)]
  simp only [(Nat.choose_symm hd).trans (Nat.choose_one_right d),
    (Nat.sub_lt hd Nat.zero_lt_one).ne, ↓reduceIte, sub_zero, d]
  rw [Polynomial.leadingCoeff, mul_comm]

/-- **Dimension reduction modulo a regular element** (Atiyah–Macdonald 1969; Matsumura 1986):
if `x ∈ q` is a non-zero-divisor on `M ≠ 0` and `q ⊆ J(R)`, then
`d(M / xM) + 1 = d(M)`. -/
theorem samuelDim_quot_nonZeroDivisor_eq {R M : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Nontrivial M]
    {q : Ideal R} [IsArtinianRing (R ⧸ q)] (hq_jac : q ≤ Ring.jacobson R)
    {x : R} (hxq : x ∈ q) (hxreg : IsSMulRegular M x) :
    samuelDim R (q.stableFiltration
        (⊤ : Submodule R (M ⧸ LinearMap.range (LinearMap.lsmul R M x)))) + 1 =
      samuelDim R (q.stableFiltration (⊤ : Submodule R M)) := by
  let f := LinearMap.lsmul R M x
  let F := q.stableFiltration (⊤ : Submodule R M)
  let F_Q := q.stableFiltration (⊤ : Submodule R (M ⧸ LinearMap.range f))
  have hd_pos : 1 ≤ samuelDim R F := samuelDim_pos_of_nonZeroDivisor hq_jac hxq hxreg
  obtain ⟨hmax, heq⟩ := hilbertSamuel_add_of_exact (q := q) f (Submodule.mkQ _) hxreg
    (Submodule.mkQ_surjective _) (LinearMap.exact_iff.mpr (Submodule.ker_mkQ _))
  have hlt : samuelDim R F_Q < samuelDim R F := lt_of_le_of_ne (hmax ▸ le_max_right _ _)
    fun hdim_eq => (samuelMultiplicity_pos_of_dim_pos F_Q (hd_pos.trans_eq hdim_eq.symm)).ne'
      (add_eq_left.mp (heq hdim_eq.symm).symm)
  obtain ⟨G, hG_eq, _, _⟩ := stable_comap_of_injective q f hxreg
  have hfinF :=
    (length_quot_filtration_ne_top_of_top F (q.stableFiltration_stable ⊤) (by simp [F])).1
  obtain ⟨⟨NF, hNF⟩, _, hdlF⟩ := hilbertSamuel_polynomial_existsUnique F
    (q.stableFiltration_stable ⊤) (hfinF 0)
  obtain ⟨⟨NQ, hNQ⟩, _, hdlQ⟩ := hilbertSamuel_polynomial_existsUnique F_Q
    (q.stableFiltration_stable ⊤)
    ((length_quot_filtration_ne_top_of_top F_Q (q.stableFiltration_stable ⊤) (by simp [F_Q])).1 0)
  obtain ⟨hdegF, hlcF⟩ := hdlF (Or.inr (by simp [F]))
  let D := (hilbertSamuelPoly R F).comp (Polynomial.X + 1) - hilbertSamuelPoly R F
  have hD_nn : ∀ n ≥ max NF NQ, 0 ≤ D.eval (n : ℚ) ∧
      D.eval (n : ℚ) ≤ (hilbertSamuelPoly R F_Q).eval ((1 * n + 1 : ℕ) : ℚ) := fun n hn => by
    have h_diff := hilbertSamuelFunc_le_of_le F F (F.mono n) (hfinF (n + 1))
    have h_G_le := hilbertSamuelFunc_le_of_le F G (fun m hm => (hG_eq (n + 1)).symm ▸
      Submodule.mem_comap.mpr (F.smul_le n (Submodule.smul_mem_smul hxq hm))) (hfinF n)
    have hadd := hilbertSamuelFunc_add_of_exact f (Submodule.mkQ _) G (n + 1) (hG_eq (n + 1))
      (Submodule.mkQ_surjective _) (LinearMap.exact_iff.mpr (Submodule.ker_mkQ _))
    dsimp only [F, F_Q, f] at h_diff h_G_le hadd
    simp only [D, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, one_mul]
    rw [← hNF n ((le_max_left _ _).trans hn), ← Nat.cast_succ,
      ← hNF (n + 1) (((le_max_left _ _).trans hn).trans (Nat.le_succ n)),
      ← hNQ (n + 1) (((le_max_right _ _).trans hn).trans (Nat.le_succ n))]
    dsimp only [F, F_Q, f]
    exact ⟨sub_nonneg.mpr (Nat.cast_le.mpr h_diff),
      (Nat.cast_sub (R := ℚ) h_diff) ▸ Nat.cast_le.mpr (by omega)⟩
  have hD_coeff : D.coeff (samuelDim R F - 1) ≠ 0 := by
    rw [← hdegF, poly_shift_sub_coeff_pred (hdegF.symm ▸ hd_pos), hdegF, hlcF]
    exact (mul_pos (Nat.cast_pos.mpr hd_pos) (div_pos
      (Nat.cast_pos.mpr (samuelMultiplicity_pos_of_dim_pos F hd_pos))
      (Nat.cast_pos.mpr (Nat.factorial_pos _)))).ne'
  have hge : samuelDim R F - 1 ≤ samuelDim R F_Q := by
    rw [← (hdlQ (Or.inr (by simp [F_Q]))).1]
    exact (Polynomial.le_natDegree_of_ne_zero hD_coeff).trans (natDegree_le_of_comp_le
      ⟨max NF NQ, fun n hn => (hD_nn n hn).2⟩ ⟨max NF NQ, fun n hn => (hD_nn n hn).1⟩)
  dsimp only [F, F_Q, f] at hd_pos hlt hge
  omega

private lemma ltSeries_length_le_samuelDim (R : Type*) [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] :
    ∀ (n : ℕ) (l : LTSeries (PrimeSpectrum R)),
      l.length = n → l.last.asIdeal = IsLocalRing.maximalIdeal R →
      n ≤ samuelDim R ((IsLocalRing.maximalIdeal R).stableFiltration
        (⊤ : Submodule R (R ⧸ (l 0).asIdeal)))
  | 0, _, _, _ => Nat.zero_le _
  | n + 1, l, hlen, hlast => by
    let m := IsLocalRing.maximalIdeal R
    let p₀ := (l 0).asIdeal
    let i₁ : Fin (l.length + 1) := ⟨1, by omega⟩
    let p₁ := (l i₁).asIdeal
    have hp₀_prime : p₀.IsPrime := (l 0).isPrime
    have h01 : p₀ < p₁ := l.step ⟨0, by omega⟩
    obtain ⟨x, hxp₁, hxnp₀⟩ := not_le_iff_exists_mem_notMem.mp h01.not_ge
    have hp₁m : p₁ ≤ m := by
      have hle : l i₁ ≤ l.last := (l.rel_or_eq_of_le (Fin.le_last i₁)).elim (·.le) le_of_eq
      change p₁ ≤ l.last.asIdeal at hle
      rwa [hlast] at hle
    have hxm : x ∈ m := hp₁m hxp₁
    have : IsDomain (R ⧸ p₀) := Ideal.Quotient.isDomain p₀
    have hreg : IsSMulRegular (R ⧸ p₀) x := fun y₁ y₂ hy =>
      mul_left_cancel₀ (Ideal.Quotient.eq_zero_iff_mem.not.mpr hxnp₀)
        (by simpa only [Algebra.smul_def, Ideal.Quotient.algebraMap_eq] using hy)
    have : Module.Finite R (R ⧸ p₀) :=
      Module.Finite.of_surjective (Submodule.mkQ p₀) (Submodule.mkQ_surjective p₀)
    have : m.IsMaximal := IsLocalRing.maximalIdeal.isMaximal R
    let : Field (R ⧸ m) := Ideal.Quotient.field m
    have hjac : m ≤ Ring.jacobson R := (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge
    have hdrop := samuelDim_quot_nonZeroDivisor_eq (R := R) (M := R ⧸ p₀) hjac hxm hreg
    let g₀ : (R ⧸ p₀) →ₗ[R] (R ⧸ p₁) := Submodule.factor h01.le
    have hker : LinearMap.range (LinearMap.lsmul R (R ⧸ p₀) x) ≤ LinearMap.ker g₀ := by
      rintro _ ⟨y, rfl⟩
      induction y using Submodule.Quotient.induction_on with | _ r =>
      change Submodule.Quotient.mk (x * r) = (0 : R ⧸ p₁)
      exact (Submodule.Quotient.mk_eq_zero p₁).mpr (p₁.mul_mem_right r hxp₁)
    let g := Submodule.liftQ _ g₀ hker
    have hgsurj : Function.Surjective g := fun y => by
      obtain ⟨z, rfl⟩ := Submodule.factor_surjective h01.le y
      exact ⟨Submodule.Quotient.mk z, rfl⟩
    have hsurj_le := samuelDim_le_of_surjective (q := m) g hgsurj
    let l' : LTSeries (PrimeSpectrum R) :=
      { length := n
        toFun := fun i => l ⟨i.val + 1, by omega⟩
        step := fun i => l.step ⟨i.val + 1, by omega⟩ }
    have hl'last : l'.last.asIdeal = m := by
      have hidx : (⟨n + 1, by omega⟩ : Fin (l.length + 1)) = Fin.last l.length :=
        Fin.ext (by simp [hlen])
      change (l ⟨n + 1, by omega⟩).asIdeal = m
      rw [hidx]
      exact hlast
    have hih := ltSeries_length_le_samuelDim R n l' rfl hl'last
    change n ≤ samuelDim R (m.stableFiltration (⊤ : Submodule R (R ⧸ p₁))) at hih
    exact (Nat.succ_le_succ (hih.trans hsurj_le)).trans hdrop.le

/-- **Krull–Chevalley–Samuel dimension theorem** (Atiyah–Macdonald 1969; Matsumura 1986):
for any Noetherian local ring `(R, 𝔪)`,
the Hilbert–Samuel dimension `d(R)` of its `𝔪`-adic filtration, the height `ht(𝔪)`, the Krull
dimension `dim(R)`, and Chevalley–Samuel's parameter count `δ(R)` (minimal number of generators of
an `𝔪`-primary ideal) all coincide. -/
theorem krull_chevalley_samuel_dimension_theorem (R : Type*) [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] :
    let m := IsLocalRing.maximalIdeal R
    (samuelDim R (m.stableFiltration (⊤ : Submodule R R)) : ℕ∞) = m.height ∧
      (m.height : WithBot ℕ∞) = ringKrullDim R ∧
      (samuelDim R (m.stableFiltration (⊤ : Submodule R R)) : ℕ∞) =
        sInf {n : ℕ∞ | ∃ (s : ℕ) (a : Fin s → R),
          n = (s : ℕ∞) ∧ (Ideal.span (Set.range a)).radical = m} := by
  let m := IsLocalRing.maximalIdeal R
  let S : Set ℕ∞ := {n : ℕ∞ | ∃ (s : ℕ) (a : Fin s → R),
    n = (s : ℕ∞) ∧ (Ideal.span (Set.range a)).radical = m}
  have hm_max : m.IsMaximal := IsLocalRing.maximalIdeal.isMaximal R
  let : Field (R ⧸ m) := Ideal.Quotient.field m
  have hd_le_delta : (samuelDim R (m.stableFiltration (⊤ : Submodule R R)) : ℕ∞) ≤ sInf S := by
    refine le_sInf fun n ⟨s, a, hn, hq⟩ => ?_
    let q := Ideal.span (Set.range a)
    have hrad : m.radical ≤ q.radical := by rw [hm_max.isPrime.radical, hq]
    have : IsArtinianRing (R ⧸ q) := isArtinianRing_quot_of_le_radical hrad
    have hdim_eq := samuelDim_eq_of_radical_eq (M := R) (hq.trans hm_max.isPrime.radical.symm)
    have hserre := (assocGraded_serre_of_span (q.stableFiltration (⊤ : Submodule R R))
      (q.stableFiltration_stable ⊤) a rfl).2.2
    rw [hn, ← hdim_eq]
    exact_mod_cast hserre
  have hdelta_le_ht : sInf S ≤ m.height := by
    have : m.IsPrime := hm_max.isPrime
    obtain ⟨T, hm_min, hT_card⟩ := Ideal.exists_finset_card_eq_height_of_isNoetherianRing m
    let e : T ≃ Fin T.card := Finset.equivFin T
    let a : Fin T.card → R := fun i => (e.symm i).val
    have hrange : Set.range a = (T : Set R) := by
      ext x; simp only [Set.mem_range, Finset.mem_coe, a]
      exact ⟨fun ⟨i, hi⟩ => hi ▸ (e.symm i).property, fun hx => ⟨e ⟨x, hx⟩, by simp⟩⟩
    have hmin_eq : (Ideal.span (T : Set R)).minimalPrimes = {m} := by
      ext p
      refine ⟨fun hp => ?_, fun hp => hp ▸ hm_min⟩
      have : p.IsPrime := hp.isPrime
      exact le_antisymm (IsLocalRing.le_maximalIdeal_of_isPrime p)
        (hm_min.2 ⟨hp.isPrime, hp.le⟩ (IsLocalRing.le_maximalIdeal_of_isPrime p))
    have hrad : (Ideal.span (Set.range a)).radical = m := by
      rw [hrange, ← Ideal.sInf_minimalPrimes, hmin_eq, sInf_singleton]
    exact (sInf_le (s := S) (a := (T.card : ℕ∞)) ⟨T.card, a, rfl, hrad⟩).trans hT_card.le
  have hht_le_d : m.height ≤ (samuelDim R (m.stableFiltration (⊤ : Submodule R R)) : ℕ∞) := by
    have : m.IsPrime := hm_max.isPrime
    obtain ⟨l, hl_last, hl_len⟩ := Ideal.exists_ltSeries_length_eq_height m
    have hlen := ltSeries_length_le_samuelDim R l.length l rfl
      (by rw [hl_last])
    have hsurj := samuelDim_le_of_surjective (q := m) (Submodule.mkQ (l 0).asIdeal)
      (Submodule.mkQ_surjective _)
    rw [← hl_len]
    exact_mod_cast hlen.trans hsurj
  exact ⟨le_antisymm (hd_le_delta.trans hdelta_le_ht) hht_le_d,
    IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
    le_antisymm hd_le_delta (hdelta_le_ht.trans hht_le_d)⟩

end KrullDimensionTheorem

section Witnesses

private example :
    hilbertPoleOrder (poincareSeries ℚ (MvPolynomial.homogeneousSubmodule (Fin 0) ℚ)) = 0 ∧
      hilbertMultiplicity (poincareSeries ℚ (MvPolynomial.homogeneousSubmodule (Fin 0) ℚ)) = 1 ∧
      gradedHilbertPoly (poincareSeries ℚ (MvPolynomial.homogeneousSubmodule (Fin 0) ℚ)) = 0 := by
  have h : poincareSeries ℚ (MvPolynomial.homogeneousSubmodule (Fin 0) ℚ) =
      (Polynomial.C (1 : ℤ) : PowerSeries ℤ) := by
    have h0 := poincareSeries_mvPolynomial ℚ 0
    rw [pow_zero, one_mul, Module.length_eq_finrank, Module.finrank_self, Nat.cast_one,
      ENat.toNat_one, Int.ofNat_one] at h0
    exact h0
  obtain ⟨hd, hg⟩ := eq_hilbertPoleOrder_and_numerator (d := 0) (g := Polynomial.C 1)
    (by simpa only [pow_zero, one_mul] using h) (Or.inl rfl)
  have hmult : (hilbertMultiplicity
      (poincareSeries ℚ (MvPolynomial.homogeneousSubmodule (Fin 0) ℚ)) : ℤ) = 1 := by
    rw [hilbertMultiplicity_cast_eq (poincareSeries_coeff_nonneg ℚ _), hg, Polynomial.eval_C]
  exact ⟨hd, by exact_mod_cast hmult, gradedHilbertPoly_eq_zero_of_poleOrder_zero hd⟩

private example :
    hilbertPoleOrder (poincareSeries ℚ (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ)) = 2 ∧
      hilbertMultiplicity (poincareSeries ℚ (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ)) = 1 := by
  have h : (1 - PowerSeries.X) ^ 2 *
      poincareSeries ℚ (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ) =
      (Polynomial.C (1 : ℤ) : PowerSeries ℤ) := by
    have h0 := poincareSeries_mvPolynomial ℚ 2
    rw [Module.length_eq_finrank, Module.finrank_self, Nat.cast_one,
      ENat.toNat_one, Int.ofNat_one] at h0
    exact h0
  obtain ⟨hd, hg⟩ := eq_hilbertPoleOrder_and_numerator h (by simp)
  have hmult : (hilbertMultiplicity
      (poincareSeries ℚ (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ)) : ℤ) = 1 := by
    rw [hilbertMultiplicity_cast_eq (poincareSeries_coeff_nonneg ℚ _), hg, Polynomial.eval_C]
  exact ⟨hd, by exact_mod_cast hmult⟩

private example :
    hilbertPoleOrder (poincareSeries ℚ (homogQuotPiece
        (MvPolynomial.homogeneousSubmodule (Fin 1) ℚ)
        (((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) ^ 3) •
          (⊤ : Submodule (MvPolynomial (Fin 1) ℚ) (MvPolynomial (Fin 1) ℚ))))) = 0 ∧
      hilbertMultiplicity (poincareSeries ℚ (homogQuotPiece
        (MvPolynomial.homogeneousSubmodule (Fin 1) ℚ)
        (((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) ^ 3) •
          (⊤ : Submodule (MvPolynomial (Fin 1) ℚ) (MvPolynomial (Fin 1) ℚ))))) = 3 := by
  let A := MvPolynomial (Fin 1) ℚ
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 1) ℚ
  let f : A := MvPolynomial.X 0 ^ 3
  let : GradedAlgebra 𝒜 := MvPolynomial.gradedAlgebra
  have hf_hom : f ∈ 𝒜 3 := by
    dsimp only [𝒜]
    rw [MvPolynomial.mem_homogeneousSubmodule]
    simpa only [f, one_mul] using (MvPolynomial.isHomogeneous_X ℚ (0 : Fin 1)).pow 3
  have hreg : IsSMulRegular A f := fun a b hab =>
    mul_left_cancel₀ (pow_ne_zero 3 (MvPolynomial.X_ne_zero (0 : Fin 1))) hab
  obtain ⟨_, hbez_d, hbez_e⟩ := hilbert_hypersurface_section_bezout 𝒜 𝒜
    (fun i => MvPolynomial.X i) (fun i => MvPolynomial.isHomogeneous_X ℚ i)
    MvPolynomial.adjoin_range_X (by omega) hf_hom hreg
  have hp : (1 - PowerSeries.X) * poincareSeries ℚ 𝒜 = (Polynomial.C (1 : ℤ) : PowerSeries ℤ) := by
    have hp0 := poincareSeries_mvPolynomial ℚ 1
    rw [pow_one, Module.length_eq_finrank, Module.finrank_self, Nat.cast_one,
      ENat.toNat_one, Int.ofNat_one] at hp0
    exact hp0
  obtain ⟨hd, hg⟩ := eq_hilbertPoleOrder_and_numerator (d := 1) (g := Polynomial.C 1)
    (by simpa only [pow_one] using hp) (by simp)
  have he : hilbertMultiplicity (poincareSeries ℚ 𝒜) = 1 := by
    have hcast : (hilbertMultiplicity (poincareSeries ℚ 𝒜) : ℤ) = 1 := by
      rw [hilbertMultiplicity_cast_eq (poincareSeries_coeff_nonneg ℚ 𝒜), hg, Polynomial.eval_C]
    exact_mod_cast hcast
  exact ⟨hbez_d.trans (by rw [hd]), hbez_e.trans (by rw [he, mul_one])⟩

private example :
    (samuelDim ℚ ((IsLocalRing.maximalIdeal ℚ).stableFiltration (⊤ : Submodule ℚ ℚ)) : ℕ∞) = 0 ∧
      ringKrullDim ℚ = 0 := by
  obtain ⟨h1, h2, _⟩ := krull_chevalley_samuel_dimension_theorem ℚ
  have hht : (IsLocalRing.maximalIdeal ℚ).height = 0 := by
    rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.height_bot]
  exact ⟨h1.trans hht, h2.symm.trans (by rw [hht]; rfl)⟩

private example :
    (samuelDim (PowerSeries ℚ)
        ((IsLocalRing.maximalIdeal (PowerSeries ℚ)).stableFiltration
          (⊤ : Submodule (PowerSeries ℚ) (PowerSeries ℚ))) : ℕ∞) = 1 ∧
      ringKrullDim (PowerSeries ℚ) = 1 := by
  obtain ⟨h1, h2, _⟩ := krull_chevalley_samuel_dimension_theorem (PowerSeries ℚ)
  have hkr : ringKrullDim (PowerSeries ℚ) = 1 :=
    IsDiscreteValuationRing.ringKrullDim_eq_one (PowerSeries ℚ)
  have hht : ((IsLocalRing.maximalIdeal (PowerSeries ℚ)).height : WithBot ℕ∞) = 1 := h2.trans hkr
  exact ⟨h1.trans (WithBot.coe_injective hht), hkr⟩

end Witnesses
end Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel
