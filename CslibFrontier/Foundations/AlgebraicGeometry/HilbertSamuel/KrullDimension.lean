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
  have hspec := (hilbertPoleOrder_spec hrat).1
  rw [(Nat.lt_one_iff.mp (lt_of_not_ge (samuelDim_eq R F ▸ hlt)) : hilbertPoleOrder _ = 0),
    pow_zero, one_mul] at hspec
  let N := (hilbertNumerator (assocGradedPoincareSeries R F)).natDegree + 1
  have hcoeff : (gradedLength (R ⧸ q) (assocGradedPiece R F) N : ℤ) = 0 := by
    rw [← poincareSeries_coeff, ← assocGradedPoincareSeries_eq, hspec, Polynomial.coeff_coe]
    exact_mod_cast Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)
  have : Subsingleton (AssocGradedSummand R F N) := Module.length_eq_zero_iff.mp
    ((ENat.toNat_eq_zero.mp (by
      rw [Module.length_eq_of_surjective (R := R ⧸ q) (S := R) Ideal.Quotient.mk_surjective,
        (assocGradedPieceEquivSummand R F N).length_eq, ← gradedLength_eq]
      exact_mod_cast hcoeff)).resolve_right (hfin N))
  have hqle : F.N N ≤ q • F.N N := fun v hv => by
    have hmem : v ∈ F.N (N + 1) := Submodule.mem_comap.mp ((Submodule.Quotient.subsingleton_iff.mp
      (assocGradedSummandEquivQuot R F N).symm.injective.subsingleton) ▸ Submodule.mem_top :
        (⟨v, hv⟩ : F.N N) ∈ _)
    simpa only [F, Ideal.stableFiltration_N, pow_succ', mul_smul] using hmem
  have hbot : F.N N = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson q (F.N N)
    (IsNoetherian.noetherian _) hqle hq_jac
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  exact hm ((hxreg.pow N) (((Submodule.mem_bot R).mp (hbot ▸
    (Submodule.smul_mem_smul (Ideal.pow_mem_pow hxq N) Submodule.mem_top :
      x ^ N • m ∈ F.N N))).trans (smul_zero _).symm))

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

private lemma natDegree_sub_le_pred_of_eq {P₁ P₂ : Polynomial ℚ} {d : ℕ}
    (hd : 1 ≤ d) (hd₁ : P₁.natDegree = d) (hd₂ : P₂.natDegree = d)
    (hlc : P₁.leadingCoeff = P₂.leadingCoeff) :
    (P₁ - P₂).natDegree ≤ d - 1 := by
  rcases eq_or_ne (P₁ - P₂) 0 with h0 | hne
  · rw [h0, Polynomial.natDegree_zero]; exact Nat.zero_le _
  · by_contra hgt
    push Not at hgt
    have hk : d ≤ (P₁ - P₂).natDegree := by omega
    have hc1 : P₁.coeff d = P₁.leadingCoeff := by rw [← hd₁, Polynomial.leadingCoeff]
    have hc2 : P₂.coeff d = P₂.leadingCoeff := by rw [← hd₂, Polynomial.leadingCoeff]
    have hcoeff : (P₁ - P₂).coeff (P₁ - P₂).natDegree = 0 := by
      rw [Polynomial.coeff_sub]
      rcases eq_or_lt_of_le hk with heq | hlt
      · rw [← heq, hc1, hc2, hlc, sub_self]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hd₁ ▸ hlt),
          Polynomial.coeff_eq_zero_of_natDegree_lt (hd₂ ▸ hlt), sub_zero]
    exact Polynomial.leadingCoeff_ne_zero.mpr hne (by rw [Polynomial.leadingCoeff, hcoeff])

private lemma samuelMultiplicity_pos_of_dim_pos {R M : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] {q : Ideal R} [IsArtinianRing (R ⧸ q)]
    (F : q.Filtration M) (hF : F.Stable) (hd : 1 ≤ samuelDim R F) :
    0 < samuelMultiplicity R F := by
  have hrat := (assocGraded_poincareSeries_rational F hF).2
  have hnonneg : ∀ n, 0 ≤ (assocGradedPoincareSeries R F).coeff n := fun n => by
    rw [assocGradedPoincareSeries_eq]
    exact poincareSeries_coeff_nonneg (R ⧸ q) (assocGradedPiece R F) n
  have he_cast := hilbertMultiplicity_cast_eq hrat hnonneg
  have hpos := hilbertNumerator_eval_one_pos_of_poleOrder_pos hnonneg
    (by rw [← samuelDim_eq]; exact hd)
  rw [samuelMultiplicity_eq]
  omega

private lemma samuelDim_quot_nonZeroDivisor_ge {R M : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] {q : Ideal R} [IsArtinianRing (R ⧸ q)]
    {x : R} (hxq : x ∈ q) {G : q.Filtration M}
    (hG_eq : ∀ n,
      G.N n = ((q.stableFiltration (⊤ : Submodule R M)).N n).comap (LinearMap.lsmul R M x))
    (hfinF : ∀ n, Module.length R (M ⧸ (q.stableFiltration (⊤ : Submodule R M)).N n) ≠ ⊤)
    (hd_pos : 1 ≤ samuelDim R (q.stableFiltration (⊤ : Submodule R M)))
    {NF NQ : ℕ}
    (hNF : ∀ n ≥ NF,
      (hilbertSamuelFunc R (q.stableFiltration (⊤ : Submodule R M)) n : ℚ) =
        (hilbertSamuelPoly R (q.stableFiltration (⊤ : Submodule R M))).eval (n : ℚ))
    (hNQ : ∀ n ≥ NQ,
      (hilbertSamuelFunc R (q.stableFiltration
          (⊤ : Submodule R (M ⧸ LinearMap.range (LinearMap.lsmul R M x)))) n : ℚ) =
        (hilbertSamuelPoly R (q.stableFiltration
          (⊤ : Submodule R (M ⧸ LinearMap.range (LinearMap.lsmul R M x))))).eval (n : ℚ))
    (hdegF : (hilbertSamuelPoly R (q.stableFiltration (⊤ : Submodule R M))).natDegree =
      samuelDim R (q.stableFiltration (⊤ : Submodule R M)))
    (hlcF : (hilbertSamuelPoly R (q.stableFiltration (⊤ : Submodule R M))).leadingCoeff =
      (samuelMultiplicity R (q.stableFiltration (⊤ : Submodule R M)) : ℚ) /
        (((samuelDim R (q.stableFiltration (⊤ : Submodule R M))).factorial : ℕ) : ℚ))
    (hdegQ : (hilbertSamuelPoly R (q.stableFiltration
        (⊤ : Submodule R (M ⧸ LinearMap.range (LinearMap.lsmul R M x))))).natDegree =
      samuelDim R (q.stableFiltration
        (⊤ : Submodule R (M ⧸ LinearMap.range (LinearMap.lsmul R M x))))) :
    samuelDim R (q.stableFiltration (⊤ : Submodule R M)) - 1 ≤
      samuelDim R (q.stableFiltration
        (⊤ : Submodule R (M ⧸ LinearMap.range (LinearMap.lsmul R M x)))) := by
  let f := LinearMap.lsmul R M x
  let F := q.stableFiltration (⊤ : Submodule R M)
  let F_Q := q.stableFiltration (⊤ : Submodule R (M ⧸ LinearMap.range f))
  let D := (hilbertSamuelPoly R F).comp (Polynomial.X + 1) - hilbertSamuelPoly R F
  have hD_nn : ∃ N : ℕ, ∀ n ≥ N, 0 ≤ D.eval (n : ℚ) ∧
      D.eval (n : ℚ) ≤ (hilbertSamuelPoly R F_Q).eval ((1 * n + 1 : ℕ) : ℚ) := by
    refine ⟨max NF NQ, fun n hn => ?_⟩
    have h_diff := hilbertSamuelFunc_le_of_le F F (F.mono n) (hfinF (n + 1))
    have h_G_le := hilbertSamuelFunc_le_of_le F G (fun m hm => (hG_eq (n + 1)).symm ▸
      Submodule.mem_comap.mpr (F.smul_le n (Submodule.smul_mem_smul hxq hm))) (hfinF n)
    have hadd := hilbertSamuelFunc_add_of_exact f (Submodule.mkQ (LinearMap.range f)) G hG_eq
      (Submodule.mkQ_surjective _) (LinearMap.exact_iff.mpr (Submodule.ker_mkQ _)) (n + 1)
    dsimp only [F, F_Q, f] at h_diff h_G_le hadd
    simp only [D, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, one_mul]
    rw [← hNF n ((le_max_left _ _).trans hn), ← Nat.cast_succ,
      ← hNF (n + 1) ((le_max_left _ _).trans hn |>.trans (Nat.le_succ n)),
      ← hNQ (n + 1) ((le_max_right _ _).trans hn |>.trans (Nat.le_succ n))]
    exact ⟨sub_nonneg.mpr (Nat.cast_le.mpr h_diff),
      by rw [← Nat.cast_sub h_diff]; exact Nat.cast_le.mpr (by omega)⟩
  have hD_coeff : ((hilbertSamuelPoly R F).comp (Polynomial.X + 1) - hilbertSamuelPoly R F).coeff
      (samuelDim R F - 1) ≠ 0 := by
    rw [← hdegF, poly_shift_sub_coeff_pred (hdegF.symm ▸ hd_pos), hdegF, hlcF]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (div_ne_zero
      (Nat.cast_ne_zero.mpr (samuelMultiplicity_pos_of_dim_pos F
        (q.stableFiltration_stable ⊤) hd_pos).ne')
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
  exact hdegQ ▸ (Polynomial.le_natDegree_of_ne_zero hD_coeff).trans (natDegree_le_of_comp_le le_rfl
    ⟨hD_nn.choose, fun n hn => (hD_nn.choose_spec n hn).2⟩
    ⟨hD_nn.choose, fun n hn => (hD_nn.choose_spec n hn).1⟩)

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
  let hstF := q.stableFiltration_stable (⊤ : Submodule R M)
  let hstQ := q.stableFiltration_stable (⊤ : Submodule R (M ⧸ LinearMap.range f))
  obtain ⟨G, hG_eq, hG0, hG_st⟩ := stable_comap_of_injective q f hxreg
  have hfinF := (length_quot_filtration_ne_top_of_top F hstF (by simp [F])).1
  have hfinG := (length_quot_filtration_ne_top_of_top G hG_st hG0).1
  have hfinQ := (length_quot_filtration_ne_top_of_top F_Q hstQ (by simp [F_Q])).1
  obtain ⟨NF, hNF⟩ := hilbertSamuel_polynomial_eval_eq F hstF (hfinF 0)
  obtain ⟨NG, hNG⟩ := hilbertSamuel_polynomial_eval_eq G hG_st (hfinG 0)
  obtain ⟨NQ, hNQ⟩ := hilbertSamuel_polynomial_eval_eq F_Q hstQ (hfinQ 0)
  have hpoly : hilbertSamuelPoly R F = hilbertSamuelPoly R G + hilbertSamuelPoly R F_Q :=
    poly_eq_of_eventually_eval_eq ⟨max NF (max NG NQ), fun n hn => by
      rw [Polynomial.eval_add, ← hNF n ((le_max_left _ _).trans hn),
        ← hNG n ((le_max_left _ _).trans ((le_max_right _ _).trans hn)),
        ← hNQ n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))]
      exact_mod_cast hilbertSamuelFunc_add_of_exact f (Submodule.mkQ (LinearMap.range f)) G hG_eq
        (Submodule.mkQ_surjective _) (LinearMap.exact_iff.mpr (Submodule.ker_mkQ _)) n⟩
  have hind := hilbertSamuel_filtration_independence G F hG_st hstF hG0 (by simp [F])
  have hdlF := hilbertSamuel_polynomial_natDegree_and_leadingCoeff F hstF (Or.inr (by simp [F]))
  have hdlG := hilbertSamuel_polynomial_natDegree_and_leadingCoeff G hG_st (Or.inr hG0)
  have hdlQ :=
    hilbertSamuel_polynomial_natDegree_and_leadingCoeff F_Q hstQ (Or.inr (by simp [F_Q]))
  have hd_pos : 1 ≤ samuelDim R F := samuelDim_pos_of_nonZeroDivisor hq_jac hxq hxreg
  have hle_ub : samuelDim R F_Q ≤ samuelDim R F - 1 := by
    rw [← hdlQ.1, show hilbertSamuelPoly R F_Q = hilbertSamuelPoly R F - hilbertSamuelPoly R G from
      eq_sub_of_add_eq' hpoly.symm]
    exact natDegree_sub_le_pred_of_eq hd_pos hdlF.1 (hdlG.1.trans hind.1)
      (hdlF.2.trans (by rw [← hind.1, ← hind.2, hdlG.2]))
  have hge_lb :=
    samuelDim_quot_nonZeroDivisor_ge hxq hG_eq hfinF hd_pos hNF hNQ hdlF.1 hdlF.2 hdlQ.1
  dsimp only [F, F_Q, f] at hle_ub hd_pos hge_lb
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
    have hnontriv : Nontrivial (R ⧸ p₀) := ⟨⟨1, 0, fun h => hp₀_prime.ne_top
      ((Ideal.eq_top_iff_one p₀).mpr ((Submodule.Quotient.mk_eq_zero p₀).mp h))⟩⟩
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
      change (l ⟨n + 1, by omega⟩).asIdeal = m
      dsimp only [m]; rw [← hlast]; congr 2; ext; simp [hlen]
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
  have hrat : ∃ (s : ℕ) (f : Polynomial ℤ), (1 - PowerSeries.X) ^ s *
      poincareSeries ℚ (MvPolynomial.homogeneousSubmodule (Fin 0) ℚ) = (f : PowerSeries ℤ) :=
    ⟨0, Polynomial.C 1, by simpa only [pow_zero, one_mul] using h⟩
  obtain ⟨hd, hg⟩ := eq_hilbertPoleOrder_and_numerator (d := 0) (g := Polynomial.C 1)
    (by simpa only [pow_zero, one_mul] using h) (Or.inl rfl)
  have hmult : (hilbertMultiplicity
      (poincareSeries ℚ (MvPolynomial.homogeneousSubmodule (Fin 0) ℚ)) : ℤ) = 1 := by
    rw [hilbertMultiplicity_cast_eq hrat (poincareSeries_coeff_nonneg ℚ _), hg, Polynomial.eval_C]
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
  have hrat : ∃ (s : ℕ) (f : Polynomial ℤ), (1 - PowerSeries.X) ^ s *
      poincareSeries ℚ (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ) = (f : PowerSeries ℤ) :=
    ⟨2, Polynomial.C 1, h⟩
  obtain ⟨hd, hg⟩ := eq_hilbertPoleOrder_and_numerator h (by simp)
  have hmult : (hilbertMultiplicity
      (poincareSeries ℚ (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ)) : ℤ) = 1 := by
    rw [hilbertMultiplicity_cast_eq hrat (poincareSeries_coeff_nonneg ℚ _), hg, Polynomial.eval_C]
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
      rw [hilbertMultiplicity_cast_eq ⟨1, Polynomial.C 1, by simpa only [pow_one] using hp⟩
        (poincareSeries_coeff_nonneg ℚ 𝒜), hg, Polynomial.eval_C]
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
