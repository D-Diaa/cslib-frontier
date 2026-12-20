/-
Copyright (c) 2026 Axiom Math, The FLT Project, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math, The FLT Project, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.NumberField.DedekindZeta

import CslibFrontier.Foundations.NumberTheory.DedekindZeta.MixedThetaMellin
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Meromorphic continuation of the Dedekind zeta function

Uncompletes the ideal-class weak functional-equation pairs `classThetaPair` using the entire
reciprocal factor `zetaGammaReciprocal K` and `dslope (zetaGammaReciprocal K) 0` to cancel the
simple pole at `s = 0`, establishing holomorphic continuation of `NumberField.dedekindZeta K`
to `ℂ \ {1}` ([Hecke1917Zeta, §§3–4, pp. 84–89]).

Adapted from `AxiomMath/DedekindZetaZeroFree`
(`https://github.com/AxiomMath/DedekindZetaZeroFree`, commit
`15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4`, Apache 2.0, `HolomorphicContinuation`,
`WeakFunctionalEquationUncompletion`, and `ReciprocalGammaFactor`), directly using Mathlib's
`dslope` and `WeakFEPair`.

## Main results

* `Cslib.ForMathlib.NumberTheory.DedekindZeta.zetaContinuation`: there exists
  `f : ℂ → ℂ` holomorphic on `{1}ᶜ` agreeing with `NumberField.dedekindZeta K` on `1 < s.re`
  ([Hecke1917Zeta, §§3–4, pp. 84–89]).

## References

* E. Hecke, *Über die Zetafunktion beliebiger algebraischer Zahlkörper* [Hecke1917Zeta], §§3–4,
  pp. 84–89.
-/

public section

noncomputable section

open NumberField NumberField.InfinitePlace NumberField.Units

namespace Cslib.ForMathlib.NumberTheory.DedekindZeta

variable (K : Type*) [Field K] [NumberField K]

private def zetaGammaReciprocal (s : ℂ) : ℂ :=
  (Real.sqrt |(discr K : ℝ)| : ℂ) ^ (-s) *
    (Complex.Gammaℝ s)⁻¹ ^ nrRealPlaces K * (Complex.Gammaℂ s)⁻¹ ^ nrComplexPlaces K

private theorem zetaGammaReciprocal_differentiable :
    Differentiable ℂ (zetaGammaReciprocal K) := by
  have hdisc : (Real.sqrt |(discr K : ℝ)| : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))).ne'
  refine Differentiable.mul
    ((differentiable_neg.const_cpow (Or.inl hdisc)).mul
      (Complex.differentiable_Gammaℝ_inv.pow _))
    (Complex.differentiable_Gammaℂ_inv.pow _)

private theorem zetaGammaReciprocal_zero : zetaGammaReciprocal K 0 = 0 := by
  have hsum : nrRealPlaces K + 2 * nrComplexPlaces K = Module.finrank ℚ K :=
    card_add_two_mul_card_eq_rank K
  have hpos : 0 < nrRealPlaces K ∨ 0 < nrComplexPlaces K := by
    have := Module.finrank_pos (R := ℚ) (M := K)
    omega
  have hGr0 : (Complex.Gammaℝ 0)⁻¹ = 0 := by
    rw [show Complex.Gammaℝ 0 = 0 from Complex.Gammaℝ_eq_zero_iff.mpr ⟨0, by simp⟩, inv_zero]
  have hGc0 : (Complex.Gammaℂ 0)⁻¹ = 0 := by
    rw [Complex.Gammaℂ_def, Complex.Gamma_zero, mul_zero, inv_zero]
  unfold zetaGammaReciprocal
  rcases hpos with hr | hc
  · rw [hGr0, zero_pow hr.ne', mul_zero, zero_mul]
  · rw [hGc0, zero_pow hc.ne', mul_zero]

private theorem zetaGammaReciprocal_mul_factor {s : ℂ} (hs : 0 < s.re) :
    zetaGammaReciprocal K s * zetaGammaFactor K s = 1 := by
  have hdisc : (Real.sqrt |(discr K : ℝ)| : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))).ne'
  have hGr : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs
  have hGc : Complex.Gammaℂ s ≠ 0 := by
    rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one]
    exact mul_ne_zero hGr (Complex.Gammaℝ_ne_zero_of_re_pos (by simpa using add_pos hs zero_lt_one))
  unfold zetaGammaReciprocal zetaGammaFactor
  have h1 : (Real.sqrt |(discr K : ℝ)| : ℂ) ^ (-s) *
      (Real.sqrt |(discr K : ℝ)| : ℂ) ^ s = 1 := by
    rw [← Complex.cpow_add _ _ hdisc, neg_add_cancel, Complex.cpow_zero]
  have h2 : (Complex.Gammaℝ s)⁻¹ ^ nrRealPlaces K *
      Complex.Gammaℝ s ^ nrRealPlaces K = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hGr, one_pow]
  have h3 : (Complex.Gammaℂ s)⁻¹ ^ nrComplexPlaces K *
      Complex.Gammaℂ s ^ nrComplexPlaces K = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hGc, one_pow]
  calc
    ((Real.sqrt |(discr K : ℝ)| : ℂ) ^ (-s) *
        (Complex.Gammaℝ s)⁻¹ ^ nrRealPlaces K * (Complex.Gammaℂ s)⁻¹ ^ nrComplexPlaces K) *
        ((Real.sqrt |(discr K : ℝ)| : ℂ) ^ s *
          Complex.Gammaℝ s ^ nrRealPlaces K * Complex.Gammaℂ s ^ nrComplexPlaces K) =
        ((Real.sqrt |(discr K : ℝ)| : ℂ) ^ (-s) * (Real.sqrt |(discr K : ℝ)| : ℂ) ^ s) *
          ((Complex.Gammaℝ s)⁻¹ ^ nrRealPlaces K * Complex.Gammaℝ s ^ nrRealPlaces K) *
          ((Complex.Gammaℂ s)⁻¹ ^ nrComplexPlaces K * Complex.Gammaℂ s ^ nrComplexPlaces K) := by
      ring
    _ = 1 := by rw [h1, h2, h3, mul_one, mul_one]

private def zetaCompletionConst : ℂ :=
  (2 : ℂ) ^ (-(↑(nrRealPlaces K + nrComplexPlaces K) : ℤ)) *
    (torsionOrder K : ℂ) / (Units.regulator K : ℂ)

private theorem zetaCompletionConst_ne_zero : zetaCompletionConst K ≠ 0 := by
  unfold zetaCompletionConst
  refine div_ne_zero (mul_ne_zero (zpow_ne_zero _ (by norm_num))
    (Nat.cast_ne_zero.mpr (torsionOrder_ne_zero K)))
    (Complex.ofReal_ne_zero.mpr (Units.regulator_pos K).ne')

private def classUncompletedZeta (C : ClassGroup (𝓞 K)) (s : ℂ) : ℂ :=
  (zetaCompletionConst K)⁻¹ *
    (zetaGammaReciprocal K s *
        (classThetaPair K (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C))).Λ₀ s -
      dslope (zetaGammaReciprocal K) 0 s -
      zetaGammaReciprocal K s * (1 / (1 - s)))

private theorem differentiableOn_classUncompletedZeta (C : ClassGroup (𝓞 K)) :
    DifferentiableOn ℂ (classUncompletedZeta K C) ({1}ᶜ : Set ℂ) := by
  have hdslope : Differentiable ℂ (dslope (zetaGammaReciprocal K) 0) :=
    differentiableOn_univ.mp <|
      (Complex.differentiableOn_dslope Filter.univ_mem).mpr
        (zetaGammaReciprocal_differentiable K).differentiableOn
  have hrec := zetaGammaReciprocal_differentiable K
  have hlam₀ := (classThetaPair K
    (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C))).differentiable_Λ₀
  intro s hs
  have hs1 : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  have hat : DifferentiableAt ℂ (classUncompletedZeta K C) s := by
    unfold classUncompletedZeta
    exact (((((hrec s).mul (hlam₀ s)).sub (hdslope s)).sub
      ((hrec s).mul ((differentiableAt_const _).div ((differentiableAt_const _).sub
        differentiableAt_id) hs1)))).const_mul _
  exact hat.differentiableWithinAt

private theorem classUncompletedZeta_eq_partialDedekindZeta
    (C : ClassGroup (𝓞 K)) {s : ℂ} (hs : 1 < s.re) :
    classUncompletedZeta K C s = partialDedekindZeta K C s := by
  have hs_pos : 0 < s.re := lt_trans zero_lt_one hs
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs_pos
  let P := classThetaPair K (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C))
  have hdsl : dslope (zetaGammaReciprocal K) 0 s = zetaGammaReciprocal K s * (1 / s) := by
    have h := sub_smul_dslope_of_zero (zetaGammaReciprocal_zero K) s
    rw [sub_zero, smul_eq_mul] at h
    exact eq_mul_inv_iff_mul_eq₀ hs0 |>.mpr (mul_comm s _ ▸ h) |>.trans (by rw [one_div])
  have hlam : P.Λ s = P.Λ₀ s - (1 / s) - 1 / (1 - s) := by
    simp [WeakFEPair.Λ, P, classThetaPair]
  have hunfold : classUncompletedZeta K C s =
      (zetaCompletionConst K)⁻¹ * (zetaGammaReciprocal K s * P.Λ s) := by
    rw [classUncompletedZeta, hdsl, hlam]
    ring
  rw [hunfold, classThetaPair_lambda_eq_of_mk0 K C (inverseClassIdealRepresentative K C)
    (mk0_inverseClassIdealRepresentative K C) hs]
  change (zetaCompletionConst K)⁻¹ * (zetaGammaReciprocal K s *
    (zetaCompletionConst K * zetaGammaFactor K s * partialDedekindZeta K C s)) =
    partialDedekindZeta K C s
  rw [show (zetaCompletionConst K)⁻¹ * (zetaGammaReciprocal K s *
      (zetaCompletionConst K * zetaGammaFactor K s * partialDedekindZeta K C s)) =
      ((zetaCompletionConst K)⁻¹ * zetaCompletionConst K) *
        (zetaGammaReciprocal K s * zetaGammaFactor K s) * partialDedekindZeta K C s by ring,
    inv_mul_cancel₀ (zetaCompletionConst_ne_zero K), zetaGammaReciprocal_mul_factor K hs_pos,
    one_mul, one_mul]

/-- Meromorphic continuation of `NumberField.dedekindZeta K` to the entire complex plane with at
most a simple pole at `s = 1` ([Hecke1917Zeta, §§3–4, pp. 84–89]). -/
theorem zetaContinuation :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f ({1}ᶜ : Set ℂ) ∧
      ∀ s : ℂ, 1 < s.re → f s = NumberField.dedekindZeta K s := by
  refine ⟨fun s ↦ ∑ C : ClassGroup (𝓞 K), classUncompletedZeta K C s, ?_, fun s hs ↦ ?_⟩
  · exact DifferentiableOn.fun_sum fun C _ ↦ differentiableOn_classUncompletedZeta K C
  · simp_rw [classUncompletedZeta_eq_partialDedekindZeta K _ hs]
    exact sum_partialDedekindZeta K hs

private example : ∃ f : ℂ → ℂ, DifferentiableOn ℂ f ({1}ᶜ : Set ℂ) ∧
    ∀ s : ℂ, 1 < s.re → f s = NumberField.dedekindZeta ℚ s :=
  zetaContinuation ℚ

end Cslib.ForMathlib.NumberTheory.DedekindZeta

end
