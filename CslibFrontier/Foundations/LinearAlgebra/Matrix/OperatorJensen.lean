/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, Hansen–Pedersen operator Jensen and Loewner–Heinz inequalities)

public import CslibFrontier.Init
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import CslibFrontier.Foundations.LinearAlgebra.Matrix.BlockCFC
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BlockDiagonalOrder
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE

/-!
# Hansen's Inequality, Hansen–Pedersen's Operator Jensen Inequality, and Löwner–Heinz

This module formalizes Hansen's operator inequality [Hansen1980], the Hansen–Pedersen operator
Jensen characterizations and inequalities [HansenPedersen1982], and the Löwner–Heinz theorem for
finite-dimensional matrices over any `RCLike` scalar field `𝕜` (covering both `ℝ` and `ℂ`
uniformly) using Mathlib's Loewner order (`MatrixOrder`) and continuous functional calculus (`cfc`,
`CFC.sqrt`).

## Main results

1. **Inversion antitonicity and resolvent kernel:**
   * `Cslib.ForMathlib.Matrix.inv_le_inv_of_le`: `0 ≺ A` and `A ≤ B` implies `B⁻¹ ≤ A⁻¹`.
   * `Cslib.ForMathlib.Matrix.add_smul_one_inv_le_add_smul_one_inv`,
     `Cslib.ForMathlib.Matrix.cfc_div_add_le`: for `0 ≤ A ≤ B` and `0 < s`,
     `(B + s • 1)⁻¹ ≤ (A + s • 1)⁻¹` and
     `cfc (fun t => t / (t + s)) A ≤ cfc (fun t => t / (t + s)) B`.
   * `Cslib.ForMathlib.Matrix.hansen_div_add`: rectangular `2 × 2` block Schur-complement proof of
     `Aᴴ * cfc (fun t => t / (t + s)) T * A ≤ cfc (fun t => t / (t + s)) (Aᴴ * T * A)` for
     `0 ≤ T`, `Aᴴ * A ≤ 1`, and `0 < s`.
2. **Hansen–Pedersen operator Jensen characterizations ([Hansen1980], [HansenPedersen1982]):**
   * `Cslib.ForMathlib.Matrix.hansenPedersen_concave_tfae` and
     `Cslib.ForMathlib.Matrix.hansenPedersen_convex_tfae`: equivalence (Theorem 2.1 of
     [HansenPedersen1982]) between operator concavity (`f 0 ≥ 0`, resp. operator convexity with
     `f 0 ≤ 0`), single contractions `Aᴴ * A ≤ 1`, finite contractions `∑ (A i)ᴴ * A i ≤ 1`, and
     orthogonal projections `P * P = P`. In finite matrix dimensions `cfc f T` is defined for all
     `f : ℝ → ℝ` without continuity, so these four-way equivalences hold for arbitrary `f : ℝ → ℝ`.
   * `Cslib.ForMathlib.Matrix.hansenPedersen_isometry_tfae`: equivalence on any convex interval
     `I : Set ℝ` without a sign constraint at `0` under isometric weights `∑ (A i)ᴴ * A i = 1`.
   * `Cslib.ForMathlib.Matrix.hansenPedersen_monotone_iff`: Theorem 2.5 of [HansenPedersen1982]
     linking operator monotonicity and operator concavity for continuous `f ≥ 0` on `[0, ∞)`.
   * `Cslib.ForMathlib.Matrix.hansen_of_operatorMonotone`,
     `Cslib.ForMathlib.Matrix.operatorJensen_of_operatorConcave`,
     `Cslib.ForMathlib.Matrix.operatorJensen_of_operatorConcaveOn_eq_one`: rectangular and
     arbitrary finite-index lifts.
3. **Power, square-root, and logarithm inequalities (via `cfc_setIntegral`):**
   * `Cslib.ForMathlib.Matrix.hansen_rpow`, `Cslib.ForMathlib.Matrix.hansen_sqrt`,
     `Cslib.ForMathlib.Matrix.hansen_log`: Hansen's contraction/isometry inequalities for `t ^ p`
     (`p ∈ [0, 1]`), `CFC.sqrt`, and `Real.log`.
   * `Cslib.ForMathlib.Matrix.operatorJensen_rpow`, `Cslib.ForMathlib.Matrix.operatorJensen_sqrt`,
     `Cslib.ForMathlib.Matrix.operatorJensen_log`: Hansen–Pedersen operator Jensen inequalities.
   * `Cslib.ForMathlib.Matrix.concaveOn_cfc_rpow`, `Cslib.ForMathlib.Matrix.concaveOn_sqrt`,
     `Cslib.ForMathlib.Matrix.concaveOn_cfc_log`: operator concavity.
   * `Cslib.ForMathlib.Matrix.loewnerHeinz_rpow`, `Cslib.ForMathlib.Matrix.loewnerHeinz_sqrt`,
     `Cslib.ForMathlib.Matrix.loewnerHeinz_log`: the Löwner–Heinz theorem for `t ^ p`, `CFC.sqrt`,
     and `Real.log`.

## References

* [F. Hansen, *An Operator Inequality*][Hansen1980]
* [F. Hansen and G. K. Pedersen, *Jensen's Inequality for Operators and Löwner's
  Theorem*][HansenPedersen1982]
-/

public section

open _root_.Matrix Finset Filter MeasureTheory Topology
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Cslib.ForMathlib.Matrix

/-- Scoped `NormedAlgebra ℝ (Matrix n n 𝕜)` instance induced by the `L2Operator` norm. -/
noncomputable scoped instance (priority := 100) instMatrixNormedAlgebraReal
    {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] :
    NormedAlgebra ℝ (Matrix n n 𝕜) where
  norm_smul_le r A := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), norm_smul, RCLike.norm_ofReal, Real.norm_eq_abs]

/-! ### Private spectral, block-diagonal, unitary, and integral helpers -/

section Helpers

variable {m n k 𝕜 : Type*} [Fintype m] [Fintype n] [Fintype k]
  [DecidableEq m] [DecidableEq n] [DecidableEq k] [RCLike 𝕜]

private theorem linearMap_integral_comp_comm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →ₗ[ℝ] F) {f : ℝ → E} {S : Set ℝ} {μ : Measure ℝ} (hf : IntegrableOn f S μ) :
    L (∫ s in S, f s ∂μ) = ∫ s in S, L (f s) ∂μ :=
  (ContinuousLinearMap.integral_comp_comm ⟨L, L.continuous_of_finiteDimensional⟩ hf).symm

private theorem posSemidef_setIntegral {F : ℝ → Matrix n n 𝕜} {S : Set ℝ} {μ : Measure ℝ}
    (hS : MeasurableSet S) (hF : ∀ s ∈ S, (F s).PosSemidef) : (∫ s in S, F s ∂μ).PosSemidef := by
  by_cases hInt : IntegrableOn F S μ
  · refine PosSemidef.of_re_dotProduct_mulVec_nonneg ?_ fun v => ?_
    · let Ladj : Matrix n n 𝕜 →ₗ[ℝ] Matrix n n 𝕜 :=
        { toFun := conjTranspose
          map_add' := conjTranspose_add
          map_smul' := fun c A => by
            change (c • A)ᴴ = c • Aᴴ
            simp }
      change Ladj (∫ s in S, F s ∂μ) = ∫ s in S, F s ∂μ
      rw [linearMap_integral_comp_comm Ladj hInt]
      exact setIntegral_congr_ae hS <| .of_forall fun s hs => (hF s hs).isHermitian.eq
    · let Lq : Matrix n n 𝕜 →ₗ[ℝ] ℝ :=
        { toFun := fun A => RCLike.re (star v ⬝ᵥ (A *ᵥ v))
          map_add' := fun A B => by simp only [add_mulVec, dotProduct_add, map_add]
          map_smul' := fun c A => by simp only [smul_mulVec, dotProduct_smul, RCLike.smul_re,
            smul_eq_mul, RingHom.id_apply] }
      change 0 ≤ Lq (∫ s in S, F s ∂μ)
      rw [linearMap_integral_comp_comm Lq hInt]
      exact setIntegral_nonneg hS fun s hs => (hF s hs).re_dotProduct_nonneg v
  · rw [integral_undef hInt]
    exact PosSemidef.zero

private theorem setIntegral_mono_on_matrix {F G : ℝ → Matrix n n 𝕜} {S : Set ℝ} {μ : Measure ℝ}
    (hS : MeasurableSet S) (hF : IntegrableOn F S μ) (hG : IntegrableOn G S μ)
    (hFG : ∀ s ∈ S, F s ≤ G s) : ∫ s in S, F s ∂μ ≤ ∫ s in S, G s ∂μ := by
  rw [Matrix.le_iff, ← integral_sub hG hF]
  exact posSemidef_setIntegral hS fun s hs => Matrix.le_iff.mp (hFG s hs)

private theorem conjTranspose_mul_setIntegral_mul (A : Matrix m n 𝕜) {F : ℝ → Matrix m m 𝕜}
    {S : Set ℝ} {μ : Measure ℝ} (hF : IntegrableOn F S μ) :
    Aᴴ * (∫ s in S, F s ∂μ) * A = ∫ s in S, (Aᴴ * F s * A) ∂μ := by
  let L : Matrix m m 𝕜 →ₗ[ℝ] Matrix n n 𝕜 :=
    { toFun := fun T => Aᴴ * T * A
      map_add' := fun X Y => by simp only [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X => by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
  exact linearMap_integral_comp_comm L hF

private theorem integrableOn_conjTranspose_mul_mul (A : Matrix m n 𝕜) {F : ℝ → Matrix m m 𝕜}
    {S : Set ℝ} {μ : Measure ℝ} (hF : IntegrableOn F S μ) :
    IntegrableOn (fun s => Aᴴ * F s * A) S μ := by
  let L : Matrix m m 𝕜 →ₗ[ℝ] Matrix n n 𝕜 :=
    { toFun := fun T => Aᴴ * T * A
      map_add' := fun X Y => by simp only [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X => by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
  let Lc : Matrix m m 𝕜 →L[ℝ] Matrix n n 𝕜 := ⟨L, L.continuous_of_finiteDimensional⟩
  exact Lc.integrable_comp hF

end Helpers

/-! ### Resolvent kernel and inversion antitonicity -/

section Resolvent

variable {m n 𝕜 : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [RCLike 𝕜]

omit [Fintype m] [DecidableEq m] in
/-- Operator antitonicity of matrix inversion on positive definite matrices:
if `0 ≺ A` and `A ≤ B`, then `B⁻¹ ≤ A⁻¹`. -/
theorem inv_le_inv_of_le {A B : Matrix n n 𝕜} (hA : A.PosDef) (hAB : A ≤ B) : B⁻¹ ≤ A⁻¹ := by
  let : Invertible A := hA.isUnit.invertible
  have hB : B.PosDef := by
    simpa only [add_sub_cancel] using hA.add_posSemidef (Matrix.le_iff.mp hAB)
  let : Invertible B := hB.isUnit.invertible
  have hblkA : (fromBlocks A (1 : Matrix n n 𝕜) 1 A⁻¹).PosSemidef := by
    simpa only [conjTranspose_one] using (PosDef.fromBlocks₁₁ (1 : Matrix n n 𝕜) A⁻¹ hA).mpr <| by
      simp only [conjTranspose_one, one_mul, mul_one, sub_self, PosSemidef.zero]
  have hblkdiff : (fromBlocks (B - A) (0 : Matrix n n 𝕜) 0 0).PosSemidef :=
    Matrix.fromBlocks_posSemidef_diagonal _ _ (Matrix.le_iff.mp hAB) PosSemidef.zero
  have hblkB : (fromBlocks B (1 : Matrix n n 𝕜) 1 A⁻¹).PosSemidef := by
    simpa only [fromBlocks_add, add_sub_cancel, add_zero] using hblkA.add hblkdiff
  have hres := (PosDef.fromBlocks₁₁ (1 : Matrix n n 𝕜) A⁻¹ hB).mp <| by
    simpa only [conjTranspose_one] using hblkB
  simp only [conjTranspose_one, one_mul, mul_one] at hres
  exact Matrix.le_iff.mpr hres

omit [Fintype m] [DecidableEq m] in
/-- Monotonicity of the resolvent inverse kernel: for `0 ≤ A ≤ B` and `0 < s`,
`(B + s • 1)⁻¹ ≤ (A + s • 1)⁻¹`. -/
theorem add_smul_one_inv_le_add_smul_one_inv {A B : Matrix n n 𝕜}
    (hA : 0 ≤ A) (hAB : A ≤ B) {s : ℝ} (hs : 0 < s) :
    (B + s • (1 : Matrix n n 𝕜))⁻¹ ≤ (A + s • (1 : Matrix n n 𝕜))⁻¹ :=
  inv_le_inv_of_le (posSemidef_add_smul_one_posDef hA hs) (add_le_add_left hAB _)

omit [Fintype m] [DecidableEq m] in
/-- Operator monotonicity of `t ↦ t / (t + s)` on positive semidefinite matrices for `0 < s`. -/
theorem cfc_div_add_le {A B : Matrix n n 𝕜} (hA : 0 ≤ A) (hAB : A ≤ B) {s : ℝ} (hs : 0 < s) :
    cfc (fun t : ℝ => t / (t + s)) A ≤ cfc (fun t : ℝ => t / (t + s)) B := by
  have hB : 0 ≤ B := hA.trans hAB
  rw [cfc_div_add_eq hA hs, cfc_div_add_eq hB hs]
  exact sub_le_sub_left
    (smul_matrix_le_smul_matrix (add_smul_one_inv_le_add_smul_one_inv hA hAB hs) hs.le) 1

/-- Hansen's inequality [Hansen1980] for the resolvent kernel `t ↦ t / (t + s)` (`0 < s`) and a
contraction `Aᴴ * A ≤ 1`, proved directly by a `2 × 2` block Schur complement without taking
square roots. -/
theorem hansen_div_add {T : Matrix m m 𝕜} (hT : 0 ≤ T) {A : Matrix m n 𝕜} (hA : Aᴴ * A ≤ 1)
    {s : ℝ} (hs : 0 < s) :
    Aᴴ * cfc (fun t : ℝ => t / (t + s)) T * A ≤
      cfc (fun t : ℝ => t / (t + s)) (Aᴴ * T * A) := by
  have hATA : 0 ≤ Aᴴ * T * A := Matrix.nonneg_iff_posSemidef.mpr
    ((Matrix.nonneg_iff_posSemidef.mp hT).conjTranspose_mul_mul_same A)
  have hTs : (T + s • (1 : Matrix m m 𝕜)).PosDef := posSemidef_add_smul_one_posDef hT hs
  have hBs : (Aᴴ * T * A + s • (1 : Matrix n n 𝕜)).PosDef :=
    posSemidef_add_smul_one_posDef hATA hs
  let : Invertible (T + s • (1 : Matrix m m 𝕜)) := hTs.isUnit.invertible
  let : Invertible (Aᴴ * T * A + s • (1 : Matrix n n 𝕜)) := hBs.isUnit.invertible
  let M1 : Matrix (n ⊕ n) (n ⊕ n) 𝕜 :=
    (fromBlocks A 0 0 A)ᴴ *
      fromBlocks (T + s • (1 : Matrix m m 𝕜)) 1 1 (T + s • (1 : Matrix m m 𝕜))⁻¹ *
      fromBlocks A 0 0 A
  have hM1 : M1.PosSemidef := PosSemidef.conjTranspose_mul_mul_same
    (by
      simpa only [conjTranspose_one] using
        (PosDef.fromBlocks₁₁ (1 : Matrix m m 𝕜) (T + s • (1 : Matrix m m 𝕜))⁻¹ hTs).mpr (by
          simp only [conjTranspose_one, one_mul, mul_one, sub_self, PosSemidef.zero]))
    (fromBlocks A 0 0 A)
  let H : Matrix n n 𝕜 := 1 - Aᴴ * A
  let P2 : Matrix (n ⊕ n) (n ⊕ n) 𝕜 := fromBlocks (s • (1 : Matrix n n 𝕜)) 1 0 0
  let M2 : Matrix (n ⊕ n) (n ⊕ n) 𝕜 := s⁻¹ • (P2ᴴ * fromBlocks H 0 0 0 * P2)
  have hM2 : M2.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (smul_matrix_nonneg
    (Matrix.nonneg_iff_posSemidef.mpr
      ((Matrix.fromBlocks_posSemidef_diagonal _ _ (Matrix.le_iff.mp hA)
        (PosSemidef.zero : (0 : Matrix n n 𝕜).PosSemidef)).conjTranspose_mul_mul_same P2))
    (inv_nonneg.mpr hs.le))
  have hsum : M1 + M2 = fromBlocks (Aᴴ * T * A + s • 1) 1 1
      (Aᴴ * (T + s • 1)⁻¹ * A + s⁻¹ • H) := by
    have hsmul_blk (c : ℝ) (W X Y Z : Matrix n n 𝕜) :
        c • fromBlocks W X Y Z = fromBlocks (c • W) (c • X) (c • Y) (c • Z) := by
      (ext i j; rcases i with i | i <;> rcases j with j | j <;> rfl)
    have hM1_blk : M1 = fromBlocks (Aᴴ * T * A + s • (Aᴴ * A)) (Aᴴ * A) (Aᴴ * A)
        (Aᴴ * (T + s • 1)⁻¹ * A) := by
      simp only [M1, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
        Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
        Matrix.one_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_assoc, smul_zero]
    have hM2_blk : M2 = fromBlocks (s • H) H H (s⁻¹ • H) := by
      simp only [M2, P2, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
        Matrix.conjTranspose_zero, conjTranspose_one, conjTranspose_smul, star_trivial,
        Matrix.mul_zero, add_zero, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul,
        Matrix.smul_mul, hsmul_blk, smul_smul, inv_mul_cancel₀ hs.ne', one_smul,
        inv_mul_cancel_left₀ hs.ne']
    rw [hM1_blk, hM2_blk, fromBlocks_add]
    congr 1 <;> simp only [H, smul_sub, add_assoc, add_sub_cancel]
  have hschur := (PosDef.fromBlocks₁₁ (1 : Matrix n n 𝕜)
    (Aᴴ * (T + s • 1)⁻¹ * A + s⁻¹ • H) hBs).mp <| by
      simpa only [conjTranspose_one] using hsum ▸ hM1.add hM2
  simp only [conjTranspose_one, one_mul, mul_one] at hschur
  have hsmul := smul_matrix_le_smul_matrix (Matrix.le_iff.mpr hschur) hs.le
  rw [smul_add, smul_smul, mul_inv_cancel₀ hs.ne', one_smul] at hsmul
  rw [cfc_div_add_eq hT hs, cfc_div_add_eq hATA hs, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.mul_smul, Matrix.smul_mul]
  rw [Matrix.le_iff] at hsmul ⊢
  have heq : 1 - s • (Aᴴ * T * A + s • (1 : Matrix n n 𝕜))⁻¹ -
      (Aᴴ * A - s • (Aᴴ * (T + s • 1)⁻¹ * A)) =
      s • (Aᴴ * (T + s • 1)⁻¹ * A) + H - s • (Aᴴ * T * A + s • 1)⁻¹ := by
    simp only [H]
    abel
  simpa only [heq] using hsmul

end Resolvent

/-! ### Private helpers for Hansen–Pedersen characterizations -/

section HansenPedersenHelpers

variable {m n k 𝕜 : Type*} [Fintype m] [Fintype n] [Fintype k]
  [DecidableEq m] [DecidableEq n] [DecidableEq k] [RCLike 𝕜]

private theorem concave_implies_proj {I : Set ℝ} (f : ℝ → ℝ)
    {d : ℕ} (hconc : ∀ ⦃A B : Matrix (Fin d) (Fin d) 𝕜⦄, A.IsHermitian → B.IsHermitian →
      spectrum ℝ A ⊆ I → spectrum ℝ B ⊆ I → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • cfc f A + b • cfc f B ≤ cfc f (a • A + b • B))
    {T P : Matrix (Fin d) (Fin d) 𝕜} (hT : T.IsHermitian) (hTI : spectrum ℝ T ⊆ I)
    (hP : P.IsHermitian) (hPP : P * P = P) :
    P * cfc f T * P ≤ P * cfc f (P * T * P) * P := by
  let V : Matrix (Fin d) (Fin d) 𝕜 := (2 : ℝ) • P - 1
  have hVh : Vᴴ = V := by
    simp only [V, conjTranspose_sub, conjTranspose_smul, star_trivial, conjTranspose_one, hP.eq]
  have hVV : V * V = 1 := by
    simp only [V, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_smul, Matrix.smul_mul, hPP]
    module
  have hV1 : Vᴴ * V = 1 := by rw [hVh, hVV]
  have hV2 : V * Vᴴ = 1 := by rw [hVh, hVV]
  have hspecV : spectrum ℝ (Vᴴ * T * V) ⊆ I :=
    (spectrum_isometry_conj V hV1 hV2 T).trans hTI
  have hVTh : (Vᴴ * T * V).IsHermitian := isHermitian_conjTranspose_mul_mul V hT
  have hle := hconc hT hVTh hTI hspecV (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by positivity) (by positivity) (by norm_num)
  rw [← cfc_isometry_conj V hV1 hV2 f hT] at hle
  let Q : Matrix (Fin d) (Fin d) 𝕜 := P * T * P + (1 - P) * T * (1 - P)
  have hconj_avg (X : Matrix (Fin d) (Fin d) 𝕜) :
      (1 / 2 : ℝ) • X + (1 / 2 : ℝ) • (V * X * V) = P * X * P + (1 - P) * X * (1 - P) := by
    simp only [V, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_smul]
    module
  have hQeq : (1 / 2 : ℝ) • T + (1 / 2 : ℝ) • (Vᴴ * T * V) = Q := by
    rw [hVh]; exact hconj_avg T
  have hQh : Q.IsHermitian := by
    rw [← hQeq]
    exact (hT.smul (IsSelfAdjoint.all _)).add (hVTh.smul (IsSelfAdjoint.all _))
  have hM : (P * T * P).IsHermitian := by
    simpa only [hP.eq] using isHermitian_conjTranspose_mul_mul P hT
  have hPQ : P * Q = P * T * P := by
    simp only [Q, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hPP,
      sub_self, Matrix.zero_mul, add_zero]
  have hQP_le : Pᴴ * ((1 / 2 : ℝ) • cfc f T + (1 / 2 : ℝ) • (Vᴴ * cfc f T * V)) * P ≤
      Pᴴ * cfc f Q * P := by
    rw [← hQeq, Matrix.le_iff, ← Matrix.sub_mul, ← Matrix.mul_sub]
    exact (Matrix.le_iff.mp hle).conjTranspose_mul_mul_same P
  have hlhs_eq : Pᴴ * ((1 / 2 : ℝ) • cfc f T + (1 / 2 : ℝ) • (Vᴴ * cfc f T * V)) * P =
      P * cfc f T * P := by
    rw [hP.eq, hVh, hconj_avg (cfc f T)]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_assoc, hPP]
    simp only [← Matrix.mul_assoc, hPP]
    abel
  rw [hlhs_eq, hP.eq] at hQP_le
  rwa [cfc_proj_comm_eq f hM hQh (by simp only [← Matrix.mul_assoc, hPP])
    (by simp only [Matrix.mul_assoc, hPP]) hPQ] at hQP_le

private theorem proj_conj_le_cfc_proj_of_concave {I : Set ℝ} (f : ℝ → ℝ)
    (hf0 : 0 ≤ f 0) {d : ℕ}
    (hconc : ∀ ⦃A B : Matrix (Fin d) (Fin d) 𝕜⦄, A.IsHermitian → B.IsHermitian →
      spectrum ℝ A ⊆ I → spectrum ℝ B ⊆ I → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • cfc f A + b • cfc f B ≤ cfc f (a • A + b • B))
    {T P : Matrix (Fin d) (Fin d) 𝕜} (hT : T.IsHermitian) (hTI : spectrum ℝ T ⊆ I)
    (hP : P.IsHermitian) (hPP : P * P = P) :
    P * cfc f T * P ≤ cfc f (P * T * P) := by
  have h1 := concave_implies_proj f hconc hT hTI hP hPP
  have hM : (P * T * P).IsHermitian := by
    simpa only [hP.eq] using isHermitian_conjTranspose_mul_mul P hT
  have hsub := cfc_proj_sub_eq f hPP hM (by simp only [← Matrix.mul_assoc, hPP])
    (by simp only [Matrix.mul_assoc, hPP])
  have h1P : (0 : Matrix (Fin d) (Fin d) 𝕜) ≤ 1 - P := by
    have heq : 1 - P = (1 - P)ᴴ * (1 - P) := by
      simp only [conjTranspose_sub, conjTranspose_one, hP.eq, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.one_mul, Matrix.mul_one, hPP]
      abel
    rw [heq]
    exact Matrix.nonneg_iff_posSemidef.mpr (posSemidef_conjTranspose_mul_self (1 - P))
  have hle2 : P * cfc f (P * T * P) * P ≤ cfc f (P * T * P) := by
    rw [Matrix.le_iff, hsub]
    exact Matrix.nonneg_iff_posSemidef.mp (smul_matrix_nonneg h1P hf0)
  exact h1.trans hle2

private theorem contraction_unitary_dilation {A : Matrix m n 𝕜} (hA : Aᴴ * A ≤ 1) :
    let U : Matrix (m ⊕ n) (n ⊕ m) 𝕜 :=
      fromBlocks A (CFC.sqrt (1 - A * Aᴴ)) (CFC.sqrt (1 - Aᴴ * A)) (-Aᴴ)
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
  dsimp only
  have hA' : A * Aᴴ ≤ 1 := mul_conjTranspose_le_one_of_conjTranspose_mul_le_one hA
  have hXh : (CFC.sqrt (1 - A * Aᴴ)).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (1 - A * Aᴴ))).isHermitian
  have hYh : (CFC.sqrt (1 - Aᴴ * A)).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (1 - Aᴴ * A))).isHermitian
  have hXX := CFC.sqrt_mul_sqrt_self (1 - A * Aᴴ) (Matrix.le_iff.mp hA').nonneg
  have hYY := CFC.sqrt_mul_sqrt_self (1 - Aᴴ * A) (Matrix.le_iff.mp hA).nonneg
  have hcomm : A * CFC.sqrt (1 - Aᴴ * A) = CFC.sqrt (1 - A * Aᴴ) * A :=
    conjTranspose_mul_cfc_sqrt_comm hA
  have hcommH : CFC.sqrt (1 - Aᴴ * A) * Aᴴ = Aᴴ * CFC.sqrt (1 - A * Aᴴ) := by
    have h := congrArg conjTranspose hcomm
    simpa only [conjTranspose_mul, hXh.eq, hYh.eq] using h
  refine ⟨?_, ?_⟩
  · simp only [fromBlocks_conjTranspose, fromBlocks_multiply, conjTranspose_neg,
      conjTranspose_conjTranspose, Matrix.mul_neg, Matrix.neg_mul, neg_neg, hYh.eq, hXh.eq]
    rw [hYY, hXX, hcomm, hcommH, add_sub_cancel, add_neg_cancel, add_neg_cancel, sub_add_cancel]
    exact fromBlocks_one
  · simp only [fromBlocks_conjTranspose, fromBlocks_multiply, conjTranspose_neg,
      conjTranspose_conjTranspose, Matrix.mul_neg, Matrix.neg_mul, neg_neg, hXh.eq, hYh.eq]
    rw [hXX, hYY, hcomm, hcommH, add_sub_cancel, add_neg_cancel, add_neg_cancel, sub_add_cancel]
    exact fromBlocks_one

private theorem proj_implies_contraction_rect {I : Set ℝ} (h0 : (0 : ℝ) ∈ I)
    {f : ℝ → ℝ} (hf0 : 0 ≤ f 0)
    (hproj : ∀ ⦃T P : Matrix (Fin (Fintype.card (n ⊕ m))) (Fin (Fintype.card (n ⊕ m))) 𝕜⦄,
      T.IsHermitian → spectrum ℝ T ⊆ I → P.IsHermitian → P * P = P →
      P * cfc f T * P ≤ cfc f (P * T * P))
    {T : Matrix m m 𝕜} (hT : T.IsHermitian) (hTI : spectrum ℝ T ⊆ I)
    {A : Matrix m n 𝕜} (hA : Aᴴ * A ≤ 1) :
    Aᴴ * cfc f T * A ≤ cfc f (Aᴴ * T * A) := by
  let Y : Matrix n n 𝕜 := CFC.sqrt (1 - Aᴴ * A)
  let U : Matrix (m ⊕ n) (n ⊕ m) 𝕜 := fromBlocks A (CFC.sqrt (1 - A * Aᴴ)) Y (-Aᴴ)
  obtain ⟨hU1, hU2⟩ := contraction_unitary_dilation hA
  let Z : Matrix (m ⊕ n) (m ⊕ n) 𝕜 := fromBlocks T 0 0 (0 : Matrix n n 𝕜)
  have hZh : Z.IsHermitian := by
    change Zᴴ = Z
    simp only [Z, fromBlocks_conjTranspose, hT.eq, conjTranspose_zero]
  have hZI : spectrum ℝ Z ⊆ I := (spectrum_fromBlocks_diagonal_subset T 0).trans <|
    Set.union_subset hTI (spectrum_zero_subset.trans (Set.singleton_subset_iff.mpr h0))
  let Z' : Matrix (n ⊕ m) (n ⊕ m) 𝕜 := Uᴴ * Z * U
  let P : Matrix (n ⊕ m) (n ⊕ m) 𝕜 := fromBlocks (1 : Matrix n n 𝕜) 0 0 (0 : Matrix m m 𝕜)
  have hZ'h : Z'.IsHermitian := isHermitian_conjTranspose_mul_mul U hZh
  have hPh : P.IsHermitian := by
    change Pᴴ = P
    simp only [P, fromBlocks_conjTranspose, conjTranspose_one, conjTranspose_zero]
  have hPP : P * P = P := by
    simp only [P, fromBlocks_multiply, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero]
  let e := Fintype.equivFin (n ⊕ m)
  have hle_big : P * cfc f Z' * P ≤ cfc f (P * Z' * P) := by
    have h := hproj (isHermitian_reindex e hZ'h)
      (by rw [spectrum_reindex]; exact (spectrum_isometry_conj U hU1 hU2 Z).trans hZI)
      (isHermitian_reindex e hPh)
      (by rw [← reindex_mul]; exact congrArg (·.reindex e e) hPP)
    rw [cfc_reindex e f hZ'h, ← reindex_mul, ← reindex_mul, ← reindex_mul, ← reindex_mul,
      cfc_reindex e f] at h
    · simpa only [reindex_self_symm] using reindex_le_reindex e.symm h
    · simpa only [hPh.eq] using isHermitian_conjTranspose_mul_mul P hZ'h
  have hPZ'P : P * Z' * P = fromBlocks (Aᴴ * T * A) 0 0 (0 : Matrix m m 𝕜) := by
    simp only [P, Z', Z, U, fromBlocks_conjTranspose, fromBlocks_multiply,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, Matrix.one_mul, Matrix.mul_one]
  have hPcZ'P : P * cfc f Z' * P =
      fromBlocks (Aᴴ * cfc f T * A + f 0 • (Y * Y)) 0 0 (0 : Matrix m m 𝕜) := by
    rw [show cfc f Z' = Uᴴ * cfc f Z * U from (cfc_isometry_conj U hU1 hU2 f hZh).symm,
      cfc_fromBlocks_diagonal f hT isHermitian_zero, cfc_zero_matrix]
    have hYh : Y.IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (1 - Aᴴ * A))).isHermitian
    simp only [P, U, fromBlocks_conjTranspose, fromBlocks_multiply, hYh.eq,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_smul, Matrix.smul_mul]
  rw [hPcZ'P, hPZ'P, cfc_fromBlocks_diagonal f (isHermitian_conjTranspose_mul_mul A hT)
    isHermitian_zero, cfc_zero_matrix, Matrix.le_iff] at hle_big
  have hsub : Aᴴ * cfc f T * A + f 0 • (Y * Y) ≤ cfc f (Aᴴ * T * A) := Matrix.le_iff.mpr <| by
    change ((fromBlocks (cfc f (Aᴴ * T * A)) 0 0 (f 0 • (1 : Matrix m m 𝕜)) -
      fromBlocks (Aᴴ * cfc f T * A + f 0 • (Y * Y)) 0 0 0).submatrix Sum.inl Sum.inl).PosSemidef
    exact hle_big.submatrix Sum.inl
  have hYY_le : 0 ≤ f 0 • (Y * Y) := smul_matrix_nonneg (by
    change (0 : Matrix n n 𝕜) ≤ CFC.sqrt (1 - Aᴴ * A) * CFC.sqrt (1 - Aᴴ * A)
    rw [CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr hA)]
    exact sub_nonneg.mpr hA) hf0
  exact (le_add_of_nonneg_right hYY_le).trans hsub

private lemma abig_contr_le_one {d k' : ℕ} (A : Fin (k' + 1) → Matrix (Fin d) (Fin d) 𝕜)
    (hA : ∑ i, (A i)ᴴ * A i ≤ 1) :
    let Abig : Matrix (Fin d × Fin (k' + 1)) (Fin d × Fin (k' + 1)) 𝕜 :=
      Matrix.of fun p q => if q.2 = 0 then A p.2 p.1 q.1 else 0
    Abigᴴ * Abig ≤ 1 := by
  dsimp only
  let Abig : Matrix (Fin d × Fin (k' + 1)) (Fin d × Fin (k' + 1)) 𝕜 :=
    Matrix.of fun p q => if q.2 = 0 then A p.2 p.1 q.1 else 0
  have heq : 1 - Abigᴴ * Abig = blockDiagonal (fun j : Fin (k' + 1) =>
      if j = 0 then 1 - ∑ i, (A i)ᴴ * A i else 1) := by
    ext ⟨r, j₁⟩ ⟨c, j₂⟩
    by_cases hj₁ : j₁ = 0 <;> by_cases hj₂ : j₂ = 0
    · simp only [Abig, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type, blockDiagonal_apply,
        hj₁, hj₂, ↓reduceIte, Prod.ext_iff, and_true, Matrix.sum_apply]
      rw [Finset.sum_comm]
    · simp [Abig, Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        blockDiagonal_apply, hj₁, hj₂, Ne.symm hj₂]
    · simp [Abig, Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        blockDiagonal_apply, hj₁, hj₂]
    · by_cases hrc : r = c <;> by_cases hjj : j₁ = j₂ <;>
        simp [Abig, Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          blockDiagonal_apply, hj₁, hj₂, hrc, hjj]
  rw [Matrix.le_iff, heq]
  refine posSemidef_blockDiagonal_rclike _ fun j => ?_
  split_ifs
  · exact Matrix.le_iff.mp hA
  · exact PosSemidef.one

private lemma abig_conj_blockDiagonal {d k' : ℕ}
    (A X : Fin (k' + 1) → Matrix (Fin d) (Fin d) 𝕜) :
    let Abig : Matrix (Fin d × Fin (k' + 1)) (Fin d × Fin (k' + 1)) 𝕜 :=
      Matrix.of fun p q => if q.2 = 0 then A p.2 p.1 q.1 else 0
    let e0 : Fin d ⊕ ({j : Fin (k' + 1) // j ≠ 0} × Fin d) ≃ Fin d × Fin (k' + 1) :=
      { toFun := Sum.elim (fun r => (r, 0)) (fun p => (p.2, p.1.val))
        invFun := fun p => if hj : p.2 = 0 then Sum.inl p.1 else Sum.inr (⟨p.2, hj⟩, p.1)
        left_inv := fun x => by
          rcases x with r | ⟨⟨j, hj⟩, r⟩
          · simp
          · dsimp; rw [dite_eq_right_of_eq_false (eq_false hj)]
        right_inv := fun p => by
          rcases p with ⟨r, j⟩
          by_cases hj : j = 0
          · subst hj; simp
          · dsimp; rw [dite_eq_right_of_eq_false (eq_false hj)]; rfl }
    (Abigᴴ * blockDiagonal X * Abig).reindex e0.symm e0.symm =
      fromBlocks (∑ i, (A i)ᴴ * X i * A i) 0 0 0 := by
  dsimp only
  ext x y
  rcases x with r | ⟨⟨j₁, hj₁⟩, r⟩ <;> rcases y with c | ⟨⟨j₂, hj₂⟩, c⟩
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, blockDiagonal_apply, Equiv.symm_symm,
      fromBlocks_apply₁₁, Matrix.sum_apply]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun q _ => ?_
    congr 1
    rw [Fintype.sum_prod_type_right, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp only [hij, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    · simp
  · simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply, hj₂]
  · simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply, hj₁]
  · simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply, hj₁, hj₂]

private theorem contraction_implies_fin_jensen {I : Set ℝ} {f : ℝ → ℝ} (hf0 : 0 ≤ f 0)
    (hcontr : ∀ d : ℕ, ∀ ⦃T A : Matrix (Fin d) (Fin d) 𝕜⦄, T.IsHermitian → spectrum ℝ T ⊆ I →
      Aᴴ * A ≤ 1 → Aᴴ * cfc f T * A ≤ cfc f (Aᴴ * T * A))
    {d k : ℕ} (T A : Fin k → Matrix (Fin d) (Fin d) 𝕜) (hT : ∀ i, (T i).IsHermitian)
    (hTI : ∀ i, spectrum ℝ (T i) ⊆ I) (hA : ∑ i, (A i)ᴴ * A i ≤ 1) :
    ∑ i, (A i)ᴴ * cfc f (T i) * A i ≤ cfc f (∑ i, (A i)ᴴ * T i * A i) := by
  rcases k with _ | k'
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, cfc_zero_matrix]
    exact smul_matrix_nonneg (zero_le_one : (0 : Matrix (Fin d) (Fin d) 𝕜) ≤ 1) hf0
  let Tbig : Matrix (Fin d × Fin (k' + 1)) (Fin d × Fin (k' + 1)) 𝕜 := blockDiagonal T
  let Abig : Matrix (Fin d × Fin (k' + 1)) (Fin d × Fin (k' + 1)) 𝕜 :=
    Matrix.of fun p q => if q.2 = 0 then A p.2 p.1 q.1 else 0
  have hTbig_h : Tbig.IsHermitian :=
    (blockDiagonal_conjTranspose T).trans (congrArg blockDiagonal (funext hT))
  have hTbig_I : spectrum ℝ Tbig ⊆ I := (spectrum_blockDiagonal_subset T).trans <|
    Set.iUnion_subset hTI
  let e := Fintype.equivFin (Fin d × Fin (k' + 1))
  have hAbig_re : (Abig.reindex e e)ᴴ * (Abig.reindex e e) ≤ 1 := by
    rw [← reindex_conjTranspose, ← reindex_mul, ← reindex_one (e := e)]
    exact reindex_le_reindex e (abig_contr_le_one A hA)
  have hle_big := hcontr (Fintype.card (Fin d × Fin (k' + 1)))
    (isHermitian_reindex e hTbig_h) (by rw [spectrum_reindex]; exact hTbig_I) hAbig_re
  rw [cfc_reindex e f hTbig_h, ← reindex_conjTranspose, ← reindex_mul, ← reindex_mul,
    ← reindex_mul, ← reindex_mul,
    cfc_reindex e f (isHermitian_conjTranspose_mul_mul Abig hTbig_h)] at hle_big
  have hle_prod := reindex_le_reindex e.symm hle_big
  simp only [reindex_self_symm, Tbig, cfc_blockDiagonal_rclike f T hT] at hle_prod
  let e0 : Fin d ⊕ ({j : Fin (k' + 1) // j ≠ 0} × Fin d) ≃ Fin d × Fin (k' + 1) :=
    { toFun := Sum.elim (fun r => (r, 0)) (fun p => (p.2, p.1.val))
      invFun := fun p => if hj : p.2 = 0 then Sum.inl p.1 else Sum.inr (⟨p.2, hj⟩, p.1)
      left_inv := fun x => by
        rcases x with r | ⟨⟨j, hj⟩, r⟩
        · simp
        · dsimp; rw [dite_eq_right_of_eq_false (eq_false hj)]
      right_inv := fun p => by
        rcases p with ⟨r, j⟩
        by_cases hj : j = 0
        · subst hj; simp
        · dsimp; rw [dite_eq_right_of_eq_false (eq_false hj)]; rfl }
  have hre_le := reindex_le_reindex e0.symm hle_prod
  have hSh : (∑ i, (A i)ᴴ * T i * A i).IsHermitian :=
    isHermitian_finset_sum Finset.univ fun i _ => isHermitian_conjTranspose_mul_mul (A i) (hT i)
  rw [← cfc_reindex e0.symm f (isHermitian_conjTranspose_mul_mul Abig hTbig_h),
    abig_conj_blockDiagonal A T, cfc_fromBlocks_diagonal f hSh isHermitian_zero, cfc_zero_matrix,
    abig_conj_blockDiagonal A (fun i => cfc f (T i)), Matrix.le_iff] at hre_le
  exact Matrix.le_iff.mpr <| by
    change ((fromBlocks (cfc f (∑ i, (A i)ᴴ * T i * A i)) 0 0
      (f 0 • (1 : Matrix ({j : Fin (k' + 1) // j ≠ 0} × Fin d)
        ({j : Fin (k' + 1) // j ≠ 0} × Fin d) 𝕜)) -
      fromBlocks (∑ i, (A i)ᴴ * cfc f (T i) * A i) 0 0 0).submatrix Sum.inl Sum.inl).PosSemidef
    exact hre_le.submatrix Sum.inl

private theorem fin_jensen_implies_concave {I : Set ℝ} (f : ℝ → ℝ) {d : ℕ}
    (hjensen : ∀ (T A : Fin 2 → Matrix (Fin d) (Fin d) 𝕜),
      (∀ i, (T i).IsHermitian) → (∀ i, spectrum ℝ (T i) ⊆ I) → ∑ i, (A i)ᴴ * A i = 1 →
      ∑ i, (A i)ᴴ * cfc f (T i) * A i ≤ cfc f (∑ i, (A i)ᴴ * T i * A i))
    {A B : Matrix (Fin d) (Fin d) 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAI : spectrum ℝ A ⊆ I) (hBI : spectrum ℝ B ⊆ I)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • cfc f A + b • cfc f B ≤ cfc f (a • A + b • B) := by
  let T : Fin 2 → Matrix (Fin d) (Fin d) 𝕜 := ![A, B]
  let C : Fin 2 → Matrix (Fin d) (Fin d) 𝕜 := ![(Real.sqrt a : ℝ) • 1, (Real.sqrt b : ℝ) • 1]
  have hsq (x : ℝ) (hx : 0 ≤ x) (M : Matrix (Fin d) (Fin d) 𝕜) :
      ((Real.sqrt x : ℝ) • (1 : Matrix (Fin d) (Fin d) 𝕜))ᴴ * M * ((Real.sqrt x : ℝ) • 1) =
        x • M := by
    simp only [conjTranspose_smul, star_trivial, conjTranspose_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, Real.mul_self_sqrt hx]
  have hC : ∑ i, (C i)ᴴ * C i = 1 := by
    rw [Fin.sum_univ_two]
    simp only [C, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 := hsq a ha (1 : Matrix (Fin d) (Fin d) 𝕜)
    have h2 := hsq b hb (1 : Matrix (Fin d) (Fin d) 𝕜)
    simp only [Matrix.mul_one] at h1 h2
    rw [h1, h2, ← add_smul, hab, one_smul]
  have hres := hjensen T C (fun i => by fin_cases i <;> assumption)
    (fun i => by fin_cases i <;> assumption) hC
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at hres
  simpa only [T, C, Matrix.cons_val_zero, Matrix.cons_val_one, hsq a ha _, hsq b hb _] using hres

private theorem unitary_of_extension_sign (V : Matrix m n 𝕜) (hV : Vᴴ * V = 1)
    {r : ℕ} (W : Matrix m (Fin r) 𝕜) (hWW : Wᴴ * W = 1) (hVW : Vᴴ * W = 0)
    (hWV : Wᴴ * V = 0) (hsum : V * Vᴴ + W * Wᴴ = 1) (s : ℝ) (hs : s * s = 1) :
    let U : Matrix m (n ⊕ Fin r) 𝕜 := Matrix.of fun i => Sum.elim (V i) ((s • W) i)
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
  let U : Matrix m (n ⊕ Fin r) 𝕜 := Matrix.of fun i => Sum.elim (V i) ((s • W) i)
  refine ⟨?_, ?_⟩
  · ext x y
    rcases x with j₁ | k₁ <;> rcases y with j₂ | k₂
    · simpa [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
        congrFun (congrFun hV j₁) j₂
    · have h := congrFun (congrFun hVW j₁) k₂
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.one_apply, Matrix.zero_apply, Sum.elim_inl, Sum.elim_inr,
        Matrix.smul_apply, mul_smul_comm] at h ⊢
      rw [← Finset.smul_sum, h, smul_zero]
      simp
    · have h := congrFun (congrFun hWV k₁) j₂
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.one_apply, Matrix.zero_apply, Sum.elim_inl, Sum.elim_inr,
        Matrix.smul_apply, star_smul, star_trivial, smul_mul_assoc] at h ⊢
      rw [← Finset.smul_sum, h, smul_zero]
      simp
    · have h := congrFun (congrFun hWW k₁) k₂
      simpa only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.one_apply, Sum.elim_inr, Sum.inr.injEq, Matrix.smul_apply, star_smul,
        star_trivial, smul_mul_assoc, mul_smul_comm, smul_smul, hs, one_smul] using h
  · ext i₁ i₂
    have h := congrFun (congrFun hsum i₁) i₂
    simpa only [U, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Matrix.smul_apply,
      star_smul, star_trivial, smul_mul_assoc, mul_smul_comm, smul_smul, hs, one_smul] using h

private theorem concave_implies_isometry_rect {I : Set ℝ} {f : ℝ → ℝ}
    (hconc : ∀ d : ℕ, ∀ ⦃A B : Matrix (Fin d) (Fin d) 𝕜⦄, A.IsHermitian → B.IsHermitian →
      spectrum ℝ A ⊆ I → spectrum ℝ B ⊆ I → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • cfc f A + b • cfc f B ≤ cfc f (a • A + b • B))
    {T : Matrix m m 𝕜} (hT : T.IsHermitian) (hTI : spectrum ℝ T ⊆ I)
    {V : Matrix m n 𝕜} (hV : Vᴴ * V = 1) :
    Vᴴ * cfc f T * V ≤ cfc f (Vᴴ * T * V) := by
  obtain ⟨r, W, hWW, hVW, hWV, hsum⟩ := exists_unitary_extension_isometry V hV
  let U1 : Matrix m (n ⊕ Fin r) 𝕜 := Matrix.of fun i => Sum.elim (V i) ((1 : ℝ) • W i)
  let U2 : Matrix m (n ⊕ Fin r) 𝕜 := Matrix.of fun i => Sum.elim (V i) ((-1 : ℝ) • W i)
  obtain ⟨hU1l, hU1r⟩ := unitary_of_extension_sign V hV W hWW hVW hWV hsum 1 (mul_one 1)
  obtain ⟨hU2l, hU2r⟩ := unitary_of_extension_sign V hV W hWW hVW hWV hsum (-1) (by norm_num)
  have h1h : (U1ᴴ * T * U1).IsHermitian := isHermitian_conjTranspose_mul_mul U1 hT
  have h2h : (U2ᴴ * T * U2).IsHermitian := isHermitian_conjTranspose_mul_mul U2 hT
  have h1I : spectrum ℝ (U1ᴴ * T * U1) ⊆ I := (spectrum_isometry_conj U1 hU1l hU1r T).trans hTI
  have h2I : spectrum ℝ (U2ᴴ * T * U2) ⊆ I := (spectrum_isometry_conj U2 hU2l hU2r T).trans hTI
  let e := Fintype.equivFin (n ⊕ Fin r)
  have hle_big : (1 / 2 : ℝ) • cfc f (U1ᴴ * T * U1) + (1 / 2 : ℝ) • cfc f (U2ᴴ * T * U2) ≤
      cfc f ((1 / 2 : ℝ) • (U1ᴴ * T * U1) + (1 / 2 : ℝ) • (U2ᴴ * T * U2)) := by
    have h := hconc (Fintype.card (n ⊕ Fin r)) (isHermitian_reindex e h1h)
      (isHermitian_reindex e h2h) (by rw [spectrum_reindex]; exact h1I)
      (by rw [spectrum_reindex]; exact h2I) (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      (by positivity) (by positivity) (by norm_num)
    rw [cfc_reindex e f h1h, cfc_reindex e f h2h, ← reindex_smul, ← reindex_smul, ← reindex_add,
      ← reindex_smul, ← reindex_smul, ← reindex_add, cfc_reindex e f] at h
    · simpa only [reindex_self_symm] using reindex_le_reindex e.symm h
    · exact (h1h.smul (IsSelfAdjoint.all _)).add (h2h.smul (IsSelfAdjoint.all _))
  have havg (X : Matrix m m 𝕜) :
      (1 / 2 : ℝ) • (U1ᴴ * X * U1) + (1 / 2 : ℝ) • (U2ᴴ * X * U2) =
        fromBlocks (Vᴴ * X * V) 0 0 (Wᴴ * X * W) := by
    ext x y
    rcases x with j₁ | k₁ <;> rcases y with j₂ | k₂ <;>
      simp [U1, U2, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul,
        map_ofNat] <;>
      field_simp <;> ring
  rw [← cfc_isometry_conj U1 hU1l hU1r f hT, ← cfc_isometry_conj U2 hU2l hU2r f hT,
    havg (cfc f T), havg T, cfc_fromBlocks_diagonal f (isHermitian_conjTranspose_mul_mul V hT)
      (isHermitian_conjTranspose_mul_mul W hT), Matrix.le_iff] at hle_big
  exact Matrix.le_iff.mpr <| by
    change ((fromBlocks (cfc f (Vᴴ * T * V)) 0 0 (cfc f (Wᴴ * T * W)) -
      fromBlocks (Vᴴ * cfc f T * V) 0 0 (Wᴴ * cfc f T * W)).submatrix Sum.inl Sum.inl).PosSemidef
    exact hle_big.submatrix Sum.inl

omit [Fintype n] [DecidableEq m] [DecidableEq n] in
private lemma stackedIsometry_mul_blockDiagonal (A : k → Matrix m n 𝕜) (X : k → Matrix m m 𝕜) :
    let V : Matrix (m × k) n 𝕜 := Matrix.of fun p c => A p.2 p.1 c
    Vᴴ * V = ∑ i, (A i)ᴴ * A i ∧ Vᴴ * blockDiagonal X * V = ∑ i, (A i)ᴴ * X i * A i := by
  let V : Matrix (m × k) n 𝕜 := Matrix.of fun p c => A p.2 p.1 c
  refine ⟨?_, ?_⟩
  · ext c₁ c₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.sum_apply,
      Fintype.sum_prod_type]
    exact Finset.sum_comm
  · ext c₁ c₂
    calc (Vᴴ * blockDiagonal X * V) c₁ c₂
        = ∑ p : m × k, (∑ q : m × k, (star (A q.2 q.1 c₁) *
            (if q.2 = p.2 then X q.2 q.1 p.1 else 0))) * A p.2 p.1 c₂ := by
          simp [V, Matrix.mul_apply, Matrix.conjTranspose_apply, blockDiagonal_apply]
      _ = ∑ i : k, ∑ r : m, (∑ q : m, star (A i q c₁) * X i q r) * A i r c₂ := by
          rw [Fintype.sum_prod_type_right]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
          congr 1
          rw [Fintype.sum_prod_type_right, Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [hji]
          · simp
      _ = (∑ i : k, (A i)ᴴ * X i * A i) c₁ c₂ := by
          simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]

omit [DecidableEq m] [DecidableEq n] [DecidableEq k] in
private lemma isometry_conj_reindex (V : Matrix (m × k) n 𝕜)
    (M : Matrix (m × k) (m × k) 𝕜) :
    let emk := Fintype.equivFin (m × k)
    let en := Fintype.equivFin n
    let V' : Matrix (Fin (Fintype.card (m × k))) (Fin (Fintype.card n)) 𝕜 :=
      V.submatrix emk.symm en.symm
    V'ᴴ * M.reindex emk emk * V' = (Vᴴ * M * V).reindex en en := by
  ext x y
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  exact Fintype.sum_equiv (Fintype.equivFin (m × k)).symm
    (fun q => (∑ p : Fin (Fintype.card (m × k)),
      star (V ((Fintype.equivFin (m × k)).symm p) ((Fintype.equivFin n).symm x)) *
      M ((Fintype.equivFin (m × k)).symm p) ((Fintype.equivFin (m × k)).symm q)) *
      V ((Fintype.equivFin (m × k)).symm q) ((Fintype.equivFin n).symm y))
    (fun q => (∑ p : m × k, star (V p ((Fintype.equivFin n).symm x)) * M p q) *
      V q ((Fintype.equivFin n).symm y))
    (fun q => by
      congr 1
      exact Fintype.sum_equiv (Fintype.equivFin (m × k)).symm
        (fun p => star (V ((Fintype.equivFin (m × k)).symm p) ((Fintype.equivFin n).symm x)) *
          M ((Fintype.equivFin (m × k)).symm p) ((Fintype.equivFin (m × k)).symm q))
        (fun p => star (V p ((Fintype.equivFin n).symm x)) *
          M p ((Fintype.equivFin (m × k)).symm q))
        (fun _ => rfl))

omit [DecidableEq k] in
private theorem isometry_implies_fin_jensen_rect {I : Set ℝ} {f : ℝ → ℝ}
    (hiso : ∀ d₁ d₂ : ℕ, ∀ ⦃T : Matrix (Fin d₁) (Fin d₁) 𝕜⦄ ⦃V : Matrix (Fin d₁) (Fin d₂) 𝕜⦄,
      T.IsHermitian → spectrum ℝ T ⊆ I → Vᴴ * V = 1 →
      Vᴴ * cfc f T * V ≤ cfc f (Vᴴ * T * V))
    (T : k → Matrix m m 𝕜) (A : k → Matrix m n 𝕜) (hT : ∀ i, (T i).IsHermitian)
    (hTI : ∀ i, spectrum ℝ (T i) ⊆ I) (hA : ∑ i, (A i)ᴴ * A i = 1) :
    ∑ i, (A i)ᴴ * cfc f (T i) * A i ≤ cfc f (∑ i, (A i)ᴴ * T i * A i) := by
  classical
  let Tbig : Matrix (m × k) (m × k) 𝕜 := blockDiagonal T
  let V : Matrix (m × k) n 𝕜 := Matrix.of fun p c => A p.2 p.1 c
  obtain ⟨hVV, hVblock⟩ := stackedIsometry_mul_blockDiagonal A T
  obtain ⟨_, hVc⟩ := stackedIsometry_mul_blockDiagonal A (fun i => cfc f (T i))
  have hTbig_h : Tbig.IsHermitian :=
    (blockDiagonal_conjTranspose T).trans (congrArg blockDiagonal (funext hT))
  have hTbig_I : spectrum ℝ Tbig ⊆ I := (spectrum_blockDiagonal_subset T).trans <|
    Set.iUnion_subset hTI
  let emk := Fintype.equivFin (m × k)
  let V' : Matrix (Fin (Fintype.card (m × k))) (Fin (Fintype.card n)) 𝕜 :=
    V.submatrix emk.symm (Fintype.equivFin n).symm
  have hV'_iso : V'ᴴ * V' = 1 := by
    ext x y
    have h := congrFun (congrFun (hVV.trans hA) ((Fintype.equivFin n).symm x))
      ((Fintype.equivFin n).symm y)
    simp only [V', Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
      Matrix.one_apply, (Fintype.equivFin n).symm.injective.eq_iff] at h ⊢
    exact (Fintype.sum_equiv emk.symm
      (fun p => star (V (emk.symm p) ((Fintype.equivFin n).symm x)) *
        V (emk.symm p) ((Fintype.equivFin n).symm y))
      (fun p => star (V p ((Fintype.equivFin n).symm x)) *
        V p ((Fintype.equivFin n).symm y))
      (fun _ => rfl)).trans h
  have hle := hiso (Fintype.card (m × k)) (Fintype.card n) (isHermitian_reindex emk hTbig_h)
    (by rw [spectrum_reindex]; exact hTbig_I) hV'_iso
  rw [cfc_reindex emk f hTbig_h, isometry_conj_reindex V (cfc f Tbig),
    isometry_conj_reindex V Tbig, cfc_reindex (Fintype.equivFin n) f (by
      rw [hVblock]
      exact isHermitian_finset_sum Finset.univ fun i _ =>
        isHermitian_conjTranspose_mul_mul (A i) (hT i))] at hle
  have hle' := reindex_le_reindex (Fintype.equivFin n).symm hle
  simp only [reindex_self_symm] at hle'
  rwa [cfc_blockDiagonal_rclike f T hT, hVc, hVblock] at hle'

private theorem cfc_smul_eq_cfc_comp {A : Matrix n n 𝕜} (hA : 0 ≤ A) {f : ℝ → ℝ}
    (hfcont : ContinuousOn f (Set.Ici 0)) {c : ℝ} (hc : 0 ≤ c) :
    cfc f (c • A) = cfc (fun t => f (c * t)) A := by
  have hAh : A.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp hA).isHermitian
  have hlin : cfc (fun t : ℝ => c * t) A = c • A := by
    simpa only [zero_add, zero_smul] using hAh.cfc_affine 0 c
  have hsub : (fun t : ℝ => c * t) '' spectrum ℝ A ⊆ Set.Ici 0 := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨i, rfl⟩ := hAh.spectrum_real_eq_range_eigenvalues ▸ ht
    exact mul_nonneg hc ((Matrix.nonneg_iff_posSemidef.mp hA).eigenvalues_nonneg i)
  rw [← hlin, ← cfc_comp f (fun t => c * t) A hAh.isSelfAdjoint (hfcont.mono hsub)
    (continuousOn_spectrum_matrix A _)]
  rfl

private theorem re_star_dotProduct_cfc_smul_tendsto {A : Matrix n n 𝕜} (hA : 0 ≤ A)
    {f : ℝ → ℝ} (hfcont : ContinuousOn f (Set.Ici 0)) (v : n → 𝕜)
    {l : Filter ℝ} (hl : ∀ᶠ c in l, 0 ≤ c) (htend : Tendsto id l (𝓝 1)) :
    Tendsto (fun c => RCLike.re (star v ⬝ᵥ (cfc f (c • A) *ᵥ v))) l
      (𝓝 (RCLike.re (star v ⬝ᵥ (cfc f A *ᵥ v)))) := by
  have hAh : A.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp hA).isHermitian
  have hev : ∀ᶠ c in l, RCLike.re (star v ⬝ᵥ (cfc f (c • A) *ᵥ v)) =
      ∑ i : n, f (c * hAh.eigenvalues i) * ‖(hAh.eigenvectorUnitaryᴴ *ᵥ v) i‖ ^ 2 := by
    filter_upwards [hl] with c hc
    rw [cfc_smul_eq_cfc_comp hA hfcont hc]
    exact hAh.re_star_dotProduct_cfc_mulVec (fun t => f (c * t)) v
  rw [tendsto_congr' hev, hAh.re_star_dotProduct_cfc_mulVec f v]
  refine tendsto_finsetSum Finset.univ fun i _ => Tendsto.mul_const _ ?_
  have hlam : hAh.eigenvalues i ∈ Set.Ici 0 :=
    (Matrix.nonneg_iff_posSemidef.mp hA).eigenvalues_nonneg i
  have hmul : Tendsto (fun c => c * hAh.eigenvalues i) l (𝓝[Set.Ici 0] hAh.eigenvalues i) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa only [one_mul, id_eq] using htend.mul_const (hAh.eigenvalues i), ?_⟩
    filter_upwards [hl] with c hc
    exact mul_nonneg hc hlam
  exact (hfcont (hAh.eigenvalues i) hlam).tendsto.comp hmul

private theorem monotone_dilation_eps_step {f : ℝ → ℝ}
    (hfnonneg : ∀ t ∈ Set.Ici 0, 0 ≤ f t)
    (hfmon : ∀ d : ℕ, ∀ ⦃A B : Matrix (Fin d) (Fin d) 𝕜⦄, 0 ≤ A → A ≤ B → cfc f A ≤ cfc f B)
    {T : Matrix m m 𝕜} (hT : 0 ≤ T) {A : Matrix m n 𝕜} (hA : Aᴴ * A ≤ 1)
    {ε : ℝ} (hεpos : 0 < ε) :
    Aᴴ * cfc f T * A ≤ cfc f ((1 + ε) • (Aᴴ * T * A)) := by
  have hTh : T.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp hT).isHermitian
  have hA' : A * Aᴴ ≤ 1 := mul_conjTranspose_le_one_of_conjTranspose_mul_le_one hA
  let X : Matrix m m 𝕜 := CFC.sqrt (1 - A * Aᴴ)
  let Y : Matrix n n 𝕜 := CFC.sqrt (1 - Aᴴ * A)
  have hXh : X.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (1 - A * Aᴴ))).isHermitian
  let U : Matrix (m ⊕ n) (n ⊕ m) 𝕜 := fromBlocks A X Y (-Aᴴ)
  obtain ⟨hU1, hU2⟩ := contraction_unitary_dilation hA
  let Z0 : Matrix (m ⊕ n) (m ⊕ n) 𝕜 := fromBlocks T 0 0 (0 : Matrix n n 𝕜)
  have hZ0 : 0 ≤ Z0 := Matrix.nonneg_iff_posSemidef.mpr
    (Matrix.fromBlocks_posSemidef_diagonal _ _
      (Matrix.nonneg_iff_posSemidef.mp hT) PosSemidef.zero)
  have hZ0h : Z0.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp hZ0).isHermitian
  let Z : Matrix (n ⊕ m) (n ⊕ m) 𝕜 := Uᴴ * Z0 * U
  have hZ : 0 ≤ Z := Matrix.nonneg_iff_posSemidef.mpr
    ((Matrix.nonneg_iff_posSemidef.mp hZ0).conjTranspose_mul_mul_same U)
  have hZh : Z.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp hZ).isHermitian
  have hZblk : Z = fromBlocks (Aᴴ * T * A) (Aᴴ * T * X) (X * T * A) (X * T * X) := by
    simp only [Z, Z0, U, fromBlocks_conjTranspose, fromBlocks_multiply, hXh.eq,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, Matrix.mul_assoc]
  let R : Matrix (m ⊕ n) (n ⊕ m) 𝕜 :=
    fromBlocks ((Real.sqrt ε : ℝ) • A) (-(((Real.sqrt ε)⁻¹ : ℝ) • X)) 0 0
  let W : Matrix (n ⊕ m) (n ⊕ m) 𝕜 := Rᴴ * Z0 * R
  have hW : 0 ≤ W := Matrix.nonneg_iff_posSemidef.mpr
    ((Matrix.nonneg_iff_posSemidef.mp hZ0).conjTranspose_mul_mul_same R)
  have hWblk : W = fromBlocks (ε • (Aᴴ * T * A)) (-(Aᴴ * T * X)) (-(X * T * A))
      (ε⁻¹ • (X * T * X)) := by
    have hsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hεpos.le
    have hinv : (Real.sqrt ε)⁻¹ * (Real.sqrt ε)⁻¹ = ε⁻¹ := by rw [← mul_inv, hsq]
    simp only [W, R, Z0, fromBlocks_conjTranspose, fromBlocks_multiply, conjTranspose_zero,
      conjTranspose_neg, conjTranspose_smul, star_trivial, hXh.eq, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, neg_zero, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_smul,
      Matrix.smul_mul, smul_neg, smul_smul, smul_zero, hsq, hinv, Matrix.mul_assoc]
    rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr hεpos).ne',
      inv_mul_cancel₀ (Real.sqrt_pos.mpr hεpos).ne', one_smul, one_smul]
  have hZW : Z + W = fromBlocks ((1 + ε) • (Aᴴ * T * A)) 0 0 ((1 + ε⁻¹) • (X * T * X)) := by
    rw [hZblk, hWblk, fromBlocks_add, add_neg_cancel, add_neg_cancel]
    congr 1 <;> rw [add_smul, one_smul]
  let e := Fintype.equivFin (n ⊕ m)
  have hZ_re : (0 : Matrix (Fin (Fintype.card (n ⊕ m))) (Fin (Fintype.card (n ⊕ m))) 𝕜) ≤
      Z.reindex e e := by
    have h0 : (0 : Matrix (n ⊕ m) (n ⊕ m) 𝕜).reindex e e = 0 := by ext; rfl
    simpa only [h0] using reindex_le_reindex e hZ
  have hle_big : cfc f Z ≤ cfc f (Z + W) := by
    have h := hfmon (Fintype.card (n ⊕ m)) hZ_re (reindex_le_reindex e (le_add_of_nonneg_right hW))
    rw [cfc_reindex e f hZh, cfc_reindex e f
      ((Matrix.nonneg_iff_posSemidef.mp (hZ.trans (le_add_of_nonneg_right hW))).isHermitian)] at h
    simpa only [reindex_self_symm] using reindex_le_reindex e.symm h
  have hZtop : (cfc f Z).submatrix Sum.inl Sum.inl = Aᴴ * cfc f T * A + f 0 • (Y * Y) := by
    have hYh : Y.IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (1 - Aᴴ * A))).isHermitian
    rw [← cfc_isometry_conj U hU1 hU2 f hZ0h, cfc_fromBlocks_diagonal f hTh isHermitian_zero,
      cfc_zero_matrix]
    simp only [U, fromBlocks_conjTranspose, fromBlocks_multiply, hYh.eq, Matrix.mul_zero,
      add_zero, zero_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rfl
  have hATAh : (Aᴴ * T * A).IsHermitian := isHermitian_conjTranspose_mul_mul A hTh
  have hXTXh : (X * T * X).IsHermitian := by
    simpa only [hXh.eq] using isHermitian_conjTranspose_mul_mul X hTh
  rw [hZW, cfc_fromBlocks_diagonal f (hATAh.smul (IsSelfAdjoint.all _))
    (hXTXh.smul (IsSelfAdjoint.all _)), Matrix.le_iff] at hle_big
  have hsub : (cfc f Z).submatrix Sum.inl Sum.inl ≤ cfc f ((1 + ε) • (Aᴴ * T * A)) :=
    Matrix.le_iff.mpr <| by
      change ((fromBlocks (cfc f ((1 + ε) • (Aᴴ * T * A))) 0 0
        (cfc f ((1 + ε⁻¹) • (X * T * X))) - cfc f Z).submatrix Sum.inl Sum.inl).PosSemidef
      exact hle_big.submatrix Sum.inl
  rw [hZtop] at hsub
  have hYY_le : 0 ≤ f 0 • (Y * Y) := smul_matrix_nonneg (by
    change (0 : Matrix n n 𝕜) ≤ CFC.sqrt (1 - Aᴴ * A) * CFC.sqrt (1 - Aᴴ * A)
    rw [CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr hA)]
    exact sub_nonneg.mpr hA) (hfnonneg 0 (Set.mem_Ici.mpr le_rfl))
  exact (le_add_of_nonneg_right hYY_le).trans hsub

private theorem monotone_implies_contraction_rect {f : ℝ → ℝ}
    (hfcont : ContinuousOn f (Set.Ici 0)) (hfnonneg : ∀ t ∈ Set.Ici 0, 0 ≤ f t)
    (hfmon : ∀ d : ℕ, ∀ ⦃A B : Matrix (Fin d) (Fin d) 𝕜⦄, 0 ≤ A → A ≤ B → cfc f A ≤ cfc f B)
    {T : Matrix m m 𝕜} (hT : 0 ≤ T) {A : Matrix m n 𝕜} (hA : Aᴴ * A ≤ 1) :
    Aᴴ * cfc f T * A ≤ cfc f (Aᴴ * T * A) := by
  have hATA : 0 ≤ Aᴴ * T * A := Matrix.nonneg_iff_posSemidef.mpr
    ((Matrix.nonneg_iff_posSemidef.mp hT).conjTranspose_mul_mul_same A)
  have hcfcl : (Aᴴ * cfc f T * A).IsHermitian :=
    isHermitian_conjTranspose_mul_mul A (cfc_predicate f T)
  have hcfcr : (cfc f (Aᴴ * T * A)).IsHermitian := cfc_predicate f _
  refine Matrix.le_iff.mpr (PosSemidef.of_re_dotProduct_mulVec_nonneg (hcfcr.sub hcfcl) fun v => ?_)
  rw [sub_mulVec, dotProduct_sub, map_sub, sub_nonneg]
  have hev : ∀ᶠ c in Filter.map (fun ε : ℝ => 1 + ε) (𝓝[>] (0 : ℝ)),
      RCLike.re (star v ⬝ᵥ ((Aᴴ * cfc f T * A) *ᵥ v)) ≤
        RCLike.re (star v ⬝ᵥ (cfc f (c • (Aᴴ * T * A)) *ᵥ v)) := by
    rw [Filter.eventually_map]
    filter_upwards [self_mem_nhdsWithin] with ε (hεpos : 0 < ε)
    have hdiff := (Matrix.le_iff.mp
      (monotone_dilation_eps_step hfnonneg hfmon hT hA hεpos)).re_dotProduct_nonneg v
    rwa [sub_mulVec, dotProduct_sub, map_sub, sub_nonneg] at hdiff
  have hl : ∀ᶠ c in Filter.map (fun ε : ℝ => 1 + ε) (𝓝[>] (0 : ℝ)), 0 ≤ c := by
    rw [Filter.eventually_map]
    filter_upwards [self_mem_nhdsWithin] with ε (hεpos : 0 < ε)
    linarith
  have htend : Tendsto id (Filter.map (fun ε : ℝ => 1 + ε) (𝓝[>] (0 : ℝ))) (𝓝 1) := by
    intro s hs
    rw [Filter.mem_map]
    have h : Tendsto (fun ε : ℝ => 1 + ε) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa only [add_zero, id_eq] using
        (tendsto_const_nhds (x := (1 : ℝ))).add
          (continuousWithinAt_id (x := (0 : ℝ)) (s := Set.Ioi (0 : ℝ))).tendsto
    exact h hs
  exact le_of_tendsto_of_tendsto tendsto_const_nhds
    (re_star_dotProduct_cfc_smul_tendsto hATA hfcont v hl htend) hev

private lemma concave_lam_mul_le {f : ℝ → ℝ} (hfnonneg : ∀ t ∈ Set.Ici 0, 0 ≤ f t)
    (hconc : ∀ d : ℕ, ∀ ⦃A B : Matrix (Fin d) (Fin d) 𝕜⦄, A.IsHermitian → B.IsHermitian →
      spectrum ℝ A ⊆ Set.Ici 0 → spectrum ℝ B ⊆ Set.Ici 0 →
      ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • cfc f A + b • cfc f B ≤ cfc f (a • A + b • B))
    {A B : Matrix n n 𝕜} (hA : 0 ≤ A) (hAB : A ≤ B) {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) :
    lam • cfc f A ≤ cfc f (lam • B) := by
  have hAh : A.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp hA).isHermitian
  have hAI : spectrum ℝ A ⊆ Set.Ici 0 := fun μ hμ => by
    obtain ⟨i, rfl⟩ := hAh.spectrum_real_eq_range_eigenvalues ▸ hμ
    exact (Matrix.nonneg_iff_posSemidef.mp hA).eigenvalues_nonneg i
  let C : Matrix n n 𝕜 := (lam / (1 - lam)) • (B - A)
  have hC : 0 ≤ C := smul_matrix_nonneg (Matrix.le_iff.mp hAB).nonneg
    (div_nonneg hl0.le (sub_nonneg.mpr hl1.le))
  have hCh : C.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp hC).isHermitian
  have hCI : spectrum ℝ C ⊆ Set.Ici 0 := fun μ hμ => by
    obtain ⟨i, rfl⟩ := hCh.spectrum_real_eq_range_eigenvalues ▸ hμ
    exact (Matrix.nonneg_iff_posSemidef.mp hC).eigenvalues_nonneg i
  let e := Fintype.equivFin n
  have hle := hconc (Fintype.card n) (isHermitian_reindex e hAh) (isHermitian_reindex e hCh)
    (by rw [spectrum_reindex]; exact hAI) (by rw [spectrum_reindex]; exact hCI)
    hl0.le (sub_nonneg.mpr hl1.le) (by ring)
  rw [cfc_reindex e f hAh, cfc_reindex e f hCh, ← reindex_smul, ← reindex_smul, ← reindex_add,
    ← reindex_smul, ← reindex_smul, ← reindex_add, cfc_reindex e f] at hle
  · have hle' := reindex_le_reindex e.symm hle
    simp only [reindex_self_symm] at hle'
    have hcomb : lam • A + (1 - lam) • C = lam • B := by
      simp only [C, smul_smul, mul_div_cancel₀ _ (sub_ne_zero.mpr hl1.ne'), smul_sub]
      abel
    have hC_nonneg : 0 ≤ cfc f C := Matrix.nonneg_iff_posSemidef.mpr <|
      PosSemidef.of_re_dotProduct_mulVec_nonneg (cfc_predicate f C) fun v => by
        rw [hCh.re_star_dotProduct_cfc_mulVec f v]
        exact Finset.sum_nonneg fun i _ => mul_nonneg
          (hfnonneg _ (hCI (hCh.eigenvalues_mem_spectrum_real i))) (sq_nonneg _)
    have h0 : lam • cfc f A ≤ lam • cfc f A + (1 - lam) • cfc f C :=
      le_add_of_nonneg_right (smul_matrix_nonneg hC_nonneg (sub_nonneg.mpr hl1.le))
    exact h0.trans (hcomb ▸ hle')
  · exact (hAh.smul (IsSelfAdjoint.all _)).add (hCh.smul (IsSelfAdjoint.all _))

omit [Fintype m] [DecidableEq m] in
private theorem concave_implies_monotone {f : ℝ → ℝ}
    (hfcont : ContinuousOn f (Set.Ici 0)) (hfnonneg : ∀ t ∈ Set.Ici 0, 0 ≤ f t)
    (hconc : ∀ d : ℕ, ∀ ⦃A B : Matrix (Fin d) (Fin d) 𝕜⦄, A.IsHermitian → B.IsHermitian →
      spectrum ℝ A ⊆ Set.Ici 0 → spectrum ℝ B ⊆ Set.Ici 0 →
      ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • cfc f A + b • cfc f B ≤ cfc f (a • A + b • B))
    {A B : Matrix n n 𝕜} (hA : 0 ≤ A) (hAB : A ≤ B) : cfc f A ≤ cfc f B := by
  have hB : 0 ≤ B := hA.trans hAB
  refine Matrix.le_iff.mpr (PosSemidef.of_re_dotProduct_mulVec_nonneg
    ((cfc_predicate f B).sub (cfc_predicate f A)) fun v => ?_)
  rw [sub_mulVec, dotProduct_sub, map_sub, sub_nonneg]
  have hev : ∀ᶠ lam in 𝓝[<] (1 : ℝ),
      RCLike.re (star v ⬝ᵥ ((lam • cfc f A) *ᵥ v)) ≤
        RCLike.re (star v ⬝ᵥ (cfc f (lam • B) *ᵥ v)) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with lam ⟨hl0, hl1⟩
    have hdiff := (Matrix.le_iff.mp
      (concave_lam_mul_le hfnonneg hconc hA hAB hl0 hl1)).re_dotProduct_nonneg v
    rwa [sub_mulVec, dotProduct_sub, map_sub, sub_nonneg] at hdiff
  have hl_nonneg : ∀ᶠ lam in 𝓝[<] (1 : ℝ), 0 ≤ lam := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with lam h; exact h.1.le
  have hlhs_tend : Tendsto (fun lam : ℝ => RCLike.re (star v ⬝ᵥ ((lam • cfc f A) *ᵥ v)))
      (𝓝[<] (1 : ℝ)) (𝓝 (RCLike.re (star v ⬝ᵥ (cfc f A *ᵥ v)))) := by
    have heq : ∀ lam : ℝ, RCLike.re (star v ⬝ᵥ ((lam • cfc f A) *ᵥ v)) =
        lam * RCLike.re (star v ⬝ᵥ (cfc f A *ᵥ v)) := fun lam => by
      rw [smul_mulVec, dotProduct_smul, RCLike.smul_re]
    simp_rw [heq]
    simpa only [one_mul, id_eq] using
      (continuousWithinAt_id (x := (1 : ℝ)) (s := Set.Iio (1 : ℝ))).tendsto.mul_const _
  exact le_of_tendsto_of_tendsto hlhs_tend
    (re_star_dotProduct_cfc_smul_tendsto hB hfcont v hl_nonneg
      (continuousWithinAt_id (x := (1 : ℝ)) (s := Set.Iio (1 : ℝ))).tendsto) hev

end HansenPedersenHelpers

/-! ### Hansen–Pedersen operator Jensen characterizations -/

section HansenPedersen

/-- Theorem 2.1 of [HansenPedersen1982] (concave form) for finite matrices over `[RCLike 𝕜]`:
for any convex set `I ⊆ ℝ` with `0 ∈ I` and `f : ℝ → ℝ` satisfying `0 ≤ f 0`, operator
concavity on `I`, the single-contraction Hansen inequality `Aᴴ * cfc f T * A ≤ cfc f (Aᴴ * T * A)`,
the finite-sum contraction operator Jensen inequality, and the orthogonal projection inequality
are all equivalent (when quantified over all matrix dimensions `d : ℕ`). -/
theorem hansenPedersen_concave_tfae (𝕜 : Type*) [RCLike 𝕜] {I : Set ℝ} (_hI : Convex ℝ I)
    (h0 : (0 : ℝ) ∈ I) {f : ℝ → ℝ} (hf0 : 0 ≤ f 0) :
    List.TFAE
      [ ∀ d : ℕ, ∀ ⦃A B : Matrix (Fin d) (Fin d) 𝕜⦄, A.IsHermitian → B.IsHermitian →
          spectrum ℝ A ⊆ I → spectrum ℝ B ⊆ I → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
          a • cfc f A + b • cfc f B ≤ cfc f (a • A + b • B),
        ∀ d : ℕ, ∀ ⦃T A : Matrix (Fin d) (Fin d) 𝕜⦄, T.IsHermitian → spectrum ℝ T ⊆ I →
          Aᴴ * A ≤ 1 → Aᴴ * cfc f T * A ≤ cfc f (Aᴴ * T * A),
        ∀ d k : ℕ, ∀ (T A : Fin k → Matrix (Fin d) (Fin d) 𝕜), (∀ i, (T i).IsHermitian) →
          (∀ i, spectrum ℝ (T i) ⊆ I) → ∑ i, (A i)ᴴ * A i ≤ 1 →
          ∑ i, (A i)ᴴ * cfc f (T i) * A i ≤ cfc f (∑ i, (A i)ᴴ * T i * A i),
        ∀ d : ℕ, ∀ ⦃T P : Matrix (Fin d) (Fin d) 𝕜⦄, T.IsHermitian → spectrum ℝ T ⊆ I →
          P.IsHermitian → P * P = P → P * cfc f T * P ≤ cfc f (P * T * P) ] := by
  tfae_have 1 → 4 := fun hconc d _ _ hT hTI hP hPP =>
    proj_conj_le_cfc_proj_of_concave f hf0 (fun _ _ hA hB => hconc d hA hB) hT hTI hP hPP
  tfae_have 4 → 2 := fun hproj d _ _ hT hTI hA =>
    proj_implies_contraction_rect h0 hf0 (fun _ _ hT' hT'I hP' hPP' => hproj _ hT' hT'I hP' hPP')
      hT hTI hA
  tfae_have 2 → 3 := fun hcontr _ _ T A hT hTI hA =>
    contraction_implies_fin_jensen hf0 hcontr T A hT hTI hA
  tfae_have 3 → 1 := fun hjensen d _ _ hA hB hAI hBI _ _ ha hb hab =>
    fin_jensen_implies_concave f (fun T A hT hTI hC => hjensen d 2 T A hT hTI hC.le)
      hA hB hAI hBI ha hb hab
  tfae_finish

/-- Theorem 2.1 of [HansenPedersen1982] (convex form) for finite matrices over `[RCLike 𝕜]`:
for any convex set `I ⊆ ℝ` with `0 ∈ I` and `f : ℝ → ℝ` satisfying `f 0 ≤ 0`, operator
convexity on `I`, the single-contraction inequality `cfc f (Aᴴ * T * A) ≤ Aᴴ * cfc f T * A`,
the finite-sum contraction operator Jensen inequality, and the orthogonal projection inequality
are all equivalent (reduced directly to `hansenPedersen_concave_tfae` applied to `-f`). -/
theorem hansenPedersen_convex_tfae (𝕜 : Type*) [RCLike 𝕜] {I : Set ℝ} (hI : Convex ℝ I)
    (h0 : (0 : ℝ) ∈ I) {f : ℝ → ℝ} (hf0 : f 0 ≤ 0) :
    List.TFAE
      [ ∀ d : ℕ, ∀ ⦃A B : Matrix (Fin d) (Fin d) 𝕜⦄, A.IsHermitian → B.IsHermitian →
          spectrum ℝ A ⊆ I → spectrum ℝ B ⊆ I → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
          cfc f (a • A + b • B) ≤ a • cfc f A + b • cfc f B,
        ∀ d : ℕ, ∀ ⦃T A : Matrix (Fin d) (Fin d) 𝕜⦄, T.IsHermitian → spectrum ℝ T ⊆ I →
          Aᴴ * A ≤ 1 → cfc f (Aᴴ * T * A) ≤ Aᴴ * cfc f T * A,
        ∀ d k : ℕ, ∀ (T A : Fin k → Matrix (Fin d) (Fin d) 𝕜), (∀ i, (T i).IsHermitian) →
          (∀ i, spectrum ℝ (T i) ⊆ I) → ∑ i, (A i)ᴴ * A i ≤ 1 →
          cfc f (∑ i, (A i)ᴴ * T i * A i) ≤ ∑ i, (A i)ᴴ * cfc f (T i) * A i,
        ∀ d : ℕ, ∀ ⦃T P : Matrix (Fin d) (Fin d) 𝕜⦄, T.IsHermitian → spectrum ℝ T ⊆ I →
          P.IsHermitian → P * P = P → cfc f (P * T * P) ≤ P * cfc f T * P ] := by
  have hneg := hansenPedersen_concave_tfae 𝕜 hI h0 (f := -f) (neg_nonneg.mpr hf0)
  have heq :
      [ ∀ d : ℕ, ∀ ⦃A B : Matrix (Fin d) (Fin d) 𝕜⦄, A.IsHermitian → B.IsHermitian →
          spectrum ℝ A ⊆ I → spectrum ℝ B ⊆ I → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
          a • cfc (-f) A + b • cfc (-f) B ≤ cfc (-f) (a • A + b • B),
        ∀ d : ℕ, ∀ ⦃T A : Matrix (Fin d) (Fin d) 𝕜⦄, T.IsHermitian → spectrum ℝ T ⊆ I →
          Aᴴ * A ≤ 1 → Aᴴ * cfc (-f) T * A ≤ cfc (-f) (Aᴴ * T * A),
        ∀ d k : ℕ, ∀ (T A : Fin k → Matrix (Fin d) (Fin d) 𝕜), (∀ i, (T i).IsHermitian) →
          (∀ i, spectrum ℝ (T i) ⊆ I) → ∑ i, (A i)ᴴ * A i ≤ 1 →
          ∑ i, (A i)ᴴ * cfc (-f) (T i) * A i ≤ cfc (-f) (∑ i, (A i)ᴴ * T i * A i),
        ∀ d : ℕ, ∀ ⦃T P : Matrix (Fin d) (Fin d) 𝕜⦄, T.IsHermitian → spectrum ℝ T ⊆ I →
          P.IsHermitian → P * P = P → P * cfc (-f) T * P ≤ cfc (-f) (P * T * P) ] =
      [ ∀ d : ℕ, ∀ ⦃A B : Matrix (Fin d) (Fin d) 𝕜⦄, A.IsHermitian → B.IsHermitian →
          spectrum ℝ A ⊆ I → spectrum ℝ B ⊆ I → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
          cfc f (a • A + b • B) ≤ a • cfc f A + b • cfc f B,
        ∀ d : ℕ, ∀ ⦃T A : Matrix (Fin d) (Fin d) 𝕜⦄, T.IsHermitian → spectrum ℝ T ⊆ I →
          Aᴴ * A ≤ 1 → cfc f (Aᴴ * T * A) ≤ Aᴴ * cfc f T * A,
        ∀ d k : ℕ, ∀ (T A : Fin k → Matrix (Fin d) (Fin d) 𝕜), (∀ i, (T i).IsHermitian) →
          (∀ i, spectrum ℝ (T i) ⊆ I) → ∑ i, (A i)ᴴ * A i ≤ 1 →
          cfc f (∑ i, (A i)ᴴ * T i * A i) ≤ ∑ i, (A i)ᴴ * cfc f (T i) * A i,
        ∀ d : ℕ, ∀ ⦃T P : Matrix (Fin d) (Fin d) 𝕜⦄, T.IsHermitian → spectrum ℝ T ⊆ I →
          P.IsHermitian → P * P = P → cfc f (P * T * P) ≤ P * cfc f T * P ] := by
    simp only [Pi.neg_apply, cfc_neg, smul_neg, ← neg_add, neg_le_neg_iff, Matrix.mul_neg,
      Matrix.neg_mul, Finset.sum_neg_distrib]
  rwa [heq] at hneg

/-- Remark 2.3 of [HansenPedersen1982] (isometric weights without `0 ∈ I` or `0 ≤ f 0`):
for any convex set `I ⊆ ℝ` and `f : ℝ → ℝ`, operator concavity on `I`, the rectangular isometry
inequality (`Vᴴ * V = 1`), and the isometric finite-sum operator Jensen inequality
(`∑ (A i)ᴴ * A i = 1`) are equivalent. -/
theorem hansenPedersen_isometry_tfae (𝕜 : Type*) [RCLike 𝕜] {I : Set ℝ} (_hI : Convex ℝ I)
    (f : ℝ → ℝ) :
    List.TFAE
      [ ∀ d : ℕ, ∀ ⦃A B : Matrix (Fin d) (Fin d) 𝕜⦄, A.IsHermitian → B.IsHermitian →
          spectrum ℝ A ⊆ I → spectrum ℝ B ⊆ I → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
          a • cfc f A + b • cfc f B ≤ cfc f (a • A + b • B),
        ∀ d₁ d₂ : ℕ, ∀ ⦃T : Matrix (Fin d₁) (Fin d₁) 𝕜⦄ ⦃V : Matrix (Fin d₁) (Fin d₂) 𝕜⦄,
          T.IsHermitian → spectrum ℝ T ⊆ I → Vᴴ * V = 1 →
          Vᴴ * cfc f T * V ≤ cfc f (Vᴴ * T * V),
        ∀ d k : ℕ, ∀ (T A : Fin k → Matrix (Fin d) (Fin d) 𝕜), (∀ i, (T i).IsHermitian) →
          (∀ i, spectrum ℝ (T i) ⊆ I) → ∑ i, (A i)ᴴ * A i = 1 →
          ∑ i, (A i)ᴴ * cfc f (T i) * A i ≤ cfc f (∑ i, (A i)ᴴ * T i * A i) ] := by
  tfae_have 1 → 2 := fun hconc _ _ _ _ hT hTI hV => concave_implies_isometry_rect hconc hT hTI hV
  tfae_have 2 → 3 := fun hiso _ _ T A hT hTI hA =>
    isometry_implies_fin_jensen_rect hiso T A hT hTI hA
  tfae_have 3 → 1 := fun hjensen d _ _ hA hB hAI hBI _ _ ha hb hab =>
    fin_jensen_implies_concave f (fun T C hT hTI hC => hjensen d 2 T C hT hTI hC)
      hA hB hAI hBI ha hb hab
  tfae_finish

/-- Theorem 2.5 of [HansenPedersen1982]: a continuous nonnegative function `f : [0, ∞) → [0, ∞)`
is operator monotone on `[0, ∞)` (across all finite matrix dimensions) if and only if it is
operator concave on `[0, ∞)`. -/
theorem hansenPedersen_monotone_iff (𝕜 : Type*) [RCLike 𝕜] {f : ℝ → ℝ}
    (hfcont : ContinuousOn f (Set.Ici 0)) (hfnonneg : ∀ t ∈ Set.Ici 0, 0 ≤ f t) :
    (∀ d : ℕ, ∀ ⦃A B : Matrix (Fin d) (Fin d) 𝕜⦄, 0 ≤ A → A ≤ B → cfc f A ≤ cfc f B) ↔
      (∀ d : ℕ, ∀ ⦃A B : Matrix (Fin d) (Fin d) 𝕜⦄, A.IsHermitian → B.IsHermitian →
        spectrum ℝ A ⊆ Set.Ici 0 → spectrum ℝ B ⊆ Set.Ici 0 →
        ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
        a • cfc f A + b • cfc f B ≤ cfc f (a • A + b • B)) := by
  constructor
  · intro hfmon
    have hcontr : ∀ d : ℕ, ∀ ⦃T A : Matrix (Fin d) (Fin d) 𝕜⦄, T.IsHermitian →
        spectrum ℝ T ⊆ Set.Ici 0 → Aᴴ * A ≤ 1 → Aᴴ * cfc f T * A ≤ cfc f (Aᴴ * T * A) := by
      intro d T A hT hTI hA
      have hT0 : 0 ≤ T := Matrix.nonneg_iff_posSemidef.mpr <|
        hT.posSemidef_iff_eigenvalues_nonneg.mpr fun i =>
          hTI (hT.eigenvalues_mem_spectrum_real i)
      exact monotone_implies_contraction_rect hfcont hfnonneg hfmon hT0 hA
    exact ((hansenPedersen_concave_tfae 𝕜 (convex_Ici 0) (Set.mem_Ici.mpr le_rfl)
      (hfnonneg 0 (Set.mem_Ici.mpr le_rfl))).out 2 1).mp hcontr
  · intro hconc d A B hA hAB
    exact concave_implies_monotone hfcont hfnonneg hconc hA hAB

section RectangularLifts

variable {m n ι 𝕜 : Type*} [Fintype m] [Fintype n] [Fintype ι]
  [DecidableEq m] [DecidableEq n] [RCLike 𝕜]

/-- Rectangular Hansen inequality [Hansen1980] derived from operator monotonicity of a continuous
nonnegative function `f` on `[0, ∞)`: `0 ≤ T` and `Aᴴ * A ≤ 1` imply
`Aᴴ * cfc f T * A ≤ cfc f (Aᴴ * T * A)` for arbitrary rectangular `A : Matrix m n 𝕜`. -/
theorem hansen_of_operatorMonotone {f : ℝ → ℝ}
    (hfcont : ContinuousOn f (Set.Ici 0)) (hfnonneg : ∀ t ∈ Set.Ici 0, 0 ≤ f t)
    (hfmon : ∀ d : ℕ, ∀ ⦃A B : Matrix (Fin d) (Fin d) 𝕜⦄, 0 ≤ A → A ≤ B → cfc f A ≤ cfc f B)
    {T : Matrix m m 𝕜} (hT : 0 ≤ T) {A : Matrix m n 𝕜} (hA : Aᴴ * A ≤ 1) :
    Aᴴ * cfc f T * A ≤ cfc f (Aᴴ * T * A) :=
  monotone_implies_contraction_rect hfcont hfnonneg hfmon hT hA

omit [DecidableEq m] [DecidableEq n] in
private lemma lift_sum_fromBlocks_mul (A : ι → Matrix m n 𝕜) (M : ι → Matrix m m 𝕜) :
    let eι := Fintype.equivFin ι
    let emn := Fintype.equivFin (m ⊕ n)
    let B : Fin (Fintype.card ι) → Matrix (Fin (Fintype.card (m ⊕ n)))
        (Fin (Fintype.card (m ⊕ n))) 𝕜 := fun i =>
      (fromBlocks (0 : Matrix m m 𝕜) (A (eι.symm i)) 0 (0 : Matrix n n 𝕜)).reindex emn emn
    (∑ i : Fin (Fintype.card ι), (B i)ᴴ *
      ((fromBlocks (M (eι.symm i)) 0 0 (0 : Matrix n n 𝕜)).reindex emn emn) * B i) =
      (fromBlocks (0 : Matrix m m 𝕜) 0 0 (∑ i, (A i)ᴴ * M i * A i)).reindex emn emn := by
  let eι := Fintype.equivFin ι
  let emn := Fintype.equivFin (m ⊕ n)
  dsimp only
  simp_rw [← reindex_conjTranspose, ← reindex_mul, ← reindex_sum]
  congr 1
  simp only [fromBlocks_conjTranspose, fromBlocks_multiply, conjTranspose_zero,
    Matrix.zero_mul, Matrix.mul_zero, add_zero]
  rw [Equiv.sum_comp eι.symm (fun i => fromBlocks (0 : Matrix m m 𝕜) 0 0 ((A i)ᴴ * M i * A i))]
  ext x y; rcases x with r | r <;> rcases y with c | c <;> simp [Matrix.sum_apply]

omit [DecidableEq m] [DecidableEq n] in
private lemma lift_sum_fromBlocks_sq (A : ι → Matrix m n 𝕜) :
    let eι := Fintype.equivFin ι
    let emn := Fintype.equivFin (m ⊕ n)
    let B : Fin (Fintype.card ι) → Matrix (Fin (Fintype.card (m ⊕ n)))
        (Fin (Fintype.card (m ⊕ n))) 𝕜 := fun i =>
      (fromBlocks (0 : Matrix m m 𝕜) (A (eι.symm i)) 0 (0 : Matrix n n 𝕜)).reindex emn emn
    ∑ i : Fin (Fintype.card ι), (B i)ᴴ * B i =
      (fromBlocks (0 : Matrix m m 𝕜) 0 0 (∑ i, (A i)ᴴ * A i)).reindex emn emn := by
  let eι := Fintype.equivFin ι
  let emn := Fintype.equivFin (m ⊕ n)
  dsimp only
  simp_rw [← reindex_conjTranspose, ← reindex_mul, ← reindex_sum]
  congr 1
  simp only [fromBlocks_conjTranspose, fromBlocks_multiply, conjTranspose_zero,
    Matrix.zero_mul, Matrix.mul_zero, add_zero]
  rw [Equiv.sum_comp eι.symm (fun i => fromBlocks (0 : Matrix m m 𝕜) 0 0 ((A i)ᴴ * A i))]
  ext x y; rcases x with r | r <;> rcases y with c | c <;> simp [Matrix.sum_apply]

/-- Rectangular Hansen–Pedersen operator Jensen inequality [HansenPedersen1982] for contraction
sums `∑ i, (A i)ᴴ * A i ≤ 1` over any finite index type `ι` when `0 ∈ I`, `0 ≤ f 0`, and `f`
is operator concave on `I`. -/
theorem operatorJensen_of_operatorConcave {I : Set ℝ} (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    {f : ℝ → ℝ} (hf0 : 0 ≤ f 0)
    (hconc : ∀ d : ℕ, ∀ ⦃A B : Matrix (Fin d) (Fin d) 𝕜⦄, A.IsHermitian → B.IsHermitian →
      spectrum ℝ A ⊆ I → spectrum ℝ B ⊆ I → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • cfc f A + b • cfc f B ≤ cfc f (a • A + b • B))
    (T : ι → Matrix m m 𝕜) (A : ι → Matrix m n 𝕜) (hT : ∀ i, (T i).IsHermitian)
    (hTI : ∀ i, spectrum ℝ (T i) ⊆ I) (hA : ∑ i, (A i)ᴴ * A i ≤ 1) :
    ∑ i, (A i)ᴴ * cfc f (T i) * A i ≤ cfc f (∑ i, (A i)ᴴ * T i * A i) := by
  let eι := Fintype.equivFin ι
  let emn := Fintype.equivFin (m ⊕ n)
  let S : Fin (Fintype.card ι) → Matrix (Fin (Fintype.card (m ⊕ n)))
      (Fin (Fintype.card (m ⊕ n))) 𝕜 := fun i =>
    (fromBlocks (T (eι.symm i)) 0 0 (0 : Matrix n n 𝕜)).reindex emn emn
  let B : Fin (Fintype.card ι) → Matrix (Fin (Fintype.card (m ⊕ n)))
      (Fin (Fintype.card (m ⊕ n))) 𝕜 := fun i =>
    (fromBlocks (0 : Matrix m m 𝕜) (A (eι.symm i)) 0 (0 : Matrix n n 𝕜)).reindex emn emn
  have hS_h (i : Fin (Fintype.card ι)) : (S i).IsHermitian := by
    apply isHermitian_reindex
    change (fromBlocks (T (eι.symm i)) 0 0 (0 : Matrix n n 𝕜))ᴴ = _
    simp only [fromBlocks_conjTranspose, (hT _).eq, conjTranspose_zero]
  have hS_I (i : Fin (Fintype.card ι)) : spectrum ℝ (S i) ⊆ I := by
    rw [spectrum_reindex]
    exact (spectrum_fromBlocks_diagonal_subset _ _).trans <|
      Set.union_subset (hTI _) (spectrum_zero_subset.trans (Set.singleton_subset_iff.mpr h0))
  have hB_contr : ∑ i, (B i)ᴴ * B i ≤ 1 := by
    rw [lift_sum_fromBlocks_sq A, ← reindex_one (e := emn)]
    refine reindex_le_reindex emn ?_
    have heq : (1 : Matrix (m ⊕ n) (m ⊕ n) 𝕜) - fromBlocks 0 0 0 (∑ i, (A i)ᴴ * A i) =
        fromBlocks (1 : Matrix m m 𝕜) 0 0 (1 - ∑ i, (A i)ᴴ * A i) := by
      ext x y; rcases x with r | r <;> rcases y with c | c <;>
        simp [Matrix.sub_apply, Matrix.one_apply]
    rw [Matrix.le_iff, heq]
    exact Matrix.fromBlocks_posSemidef_diagonal _ _ PosSemidef.one (Matrix.le_iff.mp hA)
  have h3 : ∀ d k : ℕ, ∀ (T A : Fin k → Matrix (Fin d) (Fin d) 𝕜), (∀ i, (T i).IsHermitian) →
      (∀ i, spectrum ℝ (T i) ⊆ I) → ∑ i, (A i)ᴴ * A i ≤ 1 →
      ∑ i, (A i)ᴴ * cfc f (T i) * A i ≤ cfc f (∑ i, (A i)ᴴ * T i * A i) :=
    ((hansenPedersen_concave_tfae 𝕜 hI h0 hf0).out 1 3).mp hconc
  have hjensen := h3 (Fintype.card (m ⊕ n)) (Fintype.card ι) S B hS_h hS_I hB_contr
  have hSc : ∀ i, cfc f (S i) =
      (fromBlocks (cfc f (T (eι.symm i))) 0 0 (f 0 • (1 : Matrix n n 𝕜))).reindex emn emn := by
    intro i
    have hZ : (fromBlocks (T (eι.symm i)) 0 0 (0 : Matrix n n 𝕜)).IsHermitian := by
      change (fromBlocks (T (eι.symm i)) 0 0 (0 : Matrix n n 𝕜))ᴴ = _
      simp only [fromBlocks_conjTranspose, (hT _).eq, conjTranspose_zero]
    rw [cfc_reindex emn f hZ, cfc_fromBlocks_diagonal f (hT _) isHermitian_zero, cfc_zero_matrix]
  have hBcTB : ∑ i, (B i)ᴴ * cfc f (S i) * B i =
      (fromBlocks (0 : Matrix m m 𝕜) 0 0 (∑ i, (A i)ᴴ * cfc f (T i) * A i)).reindex emn emn := by
    simp_rw [hSc]
    have hB0 : ∀ i, (B i)ᴴ *
        ((fromBlocks (cfc f (T (eι.symm i))) 0 0 (f 0 • (1 : Matrix n n 𝕜))).reindex emn emn) *
        B i = (B i)ᴴ *
        ((fromBlocks (cfc f (T (eι.symm i))) 0 0 (0 : Matrix n n 𝕜)).reindex emn emn) * B i := by
      intro i
      simp only [B, ← reindex_conjTranspose, ← reindex_mul]
      congr 1
      simp only [fromBlocks_conjTranspose, fromBlocks_multiply, conjTranspose_zero,
        Matrix.zero_mul, Matrix.mul_zero, add_zero]
    simp_rw [hB0]
    exact lift_sum_fromBlocks_mul A (fun i => cfc f (T i))
  have hsum_h : (∑ i, (A i)ᴴ * T i * A i).IsHermitian :=
    isHermitian_finset_sum Finset.univ fun i _ => isHermitian_conjTranspose_mul_mul (A i) (hT i)
  rw [lift_sum_fromBlocks_mul A T, hBcTB, cfc_reindex emn f (by
    change (fromBlocks (0 : Matrix m m 𝕜) 0 0 (∑ i, (A i)ᴴ * T i * A i))ᴴ = _
    simp only [fromBlocks_conjTranspose, conjTranspose_zero, hsum_h.eq])] at hjensen
  have hle' := reindex_le_reindex emn.symm hjensen
  simp only [reindex_self_symm] at hle'
  rw [cfc_fromBlocks_diagonal f isHermitian_zero hsum_h, cfc_zero_matrix, Matrix.le_iff] at hle'
  exact Matrix.le_iff.mpr <| by
    change ((fromBlocks (f 0 • (1 : Matrix m m 𝕜)) 0 0 (cfc f (∑ i, (A i)ᴴ * T i * A i)) -
      fromBlocks 0 0 0 (∑ i, (A i)ᴴ * cfc f (T i) * A i)).submatrix Sum.inr Sum.inr).PosSemidef
    exact hle'.submatrix Sum.inr

/-- Rectangular Hansen–Pedersen operator Jensen inequality [HansenPedersen1982] for isometric
weights `∑ i, (A i)ᴴ * A i = 1` over any finite index type `ι` and any convex `I ⊆ ℝ`
(without requiring `0 ∈ I` or `0 ≤ f 0`). -/
theorem operatorJensen_of_operatorConcaveOn_eq_one {I : Set ℝ} (_hI : Convex ℝ I) {f : ℝ → ℝ}
    (hconc : ∀ d : ℕ, ∀ ⦃A B : Matrix (Fin d) (Fin d) 𝕜⦄, A.IsHermitian → B.IsHermitian →
      spectrum ℝ A ⊆ I → spectrum ℝ B ⊆ I → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • cfc f A + b • cfc f B ≤ cfc f (a • A + b • B))
    (T : ι → Matrix m m 𝕜) (A : ι → Matrix m n 𝕜) (hT : ∀ i, (T i).IsHermitian)
    (hTI : ∀ i, spectrum ℝ (T i) ⊆ I) (hA : ∑ i, (A i)ᴴ * A i = 1) :
    ∑ i, (A i)ᴴ * cfc f (T i) * A i ≤ cfc f (∑ i, (A i)ᴴ * T i * A i) := by
  classical
  let Tbig : Matrix (m × ι) (m × ι) 𝕜 := blockDiagonal T
  let V : Matrix (m × ι) n 𝕜 := Matrix.of fun p c => A p.2 p.1 c
  obtain ⟨hVV, hVblock⟩ := stackedIsometry_mul_blockDiagonal A T
  obtain ⟨_, hVc⟩ := stackedIsometry_mul_blockDiagonal A (fun i => cfc f (T i))
  have hTbig_h : Tbig.IsHermitian :=
    (blockDiagonal_conjTranspose T).trans (congrArg blockDiagonal (funext hT))
  have hTbig_I : spectrum ℝ Tbig ⊆ I :=
    (spectrum_blockDiagonal_subset T).trans (Set.iUnion_subset hTI)
  have hle := concave_implies_isometry_rect hconc hTbig_h hTbig_I (hVV.trans hA)
  rwa [cfc_blockDiagonal_rclike f T hT, hVc, hVblock] at hle

end RectangularLifts

end HansenPedersen

/-! ### Integral representations via `cfc_setIntegral` -/

section IntegralRepresentations

private lemma integrableOn_one_add_sq_inv :
    IntegrableOn (fun s : ℝ => (1 + s) ^ (-2 : ℝ)) (Set.Ioi 0) := by
  have hderiv : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ => -(1 + x)⁻¹) ((1 + s) ^ (-2 : ℝ)) s := by
    intro s hs
    have hpos : (1 + s) ≠ 0 := by linarith [hs.out]
    have hd : HasDerivAt (fun x : ℝ => 1 + x) 1 s := (hasDerivAt_id' s).const_add 1
    convert (hd.inv hpos).neg using 1
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (by linarith [hs.out]),
      Real.rpow_natCast]
    ring
  have hnonneg : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ (1 + s) ^ (-2 : ℝ) := fun s hs =>
    Real.rpow_nonneg (by linarith [hs.out]) (-2)
  have htend : Tendsto (fun x : ℝ => -(1 + x)⁻¹) atTop (nhds 0) := by
    have ht : Tendsto (fun x : ℝ => (1 : ℝ) + x) atTop atTop :=
      tendsto_const_nhds.add_atTop tendsto_id
    simpa only [Function.comp_def, neg_zero] using (tendsto_inv_atTop_zero.comp ht).neg
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htend

private lemma spectrum_pos_of_posDef {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {A : Matrix n n 𝕜} (hA : A.PosDef) {t : ℝ} (ht : t ∈ spectrum ℝ A) : 0 < t := by
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at ht
  rcases ht with ⟨i, rfl⟩
  exact hA.eigenvalues_pos i

private lemma betaIntegral_rpow_eq_pi_div_sin {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    ↑(∫ x in Set.Ioo (0 : ℝ) 1, x ^ (p - 1) * (1 - x) ^ (-p)) =
      (↑(Real.pi / Real.sin (Real.pi * p)) : ℂ) := by
  have hbeta : Complex.betaIntegral (p : ℂ) (1 - p : ℂ) =
      ↑(Real.pi / Real.sin (Real.pi * p)) := by
    rw [Complex.betaIntegral_eq_Gamma_mul_div (p : ℂ) (1 - p : ℂ) (by simpa using hp.1)
      (by simpa using sub_pos.mpr hp.2), add_sub_cancel, Complex.Gamma_one, div_one,
      Complex.Gamma_mul_Gamma_one_sub]
    push_cast
    rfl
  rw [← hbeta, Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hcongr : Set.EqOn
      (fun x : ℝ => (x : ℂ) ^ ((p : ℂ) - 1) * (1 - (x : ℂ)) ^ ((1 - (p : ℂ)) - 1))
      (fun x : ℝ => ((x ^ (p - 1) * (1 - x) ^ (-p) : ℝ) : ℂ))
      (Set.Ioo (0 : ℝ) 1) := by
    intro x hx
    have hx0 : 0 ≤ x := hx.1.le
    have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2.le
    dsimp only
    rw [show (p : ℂ) - 1 = ↑(p - 1) by push_cast; ring,
      show (1 - (p : ℂ)) - 1 = ↑(-p) by push_cast; ring,
      show (1 : ℂ) - (x : ℂ) = ↑(1 - x) by push_cast; ring,
      ← Complex.ofReal_cpow hx0, ← Complex.ofReal_cpow hx1, ← Complex.ofReal_mul]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hcongr]
  exact (integral_ofReal (𝕜 := ℂ) (f := fun x : ℝ => x ^ (p - 1) * (1 - x) ^ (-p))).symm

private lemma rpowIntegrand₀₁_change_of_variables {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    ∫ x in Set.Ioo (0 : ℝ) 1, x ^ (p - 1) * (1 - x) ^ (-p) =
      ∫ t in Set.Ioi (0 : ℝ), Real.rpowIntegrand₀₁ p t 1 := by
  let g : ℝ → ℝ := fun t => t / (t + 1)
  let g' : ℝ → ℝ := fun t => (t + 1)⁻¹ ^ 2
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt g (g' t) (Set.Ioi 0) t := by
    intro t ht
    have hd1 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id' t
    have hd : HasDerivAt g (g' t) t := by
      convert hd1.div (hd1.add_const 1) (by linarith [ht.out]) using 1
      simp only [g', inv_pow]; field_simp; ring
    exact hd.hasDerivWithinAt
  have hinj : Set.InjOn g (Set.Ioi 0) := by
    intro a ha b hb hab
    dsimp only [g] at hab
    rw [div_eq_div_iff (by linarith [ha.out]) (by linarith [hb.out])] at hab
    linarith
  have himg : g '' Set.Ioi 0 = Set.Ioo 0 1 := by
    ext x
    refine ⟨?_, fun hx => ⟨x / (1 - x), div_pos hx.1 (sub_pos.mpr hx.2), ?_⟩⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨div_pos ht.out (by linarith [ht.out]),
        (div_lt_one (by linarith [ht.out])).mpr (by linarith [ht.out])⟩
    · have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.2.ne'
      dsimp only [g]; field_simp; ring
  rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    hderiv hinj]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : 0 < t := ht.out
  have ht1 : 0 < t + 1 := by linarith
  dsimp only [g, g']
  rw [Real.rpowIntegrand₀₁_eq_pow_div hp ht0.le zero_le_one, smul_eq_mul,
    abs_of_nonneg (sq_nonneg _), inv_pow, Real.div_rpow ht0.le ht1.le,
    show (1 : ℝ) - t / (t + 1) = (t + 1)⁻¹ by field_simp; ring,
    Real.inv_rpow ht1.le, Real.rpow_neg ht1.le, inv_inv,
    ← Real.rpow_natCast (t + 1) 2, ← Real.rpow_neg ht1.le]
  have hmul : (t + 1) ^ (-(2 : ℕ) : ℝ) * ((t + 1) ^ p * (t + 1) ^ (-(p - 1))) =
      (t + 1)⁻¹ := by
    rw [← Real.rpow_add ht1, ← Real.rpow_add ht1, ← Real.rpow_neg_one (t + 1)]
    congr 1; norm_num
  calc (t + 1) ^ (-(2 : ℕ) : ℝ) * (t ^ (p - 1) / (t + 1) ^ (p - 1) * (t + 1) ^ p)
      = t ^ (p - 1) * ((t + 1) ^ (-(2 : ℕ) : ℝ) * ((t + 1) ^ p * (t + 1) ^ (-(p - 1)))) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg ht1.le]; ring
    _ = t ^ (p - 1) * (t + 1)⁻¹ := by rw [hmul]
    _ = t ^ (p - 1) * 1 / (t + 1) := by ring

private lemma integral_rpowIntegrand₀₁_one_eq {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    ∫ s in Set.Ioi (0 : ℝ), Real.rpowIntegrand₀₁ p s 1 = Real.pi / Real.sin (Real.pi * p) :=
  (rpowIntegrand₀₁_change_of_variables hp).symm.trans
    (Complex.ofReal_injective (betaIntegral_rpow_eq_pi_div_sin hp))

/-- Scalar integral representation `t ^ p = (sin (π p) / π) ∫₀^∞ s ^ (p - 1) (t / (t + s)) ds`
for `p ∈ (0, 1)` and `0 ≤ t`. -/
theorem rpow_eq_const_mul_setIntegral_div_add {p t : ℝ} (hp : p ∈ Set.Ioo 0 1) (ht : 0 ≤ t) :
    t ^ p = (Real.sin (Real.pi * p) / Real.pi) *
      ∫ s in Set.Ioi (0 : ℝ), s ^ (p - 1) * (t / (t + s)) := by
  rw [Real.rpow_eq_const_mul_integral hp ht, integral_rpowIntegrand₀₁_one_eq hp, inv_div]
  congr 1
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  rw [Real.rpowIntegrand₀₁_eq_pow_div hp hs.out.le ht, add_comm s t, mul_div_assoc]

private lemma continuousOn_rpow_resolvent {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {A : Matrix n n 𝕜} (hA : 0 ≤ A) {p : ℝ} :
    ContinuousOn (fun q : ℝ × ℝ => q.1 ^ (p - 1) * (q.2 / (q.2 + q.1)))
      (Set.Ioi 0 ×ˢ spectrum ℝ A) := by
  refine ContinuousOn.mul
    (ContinuousOn.rpow_const continuousOn_fst fun q hq => Or.inl hq.1.out.ne') ?_
  refine ContinuousOn.div continuousOn_snd (continuousOn_snd.add continuousOn_fst) ?_
  rintro ⟨s, t⟩ ⟨hs, ht⟩
  exact (add_pos_of_nonneg_of_pos (spectrum_nonneg_of_nonneg hA ht) hs.out).ne'

private lemma bound_rpow_resolvent_ae {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {A : Matrix n n 𝕜} (hA : 0 ≤ A) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    ∀ᵐ (s : ℝ) ∂volume.restrict (Set.Ioi 0),
      ∀ t ∈ spectrum ℝ A, ‖s ^ (p - 1) * (t / (t + s))‖ ≤ Real.rpowIntegrand₀₁ p s (max ‖A‖ 1) := by
  have hR : 0 ≤ max ‖A‖ 1 := by positivity
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs t ht
  have hs0 : 0 < s := hs.out
  have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hA ht
  have htR : t ≤ max ‖A‖ 1 := (le_abs_self t).trans <|
    ((Real.norm_eq_abs t).symm.trans_le (spectrum.norm_le_norm_of_mem ht)).trans (le_max_left _ _)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hs0.le _)
    (div_nonneg ht0 (add_nonneg ht0 hs0.le))),
    ← mul_div_assoc, add_comm t s, ← Real.rpowIntegrand₀₁_eq_pow_div hp hs0.le ht0]
  exact Real.rpowIntegrand₀₁_monotoneOn hp hs0.le ht0 hR htR

private lemma integrableOn_cfc_rpow_resolvent {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : 0 ≤ A) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    IntegrableOn (fun s : ℝ => s ^ (p - 1) • cfc (fun t : ℝ => t / (t + s)) A) (Set.Ioi 0) := by
  have hAh : A.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp hA).isHermitian
  have hR : 0 ≤ max ‖A‖ 1 := by positivity
  have hint := integrableOn_cfc (A := Matrix n n 𝕜) (p := IsSelfAdjoint) measurableSet_Ioi
    (fun s t => s ^ (p - 1) * (t / (t + s))) (fun s => Real.rpowIntegrand₀₁ p s (max ‖A‖ 1))
    A (continuousOn_rpow_resolvent hA) (bound_rpow_resolvent_ae hA hp)
    (Real.integrableOn_rpowIntegrand₀₁_Ioi hp hR).hasFiniteIntegral hAh.isSelfAdjoint
  refine hint.congr_fun (fun s _ => ?_) measurableSet_Ioi
  dsimp only
  rw [cfc_const_mul (s ^ (p - 1)) _ A (continuousOn_spectrum_matrix A _)]

/-- Matrix Bochner integral representation via `cfc_setIntegral` for `t ^ p` (`p ∈ (0, 1)`):
`cfc (fun t => t ^ p) A = (sin (π p) / π) • ∫₀^∞ s ^ (p - 1) • cfc (fun t => t / (t + s)) A ds`. -/
theorem cfc_rpow_eq_setIntegral {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {A : Matrix n n 𝕜} (hA : 0 ≤ A) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    cfc (fun t : ℝ => t ^ p) A =
      (Real.sin (Real.pi * p) / Real.pi) •
        ∫ s in Set.Ioi (0 : ℝ), s ^ (p - 1) • cfc (fun t : ℝ => t / (t + s)) A := by
  have hAh : A.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp hA).isHermitian
  have hR : 0 ≤ max ‖A‖ 1 := by positivity
  have hint := cfc_setIntegral (A := Matrix n n 𝕜) (p := IsSelfAdjoint) measurableSet_Ioi
    (fun s t => s ^ (p - 1) * (t / (t + s))) (fun s => Real.rpowIntegrand₀₁ p s (max ‖A‖ 1))
    A (continuousOn_rpow_resolvent hA) (bound_rpow_resolvent_ae hA hp)
    (Real.integrableOn_rpowIntegrand₀₁_Ioi hp hR).hasFiniteIntegral hAh.isSelfAdjoint
  have hcongr : cfc (fun t : ℝ => t ^ p) A =
      cfc (fun t : ℝ => (Real.sin (Real.pi * p) / Real.pi) *
        ∫ s in Set.Ioi (0 : ℝ), s ^ (p - 1) * (t / (t + s))) A :=
    cfc_congr fun t ht => rpow_eq_const_mul_setIntegral_div_add hp (spectrum_nonneg_of_nonneg hA ht)
  rw [hcongr, cfc_const_mul (Real.sin (Real.pi * p) / Real.pi) _ A
    (continuousOn_spectrum_matrix A _), hint]
  congr 1
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  rw [cfc_const_mul (s ^ (p - 1)) _ A (continuousOn_spectrum_matrix A _)]

private lemma integrableOn_inv_sub_inv {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s : ℝ => (1 + s)⁻¹ - (t + s)⁻¹) (Set.Ioi 0) := by
  let c : ℝ := min 1 t
  have hc : 0 < c := lt_min one_pos ht
  refine (integrableOn_one_add_sq_inv.const_mul (|t - 1| * c⁻¹)).mono' ?_ ?_
  · refine AEStronglyMeasurable.sub ?_ ?_
    · exact (ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id)
        fun s hs => by change 1 + s ≠ 0; linarith [hs.out]).aestronglyMeasurable
          measurableSet_Ioi
    · exact (ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id)
        fun s hs => by change t + s ≠ 0; linarith [hs.out]).aestronglyMeasurable
          measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := hs.out
    have h1s : 0 < 1 + s := by linarith
    have hts : 0 < t + s := by linarith
    have hmin : c * (1 + s) ≤ t + s := by
      calc c * (1 + s) = c + c * s := by ring
        _ ≤ t + 1 * s := add_le_add (min_le_right 1 t)
          (mul_le_mul_of_nonneg_right (min_le_left 1 t) hs0.le)
        _ = t + s := by ring
    have heq : (1 + s)⁻¹ - (t + s)⁻¹ = (t - 1) / ((1 + s) * (t + s)) := by field_simp; ring
    rw [Real.norm_eq_abs, heq, abs_div, abs_of_pos (mul_pos h1s hts),
      show (1 + s) ^ (-2 : ℝ) = ((1 + s) * (1 + s))⁻¹ by
        rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg h1s.le, Real.rpow_natCast, sq]]
    calc |t - 1| / ((1 + s) * (t + s))
        ≤ |t - 1| / ((1 + s) * (c * (1 + s))) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos h1s (mul_pos hc h1s))
            (mul_le_mul_of_nonneg_left hmin h1s.le)
      _ = |t - 1| * c⁻¹ * ((1 + s) * (1 + s))⁻¹ := by field_simp

private lemma tendsto_log_one_add_div {t : ℝ} :
    Tendsto (fun s : ℝ => Real.log ((1 + s) / (t + s))) atTop (nhds 0) := by
  have hdiv : Tendsto (fun s : ℝ => (1 + s) / (t + s)) atTop (nhds 1) := by
    have hrew : ∀ᶠ s : ℝ in atTop, (1 + s) / (t + s) = (s⁻¹ + 1) / (t * s⁻¹ + 1) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      have hs0 : s ≠ 0 := hs.ne'
      field_simp
    rw [tendsto_congr' hrew]
    have h1 : Tendsto (fun s : ℝ => s⁻¹ + 1) atTop (nhds (0 + 1)) :=
      tendsto_inv_atTop_zero.add_const 1
    have h2 : Tendsto (fun s : ℝ => t * s⁻¹ + 1) atTop (nhds (t * 0 + 1)) :=
      (tendsto_inv_atTop_zero.const_mul t).add_const 1
    simpa only [Pi.div_def, zero_add, mul_zero, div_one] using h1.div h2 (by norm_num)
  simpa only [Function.comp_def, Real.log_one] using
    (Real.continuousAt_log one_ne_zero).tendsto.comp hdiv

/-- Scalar integral representation `Real.log t = ∫₀^∞ ((1 + s)⁻¹ - (t + s)⁻¹) ds` for `0 < t`. -/
theorem log_eq_setIntegral_inv_sub {t : ℝ} (ht : 0 < t) :
    Real.log t = ∫ s in Set.Ioi (0 : ℝ), ((1 + s)⁻¹ - (t + s)⁻¹) := by
  let F : ℝ → ℝ := fun s => Real.log ((1 + s) / (t + s))
  have hderiv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt F ((1 + s)⁻¹ - (t + s)⁻¹) s := by
    intro s hs
    have h1 : 0 < 1 + s := by linarith [hs.out]
    have ht' : 0 < t + s := by linarith [hs.out]
    have hdiv : HasDerivAt (fun x : ℝ => (1 + x) / (t + x))
        ((1 * (t + s) - (1 + s) * 1) / (t + s) ^ 2) s :=
      ((hasDerivAt_id' s).const_add 1).div ((hasDerivAt_id' s).const_add t) ht'.ne'
    convert hdiv.log (div_pos h1 ht').ne' using 1
    field_simp
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_inv_sub_inv ht) tendsto_log_one_add_div
  have hF0 : F 0 = -Real.log t := by simp [F, Real.log_inv]
  linarith

private lemma continuousOn_log_resolvent {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {A : Matrix n n 𝕜} (hA : A.PosDef) :
    ContinuousOn (fun q : ℝ × ℝ => (1 + q.1)⁻¹ - (q.2 + q.1)⁻¹) (Set.Ioi 0 ×ˢ spectrum ℝ A) := by
  refine ContinuousOn.sub ?_ ?_
  · refine ContinuousOn.inv₀ (continuousOn_const.add continuousOn_fst) ?_
    rintro ⟨s, t⟩ ⟨hs, _⟩
    change 1 + s ≠ 0
    exact (add_pos one_pos hs.out).ne'
  · refine ContinuousOn.inv₀ (continuousOn_snd.add continuousOn_fst) ?_
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    change t + s ≠ 0
    exact (add_pos (spectrum_pos_of_posDef hA ht) hs.out).ne'

private lemma bound_log_resolvent_ae {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    [Nonempty n] {A : Matrix n n 𝕜} (hA : A.PosDef) :
    let c : ℝ := min 1 (Finset.univ.inf' Finset.univ_nonempty hA.isHermitian.eigenvalues)
    ∀ᵐ (s : ℝ) ∂volume.restrict (Set.Ioi 0),
      ∀ t ∈ spectrum ℝ A, ‖(1 + s)⁻¹ - (t + s)⁻¹‖ ≤ (max ‖A‖ 1 + 1) * c⁻¹ * (1 + s) ^ (-2 : ℝ) := by
  have hAh : A.IsHermitian := hA.isHermitian
  let c : ℝ := min 1 (Finset.univ.inf' Finset.univ_nonempty hAh.eigenvalues)
  have hc : 0 < c := lt_min one_pos <|
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => hA.eigenvalues_pos i
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs t ht
  have hs0 : 0 < s := hs.out
  have h1s : 0 < 1 + s := add_pos one_pos hs0
  have hts : 0 < t + s := add_pos (spectrum_pos_of_posDef hA ht) hs0
  have hct : c ≤ t := by
    rw [hAh.spectrum_real_eq_range_eigenvalues] at ht
    rcases ht with ⟨i, rfl⟩
    exact min_le_of_right_le (Finset.inf'_le _ (Finset.mem_univ i))
  have hmin : c * (1 + s) ≤ t + s := by
    calc c * (1 + s) = c + c * s := by ring
      _ ≤ t + 1 * s := add_le_add hct (mul_le_mul_of_nonneg_right (min_le_left 1 _) hs0.le)
      _ = t + s := by ring
  have ht1 : |t - 1| ≤ max ‖A‖ 1 + 1 := by
    have htn : |t| ≤ max ‖A‖ 1 :=
      ((Real.norm_eq_abs t).symm.trans_le (spectrum.norm_le_norm_of_mem ht)).trans (le_max_left _ _)
    exact (abs_sub t 1).trans (add_le_add htn (by norm_num))
  have heq : (1 + s)⁻¹ - (t + s)⁻¹ = (t - 1) / ((1 + s) * (t + s)) := by field_simp; ring
  rw [Real.norm_eq_abs, heq, abs_div, abs_of_pos (mul_pos h1s hts),
    show (1 + s) ^ (-2 : ℝ) = ((1 + s) * (1 + s))⁻¹ by
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg h1s.le, Real.rpow_natCast, sq]]
  calc |t - 1| / ((1 + s) * (t + s))
      ≤ (max ‖A‖ 1 + 1) / ((1 + s) * (c * (1 + s))) :=
        div_le_div₀ (by positivity) ht1 (mul_pos h1s (mul_pos hc h1s))
          (mul_le_mul_of_nonneg_left hmin h1s.le)
    _ = (max ‖A‖ 1 + 1) * c⁻¹ * ((1 + s) * (1 + s))⁻¹ := by field_simp

private lemma cfc_log_integrand_eq {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {A : Matrix n n 𝕜} (hA : A.PosDef) {s : ℝ} (hs : 0 < s) :
    cfc (fun t : ℝ => (1 + s)⁻¹ - (t + s)⁻¹) A =
      (1 + s)⁻¹ • (1 : Matrix n n 𝕜) - (A + s • (1 : Matrix n n 𝕜))⁻¹ := by
  have hAh : A.IsHermitian := hA.isHermitian
  have hcont_inv : ContinuousOn (fun t : ℝ => (t + s)⁻¹) (spectrum ℝ A) :=
    ContinuousOn.inv₀ (continuousOn_id.add continuousOn_const) fun t ht =>
      (add_pos (spectrum_pos_of_posDef hA ht) hs).ne'
  have hinv : cfc (fun t : ℝ => (t + s)⁻¹) A = (A + s • (1 : Matrix n n 𝕜))⁻¹ := by
    have hmul : (A + s • (1 : Matrix n n 𝕜)) * cfc (fun t : ℝ => (t + s)⁻¹) A = 1 := by
      have hAff : A + s • (1 : Matrix n n 𝕜) = cfc (fun t : ℝ => t + s) A := by
        rw [add_comm, show cfc (fun t : ℝ => t + s) A = cfc (fun t : ℝ => s + 1 * t) A from
          cfc_congr fun t _ => by ring, hAh.cfc_affine s 1, one_smul]
      rw [hAff, ← cfc_mul (fun t => t + s) (fun t => (t + s)⁻¹) A
        (continuousOn_spectrum_matrix A _) hcont_inv]
      exact (cfc_congr fun t ht => mul_inv_cancel₀
        (add_pos (spectrum_pos_of_posDef hA ht) hs).ne').trans (cfc_one ℝ A)
    exact (Matrix.inv_eq_right_inv hmul).symm
  rw [cfc_sub (fun _ => (1 + s)⁻¹) (fun t => (t + s)⁻¹) A
    (continuousOn_spectrum_matrix A _) hcont_inv,
    cfc_const (1 + s)⁻¹ A hAh.isSelfAdjoint, Algebra.algebraMap_eq_smul_one, hinv]

private lemma integrableOn_cfc_log_resolvent {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : A.PosDef) :
    IntegrableOn
      (fun s : ℝ => (1 + s)⁻¹ • (1 : Matrix n n 𝕜) - (A + s • (1 : Matrix n n 𝕜))⁻¹)
      (Set.Ioi 0) := by
  by_cases hn : Nonempty n
  · let c : ℝ := min 1 (Finset.univ.inf' Finset.univ_nonempty hA.isHermitian.eigenvalues)
    let bound : ℝ → ℝ := fun s => (max ‖A‖ 1 + 1) * c⁻¹ * (1 + s) ^ (-2 : ℝ)
    have hbound_int : HasFiniteIntegral bound (volume.restrict (Set.Ioi 0)) :=
      (integrableOn_one_add_sq_inv.const_mul ((max ‖A‖ 1 + 1) * c⁻¹)).hasFiniteIntegral
    have hint := integrableOn_cfc (A := Matrix n n 𝕜) (p := IsSelfAdjoint) measurableSet_Ioi
      (fun s t => (1 + s)⁻¹ - (t + s)⁻¹) bound A (continuousOn_log_resolvent hA)
      (bound_log_resolvent_ae hA) hbound_int hA.isHermitian.isSelfAdjoint
    refine hint.congr_fun (fun s hs => ?_) measurableSet_Ioi
    dsimp only
    exact cfc_log_integrand_eq hA hs.out
  · rw [not_nonempty_iff] at hn
    have hzero : (fun s : ℝ =>
        (1 + s)⁻¹ • (1 : Matrix n n 𝕜) - (A + s • (1 : Matrix n n 𝕜))⁻¹) = 0 := by
      ext s i; exact (IsEmpty.false i).elim
    rw [hzero]
    exact integrableOn_zero

/-- Matrix Bochner integral representation via `cfc_setIntegral` for `Real.log` on `A.PosDef`:
`cfc Real.log A = ∫₀^∞ ((1 + s)⁻¹ • 1 - (A + s • 1)⁻¹) ds`. -/
theorem cfc_log_eq_setIntegral {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {A : Matrix n n 𝕜} (hA : A.PosDef) :
    cfc Real.log A = ∫ s in Set.Ioi (0 : ℝ),
      ((1 + s)⁻¹ • (1 : Matrix n n 𝕜) - (A + s • (1 : Matrix n n 𝕜))⁻¹) := by
  by_cases hn : Nonempty n
  · let c : ℝ := min 1 (Finset.univ.inf' Finset.univ_nonempty hA.isHermitian.eigenvalues)
    let bound : ℝ → ℝ := fun s => (max ‖A‖ 1 + 1) * c⁻¹ * (1 + s) ^ (-2 : ℝ)
    have hbound_int : HasFiniteIntegral bound (volume.restrict (Set.Ioi 0)) :=
      (integrableOn_one_add_sq_inv.const_mul ((max ‖A‖ 1 + 1) * c⁻¹)).hasFiniteIntegral
    have hint := cfc_setIntegral (A := Matrix n n 𝕜) (p := IsSelfAdjoint) measurableSet_Ioi
      (fun s t => (1 + s)⁻¹ - (t + s)⁻¹) bound A (continuousOn_log_resolvent hA)
      (bound_log_resolvent_ae hA) hbound_int hA.isHermitian.isSelfAdjoint
    have hcongr : cfc Real.log A =
        cfc (fun t : ℝ => ∫ s in Set.Ioi (0 : ℝ), ((1 + s)⁻¹ - (t + s)⁻¹)) A :=
      cfc_congr fun t ht => log_eq_setIntegral_inv_sub (spectrum_pos_of_posDef hA ht)
    rw [hcongr, hint]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    exact cfc_log_integrand_eq hA hs.out
  · rw [not_nonempty_iff] at hn
    exact Subsingleton.elim _ _

private lemma cfc_sqrt_eq_cfc_rpow_half {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {A : Matrix n n 𝕜} (hA : 0 ≤ A) :
    CFC.sqrt A = cfc (fun t : ℝ => t ^ ((1 : ℝ) / 2)) A := by
  have hAh : A.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp hA).isHermitian
  symm
  refine (CFC.sqrt_unique (b := cfc (fun t : ℝ => t ^ ((1 : ℝ) / 2)) A) ?_ ?_).symm
  · have hmul : cfc (fun t : ℝ => t ^ ((1 : ℝ) / 2)) A *
        cfc (fun t : ℝ => t ^ ((1 : ℝ) / 2)) A =
        cfc (fun t : ℝ => t ^ ((1 : ℝ) / 2) * t ^ ((1 : ℝ) / 2)) A :=
      (cfc_mul (p := IsSelfAdjoint) (fun t : ℝ => t ^ ((1 : ℝ) / 2))
        (fun t : ℝ => t ^ ((1 : ℝ) / 2)) A
        (continuousOn_spectrum_matrix A _) (continuousOn_spectrum_matrix A _)).symm
    have hid : cfc (fun t : ℝ => t ^ ((1 : ℝ) / 2) * t ^ ((1 : ℝ) / 2)) A =
        cfc (id : ℝ → ℝ) A := by
      refine cfc_congr fun t ht => ?_
      rw [← Real.rpow_add' (spectrum_nonneg_of_nonneg hA ht) (by norm_num)]
      norm_num
    rw [hmul, hid, cfc_id ℝ A]
  · exact cfc_nonneg fun t ht => Real.rpow_nonneg (spectrum_nonneg_of_nonneg hA ht) _

end IntegralRepresentations

/-! ### Power, square-root, and logarithm Hansen / Hansen–Pedersen / Löwner–Heinz inequalities -/

section PowerSqrtLogInequalities

variable {m n ι 𝕜 : Type*} [Fintype m] [Fintype n] [Fintype ι]
  [DecidableEq m] [DecidableEq n] [RCLike 𝕜]

private lemma fin2_sqrt_smul_sum_isometry {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    let C : Fin 2 → Matrix n n 𝕜 := ![(Real.sqrt a : ℝ) • 1, (Real.sqrt b : ℝ) • 1]
    ∑ i, (C i)ᴴ * C i = 1 := by
  intro C
  have hsq (x : ℝ) (hx : 0 ≤ x) :
      ((Real.sqrt x : ℝ) • (1 : Matrix n n 𝕜))ᴴ * ((Real.sqrt x : ℝ) • 1) = x • 1 := by
    simp only [conjTranspose_smul, star_trivial, conjTranspose_one, Matrix.mul_smul,
      Matrix.mul_one, smul_smul, Real.mul_self_sqrt hx]
  rw [Fin.sum_univ_two]
  simp only [C, Matrix.cons_val_zero, Matrix.cons_val_one, hsq a ha, hsq b hb, ← add_smul, hab,
    one_smul]

private lemma fin2_sqrt_smul_sum_conj {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (X : Fin 2 → Matrix n n 𝕜) :
    let C : Fin 2 → Matrix n n 𝕜 := ![(Real.sqrt a : ℝ) • 1, (Real.sqrt b : ℝ) • 1]
    ∑ i, (C i)ᴴ * X i * C i = a • X 0 + b • X 1 := by
  intro C
  have hsq (x : ℝ) (hx : 0 ≤ x) (M : Matrix n n 𝕜) :
      ((Real.sqrt x : ℝ) • (1 : Matrix n n 𝕜))ᴴ * M * ((Real.sqrt x : ℝ) • 1) = x • M := by
    simp only [conjTranspose_smul, star_trivial, conjTranspose_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, Real.mul_self_sqrt hx]
  rw [Fin.sum_univ_two]
  simp only [C, Matrix.cons_val_zero, Matrix.cons_val_one, hsq a ha, hsq b hb]

/-- Hansen's inequality for fractional powers `t ^ p` (`p ∈ [0, 1]`): for `0 ≤ T` and any
contraction `Aᴴ * A ≤ 1`, `Aᴴ * cfc (fun t => t ^ p) T * A ≤ cfc (fun t => t ^ p) (Aᴴ * T * A)`. -/
theorem hansen_rpow {T : Matrix m m 𝕜} (hT : 0 ≤ T) {A : Matrix m n 𝕜} (hA : Aᴴ * A ≤ 1)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    Aᴴ * cfc (fun t : ℝ => t ^ p) T * A ≤ cfc (fun t : ℝ => t ^ p) (Aᴴ * T * A) := by
  have hATA : 0 ≤ Aᴴ * T * A := Matrix.nonneg_iff_posSemidef.mpr
    ((Matrix.nonneg_iff_posSemidef.mp hT).conjTranspose_mul_mul_same A)
  rcases hp.1.eq_or_lt with rfl | hp0
  · have hc0 : (fun t : ℝ => t ^ (0 : ℝ)) = 1 := funext fun _ => Real.rpow_zero _
    rw [hc0, cfc_one ℝ T, cfc_one ℝ (Aᴴ * T * A), Matrix.mul_one]
    exact hA
  · rcases hp.2.eq_or_lt with rfl | hp1
    · have hc1 : (fun t : ℝ => t ^ (1 : ℝ)) = id := funext fun _ => Real.rpow_one _
      rw [hc1, cfc_id ℝ T, cfc_id ℝ (Aᴴ * T * A)]
    · have hp' : p ∈ Set.Ioo 0 1 := ⟨hp0, hp1⟩
      rw [cfc_rpow_eq_setIntegral hT hp', cfc_rpow_eq_setIntegral hATA hp',
        Matrix.mul_smul, Matrix.smul_mul,
        conjTranspose_mul_setIntegral_mul A (integrableOn_cfc_rpow_resolvent hT hp')]
      have hcoef : 0 ≤ Real.sin (Real.pi * p) / Real.pi := div_nonneg
        (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hp0.le)
          (mul_le_of_le_one_right Real.pi_pos.le hp1.le))
        Real.pi_pos.le
      refine smul_matrix_le_smul_matrix ?_ hcoef
      refine setIntegral_mono_on_matrix measurableSet_Ioi
        (integrableOn_conjTranspose_mul_mul A (integrableOn_cfc_rpow_resolvent hT hp'))
        (integrableOn_cfc_rpow_resolvent hATA hp') fun s hs => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul]
      exact smul_matrix_le_smul_matrix (hansen_div_add hT hA hs.out)
        (Real.rpow_nonneg hs.out.le _)

/-- Hansen's inequality for `Real.log` on positive definite matrices and isometric `V`
(`Vᴴ * V = 1`): `Vᴴ * cfc Real.log T * V ≤ cfc Real.log (Vᴴ * T * V)`. -/
theorem hansen_log {T : Matrix m m 𝕜} (hT : T.PosDef) {V : Matrix m n 𝕜} (hV : Vᴴ * V = 1) :
    Vᴴ * cfc Real.log T * V ≤ cfc Real.log (Vᴴ * T * V) := by
  have hT0 : 0 ≤ T := Matrix.nonneg_iff_posSemidef.mpr hT.posSemidef
  have hVTV : (Vᴴ * T * V).PosDef := posDef_conjTranspose_mul_mul_of_isometry hT hV
  rw [cfc_log_eq_setIntegral hT, cfc_log_eq_setIntegral hVTV,
    conjTranspose_mul_setIntegral_mul V (integrableOn_cfc_log_resolvent hT)]
  refine setIntegral_mono_on_matrix measurableSet_Ioi
    (integrableOn_conjTranspose_mul_mul V (integrableOn_cfc_log_resolvent hT))
    (integrableOn_cfc_log_resolvent hVTV) fun s hs => ?_
  have hs0 : 0 < s := hs.out
  have hdiv := hansen_div_add hT0 hV.le hs0
  have hVTV0 : 0 ≤ Vᴴ * T * V := Matrix.nonneg_iff_posSemidef.mpr hVTV.posSemidef
  rw [cfc_div_add_eq hT0 hs0, cfc_div_add_eq hVTV0 hs0, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, hV] at hdiv
  have hinv_le : (Vᴴ * T * V + s • (1 : Matrix n n 𝕜))⁻¹ ≤
      Vᴴ * (T + s • (1 : Matrix m m 𝕜))⁻¹ * V := by
    have hsmul : s • (Vᴴ * T * V + s • (1 : Matrix n n 𝕜))⁻¹ ≤
        s • (Vᴴ * (T + s • (1 : Matrix m m 𝕜))⁻¹ * V) := by
      have h1 := sub_le_sub_left hdiv 1
      simpa only [sub_sub_cancel] using h1
    simpa only [smul_smul, inv_mul_cancel₀ hs0.ne', one_smul] using
      smul_matrix_le_smul_matrix hsmul (inv_nonneg.mpr hs0.le)
  have hconj1 : Vᴴ * ((1 + s)⁻¹ • (1 : Matrix m m 𝕜) - (T + s • 1)⁻¹) * V =
      (1 + s)⁻¹ • (1 : Matrix n n 𝕜) - Vᴴ * (T + s • 1)⁻¹ * V := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hV]
  rw [hconj1]
  exact sub_le_sub_left hinv_le _

/-- Hansen–Pedersen operator Jensen inequality for fractional powers `t ^ p` (`p ∈ [0, 1]`). -/
theorem operatorJensen_rpow (T : ι → Matrix m m 𝕜) (A : ι → Matrix m n 𝕜) (hT : ∀ i, 0 ≤ T i)
    (hA : ∑ i, (A i)ᴴ * A i ≤ 1) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    ∑ i, (A i)ᴴ * cfc (fun t : ℝ => t ^ p) (T i) * A i ≤
      cfc (fun t : ℝ => t ^ p) (∑ i, (A i)ᴴ * T i * A i) := by
  classical
  let Tbig : Matrix (m × ι) (m × ι) 𝕜 := blockDiagonal T
  let V : Matrix (m × ι) n 𝕜 := Matrix.of fun q c => A q.2 q.1 c
  have hTbig : 0 ≤ Tbig := Matrix.nonneg_iff_posSemidef.mpr <|
    posSemidef_blockDiagonal_rclike T fun i => Matrix.nonneg_iff_posSemidef.mp (hT i)
  have hTh : ∀ i, (T i).IsHermitian := fun i => (Matrix.nonneg_iff_posSemidef.mp (hT i)).isHermitian
  obtain ⟨hVV, hVblock⟩ := stackedIsometry_mul_blockDiagonal A T
  obtain ⟨_, hVc⟩ := stackedIsometry_mul_blockDiagonal A (fun i => cfc (fun t : ℝ => t ^ p) (T i))
  have hle := hansen_rpow hTbig (hVV.le.trans hA) hp
  rwa [cfc_blockDiagonal_rclike (fun t : ℝ => t ^ p) T hTh, hVc, hVblock] at hle

/-- Hansen–Pedersen operator Jensen inequality for `Real.log` on positive definite matrices and
isometric weights `∑ i, (A i)ᴴ * A i = 1`. -/
theorem operatorJensen_log (T : ι → Matrix m m 𝕜) (A : ι → Matrix m n 𝕜)
    (hT : ∀ i, (T i).PosDef) (hA : ∑ i, (A i)ᴴ * A i = 1) :
    ∑ i, (A i)ᴴ * cfc Real.log (T i) * A i ≤ cfc Real.log (∑ i, (A i)ᴴ * T i * A i) := by
  classical
  let Tbig : Matrix (m × ι) (m × ι) 𝕜 := blockDiagonal T
  let V : Matrix (m × ι) n 𝕜 := Matrix.of fun q c => A q.2 q.1 c
  have hTbig : Tbig.PosDef := posDef_blockDiagonal_rclike T hT
  have hTh : ∀ i, (T i).IsHermitian := fun i => (hT i).isHermitian
  obtain ⟨hVV, hVblock⟩ := stackedIsometry_mul_blockDiagonal A T
  obtain ⟨_, hVc⟩ := stackedIsometry_mul_blockDiagonal A (fun i => cfc Real.log (T i))
  have hle := hansen_log hTbig (hVV.trans hA)
  rwa [cfc_blockDiagonal_rclike Real.log T hTh, hVc, hVblock] at hle

/-- Operator concavity of `t ↦ t ^ p` (`p ∈ [0, 1]`) on positive semidefinite matrices. -/
theorem concaveOn_cfc_rpow {A B : Matrix n n 𝕜} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    a • cfc (fun t : ℝ => t ^ p) A + b • cfc (fun t : ℝ => t ^ p) B ≤
      cfc (fun t : ℝ => t ^ p) (a • A + b • B) := by
  let T : Fin 2 → Matrix n n 𝕜 := ![A, B]
  let C : Fin 2 → Matrix n n 𝕜 := ![(Real.sqrt a : ℝ) • 1, (Real.sqrt b : ℝ) • 1]
  have hle := operatorJensen_rpow T C (fun i => by fin_cases i <;> assumption)
    (fin2_sqrt_smul_sum_isometry ha hb hab).le hp
  rwa [fin2_sqrt_smul_sum_conj ha hb (fun i => cfc (fun t : ℝ => t ^ p) (T i)),
    fin2_sqrt_smul_sum_conj ha hb T] at hle

/-- Operator concavity of `Real.log` on positive definite matrices. -/
theorem concaveOn_cfc_log {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • cfc Real.log A + b • cfc Real.log B ≤ cfc Real.log (a • A + b • B) := by
  let T : Fin 2 → Matrix n n 𝕜 := ![A, B]
  let C : Fin 2 → Matrix n n 𝕜 := ![(Real.sqrt a : ℝ) • 1, (Real.sqrt b : ℝ) • 1]
  have hle := operatorJensen_log T C (fun i => by fin_cases i <;> assumption)
    (fin2_sqrt_smul_sum_isometry ha hb hab)
  rwa [fin2_sqrt_smul_sum_conj ha hb (fun i => cfc Real.log (T i)),
    fin2_sqrt_smul_sum_conj ha hb T] at hle

/-- The Löwner–Heinz inequality for fractional powers `t ^ p` (`p ∈ [0, 1]`):
`0 ≤ A ≤ B` implies `cfc (fun t => t ^ p) A ≤ cfc (fun t => t ^ p) B`. -/
theorem loewnerHeinz_rpow {A B : Matrix n n 𝕜} (hA : 0 ≤ A) (hAB : A ≤ B)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    cfc (fun t : ℝ => t ^ p) A ≤ cfc (fun t : ℝ => t ^ p) B := by
  have hB : 0 ≤ B := hA.trans hAB
  rcases hp.1.eq_or_lt with rfl | hp0
  · have hc0 : (fun t : ℝ => t ^ (0 : ℝ)) = 1 := funext fun _ => Real.rpow_zero _
    rw [hc0, cfc_one ℝ A, cfc_one ℝ B]
  · rcases hp.2.eq_or_lt with rfl | hp1
    · have hc1 : (fun t : ℝ => t ^ (1 : ℝ)) = id := funext fun _ => Real.rpow_one _
      rwa [hc1, cfc_id ℝ A, cfc_id ℝ B]
    · have hp' : p ∈ Set.Ioo 0 1 := ⟨hp0, hp1⟩
      rw [cfc_rpow_eq_setIntegral hA hp', cfc_rpow_eq_setIntegral hB hp']
      have hcoef : 0 ≤ Real.sin (Real.pi * p) / Real.pi := div_nonneg
        (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hp0.le)
          (mul_le_of_le_one_right Real.pi_pos.le hp1.le))
        Real.pi_pos.le
      refine smul_matrix_le_smul_matrix ?_ hcoef
      refine setIntegral_mono_on_matrix measurableSet_Ioi (integrableOn_cfc_rpow_resolvent hA hp')
        (integrableOn_cfc_rpow_resolvent hB hp') fun s hs => ?_
      exact smul_matrix_le_smul_matrix (cfc_div_add_le hA hAB hs.out)
        (Real.rpow_nonneg hs.out.le _)

/-- Operator monotonicity of `Real.log` on positive definite matrices:
`0 ≺ A ≤ B` implies `cfc Real.log A ≤ cfc Real.log B`. -/
theorem loewnerHeinz_log {A B : Matrix n n 𝕜} (hA : A.PosDef) (hAB : A ≤ B) :
    cfc Real.log A ≤ cfc Real.log B := by
  have hB : B.PosDef := posDef_of_le hA hAB
  rw [cfc_log_eq_setIntegral hA, cfc_log_eq_setIntegral hB]
  refine setIntegral_mono_on_matrix measurableSet_Ioi (integrableOn_cfc_log_resolvent hA)
    (integrableOn_cfc_log_resolvent hB) fun s hs => ?_
  exact sub_le_sub_left (add_smul_one_inv_le_add_smul_one_inv
    (Matrix.nonneg_iff_posSemidef.mpr hA.posSemidef) hAB hs.out) _

end PowerSqrtLogInequalities

section SqrtInequalities

variable {m n ι 𝕜 : Type*} [Fintype m] [Fintype n] [Fintype ι] [RCLike 𝕜]

open scoped Classical in
/-- Hansen's inequality for `CFC.sqrt`: for `0 ≤ T` and any contraction `Aᴴ * A ≤ 1`,
`Aᴴ * CFC.sqrt T * A ≤ CFC.sqrt (Aᴴ * T * A)`. -/
theorem hansen_sqrt [DecidableEq n] {T : Matrix m m 𝕜} (hT : 0 ≤ T) {A : Matrix m n 𝕜}
    (hA : Aᴴ * A ≤ 1) : Aᴴ * CFC.sqrt T * A ≤ CFC.sqrt (Aᴴ * T * A) := by
  classical
  have hATA : 0 ≤ Aᴴ * T * A := Matrix.nonneg_iff_posSemidef.mpr
    ((Matrix.nonneg_iff_posSemidef.mp hT).conjTranspose_mul_mul_same A)
  rw [cfc_sqrt_eq_cfc_rpow_half hT, cfc_sqrt_eq_cfc_rpow_half hATA]
  exact hansen_rpow hT hA ⟨by norm_num, by norm_num⟩

open scoped Classical in
/-- Hansen–Pedersen operator Jensen inequality for `CFC.sqrt`. -/
theorem operatorJensen_sqrt [DecidableEq n] (T : ι → Matrix m m 𝕜) (A : ι → Matrix m n 𝕜)
    (hT : ∀ i, 0 ≤ T i) (hA : ∑ i, (A i)ᴴ * A i ≤ 1) :
    ∑ i, (A i)ᴴ * CFC.sqrt (T i) * A i ≤ CFC.sqrt (∑ i, (A i)ᴴ * T i * A i) := by
  classical
  have hsum : 0 ≤ ∑ i, (A i)ᴴ * T i * A i :=
    Finset.sum_nonneg fun i _ => Matrix.nonneg_iff_posSemidef.mpr
      ((Matrix.nonneg_iff_posSemidef.mp (hT i)).conjTranspose_mul_mul_same (A i))
  have hterm : ∀ i, cfc (fun t : ℝ => t ^ ((1 : ℝ) / 2)) (T i) = CFC.sqrt (T i) := fun i =>
    (cfc_sqrt_eq_cfc_rpow_half (hT i)).symm
  rw [cfc_sqrt_eq_cfc_rpow_half hsum]
  simpa only [← hterm] using operatorJensen_rpow T A hT hA ⟨by norm_num, by norm_num⟩

open scoped Classical in
/-- Operator concavity of `CFC.sqrt` on positive semidefinite matrices. -/
theorem concaveOn_sqrt {A B : Matrix n n 𝕜} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • CFC.sqrt A + b • CFC.sqrt B ≤ CFC.sqrt (a • A + b • B) := by
  classical
  have hsum : 0 ≤ a • A + b • B := add_nonneg (smul_matrix_nonneg hA ha) (smul_matrix_nonneg hB hb)
  rw [cfc_sqrt_eq_cfc_rpow_half hA, cfc_sqrt_eq_cfc_rpow_half hB, cfc_sqrt_eq_cfc_rpow_half hsum]
  exact concaveOn_cfc_rpow hA hB ha hb hab ⟨by norm_num, by norm_num⟩

open scoped Classical in
/-- The Löwner–Heinz inequality for `CFC.sqrt`: `0 ≤ A ≤ B` implies `CFC.sqrt A ≤ CFC.sqrt B`. -/
theorem loewnerHeinz_sqrt {A B : Matrix n n 𝕜} (hA : 0 ≤ A) (hAB : A ≤ B) :
    CFC.sqrt A ≤ CFC.sqrt B := by
  classical
  rw [cfc_sqrt_eq_cfc_rpow_half hA, cfc_sqrt_eq_cfc_rpow_half (hA.trans hAB)]
  exact loewnerHeinz_rpow hA hAB ⟨by norm_num, by norm_num⟩

end SqrtInequalities

/-! ### Boundary and strictness counterexamples -/

section BoundaryCounterexamples

/-- Counterexample showing `p = 2` fails Löwner monotonicity even for `2 × 2` positive
semidefinite real matrices (`A = !![1, 1; 1, 1] ≤ !![2, 1; 1, 1] = B`, yet `¬ (A^2 ≤ B^2)`). -/
private example :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, 0 ≤ A ∧ A ≤ B ∧
      ¬ (cfc (fun t : ℝ => t ^ (2 : ℝ)) A ≤ cfc (fun t : ℝ => t ^ (2 : ℝ)) B) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 1]
  refine ⟨A, B, ?_, ?_, ?_⟩
  · rw [Matrix.nonneg_iff_posSemidef]
    refine PosSemidef.of_dotProduct_mulVec_nonneg (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
      fun v => ?_
    simp only [A, dotProduct, Fin.sum_univ_two, mulVec, star_trivial, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (v 0 + v 1)]
  · rw [Matrix.le_iff]
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [A, B]) fun v => ?_
    simp only [A, B, Matrix.sub_apply, dotProduct, Fin.sum_univ_two, mulVec, star_trivial,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (v 0)]
  · have hAh : A.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    have hBh : B.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    have hfun : (fun t : ℝ => t ^ (2 : ℝ)) = fun t => id t ^ 2 := funext fun t => Real.rpow_two t
    have hcA : cfc (fun t : ℝ => t ^ (2 : ℝ)) A = A * A := by
      rw [hfun, cfc_pow id 2 A continuousOn_id hAh.isSelfAdjoint, cfc_id ℝ A, pow_two]
    have hcB : cfc (fun t : ℝ => t ^ (2 : ℝ)) B = B * B := by
      rw [hfun, cfc_pow id 2 B continuousOn_id hBh.isSelfAdjoint, cfc_id ℝ B, pow_two]
    rw [hcA, hcB, Matrix.le_iff]
    intro hpos
    have hv := hpos.dotProduct_mulVec_nonneg ![1, -4]
    simp only [A, B, dotProduct, Fin.sum_univ_two, mulVec, star_trivial, Matrix.sub_apply,
      Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one] at hv
    norm_num at hv

/-- Strict contraction witness for `hansen_sqrt` where `Aᴴ * A ≤ 1` with `Aᴴ * A ≠ 1`. -/
private example :
    ∃ (T : Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix (Fin 2) (Fin 1) ℝ),
      0 ≤ T ∧ Aᴴ * A ≤ 1 ∧ Aᴴ * A ≠ 1 ∧ Aᴴ * CFC.sqrt T * A ≤ CFC.sqrt (Aᴴ * T * A) := by
  let T : Matrix (Fin 2) (Fin 2) ℝ := !![4, 0; 0, 1]
  let A : Matrix (Fin 2) (Fin 1) ℝ := !![(1 / 2 : ℝ); 0]
  have hT : 0 ≤ T := by
    rw [Matrix.nonneg_iff_posSemidef]
    refine PosSemidef.of_dotProduct_mulVec_nonneg (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
      fun v => ?_
    simp only [T, dotProduct, Fin.sum_univ_two, mulVec, star_trivial, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hA : Aᴴ * A ≤ 1 := by
    rw [Matrix.le_iff]
    refine PosSemidef.of_dotProduct_mulVec_nonneg (by ext i j; fin_cases i; fin_cases j; rfl)
      fun v => ?_
    simp only [A, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two, mulVec, star_trivial,
      Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, ite_true]
    nlinarith [sq_nonneg (v 0)]
  have hAne : Aᴴ * A ≠ 1 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [A, Matrix.mul_apply, Fin.sum_univ_two] at h00
    norm_num at h00
  exact ⟨T, A, hT, hA, hAne, hansen_sqrt hT hA⟩

/-- Witness showing `hansen_log` fails for a strict contraction `Aᴴ * A ≤ 1` (`Aᴴ * A ≠ 1`):
for `T = !![2]` (`T.PosDef`) and `A = !![1 / 2]`, `Aᴴ * log T * A > 0 > log (Aᴴ * T * A)`. -/
private example :
    ∃ (T A : Matrix (Fin 1) (Fin 1) ℝ), T.PosDef ∧ Aᴴ * A ≤ 1 ∧
      ¬ (Aᴴ * cfc Real.log T * A ≤ cfc Real.log (Aᴴ * T * A)) := by
  let T : Matrix (Fin 1) (Fin 1) ℝ := !![2]
  let A : Matrix (Fin 1) (Fin 1) ℝ := !![(1 / 2 : ℝ)]
  have hT : T.PosDef := by
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i; fin_cases j; rfl, fun v hv => ?_⟩
    have hv0 : v 0 ≠ 0 := fun h => hv (funext fun i => by fin_cases i; exact h)
    simp only [T, dotProduct, Fin.sum_univ_one, mulVec, star_trivial, Matrix.of_apply,
      Matrix.cons_val_zero]
    nlinarith [sq_pos_iff.mpr hv0]
  have hA : Aᴴ * A ≤ 1 := by
    rw [Matrix.le_iff]
    refine PosSemidef.of_dotProduct_mulVec_nonneg (by ext i j; fin_cases i; fin_cases j; rfl)
      fun v => ?_
    simp only [A, dotProduct, Fin.sum_univ_one, mulVec, star_trivial, Matrix.sub_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.of_apply,
      Matrix.cons_val_zero, ite_true]
    nlinarith [sq_nonneg (v 0)]
  refine ⟨T, A, hT, hA, ?_⟩
  have hT_eq : T = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [T]
  have hATA_eq : Aᴴ * T * A = ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    ext i j; fin_cases i; fin_cases j
    simp [T, A, Matrix.mul_apply]
  have hlogT : cfc Real.log T = Real.log 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hT_eq, ← Algebra.algebraMap_eq_smul_one, cfc_algebraMap, Algebra.algebraMap_eq_smul_one]
  have hlogATA : cfc Real.log (Aᴴ * T * A) =
      Real.log (1 / 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hATA_eq, ← Algebra.algebraMap_eq_smul_one, cfc_algebraMap, Algebra.algebraMap_eq_smul_one]
  rw [hlogT, hlogATA, Matrix.le_iff]
  intro hpos
  have hv := hpos.dotProduct_mulVec_nonneg ![1]
  simp only [A, dotProduct, Fin.sum_univ_one, mulVec, star_trivial, Matrix.sub_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.of_apply, Matrix.cons_val_zero, smul_eq_mul, ↓reduceIte, mul_one] at hv
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hloghalf : Real.log (1 / 2) < 0 := Real.log_neg (by norm_num) (by norm_num)
  norm_num at hv
  linarith

end BoundaryCounterexamples

end Cslib.ForMathlib.Matrix
