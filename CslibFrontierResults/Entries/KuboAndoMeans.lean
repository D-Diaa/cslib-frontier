/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.LinearAlgebra.Matrix.KuboAndoMeans

/-!
# Collected results: Kubo–Ando operator means on positive definite matrices
-/

register_result "kubo-ando-parallel-sum" where
  title := "Parallel addition of matrices: Schur identity, block characterization, and inequalities"
  topic := "matrix analysis"
  sources := [
    { paper := KuboAndo1980,
      theorem := "Parallel addition (Eq. (2.4)), properties (I)/(II), Theorem 3.5 concavity",
      locator := "§2 (pp. 206–207, Eq. (2.1), (2.4)–(2.5), (II)/(II)₀, PDF pp. 3–4); \
        §3 Theorem 3.5 (p. 211, (I')–(II'), PDF p. 8)" }
  ]
  theorems := [
    Cslib.ForMathlib.Matrix.parallelSum_eq_sub,
    Cslib.ForMathlib.Matrix.le_parallelSum_iff,
    Cslib.ForMathlib.Matrix.parallelSum_mono,
    Cslib.ForMathlib.Matrix.parallelSum_conj_le,
    Cslib.ForMathlib.Matrix.parallelSum_conj_eq,
    Cslib.ForMathlib.Matrix.parallelSum_superadd,
    Cslib.ForMathlib.Matrix.parallelSum_concave
  ]
  corollaries := [
    Cslib.ForMathlib.Matrix.parallelSum_posDef,
    Cslib.ForMathlib.Matrix.parallelSum_comm,
    Cslib.ForMathlib.Matrix.parallelSum_assoc,
    Cslib.ForMathlib.Matrix.parallelSum_smul,
    Cslib.ForMathlib.Matrix.parallelSum_self,
    Cslib.ForMathlib.Matrix.parallelSum_conj_le_add_smul_one
  ]
  review := .recorded
  reviewNote := "Author checked the local GDZ PDF scan KuboAndo1980.pdf (Math. Ann. 246, 1980, \
    pp. 205–224 / GDZ LOG_0041 PDF pp. 2–21, SHA-256 \
    09f25962a8979d84c0d65bec637901b83cc09b0420667de7850499bb2d943aea) directly against the Lean \
    definitions and theorem statements; awaiting external agent/human review."
  scope := "Finite-dimensional matrix parallel addition parallelSum A B := (A⁻¹ + B⁻¹)⁻¹ on \
    Matrix n n 𝕜 over any [RCLike 𝕜] under the Loewner partial order (MatrixOrder). Establishes \
    positive definiteness, the Anderson–Duffin identity A - A * (A + B)⁻¹ * A, commutativity, \
    associativity, positive scaling (for all real α), idempotence parallelSum A A = (1/2) • A, the \
    2 × 2 block variational characterization Z ≤ parallelSum A B ↔ fromBlocks Z Z Z Z ≤ \
    fromBlocks A 0 0 B, Loewner monotonicity (I), joint superadditivity and concavity (I'), and \
    the transformer identity/inequality ((II)₀/(II')) for rectangular maps satisfying (Cᴴ * A * C) \
    posDef (plus ε • 1 positive-semidefinite regularization for arbitrary singular C)."

register_result "kubo-ando-geometric-mean" where
  title := "Kubo–Ando operator geometric mean, block Schur maximality, and HM–GM–AM inequalities"
  topic := "matrix analysis"
  sources := [
    { paper := KuboAndo1980,
      theorem := "Geometric mean (Eq. (2.6)), Theorem 3.3, Theorem 3.5, Corollary 4.3, \
        Theorem 4.5, Theorem 4.8",
      locator := "§2 (pp. 206–207, Eq. (2.1), (2.5)–(2.6), ! ≤ # ≤ ∇, PDF pp. 3–4); \
        §3 Theorems 3.3 & 3.5 (p. 211, PDF p. 8); \
        §4 (pp. 213–215, Eq. (4.1)–(4.2), Cor. 4.3, Thms 4.5 & 4.8, PDF pp. 10–12)" }
  ]
  theorems := [
    Cslib.ForMathlib.Matrix.geomMean_mul_inv_mul_eq,
    Cslib.ForMathlib.Matrix.eq_geomMean_of_posDef_mul_inv_mul_eq,
    Cslib.ForMathlib.Matrix.isGreatest_fromBlocks_geomMean,
    Cslib.ForMathlib.Matrix.geomMean_comm,
    Cslib.ForMathlib.Matrix.geomMean_inv,
    Cslib.ForMathlib.Matrix.geomMean_mono,
    Cslib.ForMathlib.Matrix.geomMean_conj_le,
    Cslib.ForMathlib.Matrix.geomMean_conj_eq,
    Cslib.ForMathlib.Matrix.geomMean_superadd,
    Cslib.ForMathlib.Matrix.geomMean_concave,
    Cslib.ForMathlib.Matrix.operator_hm_gm_am_ineq,
    Cslib.ForMathlib.Matrix.geomMean_parallelSum_le_parallelSum_geomMean,
    Cslib.ForMathlib.Matrix.geomMeanWeighted_symm,
    Cslib.ForMathlib.Matrix.geomMeanWeighted_inv,
    Cslib.ForMathlib.Matrix.operator_weighted_hm_gm_am_ineq
  ]
  corollaries := [
    Cslib.ForMathlib.Matrix.geomMean_posSemidef,
    Cslib.ForMathlib.Matrix.geomMean_posDef,
    Cslib.ForMathlib.Matrix.geomMean_self,
    Cslib.ForMathlib.Matrix.geomMean_smul_smul,
    Cslib.ForMathlib.Matrix.geomMean_smul,
    Cslib.ForMathlib.Matrix.le_geomMean_add_smul_one_of_posSemidef_fromBlocks,
    Cslib.ForMathlib.Matrix.geomMean_conj_le_add_smul_one,
    Cslib.ForMathlib.Matrix.geomMeanWeighted_posDef,
    Cslib.ForMathlib.Matrix.geomMeanWeighted_zero,
    Cslib.ForMathlib.Matrix.geomMeanWeighted_one,
    Cslib.ForMathlib.Matrix.geomMeanWeighted_half,
    Cslib.ForMathlib.Matrix.geomMeanWeighted_self,
    Cslib.ForMathlib.Matrix.geomMeanWeighted_conj_eq
  ]
  review := .recorded
  reviewNote := "Author checked the local GDZ PDF scan KuboAndo1980.pdf (Math. Ann. 246, 1980, \
    pp. 205–224 / GDZ LOG_0041 PDF pp. 2–21, SHA-256 \
    09f25962a8979d84c0d65bec637901b83cc09b0420667de7850499bb2d943aea) directly against the Lean \
    definitions and theorem statements; awaiting external agent/human review."
  scope := "Finite-dimensional operator geometric mean geomMean A B := S * CFC.sqrt (S⁻¹ * B * \
    S⁻¹) * S (S := CFC.sqrt A) and weighted geometric mean geomMeanWeighted t A B := S * \
    CFC.rpow (S⁻¹ * B * S⁻¹) t * S on Matrix n n 𝕜 over [RCLike 𝕜]. Covers positive definiteness \
    (and semidefiniteness for B), the Riccati equation X * A⁻¹ * X = B and positive definite \
    uniqueness, exact 2 × 2 block Schur maximality \
    IsGreatest {X | (fromBlocks A X X B).PosSemidef} (geomMean A B), symmetry A # B = B # A, \
    self-duality (A # B)⁻¹ = A⁻¹ # B⁻¹, idempotence, bilinear positive scaling, Loewner \
    monotonicity (I), transformer identity/inequality ((II)₀/(II')) and ε • 1 singular \
    regularization, joint superadditivity and concavity (I'), the operator \
    HM–GM–AM inequality 2 • (A : B) ≤ A # B ≤ (1/2) • (A + B), the Theorem 4.8 interchange \
    inequality (A : C) # (B : D) ≤ (A # B) : (C # D), and weighted symmetry, self-duality, \
    invertible congruence, and weighted HM–GM–AM inequality for t ∈ [0, 1]. Uses finite-matrix \
    hypotheses A.PosDef (and (Cᴴ * A * C).PosDef for rectangular transformers) rather than \
    arbitrary infinite-dimensional bounded Hilbert-space operators."
