/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Normed.FiniteNet
import CslibFrontier.Foundations.Probability.RandomMatrix.SubGaussianMatrix

open Cslib.ForMathlib.Probability in
open Cslib.ForMathlib.ContinuousLinearMap in
register_result "subgaussian-matrix-bounds" where
  title := "Non-asymptotic sub-Gaussian matrix covariance and singular-value concentration"
  topic := "probability"
  sources := [
    { paper := Vershynin2012,
      theorem := "Lemmas 5.2–5.5, 5.15, 5.24, 5.36, Corollary 5.17, Theorem 5.39, Remark 5.40, \
Corollary 5.50",
      locator := "arXiv:1011.3027v7, Sections 5.2–5.4, pp. 8–31" }
  ]
  theorems := [
    RandomMatrix.subgaussianMatrix_covariance_tail,
    RandomMatrix.subgaussianMatrix_singularValues_tail,
    RandomMatrix.subgaussianMatrix_covariance_nonisotropic_tail,
    RandomMatrix.subgaussianMatrix_covariance_mul_tail,
    RandomMatrix.subgaussianMatrix_covariance_sample_complexity,
    RandomMatrix.subgaussianMatrix_covariance_mul_sample_complexity
  ]
  corollaries := [
    opNorm_le_of_sphere_net,
    opNorm_le_of_quadratic_sphere_net,
    RandomMatrix.exists_euclideanSphereNet,
    RandomMatrix.singularValues_mem_Icc_of_l2_opNorm_transpose_mul_sub_one_le,
    RandomMatrix.l2_opNorm_transpose_mul_sub_one_le_of_singularValues_mem_Icc,
    RandomMatrix.HasSubgaussianPsi2.tail_le,
    RandomMatrix.hasSubgaussianPsi2_of_tail,
    RandomMatrix.HasSubgaussianPsi2.mgf_sq_sub_integral_le,
    RandomMatrix.measureReal_abs_sum_sq_sub_integral_ge_le,
    RandomMatrix.isIsotropicVec_of_iIndepFun_coords,
    RandomMatrix.hasSubgaussianVecPsi2_of_iIndepFun_coords
  ]
  review := .recorded
  scope := "Formalizes Vershynin's epsilon-net operator-norm discretization (Lemmas 5.2-5.4), \
Orlicz psi_2 sub-Gaussian scalar equivalences and squared-sum Bernstein inequality (Defs \
5.7/5.19/5.22, Lemmas 5.5/5.15/5.24, Cor 5.17), approximate-isometry singular-value bounds \
(Lemma 5.36), and non-asymptotic covariance/singular-value concentration for matrices with \
independent psi_2 sub-Gaussian rows (Thm 5.39 eqs. (5.22)-(5.23), Remark 5.40 eqs. \
(5.25)-(5.26), Cor 5.50). Explicit constants C_K = 15 * K ^ 2 and c_K = 1 / (80 * K ^ 4) \
come from a 1/4-net of size at most 9 ^ n; non-isotropic bounds scale by K' = max K 1 and \
sample-complexity results use threshold 576 * (max K 1) ^ 4 * (t / eps) ^ 2 * n for eps in \
(0, 1) and t >= 1; sample-covariance statements require [Nonempty m]."
