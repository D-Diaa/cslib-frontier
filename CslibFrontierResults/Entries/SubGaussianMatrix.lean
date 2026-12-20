/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Normed.FiniteNet
import CslibFrontier.Foundations.LinearAlgebra.Matrix.ApproximateIsometry
import CslibFrontier.Foundations.Probability.SubGaussianPsi2
import CslibFrontier.Foundations.Probability.RandomMatrix.SubGaussianMatrix

open Cslib.ForMathlib.Probability in
open Cslib.ForMathlib.ContinuousLinearMap in
register_result "subgaussian-matrix-bounds" where
  title := "Non-asymptotic sub-Gaussian matrix covariance and singular-value concentration"
  topic := "probability"
  sources := [
    { paper := Vershynin2012,
      theorem := "Lemmas 5.2–5.4 (with ε < 1/2 in Lemma 5.4), Lemma 5.5 ((1)↔(3) and (3)↔(4) \
with zero mean in (3)⇒(4)), centered-square (ψ₂²) special cases of Lemma 5.15 and Corollary 5.17, \
Example 5.21(3), Lemma 5.24, Lemma 5.36, Theorem 5.39, Remark 5.40, Section 5.4.3 / fn. 20, \
Corollary 5.50, and the multiplicative sample-size consequence of Remark 5.51",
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
    Cslib.ForMathlib.NormedSpace.exists_sphereNet,
    opNorm_le_of_sphere_net,
    opNorm_sphere_net_bounds,
    opNorm_le_of_quadratic_sphere_net,
    Cslib.ForMathlib.Matrix.singularValues_mem_Icc_of_l2_opNorm_transpose_mul_sub_one_le,
    Cslib.ForMathlib.Matrix.l2_opNorm_transpose_mul_sub_one_le_of_singularValues_mem_Icc,
    HasSubgaussianPsi2.tail_le,
    hasSubgaussianPsi2_of_tail,
    HasSubgaussianPsi2.hasSubgaussianMGF_of_integral_eq_zero,
    hasSubgaussianPsi2_of_hasSubgaussianMGF,
    HasSubgaussianPsi2.mgf_sq_sub_integral_le,
    measureReal_abs_sum_sq_sub_integral_ge_le,
    isIsotropicVec_of_iIndepFun_coords,
    hasSubgaussianVecPsi2_of_iIndepFun_coords
  ]
  review := .recorded
  scope := "Formalizes Vershynin's sphere epsilon-net existence bound (Lemma 5.2, size \
<= (1 + 2/eps)^n), epsilon-net operator-norm discretization (Lemmas 5.3-5.4, with eps < 1/2 in \
Lemma 5.4), psi_2 sub-Gaussian equivalences (1)<->(3) and (3)<->(4) with zero mean in (3)=>(4) \
mean in (3)=>(4) (Lemma 5.5; moment-growth item (2) equivalence open), centered-square (psi_2^2) \
special cases of Lemma 5.15 and Cor 5.17 for HasSubgaussianPsi2 variables (general centered \
psi_1 sub-exponential variables open), isotropy and sub-Gaussianity of independent-coordinate \
vectors (Defs 5.19/5.22, Ex 5.21(3), Lemma 5.24), approximate-isometry singular-value bounds \
(Lemma 5.36), and non-asymptotic extreme singular-value and second-moment concentration \
(Thm 5.39 eqs. (5.22)-(5.23), Remark 5.40 eqs. (5.25)-(5.26), Sec 5.4.3 / fn. 20, Cor 5.50, \
and the multiplicative sample-size consequence from Remark 5.51). Normalization: \
HasSubgaussianPsi2 encodes Lemma 5.5(3) E[exp((X/K)^2)] <= e rather than Def 5.7's moment-growth \
norm ||X||_{psi_2} (equivalent up to absolute constants); explicit constants 12 * K^2, 10 * K, \
15 * K^2, 1/(80 * K^4), and 576 * (max K 1)^4 are wrt this K-scale and use a 1/4-net of size \
<= 9^n. Per Sec 5.4.3 / fn. 20, sample-size bounds (eps in (0, 1), t >= 1, [Nonempty m]) \
estimate raw second-moment matrices E[X X^T] and specialize to covariance for centered rows."
