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
import CslibFrontier.Foundations.Probability.RandomMatrix.SubGaussianMatrix

open Cslib.ForMathlib.Probability in
open Cslib.ForMathlib.ContinuousLinearMap in
register_result "subgaussian-matrix-bounds" where
  title := "Non-asymptotic sub-Gaussian matrix covariance and singular-value concentration"
  topic := "probability"
  sources := [
    { paper := Vershynin2012,
      theorem := "Lemmas 5.2–5.4 (with ε < 1/2 in Lemma 5.4), Lemma 5.36, Theorem 5.39, \
Remark 5.40, Section 5.4.3 / fn. 20, Corollary 5.50, and the multiplicative sample-size \
consequence of Remark 5.51",
      locator := "arXiv:1011.3027v7, Sections 5.2–5.4, pp. 8–9, 22–25, 31 \
(scalar/vector ψ₂ foundations from Sections 5.2.3–5.2.5, pp. 9–17, registered separately in \
subgaussian-psi2-bounds)" }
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
    Cslib.ForMathlib.Matrix.l2_opNorm_transpose_mul_sub_one_le_of_singularValues_mem_Icc
  ]
  review := .recorded
  reviewNote := "Outside-authoring-fleet agent primary-source checks (agent review, not human \
review; 0 human reviews): codex-source-19211-r3 SOURCE PASS at commit \
3bc8ce84b6a6fc56b9035e0c40c74a5719921498 on 2026-12-20 \
(https://github.com/cslib-community/cslib-frontier/pull/19211#pullrequestreview-6430049164), \
carrying forward the Vershynin arXiv:1011.3027v7 (pp. 6–11, 14–17, 22–25, 31–32; SHA-256 \
4e8c5b3684f9d0ae41f749ec773166624ed1c847e8c1a74d6959f423e584d8ca) primary-source check from \
codex-source-19211-r2 at commit 12408d0fcf674b9b22392c61e02c73a5b9bb428a \
(https://github.com/cslib-community/cslib-frontier/pull/19211#pullrequestreview-6429671223), \
together with codex-source-19211-r4 SOURCE PASS on 2026-12-21 at commits \
cc76173459bdd1cb8d3ad8f2db48995be08d6dda and 6aa1ef52a09057a5d7f9a783a243a1b56fd10138 \
(https://github.com/cslib-community/cslib-frontier/pull/19211#pullrequestreview-6449765119). \
codex-source-19211-r4 verified the 6 matrix theorem signatures at 6aa1ef52a090, declaration \
lists, structured locators, PDF fingerprint, adaptation of subgaussianMatrix_covariance_tail_core \
to Mathlib's Matrix.isSymmetric_toEuclideanLin_iff and the unit-ball-free quadratic-net interface, \
and supporting-statement changes (including scalar HasSubgaussianPsi2.tail_le deriving \
IsFiniteMeasure mu rather than taking [IsProbabilityMeasure mu], now in Layer 2 \
Entries/SubGaussianPsi2.lean). Following codex-edemaine-19211-matrix-whole, all 6 matrix theorem \
signatures dropped [IsProbabilityMeasure mu] (derived from row iIndepFun) and \
subgaussianMatrix_singularValues_tail dropped hK : 0 < K (carried by HasSubgaussianVecPsi2 on \
nonempty m, and valid for all K : R on empty m); awaiting delta primary-source re-check on the \
weakened signatures (the 6 Layer 1 net/isometry corollaries are unchanged from 6aa1ef52a090)."
  scope := "Formalizes Vershynin's sphere epsilon-net existence bound (Lemma 5.2, size \
<= (1 + 2/eps)^n), epsilon-net operator-norm discretization (Lemmas 5.3-5.4, with eps < 1/2 in \
Lemma 5.4), approximate-isometry singular-value bounds (Lemma 5.36), and non-asymptotic extreme \
singular-value and second-moment concentration (Thm 5.39 eqs. (5.22)-(5.23), Remark 5.40 \
eqs. (5.25)-(5.26), Sec 5.4.3 / fn. 20, Cor 5.50, and the multiplicative sample-size consequence \
from Remark 5.51), building on the Layer 2 scalar/vector psi_2 sub-Gaussian foundations \
(Vershynin Secs. 5.2.3-5.2.5: Lemma 5.5, centered-square Lemma 5.15 / Cor 5.17, Ex 5.21(3), \
Lemma 5.24) in SubGaussianPsi2.lean (registered separately under subgaussian-psi2-bounds). \
Normalization: HasSubgaussianPsi2 encodes Lemma 5.5(3) E[exp((X/K)^2)] <= e rather than \
Def 5.7's moment-growth norm ||X||_{psi_2} (equivalent up to absolute constants); explicit matrix \
constants 15 * K^2, 1/(80 * K^4), and 576 * (max K 1)^4 are wrt this K-scale and use a \
1/4-net of size <= 9^n. Per Sec 5.4.3 / fn. 20, sample-size bounds (eps in (0, 1), t >= 1, \
[Nonempty m]) estimate raw second-moment matrices E[X X^T] and specialize to covariance for \
centered rows. All 6 matrix theorems derive IsProbabilityMeasure mu internally from row \
iIndepFun (including empty m in subgaussianMatrix_singularValues_tail), and \
subgaussianMatrix_singularValues_tail drops hK : 0 < K (derived from HasSubgaussianVecPsi2 on \
nonempty m; valid for all K : R on empty m)."
