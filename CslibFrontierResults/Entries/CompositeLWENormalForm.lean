/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.LWE.CompositeNormalForm

/-!
# Collected results: BLPRS13 composite-modulus LWE normal form (Lemma 2.12 and Claim 2.13)
-/

open Cslib.Crypto.LWE.CompositeNormalForm in
register_result "blprs13-composite-normal-form" where
  title := "Composite-modulus LWE normal form reduction (BLPRS13 Lemma 2.12 and Claim 2.13)"
  topic := "cryptography"
  sources := [
    { paper := BrakerskiLangloisPeikertRegevStehle2013,
      theorem := "Lemma 2.12 and Claim 2.13 (with Lemma 2.5 and Lemma 2.10)",
      locator := "Section 2.2, Lemma 2.5 & Lemma 2.10, p. 7; Section 2.3, Lemma 2.12, \
        pp. 7–8, and Claim 2.13, pp. 8–9 (arXiv:1306.0281v1)" }
  ]
  theorems := [
    distinguishing_advantage_compositeNormalForm,
    distinguishing_advantage_compositeNormalForm_self,
    tvDist_bind_compositeNormalFormKernel_lwe_le,
    tvDist_bind_compositeNormalFormKernel_lwe_self_le,
    bind_compositeNormalFormKernel_unif,
    prob_extractInvertibleSubmatrix_default_fail_le,
    prob_extractInvertibleSubmatrix_default_fail_le_three_fourths
  ]
  corollaries := [
    prob_extractInvertibleSubmatrix_fail_le,
    isUnit_det_of_extractInvertibleSubmatrix,
    three_fifths_le_prob_gcd_pair_coprime,
    tvDist_gaussianAddDiscreteMeasure_le,
    closeTo_gaussianAddDiscretePMF,
    smoothingParameter_gridLattice_le,
    inv_four_log_log_le_totient_div
  ]
  review := .recorded
  reviewNote := "Self-checked against BrakerskiLangloisPeikertRegevStehle2013 \
    (arXiv:1306.0281v1, SHA-256 1d2b27f2969f59610257cb2498a73a66b2a8ee142780ac6200a45ca9f86dbf9d, \
    Section 2.2 pp. 6–7 and Section 2.3 pp. 7–9); verified with external module import (no \
    import all) and lake build under --wfail --iofail; 0 external or human reviews yet."
  scope := "Information-theoretic / measure-theoretic formalization of BLPRS13 Lemma 2.12 and \
    Claim 2.13 over (Fin n → ZMod q) × UnitAddCircle for arbitrary composite modulus q ≥ 25 \
    and n ≥ 1. compositeNormalFormKernel extracts an invertible n × n block modulo q from the \
    first m₀ samples (blprsPrefixLen n q := 16 * n + ⌈4 ln ln q⌉ via Nat.ceil) using \
    extractInvertibleSubmatrix, outputting Sum.inl () on abort and Sum.inr on success. \
    NumberTheory proves φ(q)/q ≥ 1 / (4 ln ln q) for q ≥ 25 unconditionally via a mod-210 \
    wheel (avoiding Bach–Shallit [BS96, Theorem 8.8.7] as an axiom) and proves the \
    6 / π² > 3 / 5 coprime-pair lower bound. Submatrix proves failure probability at most \
    exp (-t₁ n / 16) + exp (-t₂ / 4), specializing to 2 * exp (-1) ≤ 3 / 4 at default prefix \
    length. GaussianCoupling proves the smoothing-parameter bound for gridLattice n q (via \
    successiveMinimum_intLattice_one_le_one) and Peikert's continuous-plus-discrete Gaussian \
    coupling in both CloseTo (8 * ε) and Mathlib full-L¹ tvDist (16 * ε; Mathlib tvDist has \
    range [0, 2]). CompositeNormalForm generalizes Lemma 2.12's explicit s lower bound to the \
    direct smoothing-parameter condition smoothingParameter (gridLattice n q) ε ≤ s (implied \
    by smoothingParameter_gridLattice_le), proves exact uniform invariance on non-abort, \
    (1 - abortProb) * (16 * ε) tvDist closeness to normal-form LWE (specializing s = α to \
    secret law normalFormSecretPMF n q (√2 * q * α)), and reduces any measurable [0, 1] \
    distinguisher D to D_opt := Sum.elim (fun _ ↦ 0) D with advantage \
    (|advNormal| - 8 * ε) / 4 ≤ |advReduced|. Uniform PPT complexity / exact Gaussian \
    sampling runtime (Lemma 2.3), unknown noise rate (Lemma 2.15), and Theorems 2.16–2.17 \
    are outside scope."
