/-
Copyright (c) 2026 Karn Seth, Davide Paglieri, Phillipp Schoppmann, Abdulrahman Diaa.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Davide Paglieri, Phillipp Schoppmann, Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Quantum.GentleShadowTomography
import CslibFrontier.Foundations.Quantum.ClassicalShadows
import CslibFrontier.Foundations.Quantum.ClassicalShadows.General
import CslibFrontier.Foundations.Quantum.ClassicalShadows.Stabilizer
import CslibFrontier.Foundations.Quantum.DensityMatrix.GentleMeasurement

/-!
# Classical shadow sample complexity and gentle shadow tomography
-/

register_result "huang-kueng-preskill-classical-shadows" where
  title := "Simultaneous classical shadow sample complexity for Pauli and k-local observables"
  topic := "quantum information"
  sources := [
    { paper := HuangKuengPreskill2020,
      theorem := "Theorem 1, Lemma 3, and Proposition 3",
      locator := "arXiv:2002.08953v2, Theorem 1 (p. 13), Lemma 3 Eq. (S50), and Proposition 3 \
        Eq. (S51) (pp. 25–26)" }
  ]
  theorems := [
    Cslib.Quantum.pauliShadow_sampleComplexity,
    Cslib.Quantum.localShadow_sampleComplexity
  ]
  corollaries := [
    Cslib.Quantum.pauliShadow_sampleComplexity_million_witness
  ]
  review := .recorded
  reviewNote := "Locators verified from HuangKuengPreskill2020 (arXiv:2002.08953v2); \
    statement-level audit of the Pauli and k-local results not yet separately performed."
  scope := "Randomized local single-qubit Pauli classical shadow tomography (pauliShadowPOVM, \
    shadowPMF, shadowSnapshot, shadowEstimator, pauliShadowEstimator) on finite-dimensional \
    multi-qubit states IsDensityMatrix ρ over Matrix (ι → Bool) (ι → Bool) ℂ; the global \
    Clifford ensemble is outside this entry. Uses an explicit oblivious median-of-means \
    schedule r = shadowMedianRounds M δ (2 * r median groups with (8 / 9) ^ r failure decay, \
    guarded by max 1) and K = shadowBatchSize _ ε (guarded by max 1), giving total copy budget \
    2 * r * K ≤ 84 * 3 ^ k * log (M / δ) / ε ^ 2 for weight-≤ k Pauli observables (under \
    0 < ε ≤ 1, 0 < δ, 2 * δ ≤ M) and ≤ 84 * (4 ^ k * B ^ 2) * log (M / δ) / ε ^ 2 for \
    k-local Hermitian observables with spectral norm ≤ B (under 0 < ε ≤ B, 0 < δ, 2 * δ ≤ M), \
    independent of state ρ, observable family, and qubit count Fintype.card ι."

register_result "classical-shadows-tomography" where
  title := "General unitary classical shadows and stabilizer 3-designs"
  topic := "quantum information"
  sources := [
    { paper := HuangKuengPreskill2020,
      theorem := "Theorem 1, Lemma 1, Proposition 1, Lemma 3, and Proposition 3",
      locator := "arXiv:2002.08953v2, §§1.A–1.B (pp. 11–13), §5.B Eq. (S43) (p. 24), \
        and §5.C Eqs. (S50)–(S51) (pp. 25–26)" }
  ]
  theorems := [
    Cslib.Quantum.unitaryShadow_sampleComplexity,
    Cslib.Quantum.unitaryShadow_sampleComplexity_of_tomographic,
    Cslib.Quantum.projective3Design_sampleComplexity,
    Cslib.Quantum.pauliShadowEnsemble_shadowNormSq_pauliWord_le,
    Cslib.Quantum.pauliShadowEnsemble_shadowNormSq_local_le
  ]
  corollaries := [
    Cslib.Quantum.ShadowEnsemble.variance_estimator_le_shadowNormSq,
    Cslib.Quantum.ShadowEnsemble.shadowNormSq_depol_bounds,
    Cslib.Quantum.stabilizerShadow_sampleComplexity,
    Cslib.Quantum.stabilizerShadow_shadowNormSq_le,
    Cslib.Quantum.stabilizerShadow_var_le
  ]
  review := .recorded
  reviewNote := "Locators verified from HuangKuengPreskill2020 (arXiv:2002.08953v2)."
  scope := "Abstract finite unitary measurement ensembles (ShadowEnsemble), tomographic \
    completeness and channel inversion (channelEquiv), estimator variance bounded by shadowNormSq \
    and depolarizing projective 3-design norm bounds (Tr(O₀²) ≤ ‖O₀‖_shadow² ≤ 3 Tr(O₀²)), \
    local Pauli ShadowEnsemble bridge, and n-qubit stabilizer projective 3-design sample \
    complexity 252 * B * log(M / δ) / ε ^ 2 independent of qubit count."

register_result "aaronson-gentle-shadow-tomography" where
  title := "Sequential gentle measurement and shadow tomography bounds"
  topic := "quantum information"
  sources := [
    { paper := Aaronson2018,
      theorem := "Lemma 12, §5 Postselected Shadow Tomography, and Proposition 20",
      locator := "arXiv:1711.01053v2, §3 Lemma 12 (p. 13), §5 (pp. 17–18), and Appendix \
        Proposition 20 (pp. 24–25)" }
  ]
  theorems := [
    Cslib.Quantum.aaronson_gentleShadowTomography_promise,
    Cslib.Quantum.aaronson_postSelectShadowTomography_rounds_le
  ]
  corollaries := [
    Cslib.Quantum.aaronsonAdaptiveEffects_seqAcceptProb_le,
    Cslib.Quantum.traceDistance_postMeasureSeq_le_of_uniform_gentle,
    Cslib.Quantum.seqAcceptProb_invCard_smul_one_ge,
    Cslib.Quantum.postSelectSeq_rounds_le
  ]
  review := .recorded
  reviewNote := "Locators verified from Aaronson2018 (arXiv:1711.01053v2)."
  scope := "Sequential Gentle Measurement composition (postMeasureSeq, seqAcceptProb), \
    maximally-mixed post-selection lower bound, and gentle shadow tomography via \
    product-outcome collective threshold effects (thresholdEffect): promise-version sample \
    complexity ≤ 12 * log(M / δ) / ε ^ 2 with trace-distance disturbance ≤ 2 * δ / √M, and \
    §5 correlated Markov contraction ≤ (1 - ε / 5) ^ T and post-selection round cap \
    ≤ 5 * (q * log |ι| + log 2) / ε for adaptive mistake sequences."
