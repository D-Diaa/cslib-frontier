/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Quantum.QSVT.BlockEncoding
import CslibFrontier.Foundations.Quantum.QSVT.QSPPolynomials
import CslibFrontier.Foundations.Quantum.QSVT.QuantumSignalProcessing
import CslibFrontier.Foundations.Quantum.QSVT.SingularValueTransformation
import CslibFrontier.Foundations.Quantum.QSVT.SingularValueRobustness

/-!
# Collected results: Quantum Singular Value Transformation and Block-Encoding Calculus
-/

register_result "gslw-block-encoding" where
  title := "Block-encoding calculus: LCU, products, Halmos dilation, and Chebyshev walk"
  topic := "quantum information"
  sources := [
    { paper := GilyenSuLowWiebe2019,
      theorem := "Definitions 43–44 and 51, Lemmas 52–54",
      locator := "arXiv:1806.01838v1, §4.1–§4.4, printed pp. 41, 46–47" }
  ]
  theorems := [
    Cslib.Quantum.QSVT.IsBlockEncoding.norm_le,
    Cslib.Quantum.QSVT.IsBlockEncoding.eq_of_exact,
    Cslib.Quantum.QSVT.IsBlockEncoding.trivial,
    Cslib.Quantum.QSVT.IsBlockEncoding.lcu,
    Cslib.Quantum.QSVT.IsBlockEncoding.prod,
    Cslib.Quantum.QSVT.IsBlockEncoding.prod_of_norm_le_right,
    Cslib.Quantum.QSVT.IsBlockEncoding.prod_unitary_reuse,
    Cslib.Quantum.QSVT.halmosUnitary_isBlockEncoding,
    Cslib.Quantum.QSVT.chebyshevWalk_pow_blockExtract,
    Cslib.Quantum.QSVT.l2_opNorm_aeval_chebyshevT_le_one
  ]
  review := .recorded
  scope := "Finite-dimensional complex matrix block-encodings IsBlockEncoding U k₀ A α ε over \
    arbitrary Fintype ancilla indices κ (and qubit-typed specialization IsQubitBlockEncoding). \
    Covers operator-norm bounds (IsBlockEncoding.norm_le), trivial unitary block-encodings \
    (§4.2, Definition 44), state-preparation pairs (Definition 51) and linear combinations of \
    unitaries (IsBlockEncoding.lcu proving the sharp α * ε₁ + β * ε₂ bound in place of \
    Lemma 52's printed α ε₁ + α β ε₂), product block-encodings (Lemma 53 via prodBlockUnitary \
    with α * ε + β * δ + δ * ε in IsBlockEncoding.prod, and α * ε + β * δ when ‖B‖ ≤ β in \
    prod_of_norm_le_right), fixed-ancilla product reuse (Lemma 54 via prod_unitary_reuse with \
    bound δ + ε + 2 * √(δ * ε)), exact (1, Bool, false, 0)-block-encoding of A / α via Halmos \
    dilation (halmosUnitary_isBlockEncoding for ‖A‖ ≤ α), and exact Chebyshev polynomial \
    Chebyshev.T ℂ d (A / α) block-encoding via qubitization walk operators for Hermitian \
    contractions A (chebyshevWalk_pow_blockExtract, yielding ‖Chebyshev.T ℂ d A‖ ≤ 1). Does \
    not formalize the Gram-matrix or quantum data-structure constructions of §4.2 (Lemmas 45–50)."

register_result "gslw-qsp-polynomials" where
  title := "Quantum signal processing polynomial characterization (Theorems 4 and 5)"
  topic := "quantum information"
  sources := [
    { paper := GilyenSuLowWiebe2019,
      theorem := "Theorems 4 and 5, Lemma 6",
      locator := "arXiv:1806.01838v1, §3.1, printed pp. 10–12" }
  ]
  theorems := [
    Cslib.Quantum.QSVT.exists_Q_of_P,
    Cslib.Quantum.QSVT.exists_Q_iff_of_P,
    Cslib.Quantum.QSVT.exists_P_of_Q,
    Cslib.Quantum.QSVT.exists_P_iff_of_Q,
    Cslib.Quantum.QSVT.even_nonneg_eq_sq_add_one_sub_sq,
    Cslib.Quantum.QSVT.exists_complex_qsp_of_real,
    Cslib.Quantum.QSVT.exists_complex_qsp_of_real_iff
  ]
  review := .recorded
  scope := "Exact algebraic characterizations of QSP polynomial pairs (P, Q) ∈ ℂ[X]² and \
    real-part QSP pairs (P_R, Q_R) ∈ ℝ[X]² over degree bounds ≤ k / < k and parity HasParity: \
    iff characterizations completing P to (P, Q) (Theorem 4, exists_Q_iff_of_P), completing Q \
    to (P, Q) (Theorem 4 second part, exists_P_iff_of_Q), nonnegative even-polynomial \
    sum-of-squares decomposition (Lemma 6, even_nonneg_eq_sq_add_one_sub_sq), and lifting real \
    pairs (P_R, Q_R) satisfying P_R(x)² + (1 - x²) Q_R(x)² ≤ 1 on [-1, 1] to complex QSP pairs \
    (Theorem 5, exists_complex_qsp_of_real_iff). Constructive algorithmic root-finding bounds \
    for computing phase factors in O(k²) arithmetic operations are not formalized."

register_result "gslw-quantum-signal-processing" where
  title := "Quantum signal processing with SU(2) and reflection parameterizations"
  topic := "quantum information"
  sources := [
    { paper := GilyenSuLowWiebe2019,
      theorem := "Theorems 3–5, Definition 7, Corollaries 8 and 10, Lemma 9",
      locator := "arXiv:1806.01838v1, §3.1, printed pp. 8–14" }
  ]
  theorems := [
    Cslib.Quantum.QSVT.exists_polynomials_of_qspUnitary,
    Cslib.Quantum.QSVT.exists_qspUnitary_of_polynomials,
    Cslib.Quantum.QSVT.qspUnitary_iff_polynomials,
    Cslib.Quantum.QSVT.qspReflect_chebyshev,
    Cslib.Quantum.QSVT.exists_qspReflect_of_P,
    Cslib.Quantum.QSVT.exists_qspReflect_of_real
  ]
  review := .recorded
  scope := "Full equivalence between SU(2)-like signal-processing unitaries qspUnitary Φ x \
    and polynomial pairs (P, Q) satisfying Theorem 3 properties (i)–(iii) \
    (qspUnitary_iff_polynomials, pp. 8–10), together with reflection-basis QSP (Definition 7) \
    for complex polynomials (Corollary 8, exists_qspReflect_of_P, d ≥ 1), real bounded \
    polynomials on [-1, 1] (Corollary 10, exists_qspReflect_of_real, d ≥ 1), and explicit \
    Chebyshev realization for all d ≥ 0 (Lemma 9, qspReflect_chebyshev). Proof constructs \
    existence of Φ ∈ ℝ^d rather than classical runtime complexity bounds."

register_result "gslw-singular-value-transformation" where
  title := "Quantum singular value transformation by alternating phase modulation"
  topic := "quantum information"
  sources := [
    { paper := GilyenSuLowWiebe2019,
      theorem := "Definitions 15–16, Theorem 17, and Corollary 18",
      locator := "arXiv:1806.01838v1, §3.2, printed pp. 17–19" }
  ]
  theorems := [
    Cslib.Quantum.QSVT.proj_altPhaseSeq_odd_of_qspReflect,
    Cslib.Quantum.QSVT.proj_altPhaseSeq_even_of_qspReflect,
    Cslib.Quantum.QSVT.exists_altPhaseSeq_odd,
    Cslib.Quantum.QSVT.exists_altPhaseSeq_even,
    Cslib.Quantum.QSVT.exists_altPhaseSeq_of_real,
    Cslib.Quantum.QSVT.blockExtract_altPhaseSeq_odd,
    Cslib.Quantum.QSVT.blockExtract_altPhaseSeq_even,
    Cslib.Quantum.QSVT.svTransformEven_polynomial,
    Cslib.Quantum.QSVT.svTransformOdd_polynomial,
    Cslib.Quantum.QSVT.l2_opNorm_altPhaseSeq_sub_le,
    Cslib.Quantum.QSVT.l2_opNorm_svTransformEven_le,
    Cslib.Quantum.QSVT.l2_opNorm_svTransformOdd_le
  ]
  review := .recorded
  scope := "Alternating phase modulation sequences altPhaseSeq U P₀ P₁ Φ (Definition 15) and \
    rectangular even/odd singular value transformations svTransformEven / svTransformOdd \
    (Definition 16, over Matrix m n ℂ). Proves Theorem 17 for odd and even Corollary 8 \
    polynomials over square projected unitaries with phase factors Φ quantified uniformly \
    before (ι, U, P₀, P₁) (exists_altPhaseSeq_odd, exists_altPhaseSeq_even), Corollary 18 for \
    real bounded polynomials via Hadamard-controlled phase sequences qspRealCtrlU \
    (exists_altPhaseSeq_of_real, quantifying Φ uniformly before (ι, U, P₀, P₁)), ancilla \
    block-encoding QSVT extraction (blockExtract_altPhaseSeq_odd / _even), polynomial formulas \
    (svTransformEven_polynomial, svTransformOdd_polynomial), and phase-sequence continuity \
    (l2_opNorm_altPhaseSeq_sub_le). Does not formalize Lemma 19 gate counts, §3.4–3.8 \
    applications, Theorem 56 arbitrary-parity eigenvalue transformation, or §4.4–4.5 \
    Hamiltonian simulation."

register_result "gslw-qsvt-robustness" where
  title := "QSVT perturbation robustness and block-encoding error transfer"
  topic := "quantum information"
  sources := [
    { paper := GilyenSuLowWiebe2019,
      theorem := "Lemma 22, Theorem 17, and Corollary 18",
      locator := "arXiv:1806.01838v1, §3.2–3.3, printed pp. 18–19, 23–24" }
  ]
  theorems := [
    Cslib.Quantum.QSVT.l2_opNorm_svTransform_sub_le_sqrt,
    Cslib.Quantum.QSVT.IsBlockEncoding.svTransform_of_qspReflect,
    Cslib.Quantum.QSVT.exists_svTransform_of_real
  ]
  review := .recorded
  scope := "Proves Lemma 22's operator-norm perturbation bound \
    ‖P^{(SV)}(A) - P^{(SV)}(Atilde)‖ ≤ 4 d √‖A - Atilde‖ on rectangular contractions \
    A, Atilde : Matrix m n ℂ with ‖A‖, ‖Atilde‖ ≤ 1 for all d ≥ 0 and Corollary 8 complex \
    polynomials (l2_opNorm_svTransform_sub_le_sqrt), proves deterministic QSVT error transfer \
    from known qspReflect angles Φ (IsBlockEncoding.svTransform_of_qspReflect), and constructs \
    a uniform (1, Bool × κ, (false, k₀), 4 d √(ε / α))-block-encoding of P_R^{(SV)}(A / α) \
    via qspRealBlockUnitary with Φ : Fin d → ℝ quantified independently of (κ, ι, U, A, α, ε) \
    (exists_svTransform_of_real, Corollary 18 + Lemma 22). Does not formalize Lemma 23's \
    improved bound or Theorem 20 Lipschitz operator-function bounds beyond Corollary 8."
