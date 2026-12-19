/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.LinearAlgebra.Matrix.OperatorJensen

/-!
# Collected results: Hansen's inequality, Hansen–Pedersen operator Jensen, and Löwner–Heinz
-/

register_result "hansen-operator-inequality" where
  title := "Hansen's contraction inequality and Schur-complement resolvent kernel"
  topic := "matrix analysis"
  sources := [
    { paper := Hansen1980,
      theorem := "Theorem (operator monotonicity implies contraction inequality \
        a* f(x) a ≤ f(a* x a))",
      locator := "Math. Ann. 246 (1980), pp. 249–250 (GDZ PPN235181684_0246, PDF pp. 2–3)" },
    { paper := HansenPedersen1982,
      theorem := "Section 2, proof of Theorem 2.5 ((vi) ⇒ (ii), supplying the side condition \
        f(0) ≥ 0 that Hansen1980 tacitly assumes)",
      locator := "Math. Ann. 258 (1982), p. 232 (GDZ PPN235181684_0258, PDF p. 5)" }
  ]
  theorems := [
    Cslib.ForMathlib.Matrix.hansen_of_operatorMonotone
  ]
  corollaries := [
    Cslib.ForMathlib.Matrix.hansen_of_operatorMonotone_smul,
    Cslib.ForMathlib.Matrix.hansen_div_add,
    Cslib.ForMathlib.Matrix.add_smul_one_inv_le_add_smul_one_inv,
    Cslib.ForMathlib.Matrix.cfc_div_add_le
  ]
  review := .recorded
  reviewNote := "Independent outside-authoring-fleet source check against the GDZ PDFs of \
    Hansen1980 and HansenPedersen1982 still pending."
  scope := "Finite-dimensional matrices over any [RCLike 𝕜] scalar field (ℝ and ℂ uniformly). \
    Hansen1980 states the Theorem for bounded Hilbert-space operators x ≥ 0, ‖a‖ ≤ 1, and \
    operator monotone f on [0, ∞) without a condition at 0, but its dilation step tacitly uses \
    f(0) = 0 (as noted in HansenPedersen1982, proof of Theorem 2.5); the inequality fails for \
    a = 0 and f = -1. Here hansen_of_operatorMonotone assumes f(0) ≥ 0 and continuity on \
    [0, ∞), hansen_of_operatorMonotone_smul gives the continuity-free bound with \
    f(c • (a* x a)) for c > 1, and hansen_div_add proves the resolvent-kernel case \
    t / (t + s) directly by a 2 × 2 block Schur complement without taking square roots."

register_result "hansen-pedersen-operator-jensen" where
  title := "Hansen–Pedersen operator Jensen characterizations and rectangular lifts"
  topic := "matrix analysis"
  sources := [
    { paper := HansenPedersen1982,
      theorem := "Section 2, Theorem 2.1 (with the reflection step of its proof of \
        (iv) ⇒ (i)) and Theorem 2.5",
      locator := "Math. Ann. 258 (1982), pp. 230–233 (GDZ PPN235181684_0258, PDF pp. 3–6)" }
  ]
  theorems := [
    Cslib.ForMathlib.Matrix.hansenPedersen_concave_tfae,
    Cslib.ForMathlib.Matrix.hansenPedersen_convex_tfae,
    Cslib.ForMathlib.Matrix.hansenPedersen_monotone_iff
  ]
  corollaries := [
    Cslib.ForMathlib.Matrix.hansenPedersen_isometry_tfae,
    Cslib.ForMathlib.Matrix.operatorJensen_of_operatorConcave,
    Cslib.ForMathlib.Matrix.operatorJensen_of_operatorConcaveOn_eq_one
  ]
  review := .recorded
  reviewNote := "Independent outside-authoring-fleet source check against the GDZ PDF of \
    HansenPedersen1982 still pending."
  scope := "Finite-dimensional matrices over any [RCLike 𝕜] scalar field. Theorems 2.1 and 2.5 of \
    HansenPedersen1982 assume continuous functions on an interval [0, α) or [0, ∞), bounded \
    Hilbert-space operators, and a two-term condition (iii). In finite matrix dimensions cfc f T \
    needs no continuity on f, so hansenPedersen_concave_tfae and hansenPedersen_convex_tfae \
    hold for arbitrary f : ℝ → ℝ on any I ⊆ ℝ with 0 ∈ I and finite contraction sums, under the \
    required outer premise 0 ≤ f 0 (resp. f 0 ≤ 0) on List.TFAE (whereas Theorem 2.1 places \
    f(0) ≤ 0 inside clause (i)). The isometric-weight equivalence hansenPedersen_isometry_tfae \
    (any I ⊆ ℝ, no condition at 0) is not stated in HansenPedersen1982; it follows from the \
    reflection unitary 2P - 1 used in the proof of (iv) ⇒ (i). hansenPedersen_monotone_iff \
    states only the two-way equivalence between operator monotonicity and operator concavity \
    ((i) ↔ (vi) of Theorem 2.5 applied to -f, not the other clauses of Theorem 2.5) and retains \
    continuity and nonnegativity on [0, ∞). The rectangular and arbitrary finite-index lifts \
    (operatorJensen_of_operatorConcave and operatorJensen_of_operatorConcaveOn_eq_one) go through \
    block-diagonal stacking of the weights."

register_result "loewner-heinz-matrix-inequalities" where
  title := "Löwner–Heinz monotonicity, operator concavity, and Hansen–Pedersen inequalities \
    for powers, square root, and logarithm"
  topic := "matrix analysis"
  sources := [
    { paper := Hansen1980,
      theorem := "Theorem (contraction inequality a* f(x) a ≤ f(a* x a) for operator monotone f \
        on [0, ∞), applied to the resolvent kernels t ↦ t / (t + s))",
      locator := "Math. Ann. 246 (1980), pp. 249–250 (GDZ PPN235181684_0246, PDF pp. 2–3)" },
    { paper := HansenPedersen1982,
      theorem := "Section 2, Theorems 2.1 and 2.5 (operator Jensen and monotonicity-concavity \
        equivalence; Theorem 2.1's reflection argument for isometric weights)",
      locator := "Math. Ann. 258 (1982), pp. 230–233 (GDZ PPN235181684_0258, PDF pp. 3–6)" }
  ]
  theorems := [
    Cslib.ForMathlib.Matrix.hansen_rpow,
    Cslib.ForMathlib.Matrix.hansen_sqrt,
    Cslib.ForMathlib.Matrix.hansen_log,
    Cslib.ForMathlib.Matrix.operatorJensen_rpow,
    Cslib.ForMathlib.Matrix.operatorJensen_sqrt,
    Cslib.ForMathlib.Matrix.operatorJensen_log,
    Cslib.ForMathlib.Matrix.concaveOn_cfc_rpow,
    Cslib.ForMathlib.Matrix.concaveOn_sqrt,
    Cslib.ForMathlib.Matrix.concaveOn_cfc_log,
    Cslib.ForMathlib.Matrix.loewnerHeinz_rpow,
    Cslib.ForMathlib.Matrix.loewnerHeinz_sqrt,
    Cslib.ForMathlib.Matrix.loewnerHeinz_log
  ]
  corollaries := [
    Cslib.ForMathlib.Matrix.cfc_rpow_eq_setIntegral,
    Cslib.ForMathlib.Matrix.cfc_log_eq_setIntegral
  ]
  review := .recorded
  reviewNote := "Independent outside-authoring-fleet source check against the GDZ PDFs of \
    Hansen1980 and HansenPedersen1982 still pending."
  scope := "Finite-dimensional matrices over any [RCLike 𝕜] scalar field (ℝ and ℂ uniformly). \
    Power and CFC.sqrt inequalities cover all 0 ≤ T and contractions ∑ (A i)ᴴ * A i ≤ 1 for \
    exponents p ∈ [0, 1] (using 0 ^ 0 = 1 via Real.rpow_zero at p = 0, so \
    cfc (fun t => t ^ (0 : ℝ)) T = 1 even for singular T, matching CFC.rpow_zero). Real.log is \
    neither continuous nor nonnegative at 0, so Hansen1980's [0, ∞) contraction theorem does not \
    apply directly to Real.log; the logarithm inequalities require T.PosDef and isometric weights \
    ∑ (A i)ᴴ * A i = 1 and are proved via the resolvent kernel (counterexamples in the module \
    show strict contractions fail hansen_log and p = 2 fails Löwner monotonicity). Derived \
    directly from explicit Bochner resolvent integral representations (cfc_rpow_eq_setIntegral and \
    cfc_log_eq_setIntegral, using the Matrix.Norms.L2Operator norm and scoped instance \
    instMatrixNormedAlgebraReal) together with hansen_div_add and cfc_div_add_le, rather than via \
    Löwner's divided-difference integral representation (Theorem 4.4 in Section 4 of \
    HansenPedersen1982, not formalized here). Mathlib's Rpow/Order.lean and ExpLog/Order.lean \
    already establish CFC.monotone_rpow, CFC.rpow_le_rpow, CFC.concaveOn_rpow, CFC.monotone_sqrt, \
    CFC.sqrt_le_sqrt, CFC.concaveOn_sqrt, CFC.log_monotoneOn, CFC.log_le_log, and \
    CFC.concaveOn_log for complex [CStarAlgebra A] (covering Matrix n n ℂ); this entry covers \
    arbitrary [RCLike 𝕜] (including ℝ) without locking cfc Real.log or matrix order inequalities \
    to a matrix norm."
