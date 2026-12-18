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
    Cslib.ForMathlib.Matrix.hansen_of_operatorMonotone,
    Cslib.ForMathlib.Matrix.hansen_of_operatorMonotone_smul,
    Cslib.ForMathlib.Matrix.hansen_div_add
  ]
  corollaries := [
    Cslib.ForMathlib.Matrix.inv_le_inv_of_le,
    Cslib.ForMathlib.Matrix.add_smul_one_inv_le_add_smul_one_inv,
    Cslib.ForMathlib.Matrix.cfc_div_add_le
  ]
  review := .recorded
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
    Cslib.ForMathlib.Matrix.hansenPedersen_isometry_tfae,
    Cslib.ForMathlib.Matrix.hansenPedersen_monotone_iff,
    Cslib.ForMathlib.Matrix.operatorJensen_of_operatorConcave,
    Cslib.ForMathlib.Matrix.operatorJensen_of_operatorConcaveOn_eq_one
  ]
  review := .recorded
  scope := "Finite-dimensional matrices over any [RCLike 𝕜] scalar field. Theorems 2.1 and 2.5 of \
    HansenPedersen1982 assume continuous functions on an interval [0, α) or [0, ∞), bounded \
    Hilbert-space operators, and a two-term condition (iii). In finite matrix dimensions cfc f T \
    needs no continuity on f, so hansenPedersen_concave_tfae and hansenPedersen_convex_tfae \
    hold for arbitrary f : ℝ → ℝ on any I ⊆ ℝ with 0 ∈ I and finite contraction sums. The \
    isometric-weight equivalence hansenPedersen_isometry_tfae (any I ⊆ ℝ, no condition at 0) \
    is not stated in HansenPedersen1982; it follows from the reflection unitary 2P - 1 used in \
    the proof of (iv) ⇒ (i). hansenPedersen_monotone_iff is Theorem 2.5 applied to -f and \
    retains continuity and nonnegativity on [0, ∞). The rectangular and arbitrary finite-index \
    lifts go through block-diagonal stacking of the weights."

register_result "loewner-heinz-matrix-inequalities" where
  title := "Löwner–Heinz monotonicity, operator concavity, and Hansen–Pedersen inequalities \
    for powers, square root, and logarithm"
  topic := "matrix analysis"
  sources := [
    { paper := Hansen1980,
      theorem := "Theorem (applied to operator monotone resolvents, fractional powers, \
        and logarithm)",
      locator := "Math. Ann. 246 (1980), pp. 249–250 (GDZ PPN235181684_0246, PDF pp. 2–3)" },
    { paper := HansenPedersen1982,
      theorem := "Section 2, Theorems 2.1 and 2.5; Section 4, Theorem 4.4 (resolvent integral \
        representation alternative)",
      locator := "Math. Ann. 258 (1982), pp. 230–233, 239 (GDZ PPN235181684_0258, \
        PDF pp. 3–6, 12)" }
  ]
  theorems := [
    Cslib.ForMathlib.Real.rpow_eq_const_mul_setIntegral_div_add,
    Cslib.ForMathlib.Matrix.cfc_rpow_eq_setIntegral,
    Cslib.ForMathlib.Real.log_eq_setIntegral_inv_sub,
    Cslib.ForMathlib.Matrix.cfc_log_eq_setIntegral,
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
  review := .recorded
  scope := "Finite-dimensional matrices over any [RCLike 𝕜] scalar field. Power and CFC.sqrt \
    inequalities cover all 0 ≤ T and contractions with ∑ (A i)ᴴ * A i ≤ 1 for exponents \
    p ∈ [0, 1]; logarithm inequalities require T.PosDef and isometric weights ∑ (A i)ᴴ * A i = 1 \
    (counterexamples in the module show contraction weights fail for Real.log and p = 2 fails \
    Löwner monotonicity). Proved directly from resolvent Bochner integral representations \
    (cfc_setIntegral) and Schur-complement resolvent monotonicity/Hansen rather than via Löwner's \
    divided-difference characterization in Section 3–4 of HansenPedersen1982."
