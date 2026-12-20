/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Probability.PinelisMartingale.Smoothness
import CslibFrontier.Foundations.Probability.PinelisMartingale.MartingaleBounds
import CslibFrontier.Foundations.Probability.PinelisMartingale.Yurinskii

/-! # Pinelis (1994) 2-smooth martingale and Yurinskii tail inequalities -/

register_result "pinelis-two-smoothness" where
  title := "2-uniform smoothness, Hilbert and L^q instances, and Proposition 2.5 L^2 bound"
  topic := "probability"
  sources := [
    { paper := Pinelis1994,
      theorem := "Proposition 2.1, Proposition 2.5, and Theorem 3.2 / 3.5 step lemmas",
      locator := "Ann. Probab. 22(4) (1994): Section 2 pp. 1680–1683 (definition (2.1) and \
        Proposition 2.1 pp. 1680–1681, Proposition 2.5 pp. 1682–1683); Section 3 & 5 one-step \
        cosh bounds pp. 1684–1687, 1690–1691" }
  ]
  theorems := [
    Cslib.ForMathlib.Probability.isTwoSmooth_of_innerProductSpace,
    Cslib.ForMathlib.Probability.isTwoSmooth_lp,
    Cslib.ForMathlib.Probability.IsTwoSmooth.exists_hasFDerivAt_half_sq_norm,
    Cslib.ForMathlib.Probability.IsTwoSmooth.integral_norm_sq_le,
    Cslib.ForMathlib.Probability.IsTwoSmooth.condExp_cosh_norm_add_le,
    Cslib.ForMathlib.Probability.IsTwoSmooth.condExp_cosh_norm_add_le_cosh
  ]
  review := .recorded
  scope := "Defines (2, D)-uniform smoothness via (2.1) (IsTwoSmooth), proves Hilbert spaces \
    are (2, 1)-smooth and L^q spaces (2 ≤ q) are (2, √(q - 1))-smooth via PinelisTwoSmooth, \
    constructs the D²-Lipschitz Fréchet derivative of x ↦ ‖x‖² / 2, and proves finite-horizon \
    Proposition 2.5 (L² martingale bound) and the one-step conditional cosh inequalities."

register_result "pinelis-martingale-bounds" where
  title := "2-smooth Banach-space martingale exponential, Bernstein, Bennett, and Hoeffding bounds"
  topic := "probability"
  sources := [
    { paper := Pinelis1994,
      theorem := "Theorems 3.2, 3.3, 3.4, and 3.5",
      locator := "Ann. Probab. 22(4) (1994): Section 3 pp. 1684–1687 (Theorem 3.2 (3.1)–(3.3) \
        pp. 1684–1685; Theorem 3.3 p. 1686; Theorem 3.4 (3.4)–(3.5) pp. 1686–1687; \
        Theorem 3.5 p. 1687)" },
    { paper := Pinelis1999,
      theorem := "Correction to Theorem 3.3 Bernstein denominator",
      locator := "Ann. Probab. 27(4) (1999), p. 2119 (variational denominator \
        B² + Γ r + B √(B² + 2 Γ r))" }
  ]
  theorems := [
    Cslib.ForMathlib.Probability.IsTwoSmooth.measureReal_sup_norm_ge_le_exp_prod,
    Cslib.ForMathlib.Probability.IsTwoSmooth.measureReal_sup_norm_ge_le_exp,
    Cslib.ForMathlib.Probability.IsTwoSmooth.measureReal_sup_norm_ge_le_bernstein,
    Cslib.ForMathlib.Probability.IsTwoSmooth.measureReal_sup_norm_ge_le_bennett,
    Cslib.ForMathlib.Probability.IsTwoSmooth.measureReal_sup_norm_ge_le_bennett_pow,
    Cslib.ForMathlib.Probability.IsTwoSmooth.measureReal_sup_norm_ge_le_hoeffding
  ]
  review := .recorded
  scope := "Finite-horizon maximal martingale tail inequalities (sup_{k ≤ n}, generalizing \
    infinite-horizon f^* by bounding each finite truncation) for (2, D)-smooth Banach spaces \
    (Theorems 3.2 (3.1)–(3.3), 3.3, 3.4 (3.4)–(3.5), and 3.5). Theorem 3.3 uses summed \
    conditional-moment hypotheses and proves the corrected variational Bernstein denominator \
    B² + Γ r + B √(B² + 2 Γ r) from [Pinelis1999], while a private 3-point martingale example \
    in MartingaleBounds.lean witnesses that the misprinted 1994 denominator fails."

register_result "pinelis-yurinskii-bounds" where
  title := "Non-maximal independent-sum Yurinskii exponential, Bernstein, Bennett, and Hoeffding \
    bounds"
  topic := "probability"
  sources := [
    { paper := Pinelis1994,
      theorem := "Section 5 and Section 8 (Theorems 8.5, 8.6, and 8.7) one-step MGF bounds \
        for x = 0",
      locator := "Ann. Probab. 22(4) (1994): Section 5 pp. 1690–1691 and Section 8 Theorems \
        8.5–8.7 pp. 1703–1704 (with arXiv:1208.2200v2 Lemma 5.2 pp. 16–17)" },
    { paper := Pinelis1999,
      theorem := "Correction to Theorem 8.6 Bernstein denominator",
      locator := "Ann. Probab. 27(4) (1999), p. 2119 (variational denominator \
        b² + Γ r + b √(b² + 2 Γ r))" }
  ]
  theorems := [
    Cslib.ForMathlib.Probability.yurinskii_integral_exp_sub_mean_le,
    Cslib.ForMathlib.Probability.yurinskii_measureReal_abs_sub_ge_le_exp,
    Cslib.ForMathlib.Probability.yurinskii_measureReal_abs_sub_ge_le_bernstein,
    Cslib.ForMathlib.Probability.yurinskii_measureReal_abs_sub_ge_le_bennett,
    Cslib.ForMathlib.Probability.yurinskii_measureReal_abs_sub_ge_le_bennett_pow
  ]
  corollaries := [
    Cslib.ForMathlib.Probability.yurinskii_measureReal_abs_sub_ge_le_hoeffding
  ]
  review := .recorded
  scope := "Two-sided non-maximal concentration inequalities for |‖∑_i X_i‖ - 𝔼‖∑_i X_i‖| of \
    independent vectors in an arbitrary separable Banach space (without smoothness assumptions), \
    corresponding to the x = 0 independent-sum special case combining Section 5 / \
    arXiv:1208.2200v2 Lemma 5.2 with the Section 8 (Theorems 8.5–8.7) one-step MGF method, \
    rather than general martingale Theorems 8.5–8.7. Bernstein uses summed moment bounds with \
    the corrected denominator b² + Γ r + b √(b² + 2 Γ r) from [Pinelis1999]. The Hoeffding \
    bound yurinskii_measureReal_abs_sub_ge_le_hoeffding is included under corollaries as a \
    McDiarmid/Hoeffding consequence outside Section 8."
