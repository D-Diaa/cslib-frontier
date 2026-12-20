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
      theorem := "Proposition 2.1, Proposition 2.5, and Theorem 3.1 / 3.5 step lemmas",
      locator := "Ann. Probab. 22(4) (1994): Section 2 (2.1), Proposition 2.1, and (2.3) \
        pp. 1680–1681; Proposition 2.5 p. 1683; Section 3 & 5 one-step cosh bounds pp. 1685, \
        1687, 1692–1694" }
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
    constructs the D²-Lipschitz Fréchet derivative of x ↦ ‖x‖² / 2, and proves Proposition 2.5 \
    (L² martingale bound) and the one-step conditional cosh inequalities."

register_result "pinelis-martingale-bounds" where
  title := "2-smooth Banach-space martingale exponential, Bernstein, Bennett, and Hoeffding bounds"
  topic := "probability"
  sources := [
    { paper := Pinelis1994,
      theorem := "Theorems 3.1, 3.3, 3.4, and 3.5",
      locator := "Ann. Probab. 22(4) (1994): Section 3 pp. 1684–1686 (with variational \
        Bernstein denominator B² + Γ r + B √(B² + 2 Γ r) in Theorem 3.3)" }
  ]
  theorems := [
    Cslib.ForMathlib.Probability.IsTwoSmooth.measureReal_sup_norm_ge_le_exp_prod,
    Cslib.ForMathlib.Probability.IsTwoSmooth.measureReal_sup_norm_ge_le_exp,
    Cslib.ForMathlib.Probability.IsTwoSmooth.measureReal_sup_norm_ge_le_bernstein,
    Cslib.ForMathlib.Probability.IsTwoSmooth.measureReal_sup_norm_ge_le_bennett,
    Cslib.ForMathlib.Probability.IsTwoSmooth.measureReal_sup_norm_ge_le_bennett_pow,
    Cslib.ForMathlib.Probability.IsTwoSmooth.measureReal_sup_norm_ge_le_hoeffding,
    Cslib.ForMathlib.Probability.lp_martingale_integral_norm_sq_le,
    Cslib.ForMathlib.Probability.lp_martingale_measureReal_sup_norm_ge_le_hoeffding
  ]
  review := .recorded
  scope := "Maximal martingale tail inequalities for (2, D)-smooth Banach spaces (Theorems 3.1, \
    3.3–3.5) and L^q (2 ≤ q) specializations, using the variational Bernstein denominator \
    B² + Γ r + B √(B² + 2 Γ r) rather than the misprinted B² + B √(B² + 2 Γ r)."

register_result "pinelis-yurinskii-bounds" where
  title := "Separable Banach-space Yurinskii exponential, Bernstein, Bennett, and Hoeffding bounds"
  topic := "probability"
  sources := [
    { paper := Pinelis1994,
      theorem := "Theorems 8.5, 8.6, and 8.7",
      locator := "Ann. Probab. 22(4) (1994): Section 8 p. 1700 (with arXiv:1208.2200v2 Lemma 5.2 \
        and variational Bernstein denominator b² + Γ r + b √(b² + 2 Γ r) in Theorem 8.6)" }
  ]
  theorems := [
    Cslib.ForMathlib.Probability.yurinskii_integral_exp_sub_mean_le,
    Cslib.ForMathlib.Probability.yurinskii_measureReal_abs_sub_ge_le_exp,
    Cslib.ForMathlib.Probability.yurinskii_measureReal_abs_sub_ge_le_bernstein,
    Cslib.ForMathlib.Probability.yurinskii_measureReal_abs_sub_ge_le_bennett,
    Cslib.ForMathlib.Probability.yurinskii_measureReal_abs_sub_ge_le_bennett_pow,
    Cslib.ForMathlib.Probability.yurinskii_measureReal_abs_sub_ge_le_hoeffding
  ]
  review := .recorded
  scope := "Two-sided Yurinskii concentration inequalities for |‖∑_i X_i‖ - 𝔼‖∑_i X_i‖| of \
    independent vectors in an arbitrary separable Banach space (Theorems 8.5–8.7 and Hoeffding). \
    Theorem 8.6 proves the variational denominator b² + Γ r + b √(b² + 2 Γ r), and a private \
    3-point martingale example witnesses that the printed denominator fails."
