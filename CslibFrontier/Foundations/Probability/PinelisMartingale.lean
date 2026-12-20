/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate


public import CslibFrontier.Init
public import CslibFrontier.Foundations.Probability.PinelisMartingale.Smoothness
public import CslibFrontier.Foundations.Probability.PinelisMartingale.MartingaleBounds
public import CslibFrontier.Foundations.Probability.PinelisMartingale.Yurinskii

/-!
# Pinelis (1994) 2-smooth Banach-space martingale and Yurinskii tail inequalities

This umbrella module re-exports the `(2, D)`-uniform smoothness machinery, martingale tail
inequalities, and separable-Banach-space Yurinskii concentration bounds from [Pinelis1994]
(*Ann. Probab.* 22(4), 1679–1706; cross-checked against `arXiv:1208.2200v2`).

Note on Theorems 3.3 and 8.6 in [Pinelis1994]: the published print text misprints the Bernstein
denominator as `B² + B √(B² + 2 Γ r)` (omitting the `+ Γ r` term). Pinelis's own variational
bound `-λ r + B² λ² / (2 (1 - λ Γ))` (`0 ≤ λ < 1 / Γ`) minimizes to
`-r² / (B² + Γ r + B √(B² + 2 Γ r))`, which we prove here and illustrate with a concrete
counterexample to the misprinted denominator.

## Submodules

* `CslibFrontier.Foundations.Probability.PinelisMartingale.Smoothness`: `(2, D)`-uniform
  smoothness (`IsTwoSmooth`), Hilbert and `L^q` (`q ≥ 2`) instances, Fréchet differentiability of
  `‖x‖² / 2`, Proposition 2.5 (`L²` bound), and one-step `cosh` inequalities.
* `CslibFrontier.Foundations.Probability.PinelisMartingale.MartingaleBounds`: stopping-time
  `cosh` supermartingale and Theorems 3.1, 3.3 (corrected Bernstein denominator), 3.4 (Bennett),
  and 3.5 (Hoeffding), plus `L^q` martingale corollaries.
* `CslibFrontier.Foundations.Probability.PinelisMartingale.Yurinskii`: Yurinskii bounds
  (Theorems 8.5–8.7 and Hoeffding) in separable Banach spaces and discrete counterexample to the
  printed Bernstein denominator.

## Main results

* `Cslib.ForMathlib.Probability.IsTwoSmooth`: `(2, D)`-uniform smoothness `(2.1)`.
* `Cslib.ForMathlib.Probability.isTwoSmooth_of_innerProductSpace`: Hilbert spaces are
  `(2, 1)`-smooth.
* `Cslib.ForMathlib.Probability.isTwoSmooth_lp`: `L^q` spaces (`q ≥ 2`) are `(2, √(q - 1))`-smooth.
* `Cslib.ForMathlib.Probability.IsTwoSmooth.exists_hasFDerivAt_half_sq_norm`: `D²`-Lipschitz
  Fréchet derivative of `x ↦ ‖x‖² / 2` in `(2, D)`-smooth spaces.
* `Cslib.ForMathlib.Probability.IsTwoSmooth.integral_norm_sq_le`: Proposition 2.5 (`L²` bound).
* `Cslib.ForMathlib.Probability.IsTwoSmooth.condExp_cosh_norm_add_le`,
  `Cslib.ForMathlib.Probability.IsTwoSmooth.condExp_cosh_norm_add_le_cosh`: one-step `cosh`
  inequalities.
* `Cslib.ForMathlib.Probability.IsTwoSmooth.measureReal_sup_norm_ge_le_exp_prod`,
  `Cslib.ForMathlib.Probability.IsTwoSmooth.measureReal_sup_norm_ge_le_exp`: Theorem 3.1.
* `Cslib.ForMathlib.Probability.IsTwoSmooth.measureReal_sup_norm_ge_le_bernstein`: Theorem 3.3
  (corrected Bernstein denominator).
* `Cslib.ForMathlib.Probability.IsTwoSmooth.measureReal_sup_norm_ge_le_bennett`,
  `Cslib.ForMathlib.Probability.IsTwoSmooth.measureReal_sup_norm_ge_le_bennett_pow`: Theorem 3.4.
* `Cslib.ForMathlib.Probability.IsTwoSmooth.measureReal_sup_norm_ge_le_hoeffding`: Theorem 3.5.
* `Cslib.ForMathlib.Probability.lp_martingale_integral_norm_sq_le`,
  `Cslib.ForMathlib.Probability.lp_martingale_measureReal_sup_norm_ge_le_hoeffding`: `L^q`
  (`2 ≤ q`) martingale variance and Hoeffding specializations.
* `Cslib.ForMathlib.Probability.yurinskii_integral_exp_sub_mean_le`,
  `Cslib.ForMathlib.Probability.yurinskii_measureReal_abs_sub_ge_le_exp`,
  `Cslib.ForMathlib.Probability.yurinskii_measureReal_abs_sub_ge_le_bernstein`,
  `Cslib.ForMathlib.Probability.yurinskii_measureReal_abs_sub_ge_le_bennett`,
  `Cslib.ForMathlib.Probability.yurinskii_measureReal_abs_sub_ge_le_bennett_pow`,
  `Cslib.ForMathlib.Probability.yurinskii_measureReal_abs_sub_ge_le_hoeffding`: Yurinskii
  concentration bounds (Theorems 8.5–8.7 and Hoeffding) in separable Banach spaces.

## References

* [I. Pinelis, *Optimum bounds for the distributions of martingales in Banach spaces*][Pinelis1994],
  *The Annals of Probability* 22(4), 1679–1706 (1994), Sections 2–3, 5, and 8
  (with `arXiv:1208.2200v2` Lemma 5.2).
-/
