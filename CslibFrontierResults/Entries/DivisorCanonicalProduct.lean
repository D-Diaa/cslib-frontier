/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Complex.DivisorCanonicalProduct
import CslibFrontier.Foundations.Analysis.Complex.DivisorQuotient

/-!
# Collected results: divisor-indexed canonical products and local quotient multiplicity
-/

register_result "divisor-canonical-product" where
  title := "Divisor-indexed Weierstrass canonical products: convergence, zero set, and \
    logarithmic derivative"
  topic := "complex analysis"
  sources := [
    { paper := Hadamard1893,
      theorem := "§1 eq. (1) and Part II §28 eq. (35) (canonical-product construction and \
        convergence under inverse-power summability; intermediate layer, not full Hadamard \
        factorization)",
      locator := "J. Math. Pures Appl. (4) 9 (1893), §1 eq. (1) p. 171 (PDF p. 2) and Part II \
        §28 eq. (35) pp. 202–204 (PDF pp. 33–35)" }
  ]
  theorems := [
    Cslib.ForMathlib.Complex.hasProdLocallyUniformlyOn_divisorCanonicalProduct,
    Cslib.ForMathlib.Complex.differentiable_divisorCanonicalProduct,
    Cslib.ForMathlib.Complex.divisorCanonicalProduct_eq_zero_iff,
    Cslib.ForMathlib.Complex.logDeriv_divisorCanonicalProduct_eq_tsum
  ]
  corollaries := [
    Cslib.ForMathlib.Complex.hasProdUniformlyOn_divisorCanonicalProduct,
    Cslib.ForMathlib.Complex.summable_logDerivTerms_divisorZeroIndex₀,
    Cslib.ForMathlib.Complex.logDeriv_divisorCanonicalProduct_one_eq_tsum
  ]
  review := .recorded
  reviewNote := "Primary source Hadamard1893 (NUMDAM scan JMPA_1893_4_9__171_0, 46 pp., \
    2,163,207 bytes, SHA-256 572bc10ad6861735733f3ab13c50e9321d584660088d49d0017b0a1d42c64312, \
    where printed p. 171 is PDF p. 2) inspected firsthand on 2026-12-18 UTC via extracted text \
    and rendered PDF pages 2 and 33–35 (printed pp. 171 and 202–204): §1 eq. (1) on p. 171 \
    displays F(x) = e^{G(x)} prod_{p=1}^infty (1 - x / xi_p) e^{Q_p(x)}; Part II §28 eq. (35) \
    on pp. 202–204 assumes convergence of sum 1 / rho_p^{E+1} and forms Phi(x) = prod \
    (1 - x / x_p) e^{Q_E(x / x_p)} over the successive roots with Q_E(z) = z/1 + z^2/2 + ... + \
    z^E/E. Adapted from AlexKontorovich/PrimeNumberTheoremAnd commit \
    471f10c8164d59ed782680c5cd5d884e632e43c9 (Apache-2.0, Copyright 2026 Matteo Cipollina). \
    Awaits independent non-author whole review and source check."
  scope := "Intermediate building block toward finite-order Hadamard factorization, NOT the full \
    factorization theorem (which remains open in separate follow-up modules). For any f : ℂ → ℂ, \
    U : Set ℂ, and genus m : ℕ, DivisorZeroIndex₀ f U models nonzero points z ≠ 0 paired with \
    multiplicity counters 0 ≤ idx < (MeromorphicOn.divisor f U z).toNat, and \
    divisorCanonicalProduct m f U z forms prod' E_m(z / p.val). Under caller-supplied \
    Summable (fun p => ‖p.val‖⁻¹ ^ (m + 1)), proves compact and locally uniform convergence on ℂ, \
    entireness, zero-set characterization, and general-genus plus genus-one logarithmic-derivative \
    series away from indexed zeros (arbitrary U : Set ℂ is supported directly because summability \
    already implies ‖p.val‖ → ∞ along Filter.cofinite)."

register_result "divisor-canonical-product-quotient" where
  title := "Fiber-complement splitting, removable quotient extension, and exact zero \
    multiplicities for divisor canonical products"
  topic := "complex analysis"
  sources := [
    { paper := Hadamard1893,
      theorem := "Part II §28 eq. (35) and §32 (multiplicity-matching canonical product supporting \
        the zero-free quotient F / Phi; intermediate layer, not the global quotient F / Phi)",
      locator := "J. Math. Pures Appl. (4) 9 (1893), Part II §28 eq. (35) pp. 203–204 \
        (PDF pp. 34–35) and Part II §32 pp. 208–209 (PDF pp. 39–40)" }
  ]
  theorems := [
    Cslib.ForMathlib.Complex.divisorCanonicalProduct_eq_fiber_mul_complement,
    Cslib.ForMathlib.Complex.exists_differentiable_divisorCanonicalProduct_eq_pow_mul,
    Cslib.ForMathlib.Complex.differentiable_update_limUnder_divisorCanonicalProduct_div_pow,
    Cslib.ForMathlib.Complex.analyticOrderAt_divisorCanonicalProduct_eq
  ]
  corollaries := [
    Cslib.ForMathlib.Complex.analyticOrderAt_divisorCanonicalProduct,
    Cslib.ForMathlib.Complex.analyticOrderNatAt_divisorCanonicalProduct_eq_analyticOrderNatAt,
    Cslib.ForMathlib.Complex.tendstoLocallyUniformlyOn_divisorPartialProduct_div_pow_sub,
    Cslib.ForMathlib.Complex.limUnder_divisorCanonicalProduct_div_pow_ne_zero,
    Cslib.ForMathlib.Complex.no_zero_on_sphere_of_forall_val_norm_ne
  ]
  review := .recorded
  reviewNote := "Primary source Hadamard1893 (NUMDAM scan JMPA_1893_4_9__171_0, 46 pp., \
    2,163,207 bytes, SHA-256 572bc10ad6861735733f3ab13c50e9321d584660088d49d0017b0a1d42c64312, \
    where printed p. 171 is PDF p. 2) inspected firsthand on 2026-12-18 UTC via extracted text \
    and rendered PDF pages 34–35 and 38–40 (printed pp. 203–204 and 207–209): Part II §28 p. 204 \
    states F(x) equals Phi(x) times a zero-free factor e^{G(x)}, and Part II §§31–33 follow on \
    pp. 207–209 (the flat-topped 1893 JMPA numeral 3 confirms §32 on pp. 208–209 after §31 on \
    p. 207), where F / Phi is bounded. Adapted from AlexKontorovich/PrimeNumberTheoremAnd commit \
    471f10c8164d59ed782680c5cd5d884e632e43c9 (Apache-2.0, Copyright 2026 Matteo Cipollina), \
    with multiplicity and removable-singularity proofs simplified via global fiber-complement \
    factorization. Awaits independent non-author whole review and source check."
  scope := "Intermediate building block supplying the exact local zero-order and \
    removable-quotient properties of divisorCanonicalProduct m f U, NOT constructing the global \
    zero-free quotient F / (z ^ ord₀ * Phi) (deferred to a follow-up module). For any f : ℂ → ℂ, \
    U : Set ℂ, m : ℕ, and z₀ : ℂ under Summable (fun p => ‖p.val‖⁻¹ ^ (m + 1)), splits \
    divisorCanonicalProduct into its finite fiber product over z₀ and its complement canonical \
    product, establishes the global entire factorization (z - z₀) ^ k * (complement * u) with \
    u z₀ ≠ 0, proves locally uniform partial-product quotient convergence on {z₀}ᶜ, shows \
    Function.update of the quotient at z₀ by its punctured limit is entire and nonzero at z₀, \
    gives analyticOrderAt (divisorCanonicalProduct m f U) z₀ = (divisorFiber f U z₀).card \
    (note DivisorZeroIndex₀ uses .toNat, dropping negative divisor orders at meromorphic poles), \
    matches analyticOrderAt with f under AnalyticOnNhd ℂ f U at every z₀ ∈ U \\ {0} where \
    analyticOrderAt f z₀ ≠ ⊤ (with analyticOrderNatAt equality noted to map ⊤ to 0), and \
    gives sphere zero-avoidance for nontrivial entire functions."
