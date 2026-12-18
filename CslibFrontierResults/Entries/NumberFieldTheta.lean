/-
Copyright (c) 2026 Axiom Math, The FLT Project, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math, The FLT Project, Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.NumberTheory.NumberFieldTheta.CenteredTheta
import CslibFrontier.Foundations.NumberTheory.NumberFieldTheta.FractionalIdealShapeLattice
import CslibFrontier.Foundations.NumberTheory.NumberFieldTheta.IdealElementDecomposition
import CslibFrontier.Foundations.NumberTheory.NumberFieldTheta.TraceDualIdeal
import CslibFrontier.Foundations.NumberTheory.NumberFieldTheta.TraceIdealDuality
import CslibFrontier.Foundations.NumberTheory.NumberFieldTheta.UnitFundamentalDomain
import CslibFrontier.Foundations.NumberTheory.NumberFieldTheta.UnitSlabIntegration

open Cslib.ForMathlib.NumberTheory.NumberFieldTheta

/-!
# Collected results: Hecke's number-field lattice theta series and Poisson transformation
-/

register_result "hecke-trace-ideal-lattice-duality" where
  title := "Trace-normalized fractional ideal lattice duality for arbitrary number fields"
  topic := "number theory"
  sources := [
    { paper := Hecke1917Zeta,
      theorem := "§1 (pp. 80–82, reciprocal ideal lattice basis and trace dual)",
      locator := "Nachr. Ges. Wiss. Göttingen, Math.-Phys. Kl. 1917, pp. 80–82" }
  ]
  theorems := [
    dualLattice_traceIdealLattice
  ]
  corollaries := [
    inner_traceEmbedding_traceConjugation,
    covolume_euclideanIdealLattice,
    coe_traceDualIdealUnit_eq_dual_one_mul_inv,
    absNorm_traceDualIdealUnit
  ]
  review := .recorded
  reviewNote := "Citations recorded from repo sources after firsthand page-by-page check of \
    GDZ PPN252457811_1917 LOG_0010 (SHA-256 \
    7b66c08d545ef02194e0843355baba2f6c012a6c8419461e8a37cf7f82c28f7e; §1 pp. 80–82). Prior \
    PR review 6414027583 at 75f0a213c16771370b9eb5f282ddbeb26de46bdd on 2026-12-18 \
    (https://github.com/cslib-community/cslib-frontier/pull/18136#pullrequestreview-6414027583) \
    requested changes without inspecting the GDZ PDF directly; subsequent edits anchored \
    TraceDualIdeal corollaries and clarified Dedekind zeta scope, awaiting fresh source \
    review."
  scope := "Formalizes Hecke1917Zeta §1 (crediting Landsberg 1898) for an arbitrary number \
    field K and nonzero fractional ideal unit I: embeds K into mixedEmbedding.euclidean.mixedSpace \
    K via traceEmbedding so inner ℝ (traceEmbedding K x) (traceConjugation K (traceEmbedding K \
    y)) = Algebra.trace ℚ K (x * y), and proves that the inner-product dual lattice of \
    traceIdealLattice K I equals conjugateTraceIdealLattice K (traceDualIdealUnit K I), supported \
    by traceDualIdealUnit in TraceDualIdeal.lean (I* = 1* · I⁻¹ and absNorm I* = |d_K|⁻¹ \
    N(I)⁻¹). Hecke1917Zeta treats the Dedekind zeta function ζ_K(s) (ray-class and \
    Grössencharakter L-series appeared in Hecke's subsequent papers); this entry does not \
    formalize ζ_K(s) Mellin integrals, meromorphic continuation, or the functional equation."

register_result "hecke-number-field-theta-poisson" where
  title := "Hecke's centered fractional-ideal lattice theta series and Poisson transformation"
  topic := "number theory"
  sources := [
    { paper := Hecke1917Zeta,
      theorem := "§2 eq. (3) (pp. 82–84) and §3 (pp. 86–87)",
      locator := "Nachr. Ges. Wiss. Göttingen, Math.-Phys. Kl. 1917, pp. 82–87" }
  ]
  theorems := [
    mixedRadialTheta_poisson,
    mixedAngularAverage_poisson
  ]
  corollaries := [
    covolume_shapeIdealLattice_mixedThetaShape,
    fractionalShapeIdealTheta_poissonSummation,
    mixedRadialTheta_add_unitShift,
    integrableOn_mixedRadialTheta
  ]
  review := .recorded
  reviewNote := "Citations recorded from repo sources after firsthand page-by-page check of \
    GDZ PPN252457811_1917 LOG_0010 (SHA-256 \
    7b66c08d545ef02194e0843355baba2f6c012a6c8419461e8a37cf7f82c28f7e; §2 eq. (3) pp. 82–84 \
    and §3 pp. 84–87, incl. p. 87 v ↦ -v). Prior PR review 6414027583 at \
    75f0a213c16771370b9eb5f282ddbeb26de46bdd on 2026-12-18 \
    (https://github.com/cslib-community/cslib-frontier/pull/18136#pullrequestreview-6414027583) \
    requested changes without inspecting the GDZ PDF directly; subsequent edits closed \
    mixedAngularAverage_poisson and anchored fractionalShapeIdealTheta_poissonSummation, \
    awaiting fresh source review."
  scope := "Distinguishes §2 eq. (3) from §3 for arbitrary number fields K of signature (r₁, r₂): \
    for §2 eq. (3) (pp. 82–84), fractionalShapeIdealTheta_poissonSummation in \
    FractionalIdealShapeLattice.lean (bridged from ZLattice.gaussianMass_zero_poisson_eq in \
    GaussianLattice.lean) proves the Poisson identity under arbitrary nonzero place-wise scaling \
    q, and mixedRadialTheta_poisson specializes to covolume-t shapes \
    (covolume_shapeIdealLattice_mixedThetaShape) giving mixedRadialTheta K I (1 / t) u = t * \
    mixedRadialTheta K I* t (-u). For §3 (pp. 86–87), mixedRadialTheta_add_unitShift proves \
    unit-lattice periodicity, integrableOn_mixedRadialTheta proves Bochner integrability on \
    unitAngularParamSet K = [0, 1)^{r₁ + r₂ - 1}, and mixedAngularAverage_poisson closes \
    mixedAngularAverage K I (1 / t) = t * mixedAngularAverage K I* t. Hecke1917Zeta treats the \
    Dedekind zeta function ζ_K(s) (ray-class / Grössencharakter L-series appeared in Hecke's \
    subsequent papers); this entry does not formalize Mellin-transform completed ζ_K(s) integrals, \
    meromorphic continuation, or the functional equation."

register_result "hecke-unit-fundamental-domain-unfolding" where
  title := "Log-unit fundamental-domain integral unfolding and torsion-free unit decomposition"
  topic := "number theory"
  sources := [
    { paper := Hecke1917Zeta,
      theorem := "§3 (pp. 84–87, unit-lattice unfolding on ℝ × [0, 1)^{r₁ + r₂ - 1})",
      locator := "Nachr. Ges. Wiss. Göttingen, Math.-Phys. Kl. 1917, pp. 84–87" }
  ]
  theorems := [
    integral_eq_tsum_setIntegral_add_unitCoordinateShift,
    bijective_unitDecompositionMap
  ]
  corollaries := [
    setIntegral_expMapBasis_image,
    expMapBasis_add_unitCoordinateShift,
    setIntegral_unitFundamentalParamSet_eq_radialAngular,
    injective_idealElementDecompositionMap,
    surjective_idealElementDecompositionMap,
    idealElementDecompositionEquiv_apply
  ]
  review := .recorded
  reviewNote := "Citations recorded from repo sources after firsthand page-by-page check of \
    GDZ PPN252457811_1917 LOG_0010 (SHA-256 \
    7b66c08d545ef02194e0843355baba2f6c012a6c8419461e8a37cf7f82c28f7e; §3 pp. 84–87). Prior \
    PR review 6414027583 at 75f0a213c16771370b9eb5f282ddbeb26de46bdd on 2026-12-18 \
    (https://github.com/cslib-community/cslib-frontier/pull/18136#pullrequestreview-6414027583) \
    requested changes without inspecting the GDZ PDF directly; subsequent edits anchored \
    UnitSlabIntegration and IdealElementDecomposition theorems, fixed the equivalence \
    signature direction, and disclosed Mathlib provenance, awaiting fresh source review."
  scope := "Formalizes the CFT-free fundamental-domain unfolding of integrable functions over \
    mixedEmbedding.realSpace K as a tsum of integrals over the infinite unit slab \
    unitFundamentalParamSet K = ℝ × [0, 1)^{r₁ + r₂ - 1}, Bochner change of variables along \
    expMapBasis (setIntegral_expMapBasis_image), unit-shift action \
    (expMapBasis_add_unitCoordinateShift), and the explicit bijection torsion K × \
    ({w : InfinitePlace K // w ≠ w₀} → ℤ) ≃ (𝓞 K)ˣ (unitDecompositionEquiv, \
    bijective_unitDecompositionMap), together with radial-angular Fubini disintegration in \
    UnitSlabIntegration.lean (setIntegral_unitFundamentalParamSet_eq_radialAngular) and nonzero \
    ideal element decomposition idealSet K J × unitShiftIndex K ≃ nonzeroIdealElement K J via \
    idealElementDecompositionEquiv (injective_idealElementDecompositionMap, \
    surjective_idealElementDecompositionMap, idealElementDecompositionEquiv_apply in \
    IdealElementDecomposition.lean, where idealSet K J retains |torsion K| multiplicity). \
    Dirichlet's unit theorem (NumberField.Units.dirichletUnitTheorem.exist_unique_eq_mul_prod / \
    fundSystem) and the expMapBasis Jacobian \
    (NumberField.mixedEmbedding.fundamentalCone.abs_det_fderiv_expMapBasis) are inherited from \
    Mathlib rather than proved from [Hecke1917Zeta]. Does not assemble the Mellin-transform \
    ζ_K(s) integral representation."
