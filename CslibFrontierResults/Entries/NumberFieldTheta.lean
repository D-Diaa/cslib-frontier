/-
Copyright (c) 2026 Axiom Math, The FLT Project, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math, The FLT Project, Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.NumberTheory.NumberFieldTheta.CenteredTheta
import CslibFrontier.Foundations.NumberTheory.NumberFieldTheta.TraceIdealDuality
import CslibFrontier.Foundations.NumberTheory.NumberFieldTheta.UnitFundamentalDomain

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
    covolume_euclideanIdealLattice
  ]
  review := .recorded
  scope := "Formalizes Hecke1917Zeta §1 (crediting Landsberg 1898) for an arbitrary number \
    field K and nonzero fractional ideal unit I: embeds K into mixedEmbedding.euclidean.mixedSpace \
    K via traceEmbedding so inner ℝ (traceEmbedding K x) (traceConjugation K (traceEmbedding K \
    y)) = Algebra.trace ℚ K (x * y), and proves that the inner-product dual lattice of \
    traceIdealLattice K I equals conjugateTraceIdealLattice K (traceDualIdealUnit K I), supported \
    by traceDualIdealUnit in TraceDualIdeal.lean (I* = 1* · I⁻¹ and absNorm I* = |d_K|⁻¹ \
    N(I)⁻¹). Does not formalize Ray class characters or L-series functional equations."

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
    covolume_shapeIdealLattice_mixedThetaShape
  ]
  review := .recorded
  scope := "Formalizes Hecke's centered fractional-ideal theta series mixedRadialTheta K I t u \
    and its angular average mixedAngularAverage K I t over unitAngularParamSet K = [0, 1)^{r₁ + \
    r₂ - 1} for arbitrary number fields K of signature (r₁, r₂), proving the covolume \
    normalization ZLattice.covolume (shapeIdealLattice K I (mixedThetaShape K I t u) _) = t and \
    the transformation formula mixedRadialTheta K I (1 / t) u = t * mixedRadialTheta K I* t (-u) \
    (and its angularly averaged counterpart) via fractionalShapeIdealTheta_poissonSummation in \
    FractionalIdealShapeLattice.lean bridged from ZLattice.gaussianMass_zero_poisson_eq in \
    GaussianLattice.lean. Does not include Ray class characters, Mellin-transform completed \
    Dedekind zeta or Hecke L-function integrals, meromorphic continuation, or the L-function \
    functional equation."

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
    setIntegral_expMapBasis_image
  ]
  review := .recorded
  scope := "Formalizes the CFT-free fundamental-domain unfolding of integrable functions over \
    mixedEmbedding.realSpace K as a tsum of integrals over the infinite unit slab \
    unitFundamentalParamSet K = ℝ × [0, 1)^{r₁ + r₂ - 1}, Bochner change of variables along \
    expMapBasis, and the explicit bijection (𝓞 K)ˣ ≃ torsion K × ({w // w ≠ w₀} → ℤ), together \
    with radial-angular Fubini disintegration in UnitSlabIntegration.lean and nonzero ideal \
    element decomposition idealSet K J × unitShiftIndex K ≃ nonzeroIdealElement K J in \
    IdealElementDecomposition.lean. Does not assemble the Mellin-transform Dedekind zeta \
    representation."
