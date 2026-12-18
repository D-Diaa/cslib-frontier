/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.AlgebraicGeometry.HilbertSamuel.HilbertSerre
public import CslibFrontier.Foundations.AlgebraicGeometry.HilbertSamuel.GradedMultiplicity
public import CslibFrontier.Foundations.AlgebraicGeometry.HilbertSamuel.AssociatedGraded
public import CslibFrontier.Foundations.AlgebraicGeometry.HilbertSamuel.KrullDimension

/-!
# Hilbert–Serre Theorem, Hilbert–Samuel Polynomials, Graded Multiplicity, and Bézout Degree

Umbrella module re-exporting the pure-algebraic development (`assert_not_exists Real`,
`assert_not_exists Complex`) in `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel`, split across
four dependency-ordered submodules:

* `CslibFrontier.Foundations.AlgebraicGeometry.HilbertSamuel.HilbertSerre`: graded lengths
  `gradedLength`, formal Poincaré series `poincareSeries`, induced gradings on homogeneous
  submodules and quotients (`homogSubmodulePiece`, `homogQuotPiece`), finite-length pieces
  (`finite_gradedPiece`), and the Hilbert–Serre theorem (`hilbert_serre_poincareSeries`,
  `hilbert_serre_of_finiteType`).
* `CslibFrontier.Foundations.AlgebraicGeometry.HilbertSamuel.GradedMultiplicity`: canonical pole
  order `hilbertPoleOrder`, numerator `hilbertNumerator`, multiplicity `hilbertMultiplicity`,
  graded Hilbert polynomial `gradedHilbertPoly`, exact-sequence additivity
  (`hilbertMultiplicity_add_of_exact`), and Bézout degree formulas
  (`hilbert_hypersurface_section_bezout`, `hilbert_complete_intersection_bezout`,
  `bezout_mvPolynomial_complete_intersection`, `bezout_mvPolynomial_complete_intersection_dim`).
* `CslibFrontier.Foundations.AlgebraicGeometry.HilbertSamuel.AssociatedGraded`: associated graded
  modules (`AssocGraded`, `assocGradedPiece`), Hilbert–Samuel function and polynomial
  (`hilbertSamuelFunc`, `hilbertSamuelPoly`, `samuelDim`, `samuelMultiplicity`), Artin–Rees
  stability, filtration independence (`hilbertSamuel_filtration_independence`), positivity
  (`samuelMultiplicity_pos_of_dim_pos`), and exactness additivity (`hilbertSamuel_add_of_exact`).
* `CslibFrontier.Foundations.AlgebraicGeometry.HilbertSamuel.KrullDimension`: regular-element
  dimension reduction (`samuelDim_quot_nonZeroDivisor_eq`) and the four-way
  Krull–Chevalley–Samuel dimension theorem (`krull_chevalley_samuel_dimension_theorem`).

## Main definitions

All public definitions from the four submodules above are re-exported unchanged in
`Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel`.

## Main results

All public theorems from the four submodules above are re-exported unchanged in
`Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel`.

## References

* M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra* [AtiyahMacdonald1969].
* H. Matsumura, *Commutative Ring Theory* [Matsumura1986].
* D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry* [Eisenbud1995].
* R. Hartshorne, *Algebraic Geometry* [Hartshorne1977].
-/

assert_not_exists Real
assert_not_exists Complex
