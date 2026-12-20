/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.NumberTheory.DirichletL.TrigonometricPositivity
public import CslibFrontier.Foundations.NumberTheory.DirichletL.StripBounds
public import CslibFrontier.Foundations.NumberTheory.DirichletL.LandauLogDeriv
public import CslibFrontier.Foundations.NumberTheory.DirichletL.ZeroFreeRegion
public import CslibFrontier.Foundations.NumberTheory.DirichletL.LandauLowerBound

/-!
# Zero-Free Regions, Exceptional-Zero Uniqueness, and `L(1, χ)` Lower Bounds

Umbrella module re-exporting the Dirichlet `L`-function zero-free region and Landau exceptional-zero
package:

* `CslibFrontier.Foundations.NumberTheory.DirichletL.TrigonometricPositivity`: von Mangoldt
  Dirichlet series, cosine-polynomial positivity (`-L'/L` and `log ‖L‖`), and Stechkin's
  complex-pole inequalities;
* `CslibFrontier.Foundations.NumberTheory.DirichletL.StripBounds`: first-order Euler–Maclaurin
  bounds for `hurwitzZeta` and `LFunctionTrivChar₁`, Pólya–Vinogradov / Abel summation strip
  bounds for `LFunction χ`, and reference-line lower bounds at `σ = 3 / 2`;
* `CslibFrontier.Foundations.NumberTheory.DirichletL.LandauLogDeriv`: Landau's local
  logarithmic-derivative lemma via Blaschke/Hadamard factorization and Borel–Carathéodory;
* `CslibFrontier.Foundations.NumberTheory.DirichletL.ZeroFreeRegion`: explicit zero-free region for
  `LFunction χ`, Landau's exceptional-zero uniqueness and simplicity theorem, the Landau–Page
  two-primitive-quadratic-characters theorem, and `O((log (N * (|t| + 2))) ^ 2)` bounds for
  `‖-L'/L(s, χ)‖`;
* `CslibFrontier.Foundations.NumberTheory.DirichletL.LandauLowerBound`: Landau's effective `L(1, χ)`
  lower bound and the Landau–Page two-character `L(1, χ)` lower bound.
-/
