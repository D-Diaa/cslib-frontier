/-
Copyright (c) 2026 D-Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: D-Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Sobolev.FaberKrahn

/-!
# Faber–Krahn inequality

Result registry entry accompanying `Foundations/Analysis/Sobolev/FaberKrahn.lean`.
-/

open Cslib.ForMathlib.Analysis

register_result "faber-krahn-dirichlet-first-eigenvalue" where
  title := "Faber–Krahn inequality for the first Dirichlet Laplacian eigenvalue"
  topic := "spectral geometry"
  sources := [
    { paper := Krahn1925,
      theorem := "Theorem (eqs. (1)--(3), p. 97; eq. (17), p. 100)",
      locator := "Mathematische Annalen 94 (1925), pp. 97--100 (GDZ scan, SHA-256 0c6fe24d)" }
  ]
  theorems := [
    faber_krahn_dirichletFirstEig,
    faber_krahn_rayleigh_le,
    faber_krahn_dirichletFirstEig_of_open
  ]
  review := .recorded
  scope := "Proves the weak n-dimensional (1 <= n) Faber--Krahn inequality for \
    dirichletFirstEig over arbitrary sets Omega in EuclideanSpace Real (Fin n) with nonempty \
    interior and Lebesgue volume at most that of Metric.ball 0 R. Comparison to Krahn's papers: \
    Krahn1925 proves only the planar 2D case (n = 2, piecewise-analytic domains, with strict \
    inequality for non-disks via eqs. (1)--(3) p. 97 and eq. (17) p. 100), whereas Krahn's 1926 \
    sequel (Krahn1926, Acta Comm. Univ. Dorpatensis A IX) treats higher dimensions n >= 3. Here \
    two-point polarization covers all 1 <= n uniformly, extending to n = 1 (where Metric.ball 0 R \
    is (-R, R) of length 2*R) and to arbitrary sets Omega rather than smooth-boundary domains by \
    defining dirichletFirstEig Omega via the infimum of Rayleigh quotients over smooth compactly \
    supported functions with tsupport f subseteq Omega (using nonempty interior only to ensure a \
    nonzero test bump via dirichletFirstEig_set_nonempty, avoiding Real.sInf empty = 0). Strict \
    equality characterization on non-ball domains and H_0^1 eigenfunction attainment are outside \
    this scope."
