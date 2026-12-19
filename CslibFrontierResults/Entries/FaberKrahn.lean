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
  scope := "Proves the n-dimensional (1 <= n) weak Faber--Krahn inequality for the smooth \
    compactly supported Dirichlet Rayleigh quotient infimum dirichletFirstEig over arbitrary sets \
    Omega in EuclideanSpace Real (Fin n) with nonempty interior and Lebesgue volume at most that \
    of Metric.ball 0 R. The formal proof uses Brock--Solynin two-point polarization, \
    Arzela--Ascoli compactness, heat-kernel Fourier positivity, and ContDiffBump mollification \
    rather than Krahn's planar coarea/isoperimetric Schwarz-symmetrization argument \
    (pp. 98--100, piecewise-analytic planar curves); the strict equality characterization for \
    non-ball domains (Krahn1925 eq. (17), p. 100) is not formalized."
