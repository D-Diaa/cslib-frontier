/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Richardson

/-!
# Tests for preconditioned Richardson iteration
-/

namespace CslibFrontierTests.Foundations.MatrixRichardson

open Matrix

/-- Test richardsonRight and richardsonLeft equivalence on concrete matrices. -/
example (A B : Matrix (Fin 1) (Fin 1) ℝ) (k : ℕ) :
    richardsonRight A B k = richardsonLeft A B k :=
  richardsonRight_eq_left A B k

/-- Test intervalProd self is 1. -/
example (M : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (a : ℕ) :
    intervalProd M a a = 1 :=
  intervalProd_self M a

end CslibFrontierTests.Foundations.MatrixRichardson
