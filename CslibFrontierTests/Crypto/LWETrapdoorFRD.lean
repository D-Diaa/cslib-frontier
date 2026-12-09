/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.LWE.Trapdoor.FRD
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases

/-!
# Checked witnesses for full-rank-difference (FRD) tag encoding

Exercises `companionMod2`, `frdMatrix_zero`, `aeval_companionMod2`, `frdMatrix_sub_isUnit`, and
`frdMatrix_isUnit` for the irreducible quadratic `f = X ^ 2 + X + 1` over `ZMod 2` at width
`w = 10`, and checks that `w = 0` or a reducible polynomial `X ^ 2 + 1` falsifies the conclusion or
the irreducibility guard.
-/

set_option linter.privateModule false

open Cslib.Crypto.LWE.Trapdoor Polynomial

private theorem monic_X_sq_add_X_add_one : (X ^ 2 + X + 1 : (ZMod 2)[X]).Monic := by
  monicity!

private theorem natDegree_X_sq_add_X_add_one : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by
  compute_degree!

private theorem irreducible_X_sq_add_X_add_one : Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X]) := by
  refine irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [natDegree_X_sq_add_X_add_one]; decide
  · intro x
    simp only [IsRoot, eval_add, eval_pow, eval_X, eval_one]
    fin_cases x <;> decide

/-- `f = X ^ 2 + X + 1` annihilates `companionMod2 f 2`. -/
example :
    aeval (companionMod2 (X ^ 2 + X + 1 : (ZMod 2)[X]) 2) (X ^ 2 + X + 1 : (ZMod 2)[X]) = 0 :=
  aeval_companionMod2 monic_X_sq_add_X_add_one natDegree_X_sq_add_X_add_one

/-- For `n = 2`, `f = X ^ 2 + X + 1`, `w = 10`, every pair of distinct tags has invertible FRD
difference, and every nonzero tag is invertible. -/
example :
    (∀ u v : Fin 2 → ZMod 2, u ≠ v →
      IsUnit (frdMatrix 10 (X ^ 2 + X + 1) u - frdMatrix 10 (X ^ 2 + X + 1) v)) ∧
    (∀ u : Fin 2 → ZMod 2, u ≠ 0 → IsUnit (frdMatrix 10 (X ^ 2 + X + 1) u)) :=
  ⟨fun _ _ huv => frdMatrix_sub_isUnit (by norm_num) monic_X_sq_add_X_add_one
      irreducible_X_sq_add_X_add_one natDegree_X_sq_add_X_add_one huv,
   fun _ hu => frdMatrix_isUnit (by norm_num) monic_X_sq_add_X_add_one
      irreducible_X_sq_add_X_add_one natDegree_X_sq_add_X_add_one hu⟩

/-- The zero tag maps to `0`, and `X ^ 2 + 1 = (X + 1) ^ 2` is not irreducible over `ZMod 2` (it
has root `1`, so irreducibility is essential for the FRD unit property). -/
example :
    frdMatrix 10 (X ^ 2 + X + 1) (0 : Fin 2 → ZMod 2) = 0 ∧
      ¬ Irreducible (X ^ 2 + 1 : (ZMod 2)[X]) := by
  refine ⟨frdMatrix_zero, fun h => ?_⟩
  have hfac : (X ^ 2 + 1 : (ZMod 2)[X]) = (X + 1) * (X + 1) := by
    have h2 : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
    calc (X ^ 2 + 1 : (ZMod 2)[X]) = X ^ 2 + 2 * X + 1 := by rw [h2, zero_mul, add_zero]
      _ = (X + 1) * (X + 1) := by ring
  rcases h.isUnit_or_isUnit hfac with hu | hu <;>
    exact Polynomial.not_isUnit_X_add_C 1 hu
