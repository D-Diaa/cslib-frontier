/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (client and boundary tests for non-commutative det/perm lower bounds)

import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.DetPermLowerBound
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Client and boundary tests for `DetPermLowerBound`

Verifies:
* Tight boundary witnesses at `n = 1` (`Formula.input 0`, `leafSize = 1`, `size = 0`, matching
  `2 ^ 1 ≤ leafSize + 1` and `2 ^ 1 ≤ size + 2`) and `n = 1, m = 1` (`x₀ * x₀` for `palindrome`,
  matching `1 ^ 1 + 1 ≤ leafSize` and `1 ^ 1 ≤ size`).
* Explicit `2 × 2` non-commutative formulas for `cayleyDeterminant ℚ 2` and
  `noncommPermanent (ZMod 2) 2`, plus compilation to general ABPs via `Formula.exists_labelledBP`.
* Concrete quantitative instantiations over `ℚ`, `ZMod 2`, and `ZMod 3` for layered ABPs, general
  ABPs, and non-commutative formulas.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.NoncommDetPermLowerBound

open FreeAlgebra Cslib.BranchingPrograms Cslib.Circuits Cslib.Circuits.Arithmetic

private local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
private local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-! ### 1. Tight boundary witnesses at `n = 1` and `m = 1` -/

example :
    (Formula.input 0 : Formula (arithSignature ℚ) (1 * 1)).noncommPolynomial =
      noncommPermanent ℚ 1 := by
  simp [Formula.noncommPolynomial, noncommPermanent, FreeMonoid.ofFn, finProdFinEquiv]

example :
    (Formula.gate₂ .mul rfl (.input 0) (.input 0) :
        Formula (arithSignature ℚ) 1).noncommPolynomial =
      palindrome ℚ (Fin 1) 1 := by
  rw [palindrome_succ, palindrome_zero]
  simp [Formula.noncommPolynomial, Formula.gate₂, arithInterpretationWith]

/-! ### 2. Explicit `2 × 2` formulas for `cayleyDeterminant` and `noncommPermanent` -/

private def det2Formula : Formula (arithSignature ℚ) (2 * 2) :=
  Formula.gate₂ .add rfl
    (Formula.gate₂ .mul rfl (.input 0) (.input 3))
    (Formula.gate₂ .mul rfl (.gate (.const (-1 : ℚ)) Fin.elim0)
      (Formula.gate₂ .mul rfl (.input 1) (.input 2)))

private def perm2FormulaMod2 : Formula (arithSignature (ZMod 2)) (2 * 2) :=
  Formula.gate₂ .add rfl
    (Formula.gate₂ .mul rfl (.input 0) (.input 3))
    (Formula.gate₂ .mul rfl (.input 1) (.input 2))

example : det2Formula.leafSize = 4 ∧ perm2FormulaMod2.leafSize = 4 := ⟨by decide, by decide⟩

private theorem sum_perm_fin2 {M : Type*} [AddCommMonoid M] (f : Equiv.Perm (Fin 2) → M) :
    ∑ σ : Equiv.Perm (Fin 2), f σ = f 1 + f (Equiv.swap 0 1) := by
  have huniv :
      (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h : σ 0 = 0
    · left
      refine Equiv.ext fun i => ?_
      fin_cases i
      · exact h
      · have hne : σ 1 ≠ 0 := fun h1 => by have := σ.injective (h1.trans h.symm); contradiction
        have h1 : σ 1 = 1 := by omega
        exact h1
    · right
      refine Equiv.ext fun i => ?_
      fin_cases i
      · have h1 : σ 0 = 1 := by omega
        simpa [Equiv.swap_apply_left] using h1
      · have h1 : σ 0 = 1 := by omega
        have hne : σ 1 ≠ 1 := fun h2 => by have := σ.injective (h2.trans h1.symm); contradiction
        have h0 : σ 1 = 0 := by omega
        simpa [Equiv.swap_apply_right] using h0
  rw [huniv, Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1)]

private theorem lift_perm_fin2_id (K : Type*) [CommSemiring K] :
    FreeMonoid.lift (ι K)
        (FreeMonoid.ofFn fun i : Fin 2 => finProdFinEquiv (i, (1 : Equiv.Perm (Fin 2)) i)) =
      ι K (0 : Fin 4) * ι K (3 : Fin 4) := by
  simp [FreeMonoid.ofFn, List.ofFn_succ, finProdFinEquiv]

private theorem lift_perm_fin2_swap (K : Type*) [CommSemiring K] :
    FreeMonoid.lift (ι K)
        (FreeMonoid.ofFn fun i : Fin 2 =>
          finProdFinEquiv (i, (Equiv.swap (0 : Fin 2) 1) i)) =
      ι K (1 : Fin 4) * ι K (2 : Fin 4) := by
  simp [FreeMonoid.ofFn, List.ofFn_succ, finProdFinEquiv]

example : det2Formula.noncommPolynomial = cayleyDeterminant ℚ 2 := by
  rw [cayleyDeterminant, sum_perm_fin2, lift_perm_fin2_id, lift_perm_fin2_swap]
  have hswap : Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) = -1 :=
    Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)
  rw [map_one, hswap]
  simp [det2Formula, Formula.noncommPolynomial, Formula.gate₂, arithInterpretationWith,
    Algebra.algebraMap_eq_smul_one]

example : perm2FormulaMod2.noncommPolynomial = noncommPermanent (ZMod 2) 2 := by
  rw [noncommPermanent, sum_perm_fin2, lift_perm_fin2_id, lift_perm_fin2_swap]
  simp [perm2FormulaMod2, Formula.noncommPolynomial, Formula.gate₂, arithInterpretationWith]

example :
    ∃ s ≤ 5, ∃ P : LabelledBP (NoncommAffineForm ℚ (Fin (2 * 2))) s,
      P.value NoncommAffineForm.value = det2Formula.noncommPolynomial := by
  obtain ⟨s, hs, P, hP⟩ := det2Formula.exists_labelledBP
  have hleaf : det2Formula.leafSize = 4 := by decide
  exact ⟨s, by omega, P, hP⟩

/-! ### 3. Concrete all-field instantiations over `ℚ`, `ZMod 2`, and `ZMod 3` -/

example :
    IsLeast
      { s : ℕ | ∃ A : NoncommABP (ZMod 2) (Fin (10 * 10)) 10,
        A.polynomial = cayleyDeterminant (ZMod 2) 10 ∧ A.size = s } 1024 :=
  NoncommABP.isLeast_size_cayleyDeterminant (ZMod 2) (n := 10) (by decide)

example :
    IsLeast
      { s : ℕ | ∃ P : LabelledBP (NoncommAffineForm (ZMod 2) (Fin (10 * 10))) s,
        P.value NoncommAffineForm.value = cayleyDeterminant (ZMod 2) 10 } 1024 :=
  LabelledBP.isLeast_nodes_cayleyDeterminant (ZMod 2) (n := 10) (by decide)

example (F : Formula (arithSignature ℚ) (10 * 10))
    (hF : F.noncommPolynomial = cayleyDeterminant ℚ 10) :
    1023 ≤ F.leafSize ∧ 1022 ≤ F.size := by
  have h1 := F.two_pow_le_leafSize_add_one_cayleyDeterminant (n := 10) (by decide) hF
  have h2 := F.two_pow_le_size_add_two_cayleyDeterminant (n := 10) (by decide) hF
  omega

example (F : Formula (arithSignature (ZMod 3)) (10 * 10))
    (hF : F.noncommPolynomial = noncommPermanent (ZMod 3) 10) :
    1023 ≤ F.leafSize ∧ 1022 ≤ F.size := by
  have h1 := F.two_pow_le_leafSize_add_one_noncommPermanent (n := 10) (by decide) hF
  have h2 := F.two_pow_le_size_add_two_noncommPermanent (n := 10) (by decide) hF
  omega

example (F : Formula (arithSignature (ZMod 2)) 3)
    (hF : F.noncommPolynomial = palindrome (ZMod 2) (Fin 3) 4) :
    82 ≤ F.leafSize ∧ 81 ≤ F.size :=
  ⟨F.pow_add_one_le_leafSize_palindrome (m := 4) (by decide) (by decide) hF,
   F.pow_le_size_palindrome (m := 4) (by decide) hF⟩

example (F : Formula (arithSignature ℚ) 3)
    (hF : F.noncommPolynomial = doubled ℚ (Fin 3) 4) :
    82 ≤ F.leafSize ∧ 81 ≤ F.size :=
  ⟨F.pow_add_one_le_leafSize_doubled (m := 4) (by decide) (by decide) hF,
   F.pow_le_size_doubled (m := 4) (by decide) hF⟩

end CslibFrontierTests.NoncommDetPermLowerBound
