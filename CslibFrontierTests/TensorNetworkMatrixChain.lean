/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.MatrixChain

/-! Tests for matrix chains with asymmetric matrices, a loop and an exterior bit. -/

set_option linter.privateModule false

namespace Cslib.Circuits.Frontier

private def matrices : OpenBitNetwork (Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℕ)
    Unit (Fin 2) Unit where
  src _ := 0
  tgt _ := 0
  site _ := 0
  tensor v α x i j :=
    if v = 0 then
      if !i 0 && j 0 && x () then (if α () then 3 else 2) else 0
    else if i 0 && !j 0 then 7 else 0
  tensor_congr v α β h := by
    by_cases hv : v = 0
    · subst v
      rw [show α = β from funext (fun _ => h () (.inl rfl))]
    · funext x i j
      simp [hv]
  exterior_congr v α x y h := by
    by_cases hv : v = 0
    · subst v
      rw [show x = y from funext (fun _ => h () rfl)]
    · funext i j
      simp [hv]

/-- The chain uses the off-diagonal entries in order. Summing out the old loop gives
`2 * 7 + 3 * 7` when the exterior bit is true. -/
example :
    (matrices.matrixChain (Equiv.refl _) (fun _ => false)).contraction (fun _ => true) = 35 := by
  decide

/-- The chain has the original exterior input. -/
example :
    (matrices.matrixChain (Equiv.refl _) (fun _ => false)).contraction (fun _ => false) = 0 := by
  decide

private def emptyMatrices :
    OpenBitNetwork (Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℕ) Empty (Fin 0) Empty where
  src := Empty.elim
  tgt := Empty.elim
  site := Empty.elim
  tensor := Fin.elim0
  tensor_congr v := Fin.elim0 v
  exterior_congr v := Fin.elim0 v

/-- With no stations, the product is the identity at the pinned index. -/
example :
    (emptyMatrices.matrixChain (Equiv.refl _) (fun _ => false)).contraction Empty.elim = 1 := by
  decide

end Cslib.Circuits.Frontier
