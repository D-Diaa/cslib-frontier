module

import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Universes

open Cslib.LambdaCalculus.PureTypeSystem

example : Universes.specification.Functional := Universes.functional

example (i : Nat) : Typing Universes.specification [] (.sort i) (.sort (i + 1)) := .sort rfl

example (i : Nat) : Typing Universes.specification []
    (Universes.identity i) (Universes.identityType i) := Universes.identity_typing i

-- Raising includes level zero and preserves the complete term and type annotations.
example (k : Nat) : Typing Universes.specification []
    ((Universes.identity 0).mapSorts (· + k))
    ((Universes.identityType 0).mapSorts (· + k)) :=
  Universes.raise_typing k (Universes.identity_typing 0)

-- The hierarchy is strictly predicative; there is no type-in-type axiom.
example (i : Nat) : ¬ Universes.specification.axioms i i := by
  simp [Universes.specification]
