module

import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.TypingScoping

open Cslib.LambdaCalculus.PureTypeSystem

-- An escaping variable in an annotation makes the entire lambda ill-scoped.
example : ¬ Term.Scoped 0 (.lam (.bvar 0) (.bvar 0) : Term Unit) := by
  intro h
  exact Nat.not_lt_zero 0 h.1

-- Every specification excludes a free variable in an empty-context derivation.
example {S : Type} (P : Specification S) (n : Nat) (A : Term S) :
    ¬ Typing P [] (.bvar n) A := by
  intro h
  exact Nat.not_lt_zero n h.scoped.1

example {S : Type} {P : Specification S} {t A : Term S}
    (h : Typing P [] t A) (σ : Nat → Term S) : t.subst σ = t ∧ A.subst σ = A :=
  h.closed_subst σ

-- A scoped term never depends on substitutions outside its actual scope.
example {S : Type} {n : Nat} {t : Term S} (ht : t.Scoped n)
    (σ τ : Nat → Term S) (h : ∀ k, k < n → σ k = τ k) :
    t.subst σ = t.subst τ := ht.subst_congr σ τ h
