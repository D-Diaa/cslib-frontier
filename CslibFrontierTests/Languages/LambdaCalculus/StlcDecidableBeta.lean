module

import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.DecidableBeta
meta import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.DecidableBeta

-- This ordinary-import test module intentionally exports no fixture declarations.
set_option linter.privateModule false
-- Runtime assertions below deliberately execute the verified algorithms.
set_option linter.hashCommand false

open Cslib Cslib.LambdaCalculus.LocallyNameless
open Untyped Term Stlc

private def atom : Ty Unit := .base ()

private theorem variable_typing (x : Nat) :
    Typing [⟨x, atom⟩] (.fvar x) atom :=
  .var (by simp [Context.haswellformed_def]) (by simp)

private theorem identity_typing (Γ : Context Nat (Ty Unit)) (hΓ : HasWellFormed.wf Γ) :
    Typing Γ (.abs (.bvar 0)) (.arrow atom atom) := by
  refine .abs Γ.dom ?_
  intro x hx
  change Typing (⟨x, atom⟩ :: Γ) (.fvar x) atom
  refine .var ?_ (by simp)
  rw [Context.haswellformed_def, List.nodupKeys_cons]
  exact ⟨by simpa [Context.dom] using hx, hΓ⟩

private theorem redex_typing (x : Nat) :
    Typing [⟨x, atom⟩] (.app (.abs (.bvar 0)) (.fvar x)) atom :=
  .app (identity_typing _ (by simp [Context.haswellformed_def])) (variable_typing x)

private theorem beneath_binder_typing :
    Typing ([] : Context Nat (Ty Unit))
      (.abs (.app (.abs (.bvar 0)) (.bvar 0))) (.arrow atom atom) := by
  refine .abs ∅ ?_
  intro x _
  exact redex_typing x

-- The executable procedure contracts a root redex.
/-- info: true -/
#guard_msgs in
#eval (redex_typing 0).betaEquivalent (variable_typing 0)

-- Full normalization traverses below a binder and closes the fresh variable again.
/-- info: true -/
#guard_msgs in
#eval beneath_binder_typing.betaEquivalent
  (identity_typing [] (by simp [Context.haswellformed_def]))

-- Distinct normal variables are rejected, even when typed in different contexts.
/-- info: false -/
#guard_msgs in
#eval (variable_typing 0).betaEquivalent (variable_typing 1)

example : Typing [⟨0, atom⟩] (redex_typing 0).normalForm atom :=
  (redex_typing 0).normalForm_typing

example : Decidable (Relation.EqvGen FullBeta
    (.app (.abs (.bvar 0)) (.fvar (0 : Nat))) (.fvar 0)) :=
  (redex_typing 0).decidableBetaEquivalence (variable_typing 0)
