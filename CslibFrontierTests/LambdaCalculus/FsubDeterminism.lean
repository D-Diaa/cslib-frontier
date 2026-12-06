/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Fsub.Determinism

open Cslib LambdaCalculus.LocallyNameless.Fsub Term

example {t u v : Term Nat} (hu : Red t u) (hv : Red t v) : u = v :=
  Red.deterministic hu hv

example {t u v : Term Nat} (hu : Relation.ReflTransGen Red t u)
    (hv : Relation.ReflTransGen Red t v) (vu : u.Value) (vv : v.Value) : u = v :=
  Red.unique_value hu hv vu vv

-- An abstraction with a dangling type index is not a value.
example : ¬ Value (Var := Nat) (.abs (.bvar 0) (.bvar 0)) := by
  intro h
  cases h with
  | abs hc =>
    cases hc with
    | abs _ hty _ => cases hty
