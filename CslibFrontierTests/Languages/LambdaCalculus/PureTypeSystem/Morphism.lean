module

import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Morphism

-- This ordinary-import test module intentionally exports no fixture declarations.
set_option linter.privateModule false

open Cslib.LambdaCalculus.PureTypeSystem

private def allSorts (S : Type) : Specification S where
  axioms _ _ := True
  rule _ _ _ := True

-- A sort translation need not be injective: both Boolean sorts may collapse to Unit.
example {Γ : List (Term Bool)} {t A : Term Bool} (h : Typing (allSorts Bool) Γ t A) :
    Typing (allSorts Unit) (Γ.map (Term.mapSorts (fun _ => ())))
      (t.mapSorts (fun _ => ())) (A.mapSorts (fun _ => ())) :=
  h.map
    { sortMap := fun _ => ()
      map_axioms := fun _ => trivial
      map_rule := fun _ => trivial }

-- This instance has an actual source derivation, so the transport is non-vacuous.
example : Typing (allSorts Unit) [] (.sort ()) (.sort ()) :=
  (Typing.sort (P := allSorts Bool) (s := false) (t := true) trivial).map
    { sortMap := fun _ => ()
      map_axioms := fun _ => trivial
      map_rule := fun _ => trivial }

example {S T : Type} (f : S → T) (A t a : Term S) :
    Beta ((Term.app (.lam A t) a).mapSorts f) ((t.instantiate a).mapSorts f) :=
  (Beta.beta A t a).mapSorts f
