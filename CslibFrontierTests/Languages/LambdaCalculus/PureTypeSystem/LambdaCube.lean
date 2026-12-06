module

import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.LambdaCube

open Cslib.LambdaCalculus.PureTypeSystem

-- The same derivation works at all eight feature combinations.
example (C : Cube) : Typing C.specification [.sort .star] Cube.identity Cube.identityType :=
  Cube.identity_typing C

example (C : Cube) : C.specification.Functional := C.functional

-- System F: polymorphism enabled, dependency and type operators disabled.
example : Typing (Cube.specification ⟨true, false, false⟩) []
    Cube.polymorphicIdentity Cube.polymorphicIdentityType :=
  Cube.polymorphicIdentity_typing _ rfl

-- The simply typed corner does not admit the impredicative formation rule.
example : ¬ (Cube.specification ⟨false, false, false⟩).rule .box .star .star := by
  simp [Cube.specification]

-- Any corner embeds into the calculus of constructions.
example {C : Cube} {Γ : List (Term CubeSort)} {t A : Term CubeSort}
    (h : Typing C.specification Γ t A) :
    Typing (Cube.specification ⟨true, true, true⟩) Γ t A :=
  Cube.typing_mono (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) h
