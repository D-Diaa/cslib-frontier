/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Conversion

open Cslib.LambdaCalculus.PureTypeSystem

example : ¬ Conv (Term.sort false) (.sort true) := by
  intro h
  cases conv_sort_iff.mp h

example : ¬ Conv (Term.sort false) (.pi (.sort false) (.bvar 0)) :=
  not_conv_sort_pi _ _ _

-- Domain conversion remains visible in the injectivity theorem for dependent products.
example : Conv
    (Term.pi (.app (.lam (.sort false) (.bvar 0)) (.sort true)) (.bvar 0))
    (.pi (.sort true) (.bvar 0)) :=
  conv_pi_iff.mpr ⟨.rel _ _ (.beta _ _ _), .refl _⟩
