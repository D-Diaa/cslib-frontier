/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Confluence

-- This ordinary-import test module intentionally exports no fixture declarations.
set_option linter.privateModule false

open Cslib.LambdaCalculus.PureTypeSystem

private def domain : Term Bool := .app (.lam (.sort false) (.bvar 0)) (.sort false)
private def peak : Term Bool := .app (.lam domain (.bvar 0)) (.bvar 4)
private def right : Term Bool := .app (.lam (.sort false) (.bvar 0)) (.bvar 4)

-- One branch contracts the root and erases the annotation; another reduces the annotation.
example : Relation.Join Red (.bvar 4) right := by
  have hroot : Red peak (.bvar 4) := .single (.beta _ _ _)
  have hannotation : Red peak right := .single (.appLeft (.lamDomain (.beta _ _ _)))
  exact beta_confluent hroot hannotation

-- Parallel contraction must reduce two copies of an argument created by substitution.
private def duplicate : Term Bool := .app (.bvar 0) (.bvar 0)
private def argument : Term Bool := .app (.lam (.sort false) (.bvar 0)) (.bvar 3)

example : Parallel (duplicate.instantiate argument) (.app (.bvar 3) (.bvar 3)) :=
  Parallel.instantiate (.refl duplicate) (.beta (.refl _) (.refl _))
