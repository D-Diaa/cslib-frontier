/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

import CslibFrontier.Languages.CombinatoryLogic.LambdaInterpretation

open Cslib Cslib.LambdaCalculus.LocallyNameless.Untyped

example : (SKI.S.toLambda : Term Empty).LC := SKI.toLambda_lc _

example : Relation.TransGen Term.FullBeta
    ((((SKI.S.toLambda : Term Nat).app (.fvar 0)).app (.fvar 1)).app (.fvar 2))
    (.app (.app (.fvar 0) (.fvar 2)) (.app (.fvar 1) (.fvar 2))) :=
  SKI.toLambda_S_app _ _ _ (.fvar _) (.fvar _) (.fvar _)

-- A normal SKI partial application can still contain a beta redex after interpretation.
example : Relation.Normal SKI.Red (SKI.app .K .I) := by
  rintro ⟨u, hu⟩
  cases hu with
  | red_head _ _ _ h => cases h
  | red_tail _ _ _ h => cases h

example : Term.FullBeta ((SKI.app .K .I).toLambda : Term Nat) (SKI.I.toLambda.abs) :=
  .base (.beta (SKI.toLambda_lc .K) (SKI.toLambda_lc .I))

-- Reduction inside an argument is also simulated by a nonempty beta sequence.
example : Relation.TransGen Term.FullBeta
    ((SKI.app .S (.app .I .K)).toLambda : Term Nat) ((SKI.app .S .K).toLambda) :=
  SKI.Red.toLambda (.red_tail _ _ _ (.red_I _))
