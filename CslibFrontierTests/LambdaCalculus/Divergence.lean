/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Untyped.Divergence

open Cslib LambdaCalculus.LocallyNameless Untyped Term

example : FullBeta (omega : Term Nat) omega := omega_step

example (Γ : Context Nat (Stlc.Ty Unit)) (τ : Stlc.Ty Unit) :
    ¬ Stlc.Typing Γ omega τ := not_typing_omega Γ τ

example : ∃ t : Term Nat, Relation.Normalizable FullBeta t ∧ ¬ Relation.SN FullBeta t :=
  exists_normalizable_not_sn
