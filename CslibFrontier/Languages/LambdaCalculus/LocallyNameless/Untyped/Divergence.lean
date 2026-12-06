/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Stlc.StrongNorm

/-!
# Divergence and the distinction between normalization notions

The explicit closed term `omega = (λx. x x) (λx. x x)` reduces to itself. It is therefore not
strongly normalizing, and the existing strong normalization theorem excludes a simple typing
for it in every context.

Erasing this divergent argument with a constant function yields a weakly normalizing term
which still admits an infinite reduction. This witnesses the strict distinction between weak
and strong normalization using the library's full beta-reduction relation.

## Main results

* `not_sn_omega`: self-application has an infinite beta-reduction.
* `not_typing_omega`: no simple type can be assigned to `omega`, even in an open context.
* `exists_normalizable_not_sn`: weak normalization does not imply strong normalization.
-/

public section

namespace Cslib.LambdaCalculus.LocallyNameless.Untyped.Term

universe u v

variable {Var : Type u} [HasFresh Var]

private def selfApp : Term Var := (app (bvar 0) (bvar 0)).abs

/-- The looping term `(λx. x x) (λx. x x)`. -/
def omega : Term Var := app selfApp selfApp

private theorem selfApp_lc : (selfApp : Term Var).LC := by
  apply (lcAt_iff_LC _).mp
  rfl

/-- The looping term has no dangling bound indices. -/
theorem omega_lc : (omega : Term Var).LC := .app selfApp_lc selfApp_lc

/-- A beta contraction of `omega` returns exactly the same term. -/
theorem omega_step : FullBeta (omega : Term Var) omega := by
  simpa [omega, selfApp, open', openRec] using
    Xi.base (Beta.beta (selfApp_lc (Var := Var)) (selfApp_lc (Var := Var)))

/-- The explicit self-application loop is not strongly normalizing. -/
theorem not_sn_omega : ¬ Relation.SN FullBeta (omega : Term Var) := by
  intro h
  have impossible : ∀ t : Term Var, Relation.SN FullBeta t → t ≠ omega := by
    intro t ht
    induction ht with
    | intro t _ ih =>
      intro heq
      subst t
      exact ih omega omega_step rfl
  exact impossible omega h rfl

/-- The looping term has no simple typing in any context. -/
theorem not_typing_omega [DecidableEq Var] {Base : Type v}
    (Γ : Context Var (Stlc.Ty Base)) (τ : Stlc.Ty Base) : ¬ Stlc.Typing Γ omega τ := by
  intro h
  exact not_sn_omega (Stlc.strong_norm h)

/-- A term can have a beta-normal form while admitting infinite beta reductions. -/
theorem exists_normalizable_not_sn :
    ∃ t : Term Var, Relation.Normalizable FullBeta t ∧ ¬ Relation.SN FullBeta t := by
  let identity : Term Var := (bvar 0).abs
  let constant : Term Var := identity.abs
  have hconstant : constant.LC := by
    apply (lcAt_iff_LC _).mp
    rfl
  have identity_normal : Relation.Normal FullBeta identity := by
    rintro ⟨n, hn⟩
    change FullBeta (abs (bvar 0)) n at hn
    cases hn with
    | base h => cases h
    | abs L hs =>
      obtain ⟨x, hx⟩ := fresh_exists L
      have impossible := hs x hx
      simp only [open', openRec_bvar, ite_true] at impossible
      cases impossible with
      | base h => cases h
  refine ⟨constant.app omega, ⟨identity, ?_, identity_normal⟩, ?_⟩
  · apply Relation.ReflTransGen.single
    simpa [constant, identity, open', openRec] using Xi.base (Beta.beta hconstant omega_lc)
  · intro h
    exact not_sn_omega (sn_app_right constant omega hconstant h)

end Cslib.LambdaCalculus.LocallyNameless.Untyped.Term
