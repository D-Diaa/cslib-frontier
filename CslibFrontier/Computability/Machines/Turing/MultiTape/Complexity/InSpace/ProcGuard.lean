/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Proc

/-!
# Procedures guarded by a parameter test

A guarded procedure either continues with its original procedure or returns a fixed result
without making a request. The test is recomputed from the parameters, with the original
saved-frame encoding.

## Main definitions

* `Turing.MultiTapeTM.Proc.guard`: test the parameters before making any request.

## Main results

* `Turing.MultiTapeTM.Proc.run_guard`: the conditional run, including the unchanged state
  when the guard fails.
-/

public section

namespace Turing.MultiTapeTM.Proc

open ComputableInSpace

variable {Par Q β R S : Type} {encP : Par ↪ List Bool} {encQ : Q ↪ List Bool}
  {encB : β ↪ List Bool} {encR : R ↪ List Bool} (k : Proc encP encQ encB encR)
  {enabled : Par → Bool} (fallback : R)
  (he : ComputableInSpace enabled encP encBool fun x => (encP x).length)

/-- Run the procedure if the parameter test passes, and otherwise return the fallback. -/
@[expose] def guard : Proc encP encQ encB encR where
  Z := k.Z
  enc := k.enc
  start := k.start
  view x := if enabled x.1 then k.view x else .inr fallback
  script x := if enabled x then k.script x else .ret fallback
  Saves x z q := if enabled x then k.Saves x z q else False
  Res x r := if enabled x then k.Res x r else r = fallback
  start_space := k.start_space
  view_space := budget_ite (budget_comp_linear he (fst encP _)) k.view_space (budget_const _)
  follows x := by
    by_cases h : enabled x
    · simpa only [h, ↓reduceIte] using k.follows x
    · simp [h, Script.Follows]
  all x := by
    by_cases h : enabled x
    · simpa only [h, ↓reduceIte] using k.all x
    · simp [h, Script.All]

/-- A rejected guard returns the fallback and preserves the state. -/
theorem run_guard (oracle : Q → S → β × S) (x : Par) (s : S) :
    ((k.guard fallback he).script x).run oracle s =
      if enabled x then (k.script x).run oracle s else (fallback, s) := by
  by_cases h : enabled x
  · simp only [guard, h, ↓reduceIte]
  · simp only [guard, h, Bool.false_eq_true, ↓reduceIte, Script.run_ret]

end Turing.MultiTapeTM.Proc
