/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Execution
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Clock

/-!
# An occurrence-preserving unary clock

The common machine clock consumes one unary marker every two transitions. Each live
source instruction retains its transition occurrences. Clock motion, stop, and padding
after a source halt each have one occurrence. Thus the clock preserves the source's
bounded List execution, including the exact multiplicity of repeated endpoints.
-/

namespace Turing.MultiTapeCTM

open Cslib MultiTapeMachine AuxiliaryTape

variable {k : ℕ} {State : Type} {input : List Bool}
variable (M : MultiTapeCTM k Bool State)

private def tickCfg (c : Cfg k Bool State input) (tape : ℤ → Option Bool) (pos : ℤ)
    (phase : Bool) : Cfg (k + 1) Bool (Clock.Control State) input :=
  (config (Config.emptyOracleEquiv.symm c) tape pos phase).tapes

private def stoppedCfg (c : Cfg k Bool State input) (tape : ℤ → Option Bool) (pos : ℤ) :
    Cfg (k + 1) Bool (Clock.Control State) input :=
  (stopped (Config.emptyOracleEquiv.symm c) tape pos).tapes

/-- The extra clock states preserve the explicit no-stuck condition for counting machines. -/
public theorem Nonblocking.withClock {M : MultiTapeCTM k Bool State} (h : M.Nonblocking) :
    Nonblocking M.withClock := by
  rintro ⟨phase, st⟩ symbol work
  cases phase with
  | true => simp [withClock_tr]
  | false =>
    by_cases hcell : work (Fin.last k) = some true
    · cases st with
      | none => simp [withClock_tr, hcell]
      | some state => simpa [withClock_tr, hcell] using h state symbol (fun i => work i.castSucc)
    · simp [withClock_tr, hcell]

private theorem runList_tick (c : Cfg k Bool State input)
    (tape : ℤ → Option Bool) (pos : ℤ) :
    runList M.withClock 1 (tickCfg c tape pos true) = [tickCfg c tape (pos + 1) false] := by
  have ht := congrArg Config.tapes (Clock.step_tick (Config.emptyOracleEquiv.symm c) tape pos)
  rw [runList_succ _ _ _ (true, c.state) rfl]
  simp only [tickCfg, actions, config_state, withClock_tr, ↓reduceIte, List.pure_def, List.map_cons,
    List.map_nil, List.flatMap_cons, runList_zero, List.flatMap_nil, List.append_nil]
  exact congrArg List.singleton ht

private theorem runList_stop (c : Cfg k Bool State input)
    (tape : ℤ → Option Bool) (pos : ℤ) (hend : tape pos ≠ some true) :
    runList M.withClock 1 (tickCfg c tape pos false) = [stoppedCfg c tape pos] := by
  have ht := congrArg Config.tapes (step_stop (Config.emptyOracleEquiv.symm c) tape pos false)
  rw [runList_succ _ _ _ (false, c.state) rfl]
  simp only [tickCfg, actions, config_state, withClock_tr, Bool.false_eq_true, ↓reduceIte,
    config_workTapeSymbols_last, hend, List.pure_def, List.map_cons, List.map_nil,
    List.flatMap_cons, runList_zero, List.flatMap_nil, List.append_nil]
  exact congrArg List.singleton ht

private theorem runList_clockStart (c : Cfg k Bool State input)
    (tape : ℤ → Option Bool) (pos : ℤ) (ha : tape pos = some true) :
    runList M.withClock 1 (tickCfg c tape pos false) =
      (M.runList 1 c).map (fun c' => tickCfg c' tape pos true) := by
  have hc : (Config.emptyOracleEquiv.symm c).tapes = c := rfl
  rw [runList_succ _ _ _ (false, c.state) rfl]
  simp only [tickCfg, actions, config_state, withClock_tr, Bool.false_eq_true, ↓reduceIte,
    config_workTapeSymbols_last, ha, config_inputSymbol, config_workTapeSymbols_castSucc, hc]
  cases hs : c.state with
  | none =>
    rw [M.runList_halted hs, List.map_singleton]
    have hp := congrArg Config.tapes
      (Clock.step_pause (Config.emptyOracleEquiv.symm c) tape pos)
    simp only [List.pure_def, List.map_cons, List.map_nil, List.flatMap_cons, runList_zero,
      List.flatMap_nil, List.append_nil]
    change [((config (Config.emptyOracleEquiv.symm c) tape pos false).step
      (Clock.idle (some (true, none))) (fun _ => none) (fun _ => 0)).tapes] = _
    simpa only [hc, hs] using congrArg (fun z => [z]) hp
  | some state =>
    rw [runList_succ _ _ _ state hs]
    simp only [actions, hs, List.map_eq_map, List.map_map, List.flatMap_map, List.map_flatMap,
      Function.comp_def, runList_zero, List.map_singleton]
    apply List.flatMap_congr
    intro instruction _
    cases instruction with
    | query a => exact a.elim
    | step a symbol direction =>
      exact congrArg (List.singleton ∘ Config.tapes)
        (step_liftAction (Config.emptyOracleEquiv.symm c) tape pos false true a symbol direction)

private theorem runList_pair (c : Cfg k Bool State input)
    (tape : ℤ → Option Bool) (pos : ℤ) (ha : tape pos = some true) :
    runList M.withClock 2 (tickCfg c tape pos false) =
      (M.runList 1 c).map (fun c' => tickCfg c' tape (pos + 1) false) := by
  change runList M.withClock (1 + 1) _ = _
  rw [runList_add, runList_clockStart M c tape pos ha, List.flatMap_map]
  simp only [runList_tick, ← List.map_eq_flatMap]

private theorem runList_prefix (c : Cfg k Bool State input)
    (tape : ℤ → Option Bool) (pos : ℤ) (budget : ℕ)
    (hbudget : ∀ i : ℕ, i < budget → tape (pos + i) = some true) :
    runList M.withClock (2 * budget) (tickCfg c tape pos false) =
      (M.runList budget c).map (fun c' => tickCfg c' tape (pos + budget) false) := by
  induction budget with
  | zero => simp
  | succ budget ih =>
    rw [Nat.mul_succ, runList_add, ih (fun i hi => hbudget i (Nat.lt_succ_of_lt hi)),
      List.flatMap_map]
    rw [runList_add, List.map_flatMap]
    apply List.flatMap_congr
    intro final _
    simpa only [Function.comp_def, Nat.cast_succ, add_assoc] using
      runList_pair M final tape (pos + budget) (hbudget budget (Nat.lt_succ_self _))

/-- The prepared unary clock returns the bounded source endpoints with the same
multiplicity. Each output is retained, including when the external clock expires
while the source is still running. All clocked endpoints are halted. -/
public theorem runList_withClock (c : Cfg k Bool State input)
    (tape : ℤ → Option Bool) (pos : ℤ) (budget : ℕ)
    (hbudget : ∀ i : ℕ, i < budget → tape (pos + i) = some true)
    (hend : tape (pos + budget) ≠ some true) :
    runList M.withClock (2 * budget + 1)
      (config (Config.emptyOracleEquiv.symm c) tape pos false).tapes =
      (M.runList budget c).map
        (fun final => (stopped (Phase := Bool) (Config.emptyOracleEquiv.symm final)
          tape (pos + budget)).tapes) := by
  change runList M.withClock (2 * budget + 1) (tickCfg c tape pos false) =
    (M.runList budget c).map (fun final => stoppedCfg final tape (pos + budget))
  rw [runList_add, runList_prefix M _ _ _ _ hbudget, List.flatMap_map]
  simp only [runList_stop M _ _ _ hend, ← List.map_eq_flatMap]

/-- Count a verdict under the physical clock by counting its occurrences at the same
source cutoff. This includes outputs produced by endpoints that are still live at the
cutoff, so an acceptance bit intended to count only terminal paths must be emitted on
the source's halting transition. -/
public theorem branchCount_withClock (c : Cfg k Bool State input) (verdict : List Bool → Bool)
    (tape : ℤ → Option Bool) (pos : ℤ) (budget : ℕ)
    (hbudget : ∀ i : ℕ, i < budget → tape (pos + i) = some true)
    (hend : tape (pos + budget) ≠ some true) :
    branchCount M.withClock verdict (2 * budget + 1)
      (config (Config.emptyOracleEquiv.symm c) tape pos false).tapes =
        (M.runList budget c).countP (fun final => verdict final.output) := by
  rw [← countP_runList, runList_withClock M c tape pos budget hbudget hend, List.countP_map]
  rfl

/-- A nonblocking source under the finite clock halts on every branch. -/
public theorem haltsWithin_withClock (h : M.Nonblocking)
    (c : Cfg k Bool State input) (tape : ℤ → Option Bool) (pos : ℤ) (budget : ℕ)
    (hbudget : ∀ i : ℕ, i < budget → tape (pos + i) = some true)
    (hend : tape (pos + budget) ≠ some true) :
    HaltsWithin M.withClock (2 * budget + 1)
      (config (Config.emptyOracleEquiv.symm c) tape pos false).tapes := by
  apply haltsWithin_of_halted _ h.withClock.actions_ne_nil
  intro final hfinal
  rw [runList_withClock M c tape pos budget hbudget hend] at hfinal
  obtain ⟨src, _, rfl⟩ := List.mem_map.mp hfinal
  rfl

end Turing.MultiTapeCTM
