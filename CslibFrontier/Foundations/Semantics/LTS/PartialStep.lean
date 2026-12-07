/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Semantics.LTS.Basic

/-!
# Trace replay, determinism, and angelic weakest preconditions for partial-step LTS

Connects partial step functions to labelled multistep executions, establishes prefix and
first-boundary uniqueness for step relations that uniquely determine both label and target, and
provides a trace-carrying angelic (existential) continuation predicate `AngelicWP` for
compositional symbolic execution.

## Main definitions

* `Cslib.LTS.UniqueStep`: a transition relation where each state determines at most one
  `(label, target)` pair (stronger than label-wise `LTS.Deterministic`).
* `Cslib.LTS.AngelicWP`: trace-carrying angelic (existential) weakest precondition
  `∃ trace finish, lts.MTr start trace finish ∧ Q finish trace`. On a general nondeterministic
  `LTS`, this requires only one witnessing finite run (unlike a demonic Hoare triple); under
  `UniqueStep` it describes the unique run of that length or boundary.

## Main results

* `Cslib.LTS.foldlM_eq_some_iff_mTr`: successful replay is equivalent to a labelled
  multistep execution in the graph of the partial step function.
* `Cslib.LTS.MTr.eq_of_length_eq_of_unique_step`: equal-length executions under `UniqueStep`
  have the same trace and final state.
* `Cslib.LTS.MTr.prefix_of_unique_step`: any execution no longer than a complete witness is its
  exact prefix, and every proper prefix admits another step.
* `Cslib.LTS.MTr.eq_of_first_boundary`: any execution stopping at its first event satisfying a
  boundary predicate agrees completely with a witness stopping at its first such event.
-/

public section

namespace Cslib.LTS

/-- Folding a partial step function over a trace gives the multistep relation of its graph. -/
theorem foldlM_eq_some_iff_mTr {State Label : Type*}
    (step : State → Label → Option State) (start finish : State) (labels : List Label) :
    labels.foldlM step start = some finish ↔
      (⟨fun s a t => step s a = some t⟩ : LTS State Label).MTr start labels finish := by
  induction labels generalizing start with
  | nil => simp [MTr.nil_iff]
  | cons label labels ih =>
    change (step start label).bind (labels.foldlM step) = some finish ↔ _
    simp only [Option.bind_eq_some_iff, MTr.cons_iff]
    exact exists_congr fun next => and_congr_right fun _ => ih next

/-- Each state determines both the label and target of any outgoing transition.
This is stronger than label-wise `LTS.Deterministic`, which allows several outgoing labels. -/
abbrev UniqueStep {State Label : Type*} (lts : LTS State Label) : Prop :=
  ∀ {s a b t u}, lts.Tr s a t → lts.Tr s b u → a = b ∧ t = u

/-- If each state determines both the label and target of a step, equal-length executions
from that state have the same trace and final state. This is stronger than label-wise
`LTS.Deterministic`, which allows several different outgoing labels. -/
theorem MTr.eq_of_length_eq_of_unique_step {State Label : Type*} {lts : LTS State Label}
    (functional : UniqueStep lts)
    {start firstFinish secondFinish : State} {firstTrace secondTrace : List Label}
    (first : lts.MTr start firstTrace firstFinish)
    (second : lts.MTr start secondTrace secondFinish)
    (length_eq : firstTrace.length = secondTrace.length) :
    firstTrace = secondTrace ∧ firstFinish = secondFinish := by
  induction first generalizing secondTrace secondFinish with
  | refl =>
    have empty : secondTrace = [] := List.length_eq_zero_iff.mp length_eq.symm
    subst secondTrace
    exact ⟨rfl, second.nil_eq lts⟩
  | @stepL start label next labels finish step tail ih =>
    cases second with
    | refl => simp at length_eq
    | @stepL _ otherLabel otherNext otherLabels otherFinish otherStep otherTail =>
      obtain ⟨rfl, rfl⟩ := functional step otherStep
      obtain ⟨rfl, rfl⟩ := ih otherTail (Nat.succ.inj length_eq)
      exact ⟨rfl, rfl⟩

/-- Under `UniqueStep`, any execution no longer than a complete witness is its exact prefix,
and every proper prefix can take another transition (ruling out earlier stuck states). -/
theorem MTr.prefix_of_unique_step {State Label : Type*} {lts : LTS State Label}
    (functional : UniqueStep lts)
    {start current finish : State} {prefixTrace complete : List Label}
    (full : lts.MTr start complete finish)
    (run : lts.MTr start prefixTrace current)
    (bounded : prefixTrace.length ≤ complete.length) :
    prefixTrace = complete.take prefixTrace.length ∧
      (prefixTrace.length < complete.length → ∃ label next, lts.Tr current label next) := by
  obtain ⟨middle, first, rest⟩ := MTr.split
    (show lts.MTr start (complete.take prefixTrace.length ++ complete.drop prefixTrace.length)
        finish by simpa only [List.take_append_drop] using full)
  obtain ⟨equal, rfl⟩ := run.eq_of_length_eq_of_unique_step functional first
    (by simp [List.length_take, Nat.min_eq_left bounded])
  refine ⟨equal, fun proper => ?_⟩
  cases tail : complete.drop prefixTrace.length with
  | nil =>
    have := List.drop_eq_nil_iff.mp tail
    omega
  | cons label labels =>
    rw [tail] at rest
    obtain ⟨next, step, _⟩ := MTr.cons_iff.mp rest
    exact ⟨label, next, step⟩

/-- Under `UniqueStep`, any execution ending at its first event satisfying `isEnd` agrees in both
trace and final state with a witnessing execution ending at its first `isEnd` event. -/
theorem MTr.eq_of_first_boundary {State Label : Type*} {lts : LTS State Label}
    (functional : UniqueStep lts) (isEnd : Label → Prop)
    {start target finish : State} {witnessBefore before : List Label} {witnessEnd last : Label}
    (full : lts.MTr start (witnessBefore ++ [witnessEnd]) target)
    (witnessLast : isEnd witnessEnd)
    (witnessEarlier : ∀ event ∈ witnessBefore, ¬ isEnd event)
    (run : lts.MTr start (before ++ [last]) finish)
    (runLast : isEnd last)
    (runEarlier : ∀ event ∈ before, ¬ isEnd event) :
    before ++ [last] = witnessBefore ++ [witnessEnd] ∧ finish = target := by
  have le_of_first {t₁ t₂ : State} {b₁ b₂ : List Label} {e₁ e₂ : Label}
      (r₁ : lts.MTr start (b₁ ++ [e₁]) t₁) (hEarlier₁ : ∀ event ∈ b₁, ¬ isEnd event)
      (r₂ : lts.MTr start (b₂ ++ [e₂]) t₂) (hLast₂ : isEnd e₂) :
      (b₁ ++ [e₁]).length ≤ (b₂ ++ [e₂]).length := by
    by_contra greater
    have shorter : (b₂ ++ [e₂]).length ≤ b₁.length := by
      simp only [List.length_append, List.length_cons, List.length_nil] at greater ⊢
      omega
    have pref := (MTr.prefix_of_unique_step functional r₁ r₂ (by omega)).1
    rw [List.take_append_of_le_length shorter] at pref
    have mem : e₂ ∈ b₁.take (b₂ ++ [e₂]).length := by
      rw [← pref]
      simp
    exact hEarlier₁ e₂ (List.take_subset _ _ mem) hLast₂
  have lengthEq : (before ++ [last]).length = (witnessBefore ++ [witnessEnd]).length :=
    Nat.le_antisymm
      (le_of_first run runEarlier full witnessLast)
      (le_of_first full witnessEarlier run runLast)
  exact run.eq_of_length_eq_of_unique_step functional full lengthEq

/-- Variant of `MTr.eq_of_first_boundary` where the witness trace is split via an equality on its
projected observations (common when a symbolic specification names the projected trace). -/
theorem MTr.eq_of_first_projected_boundary {State Label Obs : Type*} {lts : LTS State Label}
    (functional : UniqueStep lts) (observe : Label → Obs) (isEnd : Obs → Prop)
    {start target finish : State} {complete before : List Label} {last : Label}
    {obsBefore : List Obs} {obsEnd : Obs}
    (full : lts.MTr start complete target)
    (projected : complete.map observe = obsBefore ++ [obsEnd])
    (witnessLast : isEnd obsEnd)
    (witnessEarlier : ∀ event ∈ obsBefore, ¬ isEnd event)
    (run : lts.MTr start (before ++ [last]) finish)
    (runLast : isEnd (observe last))
    (runEarlier : ∀ event ∈ before, ¬ isEnd (observe event)) :
    before ++ [last] = complete ∧ finish = target := by
  have nonempty : complete ≠ [] := by
    intro h
    simp [h] at projected
  have splitComplete : complete.dropLast ++ [complete.getLast nonempty] = complete :=
    List.dropLast_append_getLast nonempty
  rw [← splitComplete] at full projected ⊢
  simp only [List.map_append, List.map_cons, List.map_nil] at projected
  have splitEq := List.append_inj_right' projected rfl
  have headEq := List.append_inj_left' projected rfl
  have endEq : observe (complete.getLast nonempty) = obsEnd := by simpa using splitEq
  exact MTr.eq_of_first_boundary functional (fun e => isEnd (observe e)) full
    (endEq ▸ witnessLast)
    (fun e he => witnessEarlier (observe e) (headEq ▸ List.mem_map_of_mem he))
    run runLast runEarlier

/-- Trace-carrying angelic (existential) weakest precondition over an `LTS`: there exists a
finite execution from `start` to some `finish` with trace `trace` satisfying `Q finish trace`.
On a nondeterministic `LTS` this does not constrain sibling runs; under `UniqueStep` it pins down
the unique run matching that length or first boundary. -/
@[expose] def AngelicWP {State Label : Type*} (lts : LTS State Label) (start : State)
    (Q : State → List Label → Prop) : Prop :=
  ∃ trace finish, lts.MTr start trace finish ∧ Q finish trace

namespace AngelicWP

variable {State Label : Type*} {lts : LTS State Label}

/-- Introduce `AngelicWP` from a zero-step execution. -/
theorem refl {s : State} {Q : State → List Label → Prop} (h : Q s []) : AngelicWP lts s Q :=
  ⟨[], s, .refl, h⟩

/-- Advance `AngelicWP` by one transition, prepending its label to the continuation trace. -/
theorem step {s t : State} {a : Label} {Q : State → List Label → Prop}
    (hstep : lts.Tr s a t) (hnext : AngelicWP lts t fun u tr => Q u (a :: tr)) :
    AngelicWP lts s Q :=
  let ⟨tr, u, run, hq⟩ := hnext
  ⟨a :: tr, u, .stepL hstep run, hq⟩

/-- Compose `AngelicWP` with an explicit multistep execution `MTr`. -/
theorem of_mTr {s t : State} {tr₁ : List Label} {Q : State → List Label → Prop}
    (hrun : lts.MTr s tr₁ t) (hnext : AngelicWP lts t fun u tr₂ => Q u (tr₁ ++ tr₂)) :
    AngelicWP lts s Q :=
  let ⟨tr₂, u, run₂, hq⟩ := hnext
  ⟨tr₁ ++ tr₂, u, hrun.comp lts run₂, hq⟩

/-- Sequence two `AngelicWP` derivations, concatenating their traces. -/
theorem bind {s : State} {R Q : State → List Label → Prop}
    (hfirst : AngelicWP lts s R)
    (hnext : ∀ t tr₁, R t tr₁ → AngelicWP lts t fun u tr₂ => Q u (tr₁ ++ tr₂)) :
    AngelicWP lts s Q :=
  let ⟨tr₁, t, run₁, hr⟩ := hfirst
  of_mTr run₁ (hnext t tr₁ hr)

/-- Weaken the postcondition of an `AngelicWP` derivation. -/
theorem mono {s : State} {P Q : State → List Label → Prop}
    (h : AngelicWP lts s P) (himp : ∀ t tr, P t tr → Q t tr) : AngelicWP lts s Q :=
  let ⟨tr, t, run, hp⟩ := h
  ⟨tr, t, run, himp t tr hp⟩

/-- Extract a fixed-trace existential witness from an `AngelicWP` derivation. -/
theorem to_exists_fixed {s : State} {trace : List Label} {Q : State → Prop}
    (h : AngelicWP lts s fun u tr => tr = trace ∧ Q u) :
    ∃ finish, lts.MTr s trace finish ∧ Q finish :=
  let ⟨_, finish, run, htr, hq⟩ := h
  ⟨finish, htr ▸ run, hq⟩

end AngelicWP

end Cslib.LTS
