/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CursorMoves
public import CslibFrontier.Computability.StreamArithmetic.NumProc
import Mathlib.Tactic.DeriveFintype

/-!
# Reading at the parent of a copy

A copy can ask its parent for a digit or a port test without storing the source cursor.
It enters through its source symbol, reads the answer at the parent, and appends the same
source symbol to restore the cursor. A rejected entry needs no parent answer.
For terminal motion, a successful child can return directly at its destination. On failure
the child leaves the cursor at the source parent, so the same restore request applies.

## Main results

* `CopyParentRead.run_proc`: the three local operations and their result.
* `CopyParentRead.run_proc_of_copy`: the accepted read uses the mathematical parent and
  restores the original cursor when the read preserves it.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment.CopyParentRead

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace Cslib.StreamArithmetic

/-- The three actions of a copy read. The caller reconstructs the source symbol, child task
and digit place from the waiting frames. -/
inductive Request where
  /-- Enter the parent through the source symbol. -/
  | enter
  /-- Obtain the row or detector digit at the parent. -/
  | read
  /-- Restore the source cursor through the source symbol. -/
  | restore
  deriving Fintype

/-- The entry result or the answer to the operation at the parent. -/
abbrev Answer (R : Type) := Bool ⊕ R

noncomputable section

private inductive Phase (R : Type) where
  | start
  | entered
  | reading
  | restoring (result : R)
  deriving Fintype

private instance {R : Type} [Finite R] : Finite (Phase R) :=
  letI : Fintype R := Fintype.ofFinite R
  Finite.of_fintype _

private def reply {R : Type} (fallback : R) : Answer R → R := Sum.elim (fun _ => fallback) id

private def view {R : Type} (fallback : R) (restoreAfter : R → Bool) :
    Phase R × Option (Answer R) → (Phase R × Request) ⊕ R
  | (.start, _) => .inl (.entered, .enter)
  | (.entered, some (.inl true)) => .inl (.reading, .read)
  | (.entered, _) => .inr fallback
  | (.reading, some a) =>
    let result := reply fallback a
    if restoreAfter result then .inl (.restoring result, .restore) else .inr result
  | (.reading, none) => .inr fallback
  | (.restoring result, _) => .inr result

private def script {R : Type} (fallback : R) (restoreAfter : R → Bool) :
    Script Request (Answer R) R :=
  .ask .enter fun
    | .inl true => .ask .read fun a =>
      let r := reply fallback a
      if restoreAfter r then .ask .restore fun _ => .ret r else .ret r
    | _ => .ret fallback

/-- Read a finite answer at the parent. By default, restore the cursor afterward. A terminal
caller may use the answer to decide whether to restore. -/
noncomputable def proc {R : Type} [Finite R] (fallback : R)
    (restoreAfter : R → Bool := fun _ => true) :
    Proc encUnit (encFinite Request) (encFinite (Answer R)) (encFinite R) where
  Z := Phase R
  enc := encFinite _
  start _ := .start
  view x := view fallback restoreAfter x.2
  script _ := script fallback restoreAfter
  Saves _ z q := ∃ state, view fallback restoreAfter state = .inl (z, q)
  Res _ _ := True
  start_space := budget_const _
  view_space := of_finite _
  follows := by
    intro x
    refine ⟨.entered, rfl, ⟨(.start, none), rfl⟩, ?_⟩
    rintro (accepted | _)
    · cases accepted
      · rfl
      · refine ⟨.reading, rfl, ⟨(.entered, some (.inl true)), rfl⟩, fun a => ?_⟩
        dsimp only
        by_cases h : restoreAfter (reply fallback a)
        · rw [ite_eq_left h]
          have hv : view fallback restoreAfter (.reading, some a) =
              .inl (.restoring (reply fallback a), .restore) := by
            simp only [view, h, ↓reduceIte]
          exact ⟨.restoring (reply fallback a), hv, ⟨(.reading, some a), hv⟩, fun _ => rfl⟩
        · rw [ite_eq_right h]
          simp only [Script.Follows, view, h, Bool.false_eq_true, ↓reduceIte]
    · rfl
  all := by
    have h (q : Script Request (Answer R) R) : q.All (fun _ => True) := by
      induction q with
      | pure => trivial
      | liftBind _ _ ih => exact ih
    exact fun _ => h (script fallback restoreAfter)

/-- The saved frame and child request have fixed finite size. -/
theorem proc_lengths {R : Type} [Finite R] (fallback : R)
    (restoreAfter : R → Bool := fun _ => true) :
    ∃ C : ℕ, ∀ (z : (proc fallback restoreAfter).Z) (q : Request),
      ((proc fallback restoreAfter).enc z).length + (encFinite Request q).length ≤ C :=
  ⟨Nat.card (Phase R) + Nat.card Request, fun z q =>
    Nat.add_le_add (length_encFinite_lt (α := Phase R) z).le (length_encFinite_lt q).le⟩

/-- Interpret the entry, read, and restore requests. -/
def oracle {S R : Type} (enter : S → Bool × S) (read : S → R × S) (restore : S → S) :
    Request → S → Answer R × S
  | .enter, s => (.inl (enter s).1, (enter s).2)
  | .read, s => (.inr (read s).1, (read s).2)
  | .restore, s => (.inl true, restore s)

/-- Entry and restoration return guard replies. -/
theorem oracle_local {S R : Type} (enter : S → Bool × S) (read : S → R × S)
    (restore : S → S) (s : S) :
    oracle enter read restore .enter s = (.inl (enter s).1, (enter s).2) ∧
    oracle enter read restore .restore s = (.inl true, restore s) := ⟨rfl, rfl⟩

/-- The read request passes through the parent's answer and its resulting state. -/
theorem oracle_read {S R : Type} (enter : S → Bool × S) (read : S → R × S)
    (restore : S → S) (s : S) :
    oracle enter read restore .read s = ((read s).map Sum.inr id) := by
  rfl

/-- On accepted entry the run returns the parent operation's answer. The configured predicate
determines whether the procedure restores the cursor before returning. -/
theorem run_proc_if {S R : Type} [Finite R] (fallback : R) (restoreAfter : R → Bool)
    (enter : S → Bool × S)
    (read : S → R × S) (restore : S → S) (s : S) :
    ((proc fallback restoreAfter).script ()).run (oracle enter read restore) s =
      if (enter s).1 then
        let r := read (enter s).2
        (r.1, if restoreAfter r.1 then restore r.2 else r.2)
      else (fallback, (enter s).2) := by
  cases he : enter s with
  | mk accepted z =>
    cases accepted
    · simp only [proc, script, Script.run_ask, Script.run_ret, oracle, he,
        Bool.false_eq_true, ↓reduceIte]
    · by_cases hr : restoreAfter (read z).1 <;>
        simp only [proc, script, Script.run_ask, Script.run_ret, oracle, he, reply,
          Sum.elim_inr, id_eq, hr, ↓reduceIte, Bool.false_eq_true]

/-- Restore the cursor unconditionally after an accepted parent read. -/
theorem run_proc {S R : Type} [Finite R] (fallback : R) (enter : S → Bool × S)
    (read : S → R × S) (restore : S → S) (s : S) :
    ((proc fallback).script ()).run (oracle enter read restore) s =
      if (enter s).1 then
        let r := read (enter s).2
        (r.1, restore r.2)
      else (fallback, (enter s).2) := by
  simpa using
    run_proc_if fallback (fun _ => true) enter read restore s

/-- The guarded digit at a copy vertex, from a digit function evaluated at its parent. -/
@[expose] def digit {m : ℕ} (i : Fin (m + 1)) (atParent : ℕ → Dig) (x : ℕ) : Dig :=
  let move := copyEnter m i x
  if move.1 then atParent move.2 else zeroDig

/-- Use the checked copy entry and completion leaves. A matching source symbol moves to its
parent before the digit read and restores the original vertex afterward. -/
theorem run_proc_of_copy {HP : Matrix.FourthRootHierarchyParams 16 1 16 32 8}
    {P : ℕ} [Fact P.Prime] (i : Fin (HP.m + 1)) (x : ZMod P)
    (hi : HierarchyBase.symbol HP x = i) (read : ℕ → Dig × ℕ)
    (hr : (read (HierarchyBase.parent HP x).val).2 = (HierarchyBase.parent HP x).val) :
    ((proc zeroDig).script ()).run (oracle (copyEnter HP.m i) read
      (fun z => (copyComplete HP.m P i z).2)) x.val =
      ((read (HierarchyBase.parent HP x).val).1, x.val) := by
  let parent := HierarchyBase.parent HP x
  have he := (copyEnter_eq_true_iff i x parent).mpr ⟨hi, rfl⟩
  have hc := (copyEnter_eq_true_iff_copyComplete x.val_lt).mp he
  rw [run_proc, he]
  change ((read parent.val).1, (copyComplete HP.m P i (read parent.val).2).2) = _
  have hr' : (read parent.val).2 = parent.val := hr
  rw [hr', hc]

/-- Realize a guarded parent digit with the reversible copy moves. The read callback is
constrained only when the copy symbol matches. -/
theorem run_digit {HP : Matrix.FourthRootHierarchyParams 16 1 16 32 8}
    {P : ℕ} [Fact P.Prime] (i : Fin (HP.m + 1)) (x : ZMod P)
    (atParent : ℕ → Dig) (read : ℕ → Dig × ℕ)
    (hr : HierarchyBase.symbol HP x = i →
      let z := (HierarchyBase.parent HP x).val
      read z = (atParent z, z)) :
    ((proc zeroDig).script ()).run (oracle (copyEnter HP.m i) read
      (fun z => (copyComplete HP.m P i z).2)) x.val = (digit i atParent x.val, x.val) := by
  by_cases hi : HierarchyBase.symbol HP x = i
  · have he := (copyEnter_eq_true_iff i x (HierarchyBase.parent HP x)).mpr ⟨hi, rfl⟩
    rw [run_proc_of_copy i x hi read (congrArg Prod.snd (hr hi))]
    simp only [digit, he, ↓reduceIte, hr hi]
  · simp [run_proc, digit, copyEnter_of_symbol_ne i x hi]

end

end Matrix.HierarchyParams.H4RankEnvironment.CopyParentRead
