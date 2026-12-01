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
# Reading a digit at the parent of a copy

A copy can ask its parent for a row or detector digit without storing the source cursor.
It enters through its source symbol, reads the digit at the parent, and appends the same
source symbol to restore the cursor. A rejected entry needs no digit answer.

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

/-- The entry result or a digit. -/
abbrev Answer := Bool ⊕ Dig

noncomputable section

local instance : Fintype Dig := Fintype.ofFinite Dig

private inductive Phase where
  | start
  | entered
  | reading
  | restoring (digit : Dig)
  deriving Fintype

private def reply : Answer → Dig := Sum.elim (fun _ => zeroDig) id

private def view : Phase × Option Answer → (Phase × Request) ⊕ Dig
  | (.start, _) => .inl (.entered, .enter)
  | (.entered, some (.inl true)) => .inl (.reading, .read)
  | (.entered, _) => .inr zeroDig
  | (.reading, some a) => .inl (.restoring (reply a), .restore)
  | (.reading, none) => .inr zeroDig
  | (.restoring digit, _) => .inr digit

private def script : Script Request Answer Dig :=
  .ask .enter fun
    | .inl true => .ask .read fun a => .ask .restore fun _ => .ret (reply a)
    | _ => .ret zeroDig

/-- Read a digit at the parent and then restore the cursor. -/
noncomputable def proc : Proc encUnit (encFinite Request) (encFinite Answer) encDig where
  Z := Phase
  enc := encFinite _
  start _ := .start
  view x := view x.2
  script _ := script
  Saves _ z q := ∃ state, view state = .inl (z, q)
  Res _ _ := True
  start_space := budget_const _
  view_space := of_finite _
  follows := by
    intro x
    refine ⟨.entered, rfl, ⟨(.start, none), rfl⟩, ?_⟩
    rintro (accepted | _)
    · cases accepted
      · rfl
      · exact ⟨.reading, rfl, ⟨(.entered, some (.inl true)), rfl⟩, fun a =>
          ⟨.restoring (reply a), rfl, ⟨(.reading, some a), rfl⟩, fun _ => rfl⟩⟩
    · rfl
  all := by
    have h (q : Script Request Answer Dig) : q.All (fun _ => True) := by
      induction q with
      | pure => trivial
      | liftBind _ _ ih => exact ih
    exact fun _ => h script

/-- The saved frame and child request have fixed finite size. -/
theorem proc_lengths : ∃ C : ℕ, ∀ (z : proc.Z) (q : Request),
    (proc.enc z).length + (encFinite Request q).length ≤ C :=
  ⟨Nat.card Phase + Nat.card Request, fun z q =>
    Nat.add_le_add (length_encFinite_lt (α := Phase) z).le (length_encFinite_lt q).le⟩

/-- Interpret the entry, read, and restore requests. -/
def oracle {S : Type} (enter : S → Bool × S) (read : S → Dig × S) (restore : S → S) :
    Request → S → Answer × S
  | .enter, s => (.inl (enter s).1, (enter s).2)
  | .read, s => (.inr (read s).1, (read s).2)
  | .restore, s => (.inl true, restore s)

/-- On success the run returns the digit read at the parent after applying the restoration. -/
theorem run_proc {S : Type} (enter : S → Bool × S) (read : S → Dig × S) (restore : S → S)
    (s : S) : (proc.script ()).run (oracle enter read restore) s =
      if (enter s).1 then
        let r := read (enter s).2
        (r.1, restore r.2)
      else (zeroDig, (enter s).2) := by
  cases h : enter s with
  | mk accepted z =>
    cases accepted <;> simp only [proc, script, Script.run_ask, Script.run_ret, oracle, h,
      ↓reduceIte, Bool.false_eq_true, reply, Sum.elim_inr, id_eq]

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
    (proc.script ()).run (oracle (copyEnter HP.m i) read
      (fun z => (copyComplete HP.m P i z).2)) x.val =
      ((read (HierarchyBase.parent HP x).val).1, x.val) := by
  let parent := HierarchyBase.parent HP x
  have he := (copyEnter_eq_true_iff i x parent).mpr ⟨hi, rfl⟩
  have hc := (copyEnter_eq_true_iff_copyComplete i x parent).mp he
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
    (proc.script ()).run (oracle (copyEnter HP.m i) read
      (fun z => (copyComplete HP.m P i z).2)) x.val = (digit i atParent x.val, x.val) := by
  by_cases hi : HierarchyBase.symbol HP x = i
  · have he := (copyEnter_eq_true_iff i x (HierarchyBase.parent HP x)).mpr ⟨hi, rfl⟩
    rw [run_proc_of_copy i x hi read (congrArg Prod.snd (hr hi))]
    simp only [digit, he, ↓reduceIte, hr hi]
  · simp [run_proc, digit, copyEnter_of_symbol_ne i x hi]

end

end Matrix.HierarchyParams.H4RankEnvironment.CopyParentRead
