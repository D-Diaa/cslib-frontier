/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Proc
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import Mathlib.Tactic.DeriveFintype

/-!
# A restoring visit through a product line

After checking the source, the procedure moves through the left row port. It checks the
midpoint, runs the right visit if admitted, and reverses the left move even if the midpoint
or the right visit fails. The procedure saves a finite inverse port and a result bit.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment.ProductVisit

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

/-- Requests of a product visit. The caller reconstructs the descriptor and both row contexts
from the waiting frames. -/
inductive Request (K : ℕ) where
  /-- Check the descriptor and its source. -/
  | source
  /-- Move through the left outgoing port, returning its inverse port if present. -/
  | left
  /-- Test the midpoint at the left endpoint. -/
  | midpoint
  /-- Visit the right endpoint and return to the midpoint. -/
  | right
  /-- Return to the source with the left row's inverse port. -/
  | undo (token : Fin K)
  deriving DecidableEq, Fintype

private inductive Phase (K : ℕ) where
  | start
  | source
  | left
  | midpoint (token : Fin K)
  | right (token : Fin K)
  | undo (result : Bool)
  deriving Fintype

/-- An inverse port, or a flag for a test or a restoring visit. A failed movement answers
with the false flag. -/
abbrev Answer (K : ℕ) := Fin K ⊕ Bool

variable {K : ℕ}

private def accepted : Option (Answer K) → Bool
  | some (.inr b) => b
  | _ => false

private def view : Phase K × Option (Answer K) → (Phase K × Request K) ⊕ Bool
  | (.start, _) => .inl (.source, .source)
  | (.source, a) => if accepted a then .inl (.left, .left) else .inr false
  | (.left, some (.inl token)) => .inl (.midpoint token, .midpoint)
  | (.left, _) => .inr false
  | (.midpoint token, a) =>
    if accepted a then .inl (.right token, .right) else .inl (.undo false, .undo token)
  | (.right token, a) => .inl (.undo (accepted a), .undo token)
  | (.undo b, _) => .inr b

private def script : Script (Request K) (Answer K) Bool :=
  .ask .source fun source =>
    if accepted (some source) then
      .ask .left fun
        | .inr _ => .ret false
        | .inl token =>
          .ask .midpoint fun midpoint =>
            if accepted (some midpoint) then
              .ask .right fun r => .ask (.undo token) fun _ => .ret (accepted (some r))
            else .ask (.undo token) fun _ => .ret false
    else .ret false

/-- Visit a product line, using finite requests, answers and saved frames. -/
noncomputable def proc (K : ℕ) :
    Proc encUnit (encFinite (Request K)) (encFinite (Answer K)) encBool where
  Z := Phase K
  enc := encFinite _
  start _ := .start
  view x := view x.2
  script _ := script
  Saves _ z q := ∃ c, view c = .inl (z, q)
  Res _ _ := True
  start_space := budget_const _
  view_space := of_finite _
  follows := by
    intro p
    refine ⟨.source, rfl, ⟨(.start, none), rfl⟩, fun a => ?_⟩
    change Script.Follows (fun c => view c) _ (if accepted (some a) then _ else _) (.source, some a)
    split
    next ha =>
      have hv : view (.source, some a) = .inl (.left, .left) := by simp [view, ha]
      refine ⟨.left, hv, ⟨_, hv⟩, ?_⟩
      rintro (token | _)
      · refine ⟨.midpoint token, rfl, ⟨(.left, some (.inl token)), rfl⟩, fun b => ?_⟩
        change Script.Follows (fun c => view c) _ (if accepted (some b) then _ else _)
          (.midpoint token, some b)
        split
        next hb =>
          have hv : view (.midpoint token, some b) = .inl (.right token, .right) := by
            simp [view, hb]
          exact ⟨.right token, hv, ⟨_, hv⟩, fun r =>
            ⟨.undo (accepted (some r)), rfl, ⟨(.right token, some r), rfl⟩, fun _ => rfl⟩⟩
        next hb =>
          have hv : view (.midpoint token, some b) = .inl (.undo false, .undo token) := by
            simp [view, hb]
          exact ⟨.undo false, hv, ⟨_, hv⟩, fun _ => rfl⟩
      · rfl
    next ha => simp [Script.Follows, view, ha]
  all := by
    have h (q : Script (Request K) (Answer K) Bool) : q.All (fun _ => True) := by
      induction q with
      | pure => trivial
      | liftBind _ _ ih => exact ih
    exact fun _ => h script

/-- Both a saved phase and a request have bounded encoded length for fixed inverse port count. -/
theorem proc_lengths (K : ℕ) : ∃ c : ℕ, ∀ (z : (proc K).Z) (q : Request K),
    ((proc K).enc z).length + (encFinite (Request K) q).length ≤ c := by
  refine ⟨Nat.card (Phase K) + Nat.card (Request K), fun z q => ?_⟩
  have hz := length_encFinite_lt (α := Phase K) z
  exact Nat.add_le_add hz.le (length_encFinite_lt q).le

variable {σ : Type}

/-- Interpret the requests using the supplied source and midpoint tests and cursor operations. -/
def oracle (source : σ → Bool) (left : σ → Option (Fin K × σ))
    (midpoint : σ → Bool) (right : σ → Bool × σ) (undo : Fin K → σ → σ) :
    Request K → σ → Answer K × σ
  | .source, s => (.inr (source s), s)
  | .left, s => (left s).elim (.inr false, s) fun (token, z) => (.inl token, z)
  | .midpoint, s => (.inr (midpoint s), s)
  | .right, s => (.inr (right s).1, (right s).2)
  | .undo token, s => (.inr false, undo token s)

/-- Interpret the requests using a left move, a guarded right visit and an inverse move. The
run returns the right visit's result if reached and applies the inverse even after rejection. -/
theorem run_proc (source : σ → Bool) (left : σ → Option (Fin K × σ))
    (midpoint : σ → Bool) (right : σ → Bool × σ) (undo : Fin K → σ → σ) (s : σ) :
    ((proc K).script ()).run (oracle source left midpoint right undo) s =
      if source s then
        (left s).elim (false, s) fun (token, z) =>
          let result := if midpoint z then right z else (false, z)
          (result.1, undo token result.2)
      else (false, s) := by
  by_cases hs : source s
  · cases h : left s with
    | none =>
      simp only [proc, script, Script.run_ask, Script.run_ret, oracle, accepted, hs, h, ↓reduceIte,
        Option.elim_none]
    | some move =>
      obtain ⟨token, z⟩ := move
      cases hm : midpoint z <;>
        simp only [proc, script, Script.run_ask, Script.run_ret, oracle, accepted, hs, h, hm,
          ↓reduceIte, Option.elim_some, Bool.false_eq_true]
  · simp only [proc, script, Script.run_ask, Script.run_ret, oracle, accepted, hs,
      Bool.false_eq_true, ↓reduceIte]

/-- A restoring right visit and the inverse left move return the cursor to its initial vertex.
Other shared registers can be changed by the right visit. -/
theorem run_proc_cursor (source : σ → Bool) (left : σ → Option (Fin K × σ))
    (midpoint : σ → Bool) (right : σ → Bool × σ) (undo : Fin K → σ → σ)
    {V : Type} (cursor : σ → V) (s : σ)
    (hright : ∀ z, cursor (right z).2 = cursor z)
    (hundo : ∀ {token z}, left s = some (token, z) → ∀ t, cursor t = cursor z →
      cursor (undo token t) = cursor s) :
    cursor (((proc K).script ()).run (oracle source left midpoint right undo) s).2 = cursor s := by
  rw [run_proc]
  split
  · cases h : left s with
    | none => rfl
    | some move =>
      obtain ⟨token, z⟩ := move
      simp only [Option.elim_some]
      split
      · exact hundo h _ (hright z)
      · exact hundo h z rfl
  · rfl

end Matrix.HierarchyParams.H4RankEnvironment.ProductVisit
