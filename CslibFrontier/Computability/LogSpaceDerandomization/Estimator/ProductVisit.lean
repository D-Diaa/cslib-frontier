/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Proc
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcGuard
import Mathlib.Tactic.DeriveFintype

/-!
# A restoring visit through a product line

After checking the source, the procedure moves through the left row port. It checks the
midpoint, runs the right visit if admitted, and reverses the left move even if the midpoint
or the right visit fails. The procedure saves a finite inverse port and the right visit's result.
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
  /-- Visit the right endpoint. A restoring visit returns to the midpoint. -/
  | right
  /-- Return to the source with the left row's inverse port. -/
  | undo (token : Fin K)
  deriving DecidableEq, Fintype

private inductive Phase (K : ℕ) (R : Type) where
  | start
  | source
  | left
  | midpoint (token : Fin K)
  | right (token : Fin K)
  | undo (result : R)
  deriving Fintype

/-- The responses are an inverse port, a test bit, or the right visit's result. -/
abbrev Answer (K : ℕ) (R : Type) := Fin K ⊕ (Bool ⊕ R)

variable {K : ℕ} {R : Type}

private def accepted : Option (Answer K R) → Bool
  | some (.inr (.inl b)) => b
  | _ => false

private def returned (fallback : R) : Option (Answer K R) → R
  | some (.inr (.inr r)) => r
  | _ => fallback

private def view (fallback : R) (restoreAfter : R → Bool) (check : Fin K → Bool) :
    Phase K R × Option (Answer K R) → (Phase K R × Request K) ⊕ R
  | (.start, _) => .inl (.source, .source)
  | (.source, a) => if accepted a then .inl (.left, .left) else .inr fallback
  | (.left, some (.inl token)) =>
    if check token then .inl (.midpoint token, .midpoint) else .inl (.undo fallback, .undo token)
  | (.left, _) => .inr fallback
  | (.midpoint token, a) =>
    if accepted a then .inl (.right token, .right) else .inl (.undo fallback, .undo token)
  | (.right token, a) =>
    let result := returned fallback a
    if restoreAfter result then .inl (.undo result, .undo token) else .inr result
  | (.undo r, _) => .inr r

private def script (fallback : R) (restoreAfter : R → Bool) (check : Fin K → Bool) :
    Script (Request K) (Answer K R) R :=
  .ask .source fun source =>
    if accepted (some source) then
      .ask .left fun
        | .inr _ => .ret fallback
        | .inl token =>
          if check token then
            .ask .midpoint fun midpoint =>
              if accepted (some midpoint) then
                .ask .right fun r =>
                  let result := returned fallback (some r)
                  if restoreAfter result then .ask (.undo token) fun _ => .ret result
                  else .ret result
              else .ask (.undo token) fun _ => .ret fallback
          else .ask (.undo token) fun _ => .ret fallback
    else .ret fallback

private noncomputable def makeProc (K : ℕ) [Fintype R] {Par : Type} [Finite Par]
    (encPar : Par ↪ List Bool) (fallback : R) (restoreAfter : R → Bool)
    (check : Par → Fin K → Bool) :
    Proc encPar (encFinite (Request K)) (encFinite (Answer K R)) (encFinite R) where
  Z := Phase K R
  enc := encFinite _
  start _ := .start
  view x := view fallback restoreAfter (check x.1) x.2
  script p := script fallback restoreAfter (check p)
  Saves p z q := ∃ c, view fallback restoreAfter (check p) c = .inl (z, q)
  Res _ _ := True
  start_space := budget_const _
  view_space := of_finite _
  follows := by
    intro p
    let v := view fallback restoreAfter (check p)
    refine ⟨.source, rfl, ⟨(.start, none), rfl⟩, fun a => ?_⟩
    change Script.Follows v _ (if accepted (some a) then _ else _) (.source, some a)
    split
    next ha =>
      have hv : v (.source, some a) = .inl (.left, .left) := by simp [v, view, ha]
      refine ⟨.left, hv, ⟨_, hv⟩, ?_⟩
      rintro (token | _)
      · change Script.Follows v _ (if check p token then _ else _) (.left, some (.inl token))
        by_cases ht : check p token
        · rw [ite_eq_left ht]
          have hv : v (.left, some (.inl token)) = .inl (.midpoint token, .midpoint) := by
            simp [v, view, ht]
          refine ⟨.midpoint token, hv, ⟨_, hv⟩, fun b => ?_⟩
          change Script.Follows v _ (if accepted (some b) then _ else _) (.midpoint token, some b)
          split
          next hb =>
            have hv : v (.midpoint token, some b) = .inl (.right token, .right) := by
              simp [v, view, hb]
            refine ⟨.right token, hv, ⟨_, hv⟩, fun r => ?_⟩
            dsimp only
            by_cases h : restoreAfter (returned fallback (some r))
            · rw [ite_eq_left h]
              have hu : v (.right token, some r) =
                  .inl (.undo (returned fallback (some r)), .undo token) := by
                simp only [v, view, h, ↓reduceIte]
              exact ⟨_, hu, ⟨(.right token, some r), hu⟩, fun _ => rfl⟩
            · rw [ite_eq_right h]
              simp only [Script.Follows, v, view, h, Bool.false_eq_true, ↓reduceIte]
          next hb =>
            have hv : v (.midpoint token, some b) = .inl (.undo fallback, .undo token) := by
              simp [v, view, hb]
            exact ⟨.undo fallback, hv, ⟨_, hv⟩, fun _ => rfl⟩
        · rw [ite_eq_right ht]
          have hv : v (.left, some (.inl token)) = .inl (.undo fallback, .undo token) := by
            simp [v, view, ht]
          exact ⟨.undo fallback, hv, ⟨_, hv⟩, fun _ => rfl⟩
      · rfl
    next ha => simp [Script.Follows, v, view, ha]
  all := by
    have h (q : Script (Request K) (Answer K R) R) : q.All (fun _ => True) := by
      induction q with
      | pure => trivial
      | liftBind _ _ ih => exact ih
    exact fun p => h (script fallback restoreAfter (check p))

/-- Visit a product line, using finite requests, answers and saved frames. The left move is
reversed after midpoint rejection. After a right visit the answer determines whether to undo. -/
noncomputable def proc (K : ℕ) [Fintype R] (fallback : R)
    (restoreAfter : R → Bool := fun _ => true) :
    Proc encUnit (encFinite (Request K)) (encFinite (Answer K R)) (encFinite R) :=
  makeProc K encUnit fallback restoreAfter (fun _ _ => true)

/-- Visit a product line only if the left move returns the supplied inverse port.
A mismatch reverses the move using the actual returned port before returning the fallback. -/
noncomputable def matchingProc (K : ℕ) [Fintype R] (fallback : R) (restoreAfter : R → Bool) :
    Proc (encFinite (Fin K)) (encFinite (Request K)) (encFinite (Answer K R)) (encFinite R) :=
  makeProc K (encFinite (Fin K)) fallback restoreAfter (fun i j => j == i)

/-- Start a left-only product move with a replayed expected port. A missing port rejects
before issuing a request, including when the available port set is empty. -/
noncomputable def optionalMatchingProc (K : ℕ) :
    Proc (encFinite (Option (Fin K))) (encFinite (Request K))
      (encFinite (Answer K Bool)) (encFinite Bool) :=
  let enc := encFinite (Option (Fin K))
  let k := makeProc K enc false (!·) (fun i j => some j == i)
  k.guard false (of_finite Option.isSome)

/-- Both a saved phase and a request have bounded encoded length for fixed inverse port count. -/
theorem proc_lengths (K : ℕ) [Fintype R] (fallback : R)
    (restoreAfter : R → Bool := fun _ => true) :
    ∃ c : ℕ, ∀ (z : (proc K fallback restoreAfter).Z) (q : Request K),
    ((proc K fallback restoreAfter).enc z).length + (encFinite (Request K) q).length ≤ c := by
  refine ⟨Nat.card (Phase K R) + Nat.card (Request K), fun z q => ?_⟩
  have hz := length_encFinite_lt (α := Phase K R) z
  exact Nat.add_le_add hz.le (length_encFinite_lt q).le

variable {σ : Type}

/-- Interpret the requests using the supplied source and midpoint tests and cursor operations. -/
@[expose] def oracle (source : σ → Bool) (left : σ → Option (Fin K × σ))
    (midpoint : σ → Bool) (right : σ → R × σ) (undo : Fin K → σ → σ) :
    Request K → σ → Answer K R × σ
  | .source, s => (.inr (.inl (source s)), s)
  | .left, s => (left s).elim (.inr (.inl false), s) fun (token, z) => (.inl token, z)
  | .midpoint, s => (.inr (.inl (midpoint s)), s)
  | .right, s => (.inr (.inr (right s).1), (right s).2)
  | .undo token, s => (.inr (.inl false), undo token s)

/-- A callback uses each argument only at the given shared state. -/
theorem oracle_at (source : σ → Bool) (left : σ → Option (Fin K × σ))
    (midpoint : σ → Bool) (right : σ → R × σ) (undo : Fin K → σ → σ)
    (q : Request K) (s : σ) :
    oracle source left midpoint right undo q s =
      oracle (fun _ => source s) (fun _ => left s) (fun _ => midpoint s)
        (fun _ => right s) (fun i _ => undo i s) q s := by cases q <;> rfl

/-- Route a finite product request through bounded-space local tests, a lower move or its
inverse. A failed left move returns the original shared state. -/
theorem budget_oracle {X : Type} {e : X ↪ List Bool} {es : σ ↪ List Bool} {B : X → ℕ}
    {source midpoint : X → Bool} {left : X → Option (Fin K × σ)}
    {right : X → R × σ} {undo : Fin K → X → σ} {q : X → Request K} {s : X → σ}
    [Finite R]
    (hs : ComputableInSpace s e es B)
    (hq : ComputableInSpace q e (encFinite (Request K)) B)
    (hsource : ComputableInSpace source e encBool B)
    (hleft : ComputableInSpace left e (encOption (encPair (encFinite (Fin K)) es)) B)
    (hmidpoint : ComputableInSpace midpoint e encBool B)
    (hright : ComputableInSpace right e (encPair (encFinite R) es) B)
    (hundo : ∀ i, ComputableInSpace (undo i) e es B) :
    ComputableInSpace (fun x => oracle (fun _ => source x) (fun _ => left x)
      (fun _ => midpoint x) (fun _ => right x) (fun i _ => undo i x) (q x) (s x))
      e (encPair (encFinite (Answer K R)) es) B := by
  let ea := encFinite (Answer K R)
  let ei := encFinite (Fin K)
  let guard (b : Bool) : Answer K R := .inr (.inl b)
  apply finite_cases (branch := fun tag x => oracle (fun _ => source x) (fun _ => left x)
    (fun _ => midpoint x) (fun _ => right x) (fun i _ => undo i x) tag (s x)) hq
  intro tag
  cases tag with
  | source => exact budget_prod (budget_finite (encC := ea) guard hsource) hs
  | midpoint => exact budget_prod (budget_finite (encC := ea) guard hmidpoint) hs
  | right =>
    exact budget_prod (budget_finite (encC := ea) (fun r => .inr (.inr r)) hright.fst')
      hright.snd'
  | undo i => exact budget_prod (budget_const (encB := ea) (guard false)) (hundo i)
  | left =>
    let em := encPair ei es
    have hnone := budget_prod (budget_const (encB := ea) (guard false))
      (budget_id (enc := es) (.refl _))
    have hsome := budget_prod (budget_finite (encC := ea) Sum.inl (snd es em).fst')
      (snd es em).snd'
    exact budget_comp_linear (optionElimSnd hnone hsome) (budget_prod hs hleft)

/-- Source and midpoint checks return guard replies while leaving the shared state alone. -/
theorem oracle_local (source : σ → Bool) (left : σ → Option (Fin K × σ))
    (midpoint : σ → Bool) (right : σ → R × σ) (undo : Fin K → σ → σ) (s : σ) :
    oracle source left midpoint right undo .source s = (.inr (.inl (source s)), s) ∧
    oracle source left midpoint right undo .midpoint s = (.inr (.inl (midpoint s)), s) :=
  ⟨rfl, rfl⟩

/-- The forward move returns an inverse token on success. A rejected forward move
restores the input state. An inverse returns the state supplied by the undo operation. -/
theorem oracle_motion (source : σ → Bool) (left : σ → Option (Fin K × σ))
    (midpoint : σ → Bool) (right : σ → R × σ) (undo : Fin K → σ → σ)
    (inverse : Option (Fin K)) (s : σ) :
    oracle source left midpoint right undo (inverse.elim .left .undo) s =
      inverse.elim
        ((left s).elim (.inr (.inl false), s) (fun (token, z) => (.inl token, z)))
        (fun token => (.inr (.inl false), undo token s)) := by
  cases inverse <;> rfl

/-- The right request passes through the right operation's answer and resulting state. -/
theorem oracle_right (source : σ → Bool) (left : σ → Option (Fin K × σ))
    (midpoint : σ → Bool) (right : σ → R × σ) (undo : Fin K → σ → σ) (s : σ) :
    oracle source left midpoint right undo .right s =
      (right s).map (fun r => .inr (.inr r)) id := by
  rfl

private theorem run_makeProc {Par : Type} [Finite Par] (encPar : Par ↪ List Bool)
    [Fintype R] (fallback : R) (restoreAfter : R → Bool) (check : Par → Fin K → Bool)
    (i : Par) (source : σ → Bool) (left : σ → Option (Fin K × σ))
    (midpoint : σ → Bool) (right : σ → R × σ) (undo : Fin K → σ → σ) (s : σ) :
    ((makeProc K encPar fallback restoreAfter check).script i).run
        (oracle source left midpoint right undo) s =
      if source s then
        (left s).elim (fallback, s) fun (token, z) =>
          if check i token && midpoint z then
            let result := right z
            (result.1, if restoreAfter result.1 then undo token result.2 else result.2)
          else (fallback, undo token z)
      else (fallback, s) := by
  by_cases hs : source s
  · cases h : left s with
    | none =>
      simp only [makeProc, script, Script.run_ask, Script.run_ret, oracle, accepted, returned,
        hs, h, ↓reduceIte, Option.elim_none]
    | some move =>
      obtain ⟨token, z⟩ := move
      cases ht : check i token <;> cases hm : midpoint z <;>
        by_cases hr : restoreAfter (right z).1 <;>
        simp only [makeProc, script, Script.run_ask, Script.run_ret, oracle, accepted, returned,
          hs, h, hm, ht, hr, ↓reduceIte, Option.elim_some, Bool.false_eq_true, Bool.and_self,
          Bool.false_and, Bool.true_and]
  · simp only [makeProc, script, Script.run_ask, Script.run_ret, oracle, accepted, returned, hs,
      Bool.false_eq_true, ↓reduceIte]

/-- A rejected midpoint triggers the inverse left move. Once the right visit is reached,
the configured predicate determines whether to use that inverse. -/
theorem run_proc_if [Fintype R] (fallback : R) (restoreAfter : R → Bool)
    (source : σ → Bool) (left : σ → Option (Fin K × σ))
    (midpoint : σ → Bool) (right : σ → R × σ) (undo : Fin K → σ → σ) (s : σ) :
    ((proc K fallback restoreAfter).script ()).run (oracle source left midpoint right undo) s =
      if source s then
        (left s).elim (fallback, s) fun (token, z) =>
          if midpoint z then
            let result := right z
            (result.1, if restoreAfter result.1 then undo token result.2 else result.2)
          else (fallback, undo token z)
      else (fallback, s) :=
  run_makeProc encUnit fallback restoreAfter (fun _ _ => true) () source left midpoint right undo s

/-- An accepted token continues exactly as in the ordinary product visit. A rejected token
returns the fallback after reversing the move. -/
theorem run_matchingProc [Fintype R] (fallback : R) (restoreAfter : R → Bool) (i : Fin K)
    (source : σ → Bool) (left : σ → Option (Fin K × σ))
    (midpoint : σ → Bool) (right : σ → R × σ) (undo : Fin K → σ → σ) (s : σ) :
    ((matchingProc K fallback restoreAfter).script i).run
        (oracle source left midpoint right undo) s =
      if source s then
        (left s).elim (fallback, s) fun (token, z) =>
          if token == i && midpoint z then
            let result := right z
            (result.1, if restoreAfter result.1 then undo token result.2 else result.2)
          else (fallback, undo token z)
      else (fallback, s) :=
  run_makeProc (encFinite (Fin K)) fallback restoreAfter (fun i j => j == i) i
    source left midpoint right undo s

/-- When replay supplies a port, the optional entry runs the matching-port script.
When replay fails, it returns at the original state without consulting the callback. -/
theorem run_optionalMatchingProc (i : Option (Fin K))
    (oracle : Request K → σ → Answer K Bool × σ) (s : σ) :
    ((optionalMatchingProc K).script i).run oracle s =
      i.elim (false, s) (fun j => ((matchingProc K false (!·)).script j).run oracle s) := by
  cases i with
  | none => rfl
  | some j =>
    change (script false (!·) (fun token => some token == some j)).run oracle s =
      (script false (!·) (fun token => token == j)).run oracle s
    rfl

/-- Only the finite product phase and the next request are stored across a callback. -/
theorem optionalMatchingProc_length (K : ℕ) :
    ∃ C : ℕ, ∀ (z : (optionalMatchingProc K).Z) (q : Request K),
      ((optionalMatchingProc K).enc z).length + (encFinite (Request K) q).length ≤ C := by
  refine ⟨Nat.card (Phase K Bool) + Nat.card (Request K), fun z q => ?_⟩
  have hz := length_encFinite_lt (α := Phase K Bool) z
  exact Nat.add_le_add hz.le (length_encFinite_lt q).le

/-- Use a product's left move alone, guarded by its two endpoints and the expected inverse port.
A mismatch or failed endpoint test restores the original state with the actual inverse port. -/
theorem run_matchingMove (i : Fin K) (source : σ → Bool) (left : σ → Option (Fin K × σ))
    (midpoint : σ → Bool) (undo : Fin K → σ → σ) (s : σ)
    (hundo : ∀ {token z}, left s = some (token, z) → undo token z = s) :
    ((matchingProc K false (!·)).script i).run
        (oracle source left midpoint (fun z => (true, z)) undo) s =
      ((left s).filter fun (token, z) => source s && token == i && midpoint z).elim
        (false, s) (fun (_, z) => (true, z)) := by
  rw [run_matchingProc]
  cases hl : left s with
  | none => cases source s <;> rfl
  | some move =>
    obtain ⟨token, z⟩ := move
    cases hs : source s <;> cases ht : token == i <;> cases hz : midpoint z <;>
      simp only [ht, hz, Option.filter, Option.elim_some, Option.elim_none, ↓reduceIte,
        Bool.false_eq_true, Bool.false_and, Bool.true_and, Bool.not_true, hundo hl]

/-- In the default restoring mode, a successful left move is always reversed. -/
theorem run_proc [Fintype R] (fallback : R) (source : σ → Bool) (left : σ → Option (Fin K × σ))
    (midpoint : σ → Bool) (right : σ → R × σ) (undo : Fin K → σ → σ) (s : σ) :
    ((proc K fallback).script ()).run (oracle source left midpoint right undo) s =
      if source s then
        (left s).elim (fallback, s) fun (token, z) =>
          let result := if midpoint z then right z else (fallback, z)
          (result.1, undo token result.2)
      else (fallback, s) := by
  rw [run_proc_if]
  split
  · cases h : left s with
    | none => rfl
    | some move =>
      obtain ⟨token, z⟩ := move
      simp only [Option.elim_some]
      split <;> rfl
  · rfl

/-- A guarded read of a port visits its endpoint and then returns along the inverse port.
A missing port or a rejected endpoint gives the fallback without running the read callback. -/
theorem run_portRead {V : Type} [Fintype R] (fallback : R) (position : Option V)
    (cursor : σ → V) (left : σ → Option (Fin K × σ)) (permit : V → Bool)
    (read : V → R) (right : σ → R × σ) (undo : Fin K → σ → σ) (s : σ)
    (hleft : (left s).map (fun (_, z) => cursor z) = position)
    (hright : ∀ {token z}, left s = some (token, z) → permit (cursor z) →
      right z = (read (cursor z), z))
    (hundo : ∀ {token z}, left s = some (token, z) → undo token z = s) :
    ((proc K fallback).script ()).run (oracle (fun _ => true) left (permit ∘ cursor) right undo) s =
      ((position.filter permit).elim fallback read, s) := by
  rw [run_proc, ← hleft]
  cases h : left s with
  | none => rfl
  | some move =>
    obtain ⟨token, z⟩ := move
    by_cases hz : permit (cursor z)
    · simp [Option.filter, hz, hright h hz, hundo h]
    · simp [Option.filter, hz, hundo h]

/-- A restoring right visit and the inverse left move return the cursor to its initial vertex.
Other shared registers can be changed by the right visit. -/
theorem run_proc_cursor [Fintype R] (fallback : R) (source : σ → Bool)
    (left : σ → Option (Fin K × σ)) (midpoint : σ → Bool) (right : σ → R × σ) (undo : Fin K → σ → σ)
    {V : Type} (cursor : σ → V) (s : σ)
    (hright : ∀ z, cursor (right z).2 = cursor z)
    (hundo : ∀ {token z}, left s = some (token, z) → ∀ t, cursor t = cursor z →
      cursor (undo token t) = cursor s) :
    cursor (((proc K fallback).script ()).run (oracle source left midpoint right undo) s).2 =
      cursor s := by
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
