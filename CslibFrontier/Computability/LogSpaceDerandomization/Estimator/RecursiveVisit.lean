/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CopyParentRead
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CursorMoves
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorSpace
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ProductVisit

/-!
# Recursive descriptor visits

The endpoint of a recursive descriptor is computed from its child row lookups. A product checks
the intermediate vertex between its two lookups. A copy enters through its source symbol and
completes through its target symbol. Both reuse the same source and terminal word tests as a
visit to an exact line.

`Desc.recursiveVisit_eq_pos_of_ne_exact` proves agreement with the sparse term endpoint when
the child lookups give the port positions. Only lookups whose clock has decreased by the
descriptor's slack are used.

`Desc.restoringCopyVisit_cursor` proves that the copy procedure restores the source cursor.
`Desc.restoringCopyVisit_succeeds` identifies its successful result with an accepted endpoint.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib.Probability NormalizedMoments

/-- A natural-register lookup reads the mathematical row ports at budgets below the caller's
budget by at least the group slack. -/
abbrev PortSystem.PositionReadAgrees {HP : FourthRootHierarchyParams 16 1 16 32 8}
    {P N : ℕ} [Fact P.Prime] {B : HierarchyBase HP} {E : ℕ → Estimates P HP}
    (Q : PortSystem B E N) (M d : ℕ) (lookup : RowCallData HP.m → ℕ → Option ℕ) : Prop :=
  ∀ (task : RowTask P HP) (clock : ℕ) (env : Environment P 3) (port : Fin N) (z : ZMod P),
    clock + d ≤ M → lookup ⟨.ofTask task, clock, ofEnv env, port.val⟩ z.val =
      (Q.pos task clock env z port).map ZMod.val

/-- Operations used by a restoring descriptor endpoint test on a shared cursor. -/
structure DescriptorVisitOracle (m K : ℕ) (S : Type) where
  /-- Read the current cursor. -/
  cursor : S → ℕ
  /-- Set the cursor for the reversible copy moves. -/
  move : ℕ → S → S
  /-- Move to a product's midpoint, returning its inverse token. -/
  left : RowCallData m → S → Option (Fin K × S)
  /-- Test an earlier port at its endpoint, then return to its source. -/
  read : RowCallData m → (ℕ → Bool) → S → Bool × S
  /-- Undo a successful midpoint move after the right visit. -/
  undo : RowCallData m → Fin K → S → S

/-- Agreement with the earlier port positions and the cursor restoration laws. -/
structure DescriptorVisitOracle.Agrees {m K : ℕ} {S : Type}
    (o : DescriptorVisitOracle m K S) (lookup : RowCallData m → ℕ → Option ℕ) : Prop where
  /-- Setting the cursor stores the requested position. -/
  move_cursor : ∀ z s, o.cursor (o.move z s) = z
  /-- The midpoint move succeeds precisely at the port's position. -/
  left_pos : ∀ r s, (o.left r s).map (fun b => o.cursor b.2) = lookup r (o.cursor s)
  /-- A port test reports acceptance at the port's position. -/
  read_test : ∀ r check s, (o.read r check s).1 = ((lookup r (o.cursor s)).filter check).isSome
  /-- A port test returns to its source. -/
  read_cursor : ∀ r check s, o.cursor (o.read r check s).2 = o.cursor s
  /-- The inverse token restores the source from the midpoint. -/
  undo_cursor : ∀ r s token z, o.left r s = some (token, z) → ∀ t, o.cursor t = o.cursor z →
    o.cursor (o.undo r token t) = o.cursor s

namespace Desc

variable {m : ℕ}

private noncomputable def recursiveEndpoint (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) (lookup : RowCallData m → ℕ → Option ℕ) (x : ℕ) :
    Option ℕ := do
  let first ← D.firstRowCall p τ rounds N M d P σ
  match D.kind with
  | .product => do
    let mid ← (lookup first x).filter (first.acceptsMidpoint P)
    let second ← D.secondRowCall p τ rounds N M d P σ
    lookup second mid
  | .copy i j => do
    if D.right % N ≠ 0 then none else
      let entered := copyEnter m i x
      if entered.1 then
        let parent ← lookup first entered.2
        childNat m P parent j
      else none
  | _ => if D.right % N = 0 then lookup first x else none

/-- Find a recursive descriptor's endpoint by asking for the positions of its child row ports.
An exact descriptor has no recursive endpoint. -/
noncomputable def recursiveVisit (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) (lookup : RowCallData m → ℕ → Option ℕ) (x : ℕ) :
    Option ℕ := do
  let visit ← D.visitPrelude p τ M d P σ x
  (D.recursiveEndpoint p τ rounds N M d P σ lookup x).filter
    (τ.frame.terminalFits P m visit.terminalExponent visit.word σ)

/-! ### A restoring product visit -/

variable {S : Type} {K : ℕ}

private def enterSource (i : Fin (m + 1)) (cursor : S → ℕ) (move : ℕ → S → S)
    (s : S) : Bool × S :=
  let next := copyEnter m i (cursor s)
  (next.1, if next.1 then move next.2 s else s)

private def copyTerminal (τ : RowTaskData m) (P : ℕ) (σ : EnvData 3)
    (v : DescVisitData) (j : Fin (m + 1)) (parent : ℕ) : Bool :=
  (childNat m P parent j).any (τ.frame.terminalFits P m v.terminalExponent v.word σ)

/-- Enter a copy's source parent, visit the lower row port there, and restore the cursor.
The lower visit checks the target symbol and terminal word at the child's destination. -/
noncomputable def restoringCopyVisit {R : Type} [Finite R] (fallback : R)
    (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) (cursor : S → ℕ) (move : ℕ → S → S)
    (read : RowCallData m → (ℕ → Bool) → S → R × S) (s : S) : R × S :=
  if D.right % N ≠ 0 then (fallback, s)
  else
    match D.kind, D.visitPrelude p τ M d P σ (cursor s), D.firstRowCall p τ rounds N M d P σ with
    | .copy i j, some v, some r =>
      let restore s := move (copyComplete m P i (cursor s)).2 s
      ((CopyParentRead.proc fallback).script ()).run
        (CopyParentRead.oracle (enterSource i cursor move)
          (read r (copyTerminal τ P σ v j)) restore) s
    | _, _, _ => (fallback, s)

/-- A copy visit restores the caller's cursor if the lower visit preserves its own cursor. -/
theorem restoringCopyVisit_cursor {R : Type} [Finite R] (fallback : R)
    (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) (cursor : S → ℕ) (move : ℕ → S → S)
    (read : RowCallData m → (ℕ → Bool) → S → R × S)
    (hmove : ∀ z s, cursor (move z s) = z)
    (hread : ∀ r check s, cursor (read r check s).2 = cursor s)
    (s : S) (hcur : cursor s < P) (i j : Fin (m + 1)) (hk : D.kind = .copy i j) :
    cursor (D.restoringCopyVisit fallback p τ rounds N M d P σ cursor move read s).2 =
      cursor s := by
  by_cases hport : D.right % N = 0
  · cases hv : D.visitPrelude p τ M d P σ (cursor s) with
    | none => simp [restoringCopyVisit, hport, hk, hv]
    | some v =>
      cases hr : D.firstRowCall p τ rounds N M d P σ with
      | none => simp [restoringCopyVisit, hport, hk, hv, hr]
      | some r =>
        cases he : copyEnter m i (cursor s) with
        | mk b parent =>
          cases b
          · simp [restoringCopyVisit, hport, hk, hv, hr, CopyParentRead.run_proc, enterSource, he]
          · have hundo := (copyEnter_eq_true_iff_copyComplete hcur).mp he
            simp [restoringCopyVisit, hport, hk, hv, hr, CopyParentRead.run_proc, enterSource, he,
              hread, hmove, hundo]
  · simp [restoringCopyVisit, hport]

/-- With a lower lookup that checks its endpoint, the copy visit reports whether the
recursive descriptor reaches an accepted endpoint. -/
theorem restoringCopyVisit_succeeds (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) (cursor : S → ℕ) (move : ℕ → S → S)
    (read : RowCallData m → (ℕ → Bool) → S → Bool × S)
    (lookup : RowCallData m → ℕ → Option ℕ)
    (hmove : ∀ z s, cursor (move z s) = z)
    (hread : ∀ r check s, (read r check s).1 = ((lookup r (cursor s)).filter check).isSome)
    (s : S) (i j : Fin (m + 1)) (hk : D.kind = .copy i j) :
    (D.restoringCopyVisit false p τ rounds N M d P σ cursor move read s).1 =
      (D.recursiveVisit p τ rounds N M d P σ lookup (cursor s)).isSome := by
  cases hv : D.visitPrelude p τ M d P σ (cursor s) with
  | none => simp [restoringCopyVisit, recursiveVisit, hv, hk]
  | some v =>
    cases hr : D.firstRowCall p τ rounds N M d P σ with
    | none => simp [restoringCopyVisit, recursiveVisit, recursiveEndpoint, hr, hk, hv]
    | some r =>
      by_cases hport : D.right % N = 0
      · cases he : copyEnter m i (cursor s) with
        | mk b parent =>
          cases b
          · simp [restoringCopyVisit, recursiveVisit, recursiveEndpoint, CopyParentRead.run_proc,
              enterSource, hv, hr, hk, hport, he]
          · simp only [restoringCopyVisit, hv, hr, hk, hport, ↓reduceIte,
              CopyParentRead.run_proc, enterSource, he, hread, hmove, recursiveVisit,
              recursiveEndpoint, bind, Option.bind_some]
            cases lookup r parent <;> simp [copyTerminal]
      · simp [restoringCopyVisit, recursiveVisit, recursiveEndpoint, hk, hv, hr, hport]

/-- Run the restoring product procedure on a stored descriptor. The right visit runs the
terminal check at its endpoint, using the original environment. The callbacks supply the
two child row operations and the inverse of the left move. -/
noncomputable def restoringProductVisit {R : Type} [Fintype R] (fallback : R)
    (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) (cursor : S → ℕ)
    (left : RowCallData m → S → Option (Fin K × S))
    (right : RowCallData m → (ℕ → Bool) → S → R × S)
    (undo : RowCallData m → Fin K → S → S) (s : S) : R × S :=
  let first := D.firstRowCall p τ rounds N M d P σ
  let second := D.secondRowCall p τ rounds N M d P σ
  let visit := D.visitContext p τ M d P σ
  let source s := decide (D.kind = .product) && (D.visitPrelude p τ M d P σ (cursor s)).isSome
  let midpoint s := first.any fun r => r.acceptsMidpoint P (cursor s)
  let goRight s := (do
    let r ← second
    let v ← visit
    return right r (τ.frame.terminalFits P m v.terminalExponent v.word σ) s).getD (fallback, s)
  ((ProductVisit.proc K fallback).script ()).run
    (ProductVisit.oracle source (fun s => first.bind fun r => left r s) midpoint goRight
      (fun token s => first.elim s fun r => undo r token s)) s

/-- The guarded visit obtains the right operation's result at the admitted midpoint and
passes its returned state to the inverse left move. -/
theorem restoringProductVisit_at_midpoint {R : Type} [Fintype R] (fallback : R)
    (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) (cursor : S → ℕ)
    (left : RowCallData m → S → Option (Fin K × S))
    (right : RowCallData m → (ℕ → Bool) → S → R × S)
    (undo : RowCallData m → Fin K → S → S) (s z : S)
    (first second : RowCallData m) (v : DescVisitData) (token : Fin K)
    (hk : D.kind = .product) (hv : D.visitPrelude p τ M d P σ (cursor s) = some v)
    (hf : D.firstRowCall p τ rounds N M d P σ = some first)
    (hs : D.secondRowCall p τ rounds N M d P σ = some second)
    (hl : left first s = some (token, z)) (hm : first.acceptsMidpoint P (cursor z)) :
    let r := right second (τ.frame.terminalFits P m v.terminalExponent v.word σ) z
    D.restoringProductVisit fallback p τ rounds N M d P σ cursor left right undo s =
      (r.1, undo first token r.2) := by
  rw [restoringProductVisit, ProductVisit.run_proc]
  simp [hk, hv, hf, hs, hl, hm, D.visitContext_eq_some_of_visitPrelude hv]

/-- A product visit restores the caller's cursor if the right visit restores its own cursor
and the left port token reverses the left move. -/
theorem restoringProductVisit_cursor {R : Type} [Fintype R] (fallback : R)
    (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) (cursor : S → ℕ)
    (left : RowCallData m → S → Option (Fin K × S))
    (right : RowCallData m → (ℕ → Bool) → S → R × S)
    (undo : RowCallData m → Fin K → S → S) (s : S)
    (hright : ∀ r check z, cursor (right r check z).2 = cursor z)
    (hundo : ∀ {r token z}, left r s = some (token, z) → ∀ t, cursor t = cursor z →
      cursor (undo r token t) = cursor s) :
    cursor (D.restoringProductVisit fallback p τ rounds N M d P σ cursor left right undo s).2 =
      cursor s := by
  unfold restoringProductVisit
  apply ProductVisit.run_proc_cursor
  · intro z
    cases D.secondRowCall p τ rounds N M d P σ with
    | none => simp
    | some row =>
      cases D.visitContext p τ M d P σ <;> simp [hright]
  · intro token z h t ht
    cases hf : D.firstRowCall p τ rounds N M d P σ with
    | none => simp [hf] at h
    | some r =>
      simp only [hf, Option.bind_some] at h
      simpa only [hf, Option.elim_some] using hundo h t ht

/-- The product procedure reports whether the recursive visit reaches an accepted endpoint.
Its left move presents that row's port position, and the right visit evaluates the supplied
terminal predicate at its own row's port position. -/
theorem restoringProductVisit_succeeds (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) (cursor : S → ℕ)
    (left : RowCallData m → S → Option (Fin K × S))
    (right : RowCallData m → (ℕ → Bool) → S → Bool × S)
    (undo : RowCallData m → Fin K → S → S) (lookup : RowCallData m → ℕ → Option ℕ)
    (hkind : D.kind = .product)
    (hleft : ∀ r s, (left r s).map (fun b => cursor b.2) = lookup r (cursor s))
    (hright : ∀ r check s, (right r check s).1 = ((lookup r (cursor s)).filter check).isSome)
    (s : S) :
    (D.restoringProductVisit false p τ rounds N M d P σ cursor left right undo s).1 =
      (D.recursiveVisit p τ rounds N M d P σ lookup (cursor s)).isSome := by
  rw [restoringProductVisit, ProductVisit.run_proc, recursiveVisit]
  cases hvisit : D.visitPrelude p τ M d P σ (cursor s) with
  | none => simp
  | some v =>
    have hc := D.visitContext_eq_some_of_visitPrelude hvisit
    simp only [hkind, decide_true, Option.isSome_some, Bool.and_self, ↓reduceIte,
      bind, Option.bind_some, recursiveEndpoint]
    cases hf : D.firstRowCall p τ rounds N M d P σ with
    | none => simp
    | some first =>
      simp only [Option.bind_some]
      have hlook := (hleft first s).symm
      rw [hlook]
      cases hl : left first s with
      | none => simp
      | some move =>
        obtain ⟨token, z⟩ := move
        by_cases hm : first.acceptsMidpoint P (cursor z)
        · cases hs : D.secondRowCall p τ rounds N M d P σ <;>
            simp [hc, hm, hright, Option.filter_some]
        · simp [hm, Option.filter_some]

/-- Run the test for an endpoint of a recursive descriptor. All branches use the visits
for their corresponding row calls and return to the source cursor. -/
noncomputable def restoringVisit (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) (o : DescriptorVisitOracle m K S) (s : S) :
    Bool × S :=
  match D.kind with
  | .exact => (false, s)
  | .copy _ _ => D.restoringCopyVisit false p τ rounds N M d P σ o.cursor o.move o.read s
  | .product => D.restoringProductVisit false p τ rounds N M d P σ o.cursor o.left o.read o.undo s
  | _ =>
    if D.right % N ≠ 0 then (false, s)
    else
      match D.visitPrelude p τ M d P σ (o.cursor s), D.firstRowCall p τ rounds N M d P σ with
      | some v, some r =>
        o.read r (τ.frame.terminalFits P m v.terminalExponent v.word σ) s
      | _, _ => (false, s)

/-- The native recursive visit accepts exactly when an endpoint passes the descriptor's tests,
and restores the source cursor. -/
theorem restoringVisit_spec (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) (o : DescriptorVisitOracle m K S)
    (lookup : RowCallData m → ℕ → Option ℕ) (ho : o.Agrees lookup)
    (s : S) (hcur : o.cursor s < P) (hne : D.kind ≠ .exact) :
    let result := D.restoringVisit p τ rounds N M d P σ o s
    result.1 = (D.recursiveVisit p τ rounds N M d P σ lookup (o.cursor s)).isSome ∧
      o.cursor result.2 = o.cursor s := by
  dsimp only
  cases hk : D.kind with
  | exact => exact (hne hk).elim
  | copy i j =>
    simp only [restoringVisit, hk]
    exact ⟨D.restoringCopyVisit_succeeds p τ rounds N M d P σ o.cursor o.move o.read lookup
      ho.move_cursor ho.read_test s i j hk,
      D.restoringCopyVisit_cursor false p τ rounds N M d P σ o.cursor o.move o.read
        ho.move_cursor ho.read_cursor s hcur i j hk⟩
  | product =>
    simp only [restoringVisit, hk]
    exact ⟨D.restoringProductVisit_succeeds p τ rounds N M d P σ o.cursor o.left o.read o.undo
      lookup hk ho.left_pos ho.read_test s,
      D.restoringProductVisit_cursor false p τ rounds N M d P σ o.cursor o.left o.read o.undo s
        ho.read_cursor (fun h => ho.undo_cursor _ s _ _ h)⟩
  | prep | direct | neg =>
    cases hv : D.visitPrelude p τ M d P σ (o.cursor s) with
    | none => simp [restoringVisit, recursiveVisit, hk, hv]
    | some v =>
      cases hr : D.firstRowCall p τ rounds N M d P σ with
      | none => simp [restoringVisit, recursiveVisit, recursiveEndpoint, hk, hv, hr]
      | some r =>
        by_cases hp : D.right % N = 0 <;>
          simp [restoringVisit, recursiveVisit, recursiveEndpoint, hk, hv, hr, hp, ho.read_test,
            ho.read_cursor]

section Agreement

variable {HP : FourthRootHierarchyParams 16 1 16 32 8} {P N : ℕ} [Fact P.Prime] [NeZero N]
  {B : HierarchyBase HP} {E : ℕ → Estimates P HP} (Q : PortSystem B E N)
  (D : Desc HP.m) (p : EstimatorParams) (τ : RowTask P HP) {M d : ℕ}
  (σ : Environment P 3) (lookup : RowCallData HP.m → ℕ → Option ℕ)
  (hlookup : Q.PositionReadAgrees M d lookup)

include hlookup in
private theorem recursiveEndpoint_eq_termPt (hadm : D.Admissible p τ M d)
    (hne : D.kind ≠ .exact) (x : ZMod P) :
    D.recursiveEndpoint p (.ofTask τ) HP.k N M d P (ofEnv σ) lookup x.val =
      (Q.termPt τ (D.line τ.frame.a d) (D.budget τ.frame.a M d) (D.move τ p.walk M d σ)
        x (D.ports N)).map ZMod.val := by
  classical
  have hport : D.right % N = 0 ↔ (D.ports N).2 = 0 := by
    rw [Fin.ext_iff]
    rfl
  have hleftVal : (D.ports N).1.val = D.left % N := rfl
  have hrightVal : (D.ports N).2.val = D.right % N := rfl
  have hscale : (RowTaskData.ofTask τ).frame.a = τ.frame.a := rfl
  have hchild (task : RowTask P HP) (port : Fin N) (z : ZMod P) :
      lookup ⟨.ofTask task, D.budget τ.frame.a M d, ofEnv (D.move τ p.walk M d σ), port.val⟩
        z.val = (Q.pos task (D.budget τ.frame.a M d) (D.move τ p.walk M d σ) z port).map ZMod.val :=
    hlookup task _ _ port z hadm.budget_add_slack_le
  have hsingle (task : RowTask P HP) :
      (if D.right % N = 0 then
        lookup ⟨.ofTask task, D.budget τ.frame.a M d, ofEnv (D.move τ p.walk M d σ), D.left % N⟩
          x.val else none) =
        (PortSystem.single
          (Q.pos task (D.budget τ.frame.a M d) (D.move τ p.walk M d σ) x) (D.ports N)).map
          ZMod.val := by
    by_cases hz : D.right % N = 0
    · simpa only [PortSystem.single, hz, hport.mp hz, ↓reduceIte, hleftVal] using
        hchild task (D.ports N).1 x
    · simp only [PortSystem.single, hz, hport.not.mp hz, ↓reduceIte, Option.map_none]
  unfold recursiveEndpoint
  rw [D.firstRowCall_of_admissible p τ σ hadm, DescKind.firstRowTask_ofTask]
  cases hk : D.kind with
  | prep =>
    by_cases hprep : τ.hasPrep
    · simpa only [hk, hprep, Option.map_some, Desc.line, DescKind.line, PortSystem.termPt,
        ↓reduceIte, bind, Option.bind_some] using hsingle τ.preparation
    · simp [hk, hprep, Desc.line, DescKind.line, PortSystem.termPt]
  | direct =>
    simpa only [hk, Option.map_some, Desc.line, DescKind.line, PortSystem.termPt, PortSystem.linePt,
      bind, Option.bind_some]
      using hsingle (τ.direct (D.exponent τ.frame.a d))
  | neg =>
    simpa only [hk, Option.map_some, Desc.line, DescKind.line, PortSystem.termPt, PortSystem.linePt,
      bind, Option.bind_some]
      using hsingle τ.negative
  | exact => exact (hne hk).elim
  | product =>
    cases hl : τ.leftKind with
    | none => simp [hk, hl, Desc.line, DescKind.line, PortSystem.termPt, PortSystem.linePt]
    | some κ =>
      simp only [hk, hl, Option.map_some, Desc.line, DescKind.line,
        PortSystem.termPt, PortSystem.linePt]
      rw [D.secondRowCall_of_product p (.ofTask τ) HP.k N M d P (ofEnv σ) hk,
        D.firstRowCall_of_admissible p τ σ hadm, DescKind.firstRowTask_ofTask]
      simp only [hk, hl, Option.map_some, bind, Option.bind_some]
      have hleft := hchild (τ.left κ) (D.ports N).1 x
      rw [hleftVal] at hleft
      rw [hleft]
      cases hz : Q.pos (τ.left κ) (D.budget τ.frame.a M d) (D.move τ p.walk M d σ) x
        (D.ports N).1 with
      | none => rfl
      | some z =>
        have hm := RowCallData.acceptsMidpoint_of_left τ κ (D.move τ p.walk M d σ) z
          (D.budget τ.frame.a M d) (D.left % N)
        by_cases hy : τ.leftFrame.Y (copyBase P HP) τ.stage (D.move τ p.walk M d σ) z
        · simpa only [Option.map_some, Option.filter_some, hm.mpr hy, decide_eq_true_eq, hy,
            ↓reduceIte, Option.bind_some, ← RowTaskData.ofTask_right, hrightVal, hscale] using
            hchild (τ.right (D.exponent τ.frame.a d)) (D.ports N).2 z
        · simp only [Option.map_some, Option.filter_some, decide_eq_true_eq, hy, Bool.false_eq_true,
            Bool.eq_false_iff.mpr (hy ∘ hm.mp), ↓reduceIte, Option.bind_none, Option.map_none]
  | copy i j =>
    simp only [hk, Option.map_some, Desc.line, DescKind.line, PortSystem.termPt, PortSystem.linePt,
      PortSystem.single, bind, Option.bind_some]
    by_cases hp : D.right % N = 0
    · simp only [hp, hport.mp hp, ne_eq, not_true_eq_false, ↓reduceIte]
      by_cases hs : HierarchyBase.symbol HP x = i
      · let u := HierarchyBase.parent HP x
        have he := (copyEnter_eq_true_iff i x u).mpr ⟨hs, rfl⟩
        have hleft := hchild (τ.copy (D.exponent τ.frame.a d) i j) (D.ports N).1 u
        rw [hleftVal] at hleft
        simp only [he, hs, ↓reduceIte]
        rw [hleft]
        cases Q.pos (τ.copy (D.exponent τ.frame.a d) i j) (D.budget τ.frame.a M d)
          (D.move τ p.walk M d σ) u (D.ports N).1 with
        | none => rfl
        | some z =>
          simp only [Option.map_some, Option.bind_some]
          rw [← childVertex_map_val]
      · have he : x.val % (HP.m + 1) ≠ i.val := by
          simpa only [HierarchyBase.symbol, Fin.ext_iff] using hs
        simp only [copyEnter, he, hs, ↓reduceIte, Bool.false_eq_true, Option.map_none]
    · simp only [hp, hport.not.mp hp, ne_eq, not_false_eq_true, ↓reduceIte, Option.bind_none]
      split <;> rfl

include hlookup in
/-- Given the child row port positions, the recursive visit computes the sparse descriptor
endpoint, with the original environment used for the terminal word test. -/
theorem recursiveVisit_eq_pos_of_ne_exact (hne : D.kind ≠ .exact) (x : ZMod P) :
    D.recursiveVisit p (.ofTask τ) HP.k N M d P (ofEnv σ) lookup x.val =
      (D.pos Q p τ M d σ x).map ZMod.val := by
  classical
  rw [recursiveVisit, D.visitPrelude_ofTask, Desc.pos]
  split_ifs with h
  · simp only [bind, Option.bind_some]
    rw [D.recursiveEndpoint_eq_termPt Q p τ σ lookup hlookup h.1 hne]
    cases Q.termPt τ (D.line τ.frame.a d) (D.budget τ.frame.a M d) (D.move τ p.walk M d σ)
      x (D.ports N) with
    | none => rfl
    | some y =>
      simp only [Option.map_some, Option.filter_some, RowTaskData.ofTask]
      have ht := RowFrameData.terminalFits_ofFrame (HP := HP) τ.frame (D.kind.mask τ.frame)
        (wordOfNat 3 (D.steps p.walk τ.frame.a M d) D.word) σ y
      change _ = true ↔ τ.frame.TerminalFits (copyBase P HP) (D.kind.mask τ.frame)
        (D.letters p.walk τ.frame.a M d) σ y at ht
      by_cases hy : τ.frame.TerminalFits (copyBase P HP) (D.kind.mask τ.frame)
        (D.letters p.walk τ.frame.a M d) σ y
      · simp only [ht.mpr hy, decide_eq_true_eq, hy, ↓reduceIte, Option.map_some]
      · simp only [Bool.eq_false_iff.mpr (hy ∘ ht.mp), decide_eq_true_eq, hy, Bool.false_eq_true,
          ↓reduceIte, Option.map_none]
  · rfl

end Agreement

end Desc

end Matrix.HierarchyParams.H4RankEnvironment
