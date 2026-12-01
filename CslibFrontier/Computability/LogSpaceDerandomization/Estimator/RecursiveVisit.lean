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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite

/-!
# Recursive descriptor visits

The endpoint of a recursive descriptor is computed from its child row lookups. A product checks
the intermediate vertex between its two lookups. A copy enters through its source symbol and
completes through its target symbol. Both reuse the same source and terminal word tests as a
visit to an exact line.

`Desc.recursiveVisit_eq_pos_of_ne_exact` proves agreement with the sparse term endpoint when
the child lookups give the port positions. Only lookups whose clock has decreased by the
descriptor's slack are used.

`Desc.restoringVisit_spec` proves that the supplied action runs at the accepted endpoint
and that the visit restores the source cursor.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib.Probability NormalizedMoments
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

/-- A natural-register lookup reads the mathematical row ports at budgets below the caller's
budget by at least the group slack. -/
abbrev PortSystem.PositionReadAgrees {HP : FourthRootHierarchyParams 16 1 16 32 8}
    {P N : ℕ} [Fact P.Prime] {B : HierarchyBase HP} {E : ℕ → Estimates P HP}
    (Q : PortSystem B E N) (M d : ℕ) (lookup : RowCallData HP.m → ℕ → Option ℕ) : Prop :=
  ∀ (task : RowTask P HP) (clock : ℕ) (env : Environment P 3) (port : Fin N) (z : ZMod P),
    clock + d ≤ M → lookup ⟨.ofTask task, clock, ofEnv env, port.val⟩ z.val =
      (Q.pos task clock env z port).map ZMod.val

/-- The caller's terminal test and optional copy symbol, reconstructed for use at a visited
port. This is temporary register data. A suspended visit can reconstruct it from its descriptor
and owner context. -/
structure DescEndpointMap (m : ℕ) where
  /-- The prime modulus used by the row. -/
  modulus : ℕ
  /-- The original row frame. -/
  frame : RowFrameData
  /-- The exponent at which to test the terminal. -/
  exponent : ℕ
  /-- The letters used for the terminal check. -/
  word : List (Letter 3)
  /-- The original environment for the terminal check. -/
  environment : EnvData 3
  /-- The target symbol appended to a copy's parent endpoint, when present. -/
  copyTarget : Option (Fin (m + 1))

noncomputable section

variable {m : ℕ}

/-- Frame the binary modulus, row frame, binary exponent, word and environment, in that order.
The final option tags the presence of a fixed-width copy target. -/
enc_structure encDescEndpointMap : DescEndpointMap m where
  modulus : encNat, frame : encRowFrameData, exponent : encNat, word : (encWord 3),
  environment : (encEnvData 3), copyTarget : (encOption (encFinite (Fin (m + 1))))

end

/-- Complete a copy when necessary, then test the resulting endpoint. -/
def DescEndpointMap.resolve {m : ℕ} (d : DescEndpointMap m) (y : ℕ) : Option ℕ :=
  let accepts := d.frame.terminalFits d.modulus m d.exponent d.word d.environment
  match d.copyTarget with
  | none => Option.guard accepts y
  | some j => (childNat m d.modulus y j).filter accepts

/-- Resolving the caller's endpoint fits the common register budget. -/
theorem DescEndpointMap.budget_resolve {m : ℕ} {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {d : α → DescEndpointMap m} {y : α → ℕ}
    (hd : ComputableInSpace d enc encDescEndpointMap S) (hy : ComputableInSpace y enc encNat S) :
    ComputableInSpace (fun x => (d x).resolve (y x)) enc (encOption encNat) S := by
  let hc := encDescEndpointMap_copyTarget_budget hd
  let hP := encDescEndpointMap_modulus_budget hd
  let hv := budget_ite (budget_optionIsSome hc) (budget_childNat m hP hy (budget_optionGetD 0 hc))
    (budget_optionSome hy)
  let ht := RowFrameData.budget_terminalFits m (encDescEndpointMap_frame_budget hd) hP
    (encDescEndpointMap_exponent_budget hd) (encDescEndpointMap_word_budget hd)
    (encDescEndpointMap_environment_budget hd) (budget_optionGetD 0 hv)
  refine (budget_ite (budget_boolAnd (budget_optionIsSome hv) ht) hv (budget_const none)).of_enc_eq
    fun x => ?_
  cases hs : (d x).copyTarget with
  | none => simp [DescEndpointMap.resolve, Option.guard, hs]
  | some j =>
    cases ht' : childNat m (d x).modulus (y x) j <;>
      simp [DescEndpointMap.resolve, Option.filter, hs, ht']

/-- Operations used by a restoring descriptor endpoint test on a shared cursor. -/
structure DescriptorVisitOracle (m K : ℕ) (S R : Type) where
  /-- Read the current cursor. -/
  cursor : S → ℕ
  /-- Set the cursor for the reversible copy moves. -/
  move : ℕ → S → S
  /-- Move to a product's midpoint, returning its inverse token. -/
  left : RowCallData m → S → Option (Fin K × S)
  /-- Visit an earlier port, apply the current action to the mapped endpoint if present,
  and return to the port’s source. -/
  read : RowCallData m → DescEndpointMap m → S → R × S
  /-- Undo a successful midpoint move after the right visit. -/
  undo : RowCallData m → Fin K → S → S

/-- The state and answer laws of a restoring visit. The observation records the registers
the endpoint action may change. Cursor moves preserve that observation. -/
structure DescriptorVisitOracle.Agrees {m K : ℕ} {S R C : Type}
    (o : DescriptorVisitOracle m K S R) (lookup : RowCallData m → ℕ → Option ℕ)
    (observe : S → C) (fallback : R) (act : ℕ → C → R × C) : Prop where
  /-- Setting the cursor stores the requested position and preserves the observation. -/
  move_state : ∀ z s, (o.cursor (o.move z s), observe (o.move z s)) = (z, observe s)
  /-- The midpoint move succeeds precisely at the port's position. -/
  left_pos : ∀ r s, (o.left r s).map (fun b => o.cursor b.2) = lookup r (o.cursor s)
  /-- A successful midpoint move preserves the observation. -/
  left_state : ∀ r s token z, o.left r s = some (token, z) → observe z = observe s
  /-- A port visit applies the action at the mapped endpoint, if present. -/
  read_action : ∀ r resolve s,
    let result := o.read r resolve s
    (result.1, observe result.2) =
      ((lookup r (o.cursor s)).bind resolve.resolve).elim (fallback, observe s)
      (fun y => act y (observe s))
  /-- A port visit returns to its source. -/
  read_cursor : ∀ r resolve s, o.cursor (o.read r resolve s).2 = o.cursor s
  /-- The inverse token restores the source and preserves the observation of the right visit. -/
  undo_state : ∀ r s token z, o.left r s = some (token, z) → ∀ t, o.cursor t = o.cursor z →
    (o.cursor (o.undo r token t), observe (o.undo r token t)) = (o.cursor s, observe t)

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

/-! ### Restoring visits -/

variable {S : Type} {K : ℕ}

private def enterSource (i : Fin (m + 1)) (cursor : S → ℕ) (move : ℕ → S → S)
    (s : S) : Bool × S :=
  let next := copyEnter m i (cursor s)
  (next.1, if next.1 then move next.2 s else s)

private def endpointMap (τ : RowTaskData m) (P : ℕ) (σ : EnvData 3)
    (v : DescVisitData) (target : Option (Fin (m + 1))) : DescEndpointMap m :=
  ⟨P, τ.frame, v.terminalExponent, v.word, σ, target⟩

private theorem endpointMap_resolve_none (τ : RowTaskData m) (P : ℕ) (σ : EnvData 3)
    (v : DescVisitData) :
    (endpointMap τ P σ v none).resolve =
      Option.guard (τ.frame.terminalFits P m v.terminalExponent v.word σ) :=
  rfl

/-- Enter a copy's source parent, visit the lower row port there, and restore the cursor.
The lower visit checks the target symbol and terminal word at the child's destination. -/
private noncomputable def restoringCopyVisit {R : Type} [Finite R] (fallback : R)
    (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) (cursor : S → ℕ) (move : ℕ → S → S)
    (read : RowCallData m → DescEndpointMap m → S → R × S) (s : S) : R × S :=
  if D.right % N ≠ 0 then (fallback, s)
  else
    match D.kind, D.visitPrelude p τ M d P σ (cursor s), D.firstRowCall p τ rounds N M d P σ with
    | .copy i j, some v, some r =>
      let restore s := move (copyComplete m P i (cursor s)).2 s
      ((CopyParentRead.proc fallback).script ()).run
        (CopyParentRead.oracle (enterSource i cursor move)
          (read r (endpointMap τ P σ v (some j))) restore) s
    | _, _, _ => (fallback, s)

/-- Run the restoring product procedure on a stored descriptor. The right visit runs the
terminal check at its endpoint, using the original environment. The callbacks supply the
two child row operations and the inverse of the left move. -/
private noncomputable def restoringProductVisit {R : Type} [Fintype R] (fallback : R)
    (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) (cursor : S → ℕ)
    (left : RowCallData m → S → Option (Fin K × S))
    (right : RowCallData m → DescEndpointMap m → S → R × S)
    (undo : RowCallData m → Fin K → S → S) (s : S) : R × S :=
  let first := D.firstRowCall p τ rounds N M d P σ
  let second := D.secondRowCall p τ rounds N M d P σ
  let visit := D.visitContext p τ M d P σ
  let source s := decide (D.kind = .product) && (D.visitPrelude p τ M d P σ (cursor s)).isSome
  let midpoint s := first.any fun r => r.acceptsMidpoint P (cursor s)
  let goRight s := (do
    let r ← second
    let v ← visit
    return right r (endpointMap τ P σ v none) s
    ).getD (fallback, s)
  ((ProductVisit.proc K fallback).script ()).run
    (ProductVisit.oracle source (fun s => first.bind fun r => left r s) midpoint goRight
      (fun token s => first.elim s fun r => undo r token s)) s

/-- Run the endpoint action for a recursive descriptor. The copy branch presents the
completed child vertex to the action, and a product reverses its midpoint move. -/
noncomputable def restoringVisit {R : Type} [Fintype R] (fallback : R)
    (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) (o : DescriptorVisitOracle m K S R) (s : S) :
    R × S :=
  match D.kind with
  | .exact => (fallback, s)
  | .copy _ _ => D.restoringCopyVisit fallback p τ rounds N M d P σ o.cursor o.move o.read s
  | .product =>
    D.restoringProductVisit fallback p τ rounds N M d P σ o.cursor o.left o.read o.undo s
  | _ =>
    if D.right % N ≠ 0 then (fallback, s)
    else
      match D.visitPrelude p τ M d P σ (o.cursor s), D.firstRowCall p τ rounds N M d P σ with
      | some v, some r =>
        o.read r (endpointMap τ P σ v none) s
      | _, _ => (fallback, s)

/-- The recursive visit acts once at the accepted endpoint and restores the source cursor.
On rejection the observation and fallback are returned unchanged. -/
theorem restoringVisit_spec {R C : Type} [Fintype R] (fallback : R)
    (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) (o : DescriptorVisitOracle m K S R)
    (lookup : RowCallData m → ℕ → Option ℕ) (observe : S → C) (act : ℕ → C → R × C)
    (ho : o.Agrees lookup observe fallback act) (s : S)
    (hcur : o.cursor s < P) (hne : D.kind ≠ .exact) :
    let result := D.restoringVisit fallback p τ rounds N M d P σ o s
    (result.1, observe result.2) =
      (D.recursiveVisit p τ rounds N M d P σ lookup (o.cursor s)).elim
        (fallback, observe s) (fun y => act y (observe s)) ∧ o.cursor result.2 = o.cursor s := by
  dsimp only
  have hmove z s : o.cursor (o.move z s) = z := congrArg Prod.fst (ho.move_state z s)
  have hkeep z s : observe (o.move z s) = observe s := congrArg Prod.snd (ho.move_state z s)
  cases hk : D.kind with
  | exact => exact (hne hk).elim
  | copy i j =>
    by_cases hp : D.right % N = 0
    · cases hv : D.visitPrelude p τ M d P σ (o.cursor s) with
      | none => simp [restoringVisit, restoringCopyVisit, recursiveVisit, hk, hp, hv]
      | some v =>
        cases hf : D.firstRowCall p τ rounds N M d P σ with
        | none =>
          simp [restoringVisit, restoringCopyVisit, recursiveVisit, recursiveEndpoint,
            hk, hp, hv, hf]
        | some first =>
          cases he : copyEnter m i (o.cursor s) with
          | mk accepted parent =>
            cases accepted
            · simp [restoringVisit, restoringCopyVisit, CopyParentRead.run_proc, enterSource,
                recursiveVisit, recursiveEndpoint, hk, hp, hv, hf, he]
            · have hback := (copyEnter_eq_true_iff_copyComplete hcur).mp he
              have hread := ho.read_action first (endpointMap τ P σ v (some j)) (o.move parent s)
              simp only [restoringVisit, restoringCopyVisit, CopyParentRead.run_proc, enterSource,
                recursiveVisit, recursiveEndpoint, hk, hp, hv, hf, he, ↓reduceIte, ne_eq,
                not_true_eq_false, bind, Option.bind_some, hkeep, hmove, ho.read_cursor, hback]
              refine ⟨?_, trivial⟩
              rw [hmove, hkeep] at hread
              cases h : lookup first parent <;>
                simpa [endpointMap, DescEndpointMap.resolve, h] using hread
    · cases D.visitPrelude p τ M d P σ (o.cursor s) <;>
        cases D.firstRowCall p τ rounds N M d P σ <;>
        simp [restoringVisit, restoringCopyVisit, recursiveVisit, recursiveEndpoint, hk, hp]
  | product =>
    simp only [restoringVisit, hk, restoringProductVisit, ProductVisit.run_proc]
    rw [recursiveVisit]
    cases hv : D.visitPrelude p τ M d P σ (o.cursor s) with
    | none => simp
    | some v =>
      have hctx := D.visitContext_eq_some_of_visitPrelude hv
      simp only [hk, decide_true, Option.isSome_some, Bool.and_self, ↓reduceIte,
        bind, Option.bind_some, recursiveEndpoint]
      cases hf : D.firstRowCall p τ rounds N M d P σ with
      | none => simp
      | some first =>
        simp only [Option.bind_some, Option.any_some, Option.elim_some]
        rw [← ho.left_pos first s]
        cases hl : o.left first s with
        | none => simp
        | some pair =>
          obtain ⟨token, z⟩ := pair
          have hz := ho.left_state first s token z hl
          by_cases hm : first.acceptsMidpoint P (o.cursor z)
          · cases hs : D.secondRowCall p τ rounds N M d P σ with
            | none =>
              obtain ⟨hc, hs⟩ := Prod.mk.inj (ho.undo_state first s token z hl z rfl)
              simp [hs, hc, hz]
            | some second =>
              let resolve := endpointMap τ P σ v none
              let result := o.read second resolve z
              have hu := ho.undo_state first s token z hl result.2 (ho.read_cursor second resolve z)
              obtain ⟨hc, hs⟩ := Prod.mk.inj hu
              dsimp only [result, resolve] at hc hs
              have ha := ho.read_action second resolve z
              dsimp only [resolve] at ha
              rw [hz] at ha
              simp [hm, hctx, ← Option.bind_guard, hc, hs, ha, endpointMap_resolve_none]
          · obtain ⟨hc, hs⟩ := Prod.mk.inj (ho.undo_state first s token z hl z rfl)
            simp [hm, Option.filter_some_neg (Bool.eq_false_iff.mpr hm), hc, hs, hz]
  | prep | direct | neg =>
    cases hv : D.visitPrelude p τ M d P σ (o.cursor s) with
    | none => simp [restoringVisit, recursiveVisit, hk, hv]
    | some v =>
      cases hr : D.firstRowCall p τ rounds N M d P σ with
      | none => simp [restoringVisit, recursiveVisit, recursiveEndpoint, hk, hv, hr]
      | some r =>
        by_cases hp : D.right % N = 0 <;>
          simp [restoringVisit, recursiveVisit, recursiveEndpoint, hk, hv, hr, hp,
            ← Option.bind_guard, ho.read_action, ho.read_cursor, endpointMap_resolve_none]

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
