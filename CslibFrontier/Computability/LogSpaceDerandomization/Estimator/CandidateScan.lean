/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorRow
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorDigits
public import CslibFrontier.Computability.LogSpaceDerandomization.RowCompression.CandidateLookup
public import CslibFrontier.Computability.Catalytic.VertexEqualityProc
public import CslibFrontier.Computability.Catalytic.VertexEqualitySpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcGuard
import Mathlib.Tactic.DeriveFintype

/-!
# Scanning the retained ordinals of an estimator row

The bounded scan answers one bit of the candidate at a requested ordinal. It reconstructs the
count from the table budget and the group that produces the list. It sends retention requests
to the current group, keeping the candidate index local.

## Main definitions

* `RowOrdinalQuery`: the reconstructed parameters of an ordinal bit request.
* `descriptorKeptBitProc`: the candidate scan with the descriptor count as its bound.
* `descriptorCandidateVisit`: a restoring visit to an old ordinal or a new descriptor.
* `candidateEqProc`: the guarded catalytic equality test for two candidates.

## Main results

* `run_descriptorKeptBitProc`: agreement with the kept candidates of the descriptor row.
* `length_descriptorKeptBitProc_le`: the saved frame and child request fit in the group's slack.
* `descriptorCandidateVisit_spec`: the action runs at the mathematical candidate position.
* `run_candidateEqProc`: the comparison restores the catalytic memory and checks equality.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib.Complexity Cslib.Probability Cslib.RowCompression NormalizedMoments
  Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace
open Matrix.FourthRootHierarchyParams
open Cslib.Catalytic

/-- Visit the old ordinal below the preceding list capacity, or decode and visit the new
descriptor above that capacity. The previous-list visitor is used only in the first case. -/
noncomputable def descriptorCandidateVisit {α S R : Type} [Fintype R]
    {enc : α ↪ List Bool} {K : ℕ} (fallback : R)
    (F : PairedTimeLayerFamily enc) (a : α) (p : EstimatorParams)
    (τ : RowTaskData concreteParams.m) (N M P capacity group index : ℕ) (σ : EnvData 3)
    (o : DescriptorVisitOracle concreteParams.m K S R)
    (action : ℕ → S → R × S) (previous : ℕ → S → R × S) (s : S) : R × S :=
  let bound := CandidateRow.oldLen (compatibleCapacity capacity (groups M)) group
  if index < bound then previous index s
  else
    let d := dyadicSlack (groups M) group
    let descriptor := Desc.ofNat concreteParams.m N d (index - bound)
    descriptor.runEndpointVisit fallback F a p τ N M d P σ o action s

open Classical in
/-- The action runs at the mathematical candidate position, and the visit returns to its source.
Old candidates are visited by the preceding group's ordinal reader. -/
theorem descriptorCandidateVisit_spec {α S R C : Type} [Fintype R]
    {enc : α ↪ List Bool} {K P N : ℕ} [Fact P.Prime] [NeZero N]
    {F : PairedTimeLayerFamily enc} {a : α} {E : ℕ → Estimates P concreteParams}
    (Q : PortSystem (F.hierarchyBase concreteParams a) E N)
    (hP : (F.hierarchyBase concreteParams a).size 0 ≤ P)
    (hbase : ∀ x q, Q.base x q = F.basePort a P x q.val)
    (p : EstimatorParams) (τ : RowTask P concreteParams) (M capacity group index : ℕ)
    (hcover : ∀ {m}, m < M → Q.CoversRowsAt m)
    (σ : Environment P 3) (x : ZMod P) (keep : ℕ → ℕ → Bool) (fallback : R)
    (o : DescriptorVisitOracle concreteParams.m K S R) (action : ℕ → S → R × S)
    (previous : ℕ → S → R × S) (s : S) (hcur : o.cursor s = x.val)
    (lookup : RowCallData concreteParams.m → ℕ → Option ℕ)
    (observe : S → C) (act : ℕ → C → R × C)
    (ho : o.Agrees lookup observe fallback act)
    (hact : ∀ y s, let result := action y s
      (result.1, observe result.2) = act y (observe s) ∧ o.cursor result.2 = o.cursor s)
    (hlookup : Q.PositionReadAgrees M (dyadicSlack (groups M) group) lookup) :
    let n := compatibleCapacity capacity (groups M)
    let X := descriptorCandidateRow Q p τ M hcover σ x keep
    (index < CandidateRow.oldLen n group →
      let result := previous index s
      (result.1, observe result.2) =
        (X.pos n group index).elim (fallback, observe s) (fun y => act y.val (observe s)) ∧
        o.cursor result.2 = o.cursor s) →
    let result := descriptorCandidateVisit fallback F a p (.ofTask τ) N M P capacity group index
      (ofEnv σ) o action previous s
    (result.1, observe result.2) =
      (X.cand n group index).elim (fallback, observe s) (fun y => act y.val (observe s)) ∧
      o.cursor result.2 = o.cursor s := by
  dsimp only
  intro hprev
  by_cases hi : index < CandidateRow.oldLen (compatibleCapacity capacity (groups M)) group
  · simpa only [descriptorCandidateVisit, CandidateRow.cand, candPos, hi, ↓reduceIte]
      using hprev hi
  · let bound := CandidateRow.oldLen (compatibleCapacity capacity (groups M)) group
    let d := dyadicSlack (groups M) group
    let D := Desc.ofNat concreteParams.m N d (index - bound)
    have hb : o.cursor s < P := hcur ▸ x.val_lt
    have hv := D.runEndpointVisit_spec fallback F a p (.ofTask τ) N M d P (ofEnv σ) o action
      lookup observe act ho hact s hb
    obtain ⟨hok, hr⟩ := hv
    have he := D.encodedEndpoint_eq_pos Q hP hbase p τ σ x lookup hlookup
    rw [hcur, he] at hok
    simp only [descriptorCandidateVisit, CandidateRow.cand, candPos, hi, ↓reduceIte,
      descriptorCandidateRow, descPos]
    refine ⟨hok.trans ?_, hr⟩
    cases D.pos Q p τ M d σ x <;> rfl

/-- The two validity checks and the catalytic visits of a candidate comparison. -/
inductive CandidateEqRequest
  /-- Check that the selected candidate has an endpoint. -/
  | valid (right : Bool)
  /-- Run the catalytic phase at its selected candidate. -/
  | visit (phase : EqReq)
  /-- Resume the sequence without changing the state. -/
  | noop
  deriving Fintype

/-- The validity bit and the catalytic bit. Each reply uses the field for its request. -/
noncomputable abbrev encCandidateEqAnswer := encPair encBool (encFinite (ZMod 2))

private noncomputable def candidateEqValid : Proc encUnit (encFinite CandidateEqRequest)
    encCandidateEqAnswer encBool :=
  let first : Proc encUnit (encFinite CandidateEqRequest) encCandidateEqAnswer encBool :=
    Proc.ask (fun _ => .valid false) (fun (_, a) => a.1)
      (budget_const _) (snd encUnit encCandidateEqAnswer).fst'
  let enc := encPair encUnit encBool
  let second : Proc enc (encFinite CandidateEqRequest) encCandidateEqAnswer encBool :=
    Proc.ask (fun _ => .valid true) (fun (_, a) => a.1)
      (budget_const _) (snd enc encCandidateEqAnswer).fst'
  first.seq (second.guard false (snd encUnit encBool)) .noop

private noncomputable abbrev encPhaseRequest := encOption (encFinite EqReq)

private theorem phaseRequest_space : ComputableInSpace (some : EqReq → Option EqReq)
    (encFinite EqReq) encPhaseRequest fun q => (encFinite EqReq q).length :=
  budget_optionSome (budget_id (.refl _))

private theorem eqAnswerBit_space :
    ComputableInSpace (Prod.snd : Bool × ZMod 2 → ZMod 2) encCandidateEqAnswer
      (encFinite (ZMod 2)) fun a => (encCandidateEqAnswer a).length :=
  snd encBool (encFinite (ZMod 2))

private def phaseRequest (q : Option EqReq) : CandidateEqRequest := q.elim .noop .visit

private noncomputable def candidateEqPhases : Proc (encPair encUnit encBool)
    (encFinite CandidateEqRequest) encCandidateEqAnswer encBool :=
  let raw := eqProc (encP := encPair encUnit encBool) phaseRequest_space Prod.snd eqAnswerBit_space
  (raw.mapAsk (fun p => phaseRequest p.2)
    (budget_finite phaseRequest (snd (encPair encUnit encBool) encPhaseRequest))).guard
    false (snd encUnit encBool)

/-- Compare two candidates by running the catalytic phases only when both validity tests pass. -/
noncomputable def candidateEqProc :
    Proc encUnit (encFinite CandidateEqRequest) encCandidateEqAnswer encBool :=
  candidateEqValid.seq candidateEqPhases .noop

private theorem run_candidateEqValid {S : Type} (o : CandidateEqRequest → S →
    (Bool × ZMod 2) × S) (s : S) (left right : Bool)
    (hl : (o (.valid false) s).1.1 = left ∧ (o (.valid false) s).2 = s)
    (hr : (o (.valid true) s).1.1 = right ∧ (o (.valid true) s).2 = s)
    (hn : (o .noop s).2 = s) :
    (candidateEqValid.script ()).run o s = (left && right, s) := by
  unfold candidateEqValid
  rw [Proc.script_seq, Proc.run_seqScript (r := left) (s' := s)]
  · rw [Proc.run_guard, Proc.run_ask]
    cases left <;> simp [hr.1, hr.2]
  · simp [Proc.run_ask, hl.1, hl.2]
  · exact hn

/-- The comparison rejects missing endpoints, otherwise tests equality, and restores both
the cursor and catalytic memory. The phase callback acts at its selected endpoint. -/
theorem run_candidateEqProc {κ Memory : Type} {B n : ℕ} (x y : Option ℕ)
    {represent : VertexCatState B n → Memory}
    (o : CandidateEqRequest → κ × Memory → (Bool × ZMod 2) × κ × Memory)
    (k : κ) (cat : VertexCatState B n)
    (hvalid : ∀ b,
      let ((accepted, _), state) := o (.valid b) (k, represent cat)
      accepted = (bif b then y else x).isSome ∧ state = (k, represent cat))
    (hn : ∀ s, (o .noop s).2 = s)
    (hx : ∀ u, x = some u → u < 2 ^ n) (hy : ∀ v, y = some v → v < 2 ^ n)
    (hvisit : ∀ u v, x = some u → y = some v → ∀ (p : Fin 64) (l : ZMod 2) cat',
      let r := (vertexEqProc B n).step p (bif (vertexEqProc B n).side p then v else u) (cat', l)
      let ((_, bit), state) := o (.visit (p, l)) (k, represent cat')
      bit = r.2 ∧ state = (k, represent r.1)) :
    (candidateEqProc.script ()).run o (k, represent cat) =
      (decide (x ≠ none ∧ x = y), (k, represent cat)) := by
  have hv := run_candidateEqValid o (k, represent cat) x.isSome y.isSome (hvalid false)
    (hvalid true) (hn _)
  rw [candidateEqProc, Proc.script_seq, Proc.run_seqScript _ _ hv (hn _),
    candidateEqPhases, Proc.run_guard]
  cases he : x with
  | none => simp
  | some u =>
    cases hf : y with
    | none => simp
    | some v =>
      simp only [Option.isSome_some, Bool.and_self, ↓reduceIte]
      let phaseOracle q s := o (phaseRequest q) s
      let included := eqProc (encP := encPair encUnit encBool) phaseRequest_space
        Prod.snd eqAnswerBit_space
      change ((included.script ((), true)).mapAsk phaseRequest).run o (k, represent cat) = _
      rw [Proc.run_mapAsk (oracle := phaseOracle) phaseRequest _ (fun _ _ => rfl)]
      have h := run_eqProc (encP := encPair encUnit encBool) phaseRequest_space Prod.snd
        eqAnswerBit_space (represent := represent) (oracle := phaseOracle) (hx u he) (hy v hf)
        (hvisit u v he hf) (fun s => hn s) ((), true) cat
      simpa [included] using h

private theorem length_candidateEqValid (z : candidateEqValid.Z) :
    (candidateEqValid.enc z).length ≤ 5 := by
  change (encSum encUnit (encPair encBool (encOption encUnit)) z).length ≤ 5
  rcases z with u | ⟨b, o⟩
  · cases u; decide
  · cases o with
    | none => cases b <;> decide
    | some u => cases u; cases b <;> decide

/-- A suspended comparison stores only finite control, regardless of the endpoints' bit width. -/
theorem length_candidateEqProc_le {z : candidateEqProc.Z} {q : CandidateEqRequest}
    (h : candidateEqProc.Saves () z q) : (candidateEqProc.enc z).length ≤ 305 := by
  rcases Proc.saves_seq h with ⟨w, -, hz⟩ | ⟨b, -, ⟨-, hz⟩ | ⟨w, hsub, hz⟩⟩
  · exact hz.le.trans (Nat.add_le_add_right (length_candidateEqValid w) 1) |>.trans (by decide)
  · have hb : (encBool b).length = 1 := rfl
    change (candidateEqProc.enc z).length = 2 * (encBool b).length + 2 at hz
    rw [hz, hb]
    decide
  · cases b
    · exact False.elim hsub
    · let core := eqProc (encP := encPair encUnit encBool) phaseRequest_space
        Prod.snd eqAnswerBit_space
      obtain ⟨req, hreq, -⟩ : ∃ req, core.Saves ((), true) w req ∧ q = phaseRequest req := hsub
      have hlen := length_eqProc_le phaseRequest_space Prod.snd eqAnswerBit_space hreq
      change (candidateEqPhases.enc w).length ≤ 300 at hlen
      have hb : (encBool true).length = 1 := rfl
      change (candidateEqProc.enc z).length =
        2 * (encBool true).length + (candidateEqPhases.enc w).length + 3 at hz
      omega

/-- The action to perform at a candidate's endpoint. -/
inductive CandidateEndpointAction
  /-- Confirm that the endpoint was reached. -/
  | test
  /-- Apply a catalytic phase and return its bit. -/
  | phase (request : EqReq)
  deriving Fintype

/-- Perform the endpoint action on the shared catalytic memory. -/
noncomputable def CandidateEndpointAction.run {B n : ℕ} (a : CandidateEndpointAction)
    (y : ℕ) (memory : VertexCatState B n) : (Bool × ZMod 2) × VertexCatState B n :=
  match a with
  | .test => ((true, 0), memory)
  | .phase (p, bit) =>
    let updated := (vertexEqProc B n).step p y (memory, bit)
    ((true, updated.2), updated.1)

/-- Execute the endpoint action using the stored catalytic registers. -/
def CandidateEndpointAction.runNative (w : VertexWidths) (a : CandidateEndpointAction)
    (y : ℕ) (memory : VertexMemory) : (Bool × ZMod 2) × VertexMemory :=
  match a with
  | .test => ((true, 0), memory)
  | .phase (p, bit) =>
    let updated := VertexMemory.step w p y (memory, bit)
    ((true, updated.2), updated.1)

private theorem CandidateEndpointAction.runNative_ofState {B n : ℕ} (a : CandidateEndpointAction)
    (y : ℕ) (memory : VertexCatState B n) :
    a.runNative (vertexWidths B n) y (.ofState memory) =
      let (reply, updated) := a.run y memory
      (reply, VertexMemory.ofState updated) := by
  cases a with
  | test => rfl
  | phase q =>
    rcases q with ⟨p, bit⟩
    exact congrArg (fun r : VertexMemory × ZMod 2 => ((true, r.2), r.1))
      (nativeVertexProc_step B n p y (memory, bit))

/-- The endpoint action uses the common space of the stored registers and configured widths. -/
theorem budget_candidateEndpointAction {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {w : α → VertexWidths} {action : α → CandidateEndpointAction} {y : α → ℕ}
    {memory : α → VertexMemory}
    (hw : ComputableInSpace w enc encVertexWidths S)
    (ha : ComputableInSpace action enc (encFinite CandidateEndpointAction) S)
    (hy : ComputableInSpace y enc encNat S)
    (hm : ComputableInSpace memory enc encVertexMemory S)
    (hwidth : (fun a => (w a).size) ≼ S) :
    ComputableInSpace (fun x => (action x).runNative (w x) (y x) (memory x)) enc
      (encPair encCandidateEqAnswer encVertexMemory) S := by
  let isPhase : CandidateEndpointAction → Bool
    | .test => false
    | .phase _ => true
  let request : CandidateEndpointAction → EqReq
    | .test => (0, 0)
    | .phase q => q
  have hp := budget_finite (encC := encFinite (Fin 64)) (Prod.fst ∘ request) ha
  have hb := budget_finite (encC := encFinite (ZMod 2)) (Prod.snd ∘ request) ha
  have hstep := budget_vertexMemory_step hp hy hw hm hb hwidth
  have htrue : ComputableInSpace (fun _ : α => true) enc encBool S := budget_const true
  refine (budget_ite (budget_finite (encC := encBool) isPhase ha)
    (budget_prod (budget_prod htrue hstep.snd') hstep.fst')
    (budget_prod (budget_prod htrue (budget_const 0)) hm)).of_enc_eq fun x => ?_
  cases action x <;> rfl

/-- Route validity checks and phases to the indicated candidate. The phase determines which
candidate to visit, and the callback performs its action at that candidate's endpoint. -/
noncomputable def candidateEqOracle {S : Type}
    (visit : CandidateEndpointAction → Bool → S → (Bool × ZMod 2) × S) :
    CandidateEqRequest → S → (Bool × ZMod 2) × S
  | .valid side, s => visit .test side s
  | .visit q, s => visit (.phase q) (decide (q.1.val % 2 = 1)) s
  | .noop, s => ((false, 0), s)

/-- Restoring candidate visits implement the comparison requests. Both endpoints must fit
the catalytic width. Missing candidates reject, and the shared memory is restored. -/
theorem run_candidateEqOracle {B n : ℕ} {κ Memory : Type} (endpoint : Bool → Option ℕ)
    {represent : VertexCatState B n → Memory}
    (visit : CandidateEndpointAction → Bool → κ × Memory → (Bool × ZMod 2) × κ × Memory)
    (k : κ) (cat : VertexCatState B n)
    (hwidth : ∀ side y, endpoint side = some y → y < 2 ^ n)
    (hvisit : ∀ action side memory,
      let (reply, cursor, updated) := visit action side (k, represent memory)
      (reply, updated) =
        (endpoint side).elim ((false, 0), represent memory)
          (fun y => let (reply, updated) := action.run y memory; (reply, represent updated)) ∧
        cursor = k) :
    (candidateEqProc.script ()).run (candidateEqOracle visit) (k, represent cat) =
      (decide (endpoint false ≠ none ∧ endpoint false = endpoint true), (k, represent cat)) := by
  refine run_candidateEqProc _ _ (represent := represent) _ k cat ?_ (fun _ => rfl)
    (hwidth false) (hwidth true) ?_
  · intro side
    change (let ((accepted, _), state) := visit .test side (k, represent cat)
      accepted = (bif side then endpoint true else endpoint false).isSome ∧
        state = (k, represent cat))
    have hside : (bif side then endpoint true else endpoint false) = endpoint side := by
      cases side <;> rfl
    rw [hside]
    have hv := hvisit .test side cat
    rcases hr : visit .test side (k, represent cat) with ⟨reply, cursor, updated⟩
    rw [hr] at hv
    obtain ⟨hout, hc⟩ := hv
    cases he : endpoint side <;> rw [he] at hout
    all_goals
      have ⟨ha, hm⟩ := Prod.mk.inj hout
      exact ⟨congrArg Prod.fst ha, Prod.ext hc hm⟩
  · intro u v hu hv p bit memory
    let side := decide (p.val % 2 = 1)
    rw [vertexEqProc_side B n]
    have h := hvisit (.phase (p, bit)) side memory
    change (let r := (vertexEqProc B n).step p (bif side then v else u) (memory, bit)
      let ((_, out), state) := visit (.phase (p, bit)) side (k, represent memory)
      out = r.2 ∧ state = (k, represent r.1))
    have hend : endpoint side = some (bif side then v else u) := by
      cases side <;> assumption
    rw [hend] at h
    rcases hr : visit (.phase (p, bit)) side (k, represent memory) with ⟨reply, cursor, updated⟩
    rw [hr] at h
    obtain ⟨hout, hc⟩ := h
    have ⟨hbit, hupdated⟩ := Prod.mk.inj hout
    exact ⟨congrArg Prod.snd hbit, Prod.ext hc hupdated⟩

private def CandidateEndpointAction.atEndpoint (w : VertexWidths)
    (action : CandidateEndpointAction) (y : ℕ) (s : ℕ × VertexMemory) :
    (Bool × ZMod 2) × ℕ × VertexMemory :=
  let (reply, memory) := action.runNative w y s.2
  (reply, s.1, memory)

/-- Compare two candidates in one group. Every phase uses the same restoring candidate
visitor as the validity checks, with the phase's operation at the endpoint. -/
noncomputable def descriptorCandidateEq {α : Type} {enc : α ↪ List Bool} {K : ℕ}
    (F : PairedTimeLayerFamily enc) (a : α) (p : EstimatorParams)
    (τ : RowTaskData concreteParams.m) (N M P capacity group left right : ℕ) (σ : EnvData 3)
    (w : VertexWidths) (o : CandidateEndpointAction →
      DescriptorVisitOracle concreteParams.m K (ℕ × VertexMemory) (Bool × ZMod 2))
    (previous : CandidateEndpointAction → ℕ → ℕ × VertexMemory →
      (Bool × ZMod 2) × ℕ × VertexMemory)
    (x : ℕ) (memory : VertexMemory) : Bool × ℕ × VertexMemory :=
  (candidateEqProc.script ()).run (candidateEqOracle fun action side =>
    descriptorCandidateVisit (false, 0) F a p τ N M P capacity group
      (bif side then right else left) σ (o action) (action.atEndpoint w)
      (previous action)) (x, memory)

open Classical in
/-- The comparison recognizes two present candidates with the same position, using the
earlier port visits and, for old candidates, the preceding group's ordinal visit. -/
theorem descriptorCandidateEq_spec {α : Type} {enc : α ↪ List Bool} {K B n P N : ℕ}
    [Fact P.Prime] [NeZero N] {F : PairedTimeLayerFamily enc} {a : α}
    {E : ℕ → Estimates P concreteParams}
    (Q : PortSystem (F.hierarchyBase concreteParams a) E N)
    (hP : (F.hierarchyBase concreteParams a).size 0 ≤ P) (hwidth : P ≤ 2 ^ n)
    (hbase : ∀ x q, Q.base x q = F.basePort a P x q.val)
    (p : EstimatorParams) (τ : RowTask P concreteParams) (M capacity group left right : ℕ)
    (hcover : ∀ {m}, m < M → Q.CoversRowsAt m)
    (σ : Environment P 3) (x : ZMod P) (keep : ℕ → ℕ → Bool)
    (o : CandidateEndpointAction →
      DescriptorVisitOracle concreteParams.m K (ℕ × VertexMemory) (Bool × ZMod 2))
    (previous : CandidateEndpointAction → ℕ → ℕ × VertexMemory →
      (Bool × ZMod 2) × ℕ × VertexMemory)
    (memory : VertexCatState B n)
    (hcur : ∀ action, (o action).cursor = Prod.fst)
    (lookup : RowCallData concreteParams.m → ℕ → Option ℕ)
    (ho : ∀ action, (o action).Agrees lookup Prod.snd (false, 0)
      (action.runNative (vertexWidths B n)))
    (hlookup : Q.PositionReadAgrees M (dyadicSlack (groups M) group) lookup) :
    let c := compatibleCapacity capacity (groups M)
    let X := descriptorCandidateRow Q p τ M hcover σ x keep
    (∀ action i (state : VertexCatState B n), i < CandidateRow.oldLen c group →
      let (reply, cursor, updated) := previous action i (x.val, VertexMemory.ofState state)
      (reply, updated) = (X.pos c group i).elim ((false, 0), VertexMemory.ofState state)
        (fun y => action.runNative (vertexWidths B n) y.val (.ofState state)) ∧ cursor = x.val) →
    descriptorCandidateEq F a p (.ofTask τ) N M P capacity group left right (ofEnv σ)
      (vertexWidths B n) o previous x.val (.ofState memory) =
      (decide (X.cand c group left ≠ none ∧ X.cand c group left = X.cand c group right),
        x.val, .ofState memory) := by
  let c := compatibleCapacity capacity (groups M)
  let X := descriptorCandidateRow Q p τ M hcover σ x keep
  let index (side : Bool) := bif side then right else left
  let endpoint (side : Bool) := (X.cand c group (index side)).map ZMod.val
  dsimp only
  intro hprev
  unfold descriptorCandidateEq
  rw [run_candidateEqOracle endpoint (represent := VertexMemory.ofState) _ x.val memory]
  · refine Prod.ext (Bool.eq_iff_iff.mpr ?_) rfl
    change (decide (endpoint false ≠ none ∧ endpoint false = endpoint true) = true) ↔
      decide (X.cand c group left ≠ none ∧ X.cand c group left = X.cand c group right) = true
    have hinj := Option.map_injective (ZMod.val_injective P)
    simp only [decide_eq_true_eq, endpoint, index, Bool.cond_false, Bool.cond_true, ne_eq,
      Option.map_eq_none_iff, hinj.eq_iff]
  · intro side y hy
    obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.mp hy
    exact v.val_lt.trans_le hwidth
  · intro action side state
    let run := action.runNative (vertexWidths B n)
    let atEndpoint := action.atEndpoint (vertexWidths B n)
    have hact y (s : ℕ × VertexMemory) :
        let result := atEndpoint y s
        (result.1, result.2.2) = run y s.2 ∧
          (o action).cursor result.2 = (o action).cursor s := by
      rw [hcur]
      exact ⟨rfl, rfl⟩
    have h := descriptorCandidateVisit_spec Q hP hbase p τ M capacity group (index side)
      hcover σ x keep (false, 0) (o action) atEndpoint (previous action)
      (x.val, VertexMemory.ofState state) (by rw [hcur]) lookup Prod.snd run
      (ho action) hact hlookup
    have hp (hi : index side < CandidateRow.oldLen c group) := hprev action (index side) state hi
    have hs := h (fun hi => by simpa only [hcur] using hp hi)
    rw [hcur] at hs
    have heq : (X.cand c group (index side)).elim ((false, 0), VertexMemory.ofState state)
        (fun y => run y.val (.ofState state)) =
        (endpoint side).elim ((false, 0), VertexMemory.ofState state)
          (fun y => let (reply, updated) := action.run y state
                    (reply, VertexMemory.ofState updated)) := by
      unfold endpoint
      cases X.cand c group (index side) with
      | none => rfl
      | some y => exact action.runNative_ofState y.val state
    exact ⟨hs.1.trans heq, hs.2⟩

/-- Parameters for a bit lookup in the list produced by a group of an estimator row. -/
structure RowOrdinalQuery where
  /-- The table budget. -/
  budget : ℕ
  /-- The group producing the list. -/
  group : ℕ
  /-- The zero-based ordinal among the kept candidates. -/
  ordinal : ℕ
  /-- The position of the requested bit in the binary candidate index. -/
  bit : ℕ

/-- Frame the unary table budget, binary group and binary ordinal, then the binary bit index.
The unary budget is reconstructed into temporary parameters for the scan. -/
enc_structure encRowOrdinalQuery : RowOrdinalQuery where
  budget : encUnary, group : encNat, ordinal : encNat, bit : encNat

private def ordinalParams (m l K N : ℕ) (q : RowOrdinalQuery) : (ℕ × ℕ) × ℕ :=
  ((descriptorCandidateCount m l K N (groups q.budget) q.group, q.ordinal), q.bit)

private theorem ordinalParams_space (m l K N : ℕ) :
    ComputableInSpace (ordinalParams m l K N) encRowOrdinalQuery CandidateRow.encKeptBit
      fun q => (encRowOrdinalQuery q).length := by
  let base := budget_id (enc := encRowOrdinalQuery) (BigOLe.refl _)
  have hu := encRowOrdinalQuery_budget_budget base
  have hc := budget_unaryToNat hu
  have hg : ComputableInSpace (fun q : RowOrdinalQuery => groups q.budget)
      encRowOrdinalQuery encNat fun q => (encRowOrdinalQuery q).length :=
    budget_natSucc (budget_comp_linear natLogTwo hc)
  have hd : (fun q : RowOrdinalQuery => dyadicSlack (groups q.budget) q.group) ≼
      fun q => (encRowOrdinalQuery q).length := by
    obtain ⟨C, hC⟩ := hu.length_le
    refine ⟨C + 1, fun q => (dyadicSlack_groups_le _ _).trans ?_⟩
    have hlen : q.budget ≤ C * ((encRowOrdinalQuery q).length + 1) := by
      simpa only [encUnary_apply, List.length_replicate] using hC q
    change q.budget + 1 ≤ (C + 1) * ((encRowOrdinalQuery q).length + 1)
    rw [Nat.add_mul, one_mul]
    omega
  exact budget_prod
    (budget_prod (budget_descriptorCandidateCount m l K N hg
      (encRowOrdinalQuery_group_budget base) hd) (encRowOrdinalQuery_ordinal_budget base))
    (encRowOrdinalQuery_bit_budget base)

variable {Q S : Type} {encQ : Q ↪ List Bool} (noop : Q) {keep : ℕ → Q}
  (hkeep : ComputableInSpace keep encNat encQ fun i => (encNat i).length)

/-- Scan the retained ordinals of the group using its descriptor count and the preceding
list capacity. An absent ordinal gives `none`. -/
noncomputable def descriptorKeptBitProc (m l K N : ℕ) :
    Proc encRowOrdinalQuery encQ encBool (encOption encBool) :=
  (CandidateRow.keptBitProc noop hkeep).comap (ordinalParams m l K N)
    (ordinalParams_space m l K N)

open Classical in
/-- Given the retention answers, the scan returns the bit of the matching candidate, if any,
and preserves the shared state. -/
theorem run_descriptorKeptBitProc
    {HP : FourthRootHierarchyParams 16 1 16 32 8} {P N : ℕ} [Fact P.Prime] [NeZero N]
    {B : HierarchyBase HP} {E : ℕ → Estimates P HP} (ports : PortSystem B E N)
    (p : EstimatorParams) (τ : RowTask P HP) (σ : Environment P 3) (x : ZMod P)
    (retained : ℕ → ℕ → Bool) (K : ℕ) (q : RowOrdinalQuery)
    (hcover : ∀ {m}, m < q.budget → ports.CoversRowsAt m)
    (oracle : Q → S → Bool × S) (s : S) (hnoop : (oracle noop s).2 = s)
    (hr : ∀ i < descriptorCandidateCount HP.m p.walk K N (groups q.budget) q.group,
      oracle (keep i) s = (retained q.group i, s)) :
    ((descriptorKeptBitProc noop hkeep HP.m p.walk K N).script q).run oracle s =
      ((nthCand (descriptorCandidateRow ports p τ q.budget hcover σ x retained
          |>.count (compatibleCapacity K (groups q.budget)) q.group)
          (fun i => retained q.group i = true) q.ordinal).map (·.testBit q.bit), s) := by
  rw [descriptorKeptBitProc, Proc.script_comap]
  have hcount := descriptorCandidateRow_count ports p τ q.budget hcover σ x retained K q.group
  simp only [ordinalParams, ← hcount] at *
  exact CandidateRow.run_keptBitProc
    (X := descriptorCandidateRow ports p τ q.budget hcover σ x retained)
    noop hkeep q.ordinal q.bit hnoop hr

/-- A waiting scan asks only for the retention of a candidate strictly below its count, or
for a no-op between procedure stages. -/
theorem descriptorKeptBitProc_saves {m l K N : ℕ} {q : RowOrdinalQuery}
    {z : (descriptorKeptBitProc noop hkeep m l K N).Z} {r : Q}
    (h : (descriptorKeptBitProc noop hkeep m l K N).Saves q z r) :
    r = noop ∨ ∃ i < descriptorCandidateCount m l K N (groups q.budget) q.group, r = keep i :=
  (CandidateRow.saves_keptBitProc noop hkeep h).1

/-- Each saved scan frame and its subordinate request have total encoded length bounded by a
constant times the producing group's slack, including one delimiter bit. -/
theorem length_descriptorKeptBitProc_le (m l K N : ℕ) :
    ∃ C : ℕ, ∀ {q : RowOrdinalQuery} {z : (descriptorKeptBitProc noop hkeep m l K N).Z}
      {r : Q}, q.group < groups q.budget → (descriptorKeptBitProc noop hkeep m l K N).Saves q z r →
      ((descriptorKeptBitProc noop hkeep m l K N).enc z).length + (encQ r).length + 1 ≤
        C * dyadicSlack (groups q.budget) q.group := by
  obtain ⟨C, hC⟩ := length_encNat_le_of_le_descriptorCandidateCount m l K N
  obtain ⟨A, hA⟩ := CandidateRow.length_keptBitProc_request_le noop hkeep
  refine ⟨14 * C + 21 + A * (C + 1), fun {q z r} hq h => ?_⟩
  let d := dyadicSlack (groups q.budget) q.group
  have hd : 0 < d := dyadicSlack_pos _ _
  have hlen : (encNat (descriptorCandidateCount m l K N (groups q.budget) q.group)).length ≤
      C * d := hC hq le_rfl
  have hframe : ((descriptorKeptBitProc noop hkeep m l K N).enc z).length ≤ 14 * (C * d) + 20 :=
    (CandidateRow.saves_keptBitProc noop hkeep h).2.trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ hlen) _)
  have hq' : (encQ r).length ≤ A * (C + 1) * d := by
    rw [Nat.mul_assoc, Nat.add_mul, one_mul]
    exact (hA h).trans (Nat.mul_le_mul_left _ (by omega))
  change ((descriptorKeptBitProc noop hkeep m l K N).enc z).length + (encQ r).length + 1 ≤
    (14 * C + 21 + A * (C + 1)) * d
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc 14 C d]
  omega

end Matrix.HierarchyParams.H4RankEnvironment
