/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CandidateScan
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ClampedEntry
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorTerminalProc
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorTermProc
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorTour
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ExactPortDigit
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RowInputSchedule
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RetentionDigits
public import CslibFrontier.Computability.StreamArithmetic.NumSchedule
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Catalytic.VertexEqualitySpace
import CslibFrontier.Computability.StreamArithmetic.ShiftClipProc
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FoldRight
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ListSlice
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcAnswer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcGuard
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

import CslibFrontier.Foundations.Data.List.NodupFlatMap
/-!
# Forward terminal calls of a retained row

A retained-list scan can continue in an earlier group or enter a recursive descriptor. A
descriptor's final child request enters a lower-clock row. The moving controller follows the
endpoint, while the restoring controller returns the presence and catalytic bits and restores
the source. Both entry procedures reject at clock zero, where `estimates_zero` gives an empty
support.

The local frames use compact requests. The row query comes from context reconstruction, and
a missing query stops the procedure at its current cursor. The exact leaf reads the
base edge and checks the pending terminal maps. Local descriptor guards and copy
operations leave shared memory alone. The retention controller runs a representative scan
and reads bounded digit places. The scan invokes a catalytic comparison with earlier candidates
in its producing group. The comparison requests validity and individual catalytic phases.

## Main results

* `kind_inSpace` and `step_inSpace` certify dispatch and replay in linear register space.
* `enterSourceStack_eq_some_iff` recovers an outer row source using the product indices.
  `TerminalFrame.pairedSourceMotion_runsTo` implements both directions of a selected
  product source move given the lower row's reversible port calls.
* `TerminalFrame.run_ordinalProc` recovers the retained ordinal from a terminal address.
  `TerminalFrame.ordinalProc_saves` charges each pending inverse scan to its producing group.
  `SourceTour.run_retainedSourceProc` applies that scan to the outer descriptor of a recovered
  source using restoring single-group retention tests.
* `Context.frameAllowance_reconstruct_le` bounds exponent and suffix growth by the initial
  frame and clock. `Context.validEnvironment_step` preserves canonical field storage.
* `descriptorVisit_runs` relates the restoring controller to the recursive visit oracle.
  `descriptorVisit_charge` bounds its suspended frames and requests by the group slack.
* `contribution_runs` routes a descriptor summand through the candidate comparison before
  reading its signed product digits. `contribution_charge` bounds its suspended requests.
* `scheduledContributionProc` reconstructs the contribution from a row-input request and
  rejects requests outside their group or digit bounds.
* `selection_saves`, `descriptor_saves`, and `entry_saves` identify the suspended calls.
* `system_call_charge` bounds the complete saved frame by the decrease in available space.
* `systemMeaning` gives the forward evaluator a bounded call semantics with supplied leaf reads.
* `ContributionStack.system` dispatches a scheduled contribution and its forward comparison
  on one stack. `ContributionStack.systemWithNativeOperands` reads coefficients, stage-zero
  values and the dyadic floor natively. The input and increment controllers route preceding-entry
  reads and descriptor sums through the same stack.
* `ContributionStack.system_expression_runsTo` evaluates row updates, sizes and thresholds
  on the shared stack. `ContributionStack.system_resolved_update_replay` installs the raw
  candidate address before the entry expression runs.
  `ContributionStack.system_rowArithmetic_value` realizes these expressions on the shared
  stack from the input, rank, floor, and old-default streams.
  `ContributionStack.system_groupRank_value`
  realizes both ranks from the representative tests and row input streams.
  `ContributionStack.system_rowInput_value` combines the preceding clamped stream and the
  scheduled sum of numbered contributions on the same candidate.
  `ContributionStack.system_retention_value` evaluates the guarded retention comparison
  using the half-size and buffered cutoff expressions.
  `ContributionStack.system_representative_value` selects the first present candidate at
  each endpoint. `ContributionStack.system_candidateEquality_value` interprets the comparison
  phases at their selected candidates. `ContributionStack.system_candidateVisit_value`
  and `ContributionStack.system_listVisit_value` preserve the current endpoint action and
  maps through raw dispatch and retained-ordinal selection.
  `ContributionStack.system_terminalVisit_target` reconstructs the lower row and retains the
  pending descriptor in the endpoint scope.
  `ContributionStack.system_exactVisit_value` applies the inherited action at the exact
  endpoint after the pending maps have run.
  `ContributionStack.system_descriptorVisit_value` uses that replay to realize the
  restoring descriptor oracle on the shared stack. Both paired midpoint requests reconstruct
  the first child and start an independent endpoint scope.
* `TerminalFrame.replay_inSpace` reconstructs a chain of terminal completions from its
  compact records. `TerminalFrame.popStack_eq_some_iff` identifies the predecessor indexed
  by the popped record. `TerminalFrame.completionAct_eq` connects that enumeration to the
  tour controller, and `TerminalFrame.completionTour_below` bounds its predecessor height.
* `ExactOrigin.move_eq_some_iff` gives the paired exact edge after replaying its producing row.
  `TerminalTour.graph_sound` joins these edges with terminal completions while retaining
  the returned incoming port as part of the canonical inverse index.
  `TerminalTour.view_inSpace` runs the controller with an indexed predecessor search.
  `TerminalTour.budget_oracle` implements its leaf requests in the common register budget,
  and `TerminalTour.frame_charge` bounds the framed state by the initial clock.
  `TerminalTour.tally_inSpace` computes the saturated count through the shared evaluator.
* `SourceTour.mem_complete_marks` locates the marked starts at their recovered sources,
  using supplied reversible lower-row moves. `SourceTour.saved_charge` bounds their
  encoded suspended queries and replies by the initial clock and the binary cap.
  `SourceTour.raw_forward`, `SourceTour.raw_backward` and `SourceTour.raw_tally` certify
  the indexed searches and capped count with supplied paired moves.
  The scored source tally reuses the same indexed traversal and counts only starts
  whose prescribed score rounds to its queried word.
  `SourceTour.retainedGraph_sound` preserves reversibility when each inner source is
  checked against its parent's requested retained ordinal. `SourceTour.budget_childOrdinalCheck`
  recovers that inner address using the existing replay budget.
  `SourceTour.run_childOrdinalProc` compares the requested port with the ordinal
  recovered by the restoring scans. `ContributionStack.system_ordinalRetention_run`
  reads the selected group's retention values through the shared evaluator.
  `SourceTour.pairedReply_runsTo` connects the decoded product address and lower row
  to the matching-port controller, and `SourceTour.budget_pairedReply` bounds its callbacks.
  `SourceTour.PairedStack.child_charge` pays for the actual suspended product frame
  when entering its reconstructed lower row. `SourceTour.budget_pairedChildContext`
  rebuilds the child's entry context within the parent's register budget.
  `SourceTour.PairedStack.budget_replayContext` replays nested source requests with
  one row context and at most one pending product query.
* `ContributionStack.system_previous_value` resolves the previous ordinal or default
  on the shared stack. `ContributionStack.system_clamped_value` evaluates the default
  or resolves a retained ordinal and clamps the selected update.
* `ContributionStack.system_forward_transition` and
  `ContributionStack.system_contribution_transition` charge the saved frames and child requests
  to decreases in the combined stack rank.
* `ContributionStack.systemMeaning` and `ContributionStack.system_calls_of_meaning`
  give the combined evaluator bounded call semantics.
-/

public section
noncomputable section

namespace Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal

open Cslib.Complexity Cslib.LogSpaceEstimation Cslib.Probability Cslib.RowCompression
  Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace
open Cslib.SignedDigitStream
open Cslib.StreamArithmetic (Dig encDig toDig)
open Cslib.Catalytic

/-- Requests that enter a row or choose its first operation. -/
inductive RowAction (K : ℕ) where
  /-- Enter the row supplied by the initial context. -/
  | enter
  /-- Start selection in the reconstructed row's final list. -/
  | select
  /-- Read the lower row as a restoring visit using the descriptor's endpoint map. -/
  | visit (q : DescriptorTerminal.Request K)
  deriving Fintype

/-- Requests shared by retained-list selection and recursive descriptor controllers. -/
inductive Request (K : ℕ) where
  /-- A retention test, a preceding-list ordinal or a numbered descriptor. -/
  | kept (q : Option ℕ ⊕ (ℕ ⊕ ℕ))
  /-- A local descriptor request or its final child delegation. -/
  | descriptor (q : DescriptorTerminal.Request K)
  /-- Enter the row or select its final list. -/
  | row (action : RowAction K)
  /-- Read the representative bit or a digit for the active retention comparison. -/
  | retention (q : Unit ⊕ Option (ℕ × ℕ))
  /-- Check an endpoint, compare two endpoints, or preserve the state between checks. -/
  | candidate (q : Option (ℕ ⊕ ℕ × ℕ))
  /-- Read the validity or catalytic bit at one endpoint of a comparison. -/
  | compare (q : CandidateEqRequest)
  /-- Visit a preceding-list ordinal or a descriptor of the producing group. -/
  | visit (route : ℕ ⊕ ℕ)

private def requestRepr (K : ℕ) :
    Request K ≃ (Option ℕ ⊕ (ℕ ⊕ ℕ)) ⊕
      (DescriptorTerminal.Request K ⊕
        (RowAction K ⊕ ((Unit ⊕ Option (ℕ × ℕ)) ⊕
          (Option (ℕ ⊕ ℕ × ℕ) ⊕ (CandidateEqRequest ⊕ (ℕ ⊕ ℕ)))))) where
  toFun
    | .kept q => .inl q
    | .descriptor q => .inr (.inl q)
    | .row a => .inr (.inr (.inl a))
    | .retention q => .inr (.inr (.inr (.inl q)))
    | .candidate q => .inr (.inr (.inr (.inr (.inl q))))
    | .compare q => .inr (.inr (.inr (.inr (.inr (.inl q)))))
    | .visit r => .inr (.inr (.inr (.inr (.inr (.inr r)))))
  invFun
    | .inl q => .kept q
    | .inr (.inl q) => .descriptor q
    | .inr (.inr (.inl a)) => .row a
    | .inr (.inr (.inr (.inl q))) => .retention q
    | .inr (.inr (.inr (.inr (.inl q)))) => .candidate q
    | .inr (.inr (.inr (.inr (.inr (.inl q))))) => .compare q
    | .inr (.inr (.inr (.inr (.inr (.inr r))))) => .visit r
  left_inv := fun q => by cases q <;> rfl
  right_inv := fun q => by rcases q with q | q | a | q | q | q | r <;> rfl

private abbrev encVisitRoute := encSum encNat encNat

private abbrev encComparisonOrVisit := encSum (encFinite CandidateEqRequest) encVisitRoute

private abbrev encCandidateProbe :=
  encSum encDescriptorRepRequest encComparisonOrVisit

private abbrev encCandidateRequest :=
  encSum encDescriptorRetentionRequest encCandidateProbe

private abbrev encRowOrCandidate (K : ℕ) :=
  encSum (encFinite (RowAction K)) encCandidateRequest

private abbrev encRequestRepr (K : ℕ) :=
  encSum encKeptMotionRequest
    (encSum (encFinite (DescriptorTerminal.Request K)) (encRowOrCandidate K))

/-- Sum tags for kept, descriptor, row, retention and candidate requests. -/
def encRequest (K : ℕ) : Request K ↪ List Bool :=
  (requestRepr K).toEmbedding.trans (encRequestRepr K)

private theorem requestRepr_inSpace (K : ℕ) :
    ComputableInSpace (requestRepr K) (encRequest K) (encRequestRepr K)
      (fun q => (encRequest K q).length) := of_inO (.of_eq fun _ => rfl)

/-- The controllers the forward portion of the common evaluator can start. -/
inductive Kind where
  /-- Inspect the incoming table clock. -/
  | enterRow
  /-- Visit the final list of a positive-clock lower row and restore its source. -/
  | enterVisit
  /-- Scan a producing group for the requested ordinal. -/
  | selectKept
  /-- Test whether a candidate survives the producing group's compression. -/
  | retain
  /-- Test whether this candidate is the first at its endpoint. -/
  | representative
  /-- Run the catalytic comparison of two candidates in the current group. -/
  | compare
  /-- Resolve a candidate to its immediately preceding list or its local descriptor. -/
  | visitCandidate
  /-- Select a retained ordinal and visit it without moving the caller's cursor. -/
  | visitList
  /-- Run the selected recursive descriptor operation. -/
  | descriptor (kind : DescriptorTerminal.Kind)
  /-- Visit a recursive descriptor and undo any local cursor moves. -/
  | visitDescriptor (kind : DescriptorTerminal.Kind)
  deriving DecidableEq, Fintype

variable {K : ℕ}

private def keptKind (m : ℕ) : (Option ℕ ⊕ (ℕ ⊕ ℕ)) → Option Kind
  | .inl r => r.map fun _ => .retain
  | .inr (.inl _) => some .selectKept
  | .inr (.inr i) => (DescriptorTerminal.kindAt m i).map Kind.descriptor

private def rowKind : RowAction K → Option Kind
  | .enter => some .enterRow
  | .select => some .selectKept
  | .visit q => if q.delegatesTerminal then some .enterVisit else none

private def compareKind (q : CandidateEqRequest) : Option Kind :=
  q.endpoint.map fun _ => .visitCandidate

/-- Classify a compact request without reading the reconstructed row parameters. -/
def kind (m : ℕ) : Request K → Option Kind
  | .kept q => keptKind m q
  | .descriptor q => if q.delegatesTerminal then some .enterRow else none
  | .row a => rowKind a
  | .retention (.inl _) => some .representative
  | .candidate (some (.inr _)) => some .compare
  | .candidate (some (.inl _)) => some .visitCandidate
  | .compare q => compareKind q
  | .visit (.inl _) => some .visitList
  | .visit (.inr i) => (DescriptorTerminal.kindAt m i).map Kind.visitDescriptor
  | .retention (.inr _) | .candidate none => none

private theorem keptKind_inSpace (m : ℕ) :
    ComputableInSpace (keptKind m) encKeptMotionRequest (encOption (encFinite Kind))
      fun q => (encKeptMotionRequest q).length := by
  have hr := budget_comp_linear (optionElim (encE := encOption (encFinite Kind)) none
    (of_finite (some ∘ Kind.descriptor))) (DescriptorTerminal.kindAt_inSpace m)
  have hr' := optionElim (encA := encNat) (encE := encOption (encFinite Kind)) none
    (budget_const (some Kind.retain))
  have h := sumElim hr'
    (sumElim (budget_const (encIn := encNat) (some Kind.selectKept)) hr)
  refine h.of_enc_eq ?_
  rintro (a | i | i)
  · cases a <;> rfl
  · rfl
  · cases h : DescriptorTerminal.kindAt m i <;> simp [keptKind, h]

/-- The procedure selector needs only linear space in the encoded request. -/
theorem kind_inSpace (m K : ℕ) :
    ComputableInSpace (kind m) (encRequest K) (encOption (encFinite Kind))
      fun q => (encRequest K q).length := by
  have hd := of_finite (encIn := encFinite (DescriptorTerminal.Request K))
    (encB := encOption (encFinite Kind))
    (fun q : DescriptorTerminal.Request K => if q.delegatesTerminal then some Kind.enterRow
      else none)
  have ha := of_finite (encIn := encFinite (RowAction K)) (encB := encOption (encFinite Kind))
    (rowKind (K := K))
  have hr := sumElim (encE := encOption (encFinite Kind))
    (budget_const (encIn := encUnit) (some Kind.representative))
    (budget_const (encIn := encOption Proc.encBoundPos) none)
  let e := encOption (encFinite Kind)
  have hp := optionElim (encE := e) none
    (sumElim (budget_const (encIn := encNat) (some Kind.visitCandidate))
      (budget_const (encIn := Proc.encBoundPos) (some Kind.compare)))
  have hv := sumElim (budget_const (encIn := encNat) (encB := e) (some Kind.visitList))
    (budget_comp_linear (optionElim (encE := e) none (of_finite (some ∘ Kind.visitDescriptor)))
      (DescriptorTerminal.kindAt_inSpace m))
  have hc := sumElim hr (sumElim hp
    (sumElim (of_finite (encIn := encFinite CandidateEqRequest) (encB := e) compareKind) hv))
  refine (budget_comp_linear (sumElim (keptKind_inSpace m) (sumElim hd (sumElim ha hc)))
    (requestRepr_inSpace K)).of_enc_eq ?_
  rintro (q | q | a | q | q | q | r)
  · rfl
  · rfl
  · cases a <;> rfl
  · cases q <;> rfl
  · rcases q with _ | q
    · rfl
    · cases q <;> rfl
  · rfl
  · cases r with
    | inl => rfl
    | inr i =>
      change e ((DescriptorTerminal.kindAt m i).map Kind.visitDescriptor) =
        e ((DescriptorTerminal.kindAt m i).elim none (some ∘ Kind.visitDescriptor))
      cases DescriptorTerminal.kindAt m i <;> rfl

/-- Forward calls preserve the pending terminal scope. Tests and paired motions start their
own scope before inspecting an endpoint. -/
def Request.keepsScope : Request K → Bool
  | .kept (.inl _) => false
  | .kept (.inr _) | .row .enter | .row .select | .visit _
    | .candidate (some (.inl _)) => true
  | .retention _ | .candidate _ | .compare _ => false
  | .descriptor q | .row (.visit q) => q.delegatesTerminal

/-- Decide whether a request belongs to the surrounding terminal scope in linear space. -/
theorem keepsScope_inSpace (K : ℕ) :
    ComputableInSpace Request.keepsScope (encRequest K) encBool
      (fun q => (encRequest K q).length) := by
  have hk : ComputableInSpace _ encKeptMotionRequest encBool
      (fun q => (encKeptMotionRequest q).length) :=
    sumElim (budget_const false) (budget_const true)
  have hd := of_finite (encIn := encFinite (DescriptorTerminal.Request K)) (encB := encBool)
    DescriptorTerminal.Request.delegatesTerminal
  have ha := of_finite (encIn := encFinite (RowAction K)) (encB := encBool)
    (fun a => (Request.row a).keepsScope)
  have hv := sumElim (encE := encBool)
    (budget_const (encIn := encFinite CandidateEqRequest) false)
    (budget_const (encIn := encVisitRoute) true)
  have hp := optionElim (encE := encBool) false
    (sumElim (budget_const (encIn := encNat) true) (budget_const (encIn := Proc.encBoundPos) false))
  have hc := sumElim (budget_const (encIn := encDescriptorRetentionRequest) false) (sumElim hp hv)
  refine (budget_comp_linear (sumElim hk (sumElim hd (sumElim ha hc)))
    (requestRepr_inSpace K)).of_enc_eq ?_
  rintro (q | q | a | q | q | q | r)
  · cases q <;> rfl
  · rfl
  · rfl
  · rfl
  · rcases q with _ | i | p <;> rfl
  · rfl
  · rfl

private def replyBit : DescriptorTerminal.Reply K → Bool
  | .inl _ => false
  | .inr (.inl b) | .inr (.inr b) => b

private def terminal : Bool → DescriptorTerminal.Reply K := fun b => .inr (.inr b)

/-- Forward calls return either a terminal or movement reply, or a signed digit. -/
abbrev Reply (K : ℕ) := DescriptorTerminal.Reply K ⊕ Dig

instance (K : ℕ) : Inhabited (Reply K) := ⟨.inl (.inr (.inr false))⟩

/-- A tag followed by the finite descriptor reply or the finite signed digit. -/
noncomputable abbrev encReply (K : ℕ) : Reply K ↪ List Bool :=
  encSum (encFinite (DescriptorTerminal.Reply K)) encDig

private theorem retentionReply_space (K : ℕ) :
    ComputableInSpace (Sum.map (replyBit (K := K)) id) (encReply K)
      (encRetentionAnswer encDig) fun r => (encReply K r).length :=
  sumElim
    (budget_sumInl (encC := encDig) (of_finite (encB := encBool) (replyBit (K := K))))
    (budget_sumInr (encB := encBool) (budget_id (enc := encDig) (.refl _)))

private def comparisonDigit (a : Bool × ZMod 2) : Dig :=
  toDig (if a.1 then (if a.2 = 1 then 2 else 1) else if a.2 = 1 then -1 else 0)

/-- Candidate actions use four digit payloads so backward ports and local Boolean guards
keep their existing descriptor reply encoding. -/
def comparisonReply (a : Bool × ZMod 2) : Reply K := .inr (comparisonDigit a)

private def decodeComparison (d : Dig) : Bool × ZMod 2 :=
  (decide (1 ≤ d.val), if d.val = -1 ∨ d.val = 2 then 1 else 0)

/-- Decode the validity and catalytic bits. Terminal Boolean replies carry a zero catalytic bit. -/
def comparisonAnswer : Reply K → Bool × ZMod 2 :=
  Sum.elim (fun a => (replyBit a, 0)) decodeComparison

private theorem comparisonAnswer_space (K : ℕ) :
    ComputableInSpace comparisonAnswer (encReply K) encCandidateEqAnswer
      fun r => (encReply K r).length :=
  sumElim (of_finite (encB := encCandidateEqAnswer) (fun a => (replyBit a, 0)))
    (of_finite (encB := encCandidateEqAnswer) decodeComparison)

/-- Decoding a packed comparison reply recovers its validity and catalytic bits. -/
theorem comparisonAnswer_reply (a : Bool × ZMod 2) :
    comparisonAnswer (comparisonReply (K := K) a) = a := by
  rcases a with ⟨b, bit⟩
  obtain ⟨i, rfl⟩ := ZMod.finEquiv 2 |>.surjective bit
  fin_cases i <;> cases b <;> rfl

private theorem comparisonReply_space (K : ℕ) :
    ComputableInSpace comparisonReply encCandidateEqAnswer (encReply K)
      fun a => (encCandidateEqAnswer a).length :=
  budget_sumInr (encB := encFinite (DescriptorTerminal.Reply K)) (of_finite comparisonDigit)

private def boolReply : Reply K → Bool := Prod.fst ∘ comparisonAnswer

private theorem boolReply_space (K : ℕ) :
    ComputableInSpace boolReply (encReply K) encBool fun r => (encReply K r).length :=
  (comparisonAnswer_space K).fst'

private theorem boolReply_comparisonReply (a : Bool × ZMod 2) :
    boolReply (comparisonReply (K := K) a) = a.1 :=
  congrArg Prod.fst (comparisonAnswer_reply (K := K) a)

section Contribution

open Cslib.StreamArithmetic (encNumReq zeroDig NumNode)
open NormalizedMoments

/-- The selected candidate and the numbered contribution to its row entry. -/
structure ContributionInput where
  /-- The candidate being read in this group. -/
  candidate : KeptVisitInput
  /-- The zero-based descriptor number of the summand. -/
  descriptor : ℕ
  /-- The inclusion and sign bits and the digit place. -/
  term : DescriptorTermQuery

/-- Frame the candidate, then the binary descriptor number, followed by the arithmetic
parameters. -/
enc_structure encContributionInput : ContributionInput where
  candidate : encKeptVisitInput, descriptor : encNat, term : encDescriptorTermQuery

/-- A tag followed by a forward comparison request or by the multiplication operand
and binary place. -/
abbrev encContributionRequest (K : ℕ) := encSum (encRequest K) encNumReq

/-- The candidate number of the summand, following all positions in the preceding list. -/
def ContributionInput.summandCandidate (K : ℕ) (q : ContributionInput) : ℕ :=
  CandidateRow.oldLen (compatibleCapacity K (groups q.candidate.budget))
    q.candidate.producingGroup + q.descriptor

/-- Compare the selected candidate with the descriptor, which lies after the preceding list. -/
def ContributionInput.compare (K : ℕ) (q : ContributionInput) : Request K :=
  .candidate (some (.inr (q.candidate.ordinal, q.summandCandidate K)))

private theorem contributionCompare_inSpace (K : ℕ) :
    ComputableInSpace (ContributionInput.compare K) encContributionInput (encRequest K)
      fun q => (encContributionInput q).length := by
  have h := budget_id (enc := encContributionInput) (.refl _)
  have hq := encContributionInput_candidate_budget h
  have hclock := encKeptVisitInput_budget_budget hq
  have hg := budget_groupCount (budget_unaryToNat hclock)
  have hj := encKeptVisitInput_producingGroup_budget hq
  have hclock' : (fun q : ContributionInput => q.candidate.budget) ≼
      fun q => (encContributionInput q).length := by
    simpa only [encUnary_apply, List.length_replicate] using hclock.length_le
  have hd : (fun q : ContributionInput => q.candidate.slack) ≼
      fun q => (encContributionInput q).length :=
    (BigOLe.of_le fun q : ContributionInput =>
      dyadicSlack_groups_le q.candidate.budget q.candidate.producingGroup).trans
      (hclock'.add (.const 1 _))
  have hold := budget_descriptorOldLen K hg hj hd
  have hidx := budget_natAdd hold (encContributionInput_descriptor_budget h)
  have hp := budget_prod (encKeptVisitInput_ordinal_budget hq) hidx
  have hr : ComputableInSpace
      (fun q => some (.inr (q.candidate.ordinal, q.summandCandidate K)))
      encContributionInput encDescriptorRepRequest (fun q => (encContributionInput q).length) :=
    budget_optionSome (budget_sumInr (encB := encNat) hp)
  exact (budget_sumInr (encB := encKeptMotionRequest)
    (budget_sumInr (encB := encFinite (DescriptorTerminal.Request K))
      (budget_sumInr (encB := encFinite (RowAction K))
        (budget_sumInr (encB := encDescriptorRetentionRequest)
          (budget_sumInl (encC := encComparisonOrVisit) hr))))).of_enc_eq fun _ => rfl

private def contributionAsk (K : ℕ) (q : ContributionInput) :
    Unit ⊕ Option (Bool × ℕ) → Request K ⊕ Option (Bool × ℕ)
  | .inl _ => .inl (q.compare K)
  | .inr r => .inr r

private theorem contributionAsk_inSpace (K : ℕ) :
    ComputableInSpace (fun x : ContributionInput × _ => contributionAsk K x.1 x.2)
      (encPair encContributionInput encComparedTermRequest) (encContributionRequest K)
      fun x => (encPair encContributionInput encComparedTermRequest x).length := by
  have hl := budget_sumInl (encC := encNumReq)
    (budget_comp_linear (contributionCompare_inSpace K) (fst encContributionInput encUnit))
  have hr := budget_sumInr (encB := encRequest K) (snd encContributionInput encNumReq)
  exact (sumElimSnd hl hr).of_enc_eq fun ⟨_, r⟩ => by cases r <;> rfl

/-- Route the guarded contribution's comparison to the native forward candidate controller.
After a match, delegate the coefficient and value digits to the multiplication operands. -/
noncomputable def contributionProc (K : ℕ) :
    Proc encContributionInput (encContributionRequest K) (encReply K) encDig :=
  let input := budget_id (enc := encContributionInput) (.refl _)
  let k := comparedDescriptorTermProc.comap ContributionInput.term
    (encContributionInput_term_budget input)
  ((k.mapAsk (fun (q, r) => contributionAsk K q r) (contributionAsk_inSpace K)).mapAns
    (Sum.map replyBit id) (retentionReply_space K))

/-- The comparison addresses the numbered descriptor on the new side of the list boundary. -/
theorem ContributionInput.compare_route (K : ℕ) (q : ContributionInput) :
    descriptorCandidateRoute K (groups q.candidate.budget) q.candidate.producingGroup
      (q.summandCandidate K) = .inr q.descriptor := by
  have h := Nat.le_add_right
    (CandidateRow.oldLen (compatibleCapacity K (groups q.candidate.budget))
      q.candidate.producingGroup) q.descriptor
  simp [descriptorCandidateRoute, ContributionInput.summandCandidate, Nat.not_lt_of_ge h]

/-- The controller restores the shared registers when the existing endpoint comparison and the
product operands restore them. A nonmatching endpoint requires no operand reads. -/
theorem contribution_runs {S : Type} {K : ℕ} (q : ContributionInput) (sameEndpoint : Bool)
    (coefficient value : ℕ → Dig)
    (read : (Request K ⊕ Option (Bool × ℕ)) → S → Reply K × S) (s : S)
    (hcompare : q.term.enabled → read (.inl (q.compare K)) s =
      (.inl (.inr (.inr sameEndpoint)), s))
    (hcoeff : q.term.enabled → sameEndpoint → ∀ t ≤ q.term.place + 20,
      read (.inr (some (false, t))) s = (.inr (coefficient t), s))
    (hvalue : q.term.enabled → sameEndpoint → ∀ t ≤ q.term.place + 20,
      read (.inr (some (true, t))) s = (.inr (value t), s))
    (hnoop : q.term.enabled → sameEndpoint → read (.inr none) s = (.inr zeroDig, s)) :
    let k := contributionProc K
    k.raw.RunsTo q read (k.start q, none) s
      (descriptorTermDigit { q.term with enabled := q.term.enabled && sameEndpoint }
        coefficient value, s) := by
  let oracle r state := let result := read (contributionAsk K q r) state
    (Sum.map (replyBit (K := K)) id result.1, result.2)
  have hs := run_comparedDescriptorTermProc q.term sameEndpoint coefficient value oracle s
    (fun h => by simp [oracle, contributionAsk, hcompare h, replyBit])
    (fun h he t ht => by simp [oracle, contributionAsk, hcoeff h he t ht])
    (fun h he t ht => by simp [oracle, contributionAsk, hvalue h he t ht])
    (fun h he => by simp [oracle, contributionAsk, hnoop h he])
  let k := contributionProc K
  have he : (k.script q).run read s =
      (descriptorTermDigit { q.term with enabled := q.term.enabled && sameEndpoint }
        coefficient value, s) := by
    dsimp only [k, contributionProc]
    rw [Proc.run_mapAns _ _ (oracle := fun r state =>
      let result := read r state; (Sum.map replyBit id result.1, result.2)) (fun _ _ => rfl)]
    change ((comparedDescriptorTermProc.script q.term).mapAsk (contributionAsk K q)).run
      (fun r state => let result := read r state; (Sum.map replyBit id result.1, result.2)) s = _
    rw [Proc.run_mapAsk (contributionAsk K q) _ (oracle := oracle) (fun _ _ => rfl)]
    exact hs
  rw [← he]
  exact k.runsTo_raw q read s

private theorem length_contributionCompare_le (m l K N : ℕ) :
    ∃ C : ℕ, ∀ {q : ContributionInput}, q.candidate.validCandidate m l K N = true →
      q.descriptor < descCount m l N q.candidate.slack →
      (encContributionRequest K (.inl (q.compare K))).length + 1 ≤ C * q.candidate.slack := by
  obtain ⟨C, hC⟩ := length_encNat_le_of_le_descriptorCandidateCount m l K N
  refine ⟨3 * C + 10, fun {q} hq hi => ?_⟩
  obtain ⟨hg, hq⟩ := (q.candidate.validCandidate_iff m l K N).mp hq
  have hj : q.summandCandidate K ≤ descriptorCandidateCount m l K N
      (groups q.candidate.budget) q.candidate.producingGroup := Nat.add_le_add_left hi.le _
  have hleft : (encNat q.candidate.ordinal).length ≤ C * q.candidate.slack := hC hg hq.le
  have hright : (encNat (q.summandCandidate K)).length ≤ C * q.candidate.slack := hC hg hj
  have htag := Nat.le_mul_of_pos_right 10 q.candidate.slack_pos
  change (encDescriptorRepRequest (some (.inr (q.candidate.ordinal, q.summandCandidate K)))).length
      + 5 + 1 + 1 ≤ _
  simp only [encDescriptorRepRequest, Proc.encBoundPos, encOption_some, encSum_inr,
    List.length_cons, length_encPair, Nat.add_mul, Nat.mul_assoc]
  omega

private theorem length_contributionOperand_le (K : ℕ) {q : DescriptorTermQuery}
    {r : Option (Bool × ℕ)} (h : ∀ b t, r = some (b, t) → t ≤ q.place + 20) :
    (encContributionRequest K (.inr r)).length ≤ q.place + 25 := by
  cases r with
  | none => change 1 ≤ _; omega
  | some bt =>
    obtain ⟨b, t⟩ := bt
    have hb := (length_encNat_le_self t).trans (h b t rfl)
    simp only [encContributionRequest, encNumReq, encSum_inr, encOption_some, List.length_cons,
      length_encPair, encBool_apply, List.length_nil]
    omega

/-- The comparison saves no local data. Operand frames fit in linear group slack when the
incoming digit place is bounded by the group's schedule. The bound includes the exact
encoded request and the stack delimiter. -/
theorem contribution_charge (m l K N D : ℕ) :
    ∃ C : ℕ, ∀ {q : ContributionInput} {z : (contributionProc K).Z}
      {r : Request K ⊕ Option (Bool × ℕ)},
      q.candidate.validCandidate m l K N = true →
      q.descriptor < descCount m l N q.candidate.slack → q.term.place ≤ D * q.candidate.slack →
      (contributionProc K).Saves q z r →
      ((contributionProc K).enc z).length + (encContributionRequest K r).length + 1 ≤
        C * q.candidate.slack := by
  obtain ⟨C, hC⟩ := length_contributionCompare_le m l K N
  let overhead := (NumNode.main descriptorProductExpr).slack + 27
  refine ⟨max C (65 * D + overhead), fun {q z r} hq hi hp hs => ?_⟩
  obtain ⟨request, h, rfl⟩ : ∃ req,
      comparedDescriptorTermProc.Saves q.term z req ∧ r = contributionAsk K q req := hs
  rcases (comparedDescriptorTermProc_saves h).2 with ⟨rfl, hf⟩ | ⟨op, rfl, hf, ho⟩
  · change (comparedDescriptorTermProc.enc z).length +
      (encContributionRequest K (.inl (q.compare K))).length + 1 ≤ _
    rw [hf, Nat.zero_add]
    exact (hC hq hi).trans (Nat.mul_le_mul_right _ (le_max_left ..))
  · have hs' := length_contributionOperand_le K ho
    have he := Nat.le_mul_of_pos_right overhead q.candidate.slack_pos
    have ht := Nat.mul_le_mul_left 65 hp
    change (comparedDescriptorTermProc.enc z).length +
      (encContributionRequest K (.inr op)).length + 1 ≤ _
    refine (show _ ≤ (65 * D + overhead) * q.candidate.slack from ?_).trans
      (Nat.mul_le_mul_right _ (le_max_right ..))
    rw [← Nat.mul_assoc] at ht
    rw [Nat.add_mul]
    dsimp only [overhead] at he ⊢
    omega

end Contribution

section Controllers

variable {Par : Type} {encPar : Par ↪ List Bool} (query : Par → Option KeptVisitInput)
  (hq : ComputableInSpace query encPar (encOption encKeptVisitInput) fun p => (encPar p).length)

include hq in
private theorem positiveClockBudget :
    ComputableInSpace (fun a => !decide (((query a).getD ⟨0, 0, 0⟩).budget = 0))
      encPar encBool (fun a => (encPar a).length) :=
  budget_boolNot (budget_natIsZero (budget_unaryToNat
    (encKeptVisitInput_budget_budget (budget_optionGetD ⟨0, 0, 0⟩ hq))))

private def entryProc :
    Proc encPar (encRequest K) (encFinite (DescriptorTerminal.Reply K))
      (encFinite (DescriptorTerminal.Reply K)) :=
  (Proc.ask (fun _ => Request.row (K := K) .select)
    Prod.snd (budget_const (encB := encRequest K) (.row .select))
    (snd encPar (encFinite (DescriptorTerminal.Reply K)))).guard (terminal false)
      (positiveClockBudget query hq)

private def selectionProc (m l K N : ℕ) :
    Proc encPar (encRequest K) (encFinite (DescriptorTerminal.Reply K))
      (encFinite (DescriptorTerminal.Reply K)) :=
  let hk := (descriptorKeptMotionProc m l K N).comap
    (fun a => (query a).getD ⟨0, 0, 0⟩) (budget_optionGetD ⟨0, 0, 0⟩ hq)
  let hs := hk.mapAns replyBit (of_finite replyBit)
  let hr := hs.map (terminal ∘ Prod.snd) (budget_finite terminal (snd encPar encBool))
  let er := encSum (encFinite (DescriptorTerminal.Request K)) (encRowOrCandidate K)
  (hr.mapAsk (Request.kept ∘ Prod.snd)
    ((budget_sumInl (encC := er)
      (snd encPar encKeptMotionRequest)).of_enc_eq (fun _ => rfl))).guard
      (terminal false) (budget_optionIsSome hq)

private noncomputable def liftReply
    (k : Proc encPar (encRequest K) (encFinite (DescriptorTerminal.Reply K))
      (encFinite (DescriptorTerminal.Reply K))) :
    Proc encPar (encRequest K) (encReply K) (encReply K) :=
  let h := sumElim (budget_id (enc := encFinite (DescriptorTerminal.Reply K)) (.refl _))
    (budget_const (encIn := encDig) (terminal (K := K) false))
  (k.mapAns (·.elim id fun _ => terminal false) h).map (Sum.inl ∘ Prod.snd)
    (budget_sumInl (encC := encDig) (snd encPar (encFinite (DescriptorTerminal.Reply K))))

private noncomputable def returnBit {Q : Type} {encQ : Q ↪ List Bool}
    (k : Proc encPar encQ (encReply K) encBool) : Proc encPar encQ (encReply K) (encReply K) :=
  k.map (fun (_, b) => Sum.inl (terminal b))
    (budget_sumInl (encC := encDig)
      (budget_finite (encC := encFinite (DescriptorTerminal.Reply K))
        terminal (snd encPar encBool)))

private noncomputable def liftComparison {Q : Type} {encQ : Q ↪ List Bool}
    (k : Proc encPar encQ encCandidateEqAnswer encCandidateEqAnswer) :
    Proc encPar encQ (encReply K) (encReply K) :=
  let r := k.mapAns comparisonAnswer (comparisonAnswer_space K)
  let outSpace := budget_comp_linear (f := Prod.snd) (g := comparisonReply (K := K))
    (comparisonReply_space K) (snd encPar encCandidateEqAnswer)
  r.map (fun a => comparisonReply a.2) outSpace

private theorem run_liftComparison {Q State : Type} {encQ : Q ↪ List Bool}
    (k : Proc encPar encQ encCandidateEqAnswer encCandidateEqAnswer)
    (call : Q → State → Reply K × State) (read : Q → State → (Bool × ZMod 2) × State)
    (hread : ∀ q s, (comparisonAnswer (call q s).1, (call q s).2) = read q s)
    (p : Par) (s : State) :
    ((liftComparison k).script p).run call s =
      let r := (k.script p).run read s
      (comparisonReply r.1, r.2) := by
  rw [liftComparison, Proc.script_map, Script.run_bind, Proc.run_mapAns _ _ hread]
  rfl

private noncomputable def guardCandidate (m l K N : ℕ)
    (k : Proc encPar (encRequest K) (encReply K) (encReply K)) :
    Proc encPar (encRequest K) (encReply K) (encReply K) :=
  k.guard (.inl (terminal false)) (budget_comp_linear
    (optionElim false (KeptVisitInput.validCandidate_space m l K N)) hq)

private noncomputable def retentionProc (m l K N b ηBits : ℕ) :
    Proc encPar (encRequest K) (encReply K) (encReply K) :=
  let k := (descriptorRetentionProc b ηBits).comap (fun a => (query a).getD ⟨0, 0, 0⟩)
    (budget_optionGetD ⟨0, 0, 0⟩ hq)
  let r := k.mapAns (Sum.map replyBit id) (retentionReply_space K)
  let tag := budget_sumInr (encB := encKeptMotionRequest)
    (budget_sumInr (encB := encFinite (DescriptorTerminal.Request K))
      (budget_sumInr (encB := encFinite (RowAction K))
        (budget_sumInl (encC := encCandidateProbe)
          (snd encPar encDescriptorRetentionRequest))))
  guardCandidate query hq m l K N
    ((returnBit r).mapAsk (Request.retention ∘ Prod.snd) (tag.of_enc_eq fun _ => rfl))

private theorem candidateRequest_space (K : ℕ) :
    ComputableInSpace (Request.candidate (K := K)) encDescriptorRepRequest (encRequest K)
      fun q => (encDescriptorRepRequest q).length := by
  let tag := budget_sumInr (encB := encKeptMotionRequest)
    (budget_sumInr (encB := encFinite (DescriptorTerminal.Request K))
      (budget_sumInr (encB := encFinite (RowAction K))
        (budget_sumInr (encB := encDescriptorRetentionRequest)
          (budget_sumInl (encC := encComparisonOrVisit)
            (budget_id (enc := encDescriptorRepRequest) (.refl _))))))
  exact tag.of_enc_eq fun _ => rfl

private noncomputable def representativeProc (m l K N : ℕ) :
    Proc encPar (encRequest K) (encReply K) (encReply K) :=
  let k := descriptorRepProc.comap (fun a => ((query a).getD ⟨0, 0, 0⟩).ordinal)
    (encKeptVisitInput_ordinal_budget (budget_optionGetD ⟨0, 0, 0⟩ hq))
  let r := k.mapAns boolReply (boolReply_space K)
  let tag := budget_comp_linear (candidateRequest_space K) (snd encPar encDescriptorRepRequest)
  guardCandidate query hq m l K N ((returnBit r).mapAsk (Request.candidate ∘ Prod.snd) tag)

/-- Run the catalytic protocol while the two candidate indices stay in its caller's request. -/
private noncomputable def comparisonProc :
    Proc encPar (encRequest K) (encReply K) (encReply K) :=
  let k := candidateEqProc.comap (encP' := encPar) (fun _ => ()) (budget_const ())
  let r := k.mapAns comparisonAnswer (comparisonAnswer_space K)
  let tag := budget_sumInr (encB := encKeptMotionRequest)
    (budget_sumInr (encB := encFinite (DescriptorTerminal.Request K))
      (budget_sumInr (encB := encFinite (RowAction K))
        (budget_sumInr (encB := encDescriptorRetentionRequest)
          (budget_sumInr (encB := encDescriptorRepRequest)
            (budget_sumInl (encC := encVisitRoute)
              (snd encPar (encFinite CandidateEqRequest)))))))
  (returnBit r).mapAsk (Request.compare ∘ Prod.snd) (tag.of_enc_eq fun _ => rfl)

private noncomputable def candidateVisitProc (m l K N : ℕ) :
    Proc encPar (encRequest K) (encReply K) (encReply K) :=
  let k := (descriptorCandidateRouteProc m l K N).comap
    (fun a => (query a).getD ⟨0, 0, 0⟩) (budget_optionGetD ⟨0, 0, 0⟩ hq)
  let tag := budget_sumInr (encB := encKeptMotionRequest)
    (budget_sumInr (encB := encFinite (DescriptorTerminal.Request K))
      (budget_sumInr (encB := encFinite (RowAction K))
        (budget_sumInr (encB := encDescriptorRetentionRequest)
          (budget_sumInr (encB := encDescriptorRepRequest)
            (budget_sumInr (encB := encFinite CandidateEqRequest) (snd encPar encVisitRoute))))))
  ((liftComparison k).mapAsk (Request.visit ∘ Prod.snd) (tag.of_enc_eq fun _ => rfl)).guard
    (comparisonReply (false, 0)) (budget_optionIsSome hq)

private def listVisitAsk : Option ℕ ⊕ ℕ → Request K
  | .inl q => .kept (.inl q)
  | .inr i => .candidate (some (.inl i))

private theorem listVisitAsk_inSpace (K : ℕ) :
    ComputableInSpace listVisitAsk encKeptVisitRequest (encRequest K)
      fun q => (encKeptVisitRequest q).length := by
  let right := encSum (encFinite (DescriptorTerminal.Request K)) (encRowOrCandidate K)
  have hl := budget_sumInl (encC := right)
    (budget_sumInl (encC := encVisitRoute) (budget_id (enc := encOption encNat) (.refl _)))
  have hr := budget_sumInr (encB := encKeptMotionRequest)
    (budget_sumInr (encB := encFinite (DescriptorTerminal.Request K))
      (budget_sumInr (encB := encFinite (RowAction K))
        (budget_sumInr (encB := encDescriptorRetentionRequest)
          (budget_sumInl (encC := encComparisonOrVisit)
            (budget_optionSome (budget_sumInl (encC := Proc.encBoundPos)
              (budget_id (enc := encNat) (.refl _))))))))
  exact (sumElim hl hr).of_enc_eq (fun q => by cases q <;> rfl)

private noncomputable def listVisitProc (m l K N : ℕ) :
    Proc encPar (encRequest K) (encReply K) (encReply K) :=
  let k := (descriptorKeptVisitProc m l K N).comap
    (fun a => (query a).getD ⟨0, 0, 0⟩) (budget_optionGetD ⟨0, 0, 0⟩ hq)
  let tag := budget_comp_linear (listVisitAsk_inSpace K) (snd encPar encKeptVisitRequest)
  ((liftComparison k).mapAsk (fun q => listVisitAsk q.2) tag).guard
    (comparisonReply (false, 0)) (budget_optionIsSome hq)

/-- Route a restoring descriptor's child through the lower-row visitor. Its local guards
and paired movements use the same requests as the moving descriptor. -/
def descriptorVisitAsk (q : DescriptorTerminal.Request K) : Request K :=
  if q.delegatesTerminal then .row (.visit q) else .descriptor q

/-- A restoring descriptor uses ordinary replies for inverse ports and guards, and the
comparison encoding for its terminal result. -/
def descriptorVisitReply : ProductVisit.Answer K (Bool × ZMod 2) → Reply K
  | .inl token => .inl (.inl token)
  | .inr (.inl guard) => .inl (.inr (.inl guard))
  | .inr (.inr result) => comparisonReply result

private def descriptorVisitAnswer : Reply K → ProductVisit.Answer K (Bool × ZMod 2)
  | .inl (.inl token) => .inl token
  | .inl (.inr (.inl guard)) => .inr (.inl guard)
  | .inl (.inr (.inr _)) => .inr (.inr (false, 0))
  | .inr digit => .inr (.inr (decodeComparison digit))

private theorem descriptorVisitAnswer_reply (a : ProductVisit.Answer K (Bool × ZMod 2)) :
    descriptorVisitAnswer (descriptorVisitReply a) = a := by
  rcases a with token | guard | result
  · rfl
  · rfl
  · exact congrArg (fun r : Bool × ZMod 2 => (Sum.inr (Sum.inr r) : ProductVisit.Answer K _))
      (comparisonAnswer_reply (K := K) result)

private def descriptorVisitProc (κ : DescriptorTerminal.Kind) :
    Proc encPar (encRequest K) (encReply K) (encReply K) :=
  let encD := encFinite (DescriptorTerminal.Request K)
  let encV := encFinite (ProductVisit.Answer K (Bool × ZMod 2))
  let k := (DescriptorTerminal.visitProc K (false, (0 : ZMod 2)) (fun _ => true) κ).comap
    (encP' := encPar) (fun _ => ()) (budget_const ())
  let decode := sumElim
    (of_finite (encB := encV) (fun a => descriptorVisitAnswer (.inl a)))
    (of_finite (encIn := encDig) (encB := encV) (fun a => descriptorVisitAnswer (.inr a)))
  let output := budget_comp_linear (of_finite (encB := encReply K) descriptorVisitReply)
    (snd encPar encV)
  let tag := budget_sumInr (encB := encKeptMotionRequest)
    (budget_ite (of_finite (encIn := encD) (encB := encBool)
        DescriptorTerminal.Request.delegatesTerminal)
      (budget_sumInr (encB := encD) (budget_sumInl (encC := encCandidateRequest)
        (of_finite (encIn := encD) (encB := encFinite (RowAction K)) RowAction.visit)))
      (budget_sumInl (encC := encRowOrCandidate K) (budget_id (enc := encD) (.refl _))))
  let tagSpace := budget_comp_linear tag (snd encPar encD)
  let r := (k.mapAns descriptorVisitAnswer (decode.of_enc_eq fun a => by cases a <;> rfl)).map
    (descriptorVisitReply ∘ Prod.snd) output
  have htag := tagSpace.of_enc_eq (g := descriptorVisitAsk ∘ Prod.snd) fun a => by
    rcases a with ⟨_, q⟩
    change encRequest K (descriptorVisitAsk q) = encRequestRepr K
      (.inr (if q.delegatesTerminal then .inr (.inl (.visit q)) else .inl q))
    by_cases h : q.delegatesTerminal <;> simp only [descriptorVisitAsk, h, ↓reduceIte] <;> rfl
  (r.mapAsk (descriptorVisitAsk ∘ Prod.snd) htag).guard
    (comparisonReply (false, 0)) (budget_optionIsSome hq)

/-- The suspended descriptor's request uses one of two finite payloads. -/
private theorem descriptorVisitAsk_length_le (q : DescriptorTerminal.Request K) :
    (encRequest K (descriptorVisitAsk q)).length ≤
      Nat.card (DescriptorTerminal.Request K) + Nat.card (RowAction K) + 3 := by
  unfold descriptorVisitAsk
  split
  · change (encRequestRepr K (.inr (.inr (.inl (.visit q))))).length ≤ _
    have ht := (length_encFinite_lt (RowAction.visit q)).le
    simp only [encRequestRepr, encRowOrCandidate, encSum_inr, encSum_inl, List.length_cons]
    omega
  · change (encRequestRepr K (.inr (.inl q))).length ≤ _
    have ht := (length_encFinite_lt q).le
    simp only [encRequestRepr, encSum_inr, encSum_inl, List.length_cons]
    omega

/-- Invoke the row-entry, retained-list, retention, comparison and descriptor procedures through
one evaluator. A missing reconstructed query returns failure. -/
noncomputable def proc (m l K N b ηBits : ℕ) :
    Kind → Proc encPar (encRequest K) (encReply K) (encReply K)
  | .enterRow => liftReply (entryProc query hq)
  | .enterVisit => (listVisitProc query hq m l K N).guard
    (comparisonReply (false, 0)) (positiveClockBudget query hq)
  | .selectKept => liftReply (selectionProc query hq m l K N)
  | .retain => retentionProc query hq m l K N b ηBits
  | .representative => representativeProc query hq m l K N
  | .compare => guardCandidate query hq m l K N comparisonProc
  | .visitCandidate => candidateVisitProc query hq m l K N
  | .visitList => listVisitProc query hq m l K N
  | .visitDescriptor κ => descriptorVisitProc query hq κ
  | .descriptor κ =>
    let k := (DescriptorTerminal.proc K κ).comap (encP' := encPar) (fun _ => ()) (budget_const ())
    liftReply ((k.mapAsk (Request.descriptor ∘ Prod.snd)
      ((budget_sumInr (encB := encKeptMotionRequest)
        (budget_sumInl (encC := encRowOrCandidate K)
          (snd encPar (encFinite (DescriptorTerminal.Request K))))).of_enc_eq (fun _ => rfl))).guard
      (terminal false) (budget_optionIsSome hq))

end Controllers

/-- The mutable part of the reconstructed context of a forward row call. -/
structure Row (m : ℕ) where
  /-- The row's task. -/
  task : RowTaskData m
  /-- The row's current environment. -/
  environment : EnvData 3
  /-- The current table budget, group and ordinal or descriptor number. -/
  query : KeptVisitInput

variable {m : ℕ}

/-- Frame the stored row task and environment before the ordinal query. -/
enc_structure encRow : Row m where
  task : (encRowTaskData (m := m)), environment : (encEnvData 3), query : encKeptVisitInput

section ScheduledContribution

open Cslib.StreamArithmetic (zeroDig)

private def Row.contributionInput (N A : ℕ) (r : Row m) (signal : Fin 2)
    (p : RowInputContext) : ContributionInput :=
  let d := r.query.slack
  let D := Desc.ofNat m N d p.operand
  ⟨r.query, p.operand, ⟨decide (signal = D.kind.signal),
    D.negativeTerm r.task.frame.a d, min p.place (A * d)⟩⟩

/-- Check that the schedule selects an in-range descriptor and digit place of this row. -/
def Row.acceptsContribution (l K N A : ℕ) (r : Row m) (p : RowInputContext) : Bool :=
  decide (p.call = .descriptor) && decide (p.clock = r.query.budget) &&
    decide (p.group = r.query.producingGroup) && r.query.validCandidate m l K N &&
    decide (p.operand < descCount m l N r.query.slack) && decide (p.place ≤ A * r.query.slack)

/-- An increment descriptor is accepted when the caller reserves the schedule's lookahead. -/
theorem Row.acceptsContribution_of_savedIncrement (l K N rate : ℕ)
    {r : Row m} {p : RowInputContext} {q : RowInputRequest}
    {z : (RowInputContext.proc m l N true).Z}
    (hv : r.query.validCandidate m l K N = true) (hc : p.clock = r.query.budget)
    (hg : p.group = r.query.producingGroup)
    (ht : p.place + descriptorSumWidth m l N r.query.slack + 4 ≤ rate * r.query.slack)
    (hs : (RowInputContext.proc m l N true).Saves p z q) (hq : q.call = .descriptor) :
    r.acceptsContribution l K N rate (p.step q) = true := by
  obtain ⟨hcall, hclock, hgroup, hindex, hplace⟩ :=
    RowInputContext.step_descriptor_bounds m l N hs hq
  have hd : p.slack = r.query.slack := by
    simp only [RowInputContext.slack, KeptVisitInput.slack, hc, hg]
  rw [hd] at hindex hplace
  simp [Row.acceptsContribution, hcall, hclock, hgroup, hc, hg, hv, hindex, hplace.trans ht]

variable {Par : Type} {encPar : Par ↪ List Bool} {V : Par → ℕ}
  {row : Par → Row m} {position : Par → RowInputContext} {signal : Par → Fin 2}

private theorem rowContribution_slack
    (hr : ComputableInSpace row encPar encRow V) : (fun x => (row x).query.slack) ≼ V := by
  have hl := (encKeptVisitInput_budget_budget (encRow_query_budget hr)).length_le
  simp only [encUnary_apply, List.length_replicate] at hl
  exact (BigOLe.of_le fun x =>
    dyadicSlack_groups_le (row x).query.budget (row x).query.producingGroup).trans
      (hl.add (.const 1 _))

private theorem budget_contributionInput (N A : ℕ)
    (hr : ComputableInSpace row encPar encRow V)
    (hs : ComputableInSpace signal encPar (encFinite (Fin 2)) V)
    (hp : ComputableInSpace position encPar encRowInputContext V) :
    ComputableInSpace (fun x => (row x).contributionInput N A (signal x) (position x))
      encPar encContributionInput V := by
  have hq := encRow_query_budget hr
  have hd := budget_comp_linear KeptVisitInput.slack_space hq
  have hi := encRowInputContext_operand_budget hp
  have hD := budget_descOfNat m (budget_const N) hd hi
  have ht := budget_natMin (encRowInputContext_place_budget hp)
    (budget_natMul (budget_const A) hd)
  have hb : (fun x => min (position x).place (A * (row x).query.slack)) ≼ V :=
    (BigOLe.of_le fun _ => min_le_right ..).trans (.const_mul A (rowContribution_slack hr))
  exact encContributionInput_mk_budget hq hi
    (budget_descriptorTermQuery (a := fun x => (row x).task.frame.a)
      (d := fun x => (row x).query.slack) hD hs ht hb)

private theorem budget_acceptsContribution (l K N A : ℕ)
    (hr : ComputableInSpace row encPar encRow V)
    (hp : ComputableInSpace position encPar encRowInputContext V) :
    ComputableInSpace (fun x => (row x).acceptsContribution l K N A (position x)) encPar encBool
      V := by
  have hq := encRow_query_budget hr
  have hd := budget_comp_linear KeptVisitInput.slack_space hq
  have hc := encRowInputContext_call_budget hp
  have htag := budget_finite (encC := encBool) (fun k : RowInputCall => decide (k = .descriptor)) hc
  have hclock := budget_natEq (budget_unaryToNat (encRowInputContext_clock_budget hp))
    (budget_unaryToNat (encKeptVisitInput_budget_budget hq))
  have hgroup := budget_natEq (encRowInputContext_group_budget hp)
    (encKeptVisitInput_producingGroup_budget hq)
  have hcandidate := budget_comp_linear (KeptVisitInput.validCandidate_space m l K N) hq
  have hoperand := budget_natLt (encRowInputContext_operand_budget hp)
    (budget_descCount m l N hd (rowContribution_slack hr))
  have hplace := budget_natLe (encRowInputContext_place_budget hp) (budget_natMul (budget_const A) hd)
  exact budget_boolAnd (budget_boolAnd (budget_boolAnd (budget_boolAnd
    (budget_boolAnd htag hclock) hgroup) hcandidate) hoperand) hplace

/-- Read a numbered term from the schedule's descriptor coordinates and the selected
candidate. A malformed request returns zero before invoking any reader. -/
noncomputable def scheduledContributionProc (l K N A : ℕ)
    (row : Par → Row m) (position : Par → RowInputContext) (signal : Par → Fin 2)
    (hr : ComputableInSpace row encPar encRow fun x => (encPar x).length)
    (hp : ComputableInSpace position encPar encRowInputContext fun x => (encPar x).length)
    (hs : ComputableInSpace signal encPar (encFinite (Fin 2)) fun x => (encPar x).length) :
    Proc encPar (encContributionRequest K) (encReply K) encDig :=
  ((contributionProc K).comap
    (fun x => (row x).contributionInput N A (signal x) (position x))
    (budget_contributionInput N A hr hs hp)).guard zeroDig (budget_acceptsContribution l K N A hr hp)

/-- Rejected coordinates return zero with the caller's registers intact. -/
theorem scheduledContribution_rejects {S : Type} (l K N A : ℕ)
    (row : Par → Row m) (position : Par → RowInputContext) (signal : Par → Fin 2)
    (hr : ComputableInSpace row encPar encRow fun x => (encPar x).length)
    (hp : ComputableInSpace position encPar encRowInputContext fun x => (encPar x).length)
    (hs : ComputableInSpace signal encPar (encFinite (Fin 2)) fun x => (encPar x).length)
    (x : Par) (h : (row x).acceptsContribution l K N A (position x) = false)
    (read : (Request K ⊕ Option (Bool × ℕ)) → S → Reply K × S) (s : S) :
    ((scheduledContributionProc l K N A row position signal hr hp hs).script x).run read s =
      (zeroDig, s) := by
  rw [scheduledContributionProc, Proc.run_guard]
  simp [h]

/-- Saving a scheduled term certifies the current budget and group, and charges the
complete request and local frame to that group's slack. -/
theorem scheduledContribution_saves (l K N A : ℕ)
    (row : Par → Row m) (position : Par → RowInputContext) (signal : Par → Fin 2)
    (hr : ComputableInSpace row encPar encRow fun x => (encPar x).length)
    (hp : ComputableInSpace position encPar encRowInputContext fun x => (encPar x).length)
    (hs : ComputableInSpace signal encPar (encFinite (Fin 2)) fun x => (encPar x).length) :
    let k := scheduledContributionProc l K N A row position signal hr hp hs
    ∃ C : ℕ, ∀ {x z r}, k.Saves x z r →
      (position x).call = .descriptor ∧ (position x).clock = (row x).query.budget ∧
      (position x).group = (row x).query.producingGroup ∧
      (k.enc z).length + (encContributionRequest K r).length + 1 ≤ C * (row x).query.slack := by
  obtain ⟨C, hC⟩ := contribution_charge m l K N A
  refine ⟨C, fun {x z r} hsave => ?_⟩
  let input := (row x).contributionInput N A (signal x) (position x)
  change (if (row x).acceptsContribution l K N A (position x) then
    (contributionProc K).Saves input z r else False) at hsave
  split at hsave
  · rename_i hvalid
    simp only [Row.acceptsContribution, Bool.and_eq_true, decide_eq_true_eq] at hvalid
    obtain ⟨⟨⟨⟨⟨hcall, hclock⟩, hgroup⟩, hcandidate⟩, hoperand⟩, _⟩ := hvalid
    refine ⟨hcall, hclock, hgroup, ?_⟩
    exact hC (q := input) hcandidate hoperand (min_le_right ..) hsave
  · exact hsave.elim

end ScheduledContribution

/-- Reconstructed registers. The modulus and roof are shared by all descendants, while
failed transitions have no row parameters. -/
structure Context (m : ℕ) where
  /-- The common field modulus. -/
  modulus : ℕ
  /-- The input-dependent exponent roof. -/
  roof : ℕ
  /-- The row addressed by the active request. -/
  row : Option (Row m)
  deriving Inhabited

/-- Frame the binary modulus and roof before the optional row registers. -/
enc_structure encContext : Context m where
  modulus : encNat, roof : encNat, row : (encOption (encRow (m := m)))

/-- A row entry starts in the last producing group, with the requested port as its ordinal. -/
def Row.ofCall (c : RowCallData m) : Row m :=
  ⟨c.task, c.environment, ⟨c.clock, groups c.clock - 1, c.port⟩⟩

/-- The controllers use the row's current query when reconstruction succeeded. -/
def Context.query (c : Context m) : Option KeptVisitInput := c.row.map Row.query

/-- The slack of the current producing group. -/
def Row.slack (r : Row m) : ℕ := dyadicSlack (groups r.query.budget) r.query.producingGroup

private def earlierList : (Option ℕ ⊕ (ℕ ⊕ ℕ)) → Bool
  | .inr (.inl _) => true
  | _ => false

private def Row.kept (r : Row m) (q : Option ℕ ⊕ (ℕ ⊕ ℕ)) : Option (Row m) :=
  if earlierList q && r.query.producingGroup == 0 then none
  else some {r with query := keptMotionContext r.query q}

/-- Reconstruct the lower row request and current owner's terminal check from a
numbered descriptor. The shared cursor is absent from both inputs. -/
def Context.terminalRead (p : EstimatorParams) (rounds N : ℕ)
    (c : Context m) (q : DescriptorTerminal.Request K) : Option (Desc.TerminalReadCall m) := do
  let r ← c.row
  q.terminalChild (Desc.ofNat m N r.slack r.query.ordinal) {p with roof := c.roof}
    r.task rounds N r.query.budget r.slack c.modulus r.environment

/-- The enclosing terminal map is present at a delegated read and is absent on a
transparent call, such as a delegation into a preceding list. -/
def Context.endpointCheck (p : EstimatorParams) (rounds N : ℕ)
    (c : Context m) : Request K → Option (DescEndpointMap m)
  | .descriptor q | .row (.visit q) =>
    (c.terminalRead p rounds N q).map Desc.TerminalReadCall.endpoint
  | _ => none

private def Context.replayKept (c : Context m) (q : Option ℕ ⊕ (ℕ ⊕ ℕ)) : Context m :=
  {c with row := c.row.bind (·.kept q)}

/-- Reconstruct the first child of a product descriptor for either paired midpoint request. -/
def Context.firstRead (p : EstimatorParams) (rounds N : ℕ)
    (c : Context m) : Option (RowCallData m) := do
  let r ← c.row
  (Desc.ofNat m N r.slack r.query.ordinal).productLeftCall {p with roof := c.roof}
    r.task rounds N r.query.budget r.slack c.modulus r.environment

private def entersChild (q : DescriptorTerminal.Request K) : Bool :=
  q.delegatesTerminal || q.productMotion.isSome

private theorem entersChild_of_local {q : DescriptorTerminal.Request K}
    {op : DescriptorTerminal.LocalOp} (h : q.localOp = some op) : entersChild q = false := by
  simp [entersChild, q.delegatesTerminal_of_local h, q.productMotion_of_local h]

private def Context.childRow (p : EstimatorParams) (rounds N : ℕ) (c : Context m)
    (q : DescriptorTerminal.Request K) : Option (RowCallData m) :=
  if q.productMotion.isSome then c.firstRead p rounds N
  else (c.terminalRead p rounds N q).map Desc.TerminalReadCall.row

private theorem Context.childRow_cases (p : EstimatorParams) (rounds N : ℕ) (c : Context m)
    (q : DescriptorTerminal.Request K) {r : RowCallData m}
    (h : c.childRow p rounds N q = some r) :
    c.firstRead p rounds N = some r ∨
      ∃ read, c.terminalRead p rounds N q = some read ∧ read.row = r := by
  unfold childRow at h
  split at h
  · exact .inl h
  · exact .inr (Option.map_eq_some_iff.mp h)

private def Context.replayDescriptor (p : EstimatorParams) (rounds N : ℕ)
    (c : Context m) (q : DescriptorTerminal.Request K) : Context m :=
  if entersChild q then {c with row := (c.childRow p rounds N q).map Row.ofCall}
  else c

private def Request.onReplay : Request K → Request K
  | .row (.visit q) => if q.delegatesTerminal then .descriptor q else .row (.visit q)
  | .candidate (some (.inl i)) => .kept (.inl (some i))
  | .visit route => .kept (.inr route)
  | q => q

private theorem Request.onReplay_length_le (q : Request K)
    {r : Option ℕ ⊕ (ℕ ⊕ ℕ)} (hr : q.onReplay = .kept r) :
    (encRequest K (.kept r)).length ≤ (encRequest K q).length := by
  rw [← hr]
  cases q with
  | candidate q =>
    rcases q with _ | i | p
    · exact le_rfl
    · change (encRequestRepr K (.inl (.inl (some i)))).length ≤
        (encRequestRepr K (.inr (.inr (.inr (.inr (.inl (some (.inl i)))))))).length
      simp only [encRequestRepr, encRowOrCandidate, encCandidateRequest, encCandidateProbe,
        encDescriptorRepRequest, encKeptMotionRequest, encSum_inl, encSum_inr, encOption_some,
        List.length_cons]
      omega
    · exact le_rfl
  | visit route =>
    change (encRequestRepr K (.inl (.inr route))).length ≤
      (encRequestRepr K (.inr (.inr (.inr (.inr (.inr (.inr route))))))).length
    simp only [encRequestRepr, encRowOrCandidate, encCandidateRequest, encCandidateProbe,
      encComparisonOrVisit, encVisitRoute, encKeptMotionRequest, encSum_inl, encSum_inr,
      List.length_cons]
    omega
  | row a =>
    cases a with
    | visit q =>
      simp only [onReplay] at hr
      split at hr <;> cases hr
    | _ => cases hr
  | _ => exact le_rfl

private def Context.replay (p : EstimatorParams) (rounds N : ℕ) (c : Context m) :
    Request K → Context m
  | .kept q => c.replayKept q
  | .descriptor q => c.replayDescriptor p rounds N q
  | _ => c

/-- Replay a compact request. Preceding-list calls decrement the group. A terminal or paired
child request installs its lower-clock task, moved environment and last producing group. -/
def Context.step (p : EstimatorParams) (rounds N : ℕ) (c : Context m) (q : Request K) : Context m :=
  c.replay p rounds N q.onReplay

/-- The lower row clocks drop by at least the caller's group slack. -/
theorem Context.terminalRead_drop (p : EstimatorParams) (rounds N : ℕ)
    (c : Context m) (q : DescriptorTerminal.Request K) {r : Row m} {a : Desc.TerminalReadCall m}
    (hr : c.row = some r) (ha : c.terminalRead p rounds N q = some a) :
    a.row.clock + r.slack ≤ r.query.budget := by
  simp only [terminalRead, hr, bind, Option.bind_some] at ha
  exact q.terminalChild_budget_add_slack_le _ _ _ rounds N _ _ _ _ ha

private theorem Context.firstRead_drop (p : EstimatorParams) (rounds N : ℕ)
    (c : Context m) {r : Row m} {a : RowCallData m}
    (hr : c.row = some r) (ha : c.firstRead p rounds N = some a) :
    a.clock + r.slack ≤ r.query.budget := by
  simp only [firstRead, hr, bind, Option.bind_some] at ha
  exact Desc.firstRowCall_budget_add_slack_le _ _ _ rounds N _ _ _ _
    (Desc.productLeftCall_eq_some _ _ _ rounds N _ _ _ _ ha)

private theorem Context.childRow_drop (p : EstimatorParams) (rounds N : ℕ)
    (c : Context m) (q : DescriptorTerminal.Request K) {r : Row m} {a : RowCallData m}
    (hr : c.row = some r) (ha : c.childRow p rounds N q = some a) :
    a.clock + r.slack ≤ r.query.budget := by
  rcases c.childRow_cases p rounds N q ha with h | ⟨read, h, rfl⟩
  · exact c.firstRead_drop p rounds N hr h
  · exact c.terminalRead_drop p rounds N q hr h

private def Row.frameAllowance (r : Row m) : ℕ :=
  r.task.frameCost + RowTaskData.frameRate m * r.query.budget

/-- The maximum numeric exponent and remaining clock in the current row. A missing row
has allowance zero. -/
def Context.exponentAllowance (c : Context m) : ℕ :=
  (c.row.map fun r => r.task.maxExponent + r.query.budget).getD 0

private theorem Context.rowExponent_le_allowance {c : Context m} {r : Row m}
    (hr : c.row = some r) : r.task.frame.a ≤ c.exponentAllowance := by
  simp only [exponentAllowance, hr, Option.map_some, Option.getD_some]
  refine (le_trans ?_ (Nat.le_add_right _ _))
  exact le_max_of_le_right (le_max_of_le_right (le_max_left ..))

private theorem Context.childRow_allowances_le (p : EstimatorParams) (rounds N : ℕ)
    (c : Context m) (q : DescriptorTerminal.Request K) {r : Row m} {a : RowCallData m}
    (hr : c.row = some r) (ha : c.childRow p rounds N q = some a) :
    a.task.maxExponent + a.clock ≤ r.task.maxExponent + r.query.budget ∧
      (Row.ofCall a).frameAllowance ≤ r.frameAllowance := by
  have hoff : (Desc.ofNat m N r.slack r.query.ordinal).offset < 2 * r.slack :=
    Nat.mod_lt _ (Nat.mul_pos (by decide) (dyadicSlack_pos _ _))
  have hdrop := c.childRow_drop p rounds N q hr ha
  rcases c.childRow_cases p rounds N q ha with h | ⟨read, h, rfl⟩
  · simp only [firstRead, hr, bind, Option.bind_some] at h
    obtain ⟨hexp, hframe⟩ := Desc.firstRowCall_growth_le _ _ _ rounds N _ _ _ _ hoff
      (Desc.productLeftCall_eq_some _ _ _ rounds N _ _ _ _ h)
    refine ⟨by omega, ?_⟩
    have h := Nat.mul_le_mul_left (RowTaskData.frameRate m) hdrop
    rw [Nat.mul_add] at h
    simpa only [Row.frameAllowance, Row.ofCall] using
      (show a.task.frameCost + RowTaskData.frameRate m * a.clock ≤
        r.task.frameCost + RowTaskData.frameRate m * r.query.budget by omega)
  · simp only [terminalRead, hr, bind, Option.bind_some] at h
    exact q.terminalChild_growth_add_clock_le _ _ _ rounds N _ _ _ _ hoff h

private theorem Context.childRow_of_none (p : EstimatorParams) (rounds N : ℕ)
    (c : Context m) (q : DescriptorTerminal.Request K) (hr : c.row = none) :
    c.childRow p rounds N q = none := by
  by_cases h : q.productMotion.isSome <;>
    simp [childRow, firstRead, terminalRead, hr, h]

/-- Bound the reconstructed row's exponent and suffix registers together with the allowance
for its remaining clock. A missing row has no frame to reconstruct. -/
def Context.frameAllowance (c : Context m) : ℕ := (c.row.map Row.frameAllowance).getD 0

/-- The allowance of the initial context is linear in its encoded length. The clock field
is unary, so its value is already charged to that length. -/
theorem Context.frameAllowance_le (c : Context m) :
    c.frameAllowance ≤ (RowTaskData.frameRate m + 1) * (encContext c).length := by
  cases h : c.row with
  | none => simp [frameAllowance, h]
  | some r =>
    have hsize : (encRowTaskData r.task).length + r.query.budget ≤ (encContext c).length := by
      simp only [encContext_apply, encContextFields, h, encOption_some, List.length_cons,
        encRow_apply, encRowFields, encKeptVisitInput_apply, encKeptVisitInputFields,
        length_encPair, encUnary_apply, List.length_replicate]
      omega
    have ht := r.task.frameCost_le_length.trans (show _ ≤ (encContext c).length by omega)
    have hb : r.query.budget ≤ (encContext c).length := by omega
    have hclock := Nat.mul_le_mul_left (RowTaskData.frameRate m) hb
    simp only [frameAllowance, h, Option.map_some, Option.getD_some, Row.frameAllowance,
      Nat.add_mul, Nat.one_mul]
    omega

private theorem Context.allowances_step_le (p : EstimatorParams) (rounds N : ℕ)
    (c : Context m) (q : Request K) :
    (c.step p rounds N q).exponentAllowance ≤ c.exponentAllowance ∧
      (c.step p rounds N q).frameAllowance ≤ c.frameAllowance := by
  unfold step
  generalize q.onReplay = request
  cases request with
  | row | retention | candidate | compare | visit => exact ⟨le_rfl, le_rfl⟩
  | kept q =>
    cases hr : c.row with
    | none => simp [replay, Context.replayKept, Context.exponentAllowance, Context.frameAllowance, hr]
    | some r =>
      simp only [replay, replayKept, exponentAllowance, frameAllowance, hr, Option.bind_some,
        Option.map_some, Option.getD_some, Row.kept]
      split
      · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
      · simp [Row.frameAllowance]
  | descriptor q =>
    simp only [replay, replayDescriptor]
    split
    · cases h : c.childRow p rounds N q with
      | none => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
      | some a =>
        cases hr : c.row with
        | none => simp [c.childRow_of_none p rounds N q hr] at h
        | some r =>
          simpa only [exponentAllowance, frameAllowance, h, hr, Option.map_some, Option.getD_some,
            Row.ofCall] using c.childRow_allowances_le p rounds N q hr h
    · exact ⟨le_rfl, le_rfl⟩

/-- Kept requests preserve the stored frame allowance. Descriptor delegation pays for
frame growth out of the clock spent. -/
theorem Context.frameAllowance_step_le (p : EstimatorParams) (rounds N : ℕ)
    (c : Context m) (q : Request K) : (c.step p rounds N q).frameAllowance ≤ c.frameAllowance :=
  (c.allowances_step_le p rounds N q).2

private theorem Context.allowances_reconstruct_le {α Z : Type} (p : EstimatorParams) (rounds N : ℕ)
    (init : α → Context m) (a : α) (q : Request K) (waiting : List (Request K × Z)) :
    let c := ProcSystem.reconstruct init (fun c q => c.step p rounds N q) ((q, waiting), a)
    c.exponentAllowance ≤ (init a).exponentAllowance ∧
      c.frameAllowance ≤ (init a).frameAllowance := by
  induction waiting generalizing q with
  | nil => exact (init a).allowances_step_le p rounds N q
  | cons f waiting ih =>
    dsimp only
    rw [ProcSystem.reconstruct_cons]
    exact ⟨(Context.allowances_step_le p rounds N _ q).1.trans (ih f.1).1,
      (Context.allowances_step_le p rounds N _ q).2.trans (ih f.1).2⟩

/-- Full replay, including the active request, preserves the initial clock allowance on
every encoded stack. The bound also covers malformed requests that clear the row. -/
theorem Context.frameAllowance_reconstruct_le {α Z : Type} (p : EstimatorParams) (rounds N : ℕ)
    (init : α → Context m) (a : α) (q : Request K) (waiting : List (Request K × Z)) :
    Context.frameAllowance
        (ProcSystem.reconstruct init (fun c q => c.step p rounds N q) ((q, waiting), a)) ≤
      (init a).frameAllowance :=
  (Context.allowances_reconstruct_le p rounds N init a q waiting).2

/-- A replayed row's numeric exponent is at most the initial largest exponent plus its
clock. This is the value bound needed before writing the exponent in unary. -/
theorem Context.exponent_le_reconstruct {α Z : Type} (p : EstimatorParams) (rounds N : ℕ)
    (init : α → Context m) (a : α) (q : Request K) (waiting : List (Request K × Z))
    {r : Row m}
    (hr : (ProcSystem.reconstruct init (fun c q => c.step p rounds N q) ((q, waiting), a)).row =
      some r) :
    r.task.frame.a ≤ (init a).exponentAllowance := by
  exact (Context.rowExponent_le_allowance hr).trans
    (Context.allowances_reconstruct_le p rounds N init a q waiting).1

/-- Any row in the context stores a field environment using its canonical representatives. -/
def Context.ValidEnvironment (c : Context m) : Prop :=
  c.modulus.Prime ∧ ∀ r ∈ c.row, ∃ σ : Environment c.modulus 3, r.environment = ofEnv σ

/-- Every replay step preserves the modulus and canonical storage of the row environment. -/
theorem Context.validEnvironment_step (p : EstimatorParams) (rounds N : ℕ)
    (c : Context m) (q : Request K) (hc : c.ValidEnvironment) :
    (c.step p rounds N q).ValidEnvironment := by
  unfold step
  generalize q.onReplay = request
  cases request with
  | row | retention | candidate | compare | visit => exact hc
  | kept q =>
    refine ⟨hc.1, ?_⟩
    intro r hr
    obtain ⟨old, hold, hnew⟩ := Option.mem_bind_iff.mp hr
    change old.kept q = some r at hnew
    unfold Row.kept at hnew
    split at hnew
    · cases hnew
    · cases hnew
      exact hc.2 old hold
  | descriptor q =>
    simp only [replay, replayDescriptor]
    split
    · refine ⟨hc.1, ?_⟩
      intro r hr
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_def.mp hr)
      cases ht : c.row with
      | none => simp [c.childRow_of_none p rounds N q ht] at ha
      | some old =>
        obtain ⟨σ, hσ⟩ := hc.2 old (by simp [ht])
        let _ : Fact c.modulus.Prime := ⟨hc.1⟩
        rcases c.childRow_cases p rounds N q ha with h | ⟨read, h, rfl⟩
        · simp only [firstRead, ht, bind, Option.bind_some, hσ] at h
          exact Desc.firstRowCall_environment _ _ _ rounds N _ _ σ
            (Desc.productLeftCall_eq_some _ _ _ rounds N _ _ _ _ h)
        · simp only [terminalRead, ht, bind, Option.bind_some, hσ] at h
          exact q.terminalChild_environment _ _ _ rounds N _ _ σ h
    · exact hc

/-- When a row is present, its stored group belongs to the producing groups of its clock. -/
def Context.ValidGroup (c : Context m) : Prop :=
  ∀ r ∈ c.row, r.query.producingGroup < groups r.query.budget

/-- A preceding-list request moves to an earlier group, and a final child starts its last group. -/
theorem Context.validGroup_step (p : EstimatorParams) (rounds N : ℕ)
    (c : Context m) (q : Request K) (hc : c.ValidGroup) : (c.step p rounds N q).ValidGroup := by
  unfold step
  generalize q.onReplay = request
  cases request with
  | row | retention | candidate | compare | visit => exact hc
  | kept q =>
    intro r hr
    obtain ⟨old, hold, hnew⟩ := Option.mem_bind_iff.mp hr
    change old.kept q = some r at hnew
    unfold Row.kept at hnew
    split at hnew
    · cases hnew
    · cases hnew
      simpa only [keptMotionContext_budget] using
        (keptMotionContext_group_le old.query q).trans_lt (hc old hold)
  | descriptor q =>
    simp only [replay, replayDescriptor]
    split
    · intro r hr
      obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_def.mp hr)
      simp [Row.ofCall, groups]
    · exact hc

private theorem Context.step_constants (p : EstimatorParams) (rounds N : ℕ)
    (c : Context m) (q : Request K) :
    (c.step p rounds N q).modulus = c.modulus ∧ (c.step p rounds N q).roof = c.roof := by
  unfold step
  generalize q.onReplay = request
  cases request with
  | kept | row | retention | candidate | compare | visit => exact ⟨rfl, rfl⟩
  | descriptor q =>
    simp only [replay, replayDescriptor]
    split <;> exact ⟨rfl, rfl⟩

private theorem Context.modulus_reconstruct {α Z : Type} (p : EstimatorParams) (rounds N : ℕ)
    (init : α → Context m) (a : α) (q : Request K) (waiting : List (Request K × Z)) :
    (ProcSystem.reconstruct init (fun c q => c.step p rounds N q) ((q, waiting), a)).modulus =
      (init a).modulus := by
  induction waiting generalizing q with
  | nil => exact ((init a).step_constants p rounds N q).1
  | cons f waiting ih =>
    rw [ProcSystem.reconstruct_cons]
    exact (Context.step_constants p rounds N _ q).1.trans (ih f.1)

private def Context.KindBound (rounds bound : ℕ) (c : Context m) : Prop :=
  ∀ r ∈ c.row, r.task.kind.depth rounds ≤ bound

private theorem Context.kindBound_step (p : EstimatorParams) (rounds N bound : ℕ)
    (c : Context m) (q : Request K) (hbase : 20 + 8 * rounds ≤ bound)
    (hc : c.KindBound rounds bound) : (c.step p rounds N q).KindBound rounds bound := by
  unfold step
  generalize q.onReplay = request
  cases request with
  | row | retention | candidate | compare | visit => exact hc
  | kept q =>
    intro r hr
    obtain ⟨old, hold, hnew⟩ := Option.mem_bind_iff.mp hr
    change old.kept q = some r at hnew
    unfold Row.kept at hnew
    split at hnew
    · cases hnew
    · cases hnew
      exact hc old hold
  | descriptor q =>
    simp only [replay, replayDescriptor]
    split
    · intro r hr
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_def.mp hr)
      cases ht : c.row with
      | none => simp [c.childRow_of_none p rounds N q ht] at ha
      | some old =>
        have hold := hc old (by simp [ht])
        rcases c.childRow_cases p rounds N q ha with h | ⟨read, h, rfl⟩
        · simp only [firstRead, ht, bind, Option.bind_some] at h
          exact Desc.firstRowCall_depth_le _ _ _ rounds N _ _ _ bound _ hbase hold
            (Desc.productLeftCall_eq_some _ _ _ rounds N _ _ _ _ h)
        · simp only [terminalRead, ht, bind, Option.bind_some] at h
          exact Desc.terminalReadCall_depth_le _ _ _ rounds N _ _ _ bound _ hbase hold
            (q.terminalChild_eq_some _ _ _ rounds N _ _ _ _ h)
    · exact hc

private def Context.OrdinalBound (width : ℕ) (c : Context m) : Prop :=
  ∀ r ∈ c.row, (encNat r.query.ordinal).length ≤ width

private theorem Context.ordinalBound_step (p : EstimatorParams) (rounds N width : ℕ)
    (c : Context m) (q : Request K) (hN : 0 < N) (hport : (encNat N).length ≤ width)
    (hq : (encRequest K q).length ≤ width) (hc : c.OrdinalBound width) :
    (c.step p rounds N q).OrdinalBound width := by
  unfold step
  generalize hrequest : q.onReplay = request
  cases request with
  | row | retention | candidate | compare | visit => exact hc
  | kept kept =>
    intro r hr
    obtain ⟨old, _, hnew⟩ := Option.mem_bind_iff.mp hr
    change old.kept kept = some r at hnew
    unfold Row.kept at hnew
    split at hnew
    · cases hnew
    · cases hnew
      apply (keptMotionContext_ordinal_length_le old.query kept).trans
      apply Nat.le_trans _ ((q.onReplay_length_le hrequest).trans hq)
      change (encKeptMotionRequest kept).length ≤ (encRequestRepr K (.inl kept)).length
      simp only [encRequestRepr, encSum_inl, List.length_cons]
      omega
  | descriptor q =>
    simp only [replay, replayDescriptor]
    split
    · intro r hr
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_def.mp hr)
      cases ht : c.row with
      | none => simp [c.childRow_of_none p rounds N q ht] at ha
      | some old =>
        have hp : a.port < N := by
          rcases c.childRow_cases p rounds N q ha with h | ⟨read, h, rfl⟩
          · simp only [firstRead, ht, bind, Option.bind_some] at h
            rw [Desc.firstRowCall_port _ _ _ rounds N _ _ _ _
              (Desc.productLeftCall_eq_some _ _ _ rounds N _ _ _ _ h)]
            exact Nat.mod_lt _ hN
          · simp only [terminalRead, ht, bind, Option.bind_some] at h
            exact Desc.terminalReadCall_port_lt _ _ _ rounds N _ _ _ _ hN
              (q.terminalChild_eq_some _ _ _ rounds N _ _ _ _ h)
        exact (length_encNat_mono hp.le).trans hport
    · exact hc

/-- A suspended terminal delegation stores the number of earlier groups passed before
choosing its descriptor, and the number of that descriptor in the producing group. -/
structure TerminalFrame where
  /-- Distance from the caller's producing group to the descriptor's group. -/
  groupLag : ℕ
  /-- Number of the descriptor within the selected group. -/
  descriptor : ℕ
  deriving DecidableEq

/-- Frame the binary group lag before the binary descriptor number. -/
enc_structure encTerminalFrame : TerminalFrame where
  groupLag : encNat, descriptor : encNat

/-- The selected group's slack uses the caller's clock and its relative group address. -/
def TerminalFrame.slack (f : TerminalFrame) (q : KeptVisitInput) : ℕ :=
  dyadicSlack (groups q.budget) (q.producingGroup - f.groupLag)

private def TerminalFrame.count (m walk N : ℕ) (q : KeptVisitInput) (lag : ℕ) : ℕ :=
  descCount m walk N ((TerminalFrame.mk lag 0).slack q)

private theorem TerminalFrame.count_pos (m walk N : ℕ) (q : KeptVisitInput)
    (lag : ℕ) (hN : 0 < N) : 0 < count m walk N q lag := by
  have hd := dyadicSlack_pos (groups q.budget) (q.producingGroup - lag)
  unfold count slack descCount kindCount
  positivity

private def TerminalFrame.block (m walk N : ℕ) (q : KeptVisitInput)
    (lag : ℕ) : List TerminalFrame :=
  (List.range (count m walk N q lag)).map (TerminalFrame.mk lag)

/-- All syntactic predecessors of a completion, ordered by group lag and then descriptor
number. The reverse test rejects those that do not reconstruct a valid terminal move. -/
def TerminalFrame.candidates (m walk N : ℕ) (q : KeptVisitInput) : List TerminalFrame :=
  (List.range (q.producingGroup + 1)).flatMap (block m walk N q)

/-- Membership checks only the relative group and that group's descriptor bound. -/
theorem TerminalFrame.mem_candidates {m walk N : ℕ} {q : KeptVisitInput} {f : TerminalFrame} :
    f ∈ candidates m walk N q ↔
      f.groupLag ≤ q.producingGroup ∧ f.descriptor < descCount m walk N (f.slack q) := by
  obtain ⟨lag, i⟩ := f
  simp [candidates, block, List.mem_flatMap, List.mem_map, count, slack, and_left_comm]

namespace TerminalFrame

section KeptAddress

open NormalizedMoments

variable (m walk K N M : ℕ) (keep : ℕ → ℕ → Bool)

private def keptRouteAt (j o : ℕ) : Option (ℕ ⊕ ℕ) :=
  (Proc.nthTrue (descriptorCandidateCount m walk K N (groups M) j) (keep j) o).map
    (descriptorCandidateRoute K (groups M) j)

private theorem keptRouteAt_eq_old {j o c : ℕ} :
    keptRouteAt m walk K N M keep j o = some (.inl c) ↔
      c < CandidateRow.oldLen (compatibleCapacity K (groups M)) j ∧
        Proc.trueOrdinal (keep j) c = some o := by
  let old := CandidateRow.oldLen (compatibleCapacity K (groups M)) j
  simp only [keptRouteAt, Option.map_eq_some_iff, Proc.nthTrue_eq_some_iff,
    descriptorCandidateRoute, descriptorCandidateCount]
  change (∃ i, (i < old + _ ∧ _) ∧ (if i < old then _ else _) = _) ↔ _
  constructor
  · rintro ⟨i, ⟨_, hi⟩, h⟩
    split at h
    · obtain rfl := Sum.inl.inj h
      exact ⟨‹_›, hi⟩
    · cases h
  · rintro ⟨hc, ho⟩
    exact ⟨c, ⟨by omega, ho⟩, by rw [ite_eq_left hc]⟩

private theorem keptRouteAt_eq_new {j o i : ℕ} :
    keptRouteAt m walk K N M keep j o = some (.inr i) ↔
      i < descCount m walk N (dyadicSlack (groups M) j) ∧
        Proc.trueOrdinal (keep j) (CandidateRow.oldLen (compatibleCapacity K (groups M)) j + i) =
          some o := by
  let old := CandidateRow.oldLen (compatibleCapacity K (groups M)) j
  let n := descCount m walk N (dyadicSlack (groups M) j)
  simp only [keptRouteAt, Option.map_eq_some_iff, Proc.nthTrue_eq_some_iff,
    descriptorCandidateRoute, descriptorCandidateCount]
  change (∃ c, (c < old + n ∧ _) ∧ (if c < old then _ else _) = _) ↔ i < n ∧ _
  constructor
  · rintro ⟨c, ⟨hc, ho⟩, h⟩
    split at h
    · cases h
    · have he := Sum.inr.inj h
      have hci : c = old + i := by omega
      exact ⟨by omega, hci ▸ ho⟩
  · rintro ⟨hi, ho⟩
    refine ⟨old + i, ⟨by omega, ho⟩, ?_⟩
    rw [ite_eq_right (by omega), show old + i - old = i by omega]

/-- Resolve an ordinal in the list produced at group `j` to the current or earlier descriptor
that supplied its position. A missing ordinal resolves to no address. -/
def resolveKept : ℕ → ℕ → Option TerminalFrame
  | 0, o => (keptRouteAt m walk K N M keep 0 o).bind
      fun r => r.elim (fun _ => none) (fun i => some ⟨0, i⟩)
  | j + 1, o => (keptRouteAt m walk K N M keep (j + 1) o).bind fun r =>
      r.elim (fun c => (resolveKept j c).map fun f => ⟨f.groupLag + 1, f.descriptor⟩)
        (fun i => some ⟨0, i⟩)

/-- Follow a descriptor's index through the produced lists. Return no ordinal if the descriptor
or any later occurrence at its old-list position fails the corresponding group's test. -/
def keptOrdinal : ℕ → TerminalFrame → Option ℕ
  | j, ⟨0, i⟩ =>
      if i < descCount m walk N (dyadicSlack (groups M) j) then
        Proc.trueOrdinal (keep j) (CandidateRow.oldLen (compatibleCapacity K (groups M)) j + i)
      else none
  | 0, ⟨_ + 1, _⟩ => none
  | j + 1, ⟨lag + 1, i⟩ => (keptOrdinal j ⟨lag, i⟩).bind fun c =>
      if c < CandidateRow.oldLen (compatibleCapacity K (groups M)) (j + 1) then
        Proc.trueOrdinal (keep (j + 1)) c
      else none

/-- Resolving a kept ordinal and recovering it from its descriptor address are partial inverses. -/
theorem resolveKept_eq_some_iff {j o : ℕ} {f : TerminalFrame} :
    resolveKept m walk K N M keep j o = some f ↔
      keptOrdinal m walk K N M keep j f = some o := by
  induction j generalizing o f with
  | zero =>
    obtain ⟨_ | lag, i⟩ := f
    · simp only [resolveKept, keptOrdinal, Option.bind_eq_some_iff, ite_eq_iff, reduceCtorEq,
        and_false, or_false]
      constructor
      · rintro ⟨r, hr, h⟩
        cases r with
        | inl c => cases h
        | inr k =>
          have he : k = i := congrArg TerminalFrame.descriptor (Option.some.inj h)
          subst k
          exact (keptRouteAt_eq_new m walk K N M keep).mp hr
      · rintro ⟨hi, ho⟩
        exact ⟨.inr i, (keptRouteAt_eq_new m walk K N M keep).mpr ⟨hi, ho⟩, rfl⟩
    · simp only [resolveKept, keptOrdinal, Option.bind_eq_some_iff, reduceCtorEq,
        iff_false]
      rintro ⟨r, _, h⟩
      cases r with
      | inl c => cases h
      | inr k =>
        have he := congrArg TerminalFrame.groupLag (Option.some.inj h)
        simp at he
  | succ j ih =>
    obtain ⟨_ | lag, i⟩ := f
    · simp only [resolveKept, keptOrdinal, Option.bind_eq_some_iff, ite_eq_iff, reduceCtorEq,
        and_false, or_false]
      constructor
      · rintro ⟨r, hr, h⟩
        cases r with
        | inl c =>
          obtain ⟨a, _, he⟩ := Option.map_eq_some_iff.mp h
          have he' := congrArg TerminalFrame.groupLag he
          simp at he'
        | inr k =>
          have he : k = i := congrArg TerminalFrame.descriptor (Option.some.inj h)
          subst k
          exact (keptRouteAt_eq_new m walk K N M keep).mp hr
      · rintro ⟨hi, ho⟩
        exact ⟨.inr i, (keptRouteAt_eq_new m walk K N M keep).mpr ⟨hi, ho⟩, rfl⟩
    · simp only [resolveKept, keptOrdinal, Option.bind_eq_some_iff, ite_eq_iff, reduceCtorEq,
        and_false, or_false]
      constructor
      · rintro ⟨r, hr, h⟩
        cases r with
        | inl c =>
          obtain ⟨⟨g, k⟩, hf, he⟩ := Option.map_eq_some_iff.mp h
          cases he
          have hlocal := (keptRouteAt_eq_old m walk K N M keep).mp hr
          exact ⟨c, ih.mp hf, by simp [hlocal.1, hlocal.2]⟩
        | inr k =>
          have he := congrArg TerminalFrame.groupLag (Option.some.inj h)
          simp at he
      · rintro ⟨c, hc, ho⟩
        exact ⟨.inl c, (keptRouteAt_eq_old m walk K N M keep).mpr ho,
          Option.map_eq_some_iff.mpr ⟨⟨lag, i⟩, ih.mpr hc, rfl⟩⟩

/-- Every resolved address is enumerated by the terminal graph for that row. -/
theorem resolveKept_mem_candidates {q : KeptVisitInput} {f : TerminalFrame}
    (h : resolveKept m walk K N q.budget keep q.producingGroup q.ordinal = some f) :
    f ∈ candidates m walk N q := by
  rw [mem_candidates]
  have hi := (resolveKept_eq_some_iff m walk K N q.budget keep).mp h
  suffices ∀ j (a : TerminalFrame) o, keptOrdinal m walk K N q.budget keep j a = some o →
      a.groupLag ≤ j ∧
        a.descriptor < descCount m walk N (dyadicSlack (groups q.budget) (j - a.groupLag)) by
    exact this _ _ _ hi
  intro j
  induction j with
  | zero =>
    rintro ⟨_ | lag, i⟩ o ho
    · simp only [keptOrdinal, ite_eq_iff, reduceCtorEq, and_false, or_false] at ho
      exact ⟨le_rfl, ho.1⟩
    · cases ho
  | succ j ih =>
    rintro ⟨_ | lag, i⟩ o ho
    · simp only [keptOrdinal, ite_eq_iff, reduceCtorEq, and_false, or_false] at ho
      exact ⟨Nat.zero_le _, ho.1⟩
    · rw [keptOrdinal, Option.bind_eq_some_iff] at ho
      obtain ⟨c, hc, _⟩ := ho
      obtain ⟨hl, hi⟩ := ih _ c hc
      exact ⟨Nat.succ_le_succ hl, by simpa only [Nat.succ_sub_succ_eq_sub] using hi⟩

/-- For representative retention tests, a resolved address reads exactly the retained
endpoint. In particular, aliases to earlier lists preserve the endpoint. -/
theorem resolveKept_term {ι : Type*} {s : Finset ι} {Δ : ℕ → ι → Fin 2 → ℝ}
    (X : CandidateRow s Δ) {j : ℕ}
    (hterms : ∀ k ≤ j, X.terms k = descCount m walk N (dyadicSlack (groups M) k))
    (hrep : ∀ k ≤ j, ∀ c < X.count (compatibleCapacity K (groups M)) k,
      X.keep k c = true → IsRep (X.cand (compatibleCapacity K (groups M)) k) c) (o : ℕ) :
    X.pos (compatibleCapacity K (groups M)) (j + 1) o =
      (resolveKept m walk K N M X.keep j o).bind
        (fun f => X.term (j - f.groupLag) f.descriptor) := by
  let n := compatibleCapacity K (groups M)
  have readPos (k : ℕ) (hk : k ≤ j) (ord : ℕ) :
      X.pos n (k + 1) ord =
        (Proc.nthTrue (descriptorCandidateCount m walk K N (groups M) k) (X.keep k) ord).bind
          (X.cand n k) := by
    have hc : X.count n k = descriptorCandidateCount m walk K N (groups M) k := by
      rw [X.count_eq, descriptorCandidateCount, hterms k hk]
    rw [X.pos_succ, hc]
    have hn : nthCand (descriptorCandidateCount m walk K N (groups M) k)
        (fun c => X.keep k c = true) ord =
          Proc.nthTrue (descriptorCandidateCount m walk K N (groups M) k) (X.keep k) ord := by
      classical
      simp [nthCand, Proc.nthTrue]
    cases hs : nthCand (descriptorCandidateCount m walk K N (groups M) k)
        (fun c => X.keep k c = true) ord with
    | none => rw [← hn, hs, Option.bind_none, Option.bind_none]
    | some c =>
      have ⟨hb, ht⟩ := nthCand_spec hs
      rw [← hc] at hb
      have hr : IsRep (X.cand n k) c := hrep k hk c hb ht
      simp only [← hn, hs, Option.bind_some, CandidateRow.repPos, ite_eq_left hr]
  revert o
  suffices ∀ k ≤ j, ∀ ord, X.pos n (k + 1) ord =
      (resolveKept m walk K N M X.keep k ord).bind
        (fun f => X.term (k - f.groupLag) f.descriptor) by
    exact this j le_rfl
  intro k
  induction k with
  | zero =>
    intro hk ord
    rw [readPos 0 hk, resolveKept, keptRouteAt]
    cases hs : Proc.nthTrue (descriptorCandidateCount m walk K N (groups M) 0) (X.keep 0) ord
    · rfl
    · simp [descriptorCandidateRoute, CandidateRow.cand, candPos, CandidateRow.oldLen]
  | succ k ih =>
    intro hk ord
    rw [readPos (k + 1) hk, resolveKept, keptRouteAt]
    cases hs : Proc.nthTrue (descriptorCandidateCount m walk K N (groups M) (k + 1))
        (X.keep (k + 1)) ord with
    | none => rfl
    | some c =>
      have oldEq : CandidateRow.oldLen n (k + 1) =
          CandidateRow.oldLen (compatibleCapacity K (groups M)) (k + 1) := rfl
      by_cases hc : c < CandidateRow.oldLen (compatibleCapacity K (groups M)) (k + 1)
      · simp only [Option.bind_some, Option.map_some, descriptorCandidateRoute, CandidateRow.cand,
          candPos, oldEq, ite_eq_left hc, Sum.elim_inl]
        rw [ih (Nat.le_of_succ_le hk)]
        cases resolveKept m walk K N M X.keep k c <;> simp
      · simp [descriptorCandidateRoute, CandidateRow.cand, candPos, oldEq, hc]

end KeptAddress

end TerminalFrame

private theorem TerminalFrame.candidates_nodup (m walk N : ℕ) (q : KeptVisitInput) :
    (candidates m walk N q).Nodup :=
  List.nodup_flatMap_map List.nodup_range (fun _ => List.nodup_range)
    (fun _ _ _ _ he => ⟨congrArg groupLag he, congrArg descriptor he⟩)

private def TerminalFrame.enterBlock (m walk N : ℕ) (q : KeptVisitInput)
    (forward : Bool) (lag : ℕ) : Tour.Sub TerminalFrame :=
  let n := count m walk N q lag
  Tour.atOrExit n (TerminalFrame.mk lag) (if forward then 0 else n - 1)

/-- Start at the first or last group, computing its descriptor bound on demand. -/
def TerminalFrame.firstCandidate (m walk N : ℕ) (q : KeptVisitInput)
    (forward : Bool) : Tour.Sub TerminalFrame :=
  enterBlock m walk N q forward (if forward then 0 else q.producingGroup)

/-- Advance within the current group, or compute the neighboring group's first candidate in
the traversal direction. The caller supplies a candidate in the current enumeration. -/
def TerminalFrame.nextCandidate (m walk N : ℕ) (q : KeptVisitInput)
    (forward : Bool) (f : TerminalFrame) : Tour.Sub TerminalFrame :=
  if forward then
    if f.descriptor + 1 < count m walk N q f.groupLag then
      .ask ⟨f.groupLag, f.descriptor + 1⟩
    else if f.groupLag < q.producingGroup then
      enterBlock m walk N q true (f.groupLag + 1)
    else .exit
  else if 0 < f.descriptor then .ask ⟨f.groupLag, f.descriptor - 1⟩
  else if 0 < f.groupLag then enterBlock m walk N q false (f.groupLag - 1)
  else .exit

private theorem TerminalFrame.go_enterBlock (m walk N : ℕ) (q : KeptVisitInput)
    (forward : Bool) (lag : ℕ) :
    Tour.go (if forward then block m walk N q lag else (block m walk N q lag).reverse) =
      enterBlock m walk N q forward lag := by
  cases forward
  · exact Tour.go_reverse_map_range _ _
  · exact Tour.go_map_range _ _

private theorem TerminalFrame.block_ne_nil (m walk N : ℕ) (q : KeptVisitInput)
    (lag : ℕ) (hN : 0 < N) : block m walk N q lag ≠ [] := by
  simpa [block, Nat.ne_of_gt] using (count_pos m walk N q lag hN).ne'

private theorem go_nonempty_prefix {ι : Type} {u v : List ι} (h : u ≠ []) :
    Tour.go (u ++ v) = Tour.go u := by
  cases u with
  | nil => exact (h rfl).elim
  | cons => rfl

/-- The compact entry agrees with the head of the ordered predecessor specification. -/
theorem TerminalFrame.firstCandidate_spec (m walk N : ℕ) (q : KeptVisitInput)
    (forward : Bool) (hN : 0 < N) :
    Tour.go (if forward then candidates m walk N q else (candidates m walk N q).reverse) =
      firstCandidate m walk N q forward := by
  cases forward
  · simp only [candidates, List.range_succ, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.reverse_append, firstCandidate,
      Bool.false_eq_true, ↓reduceIte]
    rw [go_nonempty_prefix (by simpa using block_ne_nil m walk N q q.producingGroup hN)]
    exact go_enterBlock m walk N q false q.producingGroup
  · simp only [candidates, List.range_succ_eq_map, List.flatMap_cons, firstCandidate,
      ↓reduceIte]
    rw [go_nonempty_prefix (block_ne_nil m walk N q 0 hN)]
    exact go_enterBlock m walk N q true 0

private theorem go_after_block {ι : Type} [DecidableEq ι] {f : ι} {u b v : List ι}
    (hu : f ∉ u) (hb : f ∈ b) :
    Tour.go (Tour.after f (u ++ b ++ v)) =
      match Tour.go (Tour.after f b) with
      | .exit => Tour.go v
      | step => step := by
  induction u with
  | cons a u ih =>
    rw [List.mem_cons, not_or] at hu
    simpa only [List.cons_append, Tour.after, ite_eq_right (Ne.symm hu.1)] using ih hu.2
  | nil =>
    simp only [List.nil_append]
    induction b with
    | nil => simp at hb
    | cons a b ih =>
      by_cases he : a = f
      · simp only [List.cons_append, Tour.after, ite_eq_left he]
        cases b <;> rfl
      · simp only [List.cons_append, Tour.after, ite_eq_right he]
        exact ih ((List.mem_cons.mp hb).resolve_left (Ne.symm he))

private theorem TerminalFrame.mem_blocks {m walk N : ℕ} {q : KeptVisitInput}
    {f : TerminalFrame} {lags : List ℕ}
    (h : f ∈ lags.flatMap (block m walk N q)) : f.groupLag ∈ lags := by
  obtain ⟨lag, hlag, hi⟩ := List.mem_flatMap.mp h
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hi
  exact hlag

private theorem TerminalFrame.go_adjacent (m walk N : ℕ) (q : KeptVisitInput)
    (lag : ℕ) (hN : 0 < N) :
    Tour.go ((List.range' (lag + 1) (q.producingGroup - lag)).flatMap (block m walk N q)) =
      if lag < q.producingGroup then enterBlock m walk N q true (lag + 1) else .exit := by
  cases hd : q.producingGroup - lag with
  | zero =>
    rw [ite_eq_right (by omega)]
    rfl
  | succ n =>
    rw [ite_eq_left (by omega), List.range'_succ, List.flatMap_cons,
      go_nonempty_prefix (block_ne_nil m walk N q (lag + 1) hN)]
    exact go_enterBlock m walk N q true (lag + 1)

private theorem TerminalFrame.go_previous (m walk N : ℕ) (q : KeptVisitInput)
    (lag : ℕ) (hN : 0 < N) :
    Tour.go (((List.range lag).flatMap (block m walk N q)).reverse) =
      if 0 < lag then enterBlock m walk N q false (lag - 1) else .exit := by
  cases lag with
  | zero => rfl
  | succ n =>
    simp only [Nat.succ_pos', ↓reduceIte, Nat.add_sub_cancel, List.range_succ, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.reverse_append]
    rw [go_nonempty_prefix (by simpa using block_ne_nil m walk N q n hN)]
    exact go_enterBlock m walk N q false n

/-- Each compact advance agrees with the remainder of the chosen traversal order. -/
theorem TerminalFrame.nextCandidate_spec (m walk N : ℕ) (q : KeptVisitInput)
    (forward : Bool) (f : TerminalFrame) (hN : 0 < N) (hf : f ∈ candidates m walk N q) :
    Tour.go (Tour.after f
      (if forward then candidates m walk N q else (candidates m walk N q).reverse)) =
      nextCandidate m walk N q forward f := by
  cases f with
  | mk lag i =>
    obtain ⟨hl, hi⟩ := mem_candidates.mp hf
    change lag ≤ q.producingGroup at hl
    change i < count m walk N q lag at hi
    let before := (List.range lag).flatMap (block m walk N q)
    let rest := (List.range' (lag + 1) (q.producingGroup - lag)).flatMap (block m walk N q)
    let middle := block m walk N q lag
    have hc : candidates m walk N q = before ++ middle ++ rest := by
      have hlen : q.producingGroup + 1 = lag + 1 + (q.producingGroup - lag) := by omega
      simp only [candidates, hlen, List.range_add, ← List.range'_eq_map_range,
        List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        before, middle, rest]
    have hb : (⟨lag, i⟩ : TerminalFrame) ∈ middle :=
      List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
    have hpre : (⟨lag, i⟩ : TerminalFrame) ∉ before := fun h =>
      (Nat.lt_irrefl lag) (List.mem_range.mp (mem_blocks h))
    have hrest : (⟨lag, i⟩ : TerminalFrame) ∉ rest.reverse := by
      intro h
      obtain ⟨j, _, hj⟩ := List.mem_range'.mp (mem_blocks (List.mem_reverse.mp h))
      change lag = lag + 1 + 1 * j at hj
      omega
    have hstep := Tour.go_after_map_range (TerminalFrame.mk lag)
      (fun a _ b _ he => congrArg TerminalFrame.descriptor he) hi forward
    cases forward
    · simp only [Bool.false_eq_true, ↓reduceIte, hc, List.reverse_append, ← List.append_assoc,
        nextCandidate]
      rw [go_after_block hrest (List.mem_reverse.mpr hb)]
      rw [show Tour.go (Tour.after ⟨lag, i⟩ middle.reverse) = _ from hstep,
        show Tour.go before.reverse = _ from go_previous m walk N q lag hN]
      by_cases h : 0 < i <;> simp [h]
    · simp only [↓reduceIte, hc, nextCandidate]
      rw [go_after_block hpre hb]
      rw [show Tour.go (Tour.after ⟨lag, i⟩ middle) = _ from hstep,
        show Tour.go rest = _ from go_adjacent m walk N q lag hN]
      by_cases h : i + 1 < count m walk N q lag <;> simp [Tour.atOrExit, h]

private def TerminalFrame.ownerRow (f : TerminalFrame) (r : Row m) : Row m :=
  { r with query := ⟨r.query.budget, r.query.producingGroup - f.groupLag, f.descriptor⟩ }

private def TerminalFrame.owner (p : EstimatorParams) (N : ℕ) (f : TerminalFrame)
    (c : Context m) : Option (Context m) := do
  let r ← c.row
  if f.groupLag ≤ r.query.producingGroup ∧ f.descriptor < descCount m p.walk N (f.slack r.query)
    then some { c with row := some (f.ownerRow r) }
    else none

/-- Replay the row and terminal map represented by the record without reading the cursor.
An out-of-range record or an exact descriptor has no recursive terminal child. -/
def TerminalFrame.read (p : EstimatorParams) (rounds N : ℕ) (f : TerminalFrame)
    (c : Context m) : Option (Desc.TerminalReadCall m) := do
  let owner ← f.owner p N c
  let κ ← DescriptorTerminal.kindAt m f.descriptor
  owner.terminalRead p rounds N (κ.terminalRequest (K := 0))

/-- Pop one terminal record by applying its reconstructed endpoint map. -/
def TerminalFrame.pop (p : EstimatorParams) (rounds N : ℕ) (f : TerminalFrame)
    (c : Context m) (x : ℕ) : Option ℕ :=
  (f.read p rounds N c).bind fun r => (r.endpoint.resolve x).filter (· < r.endpoint.modulus)

/-- Test a guessed predecessor record and recover the cursor before that record was popped. -/
def TerminalFrame.unpop (p : EstimatorParams) (rounds N : ℕ) (f : TerminalFrame)
    (c : Context m) (y : ℕ) : Option ℕ :=
  (f.read p rounds N c).bind fun r => r.endpoint.unresolve y

/-- With the same compact record, a completion edge and its indexed predecessor agree. -/
theorem TerminalFrame.pop_eq_some_iff_unpop (p : EstimatorParams) (rounds N : ℕ)
    (f : TerminalFrame) (c : Context m) {x y : ℕ} :
    f.pop p rounds N c x = some y ↔ f.unpop p rounds N c y = some x := by
  unfold pop unpop
  cases h : f.read p rounds N c with
  | none => simp only [Option.bind_none, reduceCtorEq]
  | some r =>
    simp only [Option.bind_some, Option.filter_eq_some_iff, decide_eq_true_eq]
    exact r.endpoint.resolve_eq_some_iff_unresolve

private theorem TerminalFrame.read_spec (p : EstimatorParams) (rounds N : ℕ)
    {f : TerminalFrame} {c : Context m} {r : Row m} {t : Desc.TerminalReadCall m}
    (hr : c.row = some r) (ht : f.read p rounds N c = some t) :
    f.groupLag ≤ r.query.producingGroup ∧
      f.descriptor < descCount m p.walk N (f.slack r.query) ∧
      t.row.clock + f.slack r.query ≤ r.query.budget := by
  simp only [read, owner, hr, bind, Option.bind_some] at ht
  split at ht
  · rename_i h
    cases hk : DescriptorTerminal.kindAt m f.descriptor with
    | none => simp [hk] at ht
    | some κ =>
      simp only [hk, Option.bind_some] at ht
      let owner := f.ownerRow r
      exact ⟨h.1, h.2, Context.terminalRead_drop p rounds N { c with row := some owner }
        (κ.terminalRequest (K := 0)) (r := owner) rfl ht⟩
  · simp at ht

namespace TerminalFrame

open NormalizedMoments

/-- A raw candidate query at a group relative to the final list. -/
structure OrdinalRequest where
  /-- Distance back from the final producing group. -/
  lag : ℕ
  /-- Raw index before retention in that group. -/
  candidate : ℕ

/-- Frame the binary lag before the binary candidate index. -/
enc_structure encOrdinalRequest : OrdinalRequest where
  lag : encNat, candidate : encNat

/-- Replay the group and raw candidate for the single-group ordinal scan. -/
def OrdinalRequest.replay (r : OrdinalRequest) (q : KeptVisitInput) : KeptVisitInput :=
  ⟨q.budget, q.producingGroup - r.lag, r.candidate⟩

/-- Frame the parameters of the final group before the producing descriptor address. -/
abbrev encOrdinalInput := encPair encKeptVisitInput encTerminalFrame

private abbrev encOrdinalRound := encRound encOrdinalInput (encOption encNat) encNat

private def ordinalSeed (m walk K N : ℕ) (a : KeptVisitInput × TerminalFrame) : Option ℕ :=
  if a.2.descriptor < descCount m walk N (a.2.slack a.1) then
    some (CandidateRow.oldLen (compatibleCapacity K (groups a.1.budget))
      (a.1.producingGroup - a.2.groupLag) + a.2.descriptor)
  else none

private theorem ordinalSeed_space (m walk K N : ℕ) :
    ComputableInSpace (ordinalSeed m walk K N) encOrdinalInput (encOption encNat)
      fun a => (encOrdinalInput a).length := by
  let hq := fst encKeptVisitInput encTerminalFrame
  let hf := snd encKeptVisitInput encTerminalFrame
  let hclock := encKeptVisitInput_budget_budget hq
  let hj := budget_natSub (encKeptVisitInput_producingGroup_budget hq)
    (encTerminalFrame_groupLag_budget hf)
  let hg := budget_groupCount (budget_unaryToNat hclock)
  have hlen := hclock.length_le
  simp only [encUnary_apply, List.length_replicate] at hlen
  have hd : (fun a : KeptVisitInput × TerminalFrame => a.2.slack a.1) ≼
      fun a => (encOrdinalInput a).length :=
    (BigOLe.of_le fun a : KeptVisitInput × TerminalFrame =>
      dyadicSlack_groups_le a.1.budget (a.1.producingGroup - a.2.groupLag)).trans
        (hlen.add (.const 1 _))
  have hs := budget_groupSlack (budget_unaryToNat hclock) hj
  have hold := budget_descriptorOldLen K hg hj hd
  have hi := encTerminalFrame_descriptor_budget hf
  exact budget_iteProp (budget_natLt hi (budget_descCount m walk N hs hd))
    (budget_optionSome (budget_natAdd hold hi)) (budget_const none)

-- The previous list's accepted ordinal can serve as a raw index only if it fits that list.
private def ordinalCarry (K : ℕ) (q : KeptVisitInput) (lag : ℕ) (r : Option ℕ) : Option ℕ :=
  if lag = 0 ∨ r.getD 0 < CandidateRow.oldLen (compatibleCapacity K (groups q.budget))
      (q.producingGroup - (lag - 1))
    then r
    else none

private theorem ordinalCarry_space (K : ℕ) {α : Type} {e : α ↪ List Bool} {B : α → ℕ}
    {q : α → KeptVisitInput} {lag : α → ℕ} {r : α → Option ℕ}
    (hq : ComputableInSpace q e encKeptVisitInput B)
    (hlag : ComputableInSpace lag e encNat B) (hr : ComputableInSpace r e (encOption encNat) B) :
    ComputableInSpace (fun x => ordinalCarry K (q x) (lag x) (r x)) e (encOption encNat) B := by
  have hclock := encKeptVisitInput_budget_budget hq
  have hj := budget_natSub (encKeptVisitInput_producingGroup_budget hq) (budget_natPred hlag)
  have hg := budget_groupCount (budget_unaryToNat hclock)
  have hlen := hclock.length_le
  simp only [encUnary_apply, List.length_replicate] at hlen
  have hd : (fun x => dyadicSlack (groups (q x).budget) ((q x).producingGroup - (lag x - 1))) ≼ B :=
    (BigOLe.of_le fun x => dyadicSlack_groups_le (q x).budget _).trans (hlen.add (.const 1 _))
  have hbound := budget_descriptorOldLen K hg hj hd
  exact budget_iteProp (budget_decideOr (budget_natEq hlag (budget_const 0))
    (budget_natLt (budget_optionGetD 0 hr) hbound)) hr (budget_const none)

private def ordinalRound (K : ℕ) :
    Proc encOrdinalRound (encOption encOrdinalRequest) (encOption encNat) (encOption encNat) :=
  let hr := snd encOrdinalInput (encPair (encOption encNat) encNat)
  let p := Proc.ask
    (fun (_, r, lag) => some (OrdinalRequest.mk lag (r.getD 0)))
    (fun ((a, _, lag), r) => ordinalCarry K a.1 lag r)
    (budget_optionSome (encOrdinalRequest_mk_budget hr.snd' (budget_optionGetD 0 hr.fst')))
    (by
      let h := fst encOrdinalRound (encOption encNat)
      exact ordinalCarry_space K h.fst'.fst' h.snd'.snd' (snd _ _))
  p.guard none (budget_optionIsSome hr.fst')

private def OrdinalInv (m walk K N : ℕ) (a : KeptVisitInput × TerminalFrame)
    (i : ℕ) (r : Option ℕ) : Prop :=
  ∀ c, r = some c → 0 < i →
    c < descriptorCandidateCount m walk K N (groups a.1.budget)
      (a.1.producingGroup - (i - 1))

private theorem ordinalSeed_inv (m walk K N : ℕ) (a : KeptVisitInput × TerminalFrame) :
    OrdinalInv m walk K N a (a.2.groupLag + 1) (ordinalSeed m walk K N a) := by
  intro c hc _
  unfold ordinalSeed at hc
  split at hc
  · rcases Option.some.inj hc with rfl
    simp only [Nat.add_sub_cancel, descriptorCandidateCount]
    exact Nat.add_lt_add_left ‹_› _
  · cases hc

private theorem ordinalRound_inv (m walk K N : ℕ) (a : KeptVisitInput × TerminalFrame)
    (i : ℕ) (r r' : Option ℕ) (h : (ordinalRound K).Res (a, r, i) r') :
    OrdinalInv m walk K N a i r' := by
  intro c hc hi
  change (if r.isSome then ∃ b, r' = ordinalCarry K a.1 i b else r' = none) at h
  split at h
  · obtain ⟨b, hb⟩ := h
    rw [hb, ordinalCarry] at hc
    split at hc
    · obtain rfl := hc
      simp only [Option.getD_some] at *
      rw [descriptorCandidateCount]
      exact lt_of_lt_of_le ((‹_ ∨ _›).resolve_left hi.ne') (Nat.le_add_right _ _)
    · cases hc
  · rw [h] at hc
    cases hc

private def ordinalLoop (m walk K N : ℕ) :
    Proc encOrdinalInput (encOption encOrdinalRequest) (encOption encNat) (encOption encNat) :=
  (ordinalRound K).forDown none (ordinalSeed m walk K N) (fun a => a.2.groupLag + 1)
    (ordinalSeed_space m walk K N)
    (budget_natSucc (encTerminalFrame_groupLag_budget (snd encKeptVisitInput encTerminalFrame)))
    (OrdinalInv m walk K N) (ordinalSeed_inv m walk K N)
    (fun a r i r' _ _ h => ordinalRound_inv m walk K N a i r r' h)

private def ordinalAddressValid (a : KeptVisitInput × TerminalFrame) : Bool :=
  decide (a.2.groupLag ≤ a.1.producingGroup ∧ a.1.producingGroup < groups a.1.budget)

private theorem ordinalAddressValid_space :
    ComputableInSpace ordinalAddressValid encOrdinalInput encBool
      fun a => (encOrdinalInput a).length :=
  let hq := fst encKeptVisitInput encTerminalFrame
  let hj := encKeptVisitInput_producingGroup_budget hq
  let hf := snd encKeptVisitInput encTerminalFrame
  budget_decideAnd (budget_natLe (encTerminalFrame_groupLag_budget hf) hj)
    (budget_natLt hj (budget_groupCount (budget_unaryToNat (encKeptVisitInput_budget_budget hq))))

/-- Recover a descriptor's retained ordinal by replaying the producing groups, oldest first.
A missing ordinal propagates through the rest of the scan. -/
def ordinalProc (m walk K N : ℕ) :
    Proc encOrdinalInput (encOption encOrdinalRequest) (encOption encNat) (encOption encNat) :=
  (ordinalLoop m walk K N).guard none ordinalAddressValid_space

private def ordinalLookup (m walk K N : ℕ) (q : KeptVisitInput) (keep : ℕ → ℕ → Bool)
    (r : OrdinalRequest) : Option ℕ :=
  if r.candidate < descriptorCandidateCount m walk K N (groups q.budget)
      (q.producingGroup - r.lag) then
    Proc.trueOrdinal (keep (q.producingGroup - r.lag)) r.candidate
  else none

private def ordinalStep (m walk K N : ℕ) (q : KeptVisitInput) (keep : ℕ → ℕ → Bool)
    (r : Option ℕ) (lag : ℕ) : Option ℕ :=
  ordinalCarry K q lag (r.bind fun c => ordinalLookup m walk K N q keep ⟨lag, c⟩)

private theorem ordinalStep_carry (m walk K N : ℕ) (q : KeptVisitInput) (keep : ℕ → ℕ → Bool)
    (lag : ℕ) (r : Option ℕ) :
    ordinalStep m walk K N q keep (ordinalCarry K q (lag + 1) r) lag =
      ordinalCarry K q lag (r.bind fun c =>
        if c < CandidateRow.oldLen (compatibleCapacity K (groups q.budget))
            (q.producingGroup - lag)
        then Proc.trueOrdinal (keep (q.producingGroup - lag)) c
        else none) := by
  cases r with
  | none => simp [ordinalCarry, ordinalStep]
  | some c =>
    let bound := CandidateRow.oldLen (compatibleCapacity K (groups q.budget))
      (q.producingGroup - lag)
    by_cases hc : c < bound
    · have hlt : c < descriptorCandidateCount m walk K N (groups q.budget)
          (q.producingGroup - lag) := by
        rw [descriptorCandidateCount]
        exact hc.trans_le (Nat.le_add_right _ _)
      have hcarry : ordinalCarry K q (lag + 1) (some c) = some c := by
        rw [ordinalCarry, Option.getD_some, Nat.add_sub_cancel, ite_eq_left (Or.inr hc)]
      simp only [ordinalStep, hcarry, Option.bind_some, ordinalLookup, ite_eq_left hlt]
      change _ = ordinalCarry K q lag (if c < bound then _ else _)
      rw [ite_eq_left hc]
    · have hcarry : ordinalCarry K q (lag + 1) (some c) = none := by
        simpa [ordinalCarry, bound] using hc
      rw [hcarry]
      change ordinalCarry K q lag none = ordinalCarry K q lag (if c < bound then _ else _)
      rw [ite_eq_right hc]

private theorem fold_ordinalStep (m walk K N : ℕ) (q : KeptVisitInput) (keep : ℕ → ℕ → Bool)
    (d lag i : ℕ) (h : lag + d ≤ q.producingGroup) :
    (List.range' lag (d + 1)).reverse.foldl (ordinalStep m walk K N q keep)
      (ordinalSeed m walk K N (q, ⟨lag + d, i⟩)) =
      ordinalCarry K q lag (keptOrdinal m walk K N q.budget keep
        (q.producingGroup - lag) ⟨d, i⟩) := by
  induction d generalizing lag with
  | zero =>
    simp only [Nat.add_zero, List.range'_succ, List.range'_zero, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.foldl_cons, List.foldl_nil, ordinalSeed,
      keptOrdinal, slack, ordinalStep]
    by_cases hd : i < descCount m walk N (dyadicSlack (groups q.budget) (q.producingGroup - lag))
    · have hr : CandidateRow.oldLen (compatibleCapacity K (groups q.budget))
          (q.producingGroup - lag) + i < descriptorCandidateCount m walk K N (groups q.budget)
            (q.producingGroup - lag) := Nat.add_lt_add_left hd _
      simp [hd, ordinalLookup, hr]
    · simp [hd]
  | succ d ih =>
    rw [List.range'_succ, List.reverse_cons, List.foldl_append]
    rw [show lag + (d + 1) = lag + 1 + d by omega,
      show lag + 1 * 1 = lag + 1 by omega, ih (lag + 1) (by omega)]
    simp only [List.foldl_cons, List.foldl_nil, ordinalStep_carry]
    have hj : q.producingGroup - lag = q.producingGroup - (lag + 1) + 1 := by omega
    rw [hj, keptOrdinal]

/-- When single-group replies restore the cursor, the scan returns the same ordinal as
the mathematical address inverse, with the original cursor. Invalid group addresses reject. -/
theorem run_ordinalProc (m walk K N : ℕ) (q : KeptVisitInput) (f : TerminalFrame)
    {S : Type} (oracle : Option OrdinalRequest → S → Option ℕ × S) (s : S)
    (keep : ℕ → ℕ → Bool) (hn : (oracle none s).2 = s)
    (hread : ∀ lag ≤ f.groupLag, ∀ c,
      oracle (some ⟨lag, c⟩) s =
        (if c < descriptorCandidateCount m walk K N (groups q.budget) (q.producingGroup - lag)
          then Proc.trueOrdinal (keep (q.producingGroup - lag)) c else none, s)) :
    ((ordinalProc m walk K N).script (q, f)).run oracle s =
      (if f.groupLag ≤ q.producingGroup ∧ q.producingGroup < groups q.budget then
        keptOrdinal m walk K N q.budget keep q.producingGroup f else none, s) := by
  rw [ordinalProc, Proc.run_guard]
  simp only [ordinalAddressValid, decide_eq_true_eq]
  split
  · have hel : f.groupLag ≤ q.producingGroup := ‹_ ∧ _›.1
    rw [ordinalLoop, Proc.run_forDown (g := ordinalStep m walk K N q keep) hn (q, f)]
    · rw [List.range_eq_range', ← Nat.zero_add f.groupLag]
      have hfold := fold_ordinalStep m walk K N q keep f.groupLag 0 f.descriptor (by omega)
      cases f
      simp only [Nat.zero_add, Nat.sub_zero, ordinalCarry, true_or, ↓reduceIte] at hfold ⊢
      rw [hfold]
    · intro r i hi
      change i < f.groupLag + 1 at hi
      rw [ordinalRound, Proc.run_guard]
      cases r with
      | none => simp [ordinalStep, ordinalCarry]
      | some c =>
        simp only [Option.isSome_some, ↓reduceIte]
        rw [Proc.run_ask, hread i (by omega)]
        rfl
  · rfl

/-- Replay an ordinal scan's request in the selected producing group, then count
that group's retained raw candidates. The no-op does not enter a group. -/
def ordinalRetentionReply {S : Type} (m walk K N : ℕ) (q : KeptVisitInput)
    (read : OrdinalRequest → Option ℕ → S → Bool × S)
    (req : Option OrdinalRequest) (s : S) : Option ℕ × S :=
  req.elim (none, s) fun r =>
    ((descriptorKeptOrdinalProc m walk K N).script (r.replay q)).run (read r) s

/-- The scan through producing groups and each group's inverse scan compose into a
restoring computation of the retained ordinal. -/
theorem run_ordinalProc_with_retention {S : Type} (m walk K N : ℕ) (q : KeptVisitInput)
    (f : TerminalFrame) (s : S) (keep : ℕ → ℕ → Bool)
    (read : OrdinalRequest → Option ℕ → S → Bool × S)
    (hn : ∀ r, (read r none s).2 = s)
    (hkeep : ∀ r i, i < descriptorCandidateCount m walk K N (groups q.budget)
      (q.producingGroup - r.lag) →
      read r (some i) s = (keep (q.producingGroup - r.lag) i, s)) :
    ((ordinalProc m walk K N).script (q, f)).run
      (ordinalRetentionReply m walk K N q read) s =
      (if f.groupLag ≤ q.producingGroup ∧ q.producingGroup < groups q.budget then
        keptOrdinal m walk K N q.budget keep q.producingGroup f else none, s) := by
  by_cases h : f.groupLag ≤ q.producingGroup ∧ q.producingGroup < groups q.budget
  · refine run_ordinalProc m walk K N q f _ s keep rfl fun lag _ c => ?_
    let r : OrdinalRequest := ⟨lag, c⟩
    change ((descriptorKeptOrdinalProc m walk K N).script (r.replay q)).run (read r) s = _
    rw [run_descriptorKeptOrdinalProc m walk K N (r.replay q) (read r) s
      (keep (q.producingGroup - lag)) (hn r) (hkeep r)]
    have hg : q.producingGroup - lag < groups q.budget := (Nat.sub_le ..).trans_lt h.2
    simp only [KeptVisitInput.validCandidate_iff, OrdinalRequest.replay, r, hg, true_and]
  · rw [ordinalProc, Proc.run_guard]
    simp [ordinalAddressValid, h]

private theorem lag_le_groupSlack {q : KeptVisitInput} {lag : ℕ}
    (h : lag ≤ q.producingGroup) (hq : q.producingGroup < groups q.budget) :
    lag ≤ dyadicSlack (groups q.budget) (q.producingGroup - lag) := by
  have hexp : lag ≤ groups q.budget - (q.producingGroup - lag + 1) := by omega
  exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) hexp)

/-- Compute a local inverse-scan input from the inherited row and compact request. -/
theorem ordinalReplay_space {α : Type} {e : α ↪ List Bool} {B : α → ℕ}
    {q : α → KeptVisitInput} {r : α → OrdinalRequest}
    (hq : ComputableInSpace q e encKeptVisitInput B)
    (hr : ComputableInSpace r e encOrdinalRequest B) :
    ComputableInSpace (fun x => (r x).replay (q x)) e encKeptVisitInput B :=
  encKeptVisitInput_mk_budget (encKeptVisitInput_budget_budget hq)
    (budget_natSub (encKeptVisitInput_producingGroup_budget hq) (encOrdinalRequest_lag_budget hr))
    (encOrdinalRequest_candidate_budget hr)

/-- Install the single-group inverse query in the inherited row. A guessed lag
outside the row's producing groups leaves no active row. -/
def OrdinalRequest.groupContext (req : OrdinalRequest) (owner : Context m) : Context m :=
  { owner with row := owner.row.bind fun row =>
      if req.lag ≤ row.query.producingGroup then some { row with query := req.replay row.query }
      else none }

/-- Replaying an ordinal group retains the row task and environment and selects the
group and candidate specified by the request. -/
theorem OrdinalRequest.groupContext_row {req : OrdinalRequest} {owner : Context m} {row : Row m}
    (hrow : owner.row = some row) (hlag : req.lag ≤ row.query.producingGroup) :
    (req.groupContext owner).row = some { row with query := req.replay row.query } := by
  simp [groupContext, hrow, hlag]

/-- An ordinal-group replay preserves the group invariant. -/
theorem OrdinalRequest.groupContext_validGroup (req : OrdinalRequest) {owner : Context m}
    (h : owner.ValidGroup) : (req.groupContext owner).ValidGroup := by
  intro row hrow
  obtain ⟨parent, hparent, hs⟩ := Option.mem_bind_iff.mp hrow
  split at hs
  · obtain rfl := Option.mem_some_iff.mp hs
    exact (Nat.sub_le ..).trans_lt (h parent hparent)
  · cases hs

/-- An ordinal-group replay preserves the row's canonical environment. -/
theorem OrdinalRequest.groupContext_validEnvironment (req : OrdinalRequest) {owner : Context m}
    (h : owner.ValidEnvironment) : (req.groupContext owner).ValidEnvironment := by
  refine ⟨h.1, ?_⟩
  intro row hrow
  obtain ⟨parent, hparent, hs⟩ := Option.mem_bind_iff.mp hrow
  split at hs
  · obtain rfl := Option.mem_some_iff.mp hs
    exact h.2 parent hparent
  · cases hs

/-- Rebuild the ordinal scan's row registers without reading or saving the cursor. -/
theorem OrdinalRequest.budget_groupContext {α : Type} {e : α ↪ List Bool} {B : α → ℕ}
    {owner : α → Context m} {req : α → OrdinalRequest}
    (ho : ComputableInSpace owner e encContext B)
    (hr : ComputableInSpace req e encOrdinalRequest B) :
    ComputableInSpace (fun x => (req x).groupContext (owner x)) e encContext B := by
  let er := encRow (m := m)
  let eq := encOrdinalRequest
  let row := fst er eq
  let call := snd er eq
  let hq := encRow_query_budget row
  let htest := budget_natLe (encOrdinalRequest_lag_budget call)
    (encKeptVisitInput_producingGroup_budget hq)
  let hnew := encRow_mk_budget (encRow_task_budget row) (encRow_environment_budget row)
    (ordinalReplay_space hq call)
  let hrow := budget_ite htest (budget_optionSome hnew) (budget_const none)
  let hpart := optionElimSnd
    (budget_const (encIn := eq) (encB := encOption er) none)
    (budget_comp_linear hrow (budget_prod (snd eq er) (fst eq er)))
  have rows := budget_comp_linear hpart (budget_prod hr (encContext_row_budget ho))
  have out := encContext_mk_budget (encContext_modulus_budget ho) (encContext_roof_budget ho) rows
  refine out.of_enc_eq ?_
  intro x
  cases h : (owner x).row <;> simp [groupContext, h]

/-- A saved ordinal scan fits its current group's slack. Its nonempty request replays
to a valid input for the restoring inverse index scan. -/
theorem ordinalProc_saves (m walk K N : ℕ) :
    ∃ C : ℕ, ∀ {q : KeptVisitInput} {f : TerminalFrame} {z : (ordinalProc m walk K N).Z}
      {r : Option OrdinalRequest}, (ordinalProc m walk K N).Saves (q, f) z r →
      ∃ lag ≤ f.groupLag,
        (r = none ∨ ∃ c, r = some ⟨lag, c⟩ ∧
          ((⟨lag, c⟩ : OrdinalRequest).replay q).validCandidate m walk K N = true) ∧
        ((ordinalProc m walk K N).enc z).length + (encOption encOrdinalRequest r).length + 1 ≤
          C * dyadicSlack (groups q.budget) (q.producingGroup - lag) := by
  obtain ⟨C, hC⟩ := length_encNat_le_of_le_descriptorCandidateCount m walk K N
  refine ⟨5 * C + 16, fun {q f z r} h => ?_⟩
  change (if ordinalAddressValid (q, f)
    then (ordinalLoop m walk K N).Saves (q, f) z r else False) at h
  split at h
  next hreplay =>
    obtain ⟨hf, hg⟩ : f.groupLag ≤ q.producingGroup ∧ q.producingGroup < groups q.budget :=
      of_decide_eq_true hreplay
    obtain ⟨acc, lag, hlag, hinv, hs⟩ := Proc.saves_forDown_cases h
    change lag < f.groupLag + 1 at hlag
    let d := dyadicSlack (groups q.budget) (q.producingGroup - lag)
    have hgroup : q.producingGroup - lag < groups q.budget :=
      (Nat.sub_le _ _).trans_lt hg
    have hl : (encNat lag).length ≤ d :=
      (length_encNat_le_self _).trans
        (lag_le_groupSlack (show lag ≤ q.producingGroup by omega) hg)
    have hc (c : ℕ) (he : acc = some c) :
        c < descriptorCandidateCount m walk K N (groups q.budget) (q.producingGroup - lag) := by
      have hh := hinv c he (Nat.succ_pos lag)
      simpa only [Nat.add_sub_cancel] using hh
    have hacc : (encOption encNat acc).length ≤ C * d + 1 := by
      cases ha : acc with
      | none => simp
      | some c => exact Nat.succ_le_succ (hC hgroup (hc c ha).le)
    have guard : (r = none ∨ ∃ c, r = some ⟨lag, c⟩ ∧
          ((⟨lag, c⟩ : OrdinalRequest).replay q).validCandidate m walk K N = true) ∧
        (encOption encOrdinalRequest r).length ≤ C * d + 2 * d + 2 ∧
        ((ordinalProc m walk K N).enc z).length ≤ 4 * (encOption encNat acc).length +
          2 * (encNat lag).length + 5 := by
      rcases hs with ⟨rfl, hlen⟩ | ⟨z', hz', hlen⟩
      · change ((ordinalProc m walk K N).enc z).length = _ at hlen
        exact ⟨.inl rfl, by simp, by omega⟩
      · change (if acc.isSome then r = some ⟨lag, acc.getD 0⟩ else False) at hz'
        cases ha : acc with
        | none => simp [ha] at hz'
        | some c =>
          simp only [ha, Option.isSome_some, ↓reduceIte, Option.getD_some] at hz'
          subst r
          change ((ordinalProc m walk K N).enc z).length =
            4 * (encOption encNat acc).length + 2 * (encNat lag).length + 0 + 5 at hlen
          rw [ha] at hlen
          refine ⟨.inr ⟨c, rfl, (KeptVisitInput.validCandidate_iff _ _ _ _ _).mpr
            ⟨hgroup, hc c ha⟩⟩, ?_, by omega⟩
          have hcl : (encNat c).length ≤ C * d := hC hgroup (hc c ha).le
          rw [encOption_some, List.length_cons, encOrdinalRequest_apply,
            encOrdinalRequestFields, length_encPair]
          change 2 * (encNat lag).length + 1 + (encNat c).length + 1 ≤ _
          omega
    obtain ⟨hr, hrequest, hframe⟩ := guard
    have hd : 0 < d := dyadicSlack_pos _ _
    refine ⟨lag, by omega, hr, ?_⟩
    change _ ≤ (5 * C + 16) * d
    rw [Nat.add_mul, Nat.mul_assoc]
    omega
  next => contradiction

end TerminalFrame

/-- A candidate and its stack delimiter fit within its selected group's slack, including
candidates that the inverse test later rejects. -/
theorem TerminalFrame.candidate_charge (m walk N : ℕ) :
    ∃ C : ℕ, ∀ {f : TerminalFrame} {q : KeptVisitInput},
      q.producingGroup < groups q.budget → f ∈ candidates m walk N q →
      (encTerminalFrame f).length + 1 ≤ C * f.slack q := by
  let a := 80 * walk + 2 * N + kindCount m + 2
  refine ⟨2 * a + 4, fun {f q} hg hf => ?_⟩
  obtain ⟨hl, hi⟩ := mem_candidates.mp hf
  let d := f.slack q
  have hd : 0 < d := dyadicSlack_pos _ _
  have hLag : f.groupLag ≤ d := TerminalFrame.lag_le_groupSlack hl hg
  have hDesc : (encNat f.descriptor).length ≤ a * d + a :=
    length_encNat_le_of_lt_two_pow (hi.trans_le (descCount_le m walk N d))
  have hLen := length_encNat_le_self f.groupLag
  have ha : a ≤ a * d := Nat.le_mul_of_pos_right _ hd
  simp only [encTerminalFrame_apply, encTerminalFrameFields, length_encPair,
    Nat.add_mul, Nat.two_mul]
  change (encNat f.groupLag).length + (encNat f.groupLag).length + 1 +
    (encNat f.descriptor).length + 1 ≤ a * d + a * d + 4 * d
  omega


private theorem TerminalFrame.read_modulus (p : EstimatorParams) (rounds N : ℕ)
    {f : TerminalFrame} {c : Context m} {t : Desc.TerminalReadCall m}
    (ht : f.read p rounds N c = some t) : t.endpoint.modulus = c.modulus := by
  cases hr : c.row with
  | none => simp [read, owner, hr] at ht
  | some r =>
    simp only [read, owner, hr, bind, Option.bind_some] at ht
    split at ht
    · cases hk : DescriptorTerminal.kindAt m f.descriptor with
      | none => simp [hk] at ht
      | some κ =>
        simp only [hk, Option.bind_some, Context.terminalRead, ownerRow, Row.slack] at ht
        have hchild := (κ.terminalRequest (K := 0)).terminalChild_eq_some _ _ _ rounds N _ _ _ _ ht
        exact Desc.terminalReadCall_modulus _ _ _ rounds N _ _ _ _ hchild
    · simp at ht

/-- A present terminal record consumes at least its selected group's slack. Its encoding
and a stack delimiter are charged to that slack, including when a predecessor guesses it. -/
theorem TerminalFrame.read_charge (p : EstimatorParams) (rounds N : ℕ) :
    ∃ C : ℕ, ∀ {f : TerminalFrame} {c : Context m} {r : Row m} {t : Desc.TerminalReadCall m},
      c.row = some r → c.ValidGroup → f.read p rounds N c = some t →
      t.row.clock + f.slack r.query ≤ r.query.budget ∧
        (encTerminalFrame f).length + 1 ≤ C * f.slack r.query := by
  obtain ⟨C, hC⟩ := candidate_charge m p.walk N
  refine ⟨C, fun {f c r t} hr hgroup ht => ?_⟩
  obtain ⟨hl, hi, hdrop⟩ := read_spec p rounds N hr ht
  exact ⟨hdrop, hC (hgroup r (Option.mem_def.mpr hr)) (mem_candidates.mpr ⟨hl, hi⟩)⟩


private def TerminalFrame.replayStep (p : EstimatorParams) (rounds N : ℕ) (f : TerminalFrame)
    (parent : Option (Context m)) : Option (Context m) := do
  let c ← parent
  let call ← f.read p rounds N c
  some { c with row := some (Row.ofCall call.row) }

/-- Replay a chain of terminal records from the outermost to the innermost. The chain is
stored with its first completion at the head. -/
def TerminalFrame.replay (p : EstimatorParams) (rounds N : ℕ) (root : Context m)
    (frames : List TerminalFrame) : Option (Context m) :=
  frames.foldr (replayStep p rounds N) (some root)

private theorem TerminalFrame.replay_modulus (p : EstimatorParams) (rounds N : ℕ)
    (root : Context m) {frames : List TerminalFrame} {target : Context m}
    (h : replay p rounds N root frames = some target) : target.modulus = root.modulus := by
  induction frames generalizing target with
  | nil => cases h; rfl
  | cons f older ih =>
    change replayStep p rounds N f (replay p rounds N root older) = _ at h
    obtain ⟨parent, hp, hn⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨call, ht, he⟩ := Option.bind_eq_some_iff.mp hn
    cases he
    exact ih (target := parent) hp

/-- The active stack reconstructs a context from the supplied root. -/
def TerminalFrame.Replays (p : EstimatorParams) (rounds N : ℕ) (root : Context m)
    (frames : List TerminalFrame) : Prop :=
  ∃ c, replay p rounds N root frames = some c

private theorem TerminalFrame.replay_cons_of_read (p : EstimatorParams) (rounds N : ℕ)
    (root : Context m) {frames : List TerminalFrame} {f : TerminalFrame} {parent : Context m}
    {call : Desc.TerminalReadCall m} (hp : replay p rounds N root frames = some parent)
    (ht : f.read p rounds N parent = some call) :
    replay p rounds N root (f :: frames) =
      some { parent with row := some (Row.ofCall call.row) } := by
  change replayStep p rounds N f (replay p rounds N root frames) = _
  simp only [replayStep, hp, ht, bind, Option.bind_some]

/-- Pop the innermost map, reconstructing its owner from the older records. -/
def TerminalFrame.popStack (p : EstimatorParams) (rounds N : ℕ) (root : Context m) :
    List TerminalFrame → ℕ → Option (ℕ × List TerminalFrame)
  | [], _ => none
  | f :: older, x => do
    let parent ← replay p rounds N root older
    let y ← f.pop p rounds N parent x
    some (y, older)

private noncomputable def TerminalFrame.sourceOwner (p : EstimatorParams) (rounds N : ℕ)
    (f : TerminalFrame) (parent : Context m) : Option (Context m × Row m) := do
  let _ ← f.read p rounds N parent
  let owner ← f.owner p N parent
  let row ← owner.row
  some (owner, row)

/-- Enter the terminal child of a checked record. The original owner is reconstructed before
the source guard, so the guard uses the descriptor's group, task and environment. -/
noncomputable def TerminalFrame.sourceEntry (p : EstimatorParams) (rounds N : ℕ)
    (f : TerminalFrame) (parent : Context m)
    (left : RowCallData m → ℕ → Option (Fin K × ℕ)) (x : ℕ) :
    Option (Option (Fin K) × ℕ) := do
  let (owner, r) ← f.sourceOwner p rounds N parent
  (Desc.ofNat m N r.slack r.query.ordinal).sourceEntry {p with roof := owner.roof}
    r.task rounds N r.query.budget r.slack owner.modulus r.environment left x

/-- Recover the source of the same record. A product needs the incoming index of its
left move. A direct or copy record has no such index. -/
noncomputable def TerminalFrame.sourceReturn (p : EstimatorParams) (rounds N : ℕ)
    (f : TerminalFrame) (parent : Context m)
    (back : RowCallData m → Fin K → ℕ → Option ℕ) (incoming : Option (Fin K)) (y : ℕ) :
    Option ℕ := do
  let (owner, r) ← f.sourceOwner p rounds N parent
  (Desc.ofNat m N r.slack r.query.ordinal).sourceReturn {p with roof := owner.roof}
    r.task rounds N r.query.budget r.slack owner.modulus r.environment back incoming y

/-- The two source directions use the same replay context and are inverse at the
returned index. -/
theorem TerminalFrame.sourceEntry_eq_some_iff (p : EstimatorParams) (rounds N : ℕ)
    (f : TerminalFrame) (parent : Context m)
    (left : RowCallData m → ℕ → Option (Fin K × ℕ))
    (back : RowCallData m → Fin K → ℕ → Option ℕ)
    (inverse : ∀ row x y i, left row x = some (i, y) ↔ back row i y = some x)
    {x y : ℕ} {incoming : Option (Fin K)} :
    f.sourceEntry p rounds N parent left x = some (incoming, y) ↔
      f.sourceReturn p rounds N parent back incoming y = some x := by
  cases h : f.sourceOwner p rounds N parent with
  | none => simp [sourceEntry, sourceReturn, h]
  | some d =>
    obtain ⟨owner, r⟩ := d
    simp only [sourceEntry, sourceReturn, h, bind, Option.bind_some]
    exact Desc.sourceEntry_eq_some_iff _ _ _ rounds N _ _ _ _ left back inverse

/-- An enclosing terminal record and the incoming index of its left move, when it has one. -/
structure SourceRecord (K : ℕ) where
  /-- Numbered descriptor and producing group. -/
  terminal : TerminalFrame
  /-- Incoming midpoint index for a product. Absent for direct and copy descriptors. -/
  incoming : Option (Fin K)

/-- Frame the terminal record before the optional finite midpoint index. -/
enc_structure encSourceRecord : SourceRecord K where
  terminal : encTerminalFrame, incoming : (encOption (encFinite (Fin K)))

/-- The extra midpoint index has bounded size, so the complete source record is charged
to the same clock decrease as the selected terminal record. -/
theorem SourceRecord.charge (m walk N K : ℕ) :
    ∃ C : ℕ, ∀ {r : SourceRecord K} {q : KeptVisitInput},
      q.producingGroup < groups q.budget → r.terminal ∈ TerminalFrame.candidates m walk N q →
      (encSourceRecord r).length + 1 ≤ C * r.terminal.slack q := by
  obtain ⟨C, hC⟩ := TerminalFrame.candidate_charge m walk N
  refine ⟨2 * C + K + 1, fun {r q} hg hr => ?_⟩
  have hframe := hC hg hr
  have hin : (encOption (encFinite (Fin K)) r.incoming).length ≤ K + 1 := by
    rcases hi : r.incoming with _ | i
    · simp
    · have hbits := length_encFinite_lt i
      rw [Nat.card_fin] at hbits
      exact Nat.succ_le_succ hbits.le
  let d := r.terminal.slack q
  change (encTerminalFrame r.terminal).length + 1 ≤ C * d at hframe
  have hd : 0 < d := dyadicSlack_pos _ _
  have htags : K + 1 ≤ (K + 1) * d := Nat.le_mul_of_pos_right _ hd
  rw [encSourceRecord_apply, encSourceRecordFields, length_encPair]
  change 2 * (encTerminalFrame r.terminal).length + 1 +
      (encOption (encFinite (Fin K)) r.incoming).length + 1 ≤ (2 * C + K + 1) * d
  rw [show 2 * C + K + 1 = 2 * C + (K + 1) by omega, Nat.add_mul, Nat.mul_assoc]
  omega

/-- Follow a checked sequence of source entries from the outermost row to the exact leaf.
Each product record must carry the index returned by its left move. -/
noncomputable def enterSourceStack (p : EstimatorParams) (rounds N : ℕ) (root : Context m)
    (left : RowCallData m → ℕ → Option (Fin K × ℕ)) :
    List (SourceRecord K) → ℕ → Option ℕ
  | [], x => some x
  | record :: older, x => do
    let parent ← TerminalFrame.replay p rounds N root (older.map SourceRecord.terminal)
    let u ← enterSourceStack p rounds N root left older x
    let move ← record.terminal.sourceEntry p rounds N parent left u
    if move.1 = record.incoming then some move.2 else none

/-- Return from the exact source to the outermost row, consuming the stored inverse
indices from the innermost move out. -/
noncomputable def recoverSourceStack (p : EstimatorParams) (rounds N : ℕ) (root : Context m)
    (back : RowCallData m → Fin K → ℕ → Option ℕ) :
    List (SourceRecord K) → ℕ → Option ℕ
  | [], x => some x
  | record :: older, y => do
    let parent ← TerminalFrame.replay p rounds N root (older.map SourceRecord.terminal)
    let u ← record.terminal.sourceReturn p rounds N parent back record.incoming y
    recoverSourceStack p rounds N root back older u

/-- Replaying the successful entrance records recovers precisely the outer source whose
forward entries use those same records. The terminal endpoint maps are independent of this
recovery and still apply to the child destination. -/
theorem enterSourceStack_eq_some_iff (p : EstimatorParams) (rounds N : ℕ)
    (root : Context m) (left : RowCallData m → ℕ → Option (Fin K × ℕ))
    (back : RowCallData m → Fin K → ℕ → Option ℕ)
    (inverse : ∀ row x y i, left row x = some (i, y) ↔ back row i y = some x)
    (records : List (SourceRecord K)) {x y : ℕ} :
    enterSourceStack p rounds N root left records x = some y ↔
      recoverSourceStack p rounds N root back records y = some x := by
  induction records generalizing x y with
  | nil => simp [enterSourceStack, recoverSourceStack, eq_comm]
  | cons r older ih =>
    simp only [enterSourceStack, recoverSourceStack, bind, Option.bind_eq_some_iff,
      ite_eq_iff, Option.some.injEq, reduceCtorEq, and_false, or_false]
    constructor
    · rintro ⟨parent, hp, u, hu, ⟨i, z⟩, hlocal, hi, rfl⟩
      change i = r.incoming at hi
      subst i
      exact ⟨parent, hp, u,
        (r.terminal.sourceEntry_eq_some_iff p rounds N parent left back inverse).mp hlocal,
        ih.mp hu⟩
    · rintro ⟨parent, hp, u, hlocal, hu⟩
      exact ⟨parent, hp, u, ih.mpr hu, (r.incoming, y),
        (r.terminal.sourceEntry_eq_some_iff p rounds N parent left back inverse).mpr hlocal,
        rfl, rfl⟩

/-- Run the source check of a direct or copy record at the live cursor. Rejection, including
a product sent to the local path, preserves that cursor. -/
noncomputable def TerminalFrame.directSourceMotion (p : EstimatorParams) (rounds N : ℕ)
    (f : TerminalFrame) (parent : Context m) (forward : Bool) (x : ℕ) : Bool × ℕ :=
  (f.sourceOwner p rounds N parent).elim (false, x) fun (owner, r) =>
    let D := Desc.ofNat m N r.slack r.query.ordinal
    let params := {p with roof := owner.roof}
    if D.kind = .product then (false, x)
    else if forward then
      D.directSourceEntry params r.task rounds N r.query.budget r.slack owner.modulus
        r.environment x
    else
      D.directSourceReturn params r.task rounds N r.query.budget r.slack owner.modulus
        r.environment x

/-- The direct motion realizes forward source entry when there is no paired row reply,
and realizes recovery when no midpoint index is supplied. -/
theorem TerminalFrame.directSourceMotion_spec (p : EstimatorParams) (rounds N : ℕ)
    (f : TerminalFrame) (parent : Context m) (x : ℕ)
    (back : RowCallData m → Fin K → ℕ → Option ℕ) :
    (let move := f.directSourceMotion p rounds N parent true x
     (if move.1 then some (none, move.2) else none) =
       f.sourceEntry p rounds N parent (fun _ _ => none : _ → _ → Option (Fin K × ℕ)) x) ∧
    (let move := f.directSourceMotion p rounds N parent false x
     (if move.1 then some move.2 else none) =
       f.sourceReturn p rounds N parent back none x) := by
  cases h : f.sourceOwner p rounds N parent with
  | none => simp [directSourceMotion, sourceEntry, sourceReturn, h]
  | some d =>
    obtain ⟨owner, r⟩ := d
    by_cases hk : (Desc.ofNat m N r.slack r.query.ordinal).kind = .product <;>
      simp [directSourceMotion, sourceEntry, sourceReturn, Desc.sourceEntry, Desc.sourceReturn,
        h, hk]

/-- Recover the first child of a checked product record. The child request retains its
outgoing index, which the inverse checks against the index returned by the lower row. -/
noncomputable def TerminalFrame.sourceFirstRead (p : EstimatorParams) (rounds N : ℕ)
    (f : TerminalFrame) (parent : Context m) : Option (RowCallData m) :=
  (f.sourceOwner p rounds N parent).bind fun (owner, _) => owner.firstRead p rounds N

/-- A paired source call is strictly earlier than its enclosing row. Its remaining clock
and the selected group's slack fit within the enclosing budget. -/
theorem TerminalFrame.sourceFirstRead_drop (p : EstimatorParams) (rounds N : ℕ)
    {f : TerminalFrame} {parent : Context m} {r : Row m} {call : RowCallData m}
    (hr : parent.row = some r) (hc : f.sourceFirstRead p rounds N parent = some call) :
    call.clock + f.slack r.query ≤ r.query.budget := by
  obtain ⟨⟨owner, row⟩, ho, hc⟩ := Option.bind_eq_some_iff.mp hc
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨c, howner, hrow⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r', hrow', he⟩ := Option.bind_eq_some_iff.mp hrow
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
  simp only [owner, hr, bind, Option.bind_some] at howner
  split at howner
  · obtain rfl := Option.some.inj howner
    have e : (Desc.ofNat m N (f.ownerRow r).slack f.descriptor).productLeftCall
        {p with roof := parent.roof} r.task rounds N r.query.budget (f.ownerRow r).slack
        parent.modulus r.environment = some call := by
      simpa only [Context.firstRead, Option.bind_some, bind, ownerRow] using hc
    exact Desc.firstRowCall_budget_add_slack_le _ _ _ rounds N _ _ _ _
      (Desc.productLeftCall_eq_some _ _ _ rounds N _ _ _ _ e)
  · cases howner


/-- Check the source and midpoint after evaluating a paired source move. Replay supplies
the original forward child request in either direction. -/
noncomputable def TerminalFrame.pairedSourceCheck (p : EstimatorParams) (rounds N : ℕ)
    (f : TerminalFrame) (parent : Context m) (x y : ℕ) : Bool :=
  (f.sourceOwner p rounds N parent).any fun (owner, r) =>
    (owner.firstRead p rounds N).any fun left =>
      (Desc.ofNat m N r.slack r.query.ordinal).pairedSourcePass {p with roof := owner.roof}
        r.task r.query.budget r.slack owner.modulus r.environment left x y

private theorem TerminalFrame.sourceOwner_row (p : EstimatorParams) (rounds N : ℕ)
    {f : TerminalFrame} {parent owner : Context m} {row : Row m}
    (h : f.sourceOwner p rounds N parent = some (owner, row)) : owner.row = some row := by
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, hr, he⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj he
  exact hr

/-- Both product directions use the same local tests and child request. These equations
let an evaluator run that lower call before checking the recovered source and midpoint. -/
theorem TerminalFrame.pairedSource_spec (p : EstimatorParams) (rounds N : ℕ)
    (f : TerminalFrame) (parent : Context m)
    (left : RowCallData m → ℕ → Option (Fin K × ℕ))
    (back : RowCallData m → Fin K → ℕ → Option ℕ)
    (x y : ℕ) (i : Fin K) :
    (f.sourceEntry p rounds N parent left x = some (some i, y) ↔
      ∃ row, f.sourceFirstRead p rounds N parent = some row ∧
        left row x = some (i, y) ∧ f.pairedSourceCheck p rounds N parent x y = true) ∧
    (f.sourceReturn p rounds N parent back (some i) y = some x ↔
      ∃ row, f.sourceFirstRead p rounds N parent = some row ∧
        back row i y = some x ∧ f.pairedSourceCheck p rounds N parent x y = true) := by
  cases he : f.sourceOwner p rounds N parent with
  | none => simp [sourceEntry, sourceReturn, sourceFirstRead, he]
  | some d =>
    obtain ⟨owner, r⟩ := d
    have hr := TerminalFrame.sourceOwner_row p rounds N he
    have hf : (Desc.ofNat m N r.slack r.query.ordinal).productLeftCall {p with roof := owner.roof}
        r.task rounds N r.query.budget r.slack owner.modulus r.environment =
          owner.firstRead p rounds N := by simp [Context.firstRead, hr]
    by_cases hk : (Desc.ofNat m N r.slack r.query.ordinal).kind = .product
    · simp only [sourceEntry, sourceReturn, sourceFirstRead, pairedSourceCheck, he, bind,
        Option.bind_some, Option.any_some, Desc.sourceEntry, Desc.sourceReturn,
        ite_eq_left hk, hf]
      cases hrow : owner.firstRead p rounds N with
      | none => simp
      | some row =>
        simp only [Option.bind_some, Option.any_some, Option.some.injEq, exists_eq_left',
          Option.map_eq_some_iff, Option.filter_eq_some_iff]
        refine ⟨⟨?_, ?_⟩, trivial⟩
        · rintro ⟨⟨j, z⟩, ⟨ha, hp⟩, heq⟩
          obtain ⟨ht, rfl⟩ := Prod.mk.inj heq
          obtain rfl := Option.some.inj ht
          exact ⟨ha, hp⟩
        · rintro ⟨ha, hp⟩
          exact ⟨(i, y), ⟨ha, hp⟩, rfl⟩
    · have hnone : owner.firstRead p rounds N = none := by
        rw [← hf, Desc.productLeftCall, ite_eq_right hk]
      simp only [sourceEntry, sourceReturn, sourceFirstRead, he, Desc.sourceReturn,
        Desc.sourceEntry, hnone, bind, Option.bind_some, ite_eq_right hk,
        Option.isNone_some, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_and,
        exists_false, iff_self, and_true, iff_false]
      split
      · simp
      · simp

/-- A lower row move takes a port in either direction and returns the inverse port at the
new cursor. The inverse uses the same row task, budget and environment. -/
structure PairedRowMotion (m K : ℕ) where
  /-- Move forward when the flag is true and backward when it is false. -/
  move : RowCallData m → Bool → Fin K → ℕ → Option (Fin K × ℕ)
  /-- Replay with the returned port reverses a successful move. -/
  inverse : ∀ row dir i j x y,
    move row dir i x = some (j, y) ↔ move row (!dir) j y = some (i, x)

/-- The requested outgoing port when it fits the lower row port set. -/
def outgoingPort (row : RowCallData m) : Option (Fin K) :=
  if h : row.port < K then some ⟨row.port, h⟩ else none

/-- Take the requested outgoing port of a reconstructed row. -/
def PairedRowMotion.left (M : PairedRowMotion m K) (row : RowCallData m) (x : ℕ) :
    Option (Fin K × ℕ) :=
  (outgoingPort row).bind fun i => M.move row true i x

/-- Reverse the incoming port only if the resulting edge has the requested outgoing port. -/
def PairedRowMotion.back (M : PairedRowMotion m K) (row : RowCallData m) (i : Fin K) (y : ℕ) :
    Option ℕ :=
  (outgoingPort row).bind fun j =>
    ((M.move row false i y).filter (fun (t, _) => t == j)).map Prod.snd

/-- Restricting both directions to the reconstructed outgoing port preserves their inverse law. -/
theorem PairedRowMotion.left_eq_some_iff (M : PairedRowMotion m K) (row : RowCallData m)
    (x y : ℕ) (i : Fin K) : M.left row x = some (i, y) ↔ M.back row i y = some x := by
  cases h : outgoingPort (K := K) row with
  | none => simp [left, back, h]
  | some j =>
    simp only [left, back, h, Option.bind_some, M.inverse row true,
      Bool.not_true, Option.map_eq_some_iff, Option.filter_eq_some_iff]
    constructor
    · intro hm
      exact ⟨(j, x), ⟨hm, beq_self_eq_true _⟩, rfl⟩
    · rintro ⟨⟨t, z⟩, ⟨hm, ht⟩, rfl⟩
      cases beq_iff_eq.mp ht
      exact hm

/-- Test the source when moving forward, or the original midpoint when moving backward.
Both tests replay the same producing row and descriptor. -/
noncomputable def TerminalFrame.pairedSourceGuard (p : EstimatorParams) (rounds N : ℕ)
    (f : TerminalFrame) (parent : Context m) (forward : Bool) (x : ℕ) : Bool :=
  (f.sourceOwner p rounds N parent).any fun (owner, r) =>
    (owner.firstRead p rounds N).any fun child =>
      if forward then
        decide (x < owner.modulus) &&
          (Desc.ofNat m N r.slack r.query.ordinal).productVisitSource
            {p with roof := owner.roof} r.task r.query.budget r.slack owner.modulus r.environment x
      else child.acceptsMidpoint owner.modulus x

private theorem TerminalFrame.pairedSourceCheck_eq_guards (p : EstimatorParams) (rounds N : ℕ)
    (f : TerminalFrame) (parent : Context m) (x y : ℕ) :
    f.pairedSourceCheck p rounds N parent x y =
      (f.pairedSourceGuard p rounds N parent true x &&
        f.pairedSourceGuard p rounds N parent false y) := by
  cases h : f.sourceOwner p rounds N parent with
  | none => simp [pairedSourceCheck, pairedSourceGuard, h]
  | some owner =>
    obtain ⟨c, r⟩ := owner
    cases he : c.firstRead p rounds N <;>
      simp [pairedSourceCheck, pairedSourceGuard, Desc.pairedSourcePass, h, he]

/-- Supply the local tests and reversible lower move of a paired product source visit.
Each move replays the lower row. A rejected candidate reverses along the actual returned
port, including when that port differs from the one requested by the caller. -/
noncomputable def TerminalFrame.pairedSourceOracle (p : EstimatorParams) (rounds N : ℕ)
    (f : TerminalFrame) (parent : Context m) (M : PairedRowMotion m K)
    (forward : Bool) (startPort : Fin K) :
    ProductVisit.Request K → ℕ → ProductVisit.Answer K Bool × ℕ :=
  let first := f.sourceFirstRead p rounds N parent
  let step dir port x := first.bind fun row => M.move row dir port x
  ProductVisit.oracle (f.pairedSourceGuard p rounds N parent forward) (step forward startPort)
    (f.pairedSourceGuard p rounds N parent (!forward)) (fun z => (true, z))
    (fun token z => ((step (!forward) token z).map Prod.snd).getD z)

private noncomputable def pairedSourceResult (p : EstimatorParams) (rounds N : ℕ)
    (f : TerminalFrame) (parent : Context m) (M : PairedRowMotion m K)
    (row : RowCallData m) (forward : Bool) (startPort expected : Fin K) (x : ℕ) : Option ℕ :=
  ((M.move row forward startPort x).filter fun (token, y) =>
    f.pairedSourceGuard p rounds N parent forward x && token == expected &&
      f.pairedSourceGuard p rounds N parent (!forward) y).map Prod.snd

private theorem pairedSourceOracle_run (p : EstimatorParams) (rounds N : ℕ)
    (f : TerminalFrame) (parent : Context m) (M : PairedRowMotion m K)
    (row : RowCallData m) (forward : Bool) (startPort expected : Fin K) (x : ℕ)
    (hr : f.sourceFirstRead p rounds N parent = some row) :
    let k := ProductVisit.matchingProc K false (!·)
    (k.script expected).run (f.pairedSourceOracle p rounds N parent M forward startPort) x =
      (pairedSourceResult p rounds N f parent M row forward startPort expected x).elim
        (false, x) (true, ·) := by
  simp only [TerminalFrame.pairedSourceOracle, hr, Option.bind_some]
  rw [ProductVisit.run_matchingMove]
  · change Option.elim _ _ _ = Option.elim (Option.map Prod.snd _) _ _
    cases ((M.move row forward startPort x).filter fun (i, y) =>
      f.pairedSourceGuard p rounds N parent forward x && i == expected &&
        f.pairedSourceGuard p rounds N parent (!forward) y) <;> rfl
  · intro j y h
    rw [(M.inverse row forward startPort j x y).mp h]
    rfl

/-- The guarded source move's endpoint. An absent producing row or out-of-range outgoing
port rejects before starting the lower move. -/
private noncomputable def TerminalFrame.pairedSourceTarget (p : EstimatorParams) (rounds N : ℕ)
    (f : TerminalFrame) (parent : Context m) (M : PairedRowMotion m K)
    (forward : Bool) (incoming : Fin K) (x : ℕ) : Option ℕ := do
  let row ← f.sourceFirstRead p rounds N parent
  let outgoing ← outgoingPort row
  let startPort := if forward then outgoing else incoming
  let expected := if forward then incoming else outgoing
  pairedSourceResult p rounds N f parent M row forward startPort expected x

private theorem pairedSourceResult_eq_some_iff (p : EstimatorParams) (rounds N : ℕ)
    (f : TerminalFrame) (parent : Context m) (M : PairedRowMotion m K)
    (row : RowCallData m) (forward : Bool) (startPort expected : Fin K) {x y : ℕ} :
    pairedSourceResult p rounds N f parent M row forward startPort expected x = some y ↔
      M.move row forward startPort x = some (expected, y) ∧
        (if forward then f.pairedSourceCheck p rounds N parent x y
          else f.pairedSourceCheck p rounds N parent y x) = true := by
  have he : pairedSourceResult p rounds N f parent M row forward startPort expected x = some y ↔
      M.move row forward startPort x = some (expected, y) ∧
        f.pairedSourceGuard p rounds N parent forward x = true ∧
          f.pairedSourceGuard p rounds N parent (!forward) y = true := by
    simp only [pairedSourceResult, Option.map_eq_some_iff, Option.filter_eq_some_iff,
      Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨⟨j, z⟩, ⟨hm, ⟨⟨ha, rfl⟩, hb⟩⟩, rfl⟩
      exact ⟨hm, ha, hb⟩
    · rintro ⟨hm, ha, hb⟩
      exact ⟨(expected, y), ⟨hm, ⟨⟨ha, rfl⟩, hb⟩⟩, rfl⟩
  rw [he]
  cases forward
  · simp [TerminalFrame.pairedSourceCheck_eq_guards p rounds N f parent, and_comm]
  · simp [TerminalFrame.pairedSourceCheck_eq_guards p rounds N f parent]

private theorem TerminalFrame.pairedSourceTarget_forward (p : EstimatorParams) (rounds N : ℕ)
    (f : TerminalFrame) (parent : Context m) (M : PairedRowMotion m K)
    (i : Fin K) {x y : ℕ} :
    f.pairedSourceTarget p rounds N parent M true i x = some y ↔
      f.sourceEntry p rounds N parent M.left x = some (some i, y) := by
  rw [(f.pairedSource_spec p rounds N parent M.left M.back x y i).1]
  simp only [pairedSourceTarget, Option.bind_eq_some_iff, bind, ↓reduceIte,
    pairedSourceResult_eq_some_iff, PairedRowMotion.left]
  constructor
  · rintro ⟨row, hr, j, hj, hm, hg⟩
    exact ⟨row, hr, ⟨j, hj, hm⟩, hg⟩
  · rintro ⟨row, hr, ⟨j, hj, hm⟩, hg⟩
    exact ⟨row, hr, j, hj, hm, hg⟩

private theorem TerminalFrame.pairedSourceTarget_backward (p : EstimatorParams) (rounds N : ℕ)
    (f : TerminalFrame) (parent : Context m) (M : PairedRowMotion m K)
    (i : Fin K) {x y : ℕ} :
    f.pairedSourceTarget p rounds N parent M false i y = some x ↔
      f.sourceReturn p rounds N parent M.back (some i) y = some x := by
  rw [(f.pairedSource_spec p rounds N parent M.left M.back x y i).2]
  simp only [pairedSourceTarget, Option.bind_eq_some_iff, bind, Bool.false_eq_true, ↓reduceIte,
    pairedSourceResult_eq_some_iff, PairedRowMotion.back, Option.map_eq_some_iff,
    Option.filter_eq_some_iff, beq_iff_eq]
  constructor
  · rintro ⟨row, hr, j, hj, hm, hg⟩
    exact ⟨row, hr, ⟨j, hj, (j, x), ⟨hm, rfl⟩, rfl⟩, hg⟩
  · rintro ⟨row, hr, ⟨t, ht, ⟨j, z⟩, ⟨hm, hj⟩, hz⟩, hg⟩
    change j = t at hj
    change z = x at hz
    subst j
    subst z
    exact ⟨row, hr, t, ht, hm, hg⟩

/-- The checked paired source motion. Rejected moves restore the original cursor. -/
noncomputable def TerminalFrame.pairedSourceMotion (p : EstimatorParams) (rounds N : ℕ)
    (f : TerminalFrame) (parent : Context m) (M : PairedRowMotion m K)
    (forward : Bool) (incoming : Fin K) (x : ℕ) : Bool × ℕ :=
  (f.pairedSourceTarget p rounds N parent M forward incoming x).elim (false, x) (true, ·)

/-- The finite controller realizes either direction after replaying the lower row.
The initial port and the expected return port swap roles on reversal. -/
theorem TerminalFrame.pairedSourceMotion_runsTo (p : EstimatorParams) (rounds N : ℕ)
    (f : TerminalFrame) (parent : Context m) (M : PairedRowMotion m K) (forward : Bool)
    (incoming : Fin K) (x : ℕ) {row : RowCallData m} {outgoing : Fin K}
    (hr : f.sourceFirstRead p rounds N parent = some row) (ho : outgoingPort row = some outgoing) :
    let k := ProductVisit.matchingProc K false (!·)
    let src := if forward then outgoing else incoming
    let expected := if forward then incoming else outgoing
    k.raw.RunsTo expected (f.pairedSourceOracle p rounds N parent M forward src)
      (k.start expected, none) x (f.pairedSourceMotion p rounds N parent M forward incoming x) := by
  dsimp only
  have h := (ProductVisit.matchingProc K false (!·)).runsTo_raw
    (if forward then incoming else outgoing) (f.pairedSourceOracle p rounds N parent M forward
      (if forward then outgoing else incoming)) x
  rw [pairedSourceOracle_run (row := row) (hr := hr)] at h
  simpa only [pairedSourceMotion, pairedSourceTarget, hr, ho, bind, Option.bind_some] using h

/-- The paired controller implements precisely the product rules of the source tour. -/
theorem TerminalFrame.pairedSourceMotion_spec (p : EstimatorParams) (rounds N : ℕ)
    (f : TerminalFrame) (parent : Context m) (M : PairedRowMotion m K)
    (i : Fin K) (x : ℕ) :
    f.pairedSourceMotion p rounds N parent M true i x =
      ((f.sourceEntry p rounds N parent M.left x).filter (fun r => r.1 == some i)).elim
        (false, x) (fun (_, y) => (true, y)) ∧
    f.pairedSourceMotion p rounds N parent M false i x =
      (f.sourceReturn p rounds N parent M.back (some i) x).elim (false, x) (true, ·) := by
  constructor
  · have h : f.pairedSourceTarget p rounds N parent M true i x =
        ((f.sourceEntry p rounds N parent M.left x).filter (fun r => r.1 == some i)).map
          Prod.snd := by
      apply Option.ext
      intro y
      simp only [pairedSourceTarget_forward, Option.map_eq_some_iff,
        Option.filter_eq_some_iff, beq_iff_eq]
      constructor
      · intro h
        exact ⟨(some i, y), ⟨h, rfl⟩, rfl⟩
      · rintro ⟨⟨_, _⟩, ⟨h, rfl⟩, rfl⟩
        exact h
    rw [pairedSourceMotion, h]
    cases (f.sourceEntry p rounds N parent M.left x).filter (fun r => r.1 == some i) <;> rfl
  · have h : f.pairedSourceTarget p rounds N parent M false i x =
        f.sourceReturn p rounds N parent M.back (some i) x := by
      apply Option.ext
      intro y
      exact pairedSourceTarget_backward p rounds N f parent M i
    rw [pairedSourceMotion, h]

/-- Test a guessed head record and reconstruct the predecessor before its completion. -/
def TerminalFrame.unpopStack (p : EstimatorParams) (rounds N : ℕ) (root : Context m)
    (older : List TerminalFrame) (f : TerminalFrame) (y : ℕ) :
    Option (ℕ × List TerminalFrame) := do
  let parent ← replay p rounds N root older
  let x ← f.unpop p rounds N parent y
  some (x, f :: older)

/-- The popped record is the canonical predecessor index. Testing another record cannot
recover the same predecessor stack. -/
theorem TerminalFrame.popStack_eq_some_iff (p : EstimatorParams) (rounds N : ℕ)
    (root : Context m) {frames older : List TerminalFrame} {x y : ℕ} :
    popStack p rounds N root frames x = some (y, older) ↔
      ∃ f, frames = f :: older ∧
        unpopStack p rounds N root older f y = some (x, frames) := by
  cases frames with
  | nil => simp [popStack]
  | cons f tail =>
    constructor
    · intro h
      obtain ⟨parent, hparent, hpop⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨z, hz, he⟩ := Option.bind_eq_some_iff.mp hpop
      cases he
      refine ⟨f, rfl, ?_⟩
      simp only [unpopStack, hparent, bind, Option.bind_some,
        (f.pop_eq_some_iff_unpop p rounds N parent).mp hz]
    · rintro ⟨record, he, h⟩
      cases he
      obtain ⟨parent, hparent, hunpop⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨z, hz, he⟩ := Option.bind_eq_some_iff.mp hunpop
      cases he
      simp only [popStack, hparent, bind, Option.bind_some,
        (f.pop_eq_some_iff_unpop p rounds N parent).mpr hz]

private def TerminalFrame.stackQuery (p : EstimatorParams) (rounds N : ℕ)
    (root : Context m) (frames : List TerminalFrame) : Option KeptVisitInput :=
  (replay p rounds N root frames).bind Context.query

private def TerminalFrame.stackCandidates (p : EstimatorParams) (rounds N : ℕ)
    (root : Context m) (frames : List TerminalFrame) : List TerminalFrame :=
  (stackQuery p rounds N root frames).elim [] (candidates m p.walk N)

private def TerminalFrame.searchAt (m walk N : ℕ) (q : KeptVisitInput)
    (forward : Bool) : Option TerminalFrame → Tour.Sub TerminalFrame
  | none => firstCandidate m walk N q forward
  | some f =>
    if f.groupLag ≤ q.producingGroup ∧ f.descriptor < count m walk N q f.groupLag then
      nextCandidate m walk N q forward f
    else .exit

/-- After replaying the surviving stack, enter its predecessor search or advance past
a guessed index. A malformed surviving stack or candidate ends the search. -/
def TerminalFrame.searchStack (p : EstimatorParams) (rounds N : ℕ) (root : Context m)
    (frames : List TerminalFrame) (forward : Bool) (after : Option TerminalFrame) :
    Tour.Sub TerminalFrame :=
  (stackQuery p rounds N root frames).elim .exit fun q => searchAt m p.walk N q forward after

private theorem TerminalFrame.searchAt_spec (m walk N : ℕ) (q : KeptVisitInput)
    (forward : Bool) (after : Option TerminalFrame) (hN : 0 < N) :
    let l := if forward then candidates m walk N q else (candidates m walk N q).reverse
    searchAt m walk N q forward after =
      Tour.go (after.elim l (fun f => Tour.after f l)) := by
  dsimp only
  cases after with
  | none => exact (firstCandidate_spec m walk N q forward hN).symm
  | some f =>
    by_cases h : f ∈ candidates m walk N q
    · have hvalid : f.groupLag ≤ q.producingGroup ∧
          f.descriptor < count m walk N q f.groupLag := mem_candidates.mp h
      simpa only [searchAt, Option.elim_some, ite_eq_left hvalid]
        using (nextCandidate_spec m walk N q forward f hN h).symm
    · have hinvalid : ¬ (f.groupLag ≤ q.producingGroup ∧
          f.descriptor < count m walk N q f.groupLag) := mt mem_candidates.mpr h
      have hnot : f ∉ if forward then candidates m walk N q else
          (candidates m walk N q).reverse := by
        cases forward <;> simpa using h
      simp only [searchAt, Option.elim_some, ite_eq_right hinvalid,
        Tour.after_of_not_mem hnot, Tour.go]

private theorem TerminalFrame.unpopStack_cursor_lt
    (p : EstimatorParams) (rounds N : ℕ) (root : Context m)
    {older : List TerminalFrame} {f : TerminalFrame} {x y : ℕ} {frames : List TerminalFrame}
    (h : unpopStack p rounds N root older f y = some (x, frames)) :
    x < root.modulus := by
  obtain ⟨parent, hp, hn⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨z, hz, he⟩ := Option.bind_eq_some_iff.mp hn
  obtain ⟨call, ht, hu⟩ := Option.bind_eq_some_iff.mp hz
  cases he
  rw [← replay_modulus p rounds N root hp, ← read_modulus p rounds N ht]
  exact call.endpoint.unresolve_lt hu

private theorem TerminalFrame.popStack_cursor_lt
    (p : EstimatorParams) (rounds N : ℕ) (root : Context m)
    {older : List TerminalFrame} {f : TerminalFrame} {x y : ℕ}
    (h : popStack p rounds N root (f :: older) x = some (y, older)) :
    y < root.modulus := by
  obtain ⟨parent, hp, hn⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨z, hz, he⟩ := Option.bind_eq_some_iff.mp hn
  obtain ⟨call, ht, hfilter⟩ := Option.bind_eq_some_iff.mp hz
  cases he
  rw [← replay_modulus p rounds N root hp, ← read_modulus p rounds N ht]
  exact of_decide_eq_true (Option.filter_eq_some_iff.mp hfilter).2

private theorem TerminalFrame.unpopStack_spec (p : EstimatorParams) (rounds N : ℕ)
    (root : Context m) {frames older : List TerminalFrame} {x y : ℕ} {f : TerminalFrame}
    (h : unpopStack p rounds N root older f y = some (x, frames)) :
    frames = f :: older ∧ ∃ parent call,
      replay p rounds N root older = some parent ∧ f.read p rounds N parent = some call := by
  obtain ⟨parent, hp, hn⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨z, hz, he⟩ := Option.bind_eq_some_iff.mp hn
  obtain ⟨call, ht, _⟩ := Option.bind_eq_some_iff.mp hz
  cases he
  exact ⟨rfl, parent, call, hp, ht⟩

/-- Every successful completion inverse uses a record in the surviving row's enumeration. -/
theorem TerminalFrame.unpopStack_mem_candidates
    (p : EstimatorParams) (rounds N : ℕ) (root : Context m)
    {older : List TerminalFrame} {f : TerminalFrame} {x y : ℕ} {frames : List TerminalFrame}
    (h : unpopStack p rounds N root older f y = some (x, frames)) :
    ∃ parent row, replay p rounds N root older = some parent ∧ parent.row = some row ∧
      f ∈ candidates m p.walk N row.query := by
  obtain ⟨_, parent, call, hp, ht⟩ := unpopStack_spec p rounds N root h
  cases hr : parent.row with
  | none => simp [read, owner, hr] at ht
  | some row =>
    obtain ⟨hl, hi, _⟩ := read_spec p rounds N hr ht
    exact ⟨parent, row, hp, hr, mem_candidates.mpr ⟨hl, hi⟩⟩

/-- The record stack and optional record to guess for a completion move. Without a guess,
the move consumes the head of the supplied stack. -/
structure TerminalFrame.CompletionMove where
  /-- The current stack, stored innermost record first. -/
  frames : List TerminalFrame
  /-- The candidate predecessor head for an inverse move. -/
  candidate : Option TerminalFrame

/-- Frame the record stack before the tagged optional guess. -/
enc_structure TerminalFrame.encCompletionMove : TerminalFrame.CompletionMove where
  frames : (encList encTerminalFrame), candidate : (encOption encTerminalFrame)

/-- An idle request or a completion move. -/
abbrev TerminalFrame.CompletionRequest := Option CompletionMove

/-- The returned stack on success, in the answer format used by the tour controller. -/
abbrev TerminalFrame.CompletionAnswer := Option (ℕ ⊕ List TerminalFrame)

private def TerminalFrame.completionAnswer
    (move : Option (ℕ × List TerminalFrame)) (x : ℕ) : CompletionAnswer × ℕ :=
  move.elim (none, x) fun (y, stack) => (some (.inr stack), y)

private theorem TerminalFrame.completionAnswer_spec
    (move : Option (ℕ × List TerminalFrame)) (x : ℕ) :
    let r := completionAnswer move x
    (Tour.answerNode (some r.1)).map (r.2, ·) = move ∧ (move = none → r.2 = x) := by
  rcases move with _ | ⟨y, stack⟩ <;> simp [completionAnswer, Tour.answerNode]

/-- The completion branch of the terminal graph. Each successor consumes one record and
each inverse checks one candidate at the surviving row. The terminal graph attaches its
marked origins to this branch through exact leaf reads. -/
def TerminalFrame.completionTour (p : EstimatorParams) (rounds N : ℕ) (root : Context m) :
    Tour ℕ (List TerminalFrame) TerminalFrame CompletionRequest CompletionAnswer where
  cands := stackCandidates p rounds N root
  idx := fun frames => frames.headD ⟨0, 0⟩
  mark := fun _ => false
  final := List.isEmpty
  out := id
  nop := none
  ask := fun frames i => some ⟨frames, some i⟩
  got := fun _ _ => Tour.answerNode
  askUp := fun frames => some ⟨frames, none⟩
  gotUp := fun _ => Tour.answerNode
  step := fun (x, frames) => popStack p rounds N root frames x
  pre := fun (y, frames) f => unpopStack p rounds N root frames f y

/-- The optional request frames the record stack before a tagged optional guess. -/
abbrev TerminalFrame.encCompletionRequest : CompletionRequest ↪ List Bool :=
  encOption encCompletionMove

/-- The reply is an optional sum with a binary count or the encoded record stack. -/
abbrev TerminalFrame.encCompletionAnswer : CompletionAnswer ↪ List Bool :=
  encOption (encSum encNat (encList encTerminalFrame))

/-- Evaluate completion queries with the cursor in shared state. Rejected moves and
administrative requests return it unchanged. -/
def TerminalFrame.completionOracle (p : EstimatorParams) (rounds N : ℕ)
    (root : Context m) (q : CompletionRequest) (x : ℕ) : CompletionAnswer × ℕ :=
  match q with
  | none => (none, x)
  | some ⟨frames, none⟩ => completionAnswer (popStack p rounds N root frames x) x
  | some ⟨frames, some f⟩ => completionAnswer (unpopStack p rounds N root frames f x) x

/-- These queries realize both directions of the completion branch, including rejection. -/
theorem TerminalFrame.completionTour_oracle (p : EstimatorParams) (rounds N : ℕ)
    (root : Context m) :
    (completionTour p rounds N root).Oracle (Replays p rounds N root) (fun _ => True)
      (completionOracle p rounds N root) := by
  exact ⟨fun _ => rfl, fun _ _ _ => completionAnswer_spec _ _,
    fun _ _ => completionAnswer_spec _ _⟩

/-- Every completion predecessor reverses with its own head index, and every successful
completion exposes that index in the surviving row's candidate list. -/
theorem TerminalFrame.completionTour_sound (p : EstimatorParams) (rounds N : ℕ)
    (root : Context m) :
    (completionTour p rounds N root).Sound (Replays p rounds N root) (fun _ => True) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by simp [completionTour]⟩
  · rintro ⟨y, older⟩ ⟨x, frames⟩ f _ _ _ h
    change unpopStack p rounds N root older f y = some (x, frames) at h
    obtain ⟨rfl, _⟩ := unpopStack_spec p rounds N root h
    exact ⟨(popStack_eq_some_iff p rounds N root).mpr ⟨f, rfl, h⟩, rfl⟩
  · rintro ⟨y, older⟩ ⟨x, frames⟩ _ _ h
    obtain ⟨f, rfl, hu⟩ := (popStack_eq_some_iff p rounds N root).mp h
    obtain ⟨parent, row, hp, hr, hm⟩ := unpopStack_mem_candidates p rounds N root hu
    exact ⟨by simpa only [completionTour, List.headD_cons, stackCandidates, stackQuery, hp,
      Option.bind_some, Context.query, hr, Option.map_some, Option.elim_some] using hm, hu⟩
  · rintro ⟨y, older⟩ ⟨x, frames⟩ f _ _ _ h
    obtain ⟨rfl, _, _, hp, ht⟩ := unpopStack_spec p rounds N root h
    exact ⟨⟨_, replay_cons_of_read p rounds N root hp ht⟩, trivial⟩
  · rintro ⟨y, older⟩ ⟨x, frames⟩ _ _ h
    obtain ⟨f, rfl, hu⟩ := (popStack_eq_some_iff p rounds N root).mp h
    obtain ⟨_, parent, _, hp, _⟩ := unpopStack_spec p rounds N root hu
    exact ⟨⟨parent, hp⟩, trivial⟩
  · intro frames
    change (stackCandidates p rounds N root frames).Nodup
    unfold stackCandidates
    cases h : stackQuery p rounds N root frames with
    | none => exact List.nodup_nil
    | some q =>
      exact candidates_nodup m p.walk N q

/-- The completion controller uses the compact enumerator after replay, including when
a saved reply rejects and the controller must advance to another candidate. -/
theorem TerminalFrame.completionAct_eq (p : EstimatorParams) (rounds N : ℕ)
    (root : Context m) (hN : 0 < N) (K : ℕ)
    (f : Tour.Frame (List TerminalFrame) TerminalFrame) (o : Option CompletionAnswer) :
    let t := (completionTour p rounds N root).toControl
    t.actWithCandidates (fun b frames => searchStack p rounds N root frames b none)
      (fun b frames i => searchStack p rounds N root frames b (some i)) K f o = t.act K f o := by
  have hs (b : Bool) (frames : List TerminalFrame) (i : Option TerminalFrame) :
      searchStack p rounds N root frames b i =
        Tour.go (i.elim ((completionTour p rounds N root).toControl.order b frames)
          (fun f => Tour.after f ((completionTour p rounds N root).toControl.order b frames))) := by
    let l := stackCandidates p rounds N root frames
    change searchStack p rounds N root frames b i =
      Tour.go (i.elim (if b then l else l.reverse)
        (fun f => Tour.after f (if b then l else l.reverse)))
    dsimp only [searchStack, l, stackCandidates]
    cases h : stackQuery p rounds N root frames with
    | none => cases b <;> cases i <;> rfl
    | some q => exact searchAt_spec m p.walk N q b i hN
  have hfirst := funext fun b => funext fun frames => hs b frames none
  have hnext := funext fun b => funext fun frames => funext fun i => hs b frames (some i)
  dsimp only
  rw [Tour.Control.act, hfirst, hnext]
  rfl

/-- The remaining table clock after replay, or zero when replay cannot supply a row. -/
def TerminalFrame.stackClock (p : EstimatorParams) (rounds N : ℕ) (root : Context m)
    (frames : List TerminalFrame) : ℕ :=
  ((stackQuery p rounds N root frames).map KeptVisitInput.budget).getD 0

private theorem TerminalFrame.unpopStack_clock_lt (p : EstimatorParams) (rounds N : ℕ)
    (root : Context m) {frames older : List TerminalFrame} {x y : ℕ} {f : TerminalFrame}
    (h : unpopStack p rounds N root older f y = some (x, frames)) :
    stackClock p rounds N root frames < stackClock p rounds N root older := by
  obtain ⟨rfl, parent, call, hp, ht⟩ := unpopStack_spec p rounds N root h
  cases hr : parent.row with
  | none => simp [read, owner, hr] at ht
  | some row =>
    obtain ⟨_, _, hclock⟩ := read_spec p rounds N hr ht
    have hpos := dyadicSlack_pos (groups row.query.budget) (row.query.producingGroup - f.groupLag)
    change 0 < f.slack row.query at hpos
    have hreplay := replay_cons_of_read p rounds N root hp ht
    simp only [stackClock, stackQuery, hreplay, hp, Option.bind_some, Context.query,
      Option.map_some, Option.getD_some, Row.ofCall, hr]
    omega

/-- The completion search is finite even at a fabricated stack: a successful predecessor
consumes some of the replayed table clock, and invalid replays have no predecessors. -/
theorem TerminalFrame.completionTour_below (p : EstimatorParams) (rounds N : ℕ)
    (root : Context m) (x : ℕ) (frames : List TerminalFrame) :
    (completionTour p rounds N root).Below (stackClock p rounds N root frames + 1) (x, frames) := by
  generalize he : stackClock p rounds N root frames = n
  induction n using Nat.strong_induction_on generalizing x frames with
  | ind n ih =>
    refine Or.inr fun i _ y hy => ?_
    obtain ⟨v, earlier⟩ := y
    have hlt := unpopStack_clock_lt p rounds N root hy
    rw [he] at hlt
    exact Tour.Below.mono (completionTour p rounds N root) (ih _ hlt v earlier rfl)
      (Nat.succ_le_of_lt hlt)

/-- All records on a successfully replayed chain are charged to the total drop in table
clock. The charge includes the framing of every entry in the encoded list. -/
theorem TerminalFrame.replay_charge (p : EstimatorParams) (rounds N : ℕ) :
    ∃ C : ℕ, ∀ {root target : Context m} {frames : List TerminalFrame},
      root.ValidGroup → replay p rounds N root frames = some target →
      target.ValidGroup ∧
        (target.query.getD ⟨0, 0, 0⟩).budget ≤ (root.query.getD ⟨0, 0, 0⟩).budget ∧
        (encList encTerminalFrame frames).length +
          C * (target.query.getD ⟨0, 0, 0⟩).budget ≤ C * (root.query.getD ⟨0, 0, 0⟩).budget := by
  obtain ⟨C, hC⟩ := read_charge (m := m) p rounds N
  refine ⟨2 * C, fun {root target frames} hg h => ?_⟩
  induction frames generalizing target with
  | nil =>
    cases h
    simpa [encList_nil] using hg
  | cons f older ih =>
    change replayStep p rounds N f (replay p rounds N root older) = some target at h
    obtain ⟨parent, hp, hread⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨call, hcall, he⟩ := Option.bind_eq_some_iff.mp hread
    have he := Option.some.inj he
    subst target
    obtain ⟨hvalid, hclock, hspace⟩ := ih hp
    cases hr : parent.row with
    | none => simp [read, owner, hr] at hcall
    | some row =>
      obtain ⟨hdrop, hrecord⟩ := hC hr hvalid hcall
      have h := Nat.mul_le_mul_left (2 * C) hdrop
      rw [Nat.mul_add] at h
      have hc := Nat.mul_le_mul_left 2 hrecord
      rw [← Nat.mul_assoc 2 C, Nat.mul_add] at hc
      simp only [Context.query, hr, Option.map_some, Option.getD_some] at hspace
      refine ⟨?_, ?_, ?_⟩
      · simp [Context.ValidGroup, Row.ofCall, groups]
      · simp only [Context.query, hr, Option.map_some, Option.getD_some, Row.ofCall] at hclock ⊢
        omega
      · simp only [encList_cons, List.length_append, length_frame,
          Context.query, Option.map_some, Option.getD_some, Row.ofCall]
        omega


private theorem TerminalFrame.stack_charge (p : EstimatorParams) (rounds N : ℕ) :
    ∃ C D : ℕ, ∀ {root : Context m} {stack : List TerminalFrame},
      root.ValidGroup → Replays p rounds N root stack →
      let total := stackClock p rounds N root []
      let clock := stackClock p rounds N root stack
      (encList encTerminalFrame stack).length + C * clock ≤ C * total ∧ clock ≤ total ∧
        ∀ i ∈ stackCandidates p rounds N root stack,
          (encTerminalFrame i).length ≤ D * (clock + 1) := by
  obtain ⟨C, hC⟩ := replay_charge (m := m) p rounds N
  obtain ⟨D, hD⟩ := candidate_charge m p.walk N
  refine ⟨C, D, fun {root stack} hg hf => ?_⟩
  obtain ⟨ctx, hctx⟩ := hf
  obtain ⟨hgroup, hclock_le, hstack⟩ := hC hg hctx
  let clock := stackClock p rounds N root stack
  let total := stackClock p rounds N root []
  let size := (encList encTerminalFrame stack).length
  have hclock : clock = (ctx.query.getD ⟨0, 0, 0⟩).budget := by
    unfold clock stackClock stackQuery
    rw [hctx, Option.bind_some]
    cases ctx.query <;> rfl
  have htotal : total = (root.query.getD ⟨0, 0, 0⟩).budget := by
    unfold total stackClock stackQuery
    change ((root.query.map KeptVisitInput.budget).getD 0) = _
    cases root.query <;> rfl
  have hspent : size + C * clock ≤ C * total := by
    rw [hclock, htotal]
    exact hstack
  have hcand : ∀ i ∈ stackCandidates p rounds N root stack,
      (encTerminalFrame i).length ≤ D * (clock + 1) := by
    intro i hi
    cases hr : ctx.row with
    | none => simp [stackCandidates, stackQuery, hctx, Context.query, hr] at hi
    | some row =>
      simp only [stackCandidates, stackQuery, hctx, Option.bind_some, Context.query, hr,
        Option.map_some, Option.elim_some] at hi
      have hbits := hD (hgroup row (Option.mem_def.mpr hr)) hi
      have hslack := dyadicSlack_groups_le row.query.budget (row.query.producingGroup - i.groupLag)
      change i.slack row.query ≤ row.query.budget + 1 at hslack
      have hm := Nat.mul_le_mul_left D hslack
      simp only [hclock, Context.query, hr, Option.map_some, Option.getD_some]
      omega
  exact ⟨hspent, hclock.trans_le (hclock_le.trans_eq htotal.symm), hcand⟩

/-- A legal completion frame fits in the initial table clock plus its two bounded binary
counters. The surviving stack is charged to spent clock, and a guessed candidate to
the remaining clock, even when its inverse later rejects. -/
theorem TerminalFrame.completionFrame_charge (p : EstimatorParams) (rounds N : ℕ) :
    ∃ C D : ℕ, ∀ {root : Context m} {K : ℕ} {f : Tour.Frame (List TerminalFrame) TerminalFrame},
      root.ValidGroup →
      (completionTour p rounds N root).toControl.Legal (Replays p rounds N root) K f →
      (Tour.encFrame (encList encTerminalFrame) encTerminalFrame f).length +
        C * stackClock p rounds N root f.node ≤
        22 + 4 * (encNat (K + 1)).length + C * stackClock p rounds N root [] +
          D * (stackClock p rounds N root f.node + 1) := by
  obtain ⟨C, D, hCD⟩ := stack_charge (m := m) p rounds N
  refine ⟨2 * C, D, fun {root K f} hg hf => ?_⟩
  let clock := stackClock p rounds N root f.node
  let total := stackClock p rounds N root []
  let size := (encList encTerminalFrame f.node).length
  obtain ⟨hspent, _, hcand⟩ := hCD hg hf.node
  change size + C * clock ≤ C * total at hspent
  have hlen := hf.length_encFrame_le (encList encTerminalFrame) encTerminalFrame
    size (D * (clock + 1)) le_rfl hcand
  have hcharge := Nat.mul_le_mul_left 2 hspent
  rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc] at hcharge
  change _ + 2 * C * clock ≤ 22 + 4 * (encNat (K + 1)).length +
    2 * C * total + D * (clock + 1)
  dsimp only [clock, total, size] at hcharge hlen ⊢
  omega

section Space

variable {α : Type} {enc : α ↪ List Bool} {B : α → ℕ}

private def emptyRow (m : ℕ) : Row m :=
  ⟨⟨⟨0, 1, 0, 0, 0, [], []⟩, 0, .bin, false⟩, default, ⟨0, 0, 0⟩⟩

open Cslib.StreamArithmetic (zeroDig) in
/-- Read the magnitude of the numbered descriptor's coefficient in the reconstructed row.
The multiplier asks up to twenty places past a digit allowed by the caller's schedule. -/
@[expose] def Context.coefficientRead (N walk ζBits margin rate : ℕ) (c : Context m) (i t : ℕ) : Dig :=
  c.row.elim zeroDig fun r =>
    let d := r.query.slack
    if t ≤ rate * d + 20 then
      descriptorScaleDigit ζBits margin
        ((Desc.ofNat m N d i).scaleQuery c.modulus r.task.frame.a walk r.query.budget d t)
    else zeroDig

open Cslib.StreamArithmetic (zeroDig) in
/-- The coefficient reader works in the common register budget. Its exponent needs a
bound on the numeric value, supplied for replayed rows by `exponent_le_reconstruct`. -/
theorem budget_coefficientRead (N walk ζBits margin rate : ℕ)
    {context : α → Context m} {number place : α → ℕ}
    (hc : ComputableInSpace context enc encContext B)
    (hi : ComputableInSpace number enc encNat B) (ht : ComputableInSpace place enc encNat B)
    (hExponent : (fun x => ((context x).row.map fun r => r.task.frame.a).getD 0) ≼ B) :
    ComputableInSpace (fun x => (context x).coefficientRead N walk ζBits margin rate
      (number x) (place x)) enc encDig B := by
  let r x := (context x).row.getD (emptyRow m)
  have ho := encContext_row_budget hc
  have hr := budget_optionGetD (emptyRow m) ho
  have hq := encRow_query_budget hr
  have ha := encRowFrameData_a_budget (encRowTaskData_frame_budget (encRow_task_budget hr))
  have haSize : (fun x => (r x).task.frame.a) ≼ B :=
    (BigOLe.of_le fun x => by
      dsimp only [r]
      cases (context x).row <;> exact le_rfl).trans hExponent
  have hd := budget_comp_linear KeptVisitInput.slack_space hq
  have hdSize := rowContribution_slack hr
  have hdu := budget_comp (of_inO ComputableInO.natToUnary) hd hdSize
  have hcap := budget_natAdd (budget_natMul (budget_const rate) hd) (budget_const 20)
  have hactual := budget_natMin ht hcap
  have hactualSize : (fun x => min (place x) (rate * (r x).query.slack + 20)) ≼ B :=
    (BigOLe.of_le fun _ => min_le_right ..).trans ((hdSize.const_mul rate).add (.const 20 _))
  have hread := budget_numberedDescriptorScaleDigit m N walk ζBits margin hi
    (encContext_modulus_budget hc) ha (encKeptVisitInput_budget_budget hq) hdu hactual haSize
    hactualSize (fun x => (r x).query.slack_pos)
  refine (budget_ite (budget_boolAnd (budget_optionIsSome ho) (budget_natLe ht hcap)) hread
    (budget_const zeroDig)).of_enc_eq ?_
  intro x
  cases he : (context x).row with
  | none => simp [Context.coefficientRead, he]
  | some row =>
    by_cases h : place x ≤ rate * row.query.slack + 20
    · simp [Context.coefficientRead, he, h]
    · simp [Context.coefficientRead, he, h]

/-- Extract the ordinal query from reconstructed registers. -/
theorem budget_query {c : α → Context m} (hc : ComputableInSpace c enc encContext B) :
    ComputableInSpace (fun x => (c x).query) enc (encOption encKeptVisitInput) B := by
  have hr := encContext_row_budget hc
  let h := budget_optionGetD (emptyRow m) hr
  refine (budget_ite (budget_optionIsSome hr)
    (budget_optionSome (encRow_query_budget h)) (budget_const none)).of_enc_eq ?_
  intro x
  cases he : (c x).row <;> simp [Context.query, he]

private theorem budget_descriptorReads (p : EstimatorParams) (rounds N : ℕ)
    {c : α → Context m} {q : α → DescriptorTerminal.Request K}
    (hc : ComputableInSpace c enc encContext B)
    (hq : ComputableInSpace q enc (encFinite (DescriptorTerminal.Request K)) B) :
    ComputableInSpace (fun a => (c a).terminalRead p rounds N (q a)) enc
              (encOption Desc.encTerminalReadCall) B ∧
      ComputableInSpace (fun a => (c a).firstRead p rounds N) enc
        (encOption encRowCallData) B := by
  have hr := encContext_row_budget hc
  have hrow := budget_optionGetD (emptyRow m) hr
  have ht := encRow_query_budget hrow
  have hM := encKeptVisitInput_budget_budget ht
  have hMb := budget_unaryToNat hM
  have hd := budget_groupSlack hMb (encKeptVisitInput_producingGroup_budget ht)
  have hslack : (fun a => ((c a).row.getD (emptyRow m)).slack) ≼ B := by
    have hlen := hM.length_le
    simp only [encUnary_apply, List.length_replicate] at hlen
    exact (BigOLe.of_le fun _ => dyadicSlack_groups_le _ _).trans (hlen.add (.const 1 _))
  have hD := budget_descOfNat m (budget_const N) hd (encKeptVisitInput_ordinal_budget ht)
  have htask := encRow_task_budget hrow
  have hmod := encContext_modulus_budget hc
  have henv := encRow_environment_budget hrow
  have hroof := encContext_roof_budget hc
  refine ⟨?_, ?_⟩
  · refine (budget_ite (budget_optionIsSome hr)
      (DescriptorTerminal.budget_terminalChild p rounds N hq hD htask hMb hd hslack hmod henv hroof)
      (budget_const none)).of_enc_eq ?_
    intro a
    cases he : (c a).row <;> simp [Context.terminalRead, Row.slack, he]
  · have hprod := budget_finite (encC := encBool) (fun k => decide (k = .product))
      (encDesc_kind_budget hD)
    refine (budget_ite (budget_boolAnd (budget_optionIsSome hr) hprod)
      (budget_firstRowCall p rounds N hD htask hMb hd hslack hmod henv hroof)
      (budget_const none)).of_enc_eq ?_
    intro a
    cases he : (c a).row <;>
      simp [Context.firstRead, Desc.productLeftCall, Row.slack, he]
    rfl

private theorem budget_childRow (p : EstimatorParams) (rounds N : ℕ)
    {c : α → Context m} {q : α → DescriptorTerminal.Request K}
    (hc : ComputableInSpace c enc encContext B)
    (hq : ComputableInSpace q enc (encFinite (DescriptorTerminal.Request K)) B) :
    ComputableInSpace (fun a => (c a).childRow p rounds N (q a)) enc
      (encOption encRowCallData) B := by
  obtain ⟨hterminal, hfirst⟩ := budget_descriptorReads p rounds N hc hq
  let e := Desc.encTerminalReadCall (m := m)
  have hmap := optionElim (encA := e) (encE := encOption encRowCallData) none
    (budget_optionSome (Desc.encTerminalReadCall_row_budget (budget_id (enc := e) (.refl _))))
  have hrow := (budget_comp_linear hmap hterminal).of_enc_eq
    (g := fun a => ((c a).terminalRead p rounds N (q a)).map Desc.TerminalReadCall.row)
    (fun a => by cases (c a).terminalRead p rounds N (q a) <;> rfl)
  exact budget_ite (budget_finite (fun q => q.productMotion.isSome) hq) hfirst hrow

private theorem keptRow_budget {r : α → Row m} {q : α → Option ℕ ⊕ (ℕ ⊕ ℕ)}
    (hr : ComputableInSpace r enc encRow B)
    (hq : ComputableInSpace q enc encKeptMotionRequest B) :
    ComputableInSpace (fun x => (r x).kept (q x)) enc (encOption encRow) B := by
  have hp := budget_comp_linear (sumElim (budget_const false)
    (sumElim (budget_const true) (budget_const false)) :
      ComputableInSpace _ encKeptMotionRequest encBool
        (fun q => (encKeptMotionRequest q).length)) hq
  have hi := encRow_query_budget hr
  have hzero := budget_natIsZero (encKeptVisitInput_producingGroup_budget hi)
  have hv := budget_comp_linear keptMotionContext_inSpace (budget_prod hi hq)
  refine (budget_ite (budget_boolAnd hp hzero) (budget_const none)
    (budget_optionSome (encRow_mk_budget (encRow_task_budget hr)
      (encRow_environment_budget hr) hv))).of_enc_eq ?_
  intro x
  rcases q x with a | i | i <;> simp [Row.kept, earlierList]

private theorem replayKept_inSpace :
    ComputableInSpace (fun x : Context m × _ => x.1.replayKept x.2)
      (encPair encContext encKeptMotionRequest) encContext
      fun s => (encPair encContext encKeptMotionRequest s).length := by
  have hc := fst (encContext (m := m)) encKeptMotionRequest
  have hq := snd (encContext (m := m)) encKeptMotionRequest
  have ho := encContext_row_budget hc
  have hr := keptRow_budget (budget_optionGetD (emptyRow m) ho) hq
  refine (encContext_mk_budget (encContext_modulus_budget hc) (encContext_roof_budget hc)
    (budget_ite (budget_optionIsSome ho) hr (budget_const none))).of_enc_eq ?_
  rintro ⟨c, q⟩
  cases h : c.row <;> simp [Context.replayKept, h]

private def emptyRowCall (m : ℕ) : RowCallData m :=
  let r := emptyRow m
  ⟨r.task, 0, r.environment, 0⟩

private theorem budget_spawn {c : α → Context m} {call : α → Option (RowCallData m)}
    (hc : ComputableInSpace c enc encContext B) (hr : ComputableInSpace call enc
      (encOption encRowCallData) B)
    (hbound : (fun x => ((call x).getD (emptyRowCall m)).clock) ≼ B) :
    ComputableInSpace (fun x => {c x with row := (call x).map Row.ofCall}) enc encContext B := by
  have ha := budget_optionGetD (emptyRowCall m) hr
  have hclk := encRowCallData_clock_budget ha
  have hu := budget_comp (of_inO ComputableInO.natToUnary) hclk hbound
  have hg := budget_natSub (budget_groupCount hclk) (budget_const 1)
  have hquery := encKeptVisitInput_mk_budget hu hg (encRowCallData_port_budget ha)
  have hrow := encRow_mk_budget (encRowCallData_task_budget ha)
    (encRowCallData_environment_budget ha) hquery
  refine (encContext_mk_budget (encContext_modulus_budget hc) (encContext_roof_budget hc)
    (budget_ite (budget_optionIsSome hr) (budget_optionSome hrow) (budget_const none))).of_enc_eq ?_
  intro x
  cases call x <;> simp [Row.ofCall]

private theorem replayDescriptor_inSpace (p : EstimatorParams) (rounds N : ℕ) :
    ComputableInSpace (fun x : Context m × DescriptorTerminal.Request K =>
      x.1.replayDescriptor p rounds N x.2)
      (encPair encContext (encFinite (DescriptorTerminal.Request K))) encContext
      fun s => (encPair encContext (encFinite (DescriptorTerminal.Request K)) s).length := by
  let eq := encFinite (DescriptorTerminal.Request K)
  have hc := fst (encContext (m := m)) eq
  have hq := snd (encContext (m := m)) eq
  have hr := budget_childRow p rounds N hc hq
  have hbound : (fun x : Context m × DescriptorTerminal.Request K =>
      ((x.1.childRow p rounds N x.2).getD (emptyRowCall m)).clock) ≼
      fun s => (encPair encContext eq s).length := by
    have hrow := budget_optionGetD (emptyRow m) (encContext_row_budget hc)
    have hb := (encKeptVisitInput_budget_budget (encRow_query_budget hrow)).length_le
    simp only [encUnary_apply, List.length_replicate] at hb
    apply BigOLe.trans (.of_le ?_) hb
    rintro ⟨c, q⟩
    cases h : c.childRow p rounds N q with
    | none => simp [emptyRowCall]
    | some a =>
      cases ht : c.row with
      | none => simp [c.childRow_of_none p rounds N q ht] at h
      | some r =>
        have hdrop := c.childRow_drop p rounds N q ht h
        simpa [ht, h] using (Nat.le_of_add_right_le hdrop)
  have hspawn := budget_spawn hc hr hbound
  refine (budget_ite (budget_finite entersChild hq) hspawn
    hc).of_enc_eq ?_
  rintro ⟨c, q⟩
  cases hr : c.childRow p rounds N q <;> simp [Context.replayDescriptor, Row.ofCall, hr]

private theorem budget_contextRequest (K : ℕ) :
    ComputableInSpace (fun x : Context m × Request K => (x.1, requestRepr K x.2))
      (encPair encContext (encRequest K)) (encPair encContext (encRequestRepr K))
      fun s => (encPair encContext (encRequest K) s).length := by
  let e := encPair (encContext (m := m)) (encRequest K)
  have hrepr : ComputableInSpace (fun x : Context m × Request K => requestRepr K x.2) e
      (encRequestRepr K) (fun x => (e x).length) :=
    (snd encContext (encRequest K)).of_enc_eq fun _ => rfl
  exact budget_prod (fst encContext (encRequest K)) hrepr

/-- Replay one request using space linear in the reconstructed context and compact request.
A successful child reuses the old modulus and roof, and its unary clock fits the old clock. -/
theorem step_inSpace (p : EstimatorParams) (rounds N : ℕ) :
    ComputableInSpace (fun x : Context m × Request K => x.1.step p rounds N x.2)
      (encPair encContext (encRequest K)) encContext
      fun x => (encPair encContext (encRequest K) x).length := by
  let eCtx := encContext (m := m)
  let eRow := encFinite (RowAction K)
  let eDesc := encFinite (DescriptorTerminal.Request K)
  have hrow := budget_comp_linear (replayDescriptor_inSpace p rounds N)
    (budget_prod (fst eCtx eRow) (budget_finite (encC := eDesc)
      (fun a => match a with
        | .visit q => q
        | _ => .single .restore) (snd eCtx eRow)))
  have ha := budget_ite (budget_finite (encC := encBool) (fun a => match a with
    | .visit q => q.delegatesTerminal
    | _ => false) (snd eCtx eRow)) hrow (fst eCtx eRow)
  have hbase := budget_comp_linear (sumElimSnd replayKept_inSpace
    (sumElimSnd (replayDescriptor_inSpace p rounds N)
      (sumElimSnd ha (fst eCtx encCandidateRequest))))
    (budget_contextRequest K)
  let e := encOption encKeptMotionRequest
  have hp := optionElim (encE := e) none
    (sumElim (budget_optionSome (budget_sumInl (encC := encVisitRoute)
      (budget_optionSome (budget_id (enc := encNat) (.refl _)))))
      (budget_const (encIn := Proc.encBoundPos) none))
  have hv := sumElim
    (budget_const (encIn := encFinite CandidateEqRequest) (encB := e) none)
    (budget_optionSome (budget_sumInr (encB := encOption encNat)
      (budget_id (enc := encVisitRoute) (.refl _))))
  have ht := sumElim (budget_const (encIn := encDescriptorRetentionRequest) (encB := e) none)
    (sumElim hp hv)
  have hr := sumElim (budget_const (encIn := encKeptMotionRequest) (encB := e) none)
    (sumElim (budget_const (encIn := encFinite (DescriptorTerminal.Request K)) none)
      (sumElim (budget_const (encIn := encFinite (RowAction K)) none) ht))
  have hd := budget_comp_linear hr (budget_comp_linear (requestRepr_inSpace K)
    (snd (encContext (m := m)) (encRequest K)))
  have hk := budget_comp_linear replayKept_inSpace
    (budget_prod (fst (encContext (m := m)) (encRequest K))
      (budget_optionGetD (.inl none) hd))
  refine (budget_ite (budget_optionIsSome hd) hk hbase).of_enc_eq ?_
  rintro ⟨c, q | q | a | q | q | q | route⟩
  · rfl
  · rfl
  · cases a with
    | visit q =>
      change encContext (c.step p rounds N (.row (.visit q))) =
        encContext (if q.delegatesTerminal then c.replayDescriptor p rounds N q else c)
      cases h : q.delegatesTerminal <;> simp [Context.step, Request.onReplay, Context.replay, h]
    | _ => rfl
  · rfl
  · rcases q with _ | i | p <;> rfl
  · rfl
  · rfl

/-- The pending terminal map can be recomputed within the common register budget. -/
theorem endpointCheck_inSpace (p : EstimatorParams) (rounds N : ℕ) :
    ComputableInSpace (fun x : Context m × Request K => x.1.endpointCheck p rounds N x.2)
      (encPair encContext (encRequest K)) (encOption encDescEndpointMap)
      fun x => (encPair encContext (encRequest K) x).length := by
  let eCtx := encContext (m := m)
  let eDesc := encFinite (DescriptorTerminal.Request K)
  let eRow := encFinite (RowAction K)
  let eRead := Desc.encTerminalReadCall (m := m)
  let eMap := encOption (encDescEndpointMap (m := m))
  have hr := (budget_descriptorReads p rounds N (fst eCtx eDesc) (snd eCtx eDesc)).1
  have hp := optionElim (encE := eMap) none
    (budget_optionSome (Desc.encTerminalReadCall_endpoint_budget
      (budget_id (enc := eRead) (.refl _))))
  have hd := (budget_comp_linear hp hr).of_enc_eq (g := fun x =>
    (x.1.terminalRead p rounds N x.2).map Desc.TerminalReadCall.endpoint) fun x => by
      cases x.1.terminalRead p rounds N x.2 <;> rfl
  have ha := budget_ite (budget_finite (encC := encBool) (fun a => match a with
    | .visit _ => true
    | _ => false) (snd eCtx eRow))
    (budget_comp_linear hd (budget_prod (fst eCtx eRow) (budget_finite (encC := eDesc)
      (fun a => match a with
        | .visit q => q
        | _ => .single .restore) (snd eCtx eRow)))) (budget_const none)
  refine (budget_comp_linear (sumElimSnd (budget_const (encIn := encPair eCtx encKeptMotionRequest)
    none) (sumElimSnd hd (sumElimSnd ha (budget_const (encIn := encPair eCtx encCandidateRequest)
      none)))) (budget_contextRequest K)).of_enc_eq ?_
  rintro ⟨c, q⟩
  cases q with
  | row a => cases a <;> rfl
  | descriptor | kept | retention | candidate | compare | visit => rfl

private theorem TerminalFrame.budget_count (m walk N : ℕ)
    {q : α → KeptVisitInput} {lag : α → ℕ}
    (hq : ComputableInSpace q enc encKeptVisitInput B)
    (hlag : ComputableInSpace lag enc encNat B) :
    ComputableInSpace (fun x => count m walk N (q x) (lag x)) enc encNat B := by
  let hclock := encKeptVisitInput_budget_budget hq
  let hj := budget_natSub (encKeptVisitInput_producingGroup_budget hq) hlag
  have hslack : (fun x => dyadicSlack (groups (q x).budget) ((q x).producingGroup - lag x)) ≼
      B := by
    have hlen := hclock.length_le
    simp only [encUnary_apply, List.length_replicate] at hlen
    exact (BigOLe.of_le fun _ => dyadicSlack_groups_le _ _).trans (hlen.add (.const 1 _))
  exact budget_descCount m walk N (budget_groupSlack (budget_unaryToNat hclock) hj) hslack

private theorem TerminalFrame.budget_enterBlock (m walk N : ℕ)
    {q : α → KeptVisitInput} {lag : α → ℕ} {b : α → Bool}
    (hq : ComputableInSpace q enc encKeptVisitInput B)
    (hlag : ComputableInSpace lag enc encNat B)
    (hb : ComputableInSpace b enc encBool B) :
    ComputableInSpace (fun x => enterBlock m walk N (q x) (b x) (lag x))
      enc (Tour.encSub encTerminalFrame) B := by
  let hn := budget_count m walk N hq hlag
  let hi := budget_ite hb (budget_const 0) (budget_natSub hn (budget_const 1))
  exact budget_iteProp (budget_natLt hi hn)
    (Tour.budget_subCandidate (budget_const false) (encTerminalFrame_mk_budget hlag hi))
    (budget_const Tour.Sub.exit)

/-- Starting the search uses workspace linear in the caller's row and direction registers. -/
theorem TerminalFrame.budget_firstCandidate (m walk N : ℕ)
    {q : α → KeptVisitInput} {b : α → Bool}
    (hq : ComputableInSpace q enc encKeptVisitInput B)
    (hb : ComputableInSpace b enc encBool B) :
    ComputableInSpace (fun x => firstCandidate m walk N (q x) (b x))
      enc (Tour.encSub encTerminalFrame) B :=
  budget_enterBlock m walk N hq
    (budget_ite hb (budget_const 0) (encKeptVisitInput_producingGroup_budget hq)) hb

/-- Each advance computes only the relevant group's count and one binary record. -/
theorem TerminalFrame.budget_nextCandidate (m walk N : ℕ)
    {q : α → KeptVisitInput} {b : α → Bool} {f : α → TerminalFrame}
    (hq : ComputableInSpace q enc encKeptVisitInput B)
    (hb : ComputableInSpace b enc encBool B)
    (hf : ComputableInSpace f enc encTerminalFrame B) :
    ComputableInSpace (fun x => nextCandidate m walk N (q x) (b x) (f x))
      enc (Tour.encSub encTerminalFrame) B := by
  let hlag := encTerminalFrame_groupLag_budget hf
  let hi := encTerminalFrame_descriptor_budget hf
  let hnext := budget_natSucc hi
  let hprev := budget_natSub hi (budget_const 1)
  let hexit := budget_const (encIn := enc) (encB := Tour.encSub encTerminalFrame)
    (Bs := B) Tour.Sub.exit
  exact budget_ite hb
    (budget_iteProp (budget_natLt hnext (budget_count m walk N hq hlag))
      (Tour.budget_subCandidate (budget_const false) (encTerminalFrame_mk_budget hlag hnext))
      (budget_iteProp (budget_natLt hlag (encKeptVisitInput_producingGroup_budget hq))
        (budget_enterBlock m walk N hq (budget_natSucc hlag) (budget_const true)) hexit))
    (budget_iteProp (budget_natLt (budget_const 0) hi)
      (Tour.budget_subCandidate (budget_const false) (encTerminalFrame_mk_budget hlag hprev))
      (budget_iteProp (budget_natLt (budget_const 0) hlag)
        (budget_enterBlock m walk N hq (budget_natSub hlag (budget_const 1))
          (budget_const false)) hexit))

private theorem TerminalFrame.budget_owner (p : EstimatorParams) (N : ℕ)
    {f : α → TerminalFrame} {c : α → Context m}
    (hf : ComputableInSpace f enc encTerminalFrame B)
    (hc : ComputableInSpace c enc encContext B) :
    ComputableInSpace (fun x => (f x).owner p N (c x)) enc (encOption encContext) B := by
  let hr := encContext_row_budget hc
  let hrow := budget_optionGetD (emptyRow m) hr
  let hq := encRow_query_budget hrow
  let hclock := encKeptVisitInput_budget_budget hq
  let hgroup := encKeptVisitInput_producingGroup_budget hq
  let hlag := encTerminalFrame_groupLag_budget hf
  let hindex := encTerminalFrame_descriptor_budget hf
  let hj := budget_natSub hgroup hlag
  let hcount := budget_count m p.walk N hq hlag
  let hvalid := budget_boolAnd (budget_optionIsSome hr)
    (budget_boolAnd (budget_natLe hlag hgroup) (budget_natLt hindex hcount))
  let hselected := encRow_mk_budget (encRow_task_budget hrow)
    (encRow_environment_budget hrow) (encKeptVisitInput_mk_budget hclock hj hindex)
  let hctx := encContext_mk_budget (encContext_modulus_budget hc)
    (encContext_roof_budget hc) (budget_optionSome hselected)
  refine (budget_ite hvalid (budget_optionSome hctx) (budget_const none)).of_enc_eq ?_
  intro x
  cases h : (c x).row <;> simp [TerminalFrame.owner, TerminalFrame.ownerRow, TerminalFrame.slack, h]
  rfl

/-- Terminal replay fits the budget for the caller's context and the encoded record,
without a saved copy of the child task or environment. -/
theorem TerminalFrame.budget_read (p : EstimatorParams) (rounds N : ℕ)
    {f : α → TerminalFrame} {c : α → Context m}
    (hf : ComputableInSpace f enc encTerminalFrame B)
    (hc : ComputableInSpace c enc encContext B) :
    ComputableInSpace (fun x => (f x).read p rounds N (c x)) enc
      (encOption Desc.encTerminalReadCall) B := by
  let ho := TerminalFrame.budget_owner p N hf hc
  let hk := budget_comp_linear (DescriptorTerminal.kindAt_inSpace m)
    (encTerminalFrame_descriptor_budget hf)
  let hq := budget_finite (encC := encFinite (DescriptorTerminal.Request 0))
    DescriptorTerminal.Kind.terminalRequest
    (budget_optionGetD .single hk)
  let hread := (budget_descriptorReads p rounds N (budget_optionGetD ⟨0, 0, none⟩ ho) hq).1
  refine (budget_ite (budget_boolAnd (budget_optionIsSome ho) (budget_optionIsSome hk))
    hread (budget_const none)).of_enc_eq ?_
  intro x
  cases ho' : (f x).owner p N (c x) <;> cases hk' : DescriptorTerminal.kindAt m (f x).descriptor <;>
    simp [TerminalFrame.read, ho', hk']

section SourceSpace

variable {f : α → TerminalFrame} {parent : α → Context m}
  {forward : α → Bool} {x : α → ℕ}

private noncomputable abbrev encSourceOwner :
    Context m × Row m ↪ List Bool := encPair encContext encRow

private theorem TerminalFrame.budget_sourceOwner (p : EstimatorParams) (rounds N : ℕ)
    (hf : ComputableInSpace f enc encTerminalFrame B)
    (hp : ComputableInSpace parent enc encContext B) :
    ComputableInSpace (fun x => (f x).sourceOwner p rounds N (parent x))
      enc (encOption encSourceOwner) B := by
  have hc := TerminalFrame.budget_owner p N hf hp
  have hctx := budget_optionGetD ⟨0, 0, none⟩ hc
  have hrow := encContext_row_budget hctx
  have hr := budget_optionGetD (emptyRow m) hrow
  have hready := budget_optionIsSome (TerminalFrame.budget_read p rounds N hf hp)
  refine (budget_ite (budget_boolAnd hready
    (budget_boolAnd (budget_optionIsSome hc) (budget_optionIsSome hrow)))
    (budget_optionSome (budget_prod hctx hr)) (budget_const none)).of_enc_eq ?_
  intro a
  cases h : (f a).read p rounds N (parent a)
  · simp [sourceOwner, h]
  · cases h' : (f a).owner p N (parent a)
    · simp [sourceOwner, h, h']
    · rename_i c
      cases h'' : c.row <;> simp [sourceOwner, h, h', h'']

/-- The complete local source step, including terminal replay and validity tests, fits
the common register budget. -/
theorem TerminalFrame.budget_directSourceMotion (p : EstimatorParams) (rounds N : ℕ)
    (hf : ComputableInSpace f enc encTerminalFrame B)
    (hp : ComputableInSpace parent enc encContext B)
    (hb : ComputableInSpace forward enc encBool B) (hx : ComputableInSpace x enc encNat B) :
    ComputableInSpace (fun a => (f a).directSourceMotion p rounds N (parent a) (forward a) (x a))
      enc encCopyMove B := by
  have hs := TerminalFrame.budget_sourceOwner p rounds N hf hp
  have howner := budget_optionGetD (⟨0, 0, none⟩, emptyRow m) hs
  have hr := howner.snd'
  have hq := encRow_query_budget hr
  have hM := budget_unaryToNat (encKeptVisitInput_budget_budget hq)
  have hd := budget_comp_linear KeptVisitInput.slack_space hq
  have hsize := rowContribution_slack hr
  have hD := budget_descOfNat m (budget_const N) hd (encKeptVisitInput_ordinal_budget hq)
  have hτ := encRow_task_budget hr
  have hP := encContext_modulus_budget howner.fst'
  have hσ := encRow_environment_budget hr
  have hroof := encContext_roof_budget howner.fst'
  have hentry := Desc.budget_directSourceEntry p rounds N hD hτ hM hd hsize hP hσ hx hroof
  have hreturn := Desc.budget_directSourceReturn p rounds N hD hτ hM hd hsize hP hσ hx hroof
  have hproduct := budget_finite (encC := encBool) (fun k : DescKind (Fin (m + 1)) =>
    decide (k = .product)) (encDesc_kind_budget hD)
  refine (budget_ite (budget_boolAnd (budget_optionIsSome hs) (budget_boolNot hproduct))
    (budget_ite hb hentry hreturn) (budget_prod (budget_const false) hx)).of_enc_eq ?_
  intro a
  cases h : (f a).sourceOwner p rounds N (parent a) with
  | none => simp [directSourceMotion, h]
  | some data =>
    obtain ⟨owner, r⟩ := data
    by_cases hk : (Desc.ofNat m N (dyadicSlack (groups r.query.budget) r.query.producingGroup)
        r.query.ordinal).kind = .product <;>
      simp [directSourceMotion, h, Row.slack, KeptVisitInput.slack, hk]

/-- Recompute the left child and its outgoing port without moving the cursor. -/
theorem TerminalFrame.budget_sourceFirstRead (p : EstimatorParams) (rounds N : ℕ)
    (hf : ComputableInSpace f enc encTerminalFrame B)
    (hp : ComputableInSpace parent enc encContext B) :
    ComputableInSpace (fun a => (f a).sourceFirstRead p rounds N (parent a))
      enc (encOption encRowCallData) B := by
  have hs := TerminalFrame.budget_sourceOwner p rounds N hf hp
  have howner := budget_optionGetD (⟨0, 0, none⟩, emptyRow m) hs
  have hfirst := (budget_descriptorReads p rounds N howner.fst'
    (budget_const (encB := encFinite (DescriptorTerminal.Request 0)) (.product .left))).2
  refine (budget_ite (budget_optionIsSome hs) hfirst (budget_const none)).of_enc_eq ?_
  intro a
  cases h : (f a).sourceOwner p rounds N (parent a) <;> simp [sourceFirstRead, h]


/-- Test the selected end of a paired move using only replayed registers and the live cursor. -/
theorem TerminalFrame.budget_pairedSourceGuard (p : EstimatorParams) (rounds N : ℕ)
    (hf : ComputableInSpace f enc encTerminalFrame B)
    (hp : ComputableInSpace parent enc encContext B)
    (hb : ComputableInSpace forward enc encBool B) (hx : ComputableInSpace x enc encNat B) :
    ComputableInSpace (fun a =>
      (f a).pairedSourceGuard p rounds N (parent a) (forward a) (x a)) enc encBool B := by
  have hs := TerminalFrame.budget_sourceOwner p rounds N hf hp
  have howner := budget_optionGetD (⟨0, 0, none⟩, emptyRow m) hs
  have hr := howner.snd'
  have hq := encRow_query_budget hr
  have hM := budget_unaryToNat (encKeptVisitInput_budget_budget hq)
  have hd := budget_comp_linear KeptVisitInput.slack_space hq
  have hD := budget_descOfNat m (budget_const N) hd (encKeptVisitInput_ordinal_budget hq)
  have hleft := TerminalFrame.budget_sourceFirstRead p rounds N hf hp
  have hcall := budget_optionGetD (emptyRowCall m) hleft
  have hP := encContext_modulus_budget howner.fst'
  have hsource := budget_boolAnd (budget_natLt hx hP)
    (Desc.budget_productVisitSource p hD (encRow_task_budget hr) hM hd
      (rowContribution_slack hr) hP (encRow_environment_budget hr) hx
      (encContext_roof_budget howner.fst'))
  have hmid := budget_acceptsMidpoint hcall hP hx
  refine (budget_ite (budget_optionIsSome hleft) (budget_ite hb hsource hmid)
    (budget_const false)).of_enc_eq ?_
  intro a
  cases h : (f a).sourceOwner p rounds N (parent a) with
  | none => simp [pairedSourceGuard, sourceFirstRead, h]
  | some d =>
    obtain ⟨owner, r⟩ := d
    cases hrow : owner.firstRead p rounds N <;>
      simp [pairedSourceGuard, sourceFirstRead, h, hrow, Row.slack, KeptVisitInput.slack]

end SourceSpace

/-- Both directions of terminal completion fit the common register budget. The inverse
replays the guessed record and then tests the live target before changing the cursor. -/
theorem TerminalFrame.budget_pop_unpop (p : EstimatorParams) (rounds N : ℕ)
    {f : α → TerminalFrame} {c : α → Context m} {v : α → ℕ}
    (hf : ComputableInSpace f enc encTerminalFrame B)
    (hc : ComputableInSpace c enc encContext B) (hv : ComputableInSpace v enc encNat B) :
    ComputableInSpace (fun x => (f x).pop p rounds N (c x) (v x)) enc (encOption encNat) B ∧
      ComputableInSpace (fun x => (f x).unpop p rounds N (c x) (v x)) enc (encOption encNat) B := by
  let hr := TerminalFrame.budget_read p rounds N hf hc
  let empty : Desc.TerminalReadCall m :=
    ⟨emptyRowCall m, ⟨0, (emptyRow m).task.frame, 0, [], (emptyRow m).environment, none⟩⟩
  let hm := Desc.encTerminalReadCall_endpoint_budget (budget_optionGetD empty hr)
  let hmod := encDescEndpointMap_modulus_budget hm
  let hforward := DescEndpointMap.budget_resolve hm hv
  refine ⟨?_, ?_⟩
  · have hfilt := budget_boolAnd (budget_optionIsSome hr)
      (budget_natLt (budget_optionGetD 0 hforward) hmod)
    refine (budget_ite hfilt hforward (budget_const none)).of_enc_eq ?_
    intro x
    cases h : (f x).read p rounds N (c x) with
    | none => simp [TerminalFrame.pop, h]
    | some r =>
      cases h' : r.endpoint.resolve (v x) <;> simp [TerminalFrame.pop, h, h', Option.filter_some]
  · refine (budget_ite (budget_optionIsSome hr) (DescEndpointMap.budget_unresolve hm hv)
      (budget_const none)).of_enc_eq ?_
    intro x
    cases h : (f x).read p rounds N (c x) <;> simp [TerminalFrame.unpop, h]


private theorem TerminalFrame.replayStep_inSpace (p : EstimatorParams) (rounds N : ℕ) :
    let e := encPair (encOption (encContext (m := m))) encTerminalFrame
    ComputableInSpace (fun x => replayStep p rounds N x.2 x.1) e (encOption encContext)
      (fun x => (e x).length) := by
  let e := encPair (encOption (encContext (m := m))) encTerminalFrame
  have hr := budget_id (enc := e) (.refl _)
  let parent := budget_optionGetD ⟨0, 0, none⟩ hr.fst'
  let read := budget_read p rounds N hr.snd' parent
  let eRead := Desc.encTerminalReadCall (m := m)
  have hmap := optionElim (encA := eRead) (encE := encOption encRowCallData) none
    (budget_optionSome (Desc.encTerminalReadCall_row_budget (budget_id (enc := eRead) (.refl _))))
  let hcall := (budget_comp_linear hmap read).of_enc_eq
    (g := fun x => (x.2.read p rounds N (x.1.getD ⟨0, 0, none⟩)).map Desc.TerminalReadCall.row)
    (fun x => by cases x.2.read p rounds N (x.1.getD ⟨0, 0, none⟩) <;> rfl)
  have hbound : (fun x : Option (Context m) × TerminalFrame =>
      (((x.2.read p rounds N (x.1.getD ⟨0, 0, none⟩)).map
        Desc.TerminalReadCall.row).getD (emptyRowCall m)).clock) ≼
      fun x => (e x).length := by
    have hrow := budget_optionGetD (emptyRow m) (encContext_row_budget parent)
    have hbudget := (encKeptVisitInput_budget_budget (encRow_query_budget hrow)).length_le
    simp only [encUnary_apply, List.length_replicate] at hbudget
    apply BigOLe.trans (.of_le ?_) hbudget
    intro x
    let ctx := x.1.getD ⟨0, 0, none⟩
    change (((x.2.read p rounds N ctx).map Desc.TerminalReadCall.row).getD (emptyRowCall m)).clock
      ≤ (ctx.row.getD (emptyRow m)).query.budget
    cases hp : x.2.read p rounds N ctx with
    | none => simp [emptyRowCall]
    | some call =>
      cases hc : ctx.row with
      | none => simp [TerminalFrame.read, TerminalFrame.owner, hc] at hp
      | some r =>
        simpa only [hp, hc, Option.map_some, Option.getD_some] using
          Nat.le_of_add_right_le (TerminalFrame.read_spec p rounds N hc hp).2.2
  have hspawn := budget_spawn parent hcall hbound
  refine (budget_ite (budget_boolAnd (budget_optionIsSome hr.fst') (budget_optionIsSome read))
    (budget_optionSome hspawn) (budget_const none)).of_enc_eq ?_
  rintro ⟨c, f⟩
  cases c with
  | none => rfl
  | some ctx =>
    cases h : f.read p rounds N ctx <;> simp [replayStep, h]

end Space

/-! ### Common evaluator -/

private noncomputable abbrev contextProc (m l K N b ηBits : ℕ) (k : Kind) :=
  proc Context.query (budget_query (budget_id (enc := encContext (m := m)) (.refl _)))
    m l K N b ηBits k

/-- The native controllers with the row query extracted from reconstructed registers. -/
noncomputable def controller (m l K N b ηBits : ℕ) (k : Kind) :
    RawProc (encContext (m := m)) (encRequest K) (encReply K) (encReply K) :=
  (contextProc m l K N b ηBits k).raw

/-- A suspended retained-list scan saves the same frame and underlying request as the
bounded selection procedure. The surrounding controller adds just its request tag. -/
theorem selection_saves {m l K N b ηBits : ℕ} {c : Context m}
    {z : (controller m l K N b ηBits .selectKept).Z} {req : Request K}
    (h : (controller m l K N b ηBits .selectKept).Saves c z req) :
    ∃ p q z', c.query = some p ∧ req = .kept q ∧
      (descriptorKeptMotionProc m l K N).Saves p z' q ∧
      (descriptorKeptMotionProc m l K N).enc z' =
        (controller m l K N b ηBits .selectKept).enc z := by
  change (if c.query.isSome then
    ∃ q, (descriptorKeptMotionProc m l K N).Saves (c.query.getD ⟨0, 0, 0⟩) z q ∧
      req = .kept q else False) at h
  cases he : c.query with
  | none => simp [he] at h
  | some p =>
    simp only [he, Option.isSome_some, ↓reduceIte, Option.getD_some] at h
    obtain ⟨q, hs, hq⟩ := h
    exact ⟨p, q, z, rfl, hq, hs, rfl⟩

/-- A suspended retention scan uses the reconstructed candidate and saves the original
comparison frame. Its request carries only the representative tag or operand and place. -/
theorem retention_saves {m l K N b ηBits : ℕ} {c : Context m}
    {z : (controller m l K N b ηBits .retain).Z} {req : Request K}
    (h : (controller m l K N b ηBits .retain).Saves c z req) :
    ∃ p q z', c.query = some p ∧ p.validCandidate m l K N = true ∧ req = .retention q ∧
      (descriptorRetentionProc b ηBits).Saves p z' q ∧
      (descriptorRetentionProc b ηBits).enc z' = (controller m l K N b ηBits .retain).enc z := by
  change (if c.query.elim false (KeptVisitInput.validCandidate m l K N) then
    ∃ q, (descriptorRetentionProc b ηBits).Saves (c.query.getD ⟨0, 0, 0⟩) z q ∧
      req = .retention q else False) at h
  cases he : c.query with
  | none => simp [he] at h
  | some p =>
    cases hv : p.validCandidate m l K N
    · simp [he, hv] at h
    · simp only [he, Option.elim_some, hv, ↓reduceIte, Option.getD_some] at h
      obtain ⟨q, hs, hq⟩ := h
      exact ⟨p, q, z, rfl, hv, hq, hs, rfl⟩

/-- The retained frame and the complete tagged request fit in linear group slack,
including the stack delimiter. -/
theorem retention_charge (m l K N b ηBits : ℕ) :
    ∃ C : ℕ, ∀ {c : Context m} {z : (controller m l K N b ηBits .retain).Z} {req : Request K},
      (controller m l K N b ηBits .retain).Saves c z req →
      ((controller m l K N b ηBits .retain).enc z).length + (encRequest K req).length + 1 ≤
        C * (c.query.map KeptVisitInput.slack).getD 0 := by
  obtain ⟨C, hC⟩ := descriptorRetentionProc_saves b ηBits
  refine ⟨C + 4, fun {c z req} h => ?_⟩
  obtain ⟨p, q, frame, hp, _, rfl, hs, he⟩ := retention_saves h
  have hlen : (encRequest K (.retention q)).length =
      (encDescriptorRetentionRequest q).length + 4 := by
    change (encRequestRepr K (.inr (.inr (.inr (.inl q))))).length = _
    simp only [encRequestRepr, encRowOrCandidate, encCandidateRequest, encSum_inr, encSum_inl,
      List.length_cons]
  have hbase := (hC hs).2
  rw [← he, hlen, hp, Option.map_some, Option.getD_some, Nat.add_mul]
  have hd := p.slack_pos
  have htags := Nat.le_mul_of_pos_right 4 hd
  omega

open Classical in
/-- The native retention controller performs the guarded comparison and restores the
shared state. A failed representative test requires no digit calls. -/
theorem retention_runs {State : Type} {m l K N b ηBits : ℕ} {c : Context m}
    {p : KeptVisitInput} (hp : c.query = some p) (hv : p.validCandidate m l K N = true)
    (read : Request K → State → Reply K × State) (s : State)
    (representative : Bool) (size cutoff : ℕ → Dig)
    (hrep : read (.retention (.inl ())) s = (.inl (.inr (.inr representative)), s))
    (hsize : representative → ∀ j ≤ retentionPlace (b + 2) 6 ηBits p.slack,
      read (.retention (.inr (some (0, j)))) s = (.inr (size j), s))
    (hcutoff : representative → ∀ j ≤ retentionPlace (b + 2) 6 ηBits p.slack,
      read (.retention (.inr (some (1, j)))) s = (.inr (cutoff j), s))
    (hn : (read (.retention (.inr none)) s).2 = s) :
    let k := controller m l K N b ηBits .retain
    let t := retentionPlace (b + 2) 6 ηBits p.slack
    k.RunsTo c read (k.start c, none) s
      (.inl (.inr (.inr (retentionDecision t representative size cutoff))), s) := by
  let k := proc Context.query
    (budget_query (budget_id (enc := encContext (m := m)) (.refl _))) m l K N b ηBits .retain
  let t := retentionPlace (b + 2) 6 ηBits p.slack
  let bit := retentionDecision t representative size cutoff
  let oracle q := read (Request.retention q)
  let decoded q state := let r := oracle q state; (Sum.map replyBit id r.1, r.2)
  let scan := (descriptorRetentionProc b ηBits).mapAns (Sum.map replyBit id)
    (retentionReply_space K)
  have hrun := run_descriptorRetentionProc b ηBits p decoded s representative size cutoff
    (by simp [decoded, oracle, hrep, replyBit])
    (fun hr i hi => by simp [decoded, oracle, hsize hr i hi])
    (fun hr i hi => by simp [decoded, oracle, hcutoff hr i hi]) hn
  have hscript : (k.script c).run read s = (.inl (terminal bit), s) := by
    dsimp only [k, proc, retentionProc, guardCandidate]
    rw [Proc.run_guard]
    simp only [hp, Option.elim_some, hv, ↓reduceIte]
    change (Script.mapAsk Request.retention
      ((scan.script (c.query.getD ⟨0, 0, 0⟩)).bind fun b =>
        Script.ret (.inl (terminal b) : Reply K))).run read s = _
    simp only [hp, Option.getD_some]
    rw [Proc.run_mapAsk Request.retention _ (oracle := oracle) (fun _ _ => rfl)]
    rw [Script.run_bind]
    have hs : (scan.script p).run oracle s = (bit, s) :=
      (Proc.run_mapAns _ (retentionReply_space K) (oracle := decoded)
        (fun _ _ => rfl) p s).trans hrun
    rw [hs]
    rfl
  have hs := k.runsTo_raw c read s
  rw [hscript] at hs
  exact hs

/-- A malformed candidate or missing row returns failure before any representative or digit
request. -/
theorem retention_rejects {State : Type} {m l K N b ηBits : ℕ} {c : Context m}
    (h : c.query.elim false (KeptVisitInput.validCandidate m l K N) = false)
    (read : Request K → State → Reply K × State) (s : State) :
    let k := controller m l K N b ηBits .retain
    k.RunsTo c read (k.start c, none) s (.inl (.inr (.inr false)), s) := by
  refine RawProc.RunsTo.ret ?_
  simp [controller, contextProc, proc, retentionProc, guardCandidate, Proc.raw, Proc.guard,
    h, terminal]

/-- The representative scan stays in the current group. Its comparisons, when present,
address candidates strictly earlier than the active one. -/
theorem representative_charge (m l K N b ηBits : ℕ) :
    ∃ C : ℕ, ∀ {c : Context m} {z : (controller m l K N b ηBits .representative).Z}
      {req : Request K}, (controller m l K N b ηBits .representative).Saves c z req →
      ∃ p, c.query = some p ∧
        (req = .candidate none ∨ req = .candidate (some (.inl p.ordinal)) ∨
          ∃ i < p.ordinal, req = .candidate (some (.inr (p.ordinal, i)))) ∧
        ((controller m l K N b ηBits .representative).enc z).length +
          (encRequest K req).length + 1 ≤ C * p.slack := by
  obtain ⟨C, hC⟩ := descriptorRepProc_saves m l K N
  refine ⟨C + 5, fun {c z req} h => ?_⟩
  change (if c.query.elim false (KeptVisitInput.validCandidate m l K N) then
    ∃ q, descriptorRepProc.Saves (c.query.getD ⟨0, 0, 0⟩).ordinal z q ∧
      req = .candidate q else False) at h
  cases hp : c.query with
  | none => simp [hp] at h
  | some p =>
    by_cases hv : p.validCandidate m l K N = true
    · simp only [hp, Option.elim_some, hv, ↓reduceIte, Option.getD_some] at h
      obtain ⟨q, hs, rfl⟩ := h
      obtain ⟨hg, hi⟩ := (p.validCandidate_iff m l K N).mp hv
      obtain ⟨hq, hlen⟩ := hC hg hi hs
      have hframe : (descriptorRepProc.enc z).length + (encDescriptorRepRequest q).length + 1 ≤
          C * p.slack := hlen
      have htag : (encRequest K (.candidate q)).length =
          (encDescriptorRepRequest q).length + 5 := by
        change (encRequestRepr K (.inr (.inr (.inr (.inr (.inl q)))))).length = _
        simp only [encRequestRepr, encRowOrCandidate, encCandidateRequest, encCandidateProbe,
          encSum_inr, encSum_inl, List.length_cons]
      refine ⟨p, rfl, ?_, ?_⟩
      · rcases hq with rfl | rfl | ⟨i, hi, rfl⟩
        · exact .inl rfl
        · exact .inr (.inl rfl)
        · exact .inr (.inr ⟨i, hi, rfl⟩)
      · change (descriptorRepProc.enc z).length + (encRequest K (.candidate q)).length + 1 ≤ _
        rw [htag, Nat.add_mul]
        have htags := Nat.le_mul_of_pos_right 5 p.slack_pos
        omega
    · simp [hp, hv] at h

open Classical in
/-- Given restoring endpoint checks, the native representative controller returns the first
candidate at each endpoint. Its answer is the representative bit consumed by retention. -/
theorem representative_runs {State ι : Type} {m l K N b ηBits : ℕ} {c : Context m}
    {p : KeptVisitInput} (hp : c.query = some p) (hv : p.validCandidate m l K N = true)
    (read : Request K → State → Reply K × State) (s : State) (positions : ℕ → Option ι)
    (hn : (read (.candidate none) s).2 = s)
    (hvalid : read (.candidate (some (.inl p.ordinal))) s =
      (comparisonReply ((positions p.ordinal).isSome, 0), s))
    (heq : ∀ i < p.ordinal, read (.candidate (some (.inr (p.ordinal, i)))) s =
      (.inl (.inr (.inr (decide (positions i ≠ none ∧ positions i = positions p.ordinal)))), s)) :
    let k := controller m l K N b ηBits .representative
    k.RunsTo c read (k.start c, none) s
      (.inl (.inr (.inr (decide (IsRep positions p.ordinal)))), s) := by
  let k := proc Context.query
    (budget_query (budget_id (enc := encContext (m := m)) (.refl _)))
      m l K N b ηBits .representative
  let oracle q := read (Request.candidate q)
  let decoded q state := let r := oracle q state; (boolReply r.1, r.2)
  let scan := descriptorRepProc.mapAns boolReply (boolReply_space K)
  have hr := run_descriptorRepProc positions p.ordinal decoded s hn
    (by simp only [decoded, oracle, hvalid, boolReply_comparisonReply])
    (fun i hi => by simp [decoded, oracle, heq i hi, boolReply, comparisonAnswer, replyBit])
  have hscript : (k.script c).run read s =
      (.inl (terminal (decide (IsRep positions p.ordinal))), s) := by
    dsimp only [k, proc, representativeProc, guardCandidate]
    rw [Proc.run_guard]
    simp only [hp, Option.elim_some, hv, ↓reduceIte]
    change (Script.mapAsk Request.candidate
      ((scan.script (c.query.getD ⟨0, 0, 0⟩).ordinal).bind fun b =>
        Script.ret (.inl (terminal b) : Reply K))).run read s = _
    simp only [hp, Option.getD_some]
    rw [Proc.run_mapAsk Request.candidate _ (oracle := oracle) (fun _ _ => rfl), Script.run_bind]
    have hs : (scan.script p.ordinal).run oracle s = (decide (IsRep positions p.ordinal), s) :=
      (Proc.run_mapAns _ (boolReply_space K) (oracle := decoded)
        (fun _ _ => rfl) p.ordinal s).trans hr
    rw [hs]
    rfl
  have hs := k.runsTo_raw c read s
  rw [hscript] at hs
  exact hs

/-- A comparison suspends only finite control and one endpoint request. The candidate pair is
already stored in the caller's request. -/
theorem comparison_charge {m l K N b ηBits : ℕ} {c : Context m}
    {z : (controller m l K N b ηBits .compare).Z} {req : Request K}
    (h : (controller m l K N b ηBits .compare).Saves c z req) :
    ((controller m l K N b ηBits .compare).enc z).length + (encRequest K req).length + 1 ≤
      312 + Nat.card CandidateEqRequest := by
  change (if c.query.elim false (KeptVisitInput.validCandidate m l K N) then
    ∃ q, candidateEqProc.Saves () z q ∧ req = .compare q else False) at h
  split at h
  · obtain ⟨q, hsave, rfl⟩ := h
    have hframe := length_candidateEqProc_le hsave
    have hreq := (length_encFinite_lt q).le
    change (candidateEqProc.enc z).length + (encRequestRepr K
      (.inr (.inr (.inr (.inr (.inr (.inl q))))))).length + 1 ≤ _
    simp only [encRequestRepr, encRowOrCandidate, encCandidateRequest, encCandidateProbe,
      encComparisonOrVisit, encSum_inr, encSum_inl, List.length_cons]
    omega
  · exact h.elim

/-- The native comparison has the same result and shared state as the catalytic script when
its endpoint requests implement the script's oracle. -/
theorem comparison_runs {State : Type} {m l K N b ηBits : ℕ} {c : Context m}
    {p : KeptVisitInput} (hp : c.query = some p) (hv : p.validCandidate m l K N = true)
    (read : Request K → State → Reply K × State)
    (oracle : CandidateEqRequest → State → (Bool × ZMod 2) × State)
    (hread : ∀ q s, let reply := read (.compare q) s
      (comparisonAnswer reply.1, reply.2) = oracle q s)
    (s t : State) (bit : Bool) (hr : (candidateEqProc.script ()).run oracle s = (bit, t)) :
    let k := controller m l K N b ηBits .compare
    k.RunsTo c read (k.start c, none) s (.inl (.inr (.inr bit)), t) := by
  let k := proc Context.query
    (budget_query (budget_id (enc := encContext (m := m)) (.refl _)))
      m l K N b ηBits .compare
  let calls q state := read (.compare q) state
  let mapped := candidateEqProc.mapAns comparisonAnswer (comparisonAnswer_space K)
  have hscript : (k.script c).run read s = (.inl (terminal bit), t) := by
    dsimp only [k, proc, comparisonProc, guardCandidate]
    rw [Proc.run_guard]
    simp only [hp, Option.elim_some, hv, ↓reduceIte]
    change (Script.mapAsk Request.compare
      ((mapped.script ()).bind fun b => Script.ret (.inl (terminal b) : Reply K))).run read s = _
    rw [Proc.run_mapAsk Request.compare _ (oracle := calls) (fun _ _ => rfl), Script.run_bind]
    rw [(Proc.run_mapAns _ (comparisonAnswer_space K) (oracle := oracle) hread () s).trans hr]
    rfl
  have hs := k.runsTo_raw c read s
  rw [hscript] at hs
  exact hs

/-- The native candidate dispatcher runs the route of an in-range candidate. A rejected
candidate returns an absent reply without invoking the route oracle. -/
theorem candidateVisit_runs {State : Type} {m l K N b ηBits : ℕ} {c : Context m}
    {p : KeptVisitInput} (hp : c.query = some p)
    (read : Request K → State → Reply K × State)
    (oracle : (ℕ ⊕ ℕ) → State → (Bool × ZMod 2) × State)
    (hread : ∀ route s, let reply := read (.visit route) s
      (comparisonAnswer reply.1, reply.2) = oracle route s) (s : State) :
    let k := controller m l K N b ηBits .visitCandidate
    let r := if p.validCandidate m l K N then
      oracle (descriptorCandidateRoute K (groups p.budget) p.producingGroup p.ordinal) s
      else ((false, 0), s)
    k.RunsTo c read (k.start c, none) s (comparisonReply r.1, r.2) := by
  let k := proc Context.query
    (budget_query (budget_id (enc := encContext (m := m)) (.refl _)))
      m l K N b ηBits .visitCandidate
  let calls route state := read (.visit route) state
  let source := descriptorCandidateRouteProc m l K N
  let r := if p.validCandidate m l K N then
    oracle (descriptorCandidateRoute K (groups p.budget) p.producingGroup p.ordinal) s
    else ((false, 0), s)
  have hscript : (k.script c).run read s = (comparisonReply r.1, r.2) := by
    dsimp only [k, proc, candidateVisitProc]
    rw [Proc.run_guard]
    simp only [hp, Option.isSome_some, ↓reduceIte]
    change (Script.mapAsk Request.visit
      ((liftComparison source).script (c.query.getD ⟨0, 0, 0⟩))).run read s = _
    simp only [hp, Option.getD_some]
    rw [Proc.run_mapAsk Request.visit _ (oracle := calls) (fun _ _ => rfl)]
    rw [run_liftComparison source calls oracle hread, run_descriptorCandidateRouteProc]
  have hs := k.runsTo_raw c read s
  rw [hscript] at hs
  exact hs

/-- Candidate dispatch charges its tagged route, local frame and delimiter to the current
producing group. -/
theorem candidateVisit_charge (m l K N b ηBits : ℕ) :
    ∃ C : ℕ, ∀ {c : Context m} {z : (controller m l K N b ηBits .visitCandidate).Z}
      {req : Request K}, (controller m l K N b ηBits .visitCandidate).Saves c z req →
      ((controller m l K N b ηBits .visitCandidate).enc z).length + (encRequest K req).length +
        1 ≤ C * (c.query.map KeptVisitInput.slack).getD 0 := by
  obtain ⟨C, hC⟩ := descriptorCandidateRouteProc_saves m l K N
  refine ⟨C + 6, fun {c z req} h => ?_⟩
  change (if c.query.isSome then
    ∃ r, (descriptorCandidateRouteProc m l K N).Saves (c.query.getD ⟨0, 0, 0⟩) z r ∧
      req = .visit r else False) at h
  cases hp : c.query with
  | none => simp [hp] at h
  | some p =>
    simp only [hp, Option.isSome_some, Option.getD_some, ↓reduceIte] at h
    obtain ⟨r, hr, rfl⟩ := h
    have hb := (hC hr).2
    have ht := Nat.le_mul_of_pos_right 6 p.slack_pos
    change ((descriptorCandidateRouteProc m l K N).enc z).length + (encRequestRepr K
      (.inr (.inr (.inr (.inr (.inr (.inr r))))))).length + 1 ≤ _
    simp only [Option.map_some, Option.getD_some, encRequestRepr, encRowOrCandidate,
      encCandidateRequest, encCandidateProbe, encComparisonOrVisit, encVisitRoute, encSum_inr,
      List.length_cons, Nat.add_mul]
    omega

open Classical in
/-- The native list visitor scans in the earlier group. The tests restore shared state,
then the selected candidate visit supplies the full presence and catalytic reply. -/
theorem listVisit_runs {State : Type} {m l K N b ηBits : ℕ} {c : Context m}
    {p : KeptVisitInput} (hp : c.query = some p)
    (read : Request K → State → Reply K × State)
    (s : State) (keep : ℕ → Bool)
    (hn : (read (.kept (.inl none)) s).2 = s)
    (hk : ∀ i < descriptorCandidateCount m l K N (groups p.budget) p.producingGroup,
      read (.kept (.inl (some i))) s = (.inl (.inr (.inr (keep i))), s))
    (oracle : ℕ → State → (Bool × ZMod 2) × State)
    (hread :
      let bound := descriptorCandidateCount m l K N (groups p.budget) p.producingGroup
      ∀ i, nthCand bound (fun i => keep i = true) p.ordinal = some i →
        read (.candidate (some (.inl i))) s =
          (comparisonReply (oracle i s).1, (oracle i s).2)) :
    let k := controller m l K N b ηBits .visitList
    let bound := descriptorCandidateCount m l K N (groups p.budget) p.producingGroup
    let r := (nthCand bound (fun i => keep i = true) p.ordinal).elim ((false, 0), s)
      (oracle · s)
    k.RunsTo c read (k.start c, none) s (comparisonReply r.1, r.2) := by
  let k := proc Context.query
    (budget_query (budget_id (enc := encContext (m := m)) (.refl _)))
      m l K N b ηBits .visitList
  let calls q state := read (listVisitAsk q) state
  let source := descriptorKeptVisitProc m l K N
  let decoded q state := (comparisonAnswer (calls q state).1, (calls q state).2)
  let bound := descriptorCandidateCount m l K N (groups p.budget) p.producingGroup
  let r := (nthCand bound (fun i => keep i = true) p.ordinal).elim ((false, 0), s) (oracle · s)
  have hscript : (k.script c).run read s = (comparisonReply r.1, r.2) := by
    dsimp only [k, proc, listVisitProc]
    rw [Proc.run_guard]
    simp only [hp, Option.isSome_some, ↓reduceIte]
    change (Script.mapAsk listVisitAsk ((liftComparison source).script
      (c.query.getD ⟨0, 0, 0⟩))).run read s = _
    simp only [hp, Option.getD_some]
    rw [Proc.run_mapAsk listVisitAsk _ (oracle := calls) (fun _ _ => rfl),
      run_liftComparison source calls decoded (fun _ _ => rfl)]
    rw [run_descriptorKeptVisitSelection m l K N p decoded s keep hn
      (fun i hi => by simp [decoded, calls, listVisitAsk, hk i hi, comparisonAnswer, replyBit])]
    cases hsel : nthCand bound (fun i => keep i = true) p.ordinal with
    | none => simp [r, hsel]
    | some i => simp [r, hsel, decoded, calls, listVisitAsk, hread i hsel, comparisonAnswer_reply]
  have hs := k.runsTo_raw c read s
  rw [hscript] at hs
  exact hs

/-- The retained-list visitor charges the complete frame and request to the earlier group's
slack. It needs no copy of the input row or cursor while the selected visit runs. -/
theorem listVisit_charge (m l K N b ηBits : ℕ) :
    ∃ C : ℕ, ∀ {c : Context m} {p : KeptVisitInput}
      {z : (controller m l K N b ηBits .visitList).Z} {req : Request K},
      c.query = some p → p.producingGroup < groups p.budget →
      (controller m l K N b ηBits .visitList).Saves c z req →
      ((controller m l K N b ηBits .visitList).enc z).length + (encRequest K req).length +
        1 ≤ C * p.slack := by
  obtain ⟨C, hC⟩ := descriptorKeptVisitProc_saves m l K N
  refine ⟨C + 6, fun {c p z req} hp hg h => ?_⟩
  change (if c.query.isSome then
    ∃ r, (descriptorKeptVisitProc m l K N).Saves (c.query.getD ⟨0, 0, 0⟩) z r ∧
      req = listVisitAsk r else False) at h
  simp only [hp, Option.isSome_some, Option.getD_some, ↓reduceIte] at h
  obtain ⟨r, hr, rfl⟩ := h
  have hb : ((descriptorKeptVisitProc m l K N).enc z).length +
      (encKeptVisitRequest r).length + 1 ≤ C * p.slack := (hC hg hr).2
  have htag : (encRequest K (listVisitAsk r)).length ≤ (encKeptVisitRequest r).length + 6 := by
    cases r with
    | inl o =>
      change (encRequestRepr K (.inl (.inl o))).length ≤
        (encKeptVisitRequest (.inl o)).length + 6
      simp only [encRequestRepr, encKeptMotionRequest, encKeptVisitRequest, encSum_inl,
        List.length_cons]
      omega
    | inr i =>
      change (encRequestRepr K (.inr (.inr (.inr (.inr (.inl (some (.inl i)))))))).length ≤
        (encKeptVisitRequest (.inr i)).length + 6
      simp only [encRequestRepr, encRowOrCandidate, encCandidateRequest, encCandidateProbe,
        encDescriptorRepRequest, encKeptVisitRequest, encSum_inl, encSum_inr, encOption_some,
        List.length_cons]
      omega
  have hs := Nat.le_mul_of_pos_right 6 p.slack_pos
  change ((descriptorKeptVisitProc m l K N).enc z).length +
    (encRequest K (listVisitAsk r)).length + 1 ≤ _
  rw [Nat.add_mul]
  omega

/-- A suspended recursive descriptor controller carries its original finite frame and
local request. -/
theorem descriptor_saves {m l K N b ηBits : ℕ} {c : Context m} {κ : DescriptorTerminal.Kind}
    {z : (controller m l K N b ηBits (.descriptor κ)).Z} {req : Request K}
    (h : (controller m l K N b ηBits (.descriptor κ)).Saves c z req) :
    ∃ q z', req = .descriptor q ∧ (DescriptorTerminal.proc K κ).Saves () z' q ∧
      (DescriptorTerminal.proc K κ).enc z' =
        (controller m l K N b ηBits (.descriptor κ)).enc z := by
  change (if c.query.isSome then
    ∃ q, (DescriptorTerminal.proc K κ).Saves () z q ∧ req = .descriptor q else False) at h
  cases he : c.query with
  | none => simp [he] at h
  | some p =>
    simp only [he, Option.isSome_some, ↓reduceIte] at h
    obtain ⟨q, hs, hq⟩ := h
    exact ⟨q, z, hq, hs, rfl⟩

/-- The routed descriptor runs the restoring visit on the common controller. Its subcalls
must supply the encoded local, paired-row and terminal answers of the visit oracle. -/
theorem descriptorVisit_runs {State : Type} {m l K N b ηBits rounds : ℕ} (p : EstimatorParams)
    {c : Context m} {row : Row m} (hr : c.row = some row) {κ : DescriptorTerminal.Kind}
    (hk : DescriptorTerminal.kindAt m row.query.ordinal = some κ)
    (o : DescriptorVisitOracle m K State (Bool × ZMod 2))
    (read : Request K → State → Reply K × State)
    (hread : ∀ q s,
      let D := Desc.ofNat m N row.slack row.query.ordinal
      let r := DescriptorTerminal.visitOracle (false, 0) D { p with roof := c.roof } row.task
        rounds N row.query.budget row.slack c.modulus row.environment o q s
      read (descriptorVisitAsk q) s = (descriptorVisitReply r.1, r.2)) (s : State) :
    let k := controller m l K N b ηBits (.visitDescriptor κ)
    let D := Desc.ofNat m N row.slack row.query.ordinal
    let r := D.restoringVisit (false, 0) { p with roof := c.roof } row.task
      rounds N row.query.budget row.slack c.modulus row.environment o s
    k.RunsTo c read (k.start c, none) s (comparisonReply r.1, r.2) := by
  let k := proc Context.query
    (budget_query (budget_id (enc := encContext (m := m)) (.refl _)))
      m l K N b ηBits (.visitDescriptor κ)
  let D := Desc.ofNat m N row.slack row.query.ordinal
  let oracle := DescriptorTerminal.visitOracle (false, 0) D { p with roof := c.roof } row.task
    rounds N row.query.budget row.slack c.modulus row.environment o
  let source := DescriptorTerminal.visitProc K (false, (0 : ZMod 2)) (fun _ => true) κ
  let r := D.restoringVisit (false, 0) { p with roof := c.roof } row.task
    rounds N row.query.budget row.slack c.modulus row.environment o s
  have hk' : DescriptorTerminal.kindOf D.kind = some κ :=
    (DescriptorTerminal.kindAt_eq m N row.slack row.query.ordinal).symm.trans hk
  have hsource : (source.script ()).run oracle s = (.inr (.inr r.1), r.2) :=
    (source.runsTo_raw () oracle s).unique
      (DescriptorTerminal.restoring_runsTo (false, 0) D { p with roof := c.roof } row.task
        rounds N row.query.budget row.slack c.modulus row.environment o s hk')
  let calls q state := read (descriptorVisitAsk q) state
  have he q state :
      (descriptorVisitAnswer (calls q state).1, (calls q state).2) = oracle q state := by
    change (descriptorVisitAnswer (read (descriptorVisitAsk q) state).1,
      (read (descriptorVisitAsk q) state).2) = _
    rw [hread q state]
    simp only [descriptorVisitAnswer_reply]
    rfl
  have hscript : (k.script c).run read s = (comparisonReply r.1, r.2) := by
    dsimp only [k, proc, descriptorVisitProc]
    rw [Proc.run_guard]
    simp only [Context.query, hr, Option.map_some, Option.isSome_some, ↓reduceIte]
    change (Script.mapAsk descriptorVisitAsk _).run read s = _
    rw [Proc.run_mapAsk descriptorVisitAsk _ (oracle := calls) (fun _ _ => rfl),
      Proc.script_map, Script.run_bind, Proc.run_mapAns _ _ he]
    change (let t := (source.script ()).run oracle s
            (descriptorVisitReply t.1, t.2)) = _
    rw [hsource]
    rfl
  have h := k.runsTo_raw c read s
  rw [hscript] at h
  exact h

/-- A restoring descriptor charges its finite saved frame, tagged request and delimiter
to its producing group's slack. The frame holds neither cursor nor memory. -/
theorem descriptorVisit_charge (m l K N b ηBits : ℕ) :
    ∃ C : ℕ, ∀ {c : Context m} {p : KeptVisitInput} {κ : DescriptorTerminal.Kind}
      {z : (controller m l K N b ηBits (.visitDescriptor κ)).Z} {req : Request K},
      c.query = some p →
      (controller m l K N b ηBits (.visitDescriptor κ)).Saves c z req →
      ((controller m l K N b ηBits (.visitDescriptor κ)).enc z).length +
        (encRequest K req).length + 1 ≤ C * p.slack := by
  let visit := DescriptorTerminal.visitProc K (false, (0 : ZMod 2)) (fun _ => true)
  obtain ⟨C, hC⟩ := DescriptorTerminal.proc_lengths K (false, (0 : ZMod 2)) (fun _ => true)
  refine ⟨C + Nat.card (DescriptorTerminal.Request K) + Nat.card (RowAction K) + 4,
    fun {c p κ z req} hp h => ?_⟩
  change (if c.query.isSome then
    ∃ q, (visit κ).Saves () z q ∧ req = descriptorVisitAsk q else False) at h
  simp only [hp, Option.isSome_some, ↓reduceIte] at h
  obtain ⟨q, _, rfl⟩ := h
  change ((visit κ).enc z).length + (encRequest K (descriptorVisitAsk q)).length + 1 ≤ _
  have hframe : ((visit κ).enc z).length +
      (encFinite (DescriptorTerminal.Request K) q).length ≤ C := hC κ z q
  have htag := descriptorVisitAsk_length_le q
  have hslack := Nat.le_mul_of_pos_right
    (C + Nat.card (DescriptorTerminal.Request K) + Nat.card (RowAction K) + 4) p.slack_pos
  omega

/-- A positive-clock child visit can use the run of the final-list controller with the
replayed row as its input. -/
theorem enterVisit_runs {State : Type} {m l K N b ηBits : ℕ} {c : Context m}
    {p : KeptVisitInput} (hp : c.query = some p) (hpos : 0 < p.budget)
    {read : Request K → State → Reply K × State} {s : State} {result : Reply K × State}
    (hrun : let k := controller m l K N b ηBits .visitList
      k.RunsTo c read (k.start c, none) s result) :
    let k := controller m l K N b ηBits .enterVisit
    k.RunsTo c read (k.start c, none) s result := by
  let list := listVisitProc Context.query
    (budget_query (budget_id (enc := encContext (m := m)) (.refl _))) m l K N
  let k := proc Context.query
    (budget_query (budget_id (enc := encContext (m := m)) (.refl _))) m l K N b ηBits .enterVisit
  have hlist := (list.runsTo_raw c read s).unique hrun
  have hscript : (k.script c).run read s = result := by
    dsimp only [k, proc]
    rw [Proc.run_guard]
    simp only [hp, Option.getD_some, hpos.ne', decide_false, Bool.not_false, ↓reduceIte]
    exact hlist
  change k.raw.RunsTo c read (k.start c, none) s result
  rw [← hscript]
  exact k.runsTo_raw c read s

/-- The guarded child entry charges the same frames as a visit of the final list. -/
theorem enterVisit_charge (m l K N b ηBits : ℕ) :
    ∃ C : ℕ, ∀ {c : Context m} {p : KeptVisitInput}
      {z : (controller m l K N b ηBits .enterVisit).Z} {req : Request K},
      c.query = some p → p.producingGroup < groups p.budget →
      (controller m l K N b ηBits .enterVisit).Saves c z req →
      ((controller m l K N b ηBits .enterVisit).enc z).length +
        (encRequest K req).length + 1 ≤ C * p.slack := by
  obtain ⟨C, hC⟩ := listVisit_charge m l K N b ηBits
  refine ⟨C, fun {c p z req} hp hg h => ?_⟩
  change (if !decide ((c.query.getD ⟨0, 0, 0⟩).budget = 0) then
    (controller m l K N b ηBits .visitList).Saves c z req else False) at h
  split at h
  · exact hC hp hg h
  · exact h.elim

/-- A restoring child visit at zero clock returns absence without opening the final list. -/
theorem enterVisit_runs_zero {State : Type} {m l K N b ηBits : ℕ} {c : Context m}
    (hz : (c.query.getD ⟨0, 0, 0⟩).budget = 0)
    (read : Request K → State → Reply K × State) (s : State) :
    let k := controller m l K N b ηBits .enterVisit
    k.RunsTo c read (k.start c, none) s (comparisonReply (false, 0), s) := by
  let k := proc Context.query
    (budget_query (budget_id (enc := encContext (m := m)) (.refl _))) m l K N b ηBits .enterVisit
  have hscript : (k.script c).run read s = (comparisonReply (false, 0), s) := by
    dsimp only [k, proc]
    rw [Proc.run_guard]
    simp only [hz, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  change k.raw.RunsTo c read (k.start c, none) s (comparisonReply (false, 0), s)
  rw [← hscript]
  exact k.runsTo_raw c read s

/-- Row entry can suspend only to scan the final list of a positive-clock row. -/
theorem entry_saves {m l K N b ηBits : ℕ} {c : Context m}
    {z : (controller m l K N b ηBits .enterRow).Z} {req : Request K}
    (h : (controller m l K N b ηBits .enterRow).Saves c z req) :
    ∃ p, c.query = some p ∧ 0 < p.budget ∧ req = .row .select := by
  change (if !decide ((c.query.getD ⟨0, 0, 0⟩).budget = 0) then req = .row .select
    else False) at h
  cases he : c.query with
  | none => simp [he] at h
  | some p =>
    by_cases hz : p.budget = 0
    · simp [he, hz] at h
    · exact ⟨p, rfl, Nat.pos_of_ne_zero hz, by simpa [he, hz] using h⟩

/-- The kinds of requests emitted by each controller. This only records the request tags.
The underlying `Saves` predicates also constrain indices and local control states. -/
private def Kind.calls : Kind → Request K → Prop
  | .enterRow, .row .select => True
  | .selectKept, .kept _ => True
  | .enterVisit, .kept (.inl _) | .visitList, .kept (.inl _) => True
  | .enterVisit, .candidate (some (.inl _)) | .visitList, .candidate (some (.inl _)) => True
  | .retain, .retention _ => True
  | .representative, .candidate _ => True
  | .compare, .compare _ => True
  | .visitCandidate, .visit _ => True
  | .descriptor _, .descriptor _ | .visitDescriptor _, .descriptor _ => True
  | .visitDescriptor _, .row (.visit _) => True
  | _, _ => False

/-- Within one producing group, a controller can only call a later tier. Across groups
or budgets the decrease in `RowCallLevel` pays for the tier to restart. -/
private def Kind.tier : Kind → Fin 8
  | .enterRow => 0
  | .enterVisit | .selectKept | .visitList => 1
  | .retain => 2
  | .representative => 3
  | .compare => 4
  | .visitCandidate => 5
  | .descriptor _ | .visitDescriptor _ => 6

private def Request.tier (m : ℕ) (q : Request K) : Fin 8 :=
  (kind m q).elim 7 Kind.tier

-- Apply this test after `onReplay` has exposed the actual row transition.
private def Request.staysInGroup : Request K → Bool
  | .kept (.inr (.inl _)) => false
  | .descriptor d => !entersChild d
  | _ => true

private theorem Kind.calls_replay_cases {k : Kind} {q : Request K} (h : k.calls q) (m : ℕ) :
    k.tier < q.tier m ∨ q.onReplay.staysInGroup = false := by
  cases k with
  | enterRow =>
    cases q with
    | row a =>
      cases a with
      | select => exact .inl (show (0 : Fin 8) < 1 by decide)
      | _ => exact h.elim
    | _ => exact h.elim
  | enterVisit | visitList =>
    cases q with
    | kept r =>
      cases r with
      | inl t =>
        cases t with
        | none => exact .inl (show (1 : Fin 8) < 7 by decide)
        | some => exact .inl (show (1 : Fin 8) < 2 by decide)
      | inr _ => exact h.elim
    | candidate u =>
      rcases u with _ | i | pair
      · exact h.elim
      · exact .inl (show (1 : Fin 8) < 5 by decide)
      · exact h.elim
    | _ => exact h.elim
  | selectKept =>
    cases q with
    | kept r =>
      rcases r with (_ | i) | i | i
      · exact .inl (show (1 : Fin 8) < 7 by decide)
      · exact .inl (show (1 : Fin 8) < 2 by decide)
      · exact .inr rfl
      · left
        cases hd : DescriptorTerminal.kindAt m i with
        | none => simpa only [Kind.tier, Request.tier, kind, keptKind, hd, Option.map, Option.elim]
            using (show (1 : Fin 8) < 7 by decide)
        | some => simpa only [Kind.tier, Request.tier, kind, keptKind, hd, Option.map, Option.elim]
            using (show (1 : Fin 8) < 6 by decide)
    | _ => exact h.elim
  | retain =>
    cases q with
    | retention r =>
      cases r with
      | inl => exact .inl (show (2 : Fin 8) < 3 by decide)
      | inr => exact .inl (show (2 : Fin 8) < 7 by decide)
    | _ => exact h.elim
  | representative =>
    cases q with
    | candidate u =>
      rcases u with _ | i | pair
      · exact .inl (show (3 : Fin 8) < 7 by decide)
      · exact .inl (show (3 : Fin 8) < 5 by decide)
      · exact .inl (show (3 : Fin 8) < 4 by decide)
    | _ => exact h.elim
  | compare =>
    cases q with
    | compare r =>
      left
      cases hd : r.endpoint with
      | none => simpa only [Kind.tier, Request.tier, kind, compareKind, hd, Option.map, Option.elim]
            using (show (4 : Fin 8) < 7 by decide)
      | some => simpa only [Kind.tier, Request.tier, kind, compareKind, hd, Option.map, Option.elim]
            using (show (4 : Fin 8) < 5 by decide)
    | _ => exact h.elim
  | visitCandidate =>
    cases q with
    | visit r =>
      cases r with
      | inl i => exact .inr rfl
      | inr i =>
        left
        cases hd : DescriptorTerminal.kindAt m i with
        | none => simpa only [Kind.tier, Request.tier, kind, hd, Option.map, Option.elim]
            using (show (5 : Fin 8) < 7 by decide)
        | some => simpa only [Kind.tier, Request.tier, kind, hd, Option.map, Option.elim]
            using (show (5 : Fin 8) < 6 by decide)
    | _ => exact h.elim
  | descriptor κ | visitDescriptor κ =>
    cases q with
    | descriptor d =>
      cases hd : d.delegatesTerminal
      · left
        simpa only [Kind.tier, Request.tier, kind, hd, Bool.false_eq_true, ↓reduceIte, Option.elim]
          using (show (6 : Fin 8) < 7 by decide)
      · exact .inr (by simp [Request.onReplay, Request.staysInGroup, entersChild, hd])
    | row a =>
      cases a with
      | visit d =>
        cases hd : d.delegatesTerminal
        · left
          simpa only [Kind.tier, Request.tier, kind, rowKind, hd, Bool.false_eq_true,
            ↓reduceIte, Option.elim]
          using (show (6 : Fin 8) < 7 by decide)
        · exact .inr (by simp [Request.onReplay, Request.staysInGroup, entersChild, hd])
      | _ => exact h.elim
    | _ => exact h.elim

private theorem listVisit_calls {m l K N b ηBits : ℕ} {c : Context m}
    {z : (controller m l K N b ηBits .visitList).Z} {req : Request K}
    (hs : (controller m l K N b ηBits .visitList).Saves c z req) :
    ∃ r, req = listVisitAsk r := by
  change (if c.query.isSome then
    ∃ r, (descriptorKeptVisitProc m l K N).Saves (c.query.getD ⟨0, 0, 0⟩) z r ∧
      req = listVisitAsk r else False) at hs
  split at hs
  · obtain ⟨r, _, hr⟩ := hs
    exact ⟨r, hr⟩
  · exact hs.elim

private theorem controller_calls {m l K N b ηBits : ℕ} {c : Context m} {k : Kind}
    {z : (controller m l K N b ηBits k).Z} {req : Request K} {q : KeptVisitInput}
    (hq : c.query = some q) (hs : (controller m l K N b ηBits k).Saves c z req) :
    k.calls req := by
  cases k with
  | enterRow =>
    obtain ⟨_, _, _, rfl⟩ := entry_saves hs
    exact trivial
  | selectKept =>
    obtain ⟨_, _, _, _, rfl, _, _⟩ := selection_saves hs
    exact trivial
  | retain =>
    obtain ⟨_, _, _, _, _, rfl, _, _⟩ := retention_saves hs
    exact trivial
  | representative =>
    obtain ⟨_, _, hroute, _⟩ := (representative_charge m l K N b ηBits).choose_spec hs
    rcases hroute with rfl | rfl | ⟨_, _, rfl⟩ <;> trivial
  | compare =>
    change (if c.query.elim false (KeptVisitInput.validCandidate m l K N) then
      ∃ r, candidateEqProc.Saves () z r ∧ req = .compare r else False) at hs
    split at hs
    · obtain ⟨r, _, rfl⟩ := hs
      exact trivial
    · exact hs.elim
  | visitCandidate =>
    change (if c.query.isSome then
      ∃ r, (descriptorCandidateRouteProc m l K N).Saves (c.query.getD ⟨0, 0, 0⟩) z r ∧
        req = .visit r else False) at hs
    simp only [hq, Option.isSome_some, ↓reduceIte, Option.getD_some] at hs
    obtain ⟨r, _, rfl⟩ := hs
    exact trivial
  | visitList =>
    obtain ⟨r, rfl⟩ := listVisit_calls hs
    cases r <;> trivial
  | enterVisit =>
    change (if !decide ((c.query.getD ⟨0, 0, 0⟩).budget = 0) then
      (controller m l K N b ηBits .visitList).Saves c z req else False) at hs
    split at hs
    · obtain ⟨r, rfl⟩ := listVisit_calls hs
      cases r <;> trivial
    · exact hs.elim
  | descriptor κ =>
    obtain ⟨r, _, rfl, _, _⟩ := descriptor_saves hs
    exact trivial
  | visitDescriptor κ =>
    let visit := DescriptorTerminal.visitProc K (false, (0 : ZMod 2)) (fun _ => true)
    change (if c.query.isSome then
      ∃ r, (visit κ).Saves () z r ∧ req = descriptorVisitAsk r else False) at hs
    simp only [hq, Option.isSome_some, ↓reduceIte] at hs
    obtain ⟨r, _, rfl⟩ := hs
    unfold descriptorVisitAsk
    split <;> trivial

private theorem controller_saves_query {m l K N b ηBits : ℕ} {c : Context m} {k : Kind}
    {z : (controller m l K N b ηBits k).Z} {req : Request K}
    (hs : (controller m l K N b ηBits k).Saves c z req) :
    ∃ q, c.query = some q := by
  cases hq : c.query with
  | some q => exact ⟨q, rfl⟩
  | none =>
    cases k <;>
      simp [controller, contextProc, proc, entryProc, selectionProc, retentionProc,
        representativeProc, comparisonProc, candidateVisitProc, listVisitProc, descriptorVisitProc,
        guardCandidate, liftReply, Proc.raw, Proc.guard, Proc.map, Proc.mapAns, hq] at hs

private theorem controller_local_charge (m l K N b ηBits : ℕ) (k : Kind) :
    ∃ C : ℕ, ∀ {c : Context m} {p : KeptVisitInput}
      {z : (controller m l K N b ηBits k).Z} {req : Request K},
      c.query = some p → p.producingGroup < groups p.budget →
      (controller m l K N b ηBits k).Saves c z req →
      ((controller m l K N b ηBits k).enc z).length + (encRequest K req).length + 1 ≤
        C * p.slack := by
  cases k with
  | enterRow =>
    refine ⟨(encRequest K (.row .select)).length + 1, fun {c p z req} _ _ h => ?_⟩
    obtain ⟨_, _, _, rfl⟩ := entry_saves h
    change 0 + (encRequest K (.row .select)).length + 1 ≤ _
    rw [Nat.zero_add]
    exact Nat.le_mul_of_pos_right _ p.slack_pos
  | enterVisit => exact enterVisit_charge m l K N b ηBits
  | selectKept =>
    obtain ⟨C, hC⟩ := descriptorKeptMotionProc_saves m l K N
    refine ⟨C + 1, fun {c p z req} hp hg h => ?_⟩
    obtain ⟨p', q, z', hp', rfl, hs, he⟩ := selection_saves h
    cases hp.symm.trans hp'
    have hlen : (encRequest K (.kept q)).length = (encKeptMotionRequest q).length + 1 := rfl
    rw [← he, hlen, Nat.add_mul, one_mul]
    have hlocal := (hC hg hs).2
    change _ ≤ C * p.slack at hlocal
    have := KeptVisitInput.slack_pos p
    omega
  | retain =>
    obtain ⟨C, hC⟩ := retention_charge m l K N b ηBits
    exact ⟨C, fun hp _ h => by simpa only [hp, Option.map_some, Option.getD_some] using hC h⟩
  | representative =>
    obtain ⟨C, hC⟩ := representative_charge m l K N b ηBits
    refine ⟨C, fun hp _ h => ?_⟩
    obtain ⟨p', hp', _, hlocal⟩ := hC h
    cases hp.symm.trans hp'
    exact hlocal
  | compare =>
    refine ⟨312 + Nat.card CandidateEqRequest, fun {c p z req} _ _ h => ?_⟩
    exact (comparison_charge h).trans (Nat.le_mul_of_pos_right _ p.slack_pos)
  | visitCandidate =>
    obtain ⟨C, hC⟩ := candidateVisit_charge m l K N b ηBits
    exact ⟨C, fun hp _ h => by simpa only [hp, Option.map_some, Option.getD_some] using hC h⟩
  | visitList => exact listVisit_charge m l K N b ηBits
  | descriptor κ =>
    obtain ⟨C, hC⟩ := DescriptorTerminal.proc_lengths K false (!·)
    refine ⟨C + 3, fun {c p z req} _ _ h => ?_⟩
    obtain ⟨q, z', rfl, _, he⟩ := descriptor_saves h
    have hlen : (encRequest K (.descriptor q)).length =
        (encFinite (DescriptorTerminal.Request K) q).length + 2 := rfl
    rw [← he, hlen]
    have hlocal : ((DescriptorTerminal.proc K κ).enc z').length +
        (encFinite (DescriptorTerminal.Request K) q).length ≤ C := hC κ z' q
    exact (show _ ≤ C + 3 by omega).trans (Nat.le_mul_of_pos_right _ p.slack_pos)
  | visitDescriptor κ =>
    obtain ⟨C, hC⟩ := descriptorVisit_charge m l K N b ηBits
    exact ⟨C, fun hp _ h => hC hp h⟩

/-- Entering a row at clock zero returns failure and preserves the shared state. -/
theorem entry_runs_zero {State : Type} {m l K N b ηBits : ℕ} {c : Context m} {p : KeptVisitInput}
    (h : c.query = some p) (hz : p.budget = 0)
    (read : Request K → State → Reply K × State) (s : State) :
    let k := controller m l K N b ηBits .enterRow
    k.RunsTo c read (k.start c, none) s (.inl (.inr (.inr false)), s) := by
  refine RawProc.RunsTo.ret ?_
  simp [controller, contextProc, proc, liftReply, entryProc, Proc.raw, Proc.map, Proc.mapAns,
    Proc.guard, h, hz, terminal]

/-- A forward stack contains the active compact request and the suspended controller frames. -/
abbrev Stack (m l K N b ηBits : ℕ) : Type :=
  Request K × List (Request K × Option (Σ k, (controller m l K N b ηBits k).Z))

/-- Frame the active request before the saved requests and their tagged local states. -/
noncomputable abbrev encStack (m l K N b ηBits : ℕ) : Stack m l K N b ηBits ↪ List Bool :=
  ProcSystem.encRequestStack (encRequest K)
    (encOption (encSigma (encFinite Kind) fun k => (controller m l K N b ηBits k).enc))

private def Request.comparisonEndpoint : Request K → Option (CandidateEndpointAction × Bool)
  | .compare q => q.endpoint
  | _ => none

private abbrev encComparisonEndpoint := encFinite (CandidateEndpointAction × Bool)

private theorem comparisonEndpoint_inSpace (K : ℕ) :
    ComputableInSpace Request.comparisonEndpoint (encRequest K)
      (encOption encComparisonEndpoint) fun q => (encRequest K q).length := by
  let e := encOption encComparisonEndpoint
  have hq := of_finite (encIn := encFinite CandidateEqRequest) (encB := e)
    CandidateEqRequest.endpoint
  have hv := sumElim hq (budget_const (encIn := encVisitRoute) none)
  have hc := sumElim (budget_const (encIn := encDescriptorRepRequest) (encB := e) none) hv
  have hr := sumElim (budget_const (encIn := encDescriptorRetentionRequest) none) hc
  have ha := sumElim (budget_const (encIn := encFinite (RowAction K)) none) hr
  have hd := sumElim (budget_const (encIn := encFinite (DescriptorTerminal.Request K)) none) ha
  refine (budget_comp_linear
    (sumElim (budget_const (encIn := encKeptMotionRequest) none) hd)
    (requestRepr_inSpace K)).of_enc_eq ?_
  intro q
  cases q <;> rfl

private def Request.boundaryAction (q : Request K) : CandidateEndpointAction :=
  q.comparisonEndpoint.elim .test Prod.fst

private theorem boundaryAction_inSpace (K : ℕ) :
    ComputableInSpace Request.boundaryAction (encRequest K) (encFinite CandidateEndpointAction)
      fun q => (encRequest K q).length :=
  budget_comp_linear (f := Request.comparisonEndpoint)
    (optionElim (encE := encFinite CandidateEndpointAction) .test
      (of_finite (encIn := encComparisonEndpoint) Prod.fst))
    (comparisonEndpoint_inSpace K)

private def actionStep (active : CandidateEndpointAction) (q : Request K) :
    CandidateEndpointAction :=
  if q.keepsScope then active else q.boundaryAction

/-- Recover the active endpoint action. A comparison phase selects a catalytic action.
Transparent terminal delegations inherit it. Independent motions and tests use the presence test. -/
def scopeAction {m l K N b ηBits : ℕ} (stack : Stack m l K N b ηBits) :
    CandidateEndpointAction :=
  ProcSystem.reconstruct (fun (_ : Unit) => .test) actionStep (stack, ())

private theorem scopeAction_inSpace (m l K N b ηBits : ℕ) :
    ComputableInSpace (scopeAction (m := m) (l := l) (K := K) (N := N) (b := b) (ηBits := ηBits))
      (encStack m l K N b ηBits) (encFinite CandidateEndpointAction)
      fun stack => (encStack m l K N b ηBits stack).length := by
  let e := encFinite CandidateEndpointAction
  let ez := encOption (encSigma (encFinite Kind) fun k => (controller m l K N b ηBits k).enc)
  have hq := snd e (encRequest K)
  have htest := budget_comp_linear (keepsScope_inSpace K) hq
  have hact := budget_comp_linear (boundaryAction_inSpace K) hq
  have hstep : ComputableInSpace (fun x : CandidateEndpointAction × Request K =>
      actionStep x.1 x.2) (encPair e (encRequest K)) e
      fun x => (encPair e (encRequest K) x).length :=
    budget_ite htest (fst e (encRequest K)) hact
  have hgrow (a : CandidateEndpointAction) (q : Request K) :
      (e (actionStep a q)).length ≤ (e a).length +
        Nat.card CandidateEndpointAction * ((encRequest K q).length + 1) :=
    (length_encFinite_lt (actionStep a q)).le.trans
      ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_add_left _ _))
  have h := ProcSystem.reconstruct_space (encA := encUnit) (encZ := ez)
    (budget_const CandidateEndpointAction.test) hstep hgrow
  have hsize : (fun s : Stack m l K N b ηBits =>
      (encStack m l K N b ηBits s).length + Nat.log2 (encUnit ()).length) ≼
        fun s => (encStack m l K N b ηBits s).length := .of_le fun _ => le_rfl
  exact (budget_comp h
    (budget_prod (budget_id (enc := encStack m l K N b ηBits) (.refl _)) (budget_const ()))
    hsize).of_enc_eq fun _ => rfl

private def Request.candidatePair : Request K → Option (ℕ × ℕ)
  | .candidate (some (.inr pair)) => some pair
  | _ => none

private theorem candidatePair_inSpace (K : ℕ) :
    ComputableInSpace Request.candidatePair (encRequest K) (encOption Proc.encBoundPos)
      fun q => (encRequest K q).length := by
  let e := encOption Proc.encBoundPos
  have hp := optionElim (encE := e) none
    (sumElim (budget_const (encIn := encNat) none)
      (budget_optionSome (budget_id (enc := Proc.encBoundPos) (.refl _))))
  have hc := sumElim hp (budget_const (encIn := encComparisonOrVisit) none)
  have hr := sumElim (budget_const (encIn := encDescriptorRetentionRequest) none) hc
  have ha := sumElim (budget_const (encIn := encFinite (RowAction K)) none) hr
  have hd := sumElim (budget_const (encIn := encFinite (DescriptorTerminal.Request K)) none) ha
  refine (budget_comp_linear
    (sumElim (budget_const (encIn := encKeptMotionRequest) none) hd)
    (requestRepr_inSpace K)).of_enc_eq ?_
  rintro (q | q | a | q | q | q | r)
  · rfl
  · rfl
  · rfl
  · rfl
  · rcases q with _ | i | pair <;> rfl
  · rfl
  · rfl

private def Request.comparisonSide (q : Request K) : Option Bool :=
  q.comparisonEndpoint.elim none (some ∘ Prod.snd)

private theorem comparisonSide_inSpace (K : ℕ) :
    ComputableInSpace Request.comparisonSide (encRequest K) (encOption encBool)
      fun q => (encRequest K q).length :=
  budget_comp_linear (f := Request.comparisonEndpoint)
    (optionElim (encE := encOption encBool) none
      (of_finite (encIn := encComparisonEndpoint) (some ∘ Prod.snd)))
    (comparisonEndpoint_inSpace K)

/-- Parameters reconstructed for a forward invocation. The comparison indices come only from
the immediate caller. The surrounding endpoint action is inherited through terminal delegation. -/
structure Invocation (m K : ℕ) where
  /-- The shared row registers before resolving the selected comparison side. -/
  base : Context m
  /-- The current call's tagged request. -/
  request : Request K
  /-- The comparison candidates from the immediate caller, if it is a comparison. -/
  pair : Option (ℕ × ℕ)
  /-- The operation performed upon reaching the endpoint in the current scope. -/
  action : CandidateEndpointAction
  /-- Waiting requests in innermost-first order for replaying pending terminal maps. -/
  waiting : List (Request K)

/-- Frame the row context, active request, and optional pair before the finite action
and the framed list of waiting requests. -/
enc_structure encInvocation (m : ℕ) (K : ℕ) : Invocation m K where
  base : (encContext (m := m)), request : (encRequest K),
  pair : (encOption Proc.encBoundPos), action : (encFinite CandidateEndpointAction),
  waiting : (encList (encRequest K))

/-- The phase visits the earlier candidate on the left and the current candidate on the right.
A comparison request without an immediate candidate pair has no row to visit. -/
def Invocation.context (i : Invocation m K) : Context m :=
  match i.request.comparisonSide with
  | none => i.base
  | some right => match i.pair with
    | none => {i.base with row := none}
    | some (current, earlier) =>
      i.base.replayKept (.inl (some (if right then current else earlier)))

private theorem invocationContext_inSpace (m K : ℕ) :
    ComputableInSpace Invocation.context (encInvocation m K) encContext
      fun i => (encInvocation m K i).length := by
  have hi := budget_id (enc := encInvocation m K) (.refl _)
  have hb := encInvocation_base_budget m K hi
  have hp := encInvocation_pair_budget m K hi
  have hs := budget_comp_linear (comparisonSide_inSpace K) (encInvocation_request_budget m K hi)
  have hidx := budget_optionGetD (0, 0) hp
  have hwhich := budget_ite (budget_optionGetD false hs) hidx.fst' hidx.snd'
  have hkept := budget_sumInl (encC := encVisitRoute) (budget_optionSome hwhich)
  have hvalid := budget_comp_linear replayKept_inSpace (budget_prod hb hkept)
  have hmissing := encContext_mk_budget (m := m) (encContext_modulus_budget hb)
    (encContext_roof_budget hb) (budget_const none)
  refine (budget_ite (budget_optionIsSome hs) (budget_ite (budget_optionIsSome hp) hvalid hmissing)
    hb).of_enc_eq ?_
  intro i
  cases he : i.request.comparisonSide <;> cases hp' : i.pair <;> simp [Invocation.context, he, hp']

/-- Apply a child request, inheriting precisely its immediate comparison caller and its scope. -/
def Invocation.step (p : EstimatorParams) (rounds N : ℕ) (i : Invocation m K)
    (q : Request K) : Invocation m K :=
  ⟨i.base.step p rounds N q, q, i.request.candidatePair, actionStep i.action q,
    i.request :: i.waiting⟩

/-- Reconstruct the active invocation from the encoded call stack and the initial row. -/
def Invocation.reconstruct {α : Type} (p : EstimatorParams) (rounds : ℕ)
    {m l K N b ηBits : ℕ} (init : α → Context m) (x : Stack m l K N b ηBits × α) :
    Invocation m K :=
  let (stack, a) := x
  let base := ProcSystem.reconstruct init (fun c q => c.step p rounds N q) (stack, a)
  let pair := stack.2.head?.bind (fun f => f.1.candidatePair)
  ⟨base, stack.1, pair, scopeAction stack, stack.2.map Prod.fst⟩

/-- Selecting a comparison side preserves the task and clock. Thus a row supplied by
the reconstructed invocation still satisfies the initial numeric exponent allowance. -/
theorem Invocation.context_exponent_le_reconstruct {α : Type} (p : EstimatorParams) (rounds : ℕ)
    {m l K N b ηBits : ℕ} (init : α → Context m) (a : α) (stack : Stack m l K N b ηBits)
    {r : Row m} (hr : (Invocation.reconstruct p rounds init (stack, a)).context.row = some r) :
    r.task.frame.a ≤ (init a).exponentAllowance := by
  let i := Invocation.reconstruct p rounds init (stack, a)
  have hl : i.context.exponentAllowance ≤ i.base.exponentAllowance := by
    cases hs : i.request.comparisonSide with
    | none => simp [Invocation.context, hs]
    | some right =>
      cases hp : i.pair with
      | none => simp [Invocation.context, hs, hp, Context.exponentAllowance]
      | some pair =>
        cases hbase : i.base.row with
        | none =>
          simp [Invocation.context, hs, hp, Context.replayKept, Context.exponentAllowance, hbase]
        | some row =>
          simp [Invocation.context, hs, hp, Context.replayKept, Context.exponentAllowance, hbase,
            Row.kept, earlierList]
  exact ((Context.rowExponent_le_allowance hr).trans hl).trans
    (Context.allowances_reconstruct_le p rounds N init a stack.1 stack.2).1

/-- Replaying one more frame applies the invocation's child step. -/
theorem Invocation.reconstruct_cons {α : Type} {m l K N b ηBits : ℕ}
    (p : EstimatorParams) (rounds : ℕ) (init : α → Context m) (a : α)
    (q : Request K) (f : Request K × Option (Σ k, (controller m l K N b ηBits k).Z))
    (waiting : List (Request K × Option (Σ k, (controller m l K N b ηBits k).Z))) :
    Invocation.reconstruct p rounds init ((q, f :: waiting), a) =
      (Invocation.reconstruct p rounds init ((f.1, waiting), a)).step p rounds N q := by
  simp only [Invocation.reconstruct, Invocation.step, ProcSystem.reconstruct_cons, scopeAction]
  rfl

private theorem scopeAction_map_frames {m l K N b ηBits : ℕ}
    (q : Request K) (waiting : List (Request K × Option (Σ k,
      (controller m l K N b ηBits k).Z))) :
    scopeAction ((q, waiting.map fun (r, _) => (r, none)) : Stack m l K N b ηBits) =
      scopeAction (q, waiting) := by
  induction waiting generalizing q with
  | nil => rfl
  | cons frame waiting ih =>
    simp only [List.map_cons, scopeAction]
    exact congrArg (fun action => actionStep action q) (ih frame.1)

private theorem Invocation.reconstruct_map_frames {α : Type} {m l K N b ηBits : ℕ}
    (p : EstimatorParams) (rounds : ℕ) (init : α → Context m) (a : α)
    (stack : Stack m l K N b ηBits) :
    Invocation.reconstruct p rounds init
        (((stack.1, stack.2.map fun (q, _) => (q, none)) : Stack m l K N b ηBits), a) =
      Invocation.reconstruct p rounds init (stack, a) := by
  obtain ⟨q, waiting⟩ := stack
  simp only [Invocation.reconstruct, ProcSystem.reconstruct_map_frames (fun _ => none),
    scopeAction_map_frames, List.map_map]
  cases waiting <;> rfl

private def Request.retentionDigit : Request K → Option (ℕ × ℕ)
  | .retention (.inr q) => q
  | _ => none

private theorem retentionDigit_inSpace (K : ℕ) :
    ComputableInSpace Request.retentionDigit (encRequest K) (encOption Proc.encBoundPos)
      fun q => (encRequest K q).length := by
  let e := encOption Proc.encBoundPos
  have hr := sumElim (budget_const (encIn := encUnit) (encB := e) none)
    (budget_id (enc := e) (.refl _))
  have hc := sumElim hr (budget_const (encIn := encCandidateProbe) none)
  have ha := sumElim (budget_const (encIn := encFinite (RowAction K)) none) hc
  have hd := sumElim (budget_const (encIn := encFinite (DescriptorTerminal.Request K)) none) ha
  refine (budget_comp_linear
    (sumElim (budget_const (encIn := encKeptMotionRequest) none) hd)
    (requestRepr_inSpace K)).of_enc_eq ?_
  intro q
  cases q with
  | retention r => cases r <;> rfl
  | _ => rfl

private def Invocation.rejectRetentionRead (b ηBits : ℕ) (i : Invocation m K) : Bool :=
  i.request.retentionDigit.any fun digit =>
    !(i.context.query.any fun q =>
      decide (digit.1 ≤ 1) && decide (digit.2 ≤ retentionPlace (b + 2) 6 ηBits q.slack))

private theorem rejectRetentionRead_inSpace (m K b ηBits : ℕ) :
    ComputableInSpace (Invocation.rejectRetentionRead b ηBits) (encInvocation m K) encBool
      fun i => (encInvocation m K i).length := by
  have hi := budget_id (enc := encInvocation m K) (.refl _)
  have hd := budget_comp_linear (retentionDigit_inSpace K) (encInvocation_request_budget m K hi)
  have hc := invocationContext_inSpace m K
  have hq := budget_query hc
  have hpair := budget_optionGetD (0, 0) hd
  have hs := budget_comp_linear KeptVisitInput.slack_space (budget_optionGetD ⟨0, 0, 0⟩ hq)
  have ht := budget_natAdd (budget_const (b + 2 + ηBits + 6))
    (budget_natMul (budget_const (6 + 10)) hs)
  have hvalid := budget_boolAnd (budget_optionIsSome hq)
    (budget_boolAnd (budget_natLe hpair.fst' (budget_const 1)) (budget_natLe hpair.snd' ht))
  refine (budget_boolAnd (budget_optionIsSome hd) (budget_boolNot hvalid)).of_enc_eq ?_
  intro i
  cases hstep : i.request.retentionDigit <;> cases hrow : i.context.query <;>
    simp only [Invocation.rejectRetentionRead, hstep, hrow, Option.any_some, Option.any_none,
      Option.isSome_some, Option.isSome_none, Option.getD_some, Bool.true_and, Bool.false_and,
      Bool.not_false, retentionPlace]; rfl

private theorem Invocation.context_eq_of_non_candidate {i : Invocation m K}
    (hk : kind m i.request ≠ some .visitCandidate) : i.context = i.base := by
  cases hr : i.request with
  | compare q =>
    rw [hr] at hk
    cases he : q.endpoint with
    | none => simp [Invocation.context, Request.comparisonSide, Request.comparisonEndpoint, hr, he]
    | some action => simp [kind, compareKind, he] at hk
  | _ => simp [Invocation.context, Request.comparisonSide, Request.comparisonEndpoint, hr]

private theorem Invocation.context_eq_of_retain {i : Invocation m K}
    (hk : kind m i.request = some .retain) : i.context = i.base :=
  i.context_eq_of_non_candidate (by rw [hk]; decide)

private theorem retention_step_accepted (p : EstimatorParams) (rounds N : ℕ)
    {m l K b ηBits : ℕ} {i : Invocation m K} {req : Request K}
    {z : (controller m l K N b ηBits .retain).Z} (hk : kind m i.request = some .retain)
    (hs : (controller m l K N b ηBits .retain).Saves i.context z req) :
    (i.step p rounds N req).rejectRetentionRead b ηBits = false := by
  obtain ⟨q, r, frame, hq, _, rfl, hs', _⟩ := retention_saves hs
  have hbase : i.base.query = some q := by rwa [i.context_eq_of_retain hk] at hq
  rcases ((descriptorRetentionProc_saves b ηBits).choose_spec hs').1 with rfl | rfl |
    ⟨operand, place, rfl, hop, hplace⟩
  · rfl
  · rfl
  · have hoperand : operand ≤ 1 := by omega
    simp [Invocation.rejectRetentionRead, Invocation.step, Request.retentionDigit,
      Invocation.context, Request.comparisonSide, Request.comparisonEndpoint, Context.step,
      Request.onReplay, Context.replay, hbase, hoperand, hplace]

private theorem Invocation.query_base {i : Invocation m K} {q : KeptVisitInput}
    (hq : i.context.query = some q) :
    ∃ r, i.base.row = some r ∧ r.query.budget = q.budget ∧
      r.query.producingGroup = q.producingGroup := by
  cases hs : i.request.comparisonSide with
  | none =>
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp
      (show i.base.row.map Row.query = some q by
        simpa only [Invocation.context, hs, Context.query] using hq)
    exact ⟨r, hr, rfl, rfl⟩
  | some right =>
    cases hp : i.pair with
    | none => simp [Invocation.context, hs, hp, Context.query] at hq
    | some pair =>
      obtain ⟨current, earlier⟩ := pair
      cases hr : i.base.row with
      | none => simp [Invocation.context, hs, hp, Context.query, Context.replayKept, hr] at hq
      | some r =>
        simp only [Invocation.context, hs, hp, Context.query, Context.replayKept, hr,
          Option.bind_some, Row.kept, earlierList, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte, Option.map_some, Option.some.injEq] at hq
        subst q
        refine ⟨r, rfl, (keptMotionContext_budget _ _).symm, ?_⟩
        simp only [keptMotionContext_producingGroup]

private theorem Context.step_rowLocation {c : Context m} {r target : Row m}
    (p : EstimatorParams) (rounds N : ℕ) {req : Request K} (hr : c.row = some r)
    (ht : (c.step p rounds N req).row = some target) :
    (target.query.budget = r.query.budget ∧
      ((target.query.producingGroup = r.query.producingGroup ∧ req.onReplay.staysInGroup) ∨
        target.query.producingGroup + 1 = r.query.producingGroup)) ∨
      target.query.budget + r.slack ≤ r.query.budget := by
  cases he : req.onReplay with
  | kept k =>
    simp only [step, he, replay, replayKept, hr, Option.bind_some] at ht
    rcases k with k | i | i
    · change some {r with query := keptMotionContext r.query (.inl k)} = some target at ht
      cases ht
      exact .inl ⟨keptMotionContext_budget _ _, .inl ⟨keptMotionContext_producingGroup _ _, rfl⟩⟩
    · have hpos : 0 < r.query.producingGroup := by
        by_contra! hzero
        simp [Row.kept, earlierList, show r.query.producingGroup = 0 by omega] at ht
      have hn : r.query.producingGroup ≠ 0 := Nat.ne_of_gt hpos
      simp only [Row.kept, earlierList, Bool.true_and, beq_iff_eq, hn, ↓reduceIte,
        Option.some.injEq] at ht
      subst target
      refine .inl ⟨keptMotionContext_budget _ _, .inr ?_⟩
      simp only [keptMotionContext_producingGroup]
      omega
    · change some {r with query := keptMotionContext r.query (.inr (.inr i))} = some target at ht
      cases ht
      exact .inl ⟨keptMotionContext_budget _ _, .inl ⟨keptMotionContext_producingGroup _ _, rfl⟩⟩
  | descriptor d =>
    cases hd : entersChild d
    · simp only [step, he, replay, replayDescriptor, hd, Bool.false_eq_true, ↓reduceIte, hr,
        Option.some.injEq] at ht
      subst target
      exact .inl ⟨rfl, .inl ⟨rfl, by simp [Request.staysInGroup, hd]⟩⟩
    · simp only [step, he, replay, replayDescriptor, hd, ↓reduceIte] at ht
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp ht
      exact .inr (c.childRow_drop p rounds N d hr ha)
  | row | retention | candidate | compare | visit =>
    simp only [step, he, replay, hr, Option.some.injEq] at ht
    subst target
    exact .inl ⟨rfl, .inl ⟨rfl, rfl⟩⟩

private def Context.rankAt {tiers : ℕ} (c : Context m) (tier : Fin tiers) : ℕ :=
  c.row.elim 0 fun r =>
    if h : r.query.producingGroup < groups r.query.budget then
      RowCallLevel.rank ⟨r.query.budget, ⟨r.query.producingGroup, h⟩, tier⟩
    else 0

/-- The forward stack uses the reconstructed budget and group, and a tier for the active
operation. An absent row or an out-of-range group has rank zero. -/
def Invocation.rank (i : Invocation m K) : ℕ := i.base.rankAt (i.request.tier m)

private theorem Invocation.slack_add_rankAt_step_le (p : EstimatorParams) (rounds N : ℕ)
    {tiers : ℕ} {liftTier : Fin 8 → Fin tiers} (hmono : StrictMono liftTier)
    {i : Invocation m K} {k : Kind} {req : Request K} {q : KeptVisitInput}
    (hvalid : i.base.ValidGroup) (hq : i.context.query = some q)
    (hk : kind m i.request = some k) (hc : k.calls req) :
    q.slack + (i.step p rounds N req).base.rankAt (liftTier (req.tier m)) ≤
      i.base.rankAt (liftTier (i.request.tier m)) := by
  obtain ⟨r, hr, hb, hg⟩ := query_base hq
  have hrg := hvalid r (Option.mem_def.mpr hr)
  let parent : RowCallLevel tiers := ⟨r.query.budget, ⟨r.query.producingGroup, hrg⟩,
    liftTier k.tier⟩
  have hparent : i.base.rankAt (liftTier (i.request.tier m)) = parent.rank := by
    simp [Context.rankAt, hr, hrg, Request.tier, hk, parent]
  have hslack : q.slack = parent.slack := by
    simp [parent, RowCallLevel.slack, KeptVisitInput.slack, hb, hg]
  rw [hslack, hparent]
  cases ht : (i.base.step p rounds N req).row with
  | none => simpa [Context.rankAt, Invocation.step, ht] using parent.slack_le_rank
  | some target =>
    have htg := i.base.validGroup_step p rounds N req hvalid target (Option.mem_def.mpr ht)
    let child : RowCallLevel tiers :=
      ⟨target.query.budget, ⟨target.query.producingGroup, htg⟩, liftTier (req.tier m)⟩
    have hchild : (i.step p rounds N req).base.rankAt (liftTier (req.tier m)) = child.rank := by
      simp [Context.rankAt, Invocation.step, ht, htg, child]
    rw [hchild]
    apply RowCallLevel.slack_add_rank_le
    rcases Context.step_rowLocation p rounds N hr ht with ⟨hb', hrank⟩ | hdrop
    · refine .inl ⟨hb', ?_⟩
      rcases hrank with ⟨hg', hlocal⟩ | hprev
      · refine .inl ⟨hg', hmono ((Kind.calls_replay_cases hc m).resolve_right ?_)⟩
        simp [hlocal]
      · exact .inr hprev
    · exact .inr hdrop

/-- Recover the request trace in the stack's format for evaluating endpoint checks. -/
def Invocation.requestStack {l N b ηBits : ℕ} (i : Invocation m K) : Stack m l K N b ηBits :=
  (i.request, i.waiting.map fun q => (q, none))

private theorem Invocation.reconstruct_requestStack {α : Type} {m l K N b ηBits : ℕ}
    (p : EstimatorParams) (rounds : ℕ) (init : α → Context m) (a : α)
    (stack : Stack m l K N b ηBits) :
    (Invocation.reconstruct p rounds init (stack, a)).requestStack =
      ((stack.1, stack.2.map fun (q, _) => (q, none)) : Stack m l K N b ηBits) := by
  simp only [Invocation.requestStack, Invocation.reconstruct, List.map_map]
  rfl

/-- Resolve an endpoint through the active terminal requests, beginning with the innermost
one. The initial context fixes the field range and reconstructs each caller's parameters. -/
def Invocation.resolveEndpoint (i : Invocation m K) (root : Context m) (p : EstimatorParams)
    (rounds N y : ℕ) : Option ℕ :=
  DescEndpointMap.scanStack (fun c q => c.step p rounds N q) (fun q => !q.keepsScope)
    (fun (c, q) => c.endpointCheck p rounds N q)
    ((i.request, i.waiting.map fun q => (q, ())), root) root.modulus y

private theorem Invocation.resolveEndpoint_reconstruct {α : Type} {m l K N b ηBits : ℕ}
    (p : EstimatorParams) (rounds : ℕ) (init : α → Context m) (a : α)
    (stack : Stack m l K N b ηBits) (y : ℕ) :
    (Invocation.reconstruct p rounds init (stack, a)).resolveEndpoint (init a) p rounds N y =
      DescEndpointMap.scanStack (fun c q => c.step p rounds N q) (fun q => !q.keepsScope)
        (fun (c, q) => c.endpointCheck p rounds N q) (stack, init a) (init a).modulus y := by
  obtain ⟨q, waiting⟩ := stack
  simp only [Invocation.resolveEndpoint, Invocation.reconstruct, List.map_map]
  exact DescEndpointMap.scanStack_map_frames (fun _ => ()) _ _ _ _ q waiting _ y

private theorem Invocation.resolveEndpoint_reconstruct_cons {α : Type} {m l K N b ηBits : ℕ}
    (p : EstimatorParams) (rounds : ℕ) (init : α → Context m) (a : α)
    (q : Request K) (f : Request K × Option (Σ k, (controller m l K N b ηBits k).Z))
    (waiting : List (Request K × Option (Σ k, (controller m l K N b ηBits k).Z))) (y : ℕ)
    (hq : q.keepsScope = true) :
    let i := Invocation.reconstruct p rounds init ((f.1, waiting), a)
    (Invocation.reconstruct p rounds init ((q, f :: waiting), a)).resolveEndpoint
      (init a) p rounds N y =
      (((some y).filter (· < (init a).modulus)).bind fun z =>
        (i.base.endpointCheck p rounds N q).elim (some z) (fun d => d.resolve z)).bind
          (i.resolveEndpoint (init a) p rounds N) := by
  dsimp only
  simp only [Invocation.resolveEndpoint_reconstruct]
  exact DescEndpointMap.scanStack_push _ _ _ _ q f waiting _ y (by simp [hq])


/-- The reconstructed stack registers followed by the shared state. -/
noncomputable abbrev encLeafInput {State : Type} (m l K N b ηBits : ℕ)
    (encState : State ↪ List Bool) :
    Stack m l K N b ηBits × State ↪ List Bool :=
  encPair (encStack m l K N b ηBits) encState

private structure ReplayBound (root : Context m) (rounds depth width : ℕ)
    (c : Context m) : Prop where
  modulus_eq : c.modulus = root.modulus
  roof_eq : c.roof = root.roof
  frame_le : c.frameAllowance ≤ root.frameAllowance
  environment : c.ValidEnvironment
  group : c.ValidGroup
  kind : c.KindBound rounds depth
  ordinal : c.OrdinalBound width

private theorem ReplayBound.initial {c : Context m} {rounds depth width : ℕ}
    (henv : c.ValidEnvironment) (hgroup : c.ValidGroup) (hkind : c.KindBound rounds depth)
    (hlen : (encContext c).length ≤ width) : ReplayBound c rounds depth width c := by
  refine ⟨rfl, rfl, le_rfl, henv, hgroup, hkind, ?_⟩
  intro r hr
  have he := Option.mem_def.mp hr
  simp only [encContext_apply, encContextFields, he, encOption_some, List.length_cons,
    encRow_apply, encRowFields, encKeptVisitInput_apply, encKeptVisitInputFields,
    length_encPair] at hlen
  omega

private theorem ReplayBound.step {root c : Context m} {rounds depth width N : ℕ}
    (h : ReplayBound root rounds depth width c) (p : EstimatorParams) (q : Request K)
    (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth) (hport : (encNat N).length ≤ width)
    (hq : (encRequest K q).length ≤ width) :
    ReplayBound root rounds depth width (c.step p rounds N q) := by
  obtain ⟨hm, hr⟩ := c.step_constants p rounds N q
  exact ⟨hm.trans h.modulus_eq, hr.trans h.roof_eq,
    (c.frameAllowance_step_le p rounds N q).trans h.frame_le,
    c.validEnvironment_step p rounds N q h.environment, c.validGroup_step p rounds N q h.group,
    c.kindBound_step p rounds N depth q hdepth h.kind,
    c.ordinalBound_step p rounds N width q hN hport hq h.ordinal⟩

private def replayWidth (root : Context m) (depth width : ℕ) : ℕ :=
  28 * root.frameAllowance + 292 * (encContext root).length + 4 * (depth + m + 2) + width + 240

private theorem ReplayBound.length_le {root c : Context m} {rounds depth width : ℕ}
    (h : ReplayBound root rounds depth width c) :
    (encContext c).length ≤ replayWidth root depth width := by
  have hp : (encNat c.modulus).length ≤ (encContext root).length := by
    rw [h.modulus_eq]
    simp only [encContext_apply, encContextFields, length_encPair]
    omega
  have hr : (encNat c.roof).length ≤ (encContext root).length := by
    rw [h.roof_eq]
    simp only [encContext_apply, encContextFields, length_encPair]
    omega
  unfold replayWidth
  generalize (encContext root).length = rootLength at hp hr ⊢
  cases hc : c.row with
  | none =>
    simp only [encContext_apply, encContextFields, hc, encOption_none, length_encPair,
      List.length_nil]
    omega
  | some r =>
    have hm : r ∈ c.row := Option.mem_def.mpr hc
    obtain ⟨σ, hσ⟩ := h.environment.2 r hm
    have _ : NeZero c.modulus := ⟨h.environment.1.ne_zero⟩
    have he := length_encEnvData_ofEnv_le σ
    rw [← hσ] at he
    have hkind := (RowKind.length_encoding_le_depth m rounds r.task.kind).trans
      (show r.task.kind.depth rounds + m + 2 ≤ depth + m + 2 by
        have := h.kind r hm
        omega)
    have hframe := h.frame_le
    change (c.row.map Row.frameAllowance).getD 0 ≤ root.frameAllowance at hframe
    simp only [hc, Option.map_some, Option.getD_some, Row.frameAllowance] at hframe
    have hpos := RowTaskData.one_le_frameRate m
    have hclock := Nat.mul_le_mul_right r.query.budget hpos
    rw [Nat.one_mul] at hclock
    have hg : (encNat r.query.producingGroup).length ≤ r.query.budget := by
      have hh := h.group r hm
      unfold groups at hh
      exact (length_encNat_le_self _).trans ((Nat.le_of_lt_succ hh).trans (Nat.log_le_self _ _))
    have ht := r.task.length_encRowTaskData_le
    have ho := h.ordinal r hm
    simp only [encContext_apply, encContextFields, hc, encOption_some, List.length_cons,
      encRow_apply, encRowFields, encKeptVisitInput_apply, encKeptVisitInputFields,
      length_encPair, encUnary_apply, List.length_replicate]
    omega

/-- Reconstruct the controller parameters from the active request and saved frames. The
budget is linear in the stack length and in the workspace of the initializer. -/
theorem reconstruct_inSpace {α : Type} (m l K N b ηBits rounds : ℕ) (p : EstimatorParams)
    (encA : α ↪ List Bool) (init : α → Context m) {workspace : α → ℕ}
    (hinit : ComputableInSpace init encA encContext workspace)
    (hlog : (fun a => Nat.log2 (encA a).length) ≼ workspace)
    (depth : ℕ) (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (henv : ∀ a, (init a).ValidEnvironment) (hgroup : ∀ a, (init a).ValidGroup)
    (hkind : ∀ a, ∀ r ∈ (init a).row, r.task.kind.depth rounds ≤ depth) :
    ComputableInSpace (ProcSystem.reconstruct init (fun c q => c.step p rounds N q))
      (encPair (encStack m l K N b ηBits) encA) encContext
      (fun s => (encStack m l K N b ηBits s.1).length + workspace s.2) := by
  let S := Stack m l K N b ηBits × α
  let B := fun s : S => (encStack m l K N b ηBits s.1).length + workspace s.2
  let width := fun s : S =>
    (encStack m l K N b ηBits s.1).length + (encContext (init s.2)).length + (encNat N).length
  let W := fun s : S => replayWidth (init s.2) depth (width s)
  let Inv := fun (s : S) (c : Context m) => ReplayBound (init s.2) rounds depth (width s) c
  have hStack : (fun s : S => (encStack m l K N b ηBits s.1).length) ≼ B :=
    .of_le fun _ => Nat.le_add_right _ _
  have hSpace : (fun s : S => workspace s.2) ≼ B := .of_le fun _ => Nat.le_add_left _ _
  have hLog := (hlog.comp (Prod.snd : S → α)).trans hSpace
  refine ProcSystem.reconstruct_invariant (B := B) (Inv := Inv) (W := W)
    hinit (step_inSpace p rounds N) (hStack.add hLog) hSpace
    ?_ ?_ (fun _ _ h => h.length_le) ?_
  · intro s
    refine ⟨rfl, rfl, le_rfl, henv s.2, hgroup s.2, hkind s.2, ?_⟩
    intro r hr
    have he : (init s.2).row = some r := Option.mem_def.mp hr
    simp only [width, encContext_apply, encContextFields, he, encOption_some, List.length_cons,
      encRow_apply, encRowFields, encKeptVisitInput_apply, encKeptVisitInputFields,
      length_encPair]
    omega
  · intro active waiting a f p' hf h
    have hf' : (encRequest K f.1).length ≤ (encStack m l K N b ηBits (active, waiting)).length :=
      (length_le_encPair_left _ _ f).trans
        ((length_le_encList_of_mem _ hf).trans
          (length_le_encPair_right _ _ (active, waiting)))
    exact h.step p f.1 hN hdepth (by dsimp only [width]; omega)
      (by dsimp only [width]; omega)
  · have hLen : (fun s : S => (encContext (init s.2)).length) ≼ B :=
      (hinit.length_le.comp Prod.snd).trans_le fun _ => Nat.le_add_left _ _
    have hWidth : width ≼ B := (hStack.add hLen).add (.const _ _)
    have hAllow : (fun s : S => (init s.2).frameAllowance) ≼ B :=
      (BigOLe.of_le fun s : S => (init s.2).frameAllowance_le).trans
        (hLen.const_mul (RowTaskData.frameRate m + 1))
    exact (((hAllow.const_mul 28).add (hLen.const_mul 292)).add (.const _ _)).add hWidth
      |>.add (.const _ _)

private theorem ReplayBound.ownerRow {root c : Context m} {rounds depth width : ℕ}
    (h : ReplayBound root rounds depth width c) (f : TerminalFrame)
    {r : Row m} (hr : c.row = some r) (hf : (encTerminalFrame f).length ≤ width) :
    ReplayBound root rounds depth width {c with row := some (f.ownerRow r)} := by
  refine ⟨h.modulus_eq, h.roof_eq, ?_, ⟨h.environment.1, ?_⟩, ?_, ?_, ?_⟩
  · simpa only [Context.frameAllowance, hr, Option.map_some, Option.getD_some,
      Row.frameAllowance, TerminalFrame.ownerRow] using h.frame_le
  · rintro row hrow
    obtain rfl := Option.some.inj (Option.mem_def.mp hrow)
    exact h.environment.2 r (Option.mem_def.mpr hr)
  · rintro row hrow
    obtain rfl := Option.some.inj (Option.mem_def.mp hrow)
    exact (Nat.sub_le _ _).trans_lt (h.group r (Option.mem_def.mpr hr))
  · rintro row hrow
    obtain rfl := Option.some.inj (Option.mem_def.mp hrow)
    exact h.kind r (Option.mem_def.mpr hr)
  · rintro row hrow
    obtain rfl := Option.some.inj (Option.mem_def.mp hrow)
    exact (length_le_encPair_right encNat encNat (f.groupLag, f.descriptor)).trans hf

private theorem ReplayBound.terminalFrame {root c target : Context m}
    {rounds depth width N : ℕ} (h : ReplayBound root rounds depth width c)
    (p : EstimatorParams) (f : TerminalFrame)
    (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth) (hport : (encNat N).length ≤ width)
    (htags : Nat.card (DescriptorTerminal.Request 0) + 2 ≤ width)
    (hf : (encTerminalFrame f).length ≤ width)
    (hstep : f.replayStep p rounds N (some c) = some target) :
    ReplayBound root rounds depth width target := by
  simp only [TerminalFrame.replayStep, bind, Option.bind_some] at hstep
  obtain ⟨call, hcall, he⟩ := Option.bind_eq_some_iff.mp hstep
  have he := Option.some.inj he
  subst target
  cases hr : c.row with
  | none => simp [TerminalFrame.read, TerminalFrame.owner, hr] at hcall
  | some r =>
    simp only [TerminalFrame.read, TerminalFrame.owner, hr, bind, Option.bind_some] at hcall
    split at hcall
    · cases hk : DescriptorTerminal.kindAt m f.descriptor with
      | none => simp [hk] at hcall
      | some κ =>
        simp only [hk, Option.bind_some] at hcall
        let r' := f.ownerRow r
        let owner : Context m := { c with row := some r' }
        let req : DescriptorTerminal.Request 0 := κ.terminalRequest
        change owner.terminalRead p rounds N req = some call at hcall
        have howner : ReplayBound root rounds depth width owner := h.ownerRow f hr hf
        have hq : (encRequest 0 (.descriptor req)).length ≤ width := by
          change (encFinite (DescriptorTerminal.Request 0) req).length + 2 ≤ width
          exact (Nat.add_le_add_right (length_encFinite_lt req).le 2).trans htags
        have hnext : owner.step p rounds N (.descriptor req) =
            {c with row := some (Row.ofCall call.row)} := by
          have hd : req.delegatesTerminal = true := κ.terminalRequest_delegates
          simp only [Context.step, Request.onReplay, Context.replay, Context.replayDescriptor,
            entersChild, Context.childRow, hd, Bool.true_or,
            DescriptorTerminal.Request.productMotion_of_delegate hd, Option.isSome_none,
            Bool.false_eq_true, ↓reduceIte, hcall, Option.map_some]
          rfl
        rw [← hnext]
        exact howner.step p (.descriptor req) hN hdepth hport hq
    · simp at hcall

private theorem ReplayBound.terminalReplay {root c target : Context m}
    {rounds depth width N : ℕ} (h : ReplayBound root rounds depth width c)
    (p : EstimatorParams) {frames : List TerminalFrame}
    (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth) (hport : (encNat N).length ≤ width)
    (htags : Nat.card (DescriptorTerminal.Request 0) + 2 ≤ width)
    (hframes : ∀ f ∈ frames, (encTerminalFrame f).length ≤ width)
    (hresult : TerminalFrame.replay p rounds N c frames = some target) :
    ReplayBound root rounds depth width target := by
  induction frames generalizing target with
  | nil =>
    cases hresult
    exact h
  | cons f older ih =>
    change f.replayStep p rounds N (TerminalFrame.replay p rounds N c older) =
      some target at hresult
    cases hp : TerminalFrame.replay p rounds N c older with
    | none => simp [TerminalFrame.replayStep, hp] at hresult
    | some parent =>
      have hparent := ih (fun g hg => hframes g (List.mem_cons_of_mem _ hg)) hp
      rw [hp] at hresult
      exact hparent.terminalFrame p f hN hdepth hport htags
        (hframes f (List.mem_cons_self ..)) hresult

private theorem ReplayBound.sourceRow {root c : Context m} {rounds depth width N : ℕ}
    (h : ReplayBound root rounds depth width c) (p : EstimatorParams) (f : TerminalFrame)
    (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth) (hport : (encNat N).length ≤ width)
    (htags : Nat.card (DescriptorTerminal.Request 0) + 2 ≤ width)
    (hf : (encTerminalFrame f).length ≤ width)
    {call : RowCallData m} (hread : f.sourceFirstRead p rounds N c = some call) :
    ReplayBound root rounds depth width {c with row := some (Row.ofCall call)} := by
  obtain ⟨⟨owner, row⟩, hs, hfirst⟩ := Option.bind_eq_some_iff.mp hread
  change owner.firstRead p rounds N = some call at hfirst
  obtain ⟨_, _, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨owner', ho, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨_, _, he⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj he)
  cases hr : c.row with
  | none => simp [TerminalFrame.owner, hr] at ho
  | some r =>
    simp only [TerminalFrame.owner, hr, bind, Option.bind_some] at ho
    split at ho
    · obtain rfl := Option.some.inj ho
      let req : DescriptorTerminal.Request 0 := .product .left
      have hq : (encRequest 0 (.descriptor req)).length ≤ width :=
        (Nat.add_le_add_right (length_encFinite_lt req).le 2).trans htags
      have hm : req.productMotion = some none := DescriptorTerminal.Request.productMotion_left 0
      have hnext : ({c with row := some (f.ownerRow r)} : Context m).step p rounds N
          (.descriptor req) = {c with row := some (Row.ofCall call)} := by
        simp only [Context.step, Request.onReplay, Context.replay, Context.replayDescriptor,
          entersChild, Context.childRow, hm, Option.isSome_some, Bool.or_true,
          ↓reduceIte, hfirst, Option.map_some]
      rw [← hnext]
      exact (h.ownerRow f hr hf).step p (.descriptor req) hN hdepth hport hq
    · cases ho

/-- Replay the chain in space linear in the encoded records and the caller's workspace.
A single reconstructed context is kept while folding from the outermost frame. -/
theorem TerminalFrame.replay_inSpace {α : Type} {enc : α ↪ List Bool} {B : α → ℕ}
    (p : EstimatorParams) (rounds N depth : ℕ) {root : α → Context m}
    {frames : α → List TerminalFrame}
    (hc : ComputableInSpace root enc encContext B)
    (hf : ComputableInSpace frames enc (encList encTerminalFrame) B)
    (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (henv : ∀ a, (root a).ValidEnvironment) (hgroup : ∀ a, (root a).ValidGroup)
    (hkind : ∀ a, ∀ r ∈ (root a).row, r.task.kind.depth rounds ≤ depth) :
    ComputableInSpace (fun x => replay p rounds N (root x) (frames x)) enc
      (encOption encContext) B := by
  let width (x : α) := (encContext (root x)).length + (encList encTerminalFrame (frames x)).length +
    (encNat N).length + (Nat.card (DescriptorTerminal.Request 0) + 2)
  let W (x : α) := replayWidth (root x) depth (width x) + 1
  let Inv (x : α) (c : Option (Context m)) := ∀ y ∈ c, ReplayBound (root x) rounds depth (width x) y
  refine budget_foldr_invariant (Inv := Inv) (B := W)
    (TerminalFrame.replayStep_inSpace p rounds N) hf (budget_optionSome hc) ?_ ?_ ?_ ?_
  · intro a c hmem
    have he : root a = c := by simpa only [Option.mem_some_iff] using hmem
    subst c
    exact ReplayBound.initial (henv a) (hgroup a) (hkind a) (by dsimp only [width]; omega)
  · intro a f parent hf' hparent next hnext
    cases parent with
    | none => simp [replayStep] at hnext
    | some c =>
      have h := hparent c (by simp)
      have hlen := length_le_encList_of_mem encTerminalFrame hf'
      exact h.terminalFrame p f hN hdepth (by dsimp only [width]; omega)
        (by dsimp only [width]; omega) (by dsimp only [width]; omega) (Option.mem_def.mp hnext)
  · intro a c h
    cases c with
    | none => simp [W]
    | some y =>
      have hlen := (h y (by simp)).length_le
      simp only [encOption_some, List.length_cons, W]
      omega
  · have hallow := (BigOLe.of_le fun x => (root x).frameAllowance_le).trans
      (hc.length_le.const_mul (RowTaskData.frameRate m + 1))
    have hwidth : width ≼ B :=
      ((hc.length_le.add hf.length_le).add (.const _ _)).add (.const _ _)
    exact ((((hallow.const_mul 28).add (hc.length_le.const_mul 292)).add
      (.const _ _)).add hwidth).add (.const _ _) |>.add (.const _ _)


/-- Frame the binary cursor before the encoded stack of terminal records. -/
abbrev encTerminalState : ℕ × List TerminalFrame ↪ List Bool :=
  encPair encNat (encList encTerminalFrame)

/-- Popping a terminal record reconstructs its owner in the common register budget. -/
theorem TerminalFrame.budget_popStack {α : Type} {enc : α ↪ List Bool} {B : α → ℕ}
    (p : EstimatorParams) (rounds N depth : ℕ) {root : α → Context m}
    {frames : α → List TerminalFrame} {v : α → ℕ}
    (hc : ComputableInSpace root enc encContext B)
    (hf : ComputableInSpace frames enc (encList encTerminalFrame) B)
    (hv : ComputableInSpace v enc encNat B)
    (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (henv : ∀ a, (root a).ValidEnvironment) (hgroup : ∀ a, (root a).ValidGroup)
    (hkind : ∀ a, ∀ r ∈ (root a).row, r.task.kind.depth rounds ≤ depth) :
    ComputableInSpace (fun x => popStack p rounds N (root x) (frames x) (v x))
      enc (encOption encTerminalState) B := by
  let older := budget_tail hf
  let first := budget_headD ⟨0, 0⟩ hf
  let hparent := replay_inSpace p rounds N depth hc older hN hdepth henv hgroup hkind
  let hctx := budget_optionGetD ⟨0, 0, none⟩ hparent
  let hout := (budget_pop_unpop p rounds N first hctx hv).1
  let hvalid := budget_boolAnd (budget_boolNot (budget_isEmpty hf))
    (budget_boolAnd (budget_optionIsSome hparent) (budget_optionIsSome hout))
  refine (budget_ite hvalid (budget_optionSome (budget_prod (budget_optionGetD 0 hout) older))
    (budget_const none)).of_enc_eq ?_
  intro x
  cases frames x with
  | nil => simp [popStack]
  | cons f tail =>
    cases hc' : replay p rounds N (root x) tail with
    | none => simp [popStack, hc']
    | some c =>
      cases h' : f.pop p rounds N c (v x) <;> simp [popStack, hc', h']

/-- Testing a guessed predecessor reconstructs its owner and prepends the checked record
only after its inverse succeeds. -/
theorem TerminalFrame.budget_unpopStack {α : Type} {enc : α ↪ List Bool} {B : α → ℕ}
    (p : EstimatorParams) (rounds N depth : ℕ) {root : α → Context m}
    {older : α → List TerminalFrame} {f : α → TerminalFrame} {v : α → ℕ}
    (hc : ComputableInSpace root enc encContext B)
    (hold : ComputableInSpace older enc (encList encTerminalFrame) B)
    (hf : ComputableInSpace f enc encTerminalFrame B) (hv : ComputableInSpace v enc encNat B)
    (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (henv : ∀ a, (root a).ValidEnvironment) (hgroup : ∀ a, (root a).ValidGroup)
    (hkind : ∀ a, ∀ r ∈ (root a).row, r.task.kind.depth rounds ≤ depth) :
    ComputableInSpace (fun x => unpopStack p rounds N (root x) (older x) (f x) (v x))
      enc (encOption encTerminalState) B := by
  let hparent := replay_inSpace p rounds N depth hc hold hN hdepth henv hgroup hkind
  let hctx := budget_optionGetD ⟨0, 0, none⟩ hparent
  let hout := (budget_pop_unpop p rounds N hf hctx hv).2
  let hvalid := budget_boolAnd (budget_optionIsSome hparent) (budget_optionIsSome hout)
  refine (budget_ite hvalid
    (budget_optionSome (budget_prod (budget_optionGetD 0 hout) (budget_cons hf hold)))
    (budget_const none)).of_enc_eq ?_
  intro x
  cases hc' : replay p rounds N (root x) (older x) with
  | none => simp [unpopStack, hc']
  | some c =>
    cases h : (f x).unpop p rounds N c (v x) <;> simp [unpopStack, hc', h]


private theorem TerminalFrame.budget_candidateRange {α : Type} {enc : α ↪ List Bool}
    {B : α → ℕ} (m walk N : ℕ) {q : α → KeptVisitInput} {f : α → TerminalFrame}
    (hq : ComputableInSpace q enc encKeptVisitInput B)
    (hf : ComputableInSpace f enc encTerminalFrame B) :
    ComputableInSpace (fun x => decide ((f x).groupLag ≤ (q x).producingGroup ∧
      (f x).descriptor < count m walk N (q x) (f x).groupLag)) enc encBool B :=
  let hlag := encTerminalFrame_groupLag_budget hf
  budget_decideAnd (budget_natLe hlag (encKeptVisitInput_producingGroup_budget hq))
    (budget_natLt (encTerminalFrame_descriptor_budget hf) (budget_count m walk N hq hlag))

private theorem TerminalFrame.budget_searchAt {α : Type} {enc : α ↪ List Bool} {B : α → ℕ}
    (m walk N : ℕ) {q : α → KeptVisitInput} {b : α → Bool} {after : α → Option TerminalFrame}
    (hq : ComputableInSpace q enc encKeptVisitInput B)
    (hb : ComputableInSpace b enc encBool B)
    (ha : ComputableInSpace after enc (encOption encTerminalFrame) B) :
    ComputableInSpace (fun x => searchAt m walk N (q x) (b x) (after x))
      enc (Tour.encSub encTerminalFrame) B := by
  let hi := budget_optionGetD ⟨0, 0⟩ ha
  have hn := budget_iteProp (budget_candidateRange m walk N hq hi)
    (budget_nextCandidate m walk N hq hb hi) (budget_const Tour.Sub.exit)
  exact (budget_ite (budget_optionIsSome ha) hn
    (budget_firstCandidate m walk N hq hb)).of_enc_eq fun x => by
      cases after x <;> rfl

private theorem TerminalFrame.budget_stackQuery {α : Type} {enc : α ↪ List Bool} {B : α → ℕ}
    (p : EstimatorParams) (rounds N depth : ℕ) {root : α → Context m}
    {frames : α → List TerminalFrame}
    (hc : ComputableInSpace root enc encContext B)
    (hf : ComputableInSpace frames enc (encList encTerminalFrame) B)
    (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (henv : ∀ a, (root a).ValidEnvironment) (hgroup : ∀ a, (root a).ValidGroup)
    (hkind : ∀ a, ∀ r ∈ (root a).row, r.task.kind.depth rounds ≤ depth) :
    ComputableInSpace (fun x => stackQuery p rounds N (root x) (frames x))
      enc (encOption encKeptVisitInput) B := by
  let hctx := replay_inSpace p rounds N depth hc hf hN hdepth henv hgroup hkind
  exact (budget_query (budget_optionGetD ⟨0, 0, none⟩ hctx)).of_enc_eq fun x => by
    cases h : replay p rounds N (root x) (frames x) <;> simp [stackQuery, Context.query, h]

/-- Enter or advance the completion search without materializing the predecessor list. The
workspace bound includes replay and checking a guessed candidate at the replayed group. -/
theorem TerminalFrame.budget_searchStack {α : Type} {enc : α ↪ List Bool} {B : α → ℕ}
    (p : EstimatorParams) (rounds N depth : ℕ) {root : α → Context m}
    {frames : α → List TerminalFrame} {b : α → Bool} {after : α → Option TerminalFrame}
    (hc : ComputableInSpace root enc encContext B)
    (hf : ComputableInSpace frames enc (encList encTerminalFrame) B)
    (hb : ComputableInSpace b enc encBool B)
    (ha : ComputableInSpace after enc (encOption encTerminalFrame) B)
    (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (henv : ∀ a, (root a).ValidEnvironment) (hgroup : ∀ a, (root a).ValidGroup)
    (hkind : ∀ a, ∀ r ∈ (root a).row, r.task.kind.depth rounds ≤ depth) :
    ComputableInSpace (fun x => searchStack p rounds N (root x) (frames x) (b x) (after x))
      enc (Tour.encSub encTerminalFrame) B := by
  let hquery := budget_stackQuery p rounds N depth hc hf hN hdepth henv hgroup hkind
  let hq := budget_optionGetD ⟨0, 0, 0⟩ hquery
  exact (budget_ite (budget_optionIsSome hquery)
    (budget_searchAt m p.walk N hq hb ha) (budget_const Tour.Sub.exit)).of_enc_eq fun x => by
      cases h : stackQuery p rounds N (root x) (frames x) <;> simp [searchStack, h]

/-- The completion queries run in the common register budget, leaving the cursor untouched
on rejection. The state and answer encodings both keep the binary record stack compact. -/
theorem TerminalFrame.budget_completionOracle {α : Type} {enc : α ↪ List Bool} {B : α → ℕ}
    (p : EstimatorParams) (rounds N depth : ℕ) {root : α → Context m}
    {request : α → CompletionRequest} {v : α → ℕ}
    (hc : ComputableInSpace root enc encContext B)
    (hr : ComputableInSpace request enc encCompletionRequest B)
    (hv : ComputableInSpace v enc encNat B)
    (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (henv : ∀ a, (root a).ValidEnvironment) (hgroup : ∀ a, (root a).ValidGroup)
    (hkind : ∀ a, ∀ r ∈ (root a).row, r.task.kind.depth rounds ≤ depth) :
    ComputableInSpace (fun x => completionOracle p rounds N (root x) (request x) (v x))
      enc (encPair encCompletionAnswer encNat) B := by
  let hargs := budget_optionGetD ⟨[], none⟩ hr
  let hframes := encCompletionMove_frames_budget hargs
  let hcandidate := encCompletionMove_candidate_budget hargs
  let hf := budget_optionGetD ⟨0, 0⟩ hcandidate
  let hpop := budget_popStack p rounds N depth hc hframes hv hN hdepth henv hgroup hkind
  let hunpop := budget_unpopStack p rounds N depth hc hframes hf hv hN hdepth henv hgroup hkind
  let hmove := budget_ite (budget_optionIsSome hcandidate) hunpop hpop
  let hz := budget_optionGetD (0, []) hmove
  let hok := budget_boolAnd (budget_optionIsSome hr) (budget_optionIsSome hmove)
  refine (budget_ite hok
    (budget_prod (budget_optionSome (budget_sumInr (encB := encNat) hz.snd')) hz.fst')
    (budget_prod (budget_const none) hv)).of_enc_eq ?_
  intro x
  cases request x with
  | none => simp [completionOracle]
  | some args =>
    obtain ⟨frames, _ | f⟩ := args
    · cases h : popStack p rounds N (root x) frames (v x) <;>
        simp [completionOracle, completionAnswer, h]
    · cases h : unpopStack p rounds N (root x) frames f (v x) <;>
        simp [completionOracle, completionAnswer, h]


private theorem waiting_inSpace (m l K N b ηBits : ℕ) :
    ComputableInSpace (fun x : Stack m l K N b ηBits => x.2.map Prod.fst)
      (encStack m l K N b ηBits) (encList (encRequest K))
      fun x => (encStack m l K N b ηBits x).length := by
  let eq := encRequest K
  let el := encList eq
  let ez := encOption (encSigma (encFinite Kind) fun k => (controller m l K N b ηBits k).enc)
  let ef := encPair eq ez
  have hstep := budget_cons (snd el ef).fst' (fst el ef)
  have hg (f : Request K × Option (Σ k, (controller m l K N b ηBits k).Z))
      (lq : List (Request K)) :
      (el (f.1 :: lq)).length ≤ (el lq).length + 2 * ((ef f).length + 1) := by
    change (encList eq (f.1 :: lq)).length ≤ _
    rw [encList_cons, List.length_append, length_frame]
    have hlen := length_le_encPair_left eq ez f
    dsimp only [el, ef]
    omega
  refine (budget_foldr hstep hg (snd eq (encList ef)) (budget_const [])).of_enc_eq ?_
  rintro ⟨q, waiting⟩
  congr 1
  induction waiting with
  | nil => rfl
  | cons f waiting ih => simp only [List.foldr_cons, List.map_cons, ih]

private theorem invocation_inSpace {α : Type} (m l K N b ηBits rounds : ℕ)
    (p : EstimatorParams) (encA : α ↪ List Bool) (init : α → Context m)
    (hReplay : ComputableInSpace
      (ProcSystem.reconstruct init (fun c q => c.step p rounds N q))
      (encPair (encStack m l K N b ηBits) encA) encContext
        fun s => (encStack m l K N b ηBits s.1).length + Nat.log2 (encA s.2).length) :
    ComputableInSpace (Invocation.reconstruct p rounds init)
      (encPair (encStack m l K N b ηBits) encA) (encInvocation m K)
      fun s => (encStack m l K N b ηBits s.1).length + Nat.log2 (encA s.2).length := by
  let e := encStack m l K N b ηBits
  have hr := budget_registers (encR := e) (encA := encA) (.refl _)
  have hf := budget_headD ((.row .enter : Request K), none) hr.snd'
  have hp := budget_comp_linear (candidatePair_inSpace K) hf.fst'
  have hact := budget_comp_linear (scopeAction_inSpace m l K N b ηBits) hr
  have hw := budget_comp_linear (waiting_inSpace m l K N b ηBits) hr
  refine (encInvocation_mk_budget m K hReplay hr.fst' hp hact hw).of_enc_eq ?_
  rintro ⟨⟨q, waiting⟩, a⟩
  cases waiting <;> rfl

private abbrev ReplayRoot (m rounds depth : ℕ) :=
  {c : Context m // c.ValidEnvironment ∧ c.ValidGroup ∧ c.KindBound rounds depth}

private abbrev encReplayRoot (m rounds depth : ℕ) : ReplayRoot m rounds depth ↪ List Bool :=
  (Function.Embedding.subtype _).trans encContext

private instance (m rounds depth : ℕ) : Inhabited (ReplayRoot m rounds depth) :=
  ⟨⟨⟨2, 0, none⟩, ⟨Nat.prime_two, by simp⟩, by simp [Context.ValidGroup],
    by simp [Context.KindBound]⟩⟩

private instance (K : ℕ) : Inhabited (Request K) := ⟨.row .enter⟩

private def ReplayRoot.step (p : EstimatorParams) {N depth rounds : ℕ}
    (hdepth : 20 + 8 * rounds ≤ depth) (c : ReplayRoot m rounds depth) (q : Request K) :
    ReplayRoot m rounds depth :=
  ⟨c.val.step p rounds N q, c.val.validEnvironment_step p rounds N q c.property.1,
    c.val.validGroup_step p rounds N q c.property.2.1,
    c.val.kindBound_step p rounds N depth q hdepth c.property.2.2⟩

private theorem ReplayRoot.reconstruct_val {Z : Type} (p : EstimatorParams)
    {N rounds depth : ℕ} (hdepth : 20 + 8 * rounds ≤ depth)
    (root : ReplayRoot m rounds depth) (q : Request K) (waiting : List (Request K × Z)) :
    (ProcSystem.reconstruct id (ReplayRoot.step p (N := N) hdepth) ((q, waiting), root)).val =
      ProcSystem.reconstruct Subtype.val (fun c q => c.step p rounds N q) ((q, waiting), root) := by
  induction waiting generalizing q with
  | nil => rfl
  | cons f waiting ih =>
    rw [ProcSystem.reconstruct_cons, ProcSystem.reconstruct_cons]
    change (ProcSystem.reconstruct id (ReplayRoot.step p (N := N) hdepth)
        ((f.1, waiting), root)).val.step p rounds N q = _
    rw [ih]

private theorem ReplayRoot.scanStack_val {Z : Type} [Inhabited Z] (p : EstimatorParams)
    {N rounds depth : ℕ} (hdepth : 20 + 8 * rounds ≤ depth)
    (root : ReplayRoot m rounds depth) (q : Request K) (waiting : List (Request K × Z)) (y : ℕ) :
    DescEndpointMap.scanStack (ReplayRoot.step p (N := N) hdepth) (fun q => !q.keepsScope)
        (fun (c, q) => c.val.endpointCheck p rounds N q) ((q, waiting), root)
        root.val.modulus y =
      DescEndpointMap.scanStack (fun c q => c.step p rounds N q) (fun q => !q.keepsScope)
        (fun (c, q) => c.endpointCheck p rounds N q) ((q, waiting), root.val)
        root.val.modulus y := by
  let step := fun (c : Context m) (q : Request K) => c.step p rounds N q
  let check := fun v : Context m × Request K => v.1.endpointCheck p rounds N v.2
  induction waiting generalizing q y with
  | nil => simp only [DescEndpointMap.scanStack_nil]
  | cons f waiting ih =>
    cases hq : (!q.keepsScope)
    · rw [DescEndpointMap.scanStack_push (ReplayRoot.step p hdepth) _ _ _ q f waiting _ _ hq,
        DescEndpointMap.scanStack_push step _ check _ q f waiting _ _ hq]
      simp only [ReplayRoot.reconstruct_val, ih]
      rfl
    · rw [DescEndpointMap.scanStack_stop (ReplayRoot.step p hdepth) _ _ _ q _ _ _ hq,
        DescEndpointMap.scanStack_stop step _ check _ q _ _ _ hq]


private theorem rootReplay_inSpace (m l K N b ηBits rounds depth : ℕ) (p : EstimatorParams)
    (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth) :
    let er := encReplayRoot m rounds depth
    let es := encPair (encStack m l K N b ηBits) er
    ComputableInSpace (ProcSystem.reconstruct id (ReplayRoot.step p (N := N) hdepth))
      es er fun s => (es s).length := by
  let er := encReplayRoot m rounds depth
  let es := encPair (encStack m l K N b ηBits) er
  have hc : ComputableInSpace Subtype.val er (encContext (m := m)) (fun s => (er s).length) :=
    (budget_id (enc := er) (.refl _)).of_enc_eq fun _ => rfl
  have h := reconstruct_inSpace m l K N b ηBits rounds p er Subtype.val hc
    (.of_le fun s => Nat.log2_le_self (er s).length) depth hN hdepth
    (fun s => s.property.1) (fun s => s.property.2.1) (fun s => s.property.2.2)
  refine (h.mono_le (fun s => ?_)).of_enc_eq fun ⟨⟨q, waiting⟩, root⟩ =>
    congrArg encContext (ReplayRoot.reconstruct_val p hdepth root q waiting)
  simp only [er, length_encPair]
  omega

private def Row.leafContext (r : Row m) (c : Context m) : DescriptorTour.LeafContext m :=
  ⟨r.task, c.roof, r.query.budget, r.slack, c.modulus, r.environment⟩

private theorem budget_leafContext {α : Type} {enc : α ↪ List Bool} {B : α → ℕ}
    {ctx : α → Context m} {row : α → Row m}
    (hc : ComputableInSpace ctx enc encContext B) (hr : ComputableInSpace row enc encRow B) :
    ComputableInSpace (fun x => (row x).leafContext (ctx x))
      enc DescriptorTour.encLeafContext B := by
  have hclock := encKeptVisitInput_budget_budget (encRow_query_budget hr)
  have hg := encKeptVisitInput_producingGroup_budget (encRow_query_budget hr)
  have hd := budget_groupSlack (budget_unaryToNat hclock) hg
  have hlen := hclock.length_le
  simp only [encUnary_apply, List.length_replicate] at hlen
  have hs : (fun x => (row x).slack) ≼ B :=
    (BigOLe.of_le fun _ => dyadicSlack_groups_le _ _).trans (hlen.add (.const 1 _))
  have hu : ComputableInSpace id encNat encUnary id := of_inO ComputableInO.natToUnary
  have hdu := budget_comp hu hd hs
  exact DescriptorTour.encLeafContext_mk_budget (encRow_task_budget hr)
    (encContext_roof_budget hc) (budget_unaryToNat hclock) hdu
    (encContext_modulus_budget hc) (encRow_environment_budget hr)

/-- A numbered exact leaf in a row reached by replaying the surrounding terminal records. -/
structure ExactOrigin where
  /-- The enclosing terminal records, innermost first. -/
  stack : List TerminalFrame
  /-- The exact descriptor's relative group and number. -/
  leaf : TerminalFrame
  deriving DecidableEq

/-- Frame the enclosing records before the exact descriptor address. -/
enc_structure encExactOrigin : ExactOrigin where
  stack : (encList encTerminalFrame), leaf : encTerminalFrame

private def ExactOrigin.context (p : EstimatorParams) (rounds N : ℕ) (root : Context m)
    (origin : ExactOrigin) : Option (Context m) :=
  (TerminalFrame.replay p rounds N root origin.stack).bind (origin.leaf.owner p N)

/-- Read the numbered descriptor at its replayed row. Forward moves return the incoming
port, and inverse moves take that port and return the outgoing port. -/
noncomputable def ExactOrigin.move {α : Type} {enc : α ↪ List Bool} (F : PairedTimeLayerFamily enc)
    (a : α) (p : EstimatorParams) (rounds N : ℕ) (root : Context m)
    (origin : ExactOrigin) (incoming : Option ℕ) (x : ℕ) : Option ℕ × ℕ :=
  let c := origin.context p rounds N root
  (c.bind fun c => c.row.map (fun r => (c, r))).elim (none, x) fun (c, r) =>
    let D := Desc.ofNat m N r.slack r.query.ordinal
    incoming.elim
      (D.exactVisit F a {p with roof := c.roof} r.task N r.query.budget r.slack
        c.modulus r.environment x)
      (D.exactUnvisit F a {p with roof := c.roof} r.task N r.query.budget r.slack
        c.modulus r.environment x)

section ExactOrigin
variable {α : Type} {enc : α ↪ List Bool} (F : PairedTimeLayerFamily enc) (a : α)
  (p : EstimatorParams) (rounds N : ℕ) (root : Context m)

private theorem ExactOrigin.context_spec {origin : ExactOrigin} {c : Context m}
    (h : origin.context p rounds N root = some c) :
    origin.leaf ∈ TerminalFrame.stackCandidates p rounds N root origin.stack := by
  obtain ⟨parent, hp, ho⟩ := Option.bind_eq_some_iff.mp h
  cases hr : parent.row with
  | none => simp [TerminalFrame.owner, hr] at ho
  | some r =>
    simp only [TerminalFrame.owner, hr, bind, Option.bind_some] at ho
    split at ho
    · rename_i hvalid
      simpa only [TerminalFrame.stackCandidates, TerminalFrame.stackQuery, hp, Option.bind_some,
        Context.query, hr, Option.map_some, Option.elim_some] using
        (TerminalFrame.mem_candidates.mpr hvalid)
    · simp at ho

/-- Reversing with the returned incoming port recovers the source of the same replayed
descriptor. An inverse success also certifies that its guessed incoming port was correct. -/
theorem ExactOrigin.move_eq_some_iff (origin : ExactOrigin) {x y incoming : ℕ} :
    origin.move F a p rounds N root none x = (some incoming, y) ↔
      ∃ outgoing, origin.move F a p rounds N root (some incoming) y = (some outgoing, x) := by
  cases hc : origin.context p rounds N root with
  | none => simp [move, hc]
  | some c =>
    cases hr : c.row with
    | none => simp [move, hc, hr]
    | some r =>
      simp only [move, hc, hr, Option.bind_some, Option.map_some, Option.elim_some,
        Option.elim_none]
      let D := Desc.ofNat m N r.slack r.query.ordinal
      have hrev (outgoing : ℕ) := D.exactUnvisit_eq_some_iff F a {p with roof := c.roof} r.task
        N r.query.budget r.slack c.modulus r.environment (x := x) (y := y) (q := incoming)
        (port := outgoing)
      exact ⟨fun h => ⟨_, (hrev (D.left % N)).mpr ⟨h, rfl⟩⟩,
        fun ⟨outgoing, h⟩ => ((hrev outgoing).mp h).1⟩

/-- A rejected read or inverse returns its supplied cursor. -/
theorem ExactOrigin.move_of_none (origin : ExactOrigin) (incoming : Option ℕ) (x : ℕ)
    (h : (origin.move F a p rounds N root incoming x).1 = none) :
    origin.move F a p rounds N root incoming x = (none, x) := by
  cases hc : origin.context p rounds N root with
  | none => simp [move, hc]
  | some c =>
    cases hr : c.row with
    | none => simp [move, hc, hr]
    | some r =>
      simp only [move, hc, hr, Option.bind_some, Option.map_some, Option.elim_some] at h ⊢
      let D := Desc.ofNat m N r.slack r.query.ordinal
      cases incoming with
      | none =>
        exact D.exactVisit_of_none F a {p with roof := c.roof} r.task
          N r.query.budget r.slack c.modulus r.environment x h
      | some q =>
        exact D.exactUnvisit_of_none F a {p with roof := c.roof} r.task
          N r.query.budget r.slack c.modulus r.environment x q h

private theorem ExactOrigin.move_valid {origin : ExactOrigin} {x y q : ℕ}
    (h : origin.move F a p rounds N root none x = (some q, y)) :
    origin.leaf ∈ TerminalFrame.stackCandidates p rounds N root origin.stack ∧ q < F.dIn := by
  cases hc : origin.context p rounds N root with
  | none => simp [move, hc] at h
  | some c =>
    cases hr : c.row with
    | none => simp [move, hc, hr] at h
    | some r =>
      simp only [move, hc, hr, Option.bind_some, Option.map_some, Option.elim_some,
        Option.elim_none] at h
      refine ⟨origin.context_spec p rounds N root hc, ?_⟩
      exact ((Desc.ofNat m N r.slack r.query.ordinal).exactVisit_bounds F a
        {p with roof := c.roof} r.task N r.query.budget r.slack c.modulus r.environment x h).2

private theorem ExactOrigin.move_source_target_lt {origin : ExactOrigin} {x y q : ℕ}
    (h : origin.move F a p rounds N root none x = (some q, y)) :
    x < F.dim a ∧ y < F.dim a := by
  cases hc : origin.context p rounds N root with
  | none => simp [move, hc] at h
  | some c =>
    cases hr : c.row with
    | none => simp [move, hc, hr] at h
    | some r =>
      simp only [move, hc, hr, Option.bind_some, Option.map_some, Option.elim_some,
        Option.elim_none] at h
      have hb := (Desc.ofNat m N r.slack r.query.ordinal).exactVisit_outPort F a
        {p with roof := c.roof} r.task N r.query.budget r.slack c.modulus r.environment x h
      obtain ⟨hx, _, hy, _⟩ := F.bounds_of_outPortNat_eq_some a hb
      exact ⟨hx, hy⟩

/-- Reconstruct the leaf owner in the common register budget and run the paired base
read with the original input read-only. The unary clock pays for the chosen group's
descriptor word. -/
theorem ExactOrigin.budget_move {ρ : Type} {er : ρ ↪ List Bool} {B : ρ × α → ℕ}
    (depth : ℕ) {root : ρ × α → Context m} {origin : ρ × α → ExactOrigin}
    {incoming : ρ × α → Option ℕ} {cursor : ρ × α → ℕ}
    (hc : ComputableInSpace root (encPair er enc) encContext B)
    (ho : ComputableInSpace origin (encPair er enc) encExactOrigin B)
    (hi : ComputableInSpace incoming (encPair er enc) (encOption encNat) B)
    (hx : ComputableInSpace cursor (encPair er enc) encNat B)
    (hcover : CoversContext er enc B) (hinput : (fun x => Nat.log2 (enc x.2).length) ≼ B)
    (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (henv : ∀ a, (root a).ValidEnvironment) (hgroup : ∀ a, (root a).ValidGroup)
    (hkind : ∀ a, ∀ r ∈ (root a).row, r.task.kind.depth rounds ≤ depth) :
    ComputableInSpace (fun x => (origin x).move F x.2 p rounds N (root x) (incoming x) (cursor x))
      (encPair er enc) PairedTimeLayerFamily.encExactMove B := by
  let hstack := encExactOrigin_stack_budget ho
  let hf := encExactOrigin_leaf_budget ho
  let hparent := TerminalFrame.replay_inSpace p rounds N depth hc hstack hN hdepth henv hgroup hkind
  let howner := TerminalFrame.budget_owner p N hf (budget_optionGetD ⟨0, 0, none⟩ hparent)
  let hctx := budget_optionGetD ⟨0, 0, none⟩ howner
  let hrow := encContext_row_budget hctx
  let hr := budget_optionGetD (emptyRow m) hrow
  let hj := encKeptVisitInput_ordinal_budget (encRow_query_budget hr)
  let hq := budget_ite (budget_optionIsSome hi)
    ((DescriptorTour.encRequest_exactUnvisit_inSpace hj (budget_optionGetD 0 hi)).weaken
      ((BigOLe.refl B).add (.refl B)))
    (DescriptorTour.encRequest_exactVisit_inSpace hj)
  let hreads := budget_let (S := fun a => Nat.log2 (enc a).length)
    (budget_prod (budget_leafContext hctx hr) (budget_prod hq hx))
    (DescriptorTour.exactOracle_inSpace F p N) hcover hinput
  let hdecode := optionElim (encE := encOption encNat) none
    (sumElim (budget_optionSome (budget_id (enc := encNat) (.refl _)))
      (budget_const (encIn := DescriptorTour.encNode) none))
  let hout := budget_prod (budget_comp_linear hdecode hreads.fst') hreads.snd'
  let hvalid := budget_boolAnd (budget_optionIsSome hparent) (budget_optionIsSome hrow)
  refine (budget_ite hvalid hout (budget_prod (budget_const none) hx)).of_enc_eq ?_
  intro x
  cases hp : TerminalFrame.replay p rounds N (root x) (origin x).stack with
  | none => simp [move, context, hp]
  | some parent =>
    cases hc' : (origin x).leaf.owner p N parent with
    | none => simp [move, context, hp, hc']
    | some ctx =>
      cases hr' : ctx.row with
      | none => simp [move, context, hp, hc', hr']
      | some row =>
        cases incoming x with
        | none =>
          simp only [move, context, hp, hc', hr', Option.bind_some, Option.getD_some,
            Option.map_some, Option.elim_some, Option.elim_none, Option.isSome_some,
            Bool.true_and, ↓reduceIte, Row.leafContext, Option.isSome_none, Bool.false_eq_true,
            DescriptorTour.exactOracle_visit]
          generalize (Desc.ofNat m N row.slack row.query.ordinal).exactVisit F x.2
            {p with roof := ctx.roof} row.task N row.query.budget row.slack
            ctx.modulus row.environment (cursor x) = r
          rcases r with ⟨_ | _, _⟩ <;> rfl
        | some q =>
          simp only [move, context, hp, hc', hr', Option.bind_some, Option.getD_some,
            Option.map_some, Option.elim_some, Option.isSome_some, Bool.true_and,
            ↓reduceIte, Row.leafContext, DescriptorTour.exactOracle_unvisit]
          generalize (Desc.ofNat m N row.slack row.query.ordinal).exactUnvisit F x.2
            {p with roof := ctx.roof} row.task N row.query.budget row.slack
            ctx.modulus row.environment (cursor x) q = r
          rcases r with ⟨_ | _, _⟩ <;> rfl

end ExactOrigin

namespace TerminalTour

/-- The exact edge records its checked incoming port before entering the completion chain.
This makes the next edge's inverse index a function of its node alone. -/
inductive Node where
  /-- The source of a numbered exact descriptor. -/
  | source (origin : ExactOrigin)
  /-- The exact edge has run and returned this incoming port. -/
  | arrived (origin : ExactOrigin) (incoming : ℕ)
  /-- The remaining endpoint maps to apply. -/
  | complete (stack : List TerminalFrame)
  deriving DecidableEq

/-- A source has no predecessors, an arrival has at most one source, and a completion
enumerates arriving exact edges and preceding completion records. -/
inductive Candidate where
  /-- Try the exact source of an arrived edge. -/
  | source
  /-- Try a predecessor stack with this extra head record. -/
  | completion (record : TerminalFrame)
  /-- Try this record and incoming port as an exact arrival. -/
  | arrival (record : TerminalFrame) (incoming : ℕ)
  deriving DecidableEq

/-- A tag, followed by a framed origin and binary port for arrivals, by the origin for
sources, or by the framed record list for completions. -/
enc_inductive encNode : Node where
  | source : encExactOrigin
  | arrived : encExactOrigin, encNat
  | complete : (encList encTerminalFrame)

/-- Tags distinguish the source, completion record, and framed arrival record with binary port. -/
enc_inductive encCandidate : Candidate where
  | source
  | completion : encTerminalFrame
  | arrival : encTerminalFrame, encNat

/-- A traversal query carries the local node and an optional predecessor index. Without an
index it takes the forward step. The cursor is held in shared state. -/
structure Query where
  /-- The current local node. -/
  node : Node
  /-- An inverse candidate or a forward step. -/
  candidate : Option Candidate

/-- Frame the node before the tagged optional candidate. -/
enc_structure encQuery : Query where
  node : encNode, candidate : (encOption encCandidate)

/-- A rejection, a binary start ordinal or count, or a returned node. -/
abbrev Answer := Option (ℕ ⊕ Node)

/-- The answer tag precedes a sum tag for a binary count or a returned node. -/
abbrev encAnswer : Answer ↪ List Bool := encOption (encSum encNat encNode)

/-- The optional request contains a framed node and a tagged optional predecessor. -/
abbrev encRequest : Option Query ↪ List Bool := encOption encQuery

/-- The framed phase, counters, node and candidate used by the terminal tour. -/
abbrev encFrame := Tour.encFrame encNode encCandidate

private def numbered (record : TerminalFrame) : ℕ → Candidate
  | 0 => .completion record
  | q + 1 => .arrival record q

private theorem numbered_inj {f g : TerminalFrame} {a b : ℕ}
    (h : numbered f a = numbered g b) : f = g ∧ a = b := by
  cases a <;> cases b <;> simp_all [numbered]

private def block (ports : ℕ) (f : TerminalFrame) : List Candidate :=
  (List.range (ports + 1)).map (numbered f)

private theorem block_eq (ports : ℕ) (f : TerminalFrame) :
    block ports f = .completion f :: (List.range ports).map (Candidate.arrival f) := by
  simp only [block, List.range_succ_eq_map, List.map_cons, List.map_map, numbered]
  rfl

private def candidates (p : EstimatorParams) (rounds N ports : ℕ) (root : Context m) :
    Node → List Candidate
  | .source _ => []
  | .arrived _ _ => [.source]
  | .complete frames =>
    (TerminalFrame.stackCandidates p rounds N root frames).flatMap (block ports)

private theorem candidates_completion_iff {p : EstimatorParams} {rounds N ports : ℕ}
    {root : Context m} {frames : List TerminalFrame} {f : TerminalFrame} :
    Candidate.completion f ∈ candidates p rounds N ports root (.complete frames) ↔
      f ∈ TerminalFrame.stackCandidates p rounds N root frames := by
  simp [candidates, block_eq, List.mem_flatMap, List.mem_map]

private theorem candidates_arrival_iff {p : EstimatorParams} {rounds N ports : ℕ}
    {root : Context m} {frames : List TerminalFrame} {f : TerminalFrame} {q : ℕ} :
    Candidate.arrival f q ∈ candidates p rounds N ports root (.complete frames) ↔
      f ∈ TerminalFrame.stackCandidates p rounds N root frames ∧ q < ports := by
  simp [candidates, block_eq, List.mem_flatMap, List.mem_map]

private theorem candidates_nodup (p : EstimatorParams) (rounds N ports : ℕ)
    (root : Context m) (node : Node) : (candidates p rounds N ports root node).Nodup := by
  cases node with
  | source => exact List.nodup_nil
  | arrived => simp [candidates]
  | complete frames =>
    exact List.nodup_flatMap_map
      ((TerminalFrame.completionTour_sound p rounds N root).nodup frames)
      (fun _ => List.nodup_range) (fun _ _ _ _ h => numbered_inj h)

private def beginBlock (ports : ℕ) (forward : Bool) : Tour.Sub TerminalFrame → Tour.Sub Candidate
  | .ask f => .ask (numbered f (if forward then 0 else ports))
  | _ => .exit

private def advanceBlock (ports : ℕ) (forward : Bool) (f : TerminalFrame) (j : ℕ)
    (next : Tour.Sub TerminalFrame) : Tour.Sub Candidate :=
  if forward then
    if j < ports then .ask (numbered f (j + 1)) else beginBlock ports true next
  else if 0 < j then .ask (numbered f (j - 1)) else beginBlock ports false next

private def orderedBlock (ports : ℕ) (forward : Bool) (f : TerminalFrame) : List Candidate :=
  if forward then block ports f else (block ports f).reverse

private theorem go_blocks (ports : ℕ) (b : Bool) (records : List TerminalFrame) :
    Tour.go (records.flatMap (orderedBlock ports b)) = beginBlock ports b (Tour.go records) := by
  cases records with
  | nil => rfl
  | cons f tail =>
    have h : orderedBlock ports b f ≠ [] := by
      cases b <;> simp [orderedBlock, block_eq]
    rw [List.flatMap_cons, go_nonempty_prefix h]
    cases b
    · change Tour.go ((List.range (ports + 1)).map (numbered f)).reverse = .ask (numbered f ports)
      rw [Tour.go_reverse_map_range]
      simp [Tour.atOrExit]
    · change Tour.go ((List.range (ports + 1)).map (numbered f)) = .ask (numbered f 0)
      rw [Tour.go_map_range]
      simp [Tour.atOrExit]

private theorem after_blocks (ports : ℕ) (b : Bool) (records : List TerminalFrame)
    (hd : records.Nodup) {f : TerminalFrame} (hf : f ∈ records) {j : ℕ} (hj : j ≤ ports) :
    Tour.go (Tour.after (numbered f j) (records.flatMap (orderedBlock ports b))) =
      advanceBlock ports b f j (Tour.go (Tour.after f records)) := by
  obtain ⟨prior, later, rfl⟩ := List.append_of_mem hf
  have hprior : f ∉ prior := fun h => (List.nodup_append.mp hd).2.2 f h f (by simp) rfl
  have hmem : numbered f j ∈ orderedBlock ports b f := by
    have hmem' : numbered f j ∈ block ports f :=
      List.mem_map.mpr ⟨j, List.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩
    cases b
    · exact List.mem_reverse.mpr hmem'
    · exact hmem'
  have hnot : numbered f j ∉ prior.flatMap (orderedBlock ports b) := by
    intro hn
    obtain ⟨g, hg, hgj⟩ := List.mem_flatMap.mp hn
    have hblock : numbered f j ∈ block ports g := by
      cases b
      · exact List.mem_reverse.mp hgj
      · exact hgj
    obtain ⟨i, _, hi⟩ := List.mem_map.mp hblock
    exact hprior ((numbered_inj hi).1 ▸ hg)
  have hstep := Tour.go_after_map_range (numbered f) (n := ports + 1) (i := j)
    (fun _ _ _ _ he => (numbered_inj he).2) (Nat.lt_succ_of_le hj) b
  rw [List.flatMap_append, List.flatMap_cons, ← List.append_assoc,
    go_after_block hnot hmem, Tour.after_append hprior, go_blocks]
  rw [show Tour.go (Tour.after (numbered f j) (orderedBlock ports b f)) = _ from hstep]
  cases b
  · by_cases h : 0 < j <;> simp [advanceBlock, h]
  · have hlt : j + 1 < ports + 1 ↔ j < ports := Nat.succ_lt_succ_iff
    by_cases h : j < ports <;> simp [advanceBlock, Tour.atOrExit, hlt, h]

private def searchSlot (m walk N ports : ℕ) (q : KeptVisitInput) (b : Bool)
    (f : TerminalFrame) (j : ℕ) : Tour.Sub Candidate :=
  if (f.groupLag ≤ q.producingGroup ∧ f.descriptor < TerminalFrame.count m walk N q f.groupLag) ∧
      j ≤ ports then
    advanceBlock ports b f j (TerminalFrame.searchAt m walk N q b (some f))
  else .exit

private def searchAt (m walk N ports : ℕ) (q : KeptVisitInput) (b : Bool) :
    Option Candidate → Tour.Sub Candidate
  | none => beginBlock ports b (TerminalFrame.searchAt m walk N q b none)
  | some .source => .exit
  | some (.completion f) => searchSlot m walk N ports q b f 0
  | some (.arrival f i) => searchSlot m walk N ports q b f (i + 1)

/-- Enter or advance the predecessor search. The completion record is followed by
its incoming-port candidates, then by the next record. -/
def search (p : EstimatorParams) (rounds N ports : ℕ) (root : Context m)
    (b : Bool) (node : Node) (after : Option Candidate) : Tour.Sub Candidate :=
  match node with
  | .source _ => .exit
  | .arrived _ _ => after.elim (.ask .source) (fun _ => .exit)
  | .complete stack =>
    (TerminalFrame.stackQuery p rounds N root stack).elim .exit fun q =>
      searchAt m p.walk N ports q b after

private theorem mem_orderedBlock {ports : ℕ} {b : Bool} {f : TerminalFrame} {i : Candidate} :
    i ∈ orderedBlock ports b f ↔ i ∈ block ports f := by
  cases b
  · exact List.mem_reverse
  · rfl

private theorem mem_blocks_iff {ports : ℕ} {b : Bool} {records : List TerminalFrame}
    {f : TerminalFrame} {j : ℕ} :
    numbered f j ∈ records.flatMap (orderedBlock ports b) ↔ f ∈ records ∧ j ≤ ports := by
  constructor
  · intro h
    obtain ⟨g, hg, hi⟩ := List.mem_flatMap.mp h
    obtain ⟨k, hk, hidx⟩ := List.mem_map.mp (mem_orderedBlock.mp hi)
    obtain ⟨rfl, rfl⟩ := numbered_inj hidx
    exact ⟨hg, Nat.lt_succ_iff.mp (List.mem_range.mp hk)⟩
  · rintro ⟨hf, hi⟩
    exact List.mem_flatMap.mpr ⟨f, hf, mem_orderedBlock.mpr
      (List.mem_map.mpr ⟨j, List.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩)⟩

private theorem searchSlot_spec (m walk N ports : ℕ) (q : KeptVisitInput) (b : Bool)
    (f : TerminalFrame) (j : ℕ) (hN : 0 < N) :
    let records := TerminalFrame.candidates m walk N q
    let sorted := if b then records else records.reverse
    searchSlot m walk N ports q b f j =
      Tour.go (Tour.after (numbered f j) (sorted.flatMap (orderedBlock ports b))) := by
  let records := TerminalFrame.candidates m walk N q
  let sorted := if b then records else records.reverse
  have hm : f ∈ sorted ↔ f ∈ records := by
    cases b
    · exact List.mem_reverse
    · rfl
  change _ = Tour.go (Tour.after (numbered f j) (sorted.flatMap (orderedBlock ports b)))
  by_cases h : f ∈ records ∧ j ≤ ports
  · have hd : sorted.Nodup := by
      cases b
      · simpa [sorted] using TerminalFrame.candidates_nodup m walk N q
      · exact TerminalFrame.candidates_nodup m walk N q
    have hg : (f.groupLag ≤ q.producingGroup ∧
        f.descriptor < TerminalFrame.count m walk N q f.groupLag) ∧ j ≤ ports :=
      ⟨TerminalFrame.mem_candidates.mp h.1, h.2⟩
    rw [searchSlot, ite_eq_left hg, after_blocks ports b sorted hd (hm.mpr h.1) h.2]
    have hn := TerminalFrame.searchAt_spec m walk N q b (some f) hN
    exact congrArg (advanceBlock ports b f j) hn
  · have hg : ¬ ((f.groupLag ≤ q.producingGroup ∧
        f.descriptor < TerminalFrame.count m walk N q f.groupLag) ∧ j ≤ ports) :=
      fun h' => h ⟨TerminalFrame.mem_candidates.mpr h'.1, h'.2⟩
    have hnot : numbered f j ∉ sorted.flatMap (orderedBlock ports b) :=
      fun h' => h ⟨hm.mp (mem_blocks_iff.mp h').1, (mem_blocks_iff.mp h').2⟩
    rw [searchSlot, ite_eq_right hg, Tour.after_of_not_mem hnot]
    rfl

private theorem searchAt_spec (m walk N ports : ℕ) (q : KeptVisitInput)
    (b : Bool) (previous : Option Candidate) (hN : 0 < N) :
    let records := TerminalFrame.candidates m walk N q
    let sorted := if b then records.flatMap (block ports) else
      (records.flatMap (block ports)).reverse
    searchAt m walk N ports q b previous =
      Tour.go (previous.elim sorted (fun i => Tour.after i sorted)) := by
  let records := TerminalFrame.candidates m walk N q
  let sorted := if b then records else records.reverse
  have hs : (if b then records.flatMap (block ports) else (records.flatMap (block ports)).reverse) =
      sorted.flatMap (orderedBlock ports b) := by
    cases b
    · simp only [sorted, Bool.false_eq_true, ↓reduceIte, List.reverse_flatMap]
      rfl
    · rfl
  change _ = Tour.go (previous.elim (if b then _ else _) (fun i => Tour.after i _))
  rw [hs]
  cases previous with
  | none =>
    have hfirst := TerminalFrame.searchAt_spec m walk N q b none hN
    change beginBlock ports b _ = Tour.go (sorted.flatMap (orderedBlock ports b))
    rw [go_blocks, hfirst]
    rfl
  | some i =>
    cases i with
    | source =>
      have hnot : Candidate.source ∉ sorted.flatMap (orderedBlock ports b) := by
        simp [List.mem_flatMap, mem_orderedBlock, block_eq, List.mem_map]
      rw [Option.elim_some, Tour.after_of_not_mem hnot]
      rfl
    | completion f => exact searchSlot_spec m walk N ports q b f 0 hN
    | arrival f j => exact searchSlot_spec m walk N ports q b f (j + 1) hN

private theorem search_spec (p : EstimatorParams) (rounds N ports : ℕ) (root : Context m)
    (b : Bool) (node : Node) (after : Option Candidate) (hN : 0 < N) :
    let l := candidates p rounds N ports root node
    let sorted := if b then l else l.reverse
    search p rounds N ports root b node after =
      Tour.go (after.elim sorted (fun i => Tour.after i sorted)) := by
  cases node with
  | source => cases b <;> cases after <;> rfl
  | arrived o q =>
    cases b <;> cases after <;> simp [search, candidates, Tour.go, Tour.after]
  | complete stack =>
    simp only [search, candidates, TerminalFrame.stackCandidates]
    cases h : TerminalFrame.stackQuery p rounds N root stack with
    | none => cases b <;> cases after <;> rfl
    | some q => exact searchAt_spec m p.walk N ports q b after hN

section SearchSpace

variable {α : Type} {enc : α ↪ List Bool} {B : α → ℕ}

private theorem budget_numbered {f : α → TerminalFrame} {j : α → ℕ}
    (hf : ComputableInSpace f enc encTerminalFrame B)
    (hj : ComputableInSpace j enc encNat B) :
    ComputableInSpace (fun x => numbered (f x) (j x)) enc encCandidate B := by
  let hs := encCandidate_arrival_inSpace hf (budget_natSub hj (budget_const 1))
  refine (budget_ite (budget_natIsZero hj) (encCandidate_completion_inSpace hf)
    (hs.weaken ((BigOLe.refl B).add (.refl B)))).of_enc_eq ?_
  intro x
  cases j x <;> rfl

private theorem budget_beginBlock (ports : ℕ) {b : α → Bool} {r : α → Tour.Sub TerminalFrame}
    (hb : ComputableInSpace b enc encBool B)
    (hr : ComputableInSpace r enc (Tour.encSub encTerminalFrame) B) :
    ComputableInSpace (fun x => beginBlock ports (b x) (r x))
      enc (Tour.encSub encCandidate) B := by
  let e := Tour.encSub encCandidate
  let hstop := budget_const (encIn := encBool) (encB := e)
    (Bs := fun b => (encBool b).length) Tour.Sub.exit
  let earg := encPair encBool encTerminalFrame
  let hgot := budget_const (encIn := earg) (encB := e) (Bs := fun x => (earg x).length)
    Tour.Sub.exit
  let hb' := fst encBool encTerminalFrame
  let hf' := snd encBool encTerminalFrame
  let hj := budget_ite hb' (budget_const (encB := encNat) 0) (budget_const ports)
  let hask := Tour.budget_subCandidate (budget_const false) (budget_numbered hf' hj)
  exact (budget_comp_linear (Tour.subCases_inSpace hstop hstop hstop hask hgot)
    (budget_prod hb hr)).of_enc_eq fun x => by
      cases r x <;> rfl

private theorem budget_advanceBlock (ports : ℕ)
    {b : α → Bool} {f : α → TerminalFrame} {j : α → ℕ} {r : α → Tour.Sub TerminalFrame}
    (hb : ComputableInSpace b enc encBool B)
    (hf : ComputableInSpace f enc encTerminalFrame B)
    (hj : ComputableInSpace j enc encNat B)
    (hr : ComputableInSpace r enc (Tour.encSub encTerminalFrame) B) :
    ComputableInSpace (fun x => advanceBlock ports (b x) (f x) (j x) (r x))
      enc (Tour.encSub encCandidate) B :=
  budget_ite hb
    (budget_iteProp (budget_natLt hj (budget_const ports))
      (Tour.budget_subCandidate (budget_const false) (budget_numbered hf (budget_natSucc hj)))
      (budget_beginBlock ports (budget_const true) hr))
    (budget_iteProp (budget_natLt (budget_const 0) hj)
      (Tour.budget_subCandidate (budget_const false)
        (budget_numbered hf (budget_natSub hj (budget_const 1))))
      (budget_beginBlock ports (budget_const false) hr))

private theorem budget_searchSlot (m walk N ports : ℕ)
    {q : α → KeptVisitInput} {b : α → Bool} {f : α → TerminalFrame} {j : α → ℕ}
    (hq : ComputableInSpace q enc encKeptVisitInput B)
    (hb : ComputableInSpace b enc encBool B)
    (hf : ComputableInSpace f enc encTerminalFrame B)
    (hj : ComputableInSpace j enc encNat B) :
    ComputableInSpace (fun x => searchSlot m walk N ports (q x) (b x) (f x) (j x))
      enc (Tour.encSub encCandidate) B :=
  budget_iteProp
    (budget_decideAnd (TerminalFrame.budget_candidateRange m walk N hq hf)
      (budget_natLe hj (budget_const ports)))
    (budget_advanceBlock ports hb hf hj (TerminalFrame.budget_searchAt m walk N hq hb
      (budget_optionSome hf))) (budget_const Tour.Sub.exit)

private theorem budget_searchAt (m walk N ports : ℕ)
    {q : α → KeptVisitInput} {b : α → Bool} {i : α → Option Candidate}
    (hq : ComputableInSpace q enc encKeptVisitInput B)
    (hb : ComputableInSpace b enc encBool B)
    (hi : ComputableInSpace i enc (encOption encCandidate) B) :
    ComputableInSpace (fun x => searchAt m walk N ports (q x) (b x) (i x))
      enc (Tour.encSub encCandidate) B := by
  let hc := budget_optionGetD .source hi
  let hisource := budget_comp_linear encCandidate_source_matches_inSpace hc
  let hcompletion := budget_comp_linear encCandidate_completion_field0?_inSpace hc
  let harrival := budget_comp_linear encCandidate_arrival_field0?_inSpace hc
  let hport := budget_comp_linear encCandidate_arrival_field1?_inSpace hc
  let hf := budget_optionGetD ⟨0, 0⟩
    (budget_ite (budget_optionIsSome hcompletion) hcompletion harrival)
  let hj := budget_ite (budget_optionIsSome hcompletion) (budget_const 0)
    (budget_natSucc (budget_optionGetD 0 hport))
  refine (budget_ite (budget_optionIsSome hi)
    (budget_ite hisource (budget_const Tour.Sub.exit)
      (budget_searchSlot m walk N ports hq hb hf hj))
    (budget_beginBlock ports hb (TerminalFrame.budget_searchAt m walk N hq hb
      (budget_const none)))).of_enc_eq ?_
  intro x
  cases i x with
  | none => rfl
  | some i => cases i <;> rfl

/-- The combined search replays the current row and computes at most one candidate block
position. Its workspace is linear in the common register budget. -/
theorem budget_search (p : EstimatorParams) (rounds N ports depth : ℕ)
    {root : α → Context m} {node : α → Node} {direction : α → Bool} {after : α → Option Candidate}
    (hc : ComputableInSpace root enc encContext B) (hn : ComputableInSpace node enc encNode B)
    (hb : ComputableInSpace direction enc encBool B)
    (ha : ComputableInSpace after enc (encOption encCandidate) B)
    (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (henv : ∀ a, (root a).ValidEnvironment) (hgroup : ∀ a, (root a).ValidGroup)
    (hkind : ∀ a, ∀ r ∈ (root a).row, r.task.kind.depth rounds ≤ depth) :
    ComputableInSpace (fun x => search p rounds N ports (root x) (direction x) (node x) (after x))
      enc (Tour.encSub encCandidate) B := by
  let hcomplete := budget_comp_linear encNode_complete_field0?_inSpace hn
  let harrived := budget_comp_linear encNode_arrived_matches_inSpace hn
  let hstack := budget_optionGetD [] hcomplete
  let hquery :=
    TerminalFrame.budget_stackQuery p rounds N depth hc hstack hN hdepth henv hgroup hkind
  let hq := budget_optionGetD ⟨0, 0, 0⟩ hquery
  let hexit := budget_const (encIn := enc) (encB := Tour.encSub encCandidate)
    (Bs := B) Tour.Sub.exit
  let hsource := budget_ite (budget_boolAnd harrived (budget_boolNot (budget_optionIsSome ha)))
    (budget_const (.ask .source)) hexit
  let hscan := budget_ite (budget_optionIsSome hquery) (budget_searchAt m p.walk N ports hq hb ha)
    hexit
  refine (budget_ite (budget_optionIsSome hcomplete) hscan hsource).of_enc_eq ?_
  intro x
  cases node x with
  | source => rfl
  | arrived => cases after x <;> rfl
  | complete stack =>
    cases h : TerminalFrame.stackQuery p rounds N (root x) stack <;>
      simp [search, encNode_complete_field0?, h]

end SearchSpace

private def completeResult (move : Option (ℕ × List TerminalFrame)) : Option (ℕ × Node) :=
  move.map fun (x, stack) => (x, .complete stack)

private theorem completeResult_eq_some_iff {move : Option (ℕ × List TerminalFrame)}
    {x : ℕ} {k : Node} :
    completeResult move = some (x, k) ↔ ∃ stack, move = some (x, stack) ∧ k = .complete stack := by
  cases move with
  | none => simp [completeResult]
  | some pair =>
    rcases pair with ⟨y, stack⟩
    simp [completeResult, and_comm, eq_comm]

/-- Terminal tour control depends only on the stored root and the number of incoming
ports. The leaf oracle supplies the input-dependent moves. -/
def control (p : EstimatorParams) (rounds N ports : ℕ) (root : Context m)
    (marked : ExactOrigin → Bool) : Tour.Control Node Candidate (Option Query) Answer where
  cands := candidates p rounds N ports root
  idx
    | .source _ => .source
    | .arrived origin q => .arrival origin.leaf q
    | .complete frames => .completion (frames.headD ⟨0, 0⟩)
  mark
    | .source o => marked o
    | _ => false
  final
    | .complete [] => true
    | _ => false
  out := id
  nop := none
  ask := fun k i => some ⟨k, some i⟩
  got := fun _ _ => Tour.answerNode
  askUp := fun k => some ⟨k, none⟩
  gotUp := fun _ => Tour.answerNode

section Graph
variable {α : Type} {enc : α ↪ List Bool} (F : PairedTimeLayerFamily enc) (a : α)
  (p : EstimatorParams) (rounds N : ℕ) (root : Context m)

private def step : ℕ × Node → Option (ℕ × Node)
  | (x, .source origin) =>
    let r := origin.move F a p rounds N root none x
    r.1.map fun q => (r.2, .arrived origin q)
  | (x, .arrived origin _) => some (x, .complete origin.stack)
  | (x, .complete frames) => completeResult (TerminalFrame.popStack p rounds N root frames x)

private def pre : (ℕ × Node) → Candidate → Option (ℕ × Node)
  | (y, .complete frames), .completion f =>
    completeResult (TerminalFrame.unpopStack p rounds N root frames f y)
  | (y, .complete frames), .arrival f q => some (y, .arrived ⟨frames, f⟩ q)
  | (y, .arrived origin q), .source =>
    let r := origin.move F a p rounds N root (some q) y
    r.1.map fun _ => (r.2, .source origin)
  | _, _ => none

/-- Join exact edges to terminal completions at their shared endpoint. The supplied mark
selects exact origins. The two forward steps separate the cursor move from completion
so the incoming port is available to the inverse candidate search. -/
noncomputable def graph (marked : ExactOrigin → Bool) :
    Tour ℕ Node Candidate (Option Query) Answer where
  toControl := control p rounds N F.dIn root marked
  step := step F a p rounds N root
  pre := pre F a p rounds N root

/-- The combined controller uses the indexed search in both directions. Its executable
candidate operations agree with the list semantics, including on an absent index. -/
theorem actWithSearch_eq (ports : ℕ) (marked : ExactOrigin → Bool) (hN : 0 < N) (K : ℕ)
    (f : Tour.Frame Node Candidate) (o : Option Answer) :
    let t := control p rounds N ports root marked
    t.actWithCandidates (fun b k => search p rounds N ports root b k none)
      (fun b k i => search p rounds N ports root b k (some i)) K f o = t.act K f o := by
  have hfirst := funext fun b => funext fun k => search_spec p rounds N ports root b k none hN
  have hnext := funext fun b => funext fun k => funext fun i =>
    search_spec p rounds N ports root b k (some i) hN
  dsimp only
  rw [Tour.Control.act, hfirst, hnext]
  rfl

private theorem budget_answerNode :
    ComputableInSpace (Tour.answerNode (κ := Node)) (encOption encAnswer) (encOption encNode)
      fun x => (encOption encAnswer x).length :=
  (optionElim none (optionElim none
    (sumElim (budget_const (encIn := encNat) none)
      (budget_optionSome (budget_id (enc := encNode) (.refl _)))))).of_enc_eq fun x => by
        rcases x with _ | (_ | (_ | _)) <;> rfl

private theorem idx_inSpace (ports : ℕ) (marked : ExactOrigin → Bool) :
    ComputableInSpace (control p rounds N ports root marked).idx encNode encCandidate
      fun x => (encNode x).length := by
  let harg := encNode_arrived_payload?_inSpace
  let ef := encPair encExactOrigin encNat
  let harrival := encCandidate_arrival_inSpace
    (encExactOrigin_leaf_budget (fst encExactOrigin encNat)) (snd encExactOrigin encNat)
  let harrival' := harrival.weaken ((BigOLe.refl (fun x => (ef x).length)).add (.refl _))
  let hcompletion := encCandidate_completion_inSpace
    (budget_headD ⟨0, 0⟩ (budget_id (enc := encList encTerminalFrame) (.refl _)))
  refine (budget_ite (budget_optionIsSome harg)
    (budget_comp_linear (optionElim Candidate.source harrival') harg)
    (budget_comp_linear (optionElim Candidate.source hcompletion)
      encNode_complete_field0?_inSpace)).of_enc_eq ?_
  intro n
  cases n <;> rfl

/-- One step of the terminal controller runs in linear space in its stored parameter,
frame and answer. Its marked-origin test is supplied by the row traversal. -/
theorem view_inSpace {Par : Type} {encPar : Par ↪ List Bool} (ports depth : ℕ)
    (initial : Par → Context m) (cap : Par → ℕ) (marked : ExactOrigin → Bool)
    (hinit : ComputableInSpace initial encPar encContext fun x => (encPar x).length)
    (hcap : ComputableInSpace cap encPar encNat fun x => (encPar x).length)
    (hmark : ComputableInSpace marked encExactOrigin encBool fun x => (encExactOrigin x).length)
    (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (henv : ∀ a, (initial a).ValidEnvironment) (hgroup : ∀ a, (initial a).ValidGroup)
    (hkind : ∀ a, ∀ r ∈ (initial a).row, r.task.kind.depth rounds ≤ depth) :
    ComputableInSpace
      (fun (t, f, o) => (control p rounds N ports (initial t) marked).act (cap t) f o)
      (Tour.encViewInput encPar encFrame encAnswer)
      (Tour.encViewOutput encFrame encRequest encAnswer)
      fun x => (Tour.encViewInput encPar encFrame encAnswer x).length := by
  let g := control p rounds N ports (default : Context m) marked
  let e1 := encPair encBool encNode
  let e2 := encPair encBool (encPair encNode encCandidate)
  let hfirst := budget_search p rounds N ports depth
    (budget_comp_linear hinit (fst encPar e1)) (snd encPar e1).snd' (snd encPar e1).fst'
    (budget_const none) hN hdepth (fun x => henv x.1) (fun x => hgroup x.1) (fun x => hkind x.1)
  let hnextArgs := snd encPar e2
  let hnext := budget_search p rounds N ports depth
    (budget_comp_linear hinit (fst encPar e2)) hnextArgs.snd'.fst' hnextArgs.fst'
    (budget_optionSome hnextArgs.snd'.snd')
    hN hdepth (fun x => henv x.1) (fun x => hgroup x.1) (fun x => hkind x.1)
  have hmarked : ComputableInSpace g.mark encNode encBool fun n => (encNode n).length :=
    (budget_comp_linear (optionElim false hmark) encNode_source_field0?_inSpace).of_enc_eq
      fun n => by cases n <;> rfl
  have hfinal : ComputableInSpace g.final encNode encBool fun n => (encNode n).length :=
    (budget_comp_linear (optionElim false
      (budget_isEmpty (budget_id (enc := encList encTerminalFrame) (.refl _))))
      encNode_complete_field0?_inSpace).of_enc_eq fun n => by
        cases n with
        | complete stack => cases stack <;> rfl
        | _ => rfl
  let hask := budget_optionSome (encQuery_mk_budget (fst encNode encCandidate)
    (budget_optionSome (snd encNode encCandidate)))
  let haskUp := budget_optionSome (encQuery_mk_budget (budget_id (.refl _)) (budget_const none))
  let hgot := budget_comp_linear budget_answerNode
    (snd encNode (encPair encCandidate (encOption encAnswer))).snd'
  let hgotUp := budget_comp_linear budget_answerNode (snd encNode (encOption encAnswer))
  have h := Tour.actWithCandidates_inSpace g cap
    (fun t b k => search p rounds N ports (initial t) b k none)
    (fun t b k i => search p rounds N ports (initial t) b k (some i)) (fun _ => g.idx)
    hcap hfirst hnext hmarked hfinal (budget_id (enc := encAnswer) (.refl _))
    (budget_comp_linear (idx_inSpace p rounds N (default : Context m) ports marked)
      (snd encPar encNode)) hask hgot haskUp hgotUp
  refine h.of_enc_eq ?_
  rintro ⟨t, f, o⟩
  dsimp only
  rw [← actWithSearch_eq p rounds N (initial t) ports marked hN (cap t) f o]
  rcases f with ⟨ph, ctr, tok, node, sub⟩
  cases sub <;> rfl

/-- An exact node addresses an enumerated descriptor at its replayed row. An arrival
also holds a valid incoming port. A completion only needs its stack to replay. -/
def Legal (p : EstimatorParams) (rounds N ports : ℕ) (root : Context m) : Node → Prop
  | .source origin => origin.leaf ∈ TerminalFrame.stackCandidates p rounds N root origin.stack
  | .arrived origin q =>
    origin.leaf ∈ TerminalFrame.stackCandidates p rounds N root origin.stack ∧ q < ports
  | .complete frames => TerminalFrame.Replays p rounds N root frames

private theorem completion_replays {frames : List TerminalFrame} {f : TerminalFrame}
    (h : f ∈ TerminalFrame.stackCandidates p rounds N root frames) :
    TerminalFrame.Replays p rounds N root frames := by
  cases hp : TerminalFrame.replay p rounds N root frames with
  | none => simp [TerminalFrame.stackCandidates, TerminalFrame.stackQuery, hp] at h
  | some ctx => exact ⟨ctx, hp⟩

private def records : Node → List TerminalFrame
  | .source o | .arrived o _ => o.stack
  | .complete stack => stack

private theorem replays_of_legal (ports : ℕ) {k : Node} (hk : Legal p rounds N ports root k) :
    TerminalFrame.Replays p rounds N root (records k) := by
  cases k with
  | source => exact completion_replays p rounds N root hk
  | arrived => exact completion_replays p rounds N root hk.1
  | complete => exact hk

private theorem register_charge (ports : ℕ) :
    ∃ C D : ℕ, ∀ {root : Context m} {k : Node}, root.ValidGroup → Legal p rounds N ports root k →
      let total := TerminalFrame.stackClock p rounds N root []
      let port := (encNat ports).length
      (encNode k).length ≤ 4 * (C * total) + 2 * (D * (total + 1)) + port + 5 ∧
        ∀ i ∈ candidates p rounds N ports root k,
          (encCandidate i).length ≤ 2 * (D * (total + 1)) + port + 3 := by
  obtain ⟨C, D, hCD⟩ := TerminalFrame.stack_charge (m := m) p rounds N
  refine ⟨C, D, fun {root k} hg hk => ?_⟩
  let total := TerminalFrame.stackClock p rounds N root []
  let clock := TerminalFrame.stackClock p rounds N root (records k)
  obtain ⟨hs, hc, hi⟩ := hCD hg (replays_of_legal p rounds N root ports hk)
  change (encList encTerminalFrame (records k)).length + C * clock ≤ C * total at hs
  have hb (f : TerminalFrame) (h : f ∈ TerminalFrame.stackCandidates p rounds N root (records k)) :
      (encTerminalFrame f).length ≤ D * (total + 1) :=
    (hi f h).trans (Nat.mul_le_mul_left D (Nat.succ_le_succ hc))
  change (encNode k).length ≤ 4 * (C * total) + 2 * (D * (total + 1)) +
    (encNat ports).length + 5 ∧
    ∀ i ∈ candidates p rounds N ports root k,
      (encCandidate i).length ≤ 2 * (D * (total + 1)) + (encNat ports).length + 3
  constructor
  · cases k with
    | source o =>
      have h := hb o.leaf hk
      simp only [encNode_apply, encNodePayload, encNode_toSum, length_encSum, encExactOrigin_apply,
        encExactOriginFields, length_encPair, Sum.elim_inl]
      change (encList encTerminalFrame o.stack).length + C * clock ≤ C * total at hs
      omega
    | arrived o q =>
      have h := hb o.leaf hk.1
      have hq := length_encNat_mono hk.2.le
      simp only [encNode_apply, encNodePayload, encNode_toSum, length_encSum, encExactOrigin_apply,
        encExactOriginFields, length_encPair, Sum.elim_inl, Sum.elim_inr]
      change (encList encTerminalFrame o.stack).length + C * clock ≤ C * total at hs
      omega
    | complete stack =>
      simp only [encNode_apply, encNodePayload, encNode_toSum, length_encSum, Sum.elim_inr]
      change (encList encTerminalFrame stack).length + C * clock ≤ C * total at hs
      omega
  · intro i hm
    cases k with
    | source => cases hm
    | arrived =>
      have he : i = .source := by simpa [candidates] using hm
      subst i
      simp [encCandidate_apply, encCandidatePayload, encCandidate_toSum, encUnit]
    | complete stack =>
      cases i with
      | source => simp [candidates, block_eq, List.mem_flatMap, List.mem_map] at hm
      | completion f =>
        have hf := hb f (candidates_completion_iff.mp hm)
        simp only [encCandidate_apply, encCandidatePayload, encCandidate_toSum, length_encSum,
          Sum.elim_inl, Sum.elim_inr]
        omega
      | arrival f q =>
        obtain ⟨hf, hq⟩ := candidates_arrival_iff.mp hm
        have hbits := hb f hf
        have hlen := length_encNat_mono hq.le
        simp only [encCandidate_apply, encCandidatePayload, encCandidate_toSum, length_encSum,
          length_encPair, Sum.elim_inr]
        omega

/-- A legal frame of the combined tour uses space linear in the initial table clock,
with extra binary counters for the cap and the incoming ports. -/
theorem frame_charge (ports : ℕ) (marked : ExactOrigin → Bool) :
    ∃ C : ℕ, ∀ {root : Context m} {K : ℕ} {f : Tour.Frame Node Candidate},
      root.ValidGroup →
      (control p rounds N ports root marked).Legal (Legal p rounds N ports root) K f →
      (encFrame f).length ≤ 35 + 4 * (encNat (K + 1)).length +
        3 * (encNat ports).length + C * (TerminalFrame.stackClock p rounds N root [] + 1) := by
  obtain ⟨C, D, hCD⟩ := register_charge (m := m) p rounds N ports
  refine ⟨8 * C + 6 * D, fun {root K f} hg hf => ?_⟩
  obtain ⟨hn, hi⟩ := hCD hg hf.node
  have h := hf.length_encFrame_le encNode encCandidate _ _ hn hi
  let total := TerminalFrame.stackClock p rounds N root []
  let port := (encNat ports).length
  change (encFrame f).length ≤ 22 + 4 * (encNat (K + 1)).length +
    2 * (4 * (C * total) + 2 * (D * (total + 1)) + port + 5) +
    (2 * (D * (total + 1)) + port + 3) at h
  change _ ≤ 35 + 4 * (encNat (K + 1)).length + 3 * port +
    (8 * C + 6 * D) * (total + 1)
  have hc : 8 * (C * total) ≤ 8 * (C * (total + 1)) :=
    Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left C (Nat.le_succ total))
  rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
  omega

private theorem source_step {o : ExactOrigin} {x y : ℕ} {k : Node}
    (h : step F a p rounds N root (x, .source o) = some (y, k)) :
    ∃ q, o.move F a p rounds N root none x = (some q, y) ∧ k = .arrived o q := by
  simp only [step, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨q, hq, rfl, hk⟩ := h
  exact ⟨q, Prod.ext hq rfl, hk.symm⟩

private theorem arrival_pre {o : ExactOrigin} {q x y : ℕ} {k : Node}
    (h : pre F a p rounds N root (y, .arrived o q) .source = some (x, k)) :
    o.move F a p rounds N root none x = (some q, y) ∧ k = .source o := by
  simp only [pre, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨r, hr, rfl, hk⟩ := h
  exact ⟨(o.move_eq_some_iff F a p rounds N root).mpr ⟨r, Prod.ext hr rfl⟩, hk.symm⟩

/-- Exact, arrival, and completion edges each reverse at their own canonical index.
Their predecessor lists also carry the legality of reconstructed exact nodes. -/
theorem graph_sound (marked : ExactOrigin → Bool) :
    (graph F a p rounds N root marked).Sound (Legal p rounds N F.dIn root) (fun _ => True) := by
  have hc := TerminalFrame.completionTour_sound p rounds N root
  refine ⟨?_, ?_, ?_, ?_, candidates_nodup p rounds N F.dIn root, ?_⟩
  · rintro ⟨y, ky⟩ ⟨x, kx⟩ i hy _ hi hm
    change pre F a p rounds N root (y, ky) i = some (x, kx) at hm
    cases ky with
    | source => cases i <;> cases hm
    | arrived o q =>
      cases i with
      | source =>
        obtain ⟨h, rfl⟩ := arrival_pre F a p rounds N root hm
        exact ⟨by simp [graph, control, step, h], rfl⟩
      | completion | arrival => cases hm
    | complete frames =>
      cases i with
      | source => cases hm
      | completion f =>
        obtain ⟨older, hmove, rfl⟩ := completeResult_eq_some_iff.mp hm
        change TerminalFrame.Replays p rounds N root frames at hy
        change Candidate.completion f ∈ candidates p rounds N F.dIn root (.complete frames) at hi
        obtain ⟨hup, hidx⟩ := hc.step_eq (y := (y, frames)) (x := (x, older))
          hy trivial (candidates_completion_iff.mp hi) hmove
        refine ⟨?_, congrArg Candidate.completion hidx⟩
        simpa only [graph, step, TerminalFrame.completionTour, completeResult, Option.map_some]
          using congrArg completeResult hup
      | arrival f q =>
        cases hm
        exact ⟨rfl, rfl⟩
  · rintro ⟨y, ky⟩ ⟨x, kx⟩ hx _ hm
    change step F a p rounds N root (x, kx) = some (y, ky) at hm
    cases kx with
    | source o =>
      obtain ⟨q, h, rfl⟩ := source_step F a p rounds N root hm
      obtain ⟨r, hr⟩ := (o.move_eq_some_iff F a p rounds N root).mp h
      exact ⟨by simp [graph, control, candidates], by simp [graph, control, pre, hr]⟩
    | arrived o q =>
      cases hm
      exact ⟨candidates_arrival_iff.mpr hx, rfl⟩
    | complete frames =>
      obtain ⟨older, hmove, rfl⟩ := completeResult_eq_some_iff.mp hm
      change TerminalFrame.Replays p rounds N root frames at hx
      obtain ⟨hi, hback⟩ := hc.pre_eq (x := (x, frames)) (y := (y, older)) hx trivial hmove
      change TerminalFrame.unpopStack p rounds N root older (frames.headD ⟨0, 0⟩) y =
        some (x, frames) at hback
      refine ⟨candidates_completion_iff.mpr hi, ?_⟩
      simp only [graph, control, pre, completeResult, hback, Option.map_some]
  · rintro ⟨y, ky⟩ ⟨x, kx⟩ i hy _ hi hm
    change pre F a p rounds N root (y, ky) i = some (x, kx) at hm
    refine ⟨?_, trivial⟩
    cases ky with
    | source => cases i <;> cases hm
    | arrived o q =>
      cases i with
      | source =>
        obtain ⟨_, rfl⟩ := arrival_pre F a p rounds N root hm
        exact hy.1
      | completion | arrival => cases hm
    | complete frames =>
      cases i with
      | source => cases hm
      | completion f =>
        obtain ⟨older, hmove, rfl⟩ := completeResult_eq_some_iff.mp hm
        change TerminalFrame.Replays p rounds N root frames at hy
        change Candidate.completion f ∈ candidates p rounds N F.dIn root (.complete frames) at hi
        exact (hc.pre_legal (y := (y, frames)) (x := (x, older))
          hy trivial (candidates_completion_iff.mp hi) hmove).1
      | arrival f q =>
        cases hm
        exact candidates_arrival_iff.mp hi
  · rintro ⟨y, ky⟩ ⟨x, kx⟩ hx _ hm
    change step F a p rounds N root (x, kx) = some (y, ky) at hm
    refine ⟨?_, trivial⟩
    cases kx with
    | source o =>
      obtain ⟨q, h, rfl⟩ := source_step F a p rounds N root hm
      exact ExactOrigin.move_valid F a p rounds N root h
    | arrived o q =>
      cases hm
      exact completion_replays p rounds N root hx.1
    | complete frames =>
      obtain ⟨older, hmove, rfl⟩ := completeResult_eq_some_iff.mp hm
      change TerminalFrame.Replays p rounds N root frames at hx
      exact (hc.step_legal (x := (x, frames)) (y := (y, older)) hx trivial hmove).1
  · intro k h
    cases k with
    | source => rfl
    | arrived | complete => cases h

/-- A successful exact read provides both edges to its completion stack and both
inverse indices. Only the exact edge changes the shared cursor. -/
theorem exact_edges (marked : ExactOrigin → Bool) (origin : ExactOrigin) {x y q : ℕ}
    (h : origin.move F a p rounds N root none x = (some q, y)) :
    let t := graph F a p rounds N root marked
    t.step (x, .source origin) = some (y, .arrived origin q) ∧
      t.step (y, .arrived origin q) = some (y, .complete origin.stack) ∧
      t.pre (y, .complete origin.stack) (.arrival origin.leaf q) = some (y, .arrived origin q) ∧
      t.pre (y, .arrived origin q) .source = some (x, .source origin) := by
  obtain ⟨r, hr⟩ := (origin.move_eq_some_iff F a p rounds N root).mp h
  cases origin
  exact ⟨by simp [graph, control, step, h], rfl, rfl, by simp [graph, control, pre, hr]⟩

/-- The combined graph takes the same completion as the replayed stack, and the popped
record reverses that edge. -/
theorem completion_edges (marked : ExactOrigin → Bool) {frames : List TerminalFrame}
    {f : TerminalFrame} {x y : ℕ}
    (h : TerminalFrame.popStack p rounds N root (f :: frames) x = some (y, frames)) :
    let t := graph F a p rounds N root marked
    t.step (x, .complete (f :: frames)) = some (y, .complete frames) ∧
      t.pre (y, .complete frames) (.completion f) = some (x, .complete (f :: frames)) := by
  obtain ⟨record, he, hback⟩ := (TerminalFrame.popStack_eq_some_iff p rounds N root).mp h
  have he := (List.cons.inj he).1
  subst record
  exact ⟨by simp [graph, step, completeResult, h], by simp [graph, pre, completeResult, hback]⟩

/-- An incoming port outside the base family cannot reverse a fabricated arrival. -/
theorem arrival_pre_of_port_ge (marked : ExactOrigin → Bool) (origin : ExactOrigin)
    (y q : ℕ) (hq : F.dIn ≤ q) :
    (graph F a p rounds N root marked).pre (y, .arrived origin q) .source = none := by
  change pre F a p rounds N root (y, .arrived origin q) .source = none
  cases h : pre F a p rounds N root (y, .arrived origin q) .source with
  | none => rfl
  | some pair =>
    obtain ⟨x, k⟩ := pair
    have hread := (arrival_pre F a p rounds N root h).1
    exact (Nat.not_lt_of_ge hq (ExactOrigin.move_valid F a p rounds N root hread).2).elim

private def moveReply (move : Option (ℕ × Node)) (x : ℕ) : Answer × ℕ :=
  move.elim (none, x) fun (y, k) => (some (.inr k), y)

private def completedReply (r : TerminalFrame.CompletionAnswer × ℕ) : Answer × ℕ :=
  (r.1.map (Sum.map id Node.complete), r.2)

private theorem completedReply_eq (move : Option (ℕ × List TerminalFrame)) (x : ℕ) :
    completedReply (TerminalFrame.completionAnswer move x) = moveReply (completeResult move) x := by
  rcases move with _ | ⟨y, k⟩ <;> rfl

private def exactReply (origin : ExactOrigin) (incoming : Option ℕ)
    (r : Option ℕ × ℕ) (x : ℕ) : Answer × ℕ :=
  moveReply (r.1.map fun q => (r.2, incoming.elim (.arrived origin q) (fun _ => .source origin))) x

/-- Answer the tour's steps and inverse probes, keeping the cursor unchanged on rejection. -/
noncomputable def oracle (q : Option Query) (x : ℕ) : Answer × ℕ :=
  moveReply (q.bind fun q => q.candidate.elim (step F a p rounds N root (x, q.node))
    (pre F a p rounds N root (x, q.node))) x

/-- Low-level graph queries realize the controller's transitions. -/
theorem graph_oracle (marked : ExactOrigin → Bool) :
    (graph F a p rounds N root marked).Oracle (Legal p rounds N F.dIn root) (fun _ => True)
      (oracle F a p rounds N root) := by
  have h (move : Option (ℕ × Node)) (x : ℕ) :
      let r := moveReply move x
      (Tour.answerNode (some r.1)).map (r.2, ·) = move ∧ (move = none → r.2 = x) := by
    rcases move with _ | ⟨y, k⟩ <;> simp [moveReply, Tour.answerNode]
  exact ⟨fun _ => rfl, fun _ _ _ => h _ _, fun _ _ => h _ _⟩

/-- The encoded request and reply of a suspended legal tour step fit a common bound
linear in the initial table clock. A rejected request carries no node in its reply. -/
theorem savedQuery_charge (marked : ExactOrigin → Bool) :
    ∃ C : ℕ, ∀ (input : α) {root : Context m} {K : ℕ}
      {f : Tour.Frame Node Candidate} {q : Option Query},
      root.ValidGroup →
      (graph F input p rounds N root marked).toControl.Saves (Legal p rounds N F.dIn root) K f q →
      let W := 16 + 3 * (encNat F.dIn).length +
        C * (TerminalFrame.stackClock p rounds N root [] + 1)
      (encRequest q).length ≤ W ∧
        ∀ x, (encAnswer (oracle F input p rounds N root q x).1).length ≤ W := by
  obtain ⟨C, D, hCD⟩ := register_charge (m := m) p rounds N F.dIn
  refine ⟨8 * C + 6 * D, fun input {root K f q} hg h => ?_⟩
  let total := TerminalFrame.stackClock p rounds N root []
  let port := (encNat F.dIn).length
  let node := 4 * (C * total) + 2 * (D * (total + 1)) + port + 5
  let index := 2 * (D * (total + 1)) + port + 3
  have hc : 8 * (C * total) ≤ 8 * (C * (total + 1)) :=
    Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left C (Nat.le_succ total))
  have hW : 2 * node + index + 3 ≤ 16 + 3 * port + (8 * C + 6 * D) * (total + 1) := by
    dsimp only [node, index]
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
    omega
  have hnode {k : Node} (hk : Legal p rounds N F.dIn root k) : (encNode k).length ≤ node :=
    (hCD hg hk).1
  have hindex {i : Candidate} (hi : i ∈ (graph F input p rounds N root marked).cands f.node) :
      (encCandidate i).length ≤ index :=
    (hCD hg h.1.node).2 i hi
  constructor
  · refine Nat.le_trans ?_ hW
    rcases h.2 with hq | ⟨i, hi, hq⟩ | ⟨_, hq⟩
    · subst q
      change 0 ≤ _
      exact Nat.zero_le _
    · have hnode' := hnode h.1.node
      have hi' := hindex (h.1.sub i (.inr hi))
      subst q
      change (encOption encQuery (some ⟨f.node, some i⟩)).length ≤ _
      simp only [encOption_some, List.length_cons, encQuery_apply, encQueryFields, length_encPair]
      omega
    · have hnode' := hnode h.1.node
      subst q
      change (encOption encQuery (some ⟨f.node, none⟩)).length ≤ _
      simp only [encOption_some, encOption_none, List.length_cons, List.length_nil, encQuery_apply,
        encQueryFields, length_encPair]
      omega
  · intro x
    let move := q.bind fun v => v.candidate.elim (step F input p rounds N root (x, v.node))
      (pre F input p rounds N root (x, v.node))
    have hvalid {y : ℕ} {k : Node} (hr : move = some (y, k)) : Legal p rounds N F.dIn root k := by
      have hs := graph_sound F input p rounds N root marked
      rcases h.2 with hq | ⟨i, hi, hq⟩ | ⟨_, hq⟩
      · subst q
        change (none : Option (ℕ × Node)) = some (y, k) at hr
        cases hr
      · subst q
        exact (hs.pre_legal (y := (x, f.node)) (x := (y, k)) h.1.node trivial (h.1.sub i (.inr hi))
          hr).1
      · subst q
        exact (hs.step_legal (x := (x, f.node)) (y := (y, k)) h.1.node trivial hr).1
    refine Nat.le_trans ?_ hW
    change (encAnswer (moveReply move x).1).length ≤ _
    cases hr : move with
    | none =>
      change 0 ≤ _
      exact Nat.zero_le _
    | some result =>
      obtain ⟨y, k⟩ := result
      have hlen := hnode (hvalid hr)
      change (encOption (encSum encNat encNode) (some (.inr k))).length ≤ _
      simp only [encOption_some, List.length_cons, length_encSum, Sum.elim_inr]
      omega

section OracleSpace

variable {β : Type} {e : β ↪ List Bool} {B : β → ℕ}

private theorem budget_reply {k : β → Node} {x : β → ℕ}
    (hk : ComputableInSpace k e encNode B) (hx : ComputableInSpace x e encNat B) :
    ComputableInSpace (fun v => (some (.inr (k v)), x v))
      e (encPair encAnswer encNat) B :=
  budget_prod (budget_optionSome (budget_sumInr (encB := encNat) hk)) hx

private theorem budget_completedReply {r : β → TerminalFrame.CompletionAnswer × ℕ}
    (hr : ComputableInSpace r e (encPair TerminalFrame.encCompletionAnswer encNat) B) :
    ComputableInSpace (fun v => completedReply (r v)) e (encPair encAnswer encNat) B := by
  let en := encList encTerminalFrame
  have ha := optionElim (encE := encAnswer) none
    (sumElim (budget_optionSome (budget_sumInl (encC := encNode)
      (budget_id (enc := encNat) (.refl _))))
      (budget_optionSome (budget_sumInr (encB := encNat)
        (encNode_complete_inSpace (budget_id (enc := en) (.refl _))))))
  exact (budget_prod (budget_comp_linear ha hr.fst') hr.snd').of_enc_eq fun v => by
    rcases r v with ⟨_ | (_ | _), _⟩ <;> rfl

private theorem budget_exactReply {o : β → ExactOrigin} {incoming : β → Option ℕ}
    {r : β → Option ℕ × ℕ} {x : β → ℕ}
    (ho : ComputableInSpace o e encExactOrigin B)
    (hi : ComputableInSpace incoming e (encOption encNat) B)
    (hr : ComputableInSpace r e PairedTimeLayerFamily.encExactMove B)
    (hx : ComputableInSpace x e encNat B) :
    ComputableInSpace (fun v => exactReply (o v) (incoming v) (r v) (x v))
      e (encPair encAnswer encNat) B := by
  let hnew := encNode_arrived_inSpace ho (budget_optionGetD 0 hr.fst')
  let hnode := budget_ite (budget_optionIsSome hi) (encNode_source_inSpace ho)
    (hnew.weaken ((BigOLe.refl B).add (.refl B)))
  refine (budget_ite (budget_optionIsSome hr.fst') (budget_reply hnode hr.snd')
    (budget_prod (budget_const none) hx)).of_enc_eq ?_
  intro v
  rcases r v with ⟨_ | _, _⟩ <;> cases incoming v <;> rfl

/-- Dispatch the terminal tour's forward and inverse requests using the replayed row
and the native paired port operations. Malformed query tags and rejected edges preserve
the cursor. The original input remains read-only. -/
theorem budget_oracle {ρ : Type} {er : ρ ↪ List Bool} {S : ρ × α → ℕ}
    (depth : ℕ) {init : ρ × α → Context m}
    {request : ρ × α → Option Query} {cursor : ρ × α → ℕ}
    (hc : ComputableInSpace init (encPair er enc) encContext S)
    (hq : ComputableInSpace request (encPair er enc) encRequest S)
    (hx : ComputableInSpace cursor (encPair er enc) encNat S)
    (hcover : CoversContext er enc S) (hinput : (fun x => Nat.log2 (enc x.2).length) ≼ S)
    (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (henv : ∀ a, (init a).ValidEnvironment) (hgroup : ∀ a, (init a).ValidGroup)
    (hkind : ∀ a, ∀ r ∈ (init a).row, r.task.kind.depth rounds ≤ depth) :
    ComputableInSpace (fun x => oracle F x.2 p rounds N (init x) (request x) (cursor x))
      (encPair er enc) (encPair encAnswer encNat) S := by
  let hk := budget_optionGetD ⟨.complete [], none⟩ hq
  let hn := encQuery_node_budget hk
  let hi := encQuery_candidate_budget hk
  let hi' := budget_optionGetD .source hi
  let hforward := budget_boolNot (budget_optionIsSome hi)
  let hcomplete := budget_comp_linear encNode_complete_field0?_inSpace hn
  let hsource := budget_comp_linear encNode_source_field0?_inSpace hn
  let harrived := budget_comp_linear encNode_arrived_payload?_inSpace hn
  let hcomp := budget_comp_linear encCandidate_completion_field0?_inSpace hi'
  let harr := budget_comp_linear encCandidate_arrival_payload?_inSpace hi'
  let hsrc := budget_comp_linear encCandidate_source_matches_inSpace hi'
  let he := budget_optionGetD ⟨⟨[], ⟨0, 0⟩⟩, 0⟩ harrived
  let hf := budget_optionGetD [] hcomplete
  let hcompletion := budget_optionSome (TerminalFrame.encCompletionMove_mk_budget hf hcomp)
  let hdone := budget_completedReply (TerminalFrame.budget_completionOracle p rounds N depth
    hc hcompletion hx hN hdepth henv hgroup hkind)
  let hexactOrigin := budget_ite hforward (budget_optionGetD ⟨[], ⟨0, 0⟩⟩ hsource) he.fst'
  let hport := budget_ite hforward (budget_const none) (budget_optionSome he.snd')
  let hexact := budget_exactReply hexactOrigin hport
    (ExactOrigin.budget_move F p rounds N depth hc hexactOrigin hport hx
      hcover hinput hN hdepth henv hgroup hkind) hx
  let haccepted := encNode_complete_inSpace (encExactOrigin_stack_budget he.fst')
  let har := budget_optionGetD (⟨0, 0⟩, 0) harr
  let hguessed := encNode_arrived_inSpace (encExactOrigin_mk_budget hf har.fst') har.snd'
  let hguess := budget_reply (hguessed.weaken ((BigOLe.refl S).add (.refl S))) hx
  let hstay := budget_prod (budget_const (encB := encAnswer) none) hx
  let hfromComplete := budget_ite (budget_boolOr hforward (budget_optionIsSome hcomp)) hdone
    (budget_ite (budget_optionIsSome harr) hguess hstay)
  let hfromOther := budget_ite (budget_boolAnd hforward (budget_optionIsSome harrived))
    (budget_reply haccepted hx)
    (budget_ite (budget_boolOr (budget_boolAnd hforward (budget_optionIsSome hsource))
      (budget_boolAnd hsrc (budget_optionIsSome harrived))) hexact hstay)
  refine (budget_ite (budget_optionIsSome hq)
    (budget_ite (budget_optionIsSome hcomplete) hfromComplete hfromOther) hstay).of_enc_eq ?_
  intro x
  rcases request x with _ | ⟨node, candidate⟩
  · rfl
  · rcases node with o | ⟨o, q⟩ | stack
    · rcases candidate with _ | (i | f | ⟨f, i⟩) <;> rfl
    · rcases candidate with _ | (i | f | ⟨f, i⟩) <;> rfl
    · rcases candidate with _ | (i | f | ⟨f, i⟩)
      · exact congrArg (encPair encAnswer encNat)
          (completedReply_eq (TerminalFrame.popStack p rounds N (init x) stack (cursor x))
            (cursor x)).symm
      · rfl
      · exact congrArg (encPair encAnswer encNat)
          (completedReply_eq (TerminalFrame.unpopStack p rounds N (init x) stack f (cursor x))
            (cursor x)).symm
      · rfl

end OracleSpace

/-- Both directions keep the shared cursor in the ambient field, even when a query
is fabricated or a base edge is rejected. -/
theorem oracle_cursor_lt (hP : F.dim a ≤ root.modulus) {x : ℕ} (hx : x < root.modulus)
    (query : Option Query) : (oracle F a p rounds N root query x).2 < root.modulus := by
  suffices h : ∀ {y k}, query.bind (fun q => q.candidate.elim
        (step F a p rounds N root (x, q.node)) (pre F a p rounds N root (x, q.node))) =
        some (y, k) → y < root.modulus by
    unfold oracle moveReply
    generalize he : (query.bind fun q => q.candidate.elim
      (step F a p rounds N root (x, q.node)) (pre F a p rounds N root (x, q.node))) = move
    rcases move with _ | ⟨y, k⟩
    · exact hx
    · exact h he
  intro y k h
  rcases query with _ | ⟨node, candidate⟩
  · cases h
  · rcases node with o | ⟨o, q⟩ | stack
    · rcases candidate with _ | (_ | _ | _)
      · obtain ⟨_, he, _⟩ := source_step F a p rounds N root h
        exact (ExactOrigin.move_source_target_lt F a p rounds N root he).2.trans_le hP
      all_goals cases h
    · rcases candidate with _ | (_ | _ | _)
      · cases h; exact hx
      · obtain ⟨he, _⟩ := arrival_pre F a p rounds N root h
        exact (ExactOrigin.move_source_target_lt F a p rounds N root he).1.trans_le hP
      all_goals cases h
    · rcases candidate with _ | (_ | f | _)
      · obtain ⟨older, hmove, _⟩ := completeResult_eq_some_iff.mp h
        obtain ⟨f, he, _⟩ := (TerminalFrame.popStack_eq_some_iff p rounds N root).mp hmove
        subst stack
        exact TerminalFrame.popStack_cursor_lt p rounds N root hmove
      · cases h
      · obtain ⟨earlier, hmove, _⟩ := completeResult_eq_some_iff.mp h
        exact TerminalFrame.unpopStack_cursor_lt p rounds N root hmove
      · cases h; exact hx

private theorem source_below (marked : ExactOrigin → Bool) (x : ℕ) (o : ExactOrigin) :
    (graph F a p rounds N root marked).Below 1 (x, .source o) :=
  Or.inr fun _ h => False.elim (List.not_mem_nil h)

private theorem arrived_below (marked : ExactOrigin → Bool) (y : ℕ)
    (o : ExactOrigin) (q : ℕ) :
    (graph F a p rounds N root marked).Below 2 (y, .arrived o q) := by
  refine Or.inr fun i hi ⟨x, k⟩ h => ?_
  have hi : i = .source := by simpa [graph, control, candidates] using hi
  subst i
  obtain ⟨_, rfl⟩ := arrival_pre F a p rounds N root h
  exact source_below F a p rounds N root marked x o

/-- Between completions an exact predecessor chain has at most two edges. Along
completion predecessors, the replayed table clock strictly decreases. -/
theorem complete_below (marked : ExactOrigin → Bool) (x : ℕ) (frames : List TerminalFrame) :
    (graph F a p rounds N root marked).Below
      (TerminalFrame.stackClock p rounds N root frames + 3) (x, .complete frames) := by
  generalize he : TerminalFrame.stackClock p rounds N root frames = n
  induction n using Nat.strong_induction_on generalizing x frames with
  | ind n ih =>
    refine Or.inr fun i _ ⟨y, k⟩ h => ?_
    cases i with
    | source => cases h
    | completion f =>
      obtain ⟨older, hmove, rfl⟩ := completeResult_eq_some_iff.mp h
      have hlt := TerminalFrame.unpopStack_clock_lt p rounds N root hmove
      rw [he] at hlt
      exact Tour.Below.mono (graph F a p rounds N root marked) (ih _ hlt y older rfl) (by omega)
    | arrival f q =>
      cases h
      exact Tour.Below.mono (graph F a p rounds N root marked)
        (arrived_below F a p rounds N root marked x ⟨frames, f⟩ q) (by omega)

end Graph
/-- The stored parameters of a terminal tour supply a root, a start cap, and an
initial frame. The marked-origin test may select any locally recognizable origins. -/
structure Program (m rounds depth : ℕ) {Par : Type} (encPar : Par ↪ List Bool) where
  /-- Recover the initial row registers from the stored parameters. -/
  initial : Par → Context m
  /-- Saturate the number of marked origins at this cap. -/
  cap : Par → ℕ
  /-- The initial phase, node and counters. -/
  start : Par → Tour.Frame Node Candidate
  /-- Select the exact origins counted by this tour. -/
  marked : ExactOrigin → Bool
  /-- The initial context fits in the parameter space. -/
  initial_space : ComputableInSpace initial encPar encContext fun x => (encPar x).length
  /-- The cap fits in the parameter space. -/
  cap_space : ComputableInSpace cap encPar encNat fun x => (encPar x).length
  /-- The initial frame fits in the parameter space. -/
  start_space : ComputableInSpace start encPar encFrame fun x => (encPar x).length
  /-- Marking runs in the space of the exact origin. -/
  marked_space : ComputableInSpace marked encExactOrigin encBool fun x => (encExactOrigin x).length
  /-- The initial field environment uses canonical storage. -/
  environment : ∀ t, (initial t).ValidEnvironment
  /-- Producing groups are in range. -/
  group : ∀ t, (initial t).ValidGroup
  /-- The initial row kind fits the replay depth allowance. -/
  kind : ∀ t, ∀ r ∈ (initial t).row, r.task.kind.depth rounds ≤ depth

section Evaluator

variable {Par : Type} {encPar : Par ↪ List Bool} {m rounds depth N : ℕ}
  (P : Program m rounds depth encPar) (p : EstimatorParams)
  (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)

/-- The controller runs from its stored parameters. Exact and completion moves are
requests to its oracle, so the procedure does not read the original input. -/
noncomputable def Program.rawProc (ports : ℕ) : RawProc encPar encRequest encAnswer encAnswer :=
  Tour.Control.rawProc (fun t => control p rounds N ports (P.initial t) P.marked)
    (fun t => Legal p rounds N ports (P.initial t)) P.cap P.start P.start_space
    (view_inSpace p rounds N ports depth P.initial P.cap P.marked P.initial_space P.cap_space
      P.marked_space hN hdepth P.environment P.group P.kind)

/-- A sum tag, followed by either the stored tour parameters or one terminal query. -/
abbrev encSystemRequest (encPar : Par ↪ List Bool) :
    (Par ⊕ Option Query) ↪ List Bool :=
  encSum encPar encRequest

private noncomputable def systemProc (ports : ℕ) :
    RawProc encPar (encSystemRequest encPar) encAnswer encAnswer :=
  (P.rawProc p (ports := ports) (hN := hN) (hdepth := hdepth)).mapAsk (fun (_, q) => .inr q)
    (budget_sumInr (snd encPar encRequest))

private abbrev SystemFrame (k : RawProc encPar (encSystemRequest encPar) encAnswer encAnswer) :=
  (Par ⊕ Option Query) × Option (Σ _ : Unit, k.Z)

private noncomputable abbrev encSystemFrame
    (k : RawProc encPar (encSystemRequest encPar) encAnswer encAnswer) :
    SystemFrame k ↪ List Bool :=
  encPair (encSystemRequest encPar) (encOption (encSigma (encFinite Unit) fun _ => k.enc))

private noncomputable abbrev encStack
    (k : RawProc encPar (encSystemRequest encPar) encAnswer encAnswer) :=
  encPair (encSystemRequest encPar) (encList (encSystemFrame k))

private noncomputable abbrev encLeafInput
    (k : RawProc encPar (encSystemRequest encPar) encAnswer encAnswer) :=
  encPair (encStack k) encNat

private def pendingParameter (k : RawProc encPar (encSystemRequest encPar) encAnswer encAnswer)
    (waiting : List (SystemFrame k)) : Option Par :=
  (waiting.headD (.inr none, none)).1.elim some (fun _ => none)

private theorem pendingParameter_inSpace
    (k : RawProc encPar (encSystemRequest encPar) encAnswer encAnswer) :
    ComputableInSpace (pendingParameter k) (encList (encSystemFrame k)) (encOption encPar)
      fun x => (encList (encSystemFrame k) x).length := by
  let e := encList (encSystemFrame k)
  let hf := budget_headD (.inr none, none) (budget_id (enc := e) (.refl _))
  exact (budget_comp_linear (sumElim (encB := encRequest)
    (budget_optionSome (budget_id (enc := encPar) (.refl _))) (budget_const none))
    hf.fst').of_enc_eq fun _ => rfl

section Input

variable {α : Type} {enc : α ↪ List Bool} (F : PairedTimeLayerFamily enc)
variable [Inhabited Par]

private noncomputable def systemLeaf
    (k : RawProc encPar (encSystemRequest encPar) encAnswer encAnswer)
    (v : (((Par ⊕ Option Query) × List (SystemFrame k)) × ℕ) × α) : Answer × ℕ :=
  let (((q, waiting), x), a) := v
  (pendingParameter k waiting).elim (none, x) fun t =>
    oracle F a p rounds N (P.initial t) (q.elim (fun _ => none) id) x

include hN hdepth in
private theorem systemLeaf_inSpace
    (k : RawProc encPar (encSystemRequest encPar) encAnswer encAnswer) :
    ComputableInSpace (systemLeaf P p (N := N) F k)
      (encPair (encLeafInput k) enc) (encPair encAnswer encNat)
      fun x => (encLeafInput k x.1).length + Nat.log2 (enc x.2).length := by
  let e := encLeafInput k
  let B := fun x : (((Par ⊕ Option Query) × List (SystemFrame k)) × ℕ) × α =>
    (e x.1).length + Nat.log2 (enc x.2).length
  have hcover : CoversContext e enc B := .refl _
  have hinput : (fun x => Nat.log2 (enc x.2).length) ≼ B :=
    .of_le fun _ => Nat.le_add_left _ _
  let regs := budget_registers hcover
  let hp := budget_comp_linear (pendingParameter_inSpace k) regs.fst'.snd'
  let hinit := budget_comp_linear P.initial_space (budget_optionGetD default hp)
  let hreq := budget_comp_linear (sumElim (encA := encPar)
    (budget_const none) (budget_id (enc := encRequest) (.refl _))) regs.fst'.fst'
  have hleaf := budget_oracle F p rounds N depth hinit hreq regs.snd' hcover hinput hN hdepth
    (fun v => P.environment ((pendingParameter k v.1.1.2).getD default))
    (fun v => P.group ((pendingParameter k v.1.1.2).getD default))
    (fun v => P.kind ((pendingParameter k v.1.1.2).getD default))
  refine (budget_ite (budget_optionIsSome hp) hleaf
    (budget_prod (budget_const none) regs.snd')).of_enc_eq ?_
  rintro ⟨⟨⟨q, waiting⟩, x⟩, a⟩
  cases h : pendingParameter k waiting <;> cases q <;> simp [systemLeaf, h]

/-- Interpret the terminal tour on the shared procedure evaluator. The local frame and
request stay in the evaluator, and the original input is available only to the leaf. -/
noncomputable def system :
    ProcSystem enc encPar (encSystemRequest encPar) encAnswer encNat where
  κ := Unit
  finite := inferInstance
  kind q := q.elim (fun _ => some ()) (fun _ => none)
  proc _ := systemProc P p (ports := F.dIn) (hN := hN) (hdepth := hdepth)
  par := fun ((q, _), _) => q.elim id (fun _ => default)
  leaf := systemLeaf P p F (systemProc P p (ports := F.dIn) (hN := hN) (hdepth := hdepth))
  kind_space := sumElim (budget_const (some ())) (budget_const none)
  par_space :=
    let ek := encStack (systemProc P p (ports := F.dIn) (hN := hN) (hdepth := hdepth))
    have hcover : CoversContext ek enc (fun x => (ek x.1).length + Nat.log2 (enc x.2).length) :=
      .refl _
    budget_comp_linear (sumElim (budget_id (enc := encPar) (.refl _)) (budget_const default))
      (budget_registers hcover).fst'
  leaf_space := systemLeaf_inSpace P p F (hN := hN) (hdepth := hdepth)
    (systemProc P p (ports := F.dIn) (hN := hN) (hdepth := hdepth))

/-- The modeled storage for one invocation of the terminal tour. The clock coefficient
covers the local frames and leaf queries, and the other terms store the invocation,
cursor and bounded counters. -/
private noncomputable def Program.workspace (ports C : ℕ) (t : Par) : ℕ :=
  60 + 2 * (encPar t).length + 4 * (encNat (P.cap t + 1)).length +
    6 * (encNat ports).length + C * (TerminalFrame.stackClock p rounds N (P.initial t) [] + 1) +
    (encNat (P.initial t).modulus).length

private theorem system_calls :
    let S := system P p (F := F) (hN := hN) (hdepth := hdepth)
    ∃ C : ℕ, ∀ (a : α) (t : Par) (waiting : List S.Frame) {x : ℕ} {r : Answer × ℕ},
      F.dim a ≤ (P.initial t).modulus → x < (P.initial t).modulus →
      let k := P.rawProc p (ports := F.dIn) (hN := hN) (hdepth := hdepth)
      let W := P.workspace p (N := N) F.dIn C t
      k.RunsTo t (oracle F a p rounds N (P.initial t)) (k.start t, none) x r →
      (encAnswer r.1).length ≤ W →
      Calls S.body S.encFrame encNat a W waiting ((((Sum.inl t, none) : S.Frame), none), x)
        (W + 1) r (fun ans => (encAnswer ans).length ≤ W) := by
  obtain ⟨Cf, hf⟩ := frame_charge (m := m) p rounds N F.dIn P.marked
  obtain ⟨Cq, hq⟩ := savedQuery_charge (m := m) F p rounds N P.marked
  refine ⟨Cf + 2 * Cq, fun a t waiting {x r} hP hx hrun hanswer => ?_⟩
  let S := system P p (F := F) (hN := hN) (hdepth := hdepth)
  let k := P.rawProc p (ports := F.dIn) (hN := hN) (hdepth := hdepth)
  let root := P.initial t
  let W := P.workspace p (N := N) F.dIn (Cf + 2 * Cq) t
  let leaf := oracle F a p rounds N root
  let read : Par ⊕ Option Query → ℕ → Answer × ℕ := fun req =>
    req.elim (fun _ x => (none, x)) leaf
  have hrun' : (S.proc ()).RunsTo t read ((S.proc ()).start t, none) x r :=
    RawProc.RunsTo.mapAsk (k := k) (oracle' := read) (encQ' := encSystemRequest encPar)
      (f := fun (_, q) => Sum.inr q) (budget_sumInr (snd encPar encRequest)) hrun
  have hstart : (S.encFrame (Sum.inl t, none)).length ≤ W := by
    change (encSystemFrame (S.proc ()) (Sum.inl t, none)).length ≤ W
    simp only [encSystemFrame, length_encPair, encOption_none, List.length_nil, encSystemRequest,
      length_encSum, Sum.elim_inl, W, Program.workspace]
    omega
  have hcursor (y : ℕ) (hy : y < root.modulus) : (encNat y).length ≤ W := by
    have hlen := length_encNat_mono hy.le
    change (encNat y).length ≤ _
    dsimp only [W, Program.workspace, root] at hlen ⊢
    omega
  have hsaved (z : (S.proc ()).Z) (req : Par ⊕ Option Query) (hz : (S.proc ()).Saves t z req) :
      (S.encFrame (Sum.inl t, some ⟨(), z⟩)).length ≤ W := by
    obtain ⟨q, hsave, rfl⟩ := hz
    have hlen := hf (P.group t) hsave.1
    have hunit : (encFinite Unit ()).length ≤ 1 :=
      (length_encFinite_lt ()).le.trans (by simp)
    change (encSystemFrame (S.proc ()) (Sum.inl t, some ⟨(), z⟩)).length ≤ W
    simp only [encSystemFrame, length_encPair, encOption_some, List.length_cons, length_encSigma,
      encSystemRequest, length_encSum, Sum.elim_inl]
    change 2 * ((encPar t).length + 1) + 1 +
      (2 * (encFinite Unit ()).length + 1 + (encFrame z).length + 1) ≤ _
    dsimp only [W, Program.workspace]
    rw [Nat.add_mul]
    omega
  refine ProcSystem.calls_raw (P := S) (k := ()) (p := t) (Inv := (· < root.modulus)) rfl rfl
    hrun' hstart hsaved hcursor ?_ hx hanswer
  intro z req y hz hy
  obtain ⟨q, hsave, rfl⟩ := hz
  obtain ⟨hreq, hans⟩ := hq a (P.group t) hsave
  have hlen : (S.encFrame (Sum.inr q, none)).length ≤ W := by
    change (encSystemFrame (S.proc ()) (Sum.inr q, none)).length ≤ W
    simp only [encSystemFrame, length_encPair, encOption_none, List.length_nil, encSystemRequest,
      length_encSum, Sum.elim_inr]
    dsimp only [W, Program.workspace]
    rw [Nat.add_mul, Nat.mul_assoc]
    omega
  have hreply : (encAnswer (leaf q y).1).length ≤ W := by
    have hh := hans y
    dsimp only [W, Program.workspace]
    rw [Nat.add_mul, Nat.mul_assoc]
    exact hh.trans (by omega)
  have hl : S.leaf (((Sum.inr q, (Sum.inl t, some ⟨(), z⟩) :: waiting), y), a) = leaf q y :=
    rfl
  refine ⟨oracle_cursor_lt F a p rounds N root hP hy q, 0, ?_, ?_⟩
  · have hh := hsaved z (Sum.inr q) ⟨q, hsave, rfl⟩
    omega
  · let below : List S.Frame := (Sum.inl t, some ⟨(), z⟩) :: waiting
    have hh := S.calls_leaf (l := below) (n := 0) rfl hlen (hcursor y hy)
      (fun ans => (encAnswer ans).length ≤ W) (hl.symm ▸ hreply)
    change Calls S.body S.encFrame encNat a W below (((Sum.inr q, none), none), y)
      0 (leaf q y) _
    rw [← hl]
    exact hh

/-- The saturated count of marked exact origins reaching a root endpoint. -/
noncomputable def Program.tally (a : α) (t : Par) (x : ℕ) : ℕ :=
  let root := P.initial t
  let g := graph F a p rounds N root P.marked
  min (P.cap t) ((g.marks true (TerminalFrame.stackClock p rounds N root [] + 3)
    (x, .complete [])).length)

omit [Inhabited Par] in
private theorem raw_tally (a : α) (t : Par) (x : ℕ)
    (hstart : P.start t = ⟨.tally, P.cap t + 1, 0, .complete [], .enter⟩) :
    let k := P.rawProc p (ports := F.dIn) (hN := hN) (hdepth := hdepth)
    k.RunsTo t (oracle F a p rounds N (P.initial t)) (k.start t, none) x
      (some (.inl (P.tally p (N := N) F a t x)), x) := by
  let g := fun t => graph F a p rounds N (P.initial t) P.marked
  obtain ⟨C, hC⟩ := frame_charge (m := m) p rounds N F.dIn P.marked
  let W := 35 + 4 * (encNat (P.cap t + 1)).length + 3 * (encNat F.dIn).length +
    C * (TerminalFrame.stackClock p rounds N (P.initial t) [] + 1)
  have hframe (f : Tour.Frame Node Candidate)
      (hf : (g t).toControl.Legal (Legal p rounds N F.dIn (P.initial t)) (P.cap t) f) :
      (encFrame f).length ≤ W :=
    hC (P.group t) hf
  have hview := view_inSpace p rounds N F.dIn depth P.initial P.cap P.marked
    P.initial_space P.cap_space P.marked_space hN hdepth P.environment P.group P.kind
  have hroot : Legal p rounds N F.dIn (P.initial t) (.complete []) := ⟨P.initial t, rfl⟩
  have hr := Tour.Oracle.runsTo_tally
    (tour := g) (P := fun t => Legal p rounds N F.dIn (P.initial t)) (K := P.cap) (p := t)
    (start := P.start) (hstart := P.start_space) (hview := hview)
    (graph_oracle F a p rounds N (P.initial t) P.marked) hframe
    (graph_sound F a p rounds N (P.initial t) P.marked) hroot trivial
    (complete_below F a p rounds N (P.initial t) P.marked x []) rfl none
  dsimp only [Program.rawProc, Tour.Control.rawProc]
  rw [hstart]
  exact hr

omit [Inhabited Par] in
private theorem workspace_le {init : α → Par} {budget : α → ℕ} (C : ℕ)
    (hi : ComputableInSpace init enc encPar budget) :
    (fun a => P.workspace p (N := N) F.dIn C (init a)) ≼ budget := by
  have hcap := (budget_natSucc (budget_comp_linear P.cap_space hi)).length_le
  have hc := budget_comp_linear P.initial_space hi
  have hmod := (encContext_modulus_budget hc).length_le
  have hclock := (encKeptVisitInput_budget_budget
    (budget_optionGetD ⟨0, 0, 0⟩ (budget_query hc))).length_le
  simp only [encUnary_apply, List.length_replicate] at hclock
  have ht : (fun a => TerminalFrame.stackClock p rounds N (P.initial (init a)) []) ≼ budget := by
    refine (BigOLe.of_le fun a => ?_).trans hclock
    unfold TerminalFrame.stackClock TerminalFrame.stackQuery
    change (((P.initial (init a)).query.map KeptVisitInput.budget).getD 0) ≤ _
    cases (P.initial (init a)).query <;> exact le_rfl
  unfold Program.workspace
  exact (((((BigOLe.const 60 _).add (hi.length_le.const_mul 2)).add (hcap.const_mul 4)).add
    (.const (6 * (encNat F.dIn).length) _)).add ((ht.add (.const 1 _)).const_mul C)).add hmod

include hN hdepth in
/-- The shared evaluator computes the saturated count of marked exact origins and
returns the original cursor. The caller supplies the marked-origin test, the stored
row parameters, and the initial tally frame. -/
theorem tally_inSpace {init : α → Par × ℕ} {S : α → ℕ}
    (hi : ComputableInSpace init enc (encPair encPar encNat) S)
    (hP : ∀ a, F.dim a ≤ (P.initial (init a).1).modulus)
    (hx : ∀ a, (init a).2 < (P.initial (init a).1).modulus)
    (hstart : ∀ a, P.start (init a).1 = ⟨.tally, P.cap (init a).1 + 1, 0, .complete [], .enter⟩) :
    ComputableInSpace (fun a => (some (.inl (P.tally p (N := N) F a (init a).1 (init a).2)),
      (init a).2)) enc (encPair encAnswer encNat)
      fun a => S a + Nat.log2 (enc a).length := by
  let T := system P p (F := F) (hN := hN) (hdepth := hdepth)
  obtain ⟨C, hC⟩ := system_calls P p (F := F) (hN := hN) (hdepth := hdepth)
  let W := fun a => P.workspace p (N := N) F.dIn C (init a).1
  have hi' := budget_prod (budget_sumInl (encC := encRequest) hi.fst') hi.snd'
  let output : α → Answer × ℕ := fun a =>
    (some (.inl (P.tally p (N := N) F a (init a).1 (init a).2)), (init a).2)
  have h := T.computableInSpace_with_answers (f := output) hi'
    (W := W) (B := fun a => W a + 1) (b := W)
    (AnswerOk := fun a ans => (encAnswer ans).length ≤ W a) (fun _ _ h => h) ?_
  · have hs : S ≼ (fun a => S a + Nat.log2 (enc a).length) :=
      .of_le fun _ => Nat.le_add_right _ _
    have hl : (fun a => Nat.log2 (enc a).length) ≼ (fun a => S a + Nat.log2 (enc a).length) :=
      .of_le fun _ => Nat.le_add_left _ _
    have hw := (workspace_le P p F (N := N) C hi.fst').trans hs
    exact h.weaken (((hs.add hw).add (hw.add (.const 1 _))).add hw |>.add hl)
  · intro a
    have hr := raw_tally P p (F := F) (hN := hN) (hdepth := hdepth)
      a (init a).1 (init a).2 (hstart a)
    refine hC a (init a).1 [] (hP a) (hx a) hr ?_
    have ht : P.tally p (N := N) F a (init a).1 (init a).2 ≤ P.cap (init a).1 := Nat.min_le_left _ _
    have hl : (encNat (P.tally p (N := N) F a (init a).1 (init a).2)).length ≤
        (encNat (P.cap (init a).1 + 1)).length :=
      length_encNat_mono (Nat.le_succ_of_le ht)
    change (encAnswer (some (.inl (P.tally p (N := N) F a (init a).1 (init a).2)))).length ≤ W a
    simp only [encAnswer, encOption_some, List.length_cons, length_encSum, Sum.elim_inl,
      W, Program.workspace]
    omega

end Input
end Evaluator
end TerminalTour

namespace SourceTour

/-- A terminal motion node, or a source partway back through its surrounding records. -/
inductive Node (K : ℕ) where
  /-- The existing terminal motion starts at the innermost source. -/
  | motion (node : TerminalTour.Node)
  /-- Already recovered incoming indices, outermost among those recovered first. -/
  | source (origin : ExactOrigin) (recovered : List (Option (Fin K)))

/-- A predecessor of terminal motion or an incoming index of a source step. -/
inductive Candidate (K : ℕ) where
  /-- A predecessor supplied by terminal motion. -/
  | motion (index : TerminalTour.Candidate)
  /-- The candidate incoming index, absent for a direct or copy entry. -/
  | entry (index : Option (Fin K))
  deriving DecidableEq

/-- A local query of the combined motion and source graph. -/
inductive Query (K : ℕ) where
  /-- Administrative request. -/
  | nop
  /-- Forward motion. -/
  | step (node : Node K)
  /-- Invert a candidate edge. -/
  | pre (node : Node K) (index : Candidate K)

/-- The graph's answer is a count, a new node or rejection. -/
abbrev Answer (K : ℕ) := Option (ℕ ⊕ Node K)

/-- One framed token with a tag for motion or source. Motion carries its node. A source
carries the framed origin followed by its list of optional indices. -/
enc_inductive encNode (K : ℕ) : Node K where
  | motion : TerminalTour.encNode
  | source : encExactOrigin, (encList (encOption (encFinite (Fin K))))

/-- One framed token with a motion or source-entry tag followed by the inverse index. -/
enc_inductive encCandidate (K : ℕ) : Candidate K where
  | motion : TerminalTour.encCandidate
  | entry : (encOption (encFinite (Fin K)))

/-- One framed token with a no-op, step or predecessor tag. The predecessor payload frames
its node before the candidate. A step carries only its node. -/
enc_inductive encQuery (K : ℕ) : Query K where
  | nop
  | step : (encNode K)
  | pre : (encNode K), (encCandidate K)

/-- The optional answer contains a tagged binary count or a returned node. -/
abbrev encAnswer (K : ℕ) : Answer K ↪ List Bool := encOption (encSum encNat (encNode K))

/-- The framed phase, counters, node and candidate of a source tour. -/
abbrev encFrame (K : ℕ) := Tour.encFrame (encNode K) (encCandidate K)

variable {m K : ℕ}

/-- The terminal node at an exact origin after recovering the given enclosing entries. -/
def atSource (o : ExactOrigin) : List (Option (Fin K)) → Node K
  | [] => .motion (.source o)
  | t :: ts => .source o (t :: ts)

private def sourcePart : Node K → Option (ExactOrigin × List (Option (Fin K)))
  | .motion (.source o) => some (o, [])
  | .source o ts => some (o, ts)
  | _ => none

private theorem sourcePart_atSource (o : ExactOrigin) (ts : List (Option (Fin K))) :
    sourcePart (atSource o ts) = some (o, ts) := by cases ts <;> rfl

/-- A recovered prefix has positive length and uses only enclosing records of a legal
exact origin. The empty prefix is represented by the underlying motion node. -/
def Legal (p : EstimatorParams) (rounds N ports : ℕ) (root : Context m) : Node K → Prop
  | .motion k => TerminalTour.Legal p rounds N ports root k
  | .source o ts => TerminalTour.Legal p rounds N ports root (.source o) ∧
      ts ≠ [] ∧ ts.length ≤ o.stack.length

private def indices (K : ℕ) : List (Candidate K) :=
  .entry none :: (List.finRange K).map (fun i => .entry (some i))

private theorem mem_indices (t : Option (Fin K)) : .entry t ∈ indices K := by
  cases t <;> simp [indices]

private theorem indices_nodup (K : ℕ) : (indices K).Nodup := by
  refine List.nodup_cons.mpr ⟨by simp, ?_⟩
  exact (List.nodup_finRange K).map (fun _ _ h => Option.some.inj (Candidate.entry.inj h))

private abbrev MotionControl :=
  Tour.Control TerminalTour.Node TerminalTour.Candidate (Option TerminalTour.Query)
    TerminalTour.Answer

private def cands (t : MotionControl) : Node K → List (Candidate K)
  | .motion (.source o) => if o.stack.isEmpty then [] else indices K
  | .motion a => (t.cands a).map .motion
  | .source o ts => if ts.length < o.stack.length then indices K else []

private def index (t : MotionControl) : Node K → Candidate K
  | .motion k => .motion (t.idx k)
  | .source _ ts => .entry (ts.headD none)

private def mark (k : Node K) : Bool :=
  (sourcePart k).any fun (o, ts) => ts.length == o.stack.length

private def final (t : MotionControl) : Node K → Bool
  | .motion k => t.final k
  | _ => false

/-- The source controller extends terminal traversal with the indices of its enclosing records. -/
def control (t : Tour.Control TerminalTour.Node TerminalTour.Candidate
    (Option TerminalTour.Query) TerminalTour.Answer) :
    Tour.Control (Node K) (Candidate K) (Query K) (Answer K) where
  cands := cands t
  idx := index t
  mark := mark
  final := final t
  out := id
  nop := .nop
  ask := .pre
  got _ _ := Tour.answerNode
  askUp := .step
  gotUp _ := Tour.answerNode

variable (p : EstimatorParams) (rounds N : ℕ) (root : Context m)

private def focus (o : ExactOrigin) (d : ℕ) : Option (TerminalFrame × Context m) := do
  let f ← o.stack[d]?
  let owner ← TerminalFrame.replay p rounds N root (o.stack.drop (d + 1))
  some (f, owner)

private abbrev encFocusedRecord (m : ℕ) := encPair encTerminalFrame (encContext (m := m))

private theorem budget_focus {X : Type} {e : X ↪ List Bool} {B : X → ℕ}
    (p : EstimatorParams) (rounds N depth : ℕ) {root : X → Context m}
    {o : X → ExactOrigin} {d : X → ℕ}
    (hc : ComputableInSpace root e encContext B)
    (ho : ComputableInSpace o e encExactOrigin B)
    (hd : ComputableInSpace d e encNat B)
    (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (henv : ∀ a, (root a).ValidEnvironment) (hgroup : ∀ a, (root a).ValidGroup)
    (hkind : ∀ a, ∀ r ∈ (root a).row, r.task.kind.depth rounds ≤ depth) :
    ComputableInSpace (fun x => focus p rounds N (root x) (o x) (d x)) e
      (encOption (encFocusedRecord m)) B := by
  have hs := encExactOrigin_stack_budget ho
  have suffix := budget_comp_linear (listDrop encTerminalFrame) (budget_prod hs hd)
  have record := budget_headD ⟨0, 0⟩ suffix
  have parent := TerminalFrame.replay_inSpace p rounds N depth hc (budget_tail suffix)
    hN hdepth henv hgroup hkind
  have c := budget_optionGetD ⟨0, 0, none⟩ parent
  have good := budget_boolAnd (budget_boolNot (budget_isEmpty suffix)) (budget_optionIsSome parent)
  have pack := budget_optionSome (budget_prod record c)
  refine (budget_ite good pack (budget_const none)).of_enc_eq ?_
  intro x
  have hl : ((o x).stack.drop (d x)).head? = (o x).stack[d x]? := by
    rw [List.head?_eq_getElem?, List.getElem?_drop, Nat.add_zero]
  have ht := List.drop_drop (i := 1) (j := d x) (l := (o x).stack)
  cases hs' : (o x).stack.drop (d x) with
  | nil =>
    have hf : (o x).stack[d x]? = none := hl.symm.trans (by rw [hs']; rfl)
    simp [focus, hf]
  | cons f fs =>
    have hf : (o x).stack[d x]? = some f := by simpa [hs'] using hl.symm
    have htail : (o x).stack.drop (d x + 1) = fs := by
      rw [← ht, hs']
      rfl
    cases hc' : TerminalFrame.replay p rounds N (root x) fs <;>
      simp [focus, hf, htail, hc']

private theorem focus_bound {o : ExactOrigin} {d : ℕ}
    (h : (focus p rounds N root o d).isSome) : d < o.stack.length := by
  cases hs : o.stack[d]? with
  | none => simp [focus, hs] at h
  | some _ => exact (List.getElem?_eq_some_iff.mp hs).1

private noncomputable def enter
    (left : RowCallData m → ℕ → Option (Fin K × ℕ))
    (o : ExactOrigin) (d : ℕ) (t : Option (Fin K)) (x : ℕ) : Option ℕ := do
  let (f, owner) ← focus p rounds N root o d
  let (token, y) ← f.sourceEntry p rounds N owner left x
  if token = t then some y else none

private noncomputable def recover
    (back : RowCallData m → Fin K → ℕ → Option ℕ)
    (o : ExactOrigin) (d : ℕ) (t : Option (Fin K)) (y : ℕ) : Option ℕ := do
  let (f, owner) ← focus p rounds N root o d
  f.sourceReturn p rounds N owner back t y

variable (left : RowCallData m → ℕ → Option (Fin K × ℕ))
  (back : RowCallData m → Fin K → ℕ → Option ℕ)

private theorem enter_eq_some_iff_recover
    (inverse : ∀ row x y i, left row x = some (i, y) ↔ back row i y = some x)
    {o : ExactOrigin} {d x y : ℕ} {t : Option (Fin K)} :
    enter p rounds N root left o d t x = some y ↔
      recover p rounds N root back o d t y = some x := by
  cases h : focus p rounds N root o d with
  | none => simp [enter, recover, h]
  | some ctx =>
    obtain ⟨f, owner⟩ := ctx
    simp only [enter, recover, h, bind, Option.bind_some, Option.bind_eq_some_iff,
      ite_eq_iff, Option.some.injEq, reduceCtorEq, and_false, or_false]
    constructor
    · rintro ⟨⟨j, z⟩, hsource, rfl, rfl⟩
      exact (f.sourceEntry_eq_some_iff p rounds N owner left back inverse).mp hsource
    · intro hback
      exact ⟨(t, y), (f.sourceEntry_eq_some_iff p rounds N owner left back inverse).mpr hback,
        rfl, rfl⟩

private theorem recover_bound {o : ExactOrigin} {d x y : ℕ} {i : Option (Fin K)}
    (h : recover p rounds N root back o d i y = some x) : d < o.stack.length := by
  obtain ⟨ctx, hctx, _⟩ := Option.bind_eq_some_iff.mp h
  exact focus_bound p rounds N root (by simp [hctx])

private abbrev Motion :=
  Tour ℕ TerminalTour.Node TerminalTour.Candidate (Option TerminalTour.Query) TerminalTour.Answer

private noncomputable def step (t : Motion) : ℕ × Node K → Option (ℕ × Node K)
  | (x, .motion k) => (t.step (x, k)).map (fun (y, a) => (y, .motion a))
  | (_, .source _ []) => none
  | (x, .source o (token :: older)) =>
    (enter p rounds N root left o older.length token x).map (fun y => (y, atSource o older))

private noncomputable def pre (t : Motion) (y : ℕ × Node K) : Candidate K → Option (ℕ × Node K)
  | .motion i =>
    match y.2 with
    | .motion k => (t.pre (y.1, k) i).map (fun (x, b) => (x, .motion b))
    | .source _ _ => none
  | .entry i =>
    (sourcePart y.2).bind fun (o, ts) =>
      (recover p rounds N root back o ts.length i y.1).map (fun x => (x, .source o (i :: ts)))

variable {α : Type} {enc : α ↪ List Bool} (F : PairedTimeLayerFamily enc) (a : α)

local notation "T" => TerminalTour.graph F a p rounds N root (fun _ => true)

/-- The terminal graph preceded by checked source entries. Only the outer sources of
complete recovery paths are marked, including the innermost source of an empty path. -/
noncomputable def graph :
    Tour ℕ (Node K) (Candidate K) (Query K) (Answer K) where
  toControl := control (T).toControl
  step := step p rounds N root left T
  pre := pre p rounds N root back T

local notation "G" => graph p rounds N root left back F a
local notation "LegalMotion" => TerminalTour.Legal p rounds N F.dIn root
local notation "LegalSource" => Legal (K := K) p rounds N F.dIn root

private theorem mem_motion_cands (k : TerminalTour.Node) (i : TerminalTour.Candidate) :
    Candidate.motion i ∈ (G).cands (.motion k) ↔ i ∈ (T).cands k := by
  cases k with
  | source o =>
    change Candidate.motion i ∈ (if o.stack.isEmpty then [] else indices K) ↔ i ∈ []
    cases o.stack <;> simp [indices]
  | arrived | complete => simp [graph, control, cands]

private theorem mem_entry_atSource (o : ExactOrigin) (ts : List (Option (Fin K)))
    (i : Option (Fin K)) : Candidate.entry i ∈ (G).cands (atSource o ts) ↔
      ts.length < o.stack.length := by
  cases ts with
  | nil =>
    change Candidate.entry i ∈ (if o.stack.isEmpty then [] else indices K) ↔ 0 < o.stack.length
    cases o.stack <;> simp [mem_indices]
  | cons j ts =>
    change Candidate.entry i ∈ (if (j :: ts).length < o.stack.length then indices K else []) ↔ _
    split <;> simp_all [mem_indices]

private theorem legal_atSource {o : ExactOrigin} {ts : List (Option (Fin K))}
    (ho : LegalMotion (.source o)) (ht : ts.length ≤ o.stack.length) :
    LegalSource (atSource o ts) := by
  cases ts with
  | nil => exact ho
  | cons i ts => exact ⟨ho, List.cons_ne_nil _ _, ht⟩

private theorem sourcePart_legal {k : Node K} {o : ExactOrigin}
    {ts : List (Option (Fin K))} (hk : LegalSource k) (hm : sourcePart k = some (o, ts)) :
    k = atSource o ts ∧ LegalMotion (.source o) := by
  cases k with
  | motion k =>
    cases k with
    | source o' =>
      cases hm
      exact ⟨rfl, hk⟩
    | arrived | complete => cases hm
  | source o' ts' =>
    cases hm
    cases ts with
    | nil => exact (hk.2.1 rfl).elim
    | cons i ts => exact ⟨rfl, hk.1⟩

private theorem step_motion {x y : ℕ} {k l : TerminalTour.Node}
    (h : (T).step (x, k) = some (y, l)) : (G).step (x, .motion k) = some (y, .motion l) := by
  change ((T).step (x, k)).map (fun (z, b) => (z, Node.motion b)) = _
  rw [h]
  rfl

private theorem pre_motion {x y : ℕ} {k l : TerminalTour.Node} {i : TerminalTour.Candidate}
    (h : (T).pre (y, k) i = some (x, l)) :
    (G).pre (y, .motion k) (.motion i) = some (x, .motion l) := by
  change ((T).pre (y, k) i).map (fun (z, b) => (z, Node.motion b)) = _
  rw [h]
  rfl

variable (inverse : ∀ row x y i, left row x = some (i, y) ↔ back row i y = some x)

include inverse in
private theorem pre_spec {x y : ℕ} {k l : Node K} {i : Candidate K}
    (hk : LegalSource k) (hi : i ∈ (G).cands k) (h : (G).pre (y, k) i = some (x, l)) :
    LegalSource l ∧ (G).step (x, l) = some (y, k) ∧ (G).idx l = i := by
  cases i with
  | motion i =>
    cases k with
    | source o ts => cases h
    | motion k =>
      change ((T).pre (y, k) i).map (fun (z, b) => (z, Node.motion b)) = _ at h
      obtain ⟨⟨z, b⟩, hback, he⟩ := Option.map_eq_some_iff.mp h
      cases he
      have hs := TerminalTour.graph_sound F a p rounds N root (fun _ => true)
      have hi' := (mem_motion_cands p rounds N root left back F a k i).mp hi
      change LegalMotion k at hk
      obtain ⟨he, hidx⟩ := hs.step_eq (y := (y, k)) hk trivial hi' hback
      exact ⟨(hs.pre_legal (y := (y, k)) hk trivial hi' hback).1,
        step_motion p rounds N root left back F a he, congrArg Candidate.motion hidx⟩
  | entry i =>
    change (sourcePart k).bind (fun (o, ts) =>
      (recover p rounds N root back o ts.length i y).map
        (fun z => (z, Node.source o (i :: ts)))) = _ at h
    obtain ⟨⟨o, ts⟩, ht, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z, hz, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    obtain ⟨rfl, ho⟩ := sourcePart_legal p rounds N root F hk ht
    have hc := recover_bound p rounds N root back hz
    refine ⟨⟨ho, List.cons_ne_nil _ _, Nat.succ_le_of_lt hc⟩, ?_, rfl⟩
    have henter := (enter_eq_some_iff_recover p rounds N root left back inverse).mpr hz
    change (enter p rounds N root left o ts.length i x).map (fun y => (y, atSource o ts)) = _
    rw [henter]
    rfl

include inverse in
private theorem step_spec {x y : ℕ} {k l : Node K}
    (hk : LegalSource k) (h : (G).step (x, k) = some (y, l)) :
    LegalSource l ∧ (G).idx k ∈ (G).cands l ∧ (G).pre (y, l) ((G).idx k) = some (x, k) := by
  cases k with
  | motion k =>
    change ((T).step (x, k)).map (fun (z, b) => (z, Node.motion b)) = _ at h
    obtain ⟨⟨z, b⟩, hstep, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    have hs := TerminalTour.graph_sound F a p rounds N root (fun _ => true)
    change LegalMotion k at hk
    obtain ⟨hm, hback⟩ := hs.pre_eq (x := (x, k)) hk trivial hstep
    exact ⟨(hs.step_legal (x := (x, k)) hk trivial hstep).1,
      (mem_motion_cands p rounds N root left back F a b ((T).idx k)).mpr hm,
      pre_motion p rounds N root left back F a hback⟩
  | source o ts =>
    cases ts with
    | nil => cases h
    | cons i ts =>
      change (enter p rounds N root left o ts.length i x).map (fun z => (z, atSource o ts)) = _
        at h
      obtain ⟨z, hz, he⟩ := Option.map_eq_some_iff.mp h
      cases he
      have hback := (enter_eq_some_iff_recover p rounds N root left back inverse).mp hz
      have hc := recover_bound p rounds N root back hback
      refine ⟨legal_atSource p rounds N root F hk.1 hc.le,
        (mem_entry_atSource p rounds N root left back F a o ts i).mpr hc, ?_⟩
      change (sourcePart (atSource o ts)).bind (fun (q, ls) =>
        (recover p rounds N root back q ls.length i y).map
          (fun w => (w, Node.source q (i :: ls)))) = _
      rw [sourcePart_atSource, Option.bind_some]
      change (recover p rounds N root back o ts.length i y).map
        (fun w => (w, Node.source o (i :: ts))) = _
      rw [hback]
      rfl

include inverse in
/-- Every checked source step and terminal motion step is undone by its recorded
predecessor index. The sources are leaves of the resulting predecessor tree. -/
theorem graph_sound : (G).Sound LegalSource (fun _ => True) where
  step_eq hk _ hi h :=
    let ⟨_, hr, hi'⟩ := pre_spec p rounds N root left back F a inverse hk hi h
    ⟨hr, hi'⟩
  pre_eq hk _ h := (step_spec p rounds N root left back F a inverse hk h).2
  pre_legal hk _ hi h := ⟨(pre_spec p rounds N root left back F a inverse hk hi h).1, trivial⟩
  step_legal hk _ h := ⟨(step_spec p rounds N root left back F a inverse hk h).1, trivial⟩
  nodup k := by
    have hs := TerminalTour.graph_sound F a p rounds N root (fun _ => true)
    cases k with
    | motion k =>
      cases k with
      | source o =>
        change (if o.stack.isEmpty then [] else indices K).Nodup
        split
        · exact List.nodup_nil
        · exact indices_nodup K
      | arrived | complete =>
        exact (hs.nodup _).map (fun _ _ h => Candidate.motion.inj h)
    | source o ts =>
      change (if ts.length < o.stack.length then indices K else []).Nodup
      split
      · exact indices_nodup K
      · exact List.nodup_nil
  mark_cands {k} h := by
    cases k with
    | motion k =>
      cases k with
      | source o =>
        have he : o.stack.length = 0 := (beq_iff_eq.mp h).symm
        have hn := List.length_eq_zero_iff.mp he
        simp [graph, control, cands, hn]
      | arrived | complete => cases h
    | source o ts =>
      have he : ts.length = o.stack.length := beq_iff_eq.mp h
      simp [graph, control, cands, he]

private theorem replay_length_le {frames : List TerminalFrame} {target : Context m}
    (h : TerminalFrame.replay p rounds N root frames = some target) :
    frames.length + (target.query.getD ⟨0, 0, 0⟩).budget ≤
      (root.query.getD ⟨0, 0, 0⟩).budget := by
  induction frames generalizing target with
  | nil => cases h; simp
  | cons f older ih =>
    change TerminalFrame.replayStep p rounds N f
      (TerminalFrame.replay p rounds N root older) = _ at h
    obtain ⟨parent, hp, hn⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨call, hc, he⟩ := Option.bind_eq_some_iff.mp hn
    cases he
    have hh := ih hp
    cases hr : parent.row with
    | none => simp [TerminalFrame.read, TerminalFrame.owner, hr] at hc
    | some row =>
      obtain ⟨_, _, hd⟩ := TerminalFrame.read_spec p rounds N hr hc
      have hpos : 0 < f.slack row.query := dyadicSlack_pos _ _
      simp only [Context.query, hr, Option.map_some, Option.getD_some, Row.ofCall,
        List.length_cons] at hh ⊢
      omega

/-- Registers reconstructed for a product move through a recovered source address. -/
structure PairedReplay (m : ℕ) where
  /-- The enclosing terminal record. -/
  record : TerminalFrame
  /-- Its parent before selecting the descriptor. -/
  parent : Context m
  /-- The lower row task, environment, clock and outgoing port. -/
  row : RowCallData m

/-- Frame the enclosing record and parent before the selected lower row. -/
enc_structure encPairedReplay : PairedReplay m where
  record : encTerminalFrame, parent : (encContext (m := m)), row : (encRowCallData (m := m))

/-- Replay the enclosing record at the recovery depth and select its lower product row. -/
noncomputable def replayPaired (o : ExactOrigin) (d : ℕ) : Option (PairedReplay m) := do
  let (f, parent) ← focus p rounds N root o d
  let row ← f.sourceFirstRead p rounds N parent
  some ⟨f, parent, row⟩

private theorem replayPaired_spec {o : ExactOrigin} {d : ℕ} {u : PairedReplay m}
    (h : replayPaired p rounds N root o d = some u) :
    o.stack[d]? = some u.record ∧
      TerminalFrame.replay p rounds N root (o.stack.drop (d + 1)) = some u.parent ∧
      u.record.sourceFirstRead p rounds N u.parent = some u.row := by
  obtain ⟨⟨f, c⟩, hfocus, hrow⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r, hr, he⟩ := Option.bind_eq_some_iff.mp hrow
  cases he
  obtain ⟨f', hf, hparent⟩ := Option.bind_eq_some_iff.mp hfocus
  obtain ⟨c', hc, he⟩ := Option.bind_eq_some_iff.mp hparent
  cases he
  exact ⟨hf, hc, hr⟩

/-- A replayed product row has strictly less clock than the root. The drop funds the
producing group's slack and the number of enclosing records already replayed. -/
theorem replayPaired_clock {o : ExactOrigin} {d : ℕ} {u : PairedReplay m}
    (h : replayPaired p rounds N root o d = some u) :
    ∃ r, u.parent.row = some r ∧
      u.row.clock + (o.stack.drop (d + 1)).length + u.record.slack r.query ≤
        TerminalFrame.stackClock p rounds N root [] := by
  obtain ⟨_, hp, hr⟩ := replayPaired_spec p rounds N root h
  have hc := replay_length_le p rounds N root hp
  cases hrow : u.parent.row with
  | none => simp [TerminalFrame.sourceFirstRead, TerminalFrame.sourceOwner, TerminalFrame.read,
      TerminalFrame.owner, hrow] at hr
  | some r =>
    have hd := TerminalFrame.sourceFirstRead_drop p rounds N hrow hr
    refine ⟨r, rfl, ?_⟩
    simp only [Context.query, hrow, Option.map_some, Option.getD_some] at hc
    have he : TerminalFrame.stackClock p rounds N root [] =
        (root.query.getD ⟨0, 0, 0⟩).budget := by
      cases hq : root.query <;> simp [TerminalFrame.stackClock, TerminalFrame.stackQuery,
        TerminalFrame.replay, hq]
    rw [he]
    change (o.stack.drop (d + 1)).length + r.query.budget ≤
      (root.query.getD ⟨0, 0, 0⟩).budget at hc
    omega

/-- Recomputing a product's lower call uses only the stored origin, depth and root context.
In particular, no copy of either endpoint is needed for replay. -/
theorem budget_replayPaired {X : Type} {e : X ↪ List Bool} {B : X → ℕ}
    (p : EstimatorParams) (rounds N depth : ℕ) {root : X → Context m}
    {o : X → ExactOrigin} {d : X → ℕ}
    (hc : ComputableInSpace root e encContext B)
    (ho : ComputableInSpace o e encExactOrigin B)
    (hd : ComputableInSpace d e encNat B)
    (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (henv : ∀ a, (root a).ValidEnvironment) (hgroup : ∀ a, (root a).ValidGroup)
    (hkind : ∀ a, ∀ r ∈ (root a).row, r.task.kind.depth rounds ≤ depth) :
    ComputableInSpace (fun x => replayPaired p rounds N (root x) (o x) (d x)) e
      (encOption encPairedReplay) B := by
  let ef := encFocusedRecord m
  have hf := budget_focus p rounds N depth hc ho hd hN hdepth henv hgroup hkind
  let fr := fst encTerminalFrame (encContext (m := m))
  let ctx := snd encTerminalFrame (encContext (m := m))
  have read := TerminalFrame.budget_sourceFirstRead p rounds N fr ctx
  have pair := budget_optionSome
    (encPairedReplay_mk_budget fr ctx (budget_optionGetD (emptyRowCall m) read))
  have pack := budget_ite (budget_optionIsSome read) pair (budget_const none)
  refine (budget_comp_linear (optionElim (encA := ef) none pack) hf).of_enc_eq ?_
  intro x
  unfold replayPaired
  cases h : focus p rounds N (root x) (o x) (d x) with
  | none => rfl
  | some z =>
    obtain ⟨f, c⟩ := z
    cases hread : f.sourceFirstRead p rounds N c <;> simp [hread]

private theorem origin_length_le {o : ExactOrigin} (ho : LegalMotion (.source o)) :
    o.stack.length ≤ TerminalFrame.stackClock p rounds N root [] := by
  obtain ⟨target, ht⟩ := TerminalTour.completion_replays p rounds N root ho
  have hh := replay_length_le p rounds N root ht
  change _ ≤ ((root.query.map KeptVisitInput.budget).getD 0)
  cases h : root.query
  · simpa only [h, Option.map_none, Option.getD_none] using (Nat.le_add_right ..).trans hh
  · simpa only [h, Option.map_some, Option.getD_some] using (Nat.le_add_right ..).trans hh

private theorem not_mem_motion_atSource (o : ExactOrigin) (ts : List (Option (Fin K)))
    (i : TerminalTour.Candidate) : Candidate.motion i ∉ (G).cands (atSource o ts) := by
  cases ts with
  | nil =>
    change Candidate.motion i ∉ (if o.stack.isEmpty then [] else indices K)
    split <;> simp [indices]
  | cons t ts =>
    change Candidate.motion i ∉ (if (t :: ts).length < o.stack.length then indices K else [])
    split <;> simp [indices]

private theorem below_atSource (o : ExactOrigin) (ts : List (Option (Fin K))) (x : ℕ)
    (ht : ts.length ≤ o.stack.length) :
    (G).Below (o.stack.length - ts.length + 1) (x, atSource o ts) := by
  generalize he : o.stack.length - ts.length = d
  induction d using Nat.strong_induction_on generalizing ts x with
  | ind d ih =>
    refine Or.inr fun i hi ⟨y, k⟩ h => ?_
    cases i with
    | motion i =>
      exact False.elim (not_mem_motion_atSource p rounds N root left back F a o ts i hi)
    | entry i =>
      change (sourcePart (atSource o ts)).bind (fun (b, us) =>
        (recover p rounds N root back b us.length i x).map
          (fun y => (y, Node.source b (i :: us)))) = _ at h
      rw [sourcePart_atSource, Option.bind_some] at h
      change (recover p rounds N root back o ts.length i x).map
        (fun y => (y, Node.source o (i :: ts))) = _ at h
      obtain ⟨z, hz, hh⟩ := Option.map_eq_some_iff.mp h
      cases hh
      have hc := recover_bound p rounds N root back hz
      have hnext : (i :: ts).length ≤ o.stack.length := Nat.succ_le_of_lt hc
      have hlt : o.stack.length - (i :: ts).length < d := by
        simp only [List.length_cons]
        omega
      exact Tour.Below.mono (G) (ih _ hlt (i :: ts) y hnext rfl) (by omega)

private theorem below_motion {k : TerminalTour.Node} {h x : ℕ}
    (hk : LegalMotion k) (hb : (T).Below h (x, k)) :
    (G).Below (h + TerminalFrame.stackClock p rounds N root []) (x, .motion k) := by
  induction h generalizing x k with
  | zero => exact hb.elim
  | succ h ih =>
    cases k with
    | source o =>
      have ho := origin_length_le p rounds N root F hk
      apply Tour.Below.mono (G) (below_atSource p rounds N root left back F a o [] x (by simp))
      simp only [List.length_nil, Nat.sub_zero]
      omega
    | arrived | complete =>
      rw [Nat.succ_add]
      refine Or.inr fun i hi ⟨y, b⟩ hpre => ?_
      cases i with
      | entry i => cases hpre
      | motion i =>
        change ((T).pre (x, _) i).map (fun (z, b) => (z, Node.motion b)) = _ at hpre
        obtain ⟨⟨z, b'⟩, hback, he⟩ := Option.map_eq_some_iff.mp hpre
        cases he
        have hmem := (mem_motion_cands p rounds N root left back F a _ i).mp hi
        have hs := TerminalTour.graph_sound F a p rounds N root (fun _ => true)
        exact ih (hs.pre_legal (y := (x, _)) hk trivial hmem hback).1
          ((hb.resolve_left (by intro hm; cases hm)) i hmem _ hback)

/-- The added source steps consume a list whose length is bounded by the initial clock.
The completion traversal uses the original bound plus at most that many source steps. -/
theorem complete_below (x : ℕ) :
    (G).Below (2 * TerminalFrame.stackClock p rounds N root [] + 3)
      (x, .motion (.complete [])) := by
  have hb := TerminalTour.complete_below F a p rounds N root (fun _ => true) x []
  rw [show 2 * TerminalFrame.stackClock p rounds N root [] + 3 =
      (TerminalFrame.stackClock p rounds N root [] + 3) +
        TerminalFrame.stackClock p rounds N root [] by omega]
  exact below_motion p rounds N root left back F a (k := .complete []) ⟨root, rfl⟩ hb

/-- At a fully recovered path the mark is at its outer source. An empty path starts in
the original motion node. -/
theorem mark_atSource (o : ExactOrigin) (ts : List (Option (Fin K))) :
    (G).mark (atSource o ts) = true ↔ ts.length = o.stack.length := by
  simp [graph, control, mark, sourcePart_atSource]

private theorem marked_atSource {k : Node K} (hLegal : LegalSource k) (hk : (G).mark k = true) :
    ∃ o ts, k = atSource o ts ∧ ts.length = o.stack.length := by
  by_cases hs : ∃ o ts, k = atSource o ts
  · obtain ⟨o, ts, rfl⟩ := hs
    exact ⟨o, ts, rfl, (mark_atSource p rounds N root left back F a _ _).mp hk⟩
  · cases k with
    | motion l =>
      cases l with
      | source o => exact False.elim (hs ⟨o, [], rfl⟩)
      | arrived | complete => cases hk
    | source o ts =>
      cases ts with
      | nil => exact False.elim (hLegal.2.1 rfl)
      | cons i ts => exact False.elim (hs ⟨o, i :: ts, rfl⟩)

include inverse in
/-- The completion tally visits exactly the fully recovered sources that reach its target. -/
theorem mem_complete_marks (forward : Bool) (y : ℕ) (u : ℕ × Node K) :
    u ∈ (G).marks forward (2 * TerminalFrame.stackClock p rounds N root [] + 3)
      (y, .motion (.complete [])) ↔
      ∃ (x : ℕ) (o : ExactOrigin) (ts : List (Option (Fin K))),
        u = (x, atSource o ts) ∧ LegalMotion (.source o) ∧ ts.length = o.stack.length ∧
          (G).Reach (x, atSource o ts) (y, .motion (.complete [])) := by
  have hs := graph_sound p rounds N root left back F a inverse
  constructor
  · intro hm
    obtain ⟨hm, hk, _, hr⟩ := hs.mem_marks (x := u) (y := (y, .motion (.complete [])))
      (show LegalSource (.motion (.complete [])) from ⟨root, rfl⟩) trivial hm
    obtain ⟨o, ts, ht, hlen⟩ := marked_atSource p rounds N root left back F a hk hm
    have ho := (sourcePart_legal p rounds N root F hk (by rw [ht, sourcePart_atSource])).2
    have he : u = (u.1, atSource o ts) := Prod.ext rfl ht
    exact ⟨u.1, o, ts, he, ho, hlen, he ▸ hr⟩
  · rintro ⟨x, o, ts, rfl, ho, hlen, hr⟩
    exact hs.mem_marks_of_reach (legal_atSource p rounds N root F ho hlen.le) trivial
      ((mark_atSource p rounds N root left back F a o ts).mpr hlen) hr
      (complete_below p rounds N root left back F a y)

open Cslib.StreamArithmetic in
include inverse in
/-- A scored mark is a fully recovered source whose prescribed digit stream rounds to the
queried word and whose motion reaches the target. The stream is evaluated at the outer cursor. -/
theorem mem_scored_marks (read : Node K → ℕ → ℕ → Dig) (place : ℕ)
    (forward : Bool) (word y : ℕ) (u : (ℕ × ℕ) × ScoreTerminalTour.Node (Node K)) :
    let height := 2 * TerminalFrame.stackClock p rounds N root [] + 3
    let scored := ScoreTerminalTour.tour (G) place read
    u ∈ scored.marks forward (height + (2 * (place + 5) + 2))
      ((word, y), .motion (.motion (.complete []))) ↔
      ∃ (x : ℕ) (o : ExactOrigin) (ts : List (Option (Fin K))),
        u = ((0, x), .score (atSource o ts) (.suffix 0 0)) ∧
          LegalMotion (.source o) ∧ ts.length = o.stack.length ∧
          scoreWord (read (atSource o ts) x) place = word ∧
          (G).Reach (x, atSource o ts) (y, .motion (.complete [])) := by
  dsimp only
  rw [ScoreTerminalTour.mem_marks_motion (G) place read
    (graph_sound p rounds N root left back F a inverse)
    (show LegalSource (.motion (.complete [])) from ⟨root, rfl⟩) trivial
    (complete_below p rounds N root left back F a y) forward u]
  constructor
  · rintro ⟨x, k, hk, hlegal, _, hmark, hword, hreach⟩
    obtain ⟨o, ts, rfl, hlen⟩ := marked_atSource p rounds N root left back F a hlegal hmark
    have ho := (sourcePart_legal p rounds N root F hlegal (sourcePart_atSource o ts)).2
    exact ⟨x, o, ts, hk, ho, hlen, hword, hreach⟩
  · rintro ⟨x, o, ts, rfl, ho, hlen, hword, hreach⟩
    exact ⟨x, atSource o ts, rfl, legal_atSource p rounds N root F ho hlen.le, trivial,
      (mark_atSource p rounds N root left back F a o ts).mpr hlen, hword, hreach⟩

private def transition (g : Tour ℕ (Node K) (Candidate K) (Query K) (Answer K)) :
    Query K → ℕ → Option (ℕ × Node K)
  | .nop, _ => none
  | .step k, x => g.step (x, k)
  | .pre k i, y => g.pre (y, k) i

private def transitionReply (g : Tour ℕ (Node K) (Candidate K) (Query K) (Answer K))
    (q : Query K) (x : ℕ) : Answer K × ℕ :=
  (transition g q x).elim (none, x) fun (y, k) => (some (.inr k), y)

private theorem transitionReply_oracle
    (g : Tour ℕ (Node K) (Candidate K) (Query K) (Answer K)) (h : g.toControl = (G).toControl) :
    g.Oracle LegalSource (fun _ => True) (transitionReply g) := by
  have move (v : Option (ℕ × Node K)) (x : ℕ) :
      let r : Answer K × ℕ := v.elim (none, x) fun (y, k) => (some (.inr k), y)
      (Tour.answerNode (some r.1)).map (r.2, ·) = v ∧ (v = none → r.2 = x) := by
    rcases v with _ | ⟨y, k⟩ <;> simp [Tour.answerNode]
  rcases g with ⟨control, step, pre⟩
  change control = (G).toControl at h
  subst control
  exact ⟨fun _ => rfl, fun _ _ _ => move _ _, fun _ _ => move _ _⟩

/-- Interpret the source and terminal transitions. Rejection preserves the live cursor. -/
noncomputable def oracle : Query K → ℕ → Answer K × ℕ := transitionReply (G)

/-- One restoring query realizes each elementary tour operation. -/
theorem graph_oracle :
    (G).Oracle LegalSource (fun _ => True) (oracle p rounds N root left back F a) :=
  transitionReply_oracle p rounds N root left back F a (G) rfl

private def checkChildOrdinal (read : Context m → TerminalFrame → ℕ → Option ℕ)
    (x : ℕ) (f : TerminalFrame) (owner : Context m) : Bool :=
  owner.query.any fun q => read owner f x == some q.ordinal

/-- Tag either a decision that needs no ordinal read or a terminal record followed by
its replayed owner. The owner carries the ordinal requested by the parent. -/
abbrev encChildOrdinalCheck (m : ℕ) :=
  encSum encBool (encPair encTerminalFrame (encContext (m := m)))

/-- Reconstruct the inner descriptor and its owner before any read of the live cursor.
Outer source edges are left for exposure. Malformed token lists and failed replays reject. -/
def childOrdinalCheck : Node K → Bool ⊕ (TerminalFrame × Context m)
  | .source o (_ :: ts) =>
    if ts.length + 1 < o.stack.length then
      (focus p rounds N root o ts.length).elim (.inl false) .inr
    else .inl (ts.length + 1 == o.stack.length)
  | .source _ [] => .inl false
  | .motion (.source o) =>
    if o.stack.isEmpty then .inl true else
      (TerminalFrame.replay p rounds N root o.stack).elim (.inl false) fun c => .inr (o.leaf, c)
  | .motion _ => .inl true

/-- Every child-ordinal read is in the scope of at least one enclosing terminal
descent. Its owner is obtained by replaying precisely that enclosing suffix. -/
theorem childOrdinalCheck_scope {k : Node K} {f : TerminalFrame} {owner : Context m}
    (h : childOrdinalCheck p rounds N root k = .inr (f, owner)) :
    ∃ frames : List TerminalFrame, frames ≠ [] ∧
      TerminalFrame.replay p rounds N root frames = some owner := by
  cases k with
  | source o ts =>
    cases ts with
    | nil => cases h
    | cons t ts =>
      by_cases hl : ts.length + 1 < o.stack.length
      · simp only [childOrdinalCheck, hl, ↓reduceIte] at h
        cases hh : focus p rounds N root o ts.length with
        | none => simp [hh] at h
        | some z =>
          have hz : z = (f, owner) := by simpa only [hh, Option.elim_some, Sum.inr.injEq] using h
          subst z
          obtain ⟨record, _, hc⟩ := Option.bind_eq_some_iff.mp hh
          obtain ⟨c, hc, he⟩ := Option.bind_eq_some_iff.mp hc
          have hr : c = owner := congrArg Prod.snd (Option.some.inj he)
          exact ⟨o.stack.drop (ts.length + 1), by simpa using hl, hr ▸ hc⟩
      · simp [childOrdinalCheck, hl] at h
  | motion node =>
    cases node with
    | arrived | complete => cases h
    | source o =>
      cases hstack : o.stack with
      | nil => simp [childOrdinalCheck, hstack] at h
      | cons t ts =>
        cases hr : TerminalFrame.replay p rounds N root (t :: ts) with
        | none => simp [childOrdinalCheck, hstack, hr] at h
        | some c =>
          have hpair : (o.leaf, c) = (f, owner) := by
            simpa [childOrdinalCheck, hstack, hr] using h
          have he : c = owner := congrArg Prod.snd hpair
          exact ⟨t :: ts, List.cons_ne_nil _ _, he ▸ hr⟩

/-- An ordinal check enters a strictly smaller clock before selecting the descriptor.
The enclosing records account for at least one unit of the decrease. -/
theorem childOrdinalCheck_clock_lt {k : Node K} {f : TerminalFrame} {owner : Context m}
    (h : childOrdinalCheck p rounds N root k = .inr (f, owner)) :
    (owner.query.getD ⟨0, 0, 0⟩).budget < (root.query.getD ⟨0, 0, 0⟩).budget := by
  obtain ⟨frames, hn, hr⟩ := childOrdinalCheck_scope p rounds N root h
  have hc := replay_length_le p rounds N root hr
  have hp := List.length_pos_iff.mpr hn
  omega

/-- At each inner source, check the selected descriptor against the requested retained
ordinal in its replayed row. The same check uses the live source cursor in either
direction and skips the outer edge, which has no parent port. -/
def matchesChild (read : Context m → TerminalFrame → ℕ → Option ℕ)
    (u : ℕ × Node K) : Bool :=
  (childOrdinalCheck p rounds N root u.2).elim id fun (f, owner) =>
    checkChildOrdinal read u.1 f owner

/-- The source graph with child selections restricted to their retained representatives.
The outer source still needs its exposure test before it can count as a port. -/
noncomputable def retainedGraph (read : Context m → TerminalFrame → ℕ → Option ℕ) :
    Tour ℕ (Node K) (Candidate K) (Query K) (Answer K) :=
  (G).guardSteps (matchesChild p rounds N root read)

include inverse in
/-- Child ordinal filtering preserves the source tour's inverse laws. -/
theorem retainedGraph_sound (read : Context m → TerminalFrame → ℕ → Option ℕ) :
    (retainedGraph p rounds N root left back F a read).Sound LegalSource (fun _ => True) :=
  Tour.Sound.guardSteps (G) (graph_sound p rounds N root left back F a inverse)
    (matchesChild p rounds N root read)

/-- The existing completion height also bounds the retained source search. -/
theorem retainedGraph_complete_below (read : Context m → TerminalFrame → ℕ → Option ℕ) (x : ℕ) :
    (retainedGraph p rounds N root left back F a read).Below
      (2 * TerminalFrame.stackClock p rounds N root [] + 3) (x, .motion (.complete [])) :=
  Tour.Below.guardSteps (G) (matchesChild p rounds N root read)
    (complete_below p rounds N root left back F a x)

/-- Interpret the retained source tour. A rejected candidate keeps the cursor at the target. -/
noncomputable def retainedOracle (read : Context m → TerminalFrame → ℕ → Option ℕ) :
    Query K → ℕ → Answer K × ℕ :=
  transitionReply (retainedGraph p rounds N root left back F a read)

/-- A retained tour reply gives its guarded edge, with restoration on rejection. -/
theorem retainedGraph_oracle (read : Context m → TerminalFrame → ℕ → Option ℕ) :
    (retainedGraph p rounds N root left back F a read).Oracle LegalSource (fun _ => True)
      (retainedOracle p rounds N root left back F a read) :=
  transitionReply_oracle p rounds N root left back F a _ rfl

private theorem token_charge (t : Option (Fin K)) :
    (encOption (encFinite (Fin K)) t).length ≤ K + 1 := by
  rcases t with _ | i
  · simp
  · have h := length_encFinite_lt i
    rw [Nat.card_fin] at h
    exact Nat.succ_le_succ h.le

private theorem node_charge (C D : ℕ)
    (hCD : ∀ {k : TerminalTour.Node}, TerminalTour.Legal p rounds N F.dIn root k →
      (TerminalTour.encNode k).length ≤ 4 * (C * TerminalFrame.stackClock p rounds N root []) +
        2 * (D * (TerminalFrame.stackClock p rounds N root [] + 1)) + (encNat F.dIn).length + 5)
    {k : Node K} (hk : LegalSource k) :
    (encNode K k).length ≤
      (16 * C + 8 * D + 2 * (2 * K + 3)) * (TerminalFrame.stackClock p rounds N root [] + 1) +
        4 * (encNat F.dIn).length + 25 := by
  let n := TerminalFrame.stackClock p rounds N root []
  change _ ≤ (16 * C + 8 * D + 2 * (2 * K + 3)) * (n + 1) + 4 * (encNat F.dIn).length + 25
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc 16, Nat.mul_assoc 8, Nat.mul_assoc 2 (2 * K + 3),
    Nat.mul_succ C, Nat.mul_succ (2 * K + 3)]
  cases k with
  | motion k =>
    have h := hCD hk
    change (TerminalTour.encNode k).length ≤ 4 * (C * n) + 2 * (D * (n + 1)) +
      (encNat F.dIn).length + 5 at h
    simp only [encNode_apply, encNode_tokens, encNodeTokenEncoding, length_encList, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, encSum_inl, List.length_cons]
    omega
  | source o ts =>
    obtain ⟨ho, _, ht⟩ := hk
    have h := hCD ho
    simp only [TerminalTour.encNode_apply, TerminalTour.encNodePayload, TerminalTour.encNode_toSum,
      length_encSum, Sum.elim_inl] at h
    have hclock : o.stack.length ≤ n := origin_length_le p rounds N root F ho
    have hl := length_encList_le (encOption (encFinite (Fin K))) ts
      (fun i _ => token_charge i)
    have hts := Nat.mul_le_mul_right (2 * K + 3) (ht.trans hclock)
    rw [encNode_apply, encNode_tokens, encNodeTokenEncoding, length_encList]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, encSum_inr,
      List.length_cons, length_encPair]
    change (encExactOrigin o).length + 1 ≤ 4 * (C * n) + 2 * (D * (n + 1)) +
      (encNat F.dIn).length + 5 at h
    have he : (2 * K + 3) = 2 * (K + 1) + 1 := by omega
    rw [he] at hts ⊢
    rw [Nat.mul_comm (2 * (K + 1) + 1) n]
    omega

private theorem candidate_charge {k : Node K} {i : Candidate K} (hi : i ∈ (G).cands k)
    (b : ℕ) (h : ∀ {q : TerminalTour.Node} {c : TerminalTour.Candidate},
      k = .motion q → c ∈ (TerminalTour.graph F a p rounds N root (fun _ => true)).cands q →
        (TerminalTour.encCandidate c).length ≤ b) :
    (encCandidate K i).length ≤ 2 * b + 2 * K + 5 := by
  cases i with
  | motion i =>
    cases k with
    | source o ts =>
      exfalso
      change Candidate.motion i ∈ (if ts.length < o.stack.length then indices K else []) at hi
      split at hi
      · simp [indices] at hi
      · simp at hi
    | motion k =>
      have hb := h rfl ((mem_motion_cands p rounds N root left back F a k i).mp hi)
      simp only [encCandidate_apply, encCandidate_tokens, encCandidateTokenEncoding,
        length_encList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, encSum_inl,
        List.length_cons]
      omega
  | entry t =>
    have ht := token_charge t
    simp only [encCandidate_apply, encCandidate_tokens, encCandidateTokenEncoding,
      length_encList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, encSum_inr,
      List.length_cons]
    omega

private theorem query_charge (node index cap : ℕ) {f : Tour.Frame (Node K) (Candidate K)}
    {q : Query K} (hs : (G).toControl.Saves LegalSource cap f q)
    (hn : (encNode K f.node).length ≤ node)
    (hi : ∀ i ∈ (G).cands f.node, (encCandidate K i).length ≤ index) :
    (encQuery K q).length ≤ 4 * node + 2 * index + 7 := by
  rcases hs.2 with hq | ⟨i, hgot, hq⟩ | ⟨_, hq⟩
  · subst q
    change (encQuery K .nop).length ≤ _
    rw [show (encQuery K .nop).length = 3 by rfl]
    omega
  · subst q
    have hc := hi i (hs.1.sub i (.inr hgot))
    change (encQuery K (.pre f.node i)).length ≤ _
    simp only [encQuery_apply, encQuery_tokens, encQueryTokenEncoding, length_encList,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, encSum_inr, List.length_cons,
      length_encPair]
    omega
  · subst q
    change (encQuery K (.step f.node)).length ≤ _
    simp only [encQuery_apply, encQuery_tokens, encQueryTokenEncoding, length_encList,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, encSum_inr, encSum_inl,
      List.length_cons]
    omega

include inverse in
private theorem reply_charge (node cap : ℕ) {f : Tour.Frame (Node K) (Candidate K)} {q : Query K}
    (hs : (G).toControl.Saves LegalSource cap f q)
    (hn : ∀ k, LegalSource k → (encNode K k).length ≤ node) (x : ℕ) :
    (encAnswer K (oracle p rounds N root left back F a q x).1).length ≤ node + 2 := by
  let v := transition (G) q x
  have hout {y : ℕ} {k : Node K} (h : v = some (y, k)) : LegalSource k := by
    have hG := graph_sound p rounds N root left back F a inverse
    rcases hs.2 with hq | ⟨i, hgot, hq⟩ | ⟨_, hq⟩
    · subst q
      change (none : Option (ℕ × Node K)) = some (y, k) at h
      cases h
    · subst q
      exact (hG.pre_legal (x := (y, k)) (y := (x, f.node)) hs.1.node trivial
        (hs.1.sub i (.inr hgot)) h).1
    · subst q
      exact (hG.step_legal (x := (x, f.node)) (y := (y, k)) hs.1.node trivial h).1
  change (encAnswer K (v.elim (none, x) fun (y, k) => (some (.inr k), y)).1).length ≤ _
  rcases hv : v with _ | ⟨y, k⟩
  · change 0 ≤ _
    exact Nat.zero_le _
  · have hb := hn k (hout hv)
    change (encAnswer K (some (.inr k))).length ≤ _
    simp only [encAnswer, encOption_some, List.length_cons, length_encSum, Sum.elim_inr]
    omega

private theorem motion_register_bounds :
    ∃ C : ℕ, ∀ {root : Context m}, root.ValidGroup →
      ∀ (input : α) (left : RowCallData m → ℕ → Option (Fin K × ℕ))
        (back : RowCallData m → Fin K → ℕ → Option ℕ),
      let limit := C * (TerminalFrame.stackClock p rounds N root [] + 1)
      ∀ k : Node K, Legal p rounds N F.dIn root k →
        (encNode K k).length ≤ limit ∧
        ∀ i ∈ (graph p rounds N root left back F input).cands k,
          (encCandidate K i).length ≤ limit := by
  obtain ⟨C, D, hCD⟩ := TerminalTour.register_charge (m := m) p rounds N F.dIn
  let A := 16 * C + 8 * D + 2 * (2 * K + 3)
  let d := (encNat F.dIn).length
  let E := 4 * d + 2 * K + 25
  refine ⟨A + 4 * D + E, fun {root} hg input left back k hk => ?_⟩
  let n := TerminalFrame.stackClock p rounds N root [] + 1
  have hn := node_charge p rounds N root F C D (fun hk => (hCD hg hk).1) hk
  have hE : E ≤ E * n := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  constructor
  · change (encNode K k).length ≤ (A + 4 * D + E) * n
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc 4]
    change (encNode K k).length ≤ A * n + 4 * d + 25 at hn
    change 4 * d + 2 * K + 25 ≤ E * n at hE
    omega
  · intro i hi
    have him := candidate_charge p rounds N root left back F input hi (2 * (D * n) + d + 3)
      (by
        intro q c he hc
        have hq : TerminalTour.Legal p rounds N F.dIn root q := by
          rw [he] at hk
          exact hk
        exact (hCD hg hq).2 c hc)
    change (encCandidate K i).length ≤ (A + 4 * D + E) * n
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc 4]
    change 4 * d + 2 * K + 25 ≤ E * n at hE
    omega

/-- The encoded frame, query, reply and stack delimiter fit a common bound in the
initial clock and binary cap, uniform in the input and the lower row's inverse operations.
The cursor stays in shared state. -/
theorem saved_charge :
    ∃ C : ℕ, ∀ (input : α) (left : RowCallData m → ℕ → Option (Fin K × ℕ))
      (back : RowCallData m → Fin K → ℕ → Option ℕ),
      (∀ row x y i, left row x = some (i, y) ↔ back row i y = some x) →
      ∀ {root : Context m} {cap : ℕ} {f : Tour.Frame (Node K) (Candidate K)}
        {q : Query K}, root.ValidGroup →
      (graph p rounds N root left back F input).toControl.Saves
        (Legal p rounds N F.dIn root) cap f q →
      ∀ x, (encFrame K f).length + (encQuery K q).length +
        (encAnswer K (oracle p rounds N root left back F input q x).1).length + 1 ≤
        C * (TerminalFrame.stackClock p rounds N root [] + 1) + 4 * (encNat (cap + 1)).length := by
  obtain ⟨C, hC⟩ := motion_register_bounds (m := m) (K := K) p rounds N F
  refine ⟨10 * C + 32, fun input left back inverse {root cap f q} hg hs x => ?_⟩
  let n := TerminalFrame.stackClock p rounds N root [] + 1
  let b := C * n
  have hn (k : Node K) (hk : Legal p rounds N F.dIn root k) : (encNode K k).length ≤ b :=
    (hC hg input left back k hk).1
  have hi := (hC hg input left back f.node hs.1.node).2
  have hf := hs.1.length_encFrame_le (encNode K) (encCandidate K) b b (hn _ hs.1.node) hi
  have hq := query_charge p rounds N root left back F input b b cap hs (hn _ hs.1.node) hi
  have hr := reply_charge p rounds N root left back F input inverse b cap hs hn x
  have hd : 32 ≤ 32 * n := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  change _ ≤ (10 * C + 32) * n + 4 * (encNat (cap + 1)).length
  rw [Nat.add_mul, Nat.mul_assoc]
  have hlen : (encFrame K f).length ≤ 22 + 4 * (encNat (cap + 1)).length + 2 * b + b := hf
  dsimp only [b] at hlen hq hr
  change _ ≤ 10 * (C * n) + 32 * n + 4 * (encNat (cap + 1)).length
  omega

/-- After replaying the enclosing product record, its forward traversal step uses the paired
source controller. The recorded incoming port is the expected return port of that controller. -/
theorem step_paired (M : PairedRowMotion m K) (o : ExactOrigin) (ts : List (Option (Fin K)))
    (i : Fin K) (x : ℕ)
    {f : TerminalFrame} {owner : Context m} (hf : o.stack[ts.length]? = some f)
    (ho : TerminalFrame.replay p rounds N root (o.stack.drop (ts.length + 1)) = some owner) :
    (graph p rounds N root M.left M.back F a).step (x, .source o (some i :: ts)) =
      let r := f.pairedSourceMotion p rounds N owner M true i x
      if r.1 then some (r.2, atSource o ts) else none := by
  change (enter p rounds N root M.left o ts.length (some i) x).map _ = _
  have hx : enter p rounds N root M.left o ts.length (some i) x =
      f.pairedSourceTarget p rounds N owner M true i x := by
    apply Option.ext
    intro y
    rw [f.pairedSourceTarget_forward]
    simp only [enter, focus, hf, ho, bind, Option.bind_some, Option.bind_eq_some_iff,
      ite_eq_iff, Option.some.injEq, reduceCtorEq, and_false, or_false]
    constructor
    · rintro ⟨⟨token, z⟩, h, rfl, rfl⟩
      exact h
    · intro h
      exact ⟨(some i, y), h, rfl, rfl⟩
  rw [hx, TerminalFrame.pairedSourceMotion]
  cases f.pairedSourceTarget p rounds N owner M true i x <;> rfl

/-- A predecessor query with a proposed incoming port uses the backward paired controller.
A different returned outgoing port leaves the cursor at the queried vertex. -/
theorem pre_paired (M : PairedRowMotion m K) (o : ExactOrigin) (ts : List (Option (Fin K)))
    (i : Fin K) (y : ℕ)
    {f : TerminalFrame} {owner : Context m} (hf : o.stack[ts.length]? = some f)
    (ho : TerminalFrame.replay p rounds N root (o.stack.drop (ts.length + 1)) = some owner) :
    (graph p rounds N root M.left M.back F a).pre (y, atSource o ts) (.entry (some i)) =
      let r := f.pairedSourceMotion p rounds N owner M false i y
      if r.1 then some (r.2, .source o (some i :: ts)) else none := by
  change (sourcePart (atSource o ts)).bind (fun (q, ls) =>
    (recover p rounds N root M.back q ls.length (some i) y).map
      (fun x => (x, Node.source q (some i :: ls)))) = _
  rw [sourcePart_atSource, Option.bind_some]
  have hx : recover p rounds N root M.back o ts.length (some i) y =
      f.pairedSourceTarget p rounds N owner M false i y := by
    apply Option.ext
    intro x
    rw [f.pairedSourceTarget_backward]
    simp [recover, focus, hf, ho]
  change (recover p rounds N root M.back o ts.length (some i) y).map _ = _
  rw [hx, TerminalFrame.pairedSourceMotion]
  cases f.pairedSourceTarget p rounds N owner M false i y <;> rfl

/-- A replayed product record supplies both directions of the matching-port controller.
The Boolean result is the success bit of the source-tour query, and the cursor is the
one returned by that query, including on rejection. -/
private theorem replayPaired_runsTo (M : PairedRowMotion m K) (o : ExactOrigin)
    (ts : List (Option (Fin K))) (incoming : Fin K) (forward : Bool) (x : ℕ)
    {u : PairedReplay m} {outgoing : Fin K}
    (hu : replayPaired p rounds N root o ts.length = some u)
    (hp : outgoingPort u.row = some outgoing) :
    let k := ProductVisit.matchingProc K false (!·)
    let src := if forward then outgoing else incoming
    let expected := if forward then incoming else outgoing
    let q : Query K := if forward then .step (.source o (some incoming :: ts))
      else .pre (atSource o ts) (.entry (some incoming))
    k.raw.RunsTo expected (u.record.pairedSourceOracle p rounds N u.parent M forward src)
      (k.start expected, none) x
      (let r := oracle p rounds N root M.left M.back F a q x
       (r.1.isSome, r.2)) := by
  obtain ⟨hf, hc, hr⟩ := replayPaired_spec p rounds N root hu
  have hrun := u.record.pairedSourceMotion_runsTo p rounds N u.parent M forward incoming x hr hp
  have step_eq := step_paired p rounds N root F a M o ts incoming x hf hc
  have pre_eq := pre_paired p rounds N root F a M o ts incoming x hf hc
  have he : ∀ (move : Option ℕ) (next : Node K),
      let r := move.elim (false, x) (true, ·)
      let s : Answer K × ℕ := (if r.1 then some (r.2, next) else none).elim
        (none, x) (fun (y, n) => (some (.inr n), y))
      (s.1.isSome, s.2) = r := by
    intro move next
    cases move <;> rfl
  let k := ProductVisit.matchingProc K false (!·)
  cases forward
  · have eq : oracle p rounds N root M.left M.back F a
        (.pre (atSource o ts) (.entry (some incoming))) x =
        (let r := u.record.pairedSourceMotion p rounds N u.parent M false incoming x
         (if r.1 then some (r.2, Node.source o (some incoming :: ts)) else none).elim
            (none, x) (fun (y, n) => (some (.inr n), y))) := by
      exact congrArg (fun r : Option (ℕ × Node K) =>
        r.elim (none, x) (fun (y, n) => ((some (.inr n) : Answer K), y))) pre_eq
    have hout := (congrArg (fun r : Answer K × ℕ => (r.1.isSome, r.2)) eq).trans
      (he (u.record.pairedSourceTarget p rounds N u.parent M false incoming x) _)
    exact (congrArg (fun result => k.raw.RunsTo outgoing
      (u.record.pairedSourceOracle p rounds N u.parent M false incoming)
      (k.raw.start outgoing, none) x result) hout).mpr hrun
  · have eq : oracle p rounds N root M.left M.back F a (.step (.source o (some incoming :: ts))) x =
        (let r := u.record.pairedSourceMotion p rounds N u.parent M true incoming x
         (if r.1 then some (r.2, atSource o ts) else none).elim
            (none, x) (fun (y, n) => (some (.inr n), y))) := by
      exact congrArg (fun r : Option (ℕ × Node K) =>
        r.elim (none, x) (fun (y, n) => ((some (.inr n) : Answer K), y))) step_eq
    have hout := (congrArg (fun r : Answer K × ℕ => (r.1.isSome, r.2)) eq).trans
      (he (u.record.pairedSourceTarget p rounds N u.parent M true incoming x) _)
    exact (congrArg (fun result => k.raw.RunsTo incoming
      (u.record.pairedSourceOracle p rounds N u.parent M true outgoing)
      (k.raw.start incoming, none) x result) hout).mpr hrun

private def wrapSearch : Tour.Sub TerminalTour.Candidate → Tour.Sub (Candidate K)
  | .ask i => .ask (.motion i)
  | _ => .exit

private theorem wrapSearch_go (xs : List TerminalTour.Candidate) :
    wrapSearch (K := K) (Tour.go xs) = Tour.go (xs.map Candidate.motion) := by
  cases xs <;> rfl

private theorem after_motion (i : TerminalTour.Candidate) (xs : List TerminalTour.Candidate) :
    Tour.after (.motion (K := K) i) (xs.map Candidate.motion) =
      (Tour.after i xs).map Candidate.motion := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    by_cases h : j = i <;> simp [Tour.after, h, ih]

private abbrev encSourceTokens (K : ℕ) : List (Option (Fin K)) ↪ List Bool :=
  encList (encOption (encFinite (Fin K)))

private abbrev encSourcePart (K : ℕ) : (ExactOrigin × List (Option (Fin K))) ↪ List Bool :=
  encPair encExactOrigin (encSourceTokens K)

private theorem sourcePart_inSpace (K : ℕ) :
    ComputableInSpace sourcePart (encNode K) (encOption (encSourcePart K))
      fun k => (encNode K k).length := by
  let es := encSourcePart K
  have hm := encNode_motion_field0?_inSpace K
  have horigin := encNode_source_field0?_inSpace K
  have htokens := encNode_source_field1?_inSpace K
  have hs := budget_optionSome
    (budget_prod (budget_optionGetD ⟨[], ⟨0, 0⟩⟩ horigin) (budget_optionGetD [] htokens))
  have hmo := budget_optionGetD (.complete []) hm
  have ho := budget_comp_linear TerminalTour.encNode_source_field0?_inSpace hmo
  have he := optionElim (encE := encOption es) none
    (budget_optionSome (budget_prod (budget_id (enc := encExactOrigin) (.refl _))
      (budget_const (encB := encSourceTokens K) [])))
  refine (budget_ite (budget_optionIsSome hm) (budget_comp_linear he ho) hs).of_enc_eq ?_
  intro k
  cases k with
  | motion k => cases k <;> rfl
  | source => rfl

/-- Preparing the child-ordinal read uses the existing replay budget. The subject
descriptor and owner come from the address, while the cursor is available to the reader
as shared state. -/
theorem budget_childOrdinalCheck {X : Type} {e : X ↪ List Bool} {B : X → ℕ}
    (p : EstimatorParams) (rounds N depth : ℕ) {root : X → Context m}
    {k : X → Node K}
    (hc : ComputableInSpace root e encContext B)
    (hk : ComputableInSpace k e (encNode K) B)
    (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (henv : ∀ a, (root a).ValidEnvironment) (hgroup : ∀ a, (root a).ValidGroup)
    (hkind : ∀ a, ∀ r ∈ (root a).row, r.task.kind.depth rounds ≤ depth) :
    ComputableInSpace (fun x => childOrdinalCheck p rounds N (root x) (k x)) e
      (encChildOrdinalCheck m) B := by
  let ef := encFocusedRecord m
  let out := encChildOrdinalCheck m
  let reject : Bool ⊕ (TerminalFrame × Context m) := .inl false
  let allow : Bool ⊕ (TerminalFrame × Context m) := .inl true
  let hno := budget_const (encB := out) (encIn := e) (Bs := B) reject
  let hyes := budget_const (encB := out) (encIn := e) (Bs := B) allow
  let hmotion := budget_comp_linear (encNode_motion_field0?_inSpace K) hk
  let hm := budget_optionGetD (.complete []) hmotion
  let hsource := budget_comp_linear TerminalTour.encNode_source_field0?_inSpace hm
  let fallback : ExactOrigin := ⟨[], ⟨0, 0⟩⟩
  let ho := budget_optionGetD fallback hsource
  let hs := encExactOrigin_stack_budget ho
  have hparent := TerminalFrame.replay_inSpace p rounds N depth hc hs
    hN hdepth henv hgroup hkind
  have hleaf := budget_ite (budget_optionIsSome hparent)
    (budget_sumInr (encB := encBool) (budget_prod (encExactOrigin_leaf_budget ho)
      (budget_optionGetD ⟨0, 0, none⟩ hparent))) hno
  have hmotionCheck := budget_ite (budget_optionIsSome hsource)
    (budget_ite (budget_isEmpty hs) hyes hleaf) hyes
  let hrecord := budget_comp_linear (encNode_source_field0?_inSpace K) hk
  let hnested := budget_optionGetD fallback hrecord
  let ht := budget_optionGetD [] (budget_comp_linear (encNode_source_field1?_inSpace K) hk)
  let hlen := budget_length ht
  let hframes := budget_length (encExactOrigin_stack_budget hnested)
  have hfocus := budget_focus p rounds N depth hc hnested (budget_natSub hlen (budget_const 1))
    hN hdepth henv hgroup hkind
  have hinner := budget_comp_linear (optionElim (encE := out) reject
    (budget_sumInr (encB := encBool) (budget_id (enc := ef) (.refl _)))) hfocus
  let hout := budget_sumInl (encC := ef) (budget_natEq hlen hframes)
  have hsourceCheck := budget_ite (budget_isEmpty ht) hno
    (budget_ite (budget_natLt hlen hframes) hinner hout)
  refine (budget_ite (budget_optionIsSome hmotion) hmotionCheck hsourceCheck).of_enc_eq ?_
  intro x
  cases k x with
  | motion node =>
    cases node with
    | source o =>
      let replay := TerminalFrame.replay p rounds N (root x) o.stack
      change out (if o.stack.isEmpty then allow else replay.elim reject fun c => .inr (o.leaf, c)) =
        out (if o.stack.isEmpty then allow else if replay.isSome
          then .inr (o.leaf, replay.getD ⟨0, 0, none⟩) else reject)
      split
      · rfl
      · cases replay <;> rfl
    | complete | arrived => rfl
  | source o ts =>
    cases ts with
    | nil => rfl
    | cons t ts =>
      simp only [childOrdinalCheck, encNode_motion_field0?.eq_2, Option.isSome_none,
        Bool.false_eq_true, ↓reduceIte, encNode_source_field1?.eq_2, encNode_source_field0?.eq_2,
        Option.getD_some, List.isEmpty_cons, List.length_cons, Nat.add_sub_cancel,
        decide_eq_true_eq, beq_eq_decide]
      rfl

/-- The producing descriptor of a completely recovered source. The enclosing records are
innermost first, so an enclosing descriptor takes precedence over the exact leaf. -/
def retainedAddress (k : Node K) : Option TerminalFrame :=
  (sourcePart k).elim none fun (o, ts) =>
    if ts.length = o.stack.length then some (o.stack.reverse.headD o.leaf) else none

private theorem retainedAddress_inSpace (K : ℕ) :
    ComputableInSpace retainedAddress (encNode K) (encOption encTerminalFrame)
      fun k => (encNode K k).length := by
  let et := encSourceTokens K
  let eo := encOption encTerminalFrame
  have ho := fst encExactOrigin et
  have hstack := encExactOrigin_stack_budget ho
  have ht := budget_length (snd encExactOrigin et)
  have he := budget_natEq ht (budget_length hstack)
  have hf := encExactOrigin_leaf_budget ho
  let rev := budget_listReverse hstack
  have ha := budget_ite (budget_isEmpty rev) hf (budget_headD ⟨0, 0⟩ rev)
  let ep := encPair encExactOrigin et
  have hpart : ComputableInSpace (fun x => if x.2.length = x.1.stack.length
      then some (x.1.stack.reverse.headD x.1.leaf) else none) ep eo
      (fun x => (ep x).length) := by
    refine (budget_ite he (budget_optionSome ha) (budget_const none)).of_enc_eq ?_
    rintro ⟨o, ts⟩
    by_cases h : ts.length = o.stack.length
    · simp only [h, decide_true, ↓reduceIte]
      cases o.stack.reverse <;> rfl
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      rfl
  refine (budget_comp_linear (optionElim none hpart) (sourcePart_inSpace K)).of_enc_eq ?_
  intro k
  unfold retainedAddress
  cases sourcePart k <;> rfl

section RetainedSource

open TerminalFrame

/-- Frame the final producing group before the source node whose ordinal is requested. -/
abbrev encRetainedSourceInput (K : ℕ) := encPair encKeptVisitInput (encNode K)

private theorem retainedNodeSpace (K : ℕ) :
    ComputableInSpace (fun x => retainedAddress x.2) (encRetainedSourceInput K)
      (encOption encTerminalFrame) (fun x => (encRetainedSourceInput K x).length) :=
  budget_comp_linear (retainedAddress_inSpace K) (snd encKeptVisitInput (encNode K))

private def retainedPair (x : KeptVisitInput × Node K) : KeptVisitInput × TerminalFrame :=
  (x.1, (retainedAddress x.2).getD ⟨0, 0⟩)

private theorem retainedPairSpace (K : ℕ) :
    ComputableInSpace retainedPair (encRetainedSourceInput K) TerminalFrame.encOrdinalInput
      (fun x => (encRetainedSourceInput K x).length) := by
  let ep := encPair encKeptVisitInput (encNode K)
  have hl := fst encKeptVisitInput (encNode K)
  have hr : ComputableInSpace (fun x => (retainedAddress x.2).getD ⟨0, 0⟩) ep
      encTerminalFrame (fun x => (ep x).length) :=
    budget_optionGetD (⟨0, 0⟩ : TerminalFrame) (retainedNodeSpace K)
  have hp := budget_prod hl hr
  exact hp

private theorem retainedGuardSpace (K : ℕ) :
    ComputableInSpace (fun x => (retainedAddress x.2).isSome)
      (encRetainedSourceInput K) encBool (fun x => (encRetainedSourceInput K x).length) :=
  budget_optionIsSome (retainedNodeSpace K)

/-- Classify a fully recovered source by the ordinal of its outermost descriptor in the
final retained row. Incomplete source nodes reject without starting the ordinal scan. -/
def retainedSourceProc (m walk K N : ℕ) :
    Proc (encRetainedSourceInput K) (encOption encOrdinalRequest) (encOption encNat)
      (encOption encNat) :=
  Proc.guard ((TerminalFrame.ordinalProc m walk K N).comap
    (encP' := encRetainedSourceInput K) retainedPair (retainedPairSpace K)) none
    (retainedGuardSpace K)

/-- A fully recovered source is classified by the very address that the forward kept-list
lookup returns. Its index scan consults only the indicated group's retention tests and
restores the cursor. -/
theorem run_retainedSourceProc {S : Type} (m walk K N : ℕ) (q : KeptVisitInput)
    (k : Node K) (s : S) (keep : ℕ → ℕ → Bool)
    (read : OrdinalRequest → Option ℕ → S → Bool × S)
    (hn : ∀ r, (read r none s).2 = s)
    (hkeep : ∀ r i, i < descriptorCandidateCount m walk K N (groups q.budget)
      (q.producingGroup - r.lag) →
      read r (some i) s = (keep (q.producingGroup - r.lag) i, s)) :
    ((retainedSourceProc m walk K N).script (q, k)).run
        (ordinalRetentionReply m walk K N q read) s =
      ((retainedAddress k).bind fun f =>
        if f.groupLag ≤ q.producingGroup ∧ q.producingGroup < groups q.budget then
          TerminalFrame.keptOrdinal m walk K N q.budget keep q.producingGroup f
        else none, s) := by
  rw [retainedSourceProc, Proc.run_guard]
  change (if (retainedAddress k).isSome then _ else _) = _
  cases hf : retainedAddress k with
  | none => rfl
  | some f =>
    simp only [Option.isSome_some, ↓reduceIte, Proc.script_comap, Option.bind_some,
      retainedPair, hf, Option.getD_some]
    exact TerminalFrame.run_ordinalProc_with_retention m walk K N q f s keep read hn hkeep

/-- Every suspended source classification queries a valid raw candidate within its
replayed producing group's slack, without saving the source node in the local frame. -/
theorem retainedSourceProc_saves (m walk K N : ℕ) :
    ∃ C : ℕ, ∀ {q : KeptVisitInput} {k : Node K} {z : (retainedSourceProc m walk K N).Z}
      {r : Option OrdinalRequest}, (retainedSourceProc m walk K N).Saves (q, k) z r →
      ∃ f, retainedAddress k = some f ∧ ∃ lag ≤ f.groupLag,
        (r = none ∨ ∃ c, r = some ⟨lag, c⟩ ∧
          ((⟨lag, c⟩ : OrdinalRequest).replay q).validCandidate m walk K N = true) ∧
        ((retainedSourceProc m walk K N).enc z).length + (encOption encOrdinalRequest r).length +
          1 ≤ C * dyadicSlack (groups q.budget) (q.producingGroup - lag) := by
  obtain ⟨C, hC⟩ := TerminalFrame.ordinalProc_saves m walk K N
  refine ⟨C, fun {q k z r} hs => ?_⟩
  change (if (retainedAddress k).isSome then (TerminalFrame.ordinalProc m walk K N).Saves
    (q, (retainedAddress k).getD ⟨0, 0⟩) z r else False) at hs
  cases h : retainedAddress k with
  | none => simp [h] at hs
  | some f =>
    simp only [h, Option.isSome_some, ↓reduceIte, Option.getD_some] at hs
    exact ⟨f, rfl, hC hs⟩

private def childOrdinalInput (site : Bool ⊕ (TerminalFrame × Context m)) :
    Option (KeptVisitInput × TerminalFrame) :=
  site.elim (fun _ => none) fun (f, owner) => owner.query.map (·, f)

private theorem childOrdinalInput_inSpace (m : ℕ) :
    ComputableInSpace childOrdinalInput (encChildOrdinalCheck m) (encOption encOrdinalInput)
      fun x => (encChildOrdinalCheck m x).length := by
  have hq := budget_query (snd encTerminalFrame (encContext (m := m)))
  have harg := budget_prod (budget_optionGetD ⟨0, 0, 0⟩ hq)
    (fst encTerminalFrame (encContext (m := m)))
  have hsite := budget_ite (budget_optionIsSome hq) (budget_optionSome harg) (budget_const none)
  refine (sumElim (budget_const (encIn := encBool) none) hsite).of_enc_eq ?_
  rintro (b | ⟨f, c⟩)
  · rfl
  · change (encOption encOrdinalInput) (c.query.map (·, f)) =
      (encOption encOrdinalInput) (if c.query.isSome then some (c.query.getD ⟨0, 0, 0⟩, f)
        else none)
    cases c.query <;> rfl

private def childOrdinalAnswer
    (args : (Bool ⊕ (TerminalFrame × Context m)) × Option ℕ) : Bool :=
  args.1.elim id fun (_, c) => c.query.any fun q => args.2 == some q.ordinal

private theorem childOrdinalAnswer_inSpace (m : ℕ) :
    let e := encPair (encChildOrdinalCheck m) (encOption encNat)
    ComputableInSpace childOrdinalAnswer e encBool fun x => (e x).length := by
  intro e
  let ef := encFocusedRecord m
  let eo := encOption encNat
  have hq := budget_query (fst ef eo).snd'
  have he := budget_optionSome (encKeptVisitInput_ordinal_budget (budget_optionGetD ⟨0, 0, 0⟩ hq))
  have hc := budget_ite (budget_optionIsSome hq) (budget_decideEq (snd ef eo) he)
    (budget_const false)
  refine (sumElimFst (fst encBool eo) hc).of_enc_eq ?_
  rintro ⟨b | ⟨f, c⟩, r⟩
  · rfl
  · change encBool (c.query.any fun q => r == some q.ordinal) =
      encBool (if c.query.isSome then decide (r = some (c.query.getD ⟨0, 0, 0⟩).ordinal)
        else false)
    cases c.query <;> simp [beq_eq_decide]

/-- At a replayed child address, scan for the descriptor's retained ordinal and compare
it with the requested port. A site containing a decision returns it without a read. -/
def childOrdinalProc (m walk K N : ℕ) :
    Proc (encChildOrdinalCheck m) (encOption encOrdinalRequest) (encOption encNat) encBool :=
  let input := childOrdinalInput_inSpace m
  let scan := (TerminalFrame.ordinalProc m walk K N).comap
    (encP' := encChildOrdinalCheck m)
    (fun site => (childOrdinalInput site).getD (⟨0, 0, 0⟩, ⟨0, 0⟩)) (budget_optionGetD _ input)
  let checked := scan.guard none (budget_optionIsSome input)
  checked.map childOrdinalAnswer (childOrdinalAnswer_inSpace m)

/-- A site that needs no ordinal read returns its decision and leaves the cursor alone. -/
theorem run_childOrdinalProc_decision {S : Type} (m walk K N : ℕ) (b : Bool)
    (read : Option OrdinalRequest → S → Option ℕ × S) (s : S) :
    ((childOrdinalProc m walk K N).script (.inl b)).run read s = (b, s) := by
  rw [childOrdinalProc, Proc.script_map, Script.run_bind, Proc.run_guard]
  rfl

/-- At a reconstructed row, the child check agrees with the retained ordinal and
restores the state when each supplying retention query does. -/
theorem run_childOrdinalProc {S : Type} (m walk K N : ℕ) (owner : Context m)
    (q : KeptVisitInput) (f : TerminalFrame) (hq : owner.query = some q)
    (s : S) (keep : ℕ → ℕ → Bool) (read : OrdinalRequest → Option ℕ → S → Bool × S)
    (hn : ∀ r, (read r none s).2 = s)
    (hkeep : ∀ r i, i < descriptorCandidateCount m walk K N (groups q.budget)
      (q.producingGroup - r.lag) →
      read r (some i) s = (keep (q.producingGroup - r.lag) i, s)) :
    ((childOrdinalProc m walk K N).script (.inr (f, owner))).run
        (ordinalRetentionReply m walk K N q read) s =
      ((if f.groupLag ≤ q.producingGroup ∧ q.producingGroup < groups q.budget then
          keptOrdinal m walk K N q.budget keep q.producingGroup f else none) == some q.ordinal,
        s) := by
  rw [childOrdinalProc, Proc.script_map, Script.run_bind, Proc.run_guard]
  simp only [childOrdinalInput, Sum.elim_inr, hq, Option.map_some, Option.isSome_some,
    ↓reduceIte, Proc.script_comap, Option.getD_some]
  rw [TerminalFrame.run_ordinalProc_with_retention m walk K N q f s keep read hn hkeep]
  simp only [Script.run_ret, childOrdinalAnswer, Sum.elim_inr, hq, Option.any_some]

/-- Suspended child ordinal reads carry only the scan frame and compact group request.
The request addresses a valid raw candidate within its producing group's slack. -/
theorem childOrdinalProc_saves (m walk K N : ℕ) :
    ∃ C : ℕ, ∀ {site : Bool ⊕ (TerminalFrame × Context m)}
      {z : (childOrdinalProc m walk K N).Z} {r : Option OrdinalRequest},
      (childOrdinalProc m walk K N).Saves site z r →
      ∃ (f : TerminalFrame) (owner : Context m) (q : KeptVisitInput),
        site = .inr (f, owner) ∧ owner.query = some q ∧ ∃ lag ≤ f.groupLag,
          (r = none ∨ ∃ c, r = some ⟨lag, c⟩ ∧
            ((⟨lag, c⟩ : OrdinalRequest).replay q).validCandidate m walk K N = true) ∧
          ((childOrdinalProc m walk K N).enc z).length + (encOption encOrdinalRequest r).length +
            1 ≤ C * dyadicSlack (groups q.budget) (q.producingGroup - lag) := by
  obtain ⟨C, hC⟩ := TerminalFrame.ordinalProc_saves m walk K N
  refine ⟨C, fun {site z r} hs => ?_⟩
  change (if (childOrdinalInput site).isSome then (TerminalFrame.ordinalProc m walk K N).Saves
    ((childOrdinalInput site).getD (⟨0, 0, 0⟩, ⟨0, 0⟩)) z r else False) at hs
  cases site with
  | inl b => cases hs
  | inr input =>
    obtain ⟨f, owner⟩ := input
    cases hq : owner.query with
    | none => simp [childOrdinalInput, hq] at hs
    | some q =>
      simp only [childOrdinalInput, Sum.elim_inr, hq, Option.map_some, Option.isSome_some,
        ↓reduceIte, Option.getD_some] at hs
      exact ⟨f, owner, q, rfl, hq, hC hs⟩

end RetainedSource

/-- A product source query's replay address and proposed incoming port. -/
structure PairedAddress (K : ℕ) where
  /-- The exact origin of the enclosing records. -/
  origin : ExactOrigin
  /-- The number of records already recovered before this entry. -/
  offset : ℕ
  /-- Whether the request goes toward the exact leaf. -/
  forward : Bool
  /-- The expected or proposed incoming port. -/
  incoming : Fin K

/-- Frame the origin, binary offset and direction bit before the finite port. -/
enc_structure encPairedAddress : PairedAddress K where
  origin : encExactOrigin, offset : encNat, forward : encBool, incoming : (encFinite (Fin K))

/-- Decode only source transitions with a product port. -/
def pairedAddress : Query K → Option (PairedAddress K)
  | .step k => do
    let (o, ts) ← sourcePart k
    let i ← ts.headD none
    some ⟨o, ts.tail.length, true, i⟩
  | .pre k (.entry (some i)) => do
    let (o, ts) ← sourcePart k
    some ⟨o, ts.length, false, i⟩
  | _ => none

/-- Decode the replay address in space linear in the compact source query. -/
theorem pairedAddress_inSpace (K : ℕ) :
    ComputableInSpace pairedAddress (encQuery K) (encOption (encPairedAddress (K := K)))
      fun q => (encQuery K q).length := by
  let ef := encFinite (Fin K)
  let eo := encPairedAddress (K := K)
  let ea := encPair encExactOrigin (encPair encNat encBool)
  let hf := encQuery_step_field0?_inSpace K
  have hd := budget_optionIsSome hf
  have hn := budget_optionGetD (.motion (.complete []))
    (budget_ite hd hf (encQuery_pre_field0?_inSpace K))
  have hs := budget_comp_linear (sourcePart_inSpace K) hn
  have hp := budget_optionGetD (⟨[], ⟨0, 0⟩⟩, []) hs
  have hcandidate := budget_optionGetD (.motion .source) (encQuery_pre_field1?_inSpace K)
  have he := budget_optionGetD none
    (budget_comp_linear (encCandidate_entry_field0?_inSpace K) hcandidate)
  have hi := budget_ite hd (budget_headD none hp.snd') he
  have hl := budget_length (budget_ite hd (budget_tail hp.snd') hp.snd')
  let ho := fst ea ef
  let data := (encPairedAddress_mk_budget ho.fst' ho.snd'.fst' ho.snd'.snd' (snd ea ef))
  have hbuild : ComputableInSpace (fun x : _ × Fin K => some
      (⟨x.1.1, x.1.2.1, x.1.2.2, x.2⟩ : PairedAddress K))
      (encPair ea ef) (encOption eo) fun x => (encPair ea ef x).length :=
    (budget_optionSome data).weaken ⟨4, fun _ => by omega⟩
  refine (budget_ite (budget_optionIsSome hs)
    (budget_comp_linear (optionElimSnd (budget_const none) hbuild)
      (budget_prod (budget_prod hp.fst' (budget_prod hl hd)) hi))
    (budget_const none)).of_enc_eq ?_
  intro q
  cases q with
  | nop => rfl
  | step k =>
    cases k with
    | source o ts => cases ts with
      | nil => rfl
      | cons i ts => cases i <;> rfl
    | motion k => cases k <;> rfl
  | pre k c =>
    cases c with
    | motion => cases k with
      | motion k => cases k <;> rfl
      | source => rfl
    | entry i =>
      cases i <;> cases k with
      | motion k => cases k <;> rfl
      | source => rfl

/-- The optional prepared query frames the product address before the replayed row. -/
abbrev encPreparedPaired (m K : ℕ) :=
  encOption (encPair (encPairedAddress (K := K)) (encPairedReplay (m := m)))

/-- Decode a product address and reconstruct its lower row with the source tour replay.
A missing record or an out-of-range outgoing port yields no lower call. -/
noncomputable def pairedRequest (p : EstimatorParams) (rounds N : ℕ) (root : Context m)
    (q : Query K) : Option (PairedAddress K × PairedReplay m) := do
  let address ← pairedAddress q
  let replay ← replayPaired p rounds N root address.origin address.offset
  if replay.row.port < K then some (address, replay) else none

/-- Decoding and reconstructing the lower row fits in the caller's register budget. -/
theorem budget_pairedRequest {X : Type} {e : X ↪ List Bool} {B : X → ℕ}
    (p : EstimatorParams) (rounds N depth : ℕ) {root : X → Context m}
    {q : X → Query K} (hc : ComputableInSpace root e encContext B)
    (hq : ComputableInSpace q e (encQuery K) B)
    (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (henv : ∀ a, (root a).ValidEnvironment) (hgroup : ∀ a, (root a).ValidGroup)
    (hkind : ∀ a, ∀ r ∈ (root a).row, r.task.kind.depth rounds ≤ depth) :
    ComputableInSpace (fun x => pairedRequest p rounds N (root x) (q x)) e
      (encPreparedPaired m K) B := by
  by_cases hK : 0 < K
  · let ea := encPairedAddress (K := K)
    let er := encPairedReplay (m := m)
    let out := encOption (encPair ea er)
    let initial : PairedAddress K := ⟨⟨[], ⟨0, 0⟩⟩, 0, false, ⟨0, hK⟩⟩
    have had := budget_comp_linear (pairedAddress_inSpace K) hq
    have ha := budget_optionGetD initial had
    have hr := budget_replayPaired p rounds N depth hc (encPairedAddress_origin_budget ha)
      (encPairedAddress_offset_budget ha) hN hdepth henv hgroup hkind
    let pair := budget_prod (fst ea er) (snd ea er)
    have hfinish := budget_iteProp
      (budget_natLt (encRowCallData_port_budget (encPairedReplay_row_budget pair.snd'))
        (budget_const K)) (budget_optionSome pair) (budget_const (encB := out) none)
    have hguard := optionElimSnd (budget_const (encB := out) none) hfinish
    refine (budget_ite (budget_optionIsSome had)
      (budget_comp_linear hguard (budget_prod ha hr)) (budget_const none)).of_enc_eq ?_
    intro x
    cases h : pairedAddress (q x) with
    | none => simp [out, pairedRequest, h]
    | some a =>
      cases hr : replayPaired p rounds N (root x) a.origin a.offset with
      | none => simp [out, pairedRequest, h, hr]
      | some r => simp [out, ea, er, pairedRequest, h, hr]
  · have hnone (a : PairedAddress K) : False := by have := a.incoming.isLt; omega
    let out := encOption (encPair (encPairedAddress (K := K)) (encPairedReplay (m := m)))
    refine (budget_const (encIn := e) (encB := out) (Bs := B) none).of_enc_eq ?_
    intro x
    unfold pairedRequest
    cases pairedAddress (q x) with
    | none => rfl
    | some a => exact (hnone a).elim

private theorem pairedRequest_spec {q : Query K}
    {address : PairedAddress K} {u : PairedReplay m}
    (h : pairedRequest p rounds N root q = some (address, u)) :
    pairedAddress q = some address ∧
      replayPaired p rounds N root address.origin address.offset = some u ∧ u.row.port < K := by
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
  by_cases hp : r.row.port < K
  · simp only [hp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨ha, hr, hp⟩
  · simp [hp] at h

/-- An accepted product query leaves clock for the producing group's slack and the
enclosing records already replayed. -/
theorem pairedRequest_clock {q : Query K} {address : PairedAddress K} {u : PairedReplay m}
    (h : pairedRequest p rounds N root q = some (address, u)) :
    ∃ r, u.parent.row = some r ∧
      u.row.clock + (address.origin.stack.drop (address.offset + 1)).length +
        u.record.slack r.query ≤ TerminalFrame.stackClock p rounds N root [] :=
  replayPaired_clock p rounds N root (pairedRequest_spec p rounds N root h).2.1

private theorem pairedAddress_query (o : ExactOrigin) (ts : List (Option (Fin K)))
    (incoming : Fin K) (forward : Bool) :
    pairedAddress (if forward then .step (.source o (some incoming :: ts))
      else .pre (atSource o ts) (.entry (some incoming))) =
      some ⟨o, ts.length, forward, incoming⟩ := by
  cases forward
  · change (sourcePart (atSource o ts)).bind _ = _
    rw [sourcePart_atSource]
    rfl
  · rfl

/-- If a source query names a product port but cannot reconstruct a valid lower call,
the source oracle rejects it at the original cursor. -/
theorem pairedRequest_reject (M : PairedRowMotion m K) (o : ExactOrigin)
    (ts : List (Option (Fin K))) (incoming : Fin K) (forward : Bool) (x : ℕ)
    (h : pairedRequest p rounds N root (if forward then .step (.source o (some incoming :: ts))
      else .pre (atSource o ts) (.entry (some incoming))) = none) :
    oracle p rounds N root M.left M.back F a
      (if forward then .step (.source o (some incoming :: ts))
       else .pre (atSource o ts) (.entry (some incoming))) x = (none, x) := by
  simp only [pairedRequest, pairedAddress_query, bind, Option.bind_some] at h
  cases hf : focus p rounds N root o ts.length with
  | none =>
    cases forward
    · simp [oracle, transitionReply, transition, graph, pre, sourcePart_atSource, recover, hf]
    · simp [oracle, transitionReply, transition, graph, step, enter, hf]
  | some registers =>
    obtain ⟨f, parent⟩ := registers
    obtain ⟨g, hg, hparent⟩ := Option.bind_eq_some_iff.mp hf
    obtain ⟨c, hc, he⟩ := Option.bind_eq_some_iff.mp hparent
    cases he
    have target : f.pairedSourceTarget p rounds N parent M forward incoming x = none := by
      cases hr : f.sourceFirstRead p rounds N parent with
      | none => simp [TerminalFrame.pairedSourceTarget, hr]
      | some r =>
        have hp : ¬r.port < K := by
          intro hport
          simp [replayPaired, hf, hr, hport] at h
        simp [TerminalFrame.pairedSourceTarget, hr, outgoingPort, hp]
    cases forward
    · simp [oracle, transitionReply, transition,
        pre_paired p rounds N root F a M o ts incoming x hg hc,
        TerminalFrame.pairedSourceMotion, target]
    · simp [oracle, transitionReply, transition,
        step_paired p rounds N root F a M o ts incoming x hg hc,
        TerminalFrame.pairedSourceMotion, target]

/-- Frame the replayed row, direction, finite port and binary live cursor of a lower move. -/
abbrev encLowerMove (m K : ℕ) := encPair (encRowCallData (m := m))
  (encPair encBool (encPair (encFinite (Fin K)) encNat))

/-- The optional inverse port and new binary cursor of a successful lower move. -/
abbrev encLowerResult (K : ℕ) := encOption (encPair (encFinite (Fin K)) encNat)

/-- Run a product controller callback on its replayed lower row. The midpoint and source
tests read the live cursor. The undo request uses the returned token on the same row. -/
noncomputable def pairedReply (M : PairedRowMotion m K)
    (prepared : Option (PairedAddress K × PairedReplay m))
    (q : ProductVisit.Request K) (x : ℕ) : ProductVisit.Answer K Bool × ℕ :=
  (prepared.bind fun (address, u) => (outgoingPort u.row).map fun outgoing =>
    let dir := address.forward
    let src := if dir then outgoing else address.incoming
    ProductVisit.oracle (u.record.pairedSourceGuard p rounds N u.parent dir)
      (M.move u.row dir src) (u.record.pairedSourceGuard p rounds N u.parent (!dir))
      (fun z => (true, z)) (fun i z => ((M.move u.row (!dir) i z).map Prod.snd).getD z)
      q x).getD (.inr (.inl false), x)

private theorem budget_outgoingPort {X : Type} {e : X ↪ List Bool} {B : X → ℕ}
    {row : X → RowCallData m} (hr : ComputableInSpace row e encRowCallData B)
    (hK : 0 < K) :
    ComputableInSpace (fun x => outgoingPort (K := K) (row x)) e
      (encOption (encFinite (Fin K))) B := by
  let ei := encFinite (Fin K)
  have hp := encRowCallData_port_budget hr
  have hi := budget_finite (encC := ei) id (budget_finMod hK hp)
  refine (budget_iteProp (budget_natLt hp (budget_const K))
    (budget_optionSome hi) (budget_const none)).of_enc_eq ?_
  intro x
  by_cases h : (row x).port < K
  · have eq : (⟨(row x).port % K, Nat.mod_lt _ hK⟩ : Fin K) = ⟨(row x).port, h⟩ :=
      Fin.ext (Nat.mod_eq_of_lt h)
    simp [outgoingPort, h, eq, ei]
  · simp [outgoingPort, h]

/-- Product parameters reconstructed from the parent request. The stored row is used in
both directions, with the original start port and the expected return port kept distinct. -/
structure PairedParameters (m K : ℕ) where
  /-- The reconstructed record, parent and lower row. -/
  replay : PairedReplay m
  /-- The direction in which the first lower call traverses its row. -/
  forward : Bool
  /-- The lower call's first port. -/
  start : Fin K
  /-- The port the first call must return. -/
  expected : Fin K

/-- Frame the replay and direction, then the finite start and expected ports. -/
enc_structure encPairedParameters : PairedParameters m K where
  replay : (encPairedReplay (m := m)), forward : encBool, start : (encFinite (Fin K)),
  expected : (encFinite (Fin K))

/-- The matching controller and its children use the same source-query replay. -/
noncomputable def pairedParameters
    (ready : Option (PairedAddress K × PairedReplay m)) : Option (PairedParameters m K) := do
  let (address, replay) ← ready
  let outgoing ← outgoingPort replay.row
  let start := if address.forward then outgoing else address.incoming
  let expected := if address.forward then address.incoming else outgoing
  some ⟨replay, address.forward, start, expected⟩

/-- Recomputing the matching parameters stores only the bounded registers of the parent. -/
theorem budget_pairedParameters {X : Type} {e : X ↪ List Bool} {B : X → ℕ}
    {ready : X → Option (PairedAddress K × PairedReplay m)}
    (hr : ComputableInSpace ready e (encPreparedPaired m K) B) :
    ComputableInSpace (fun x => pairedParameters (ready x)) e
      (encOption (encPairedParameters (m := m) (K := K))) B := by
  let out := encOption (encPairedParameters (m := m) (K := K))
  by_cases hK : 0 < K
  · let i : Fin K := ⟨0, hK⟩
    let address : PairedAddress K := ⟨⟨[], ⟨0, 0⟩⟩, 0, false, i⟩
    let replay : PairedReplay m := ⟨⟨0, 0⟩, ⟨0, 0, none⟩, emptyRowCall m⟩
    have h := budget_optionGetD (address, replay) hr
    have port := budget_outgoingPort (encPairedReplay_row_budget h.snd') hK
    have incoming := encPairedAddress_incoming_budget h.fst'
    have dir := encPairedAddress_forward_budget h.fst'
    have outgoing := budget_optionGetD i port
    have finish := encPairedParameters_mk_budget h.snd' dir (budget_ite dir outgoing incoming)
      (budget_ite dir incoming outgoing)
    refine (budget_ite (budget_boolAnd (budget_optionIsSome hr) (budget_optionIsSome port))
      (budget_optionSome finish) (budget_const (encB := out) none)).of_enc_eq ?_
    intro x
    cases ready x with
    | none => rfl
    | some regs =>
      obtain ⟨addr, data⟩ := regs
      cases hport : outgoingPort (K := K) data.row with
      | none => simp [pairedParameters, hport]
      | some o => simp [pairedParameters, hport]
  · refine (budget_const (encIn := e) (encB := out) (Bs := B) none).of_enc_eq ?_
    intro x
    cases ready x with
    | none => rfl
    | some regs => exact (hK (Nat.zero_lt_of_lt regs.1.incoming.isLt)).elim

/-- A lower paired move reconstructs its input independently of the shared cursor. -/
structure PairedChild (m K : ℕ) where
  /-- The reconstructed lower row. -/
  row : RowCallData m
  /-- Whether the child follows its outgoing or incoming edge. -/
  forward : Bool
  /-- The port of the child edge. -/
  port : Fin K
  /-- The field modulus inherited from the producing row. -/
  modulus : ℕ
  /-- The exponent roof inherited from the producing row. -/
  roof : ℕ

/-- Frame the lower row, direction, finite port and binary modulus before the binary roof. -/
enc_structure encPairedChild : PairedChild m K where
  row : (encRowCallData (m := m)), forward : encBool, port : (encFinite (Fin K)),
  modulus : encNat, roof : encNat

/-- Local guard requests have no child. The inverse uses the port returned by the first
move and reuses the same row, including its environment. -/
def pairedChild (params : Option (PairedParameters m K))
    (q : ProductVisit.Request K) : Option (PairedChild m K) :=
  params.bind fun input =>
    let parent := input.replay.parent
    match q with
    | .left => some ⟨input.replay.row, input.forward, input.start, parent.modulus, parent.roof⟩
    | .undo token => some ⟨input.replay.row, !input.forward, token, parent.modulus, parent.roof⟩
    | _ => none

/-- The child request is decoded from the suspended query and a finite callback tag. -/
theorem budget_pairedChild {X : Type} {e : X ↪ List Bool} {B : X → ℕ}
    {params : X → Option (PairedParameters m K)} {q : X → ProductVisit.Request K}
    (hp : ComputableInSpace params e (encOption (encPairedParameters (m := m) (K := K))) B)
    (hq : ComputableInSpace q e (encFinite (ProductVisit.Request K)) B) :
    ComputableInSpace (fun x => pairedChild (params x) (q x)) e
      (encOption (encPairedChild (m := m) (K := K))) B := by
  let ep := encPairedParameters (m := m) (K := K)
  let out := encOption (encPairedChild (m := m) (K := K))
  have base := budget_id (enc := ep) (.refl _)
  have replay := encPairedParameters_replay_budget base
  have row := encPairedReplay_row_budget replay
  have parent := encPairedReplay_parent_budget replay
  have modulus := encContext_modulus_budget parent
  have roof := encContext_roof_budget parent
  have dir := encPairedParameters_forward_budget base
  have move := encPairedChild_mk_budget row dir
    (encPairedParameters_start_budget base) modulus roof
  have undo (token : Fin K) :=
    encPairedChild_mk_budget row (budget_boolNot dir) (budget_const token) modulus roof
  apply finite_cases (branch := fun tag x => pairedChild (params x) tag) hq
  intro tag
  cases tag with
  | source | midpoint | right =>
    exact (budget_const (encB := out) none).of_enc_eq fun x => by
      cases params x <;> rfl
  | left =>
    exact (budget_comp_linear (optionElim none (budget_optionSome move)) hp).of_enc_eq
      fun x => by cases params x <;> rfl
  | undo token =>
    exact (budget_comp_linear (optionElim none (budget_optionSome (undo token))) hp).of_enc_eq
      fun x => by cases params x <;> rfl

/-- Enter the decoded row at its last producing group. The chosen motion port is
kept separately, since the incoming port of an inverse can differ from the row ordinal. -/
def PairedChild.context (child : PairedChild m K) : Context m :=
  ⟨child.modulus, child.roof, some (Row.ofCall child.row)⟩

/-- The child context retains the decoded binary clock as its unary row clock. -/
theorem PairedChild.context_clock (child : PairedChild m K) :
    TerminalFrame.stackClock p rounds N child.context [] = child.row.clock := by
  simp only [TerminalFrame.stackClock, TerminalFrame.stackQuery, TerminalFrame.replay,
    List.foldr_nil, Option.bind_some, Context.query, PairedChild.context, Row.ofCall,
    Option.map_some, Option.getD_some]

/-- Rebuild the lower evaluation context after charging the conversion of its clock
to unary. Both directions start in the last producing group of the same row. -/
theorem PairedChild.budget_context {X : Type} {e : X ↪ List Bool} {B : X → ℕ}
    {child : X → PairedChild m K} (hc : ComputableInSpace child e encPairedChild B)
    (hclock : (fun x => (child x).row.clock) ≼ B) :
    ComputableInSpace (fun x => (child x).context) e encContext B := by
  let shell (x : X) : Context m := ⟨(child x).modulus, (child x).roof, none⟩
  have hs : ComputableInSpace shell e encContext B :=
    encContext_mk_budget (encPairedChild_modulus_budget hc)
      (encPairedChild_roof_budget hc) (budget_const none)
  have hr : ComputableInSpace (fun x => some (child x).row) e (encOption encRowCallData) B :=
    budget_optionSome (encPairedChild_row_budget hc)
  refine (budget_spawn hs hr hclock).of_enc_eq ?_
  intro x
  rfl

private theorem pairedChild_spec {ready : Option (PairedAddress K × PairedReplay m)}
    {tag : ProductVisit.Request K} {child : PairedChild m K}
    (h : pairedChild (pairedParameters ready) tag = some child) :
    ∃ address replay, ready = some (address, replay) ∧ child.row = replay.row ∧
      child.modulus = replay.parent.modulus ∧ child.roof = replay.parent.roof := by
  cases ready with
  | none => cases h
  | some regs =>
    obtain ⟨addr, replay⟩ := regs
    refine ⟨addr, replay, rfl, ?_⟩
    cases hport : outgoingPort (K := K) replay.row <;> cases tag <;>
      simp only [hport, pairedParameters, pairedChild, bind, Option.bind_some, Option.bind_none,
        Option.some.injEq, reduceCtorEq] at h <;> cases h <;> exact ⟨rfl, rfl, rfl⟩

private theorem pairedChild_clock_lt {q : Query K}
    {tag : ProductVisit.Request K} {child : PairedChild m K}
    (h : pairedChild (pairedParameters (pairedRequest p rounds N root q)) tag = some child) :
    child.row.clock < TerminalFrame.stackClock p rounds N root [] := by
  obtain ⟨addr, replay, hreq, hrow, _, _⟩ := pairedChild_spec h
  obtain ⟨r, _, hclock⟩ := pairedRequest_clock p rounds N root hreq
  have hslack : 0 < replay.record.slack r.query := dyadicSlack_pos _ _
  rw [hrow]
  omega

private theorem stackClock_nil_le_length (c : Context m) :
    TerminalFrame.stackClock p rounds N c [] ≤ (encContext c).length := by
  cases h : c.row with
  | none =>
    simp [TerminalFrame.stackClock, TerminalFrame.stackQuery, TerminalFrame.replay,
      Context.query, h]
  | some r =>
    simp only [TerminalFrame.stackClock, TerminalFrame.stackQuery, TerminalFrame.replay,
      List.foldr_nil, Option.bind_some, Context.query, h, Option.map_some, Option.getD_some,
      encContext_apply, encContextFields, encOption_some, List.length_cons, encRow_apply,
      encRowFields, encKeptVisitInput_apply, encKeptVisitInputFields, length_encPair,
      encUnary_apply, List.length_replicate]
    omega

/-- The child row's native entry fits the root's register budget. Its binary clock
is converted to unary only after replay bounds it by the encoded root clock. -/
theorem budget_pairedChildContext {X : Type} {e : X ↪ List Bool} {B : X → ℕ}
    (p : EstimatorParams) (rounds N depth : ℕ) {c : X → Context m}
    {q : X → Query K} {tag : X → ProductVisit.Request K}
    (hc : ComputableInSpace c e encContext B) (hq : ComputableInSpace q e (encQuery K) B)
    (ht : ComputableInSpace tag e (encFinite (ProductVisit.Request K)) B)
    (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (henv : ∀ a, (c a).ValidEnvironment) (hgroup : ∀ a, (c a).ValidGroup)
    (hkind : ∀ a, ∀ r ∈ (c a).row, r.task.kind.depth rounds ≤ depth) :
    ComputableInSpace (fun x =>
      (pairedChild (pairedParameters (pairedRequest p rounds N (c x) (q x))) (tag x)).map
        PairedChild.context) e (encOption encContext) B := by
  let child (x : X) := pairedChild (pairedParameters (pairedRequest p rounds N (c x) (q x))) (tag x)
  by_cases hK : 0 < K
  · have hb : ComputableInSpace child e (encOption encPairedChild) B :=
      budget_pairedChild (budget_pairedParameters
        (budget_pairedRequest p rounds N depth hc hq hN hdepth henv hgroup hkind)) ht
    let base : PairedChild m K := ⟨emptyRowCall m, false, ⟨0, hK⟩, 0, 0⟩
    have le_root (x : X) : ((child x).getD base).row.clock ≤ (encContext (c x)).length := by
      cases h : child x with
      | none => exact Nat.zero_le _
      | some u =>
        exact (pairedChild_clock_lt p rounds N (c x) h).le.trans
          (stackClock_nil_le_length p rounds N (c x))
    have hclock := (BigOLe.of_le le_root).trans hc.length_le
    have hctx := PairedChild.budget_context (budget_optionGetD base hb) hclock
    refine (budget_ite (budget_optionIsSome hb) (budget_optionSome hctx)
      (budget_const (encB := encOption encContext) none)).of_enc_eq ?_
    intro x
    change (encOption encContext ((child x).map PairedChild.context)) = _
    cases child x <;> rfl
  · let out := encOption (encContext (m := m))
    refine (budget_const (encIn := e) (encB := out) (Bs := B) none).of_enc_eq ?_
    intro x
    change (encOption encContext ((child x).map PairedChild.context)) = _
    cases child x with
    | none => rfl
    | some u => exact (hK (Nat.zero_lt_of_lt u.port.isLt)).elim

private theorem pairedAddress_frames_length (K : ℕ) :
    ∃ C : ℕ, ∀ {q : Query K} {addr : PairedAddress K} {f : TerminalFrame},
      pairedAddress q = some addr → f ∈ addr.origin.stack →
      (encTerminalFrame f).length ≤ C * ((encQuery K q).length + 1) := by
  obtain ⟨C, hC⟩ := (pairedAddress_inSpace K).length_le
  refine ⟨C, fun {q addr f} ha hf => ?_⟩
  have hlen := hC q
  change (encOption (encPairedAddress (K := K)) (pairedAddress q)).length ≤ _ at hlen
  rw [ha] at hlen
  have hs : (encList encTerminalFrame addr.origin.stack).length ≤
      (encOption (encPairedAddress (K := K)) (some addr)).length := by
    simp only [encOption_some, List.length_cons, encPairedAddress_apply, encPairedAddressFields,
      encExactOrigin_apply, encExactOriginFields, length_encPair]
    omega
  exact (length_le_encList_of_mem encTerminalFrame hf).trans (hs.trans hlen)

private theorem pairedChild_replayBound {initial root : Context m} {depth width : ℕ}
    (hroot : ReplayBound initial rounds depth width root)
    {q : Query K} {tag : ProductVisit.Request K} {child : PairedChild m K}
    (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth) (hport : (encNat N).length ≤ width)
    (htags : Nat.card (DescriptorTerminal.Request 0) + 2 ≤ width)
    (hframes : ∀ {address f}, pairedAddress q = some address → f ∈ address.origin.stack →
      (encTerminalFrame f).length ≤ width)
    (h : pairedChild (pairedParameters (pairedRequest p rounds N root q)) tag = some child) :
    ReplayBound initial rounds depth width child.context := by
  obtain ⟨addr, replay, hreq, hrow, hmod, hroof⟩ := pairedChild_spec h
  obtain ⟨ha, hp, _⟩ := pairedRequest_spec p rounds N root hreq
  obtain ⟨hf, hparent, hread⟩ := replayPaired_spec p rounds N root hp
  have hb := hroot.terminalReplay p hN hdepth hport htags
    (fun f hm => hframes ha (List.mem_of_mem_drop hm)) hparent
  have hkeep := hb.sourceRow p replay.record hN hdepth hport htags
    (hframes ha (List.mem_of_getElem? hf)) hread
  change ReplayBound initial rounds depth width
    ⟨child.modulus, child.roof, some (Row.ofCall child.row)⟩
  rw [hmod, hroof, hrow]
  exact hkeep

/-- Replay supplies the product controller's local callbacks in the common register budget.
A native lower move reads the original input alongside the reconstructed row registers. -/
theorem budget_pairedReply {X β : Type} {e : X ↪ List Bool} {eb : β ↪ List Bool}
    {B : X × β → ℕ} (M : β → PairedRowMotion m K)
    {prepared : X × β → Option (PairedAddress K × PairedReplay m)}
    {call : X × β → ProductVisit.Request K} {cursor : X × β → ℕ}
    (hp : ComputableInSpace prepared (encPair e eb)
      (encPreparedPaired m K) B)
    (hq : ComputableInSpace call (encPair e eb) (encFinite (ProductVisit.Request K)) B)
    (hx : ComputableInSpace cursor (encPair e eb) encNat B)
    (hcover : CoversContext e eb B)
    (hinput : (fun a : X × β => Nat.log2 (eb a.2).length) ≼ B)
    (hmove : ComputableInSpace (fun (v, input) => (M input).move v.1 v.2.1 v.2.2.1 v.2.2.2)
      (encPair (encLowerMove m K) eb) (encLowerResult K)
      fun s => (encLowerMove m K s.1).length + Nat.log2 (eb s.2).length) :
    ComputableInSpace (fun x => pairedReply p rounds N (M x.2) (prepared x) (call x) (cursor x))
      (encPair e eb) (encPair (encFinite (ProductVisit.Answer K Bool)) encNat) B := by
  let er := encFinite (ProductVisit.Answer K Bool)
  let failure : ProductVisit.Answer K Bool := .inr (.inl false)
  have reject := budget_prod (budget_const (encB := er) failure) hx
  by_cases hK : 0 < K
  · let i : Fin K := ⟨0, hK⟩
    let initReplay : PairedReplay m := ⟨⟨0, 0⟩, ⟨0, 0, none⟩, emptyRowCall m⟩
    have params := budget_pairedParameters hp
    have base := budget_optionGetD ⟨initReplay, false, i, i⟩ params
    have replay := encPairedParameters_replay_budget base
    have row := encPairedReplay_row_budget replay
    have dir := encPairedParameters_forward_budget base
    have rev := budget_boolNot dir
    have src := encPairedParameters_start_budget base
    have move {d : X × β → Bool} {j : X × β → Fin K}
        (hd : ComputableInSpace d (encPair e eb) encBool B)
        (hj : ComputableInSpace j (encPair e eb) (encFinite (Fin K)) B) :=
      budget_let (S := fun input => Nat.log2 (eb input).length)
        (budget_prod row (budget_prod hd (budget_prod hj hx))) hmove hcover hinput
    have test {d : X × β → Bool} (hd : ComputableInSpace d (encPair e eb) encBool B) :=
      TerminalFrame.budget_pairedSourceGuard p rounds N
        (encPairedReplay_record_budget replay) (encPairedReplay_parent_budget replay) hd hx
    let hright := budget_prod (budget_const (encB := encFinite Bool) true) hx
    let em := encPair (encFinite (Fin K)) encNat
    have hu := optionElimSnd (budget_id (enc := encNat) (.refl _)) (snd encNat em).snd'
    let hundo (j : Fin K) := budget_comp_linear hu (budget_prod hx (move rev (budget_const j)))
    have run := ProductVisit.budget_oracle hx hq (test dir) (move dir src) (test rev) hright hundo
    refine (budget_ite (budget_optionIsSome params)
      run reject).of_enc_eq ?_
    have hget (r : Option (Fin K × ℕ)) (x : ℕ) :
        (r.map Prod.snd).getD x = r.elim x Prod.snd := by cases r <;> rfl
    intro x
    cases hp : prepared x with
    | none => rfl
    | some registers =>
      obtain ⟨address, replay⟩ := registers
      cases hport : outgoingPort (K := K) replay.row with
      | none => simp [pairedReply, pairedParameters, hport, failure]
      | some outgoing =>
        simp [pairedReply, pairedParameters, hport, hget, ProductVisit.oracle_at]
  · refine reject.of_enc_eq ?_
    intro x
    cases hp : prepared x with
    | none => rfl
    | some registers =>
      have h := registers.1.incoming.isLt
      exact (hK (Nat.zero_lt_of_lt h)).elim

/-- The matching-port procedure can use the replayed callbacks directly, with the same
success bit and cursor as the source oracle. -/
theorem pairedReply_runsTo (M : PairedRowMotion m K) (o : ExactOrigin)
    (ts : List (Option (Fin K))) (incoming : Fin K) (forward : Bool) (x : ℕ)
    {address : PairedAddress K} {u : PairedReplay m}
    (h : pairedRequest p rounds N root (if forward then .step (.source o (some incoming :: ts))
      else .pre (atSource o ts) (.entry (some incoming))) = some (address, u)) :
    ∃ outgoing, outgoingPort u.row = some outgoing ∧
      let k := ProductVisit.matchingProc K false (!·)
      let expected := if address.forward then address.incoming else outgoing
      let q : Query K := if forward then .step (.source o (some incoming :: ts))
        else .pre (atSource o ts) (.entry (some incoming))
      k.raw.RunsTo expected (pairedReply p rounds N M (some (address, u)))
        (k.start expected, none) x
        (let r := oracle p rounds N root M.left M.back F a q x
         (r.1.isSome, r.2)) := by
  obtain ⟨ha, hr, hp⟩ := pairedRequest_spec p rounds N root h
  rw [pairedAddress_query] at ha
  cases ha
  let outgoing : Fin K := ⟨u.row.port, hp⟩
  have hout : outgoingPort u.row = some outgoing := dite_eq_left hp
  have hrow := (replayPaired_spec p rounds N root hr).2.2
  have heq : pairedReply p rounds N M (some (⟨o, ts.length, forward, incoming⟩, u)) =
      u.record.pairedSourceOracle p rounds N u.parent M forward
        (if forward then outgoing else incoming) := by
    funext q y
    simp [pairedReply, hout, TerminalFrame.pairedSourceOracle, hrow]
  have hrun := replayPaired_runsTo p rounds N root F a M o ts incoming forward x hr hout
  exact ⟨outgoing, hout, by simpa only [heq] using hrun⟩

namespace PairedStack

/-- A source product edge, or a finite callback of its matching-port controller. -/
abbrev Request (K : ℕ) := Query K ⊕ ProductVisit.Request K

/-- Tag a source query or the finite callback to be replayed against it. -/
abbrev encRequest (K : ℕ) :=
  encSum (encQuery K) (encFinite (ProductVisit.Request K))

private abbrev ValidContext (m rounds depth : ℕ) :=
  {c : Context m // c.ValidEnvironment ∧ c.ValidGroup ∧ c.KindBound rounds depth}

private abbrev encValidContext (m rounds depth : ℕ) : ValidContext m rounds depth ↪ List Bool :=
  let embed : ValidContext m rounds depth ↪ Context m := ⟨Subtype.val, Subtype.val_injective⟩
  embed.trans encContext

private noncomputable def validChild
    (p : EstimatorParams) (rounds N depth : ℕ) (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (c : ValidContext m rounds depth) (q : Query K) (tag : ProductVisit.Request K) :
    Option (ValidContext m rounds depth) :=
  match h : pairedChild (pairedParameters (pairedRequest p rounds N c.val q)) tag with
  | none => none
  | some child =>
    let C := (pairedAddress_frames_length K).choose
    let width := (encContext c.val).length + (encNat N).length +
      (Nat.card (DescriptorTerminal.Request 0) + 2) + C * ((encQuery K q).length + 1)
    have hroot : ReplayBound c.val rounds depth width c.val :=
      ReplayBound.initial c.property.1 c.property.2.1 c.property.2.2 (by dsimp only [width]; omega)
    have hc := pairedChild_replayBound p rounds N hroot hN hdepth
      (by dsimp only [width]; omega) (by dsimp only [width]; omega)
      (fun ha hf => ((pairedAddress_frames_length K).choose_spec ha hf).trans
        (by dsimp only [width, C]; omega)) h
    some ⟨child.context, hc.environment, hc.group, hc.kind⟩

private theorem validChild_inSpace
    (p : EstimatorParams) (rounds N depth K : ℕ)
    (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth) :
    let ev := encValidContext m rounds depth
    let et := encFinite (ProductVisit.Request K)
    let e := encPair ev (encPair (encQuery K) et)
    ComputableInSpace (fun x => validChild p rounds N depth hN hdepth x.1 x.2.1 x.2.2)
      e (encOption ev) fun x => (e x).length := by
  intro ev et e
  have h := fst ev (encPair (encQuery K) et)
  have hc : ComputableInSpace (fun x => x.1.val) e encContext fun x => (e x).length :=
    h.of_enc_eq fun _ => rfl
  refine (budget_pairedChildContext p rounds N depth hc
    (snd ev (encPair (encQuery K) et)).fst' (snd ev (encPair (encQuery K) et)).snd'
    hN hdepth (fun x => x.1.property.1) (fun x => x.1.property.2.1)
    (fun x => x.1.property.2.2)).of_enc_eq ?_
  intro x
  unfold validChild
  split <;> rename_i hm <;> simp only [hm, Option.map_none, Option.map_some] <;> rfl

private abbrev ReplayScope (m K rounds depth : ℕ) :=
  Option (ValidContext m rounds depth × Option (Query K))

private abbrev encReplayScope (m K rounds depth : ℕ) :
    ReplayScope m K rounds depth ↪ List Bool :=
  encOption (encPair (encValidContext m rounds depth) (encOption (encQuery K)))

private noncomputable def scopeStep
    (p : EstimatorParams) (rounds N depth : ℕ) (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth) :
    Request K → ReplayScope m K rounds depth → ReplayScope m K rounds depth
  | .inl q, some (c, none) => some (c, some q)
  | .inr tag, some (c, some q) =>
    (validChild p rounds N depth hN hdepth c q tag).map fun child => (child, none)
  | _, _ => none

private theorem scopeStep_inSpace
    (p : EstimatorParams) (rounds N depth K : ℕ)
    (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth) :
    let es := encReplayScope m K rounds depth
    let e := encPair es (encRequest K)
    ComputableInSpace (fun x => scopeStep p rounds N depth hN hdepth x.2 x.1)
      e es fun x => (e x).length := by
  intro es e
  let ev := encValidContext m rounds depth
  let eq := encQuery K
  let et := encFinite (ProductVisit.Request K)
  let er := encRequest K
  let eo := encPair ev (encOption eq)
  have henter : ComputableInSpace (fun x : (ValidContext m rounds depth × Option (Query K)) ×
        Query K => if x.1.2.isSome then none else some (x.1.1, some x.2))
      (encPair eo eq) es fun x => (encPair eo eq x).length :=
    budget_ite (budget_optionIsSome (fst eo eq).snd') (budget_const none)
      (budget_optionSome (budget_prod (fst eo eq).fst' (budget_optionSome (snd eo eq))))
  let ec := encPair ev et
  have hchild := budget_comp_linear (validChild_inSpace (m := m) p rounds N depth K hN hdepth)
    (budget_prod (fst ec eq).fst' (budget_prod (snd ec eq) (fst ec eq).snd'))
  have hpack := optionElim (encE := es) none
    (budget_optionSome (budget_prod (budget_id (enc := ev) (.refl _)) (budget_const none)))
  have hcall := optionElimSnd (budget_const (encB := es) none) (budget_comp_linear hpack hchild)
  have hcall' := budget_comp_linear hcall
    (budget_prod (budget_prod (fst eo et).fst' (snd eo et)) (fst eo et).snd')
  have hsome := sumElimSnd henter hcall'
  refine (budget_comp_linear (optionElimSnd (budget_const (encB := es) none)
    (budget_comp_linear hsome (budget_prod (snd er eo) (fst er eo))))
    (budget_prod (snd es er) (fst es er))).of_enc_eq ?_
  rintro ⟨_ | ⟨c, _ | q⟩, r | tag⟩ <;> try rfl
  let child := validChild p rounds N depth hN hdepth c q tag
  change es (child.map fun d => (d, none)) = es (child.elim none fun d => some (d, none))
  cases child <;> rfl

private theorem validChild_spec
    (p : EstimatorParams) (rounds N depth : ℕ) (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (c : ValidContext m rounds depth) (q : Query K) (tag : ProductVisit.Request K)
    {d : ValidContext m rounds depth} (h : validChild p rounds N depth hN hdepth c q tag = some d) :
    ∃ move, pairedChild (pairedParameters (pairedRequest p rounds N c.val q)) tag = some move ∧
      d.val = move.context := by
  unfold validChild at h
  split at h
  · cases h
  · rename_i move hm
    exact ⟨move, hm, congrArg Subtype.val (Option.some.inj h).symm⟩

private noncomputable def replayScope
    (p : EstimatorParams) (rounds N depth : ℕ) (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (root : ValidContext m rounds depth) (waiting : List (Request K)) :
    ReplayScope m K rounds depth :=
  waiting.foldr (scopeStep p rounds N depth hN hdepth) (some (root, none))

private theorem budget_replayScope {X Z : Type} {e : X ↪ List Bool} {ez : Z ↪ List Bool}
    {B : X → ℕ}
    (p : EstimatorParams) (rounds N depth : ℕ) (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    {root : X → ValidContext m rounds depth} {waiting : X → List Z} {get : Z → Request K}
    (hr : ComputableInSpace root e (encValidContext m rounds depth) B)
    (hw : ComputableInSpace waiting e (encList ez) B)
    (hg : ComputableInSpace get ez (encRequest K) fun f => (ez f).length)
    (hget : ∀ f, (encRequest K (get f)).length ≤ (ez f).length) :
    ComputableInSpace (fun x => replayScope p rounds N depth hN hdepth (root x)
      ((waiting x).map get))
      e (encReplayScope m K rounds depth) B := by
  obtain ⟨C, hC⟩ := pairedAddress_frames_length K
  let L (x : X) := (encList ez (waiting x)).length
  let w (x : X) := (encContext (root x).val).length + (encNat N).length +
    (Nat.card (DescriptorTerminal.Request 0) + 2) + C * (L x + 1)
  let W (x : X) := 2 * replayWidth (root x).val depth (w x) + L x + 3
  let Inv (x : X) (s : ReplayScope m K rounds depth) :=
    ∀ a ∈ s, ReplayBound (root x).val rounds depth (w x) a.1.val ∧
      ∀ q ∈ a.2, (encQuery K q).length ≤ L x
  have hi := budget_optionSome (budget_prod hr
    (budget_const (encB := encOption (encQuery K)) none))
  let es := encReplayScope m K rounds depth
  let step := scopeStep (m := m) (K := K) p rounds N depth hN hdepth
  have stepSpace : ComputableInSpace (fun x => step (get x.2) x.1) (encPair es ez) es
      fun x => (encPair es ez x).length :=
    budget_comp_linear (scopeStep_inSpace p rounds N depth K hN hdepth)
      (budget_prod (fst es ez) (budget_comp_linear hg (snd es ez)))
  refine (budget_foldr_invariant (Inv := Inv) (B := W)
    (step := fun f s => step (get f) s) stepSpace hw hi ?_ ?_ ?_ ?_).of_enc_eq ?_
  · intro x a ha
    obtain rfl := Option.some.inj (Option.mem_def.mp ha)
    exact ⟨ReplayBound.initial (root x).property.1 (root x).property.2.1 (root x).property.2.2
      (by dsimp only [w]; omega), by simp⟩
  · intro x frame s hframe hs a ha
    have hlen := (hget frame).trans (length_le_encList_of_mem ez hframe)
    have preserve (req : Request K) (hreq : (encRequest K req).length ≤ L x)
        (ha : a ∈ scopeStep p rounds N depth hN hdepth req s) :
        ReplayBound (root x).val rounds depth (w x) a.1.val ∧
          ∀ q ∈ a.2, (encQuery K q).length ≤ L x := by
      cases s with
      | none => cases req <;> cases ha
      | some data =>
        obtain ⟨c, pending⟩ := data
        obtain ⟨hc, hq⟩ := hs (c, pending) (by simp)
        rcases req with q | tag
        · cases pending with
          | some old => cases ha
          | none =>
            obtain rfl := Option.some.inj (Option.mem_def.mp ha)
            refine ⟨hc, fun query hquery => ?_⟩
            obtain rfl := Option.some.inj (Option.mem_def.mp hquery)
            change (encQuery K q).length + 1 ≤ L x at hreq
            omega
        · cases pending with
          | none => cases ha
          | some q =>
            change a ∈ (validChild p rounds N depth hN hdepth c q tag).map _ at ha
            obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_def.mp ha)
            obtain ⟨move, hm, he⟩ := validChild_spec p rounds N depth hN hdepth c q tag hd
            have hmul := Nat.mul_le_mul_left C (Nat.add_le_add_right (hq q (by simp)) 1)
            refine ⟨?_, by simp⟩
            rw [he]
            exact pairedChild_replayBound p rounds N hc hN hdepth
              (by dsimp only [w]; omega) (by dsimp only [w]; omega)
              (fun had hf => (hC had hf).trans (by dsimp only [w]; omega)) hm
    exact preserve (get frame) hlen ha
  · intro x s hs
    cases s with
    | none => exact Nat.zero_le _
    | some data =>
      obtain ⟨c, pending⟩ := data
      obtain ⟨hc, hq⟩ := hs (c, pending) (by simp)
      have hlen : (encContext c.val).length ≤ replayWidth (root x).val depth (w x) := hc.length_le
      cases pending with
      | none =>
        simp only [es, encReplayScope, encOption_none, encOption_some, List.length_cons,
          length_encPair, List.length_nil, W]
        change 2 * (encContext c.val).length + 1 + 0 + 1 ≤ _
        omega
      | some q =>
        have hlenq := hq q (by simp)
        simp only [es, encReplayScope, encOption_some, List.length_cons, length_encPair, W]
        change 2 * (encContext c.val).length + 1 + ((encQuery K q).length + 1) + 1 ≤ _
        omega
  · have hlen : (fun x => (encContext (root x).val).length) ≼ B := hr.length_le
    have hallow : (fun x => (root x).val.frameAllowance) ≼ B :=
      (BigOLe.of_le fun x => (root x).val.frameAllowance_le).trans
        (hlen.const_mul (RowTaskData.frameRate m + 1))
    have hL : L ≼ B := hw.length_le
    have hw' : w ≼ B := (((hlen.add (.const _ _)).add (.const _ _)).add
      ((hL.add (.const 1 _)).const_mul C))
    have hW : (fun x => replayWidth (root x).val depth (w x)) ≼ B :=
      ((((hallow.const_mul 28).add (hlen.const_mul 292)).add (.const _ _)).add hw').add (.const _ _)
    exact ((hW.const_mul 2).add hL).add (.const 3 _)
  · intro x
    unfold replayScope
    rw [List.foldr_map]

/-- A replayed scope stores the current row context and at most one waiting source query. -/
abbrev encScopedContext (m K : ℕ) :=
  encOption (encPair (encContext (m := m)) (encOption (encQuery K)))

/-- Replay waiting requests from oldest to newest. A completed product call starts a
new row scope. An unmatched source query is available to its immediate callbacks. -/
noncomputable def replayContext
    (p : EstimatorParams) (rounds N depth : ℕ) (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (root : Context m) (henv : root.ValidEnvironment) (hgroup : root.ValidGroup)
    (hkind : ∀ r ∈ root.row, r.task.kind.depth rounds ≤ depth)
    (waiting : List (Request K)) : Option (Context m × Option (Query K)) :=
  (replayScope p rounds N depth hN hdepth ⟨root, henv, hgroup, hkind⟩ waiting).map
    fun a => (a.1.val, a.2)

/-- The nested request trace is replayed with one row context and one pending query
in the accumulator, in space linear in the encoded root and waiting trace. -/
theorem budget_replayContext {X : Type} {e : X ↪ List Bool} {B : X → ℕ}
    (p : EstimatorParams) (rounds N depth : ℕ) (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    {root : X → Context m} {waiting : X → List (Request K)}
    (hr : ComputableInSpace root e encContext B)
    (hw : ComputableInSpace waiting e (encList (encRequest K)) B)
    (henv : ∀ x, (root x).ValidEnvironment) (hgroup : ∀ x, (root x).ValidGroup)
    (hkind : ∀ x, ∀ r ∈ (root x).row, r.task.kind.depth rounds ≤ depth) :
    ComputableInSpace (fun x =>
      replayContext p rounds N depth hN hdepth (root x) (henv x) (hgroup x) (hkind x) (waiting x))
      e (encScopedContext m K) B := by
  have hi : ComputableInSpace (fun x => (⟨root x, henv x, hgroup x, hkind x⟩ :
      ValidContext m rounds depth)) e (encValidContext m rounds depth) B :=
    hr.of_enc_eq fun _ => rfl
  refine (budget_replayScope p rounds N depth hN hdepth (get := id) hi hw
    (budget_id (.refl _)) (fun _ => le_rfl)).of_enc_eq ?_
  intro x
  change (encScopedContext m K ((replayScope p rounds N depth hN hdepth
    ⟨root x, henv x, hgroup x, hkind x⟩ (waiting x)).map fun a => (a.1.val, a.2))) = _
  rw [List.map_id]
  cases replayScope p rounds N depth hN hdepth
      ⟨root x, henv x, hgroup x, hkind x⟩ (waiting x) <;> rfl

private def scopeQuery {rounds depth : ℕ}
    (s : ReplayScope m K rounds depth) (req : Request K) :
    Option (ValidContext m rounds depth × Query K) :=
  match s, req with
  | some (c, none), .inl q => some (c, q)
  | some (c, some q), .inr _ => some (c, q)
  | _, _ => none

private theorem scopeQuery_inSpace (m K rounds depth : ℕ) :
    let ev := encValidContext m rounds depth
    let es := encReplayScope m K rounds depth
    let e := encPair es (encRequest K)
    ComputableInSpace (fun x => scopeQuery x.1 x.2)
      e (encOption (encPair ev (encQuery K))) fun x => (e x).length := by
  intro ev es e
  let eq := encQuery K
  let et := encFinite (ProductVisit.Request K)
  let er := encRequest K
  let ef := encPair ev eq
  let eo := encPair ev (encOption eq)
  let out := encOption ef
  have fromRoot : ComputableInSpace (fun x : (ValidContext m rounds depth × Option (Query K)) ×
        Query K => if x.1.2.isSome then none else some (x.1.1, x.2))
      (encPair eo eq) out fun x => (encPair eo eq x).length :=
    budget_ite (budget_optionIsSome (fst eo eq).snd') (budget_const none)
      (budget_optionSome (budget_prod (fst eo eq).fst' (snd eo eq)))
  have fromChild := budget_comp_linear (optionElimSnd (budget_const (encB := out) none)
    (budget_optionSome (budget_id (enc := ef) (.refl _)))) (fst eo et)
  have both := sumElimSnd fromRoot fromChild
  refine (budget_comp_linear (optionElimSnd (budget_const (encB := out) none)
    (budget_comp_linear both (budget_prod (snd er eo) (fst er eo))))
    (budget_prod (snd es er) (fst es er))).of_enc_eq ?_
  rintro ⟨_ | ⟨c, _ | q⟩, r | tag⟩ <;> rfl

private noncomputable def scopeParameters
    (p : EstimatorParams) (rounds N depth : ℕ)
    (s : ReplayScope m K rounds depth) (req : Request K) :
    Option (PairedParameters m K) :=
  (scopeQuery s req).bind fun (c, q) => pairedParameters (pairedRequest p rounds N c.val q)

private theorem scopeParameters_inSpace
    (p : EstimatorParams) (rounds N depth K : ℕ)
    (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth) :
    let es := encReplayScope m K rounds depth
    let e := encPair es (encRequest K)
    ComputableInSpace (fun x => scopeParameters p rounds N depth x.1 x.2)
      e (encOption (encPairedParameters (m := m) (K := K))) fun x => (e x).length := by
  intro es e
  let ev := encValidContext m rounds depth
  let eq := encQuery K
  let ec := encPair ev eq
  have hc : ComputableInSpace (fun x => x.1.val) ec encContext fun x => (ec x).length :=
    (fst ev eq).of_enc_eq fun _ => rfl
  have hh := budget_pairedParameters
    (budget_pairedRequest p rounds N depth hc (snd ev eq) hN hdepth
      (fun x => x.1.property.1) (fun x => x.1.property.2.1) (fun x => x.1.property.2.2))
  have hparams := budget_comp_linear (optionElim none hh) (scopeQuery_inSpace m K rounds depth)
  refine hparams.of_enc_eq ?_
  intro x
  unfold scopeParameters
  cases scopeQuery x.1 x.2 <;> rfl

/-- A product query enters the matching controller. Its two motion tags enter lower
row controllers; guard tags run locally. -/
def kind : Request K → Option (Unit ⊕ Option (Fin K))
  | .inl _ => some (.inl ())
  | .inr .left => some (.inr none)
  | .inr (.undo i) => some (.inr (some i))
  | .inr _ => none

private theorem kind_inSpace (K : ℕ) :
    ComputableInSpace (kind (K := K)) (encRequest K)
      (encOption (encFinite (Unit ⊕ Option (Fin K)))) fun q => (encRequest K q).length := by
  let o := encOption (encFinite (Unit ⊕ Option (Fin K)))
  exact (sumElim (budget_const (encIn := encQuery K) (encB := o) (some (.inl ())))
    (of_finite (fun q : ProductVisit.Request K => kind (.inr q)))).of_enc_eq
    fun q => by cases q <;> rfl

/-- The expected return port is the only replayed parameter read by the product view. -/
private def expected (x : Option (PairedParameters m K)) : Option (Fin K) :=
  x.map PairedParameters.expected

private theorem expected_inSpace (m K : ℕ) :
    ComputableInSpace (expected (m := m) (K := K)) (encOption encPairedParameters)
      (encFinite (Option (Fin K))) fun x => (encOption encPairedParameters x).length := by
  let eo := encFinite (Option (Fin K))
  let ep := encPairedParameters (m := m) (K := K)
  have hs := budget_finite (encC := eo) some
    (encPairedParameters_expected_budget (budget_id (enc := ep) (.refl _)))
  exact (optionElim none hs).of_enc_eq fun x => by cases x <;> rfl

private noncomputable def moveController (m K : ℕ) :
    RawProc (encOption (encPairedParameters (m := m) (K := K))) (encRequest K)
      (encFinite (ProductVisit.Answer K Bool)) (encFinite Bool) :=
  ((ProductVisit.optionalMatchingProc K).raw.comap expected
    (expected_inSpace m K)).mapAsk (fun p => .inr p.2) (budget_sumInr (snd _ _))

private noncomputable def controller (m K : ℕ) :
    RawProc (encOption (encPairedParameters (m := m) (K := K))) (encRequest K)
      (encFinite (ProductVisit.Answer K Bool)) (encFinite (ProductVisit.Answer K Bool)) :=
  let move := moveController m K
  { Z := move.Z
    enc := move.enc
    start := move.start
    Saves := move.Saves
    view := fun x => (move.view x).map id (fun b => .inr (.inr b))
    start_space := move.start_space
    view_space := by
      let out := encProcViewOutput move.enc (encRequest K) (encFinite (ProductVisit.Answer K Bool))
      have h := sumElim (encE := out)
        (budget_sumInl (budget_id (enc := encPair move.enc (encRequest K)) (.refl _)))
        (budget_sumInr (of_finite (encIn := encFinite Bool)
          (fun b : Bool => (.inr (.inr b) : ProductVisit.Answer K Bool))))
      exact (budget_comp_linear h move.view_space).of_enc_eq fun x => by
        cases move.view x <;> rfl }

private def localTag (q : Request K) : ProductVisit.Request K :=
  q.elim (fun _ => .left) id

private def localTest (p : EstimatorParams) (rounds N : ℕ)
    (u : PairedParameters m K) (q : ProductVisit.Request K) (x : ℕ) :
    ProductVisit.Answer K Bool :=
  match q with
  | .source =>
    .inr (.inl (u.replay.record.pairedSourceGuard p rounds N u.replay.parent u.forward x))
  | .midpoint =>
    .inr (.inl (u.replay.record.pairedSourceGuard p rounds N u.replay.parent (!u.forward) x))
  | .right => .inr (.inr true)
  | _ => .inr (.inl false)

private def localReply (p : EstimatorParams) (rounds N : ℕ)
    (arg : Option (PairedParameters m K)) (q : Request K) (x : ℕ) :
    ProductVisit.Answer K Bool × ℕ :=
  (arg.elim (.inr (.inl false)) (fun u => localTest p rounds N u (localTag q) x), x)

private theorem localReply_inSpace {X : Type} {e : X ↪ List Bool} {B : X → ℕ}
    (p : EstimatorParams) (rounds N : ℕ)
    {arg : X → Option (PairedParameters m K)} {q : X → Request K} {x : X → ℕ}
    (ha : ComputableInSpace arg e (encOption encPairedParameters) B)
    (hq : ComputableInSpace q e (encRequest K) B)
    (hx : ComputableInSpace x e encNat B) :
    ComputableInSpace (fun v => localReply p rounds N (arg v) (q v) (x v)) e
      (encPair (encFinite (ProductVisit.Answer K Bool)) encNat) B := by
  let er := encFinite (ProductVisit.Answer K Bool)
  let failed : ProductVisit.Answer K Bool := .inr (.inl false)
  let ec := encFinite (ProductVisit.Request K)
  have ht := budget_comp_linear (sumElim (budget_const (encB := ec) ProductVisit.Request.left)
    (budget_id (enc := ec) (.refl _))) hq
  have result :
      ComputableInSpace (fun v => (localReply p rounds N (arg v) (q v) (x v)).1) e er B := by
    by_cases hK : 0 < K
    · let i : Fin K := ⟨0, hK⟩
      let replay : PairedReplay m := ⟨⟨0, 0⟩, ⟨0, 0, none⟩, emptyRowCall m⟩
      let base : PairedParameters m K := ⟨replay, false, i, i⟩
      have hp := budget_optionGetD base ha
      have hr := encPairedParameters_replay_budget hp
      have hd := encPairedParameters_forward_budget hp
      have guard {d : X → Bool} (hd : ComputableInSpace d e encBool B) :=
        budget_finite (encC := er) (fun b => (.inr (.inl b) : ProductVisit.Answer K Bool))
          (TerminalFrame.budget_pairedSourceGuard p rounds N
            (encPairedReplay_record_budget hr) (encPairedReplay_parent_budget hr) hd hx)
      have branch := finite_cases (output := er) (branch := fun tag v =>
        localTest p rounds N ((arg v).getD base) tag (x v)) ht (by
          intro tag
          cases tag
          · exact guard hd
          · exact budget_const failed
          · exact guard (budget_boolNot hd)
          · exact budget_const (encB := er) (.inr (.inr true))
          · exact budget_const failed)
      refine (budget_ite (budget_optionIsSome ha) branch (budget_const failed)).of_enc_eq ?_
      intro v
      cases arg v <;> cases q v <;> rfl
    · refine (budget_const (encIn := e) (encB := er) (Bs := B) failed).of_enc_eq ?_
      intro v
      cases arg v with
      | none => rfl
      | some u => exact (hK (Nat.zero_lt_of_lt u.start.isLt)).elim
  exact budget_prod result hx

variable {α : Type} {encA : α ↪ List Bool}
  (init : α → Context m) (depth : ℕ)
  (hinit : ComputableInSpace init encA encContext fun a => Nat.log2 (encA a).length)
  (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
  (henv : ∀ a, (init a).ValidEnvironment) (hgroup : ∀ a, (init a).ValidGroup)
  (hrow : ∀ a, ∀ r ∈ (init a).row, r.task.kind.depth rounds ≤ depth)

/-- A lower controller receives the decoded row, direction and port together. -/
abbrev LowerProc :=
  RawProc (encOption (encPairedChild (m := m) (K := K))) (encRequest K)
    (encFinite (ProductVisit.Answer K Bool)) (encFinite (ProductVisit.Answer K Bool))

private def motionTag (token : Option (Fin K)) : ProductVisit.Request K :=
  token.elim .left .undo

private def lowerParameter (token : Option (Fin K))
    (input : Option (PairedParameters m K)) : Option (PairedChild m K) :=
  pairedChild input (motionTag token)

private theorem lowerParameter_inSpace (m K : ℕ) (token : Option (Fin K)) :
    ComputableInSpace (lowerParameter (m := m) token)
      (encOption encPairedParameters) (encOption encPairedChild)
      fun x => (encOption encPairedParameters x).length :=
  budget_pairedChild (budget_id (.refl _)) (budget_const (motionTag token))

private def lowerEnabled : Option (PairedChild m K) → Bool :=
  fun child => child.any fun r => decide (0 < r.row.clock)

private theorem lowerEnabled_inSpace (m K : ℕ) :
    ComputableInSpace (lowerEnabled (m := m) (K := K)) (encOption encPairedChild) encBool
      fun x => (encOption encPairedChild x).length := by
  let e := encPairedChild (m := m) (K := K)
  have row := encPairedChild_row_budget (budget_id (enc := e) (.refl _))
  have hc := encRowCallData_clock_budget row
  exact (optionElim false (budget_natLt (budget_const 0) hc)).of_enc_eq
    fun child => by cases child <;> rfl

variable (lower : LowerProc (m := m) (K := K))

private noncomputable def lowerController (token : Option (Fin K)) :
    RawProc (encOption (encPairedParameters (m := m) (K := K))) (encRequest K)
      (encFinite (ProductVisit.Answer K Bool)) (encFinite (ProductVisit.Answer K Bool)) :=
  let h := lowerParameter_inSpace m K token
  let k := lower.comap (lowerParameter token) h
  let enabled := fun input => lowerEnabled (lowerParameter token input)
  { Z := k.Z
    enc := k.enc
    start := k.start
    Saves := fun input z q => enabled input = true ∧ k.Saves input z q
    view := fun x => if enabled x.1 then k.view x else .inr (.inr (.inl false))
    start_space := k.start_space
    view_space := budget_ite
      (budget_comp_linear (budget_comp_linear (lowerEnabled_inSpace m K) h) (fst _ _))
      k.view_space (budget_const _) }

private theorem lowerController_runsTo (token : Option (Fin K))
    {input : Option (PairedParameters m K)} {child : PairedChild m K}
    {reply : Request K → ℕ → ProductVisit.Answer K Bool × ℕ}
    {z : lower.Z × Option (ProductVisit.Answer K Bool)} {x : ℕ}
    {out : ProductVisit.Answer K Bool × ℕ}
    (hc : lowerParameter token input = some child) (hp : 0 < child.row.clock)
    (h : lower.RunsTo (some child) reply z x out) :
    (lowerController lower token).RunsTo input reply z x out := by
  have hen' : lowerEnabled (some child) = true := by simp [lowerEnabled, hp]
  have hen : lowerEnabled (lowerParameter token input) = true := by rw [hc, hen']
  induction h with
  | ret hv =>
    refine .ret ?_
    simpa only [lowerController, RawProc.comap, hc, hen', ↓reduceIte] using hv
  | ask hv hs _ ih =>
    refine .ask ?_ ⟨hen, ?_⟩ ih
    · simpa only [lowerController, RawProc.comap, hc, hen', ↓reduceIte] using hv
    · simpa only [RawProc.comap, hc] using hs

private theorem lowerController_reject (token : Option (Fin K))
    (input : Option (PairedParameters m K))
    (reply : Request K → ℕ → ProductVisit.Answer K Bool × ℕ) (x : ℕ)
    (h : lowerEnabled (lowerParameter token input) = false) :
    (lowerController lower token).RunsTo input reply
      ((lowerController lower token).start input, none) x (.inr (.inl false), x) := by
  refine .ret ?_
  simp only [lowerController, h, Bool.false_eq_true, ↓reduceIte]

private noncomputable def procedures :
    Unit ⊕ Option (Fin K) →
      RawProc (encOption (encPairedParameters (m := m) (K := K))) (encRequest K)
        (encFinite (ProductVisit.Answer K Bool)) (encFinite (ProductVisit.Answer K Bool))
  | .inl _ => controller m K
  | .inr i => lowerController lower i

include hN hdepth henv hgroup hrow in
private noncomputable def parameters (a : α) (active : Request K) (waiting : List (Request K)) :
    Option (PairedParameters m K) :=
  scopeParameters p rounds N depth
    (replayScope p rounds N depth hN hdepth ⟨init a, henv a, hgroup a, hrow a⟩ waiting) active

include hinit hN hdepth henv hgroup hrow in
private theorem budget_parameters {X Z : Type} {e : X ↪ List Bool} {B : X × α → ℕ}
    {ez : Z ↪ List Bool} {active : X × α → Request K}
    {waiting : X × α → List (Request K × Z)}
    (hcover : CoversContext e encA B)
    (hi : (fun x : X × α => Nat.log2 (encA x.2).length) ≼ B)
    (ha : ComputableInSpace active (encPair e encA) (encRequest K) B)
    (hw : ComputableInSpace waiting (encPair e encA) (encList (encPair (encRequest K) ez)) B) :
    ComputableInSpace (fun x => parameters p rounds N init depth hN hdepth henv hgroup hrow
      x.2 (active x) ((waiting x).map Prod.fst)) (encPair e encA)
      (encOption (encPairedParameters (m := m) (K := K))) B := by
  have hc : ComputableInSpace (fun x : X × α =>
      (⟨init x.2, henv x.2, hgroup x.2, hrow x.2⟩ : ValidContext m rounds depth))
      (encPair e encA) (encValidContext m rounds depth) B :=
    (budget_ofInput hinit hcover hi).of_enc_eq fun _ => rfl
  have hs := budget_replayScope p rounds N depth hN hdepth hc hw
    (fst (encRequest K) ez) (length_le_encPair_left _ _)
  exact budget_comp_linear (scopeParameters_inSpace p rounds N depth K hN hdepth)
    (budget_prod hs ha)

/-- The matching controller and its lower procedures run on one stack. Local tests read
the live cursor. The waiting frames are replayed from the outermost row, using
each completed product descent as the context of the next row.
The stack rejects an absent or zero-clock child before running the lower controller. -/
noncomputable def system :
    ProcSystem encA (encOption (encPairedParameters (m := m) (K := K))) (encRequest K)
      (encFinite (ProductVisit.Answer K Bool)) encNat where
  κ := Unit ⊕ Option (Fin K)
  finite := inferInstance
  kind := kind
  proc := procedures lower
  par := fun ((q, waiting), a) =>
    parameters p rounds N init depth hN hdepth henv hgroup hrow a q (waiting.map Prod.fst)
  leaf := fun (((q, waiting), x), a) =>
    localReply p rounds N
      (parameters p rounds N init depth hN hdepth henv hgroup hrow a q (waiting.map Prod.fst)) q x
  kind_space := kind_inSpace K
  par_space := by
    let eq := encRequest K
    let ek := encFinite (Unit ⊕ Option (Fin K))
    let ef := encPair eq (encOption (encSigma ek fun k => (procedures lower k).enc))
    let er := encPair eq (encList ef)
    have hcover : CoversContext er encA _ := .refl _
    have regs := budget_registers hcover
    exact budget_parameters p rounds N init depth hinit hN hdepth henv hgroup hrow hcover
      (.of_le fun _ => Nat.le_add_left _ _) regs.fst'
      regs.snd'
  leaf_space := by
    let eq := encRequest K
    let ek := encFinite (Unit ⊕ Option (Fin K))
    let ef := encPair eq (encOption (encSigma ek fun k => (procedures lower k).enc))
    let er := encPair (encPair eq (encList ef)) encNat
    have hcover : CoversContext er encA _ := .refl _
    have regs := budget_registers hcover
    exact localReply_inSpace p rounds N
      (budget_parameters p rounds N init depth hinit hN hdepth henv hgroup hrow hcover
        (.of_le fun _ => Nat.le_add_left _ _) regs.fst'.fst'
        regs.fst'.snd') regs.fst'.fst' regs.snd'

local notation "sys" => system p rounds N init depth hinit hN hdepth henv hgroup hrow lower

/-- The product controller's kind in the composed system. -/
noncomputable def productKind : (sys).κ := Sum.inl ()

local notation "product" => productKind p rounds N init depth hinit hN hdepth henv hgroup hrow lower

/-- The lower call sees the same replay as the suspended product controller. The
direction and actual port are reconstructed from its finite tag. -/
theorem child_parameters (a : α) (q : Query K) (tag : ProductVisit.Request K)
    (l : List (sys).Frame) (z : ((sys).proc product).Z) :
    pairedChild ((sys).par ((.inr tag, (.inl q, some ⟨product, z⟩) :: l), a)) tag =
      pairedChild ((sys).par ((.inl q, l), a)) tag := by
  let s := replayScope p rounds N depth hN hdepth ⟨init a, henv a, hgroup a, hrow a⟩
    (l.map Prod.fst)
  change pairedChild (scopeParameters p rounds N depth
    (scopeStep p rounds N depth hN hdepth (.inl q) s) (.inr tag)) tag =
    pairedChild (scopeParameters p rounds N depth s (.inl q)) tag
  cases s with
  | none => rfl
  | some frame =>
    obtain ⟨c, pending⟩ := frame
    cases pending <;> rfl

/-- A lower controller's kind is the finite move tag. A present token selects undo. -/
noncomputable def childKind (token : Option (Fin K)) : (sys).κ := Sum.inr token

local notation "childOf" =>
  childKind p rounds N init depth hinit hN hdepth henv hgroup hrow lower

private theorem lowerParameter_replay (a : α) (q : Query K) (token : Option (Fin K))
    (l : List (sys).Frame) (z : ((sys).proc product).Z) :
    lowerParameter token ((sys).par ((.inr (motionTag token),
      (.inl q, some ⟨product, z⟩) :: l), a)) =
      pairedChild ((sys).par ((.inl q, l), a)) (motionTag token) :=
  child_parameters p rounds N init depth hinit hN hdepth henv hgroup hrow lower a q
    (motionTag token) l z

/-- A live lower controller is started with the decoded row, direction and port from
the product frame. The first call and undo use the same lower procedure. -/
theorem child_runsTo (a : α) (q : Query K) (token : Option (Fin K))
    (l : List (sys).Frame) (z : ((sys).proc product).Z)
    {child : PairedChild m K} {reply : Request K → ℕ → ProductVisit.Answer K Bool × ℕ}
    {x : ℕ} {out : ProductVisit.Answer K Bool × ℕ}
    (hc : pairedChild ((sys).par ((.inl q, l), a))
      (token.elim .left .undo) = some child)
    (hp : 0 < child.row.clock)
    (h : lower.RunsTo (some child) reply (lower.start (some child), none) x out) :
    let i := (sys).par ((.inr (token.elim .left .undo), (.inl q, some ⟨product, z⟩) :: l), a)
    let k := (sys).proc (childOf token)
    k.RunsTo i reply (k.start i, none) x out := by
  intro i k
  have he : lowerParameter token i = some child :=
    (lowerParameter_replay p rounds N init depth hinit hN hdepth henv hgroup hrow lower
      a q token l z).trans hc
  change (lowerController lower token).RunsTo i reply
    ((lowerController lower token).start i, none) x out
  change (lowerController lower token).RunsTo i reply
    (lower.start (lowerParameter token i), none) x out
  rw [he]
  exact lowerController_runsTo lower token he hp h

/-- An absent or zero-clock child returns a negative guard at the original cursor
before making any request, regardless of the supplied lower controller. -/
theorem child_rejects (a : α) (q : Query K) (token : Option (Fin K))
    (l : List (sys).Frame) (z : ((sys).proc product).Z)
    (reply : Request K → ℕ → ProductVisit.Answer K Bool × ℕ) (x : ℕ)
    (hzero : ∀ child, pairedChild ((sys).par ((.inl q, l), a))
      (token.elim .left .undo) = some child → child.row.clock = 0) :
    let i := (sys).par ((.inr (token.elim .left .undo), (.inl q, some ⟨product, z⟩) :: l), a)
    let k := (sys).proc (childOf token)
    k.RunsTo i reply (k.start i, none) x (.inr (.inl false), x) := by
  intro i k
  have he : lowerParameter token i =
      pairedChild ((sys).par ((.inl q, l), a))
        (token.elim .left .undo) :=
    lowerParameter_replay p rounds N init depth hinit hN hdepth henv hgroup hrow lower a q token l z
  apply lowerController_reject
  rw [he]
  cases h : pairedChild ((sys).par ((.inl q, l), a))
      (token.elim .left .undo) with
  | none => rfl
  | some child => simp [lowerEnabled, hzero child h]

/-- Charge the actual suspended product frame and a child entry to the incoming query
credit and the clock decrease of the replayed row. -/
theorem child_charge :
    ∃ C : ℕ, ∀ (root : Context m) (q : Query K) (tag : ProductVisit.Request K)
      (z : ((sys).proc product).Z) (child : PairedChild m K),
      pairedChild (pairedParameters (pairedRequest p rounds N root q)) tag = some child →
      child.row.clock < TerminalFrame.stackClock p rounds N root [] ∧
        ((sys).encFrame (.inl q, some ⟨product, z⟩)).length + 1 +
            (2 * (encRequest K (.inr tag)).length + C * child.row.clock) ≤
          2 * (encRequest K (.inl q)).length +
            C * TerminalFrame.stackClock p rounds N root [] := by
  obtain ⟨D, hD⟩ := ProductVisit.optionalMatchingProc_length K
  let C := 2 * D + 2 * Nat.card (Unit ⊕ Option (Fin K)) + 6
  refine ⟨C, fun root q tag z child h => ?_⟩
  have hdesc := pairedChild_clock_lt p rounds N root h
  refine ⟨hdesc, ?_⟩
  have hf := (sys).length_encFrame_some (.inl q) product z
  let _ := (sys).finite
  have hp : (encFinite (sys).κ product).length ≤ Nat.card (Unit ⊕ Option (Fin K)) :=
    (length_encFinite_lt (α := Unit ⊕ Option (Fin K)) (.inl ())).le
  have hlocal : (((sys).proc product).enc z).length +
      (encFinite (ProductVisit.Request K) tag).length ≤ D := hD z tag
  have htag : (encRequest K (.inr tag)).length =
      (encFinite (ProductVisit.Request K) tag).length + 1 := rfl
  have hpay := Nat.mul_le_mul_left C hdesc
  rw [Nat.mul_succ] at hpay
  change ((sys).encFrame (.inl q, some ⟨product, z⟩)).length + 1 +
    (2 * (encRequest K (.inr tag)).length + C * child.row.clock) ≤ _
  rw [hf, htag]
  dsimp only [C] at hpay ⊢
  omega

private theorem mapController_runsTo {arg : Option (PairedParameters m K)}
    {reply : Request K → ℕ → ProductVisit.Answer K Bool × ℕ}
    {control : (moveController m K).Z × Option (ProductVisit.Answer K Bool)}
    {s : ℕ} {result : Bool × ℕ}
    (h : (moveController m K).RunsTo arg reply control s result) :
    (controller m K).RunsTo arg reply control s (.inr (.inr result.1), result.2) := by
  induction h with
  | @ret c s r hv =>
    refine .ret ?_
    change ((moveController m K).view (arg, c)).map id
      (fun b => (.inr (.inr b) : ProductVisit.Answer K Bool)) = _
    rw [hv]
    rfl
  | @ask c s z q out hv hs _ ih =>
    refine .ask ?_ hs ih
    change ((moveController m K).view (arg, c)).map id
      (fun b => (.inr (.inr b) : ProductVisit.Answer K Bool)) = _
    rw [hv]
    rfl

private theorem controller_runsTo (arg : Option (PairedParameters m K))
    (reply : ProductVisit.Request K → ℕ → ProductVisit.Answer K Bool × ℕ) (x : ℕ) :
    let k := controller m K
    let routed : Request K → ℕ → ProductVisit.Answer K Bool × ℕ :=
      fun q s => q.elim (fun _ => (.inr (.inl false), s)) (fun tag => reply tag s)
    let out := ((ProductVisit.optionalMatchingProc K).script (expected arg)).run reply x
    k.RunsTo arg routed (k.start arg, none) x (.inr (.inr out.1), out.2) := by
  intro k routed out
  have raw := (ProductVisit.optionalMatchingProc K).runsTo_raw (expected arg) reply x
  have mapped : (moveController m K).RunsTo arg routed
      ((moveController m K).start arg, none) x out :=
    (raw.comap (expected_inSpace m K)).mapAsk (budget_sumInr (snd _ _))
  exact mapController_runsTo mapped

/-- A new product query uses the current row at an open entry in the waiting trace. -/
theorem parameters_at_row (a : α) (q : Query K) (l : List (sys).Frame)
    {c : Context m}
    (hscope : replayContext p rounds N depth hN hdepth (init a)
      (henv a) (hgroup a) (hrow a) (l.map Prod.fst) = some (c, none)) :
    (sys).par ((.inl q, l), a) = pairedParameters (pairedRequest p rounds N c q) := by
  unfold replayContext at hscope
  change scopeParameters p rounds N depth
    (replayScope p rounds N depth hN hdepth ⟨init a, henv a, hgroup a, hrow a⟩
      (l.map Prod.fst)) (.inl q) = _
  cases hs : replayScope p rounds N depth hN hdepth
      ⟨init a, henv a, hgroup a, hrow a⟩ (l.map Prod.fst) with
  | none => simp [hs] at hscope
  | some r =>
    obtain ⟨ctx, pending⟩ := r
    have he := Option.some.inj (show some (ctx.val, pending) = some (c, none) by
      simpa only [hs, Option.map_some] using hscope)
    obtain ⟨rfl, hp⟩ := Prod.mk.inj he
    cases hp
    rfl

/-- Above a waiting stack, the product controller executes the source oracle's move.
The product result is tagged separately from lower port and guard replies. -/
theorem root_runsTo (F : PairedTimeLayerFamily encA) (a : α)
    (M : PairedRowMotion m K) (l : List (sys).Frame) (c : Context m)
    (o : ExactOrigin) (ts : List (Option (Fin K))) (incoming : Fin K) (forward : Bool) (x : ℕ)
    (hscope : replayContext p rounds N depth hN hdepth (init a) (henv a) (hgroup a)
      (hrow a) (l.map Prod.fst) = some (c, none)) :
    let q : Query K := if forward then .step (.source o (some incoming :: ts))
      else .pre (atSource o ts) (.entry (some incoming))
    let i := (sys).par ((.inl q, l), a)
    let k := (sys).proc product
    let reply : Request K → ℕ → ProductVisit.Answer K Bool × ℕ :=
      fun req s => req.elim (fun _ => (.inr (.inl false), s))
        (pairedReply p rounds N M (pairedRequest p rounds N c q) · s)
    let result := oracle p rounds N c M.left M.back F a q x
    k.RunsTo i reply (k.start i, none) x (.inr (.inr result.1.isSome), result.2) := by
  intro q i k reply result
  let ready := pairedRequest p rounds N c q
  let callback := pairedReply p rounds N M ready
  have h := controller_runsTo i callback x
  have hi : i = pairedParameters ready :=
    parameters_at_row p rounds N init depth hinit hN hdepth henv hgroup hrow lower a q l hscope
  have run : ((ProductVisit.optionalMatchingProc K).script (expected i)).run callback x =
      (result.1.isSome, result.2) := by
    rw [ProductVisit.run_optionalMatchingProc, hi]
    cases hready : ready with
    | none =>
      have hrejected :=
        pairedRequest_reject p rounds N c F a M o ts incoming forward x hready
      change result = (none, x) at hrejected
      rw [hrejected]
      rfl
    | some regs =>
      obtain ⟨addr, replay⟩ := regs
      obtain ⟨port, hport, hr⟩ :=
        pairedReply_runsTo p rounds N c F a M o ts incoming forward x hready
      have hpar : expected (pairedParameters (some (addr, replay))) =
          some (if addr.forward then addr.incoming else port) := by
        simp [expected, pairedParameters, hport]
      rw [hpar]
      change ((ProductVisit.matchingProc K false (!·)).script _).run callback x = _
      have hcallback : callback = pairedReply p rounds N M (some (addr, replay)) := by
        change pairedReply p rounds N M ready = _
        rw [hready]
      rw [hcallback]
      exact RawProc.RunsTo.unique
        ((ProductVisit.matchingProc K false (!·)).runsTo_raw _ _ _) hr
  have hk : k = controller m K := by
    change (sys).proc product = _
    unfold system productKind procedures
    rfl
  rw [hk]
  simpa only [run] using h

end PairedStack

private theorem wrapSearch_inSpace (K : ℕ) :
    ComputableInSpace (@wrapSearch K) (Tour.encSub TerminalTour.encCandidate)
      (Tour.encSub (encCandidate K)) fun s => (Tour.encSub TerminalTour.encCandidate s).length := by
  let c := encCandidate K
  let out := Tour.encSub c
  let e := encPair encUnit TerminalTour.encCandidate
  have h := encCandidate_motion_inSpace K (snd encUnit TerminalTour.encCandidate)
  let hexit := budget_const (encB := out) (encIn := e)
    (Bs := fun x => (e x).length) Tour.Sub.exit
  let hconst := budget_const (encB := out) (encIn := encUnit)
    (Bs := fun x => (encUnit x).length) Tour.Sub.exit
  have h' := h.weaken (S₁ := fun x => (e x).length) ⟨3, fun x => by dsimp [e]; omega⟩
  have hs := Tour.subCases_inSpace hconst hconst hconst
    (Tour.budget_subCandidate (budget_const false) h') hexit
  exact (budget_comp_linear hs (budget_prod (budget_const ()) (budget_id (.refl _)))).of_enc_eq
    fun s => by cases s <;> rfl

private def scanEntries (K : ℕ) (b : Bool) (after : Option (Option (Fin K))) :
    Tour.Sub (Candidate K) :=
  let xs := if b then indices K else (indices K).reverse
  Tour.go (after.elim xs fun i => Tour.after (.entry i) xs)

private theorem scanEntries_inSpace (K : ℕ) :
    ComputableInSpace (fun x : Bool × Option (Option (Fin K)) => scanEntries K x.1 x.2)
      (encPair encBool (encOption (encOption (encFinite (Fin K)))))
      (Tour.encSub (encCandidate K))
      (fun x => (encPair encBool (encOption (encOption (encFinite (Fin K)))) x).length) :=
  of_finite _

private def scanSource (b : Bool) (s : ExactOrigin × List (Option (Fin K)))
    (after : Option (Candidate K)) : Tour.Sub (Candidate K) :=
  if s.2.length < s.1.stack.length then
    match after with
    | none => scanEntries K b none
    | some (.entry i) => scanEntries K b (some i)
    | some (.motion _) => .exit
  else .exit

private def search (p : EstimatorParams) (rounds N ports : ℕ) (root : Context m)
    (b : Bool) (k : Node K) (after : Option (Candidate K)) : Tour.Sub (Candidate K) :=
  match sourcePart k with
  | some s => scanSource b s after
  | none => match k, after with
    | .motion k, none => wrapSearch (TerminalTour.search p rounds N ports root b k none)
    | .motion k, some (.motion i) =>
      wrapSearch (TerminalTour.search p rounds N ports root b k (some i))
    | _, _ => .exit

private theorem scanSource_spec (b : Bool) (s : ExactOrigin × List (Option (Fin K)))
    (after : Option (Candidate K)) :
    let cs := if s.2.length < s.1.stack.length then indices K else []
    let xs := if b then cs else cs.reverse
    scanSource b s after = Tour.go (after.elim xs (fun i => Tour.after i xs)) := by
  dsimp only
  by_cases h : s.2.length < s.1.stack.length
  · rcases after with _ | (i | i)
    · simp [scanSource, scanEntries, h]
    · have hnot : Candidate.motion (K := K) i ∉ (if b then indices K else (indices K).reverse) :=
        by split <;> simp [indices]
      simp [scanSource, h, Tour.after_of_not_mem hnot, Tour.go]
    · simp [scanSource, scanEntries, h]
  · cases b <;> cases after <;> simp [scanSource, h, Tour.go, Tour.after]

private theorem searchMotion_spec (p : EstimatorParams) (rounds N ports : ℕ) (root : Context m)
    (b : Bool) (k : TerminalTour.Node) (after : Option (Candidate K)) (hN : 0 < N) :
    let c := TerminalTour.control p rounds N ports root (fun _ => true)
    let xs := c.order b k
    (match after with
      | none => wrapSearch (TerminalTour.search p rounds N ports root b k none)
      | some (.motion i) => wrapSearch (TerminalTour.search p rounds N ports root b k (some i))
      | some (.entry _) => .exit) =
      Tour.go (after.elim (xs.map Candidate.motion)
        (fun i => Tour.after i (xs.map Candidate.motion))) := by
  dsimp only
  rcases after with _ | (i | i)
  · simpa only [wrapSearch_go, Option.elim_none, Tour.Control.order, TerminalTour.control] using
      congrArg (@wrapSearch K) (TerminalTour.search_spec p rounds N ports root b k none hN)
  · simpa only [wrapSearch_go, Option.elim_some, after_motion, Tour.Control.order,
      TerminalTour.control] using
      congrArg (@wrapSearch K) (TerminalTour.search_spec p rounds N ports root b k (some i) hN)
  · have hnot : Candidate.entry (K := K) i ∉
        ((TerminalTour.control p rounds N ports root (fun _ => true)).order b k).map
          Candidate.motion := by simp
    rw [Option.elim_some, Tour.after_of_not_mem hnot]
    rfl


private theorem search_spec (p : EstimatorParams) (rounds N ports : ℕ) (root : Context m)
    (b : Bool) (k : Node K) (after : Option (Candidate K)) (hN : 0 < N) :
    let c := control (TerminalTour.control p rounds N ports root (fun _ => true))
    search p rounds N ports root b k after =
      Tour.go (after.elim (c.order b k) (fun i => Tour.after i (c.order b k))) := by
  dsimp only
  cases k with
  | source o ts =>
    simpa only [search, sourcePart, control, Tour.Control.order, cands] using
      scanSource_spec b (o, ts) after
  | motion k =>
    cases k with
    | source o =>
      simpa only [search, sourcePart, control, Tour.Control.order, cands, List.length_nil,
        List.isEmpty_iff, List.length_pos_iff, Bool.not_eq_true, ite_not] using
        scanSource_spec b (o, []) after
    | arrived o q =>
      have h := searchMotion_spec p rounds N ports root b (.arrived o q) after hN
      cases b <;> rcases after with _ | (_ | _) <;>
        simpa [search, sourcePart, control, Tour.Control.order, cands,
          List.map_reverse] using h
    | complete fs =>
      have h := searchMotion_spec p rounds N ports root b (.complete fs) after hN
      cases b <;> rcases after with _ | (_ | _) <;>
        simpa [search, sourcePart, control, Tour.Control.order, cands,
          List.map_reverse] using h

section SearchSpace

variable {α : Type} {e : α ↪ List Bool} {B : α → ℕ}

private theorem budget_search (p : EstimatorParams) (rounds N ports depth : ℕ)
    {root : α → Context m} {k : α → Node K} {b : α → Bool} {after : α → Option (Candidate K)}
    (hr : ComputableInSpace root e encContext B) (hk : ComputableInSpace k e (encNode K) B)
    (hb : ComputableInSpace b e encBool B)
    (ha : ComputableInSpace after e (encOption (encCandidate K)) B)
    (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (henv : ∀ a, (root a).ValidEnvironment) (hgroup : ∀ a, (root a).ValidGroup)
    (hkind : ∀ a, ∀ r ∈ (root a).row, r.task.kind.depth rounds ≤ depth) :
    ComputableInSpace (fun x => search p rounds N ports (root x) (b x) (k x) (after x))
      e (Tour.encSub (encCandidate K)) B := by
  let out := Tour.encSub (encCandidate K)
  have hpart := budget_comp_linear (sourcePart_inSpace K) hk
  let part := budget_optionGetD (⟨[], ⟨0, 0⟩⟩, []) hpart
  have hremain := budget_natLt (budget_length part.snd')
    (budget_length (encExactOrigin_stack_budget part.fst'))
  have hmo := budget_optionGetD (.complete [])
    (budget_comp_linear (encNode_motion_field0?_inSpace K) hk)
  let prev := budget_optionGetD (.entry none) ha
  have hm := budget_comp_linear (encCandidate_motion_field0?_inSpace K) prev
  have he := budget_comp_linear (encCandidate_entry_field0?_inSpace K) prev
  let hexit := budget_const (encB := out) (encIn := e) (Bs := B) Tour.Sub.exit
  let hmScan := budget_comp_linear (wrapSearch_inSpace K)
    (TerminalTour.budget_search p rounds N ports depth hr hmo hb
      (budget_ite (budget_optionIsSome ha) hm (budget_const none)) hN hdepth henv hgroup hkind)
  let heScan := budget_comp_linear (scanEntries_inSpace K)
    (budget_prod hb (budget_ite (budget_optionIsSome ha) he (budget_const none)))
  let first := budget_boolNot (budget_optionIsSome ha)
  let hsource := budget_ite (budget_boolAnd hremain
    (budget_boolOr first (budget_optionIsSome he))) heScan hexit
  let hmotion := budget_ite (budget_boolOr first (budget_optionIsSome hm)) hmScan hexit
  refine (budget_ite (budget_optionIsSome hpart) hsource hmotion).of_enc_eq ?_
  intro a
  cases k a with
  | source o ts =>
    cases after a with
    | none => by_cases h : ts.length < o.stack.length <;>
        simp [search, scanSource, sourcePart, h, encCandidate_entry_field0?]
    | some i =>
      cases i <;> by_cases h : ts.length < o.stack.length <;>
        simp [search, scanSource, sourcePart, h, encCandidate_entry_field0?]
  | motion k' =>
    cases k' with
    | source o =>
      rcases o with ⟨_ | ⟨f, fs⟩, leaf⟩ <;> rcases after a with _ | (_ | _) <;>
        simp [search, scanSource, sourcePart, encCandidate_entry_field0?]
    | arrived | complete =>
      rcases after a with _ | (_ | _) <;>
        simp [search, sourcePart, encNode_motion_field0?, encCandidate_motion_field0?]

end SearchSpace

section ControlSpace

variable (p : EstimatorParams) (rounds N ports : ℕ)

local notation "motionSeed" =>
  TerminalTour.control p rounds N ports (default : Context m) (fun _ => true)
local notation "seed" => control (motionSeed)

private theorem mark_inSpace (K : ℕ) :
    ComputableInSpace mark (encNode K) encBool fun x => (encNode K x).length := by
  let h := budget_natEq (budget_length (snd encExactOrigin (encSourceTokens K)))
    (budget_length (encExactOrigin_stack_budget (fst encExactOrigin (encSourceTokens K))))
  exact (budget_comp_linear (optionElim (encE := encBool) false h)
    (sourcePart_inSpace K)).of_enc_eq fun k => by
      cases hpart : sourcePart k with
      | none => simp [mark, hpart]
      | some v =>
        simp only [mark, hpart, Option.any_some, Option.elim_some,
          Function.Embedding.apply_eq_iff_eq]
        exact Bool.eq_iff_iff.mpr (by simp [beq_iff_eq])

private theorem final_inSpace (K : ℕ) :
    ComputableInSpace ((seed).final : Node K → Bool) (encNode K) encBool
      fun x => (encNode K x).length := by
  let f := optionElim false (budget_isEmpty
    (budget_id (enc := encList encTerminalFrame) (.refl _)))
  have ht := budget_comp_linear f TerminalTour.encNode_complete_field0?_inSpace
  exact (budget_comp_linear (optionElim false ht) (encNode_motion_field0?_inSpace K)).of_enc_eq
    fun k => by
      cases k with
      | motion k =>
        cases k with
        | complete fs => cases fs <;> rfl
        | _ => rfl
      | source => rfl

private theorem index_inSpace (K : ℕ) :
    ComputableInSpace ((seed).idx : Node K → Candidate K) (encNode K) (encCandidate K)
      fun x => (encNode K x).length := by
  let en := encNode K
  let ei := encCandidate K
  have hm := encNode_motion_field0?_inSpace K
  have hidx := TerminalTour.idx_inSpace p rounds N (default : Context m) ports (fun _ => true)
  have hom := encCandidate_motion_inSpace K hidx
  have hom' : ComputableInSpace
      (fun z => Candidate.motion (K := K) ((motionSeed).idx z))
      TerminalTour.encNode ei fun z => (TerminalTour.encNode z).length :=
    hom.weaken ⟨3, fun z => by dsimp only; omega⟩
  have hts := budget_optionGetD [] (encNode_source_field1?_inSpace K)
  have he := encCandidate_entry_inSpace K (budget_headD none hts)
  have he' : ComputableInSpace (fun x => Candidate.entry ((encNode_source_field1? K x).getD []
      |>.headD none)) en ei fun x => (en x).length :=
    he.weaken ⟨3, fun z => by dsimp only [en]; omega⟩
  refine (budget_ite (budget_optionIsSome hm) (budget_comp_linear
    (optionElim (.entry none) hom') hm) he').of_enc_eq ?_
  intro k
  cases k <;> rfl

section IndexedSearch

variable {Par : Type} {encPar : Par ↪ List Bool} (K depth : ℕ) (init : Par → Context m)
  (hinit : ComputableInSpace init encPar encContext fun x => (encPar x).length)
  (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
  (henv : ∀ t, (init t).ValidEnvironment) (hgroup : ∀ t, (init t).ValidGroup)
  (hkind : ∀ t, ∀ r ∈ (init t).row, r.task.kind.depth rounds ≤ depth)

include hinit hN hdepth henv hgroup hkind in
private theorem first_inSpace :
    let e := Tour.encFirstInput encPar (encNode K)
    ComputableInSpace (fun (t, b, k) => search p rounds N ports (init t) b k none)
      e (Tour.encSub (encCandidate K)) fun x => (e x).length := by
  let e1 := encPair encBool (encNode K)
  exact budget_search p rounds N ports depth
    (budget_comp_linear hinit (fst encPar e1)) (snd encPar e1).snd' (snd encPar e1).fst'
    (budget_const none) hN hdepth (fun x => henv x.1) (fun x => hgroup x.1) (fun x => hkind x.1)

include hinit hN hdepth henv hgroup hkind in
private theorem next_inSpace :
    let e := Tour.encNextInput encPar (encNode K) (encCandidate K)
    ComputableInSpace (fun (t, b, k, i) => search p rounds N ports (init t) b k (some i))
      e (Tour.encSub (encCandidate K)) fun x => (e x).length := by
  let e2 := encPair encBool (encPair (encNode K) (encCandidate K))
  have hn := snd encPar e2
  exact budget_search p rounds N ports depth
    (budget_comp_linear hinit (fst encPar e2)) hn.snd'.fst' hn.fst' (budget_optionSome hn.snd'.snd')
    hN hdepth (fun x => henv x.1) (fun x => hgroup x.1) (fun x => hkind x.1)

end IndexedSearch

/-- A control step scans predecessors without materializing the list of terminal records.
It stores only the indexed candidate and sends cursor operations to its caller. -/
theorem view_inSpace {Par : Type} {encPar : Par ↪ List Bool} (K depth : ℕ)
    (init : Par → Context m) (cap : Par → ℕ)
    (hinit : ComputableInSpace init encPar encContext fun x => (encPar x).length)
    (hcap : ComputableInSpace cap encPar encNat fun x => (encPar x).length)
    (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (henv : ∀ t, (init t).ValidEnvironment) (hgroup : ∀ t, (init t).ValidGroup)
    (hkind : ∀ t, ∀ r ∈ (init t).row, r.task.kind.depth rounds ≤ depth) :
    ComputableInSpace
      (fun (t, f, o) =>
        (control (TerminalTour.control p rounds N ports (init t) (fun _ => true))).act (cap t) f o)
      (Tour.encViewInput encPar (encFrame K) (encAnswer K))
      (Tour.encViewOutput (encFrame K) (encQuery K) (encAnswer K))
      fun x => (Tour.encViewInput encPar (encFrame K) (encAnswer K) x).length := by
  let g : Tour.Control (Node K) (Candidate K) (Query K) (Answer K) := seed
  let en := encNode K
  let ei := encCandidate K
  let eb := encAnswer K
  let er := encOption eb
  have hfirst := first_inSpace p rounds N ports K depth init hinit hN hdepth henv hgroup hkind
  have hnext := next_inSpace p rounds N ports K depth init hinit hN hdepth henv hgroup hkind
  have hreq : ComputableInSpace (fun x => Query.pre x.1 x.2) (encPair en ei) (encQuery K)
      fun x => (encPair en ei x).length :=
    (encQuery_pre_inSpace K (fst en ei) (snd en ei)).weaken
    ⟨6, fun _ => by dsimp [en, ei]; omega⟩
  have hup : ComputableInSpace Query.step en (encQuery K) fun x => (en x).length :=
    (encQuery_step_inSpace K (budget_id (enc := en) (.refl _))).weaken
    ⟨3, fun _ => by dsimp [en]; omega⟩
  have hnode := Tour.answerNode_inSpace en
  have h := Tour.actWithCandidates_inSpace g cap
    (fun t b k => search p rounds N ports (init t) b k none)
    (fun t b k i => search p rounds N ports (init t) b k (some i)) (fun _ => g.idx)
    hcap hfirst hnext (mark_inSpace K) (final_inSpace p rounds N ports K)
    (budget_id (enc := eb) (.refl _))
    (budget_comp_linear (index_inSpace p rounds N ports K) (snd encPar en)) hreq
    (budget_comp_linear hnode (snd en (encPair ei er)).snd') hup
    (budget_comp_linear hnode (snd en er))
  refine h.of_enc_eq ?_
  rintro ⟨t, ⟨ph, ctr, tok, k, sub⟩, o⟩
  have hs b (k : Node K) i := search_spec p rounds N ports (init t) b k i hN
  simp only [hs, Option.elim_none, Option.elim_some]
  cases sub with
  | enter | ask | got => rfl
  | exit | up => cases ph <;> rfl

open Cslib.StreamArithmetic in
/-- The scored traversal uses the same source and terminal searches as the unscored controller.
The score callback reads digits at the recovered source cursor. -/
theorem scoredView_inSpace {Par α : Type} {encPar : Par ↪ List Bool} {enc : α ↪ List Bool}
    (F : PairedTimeLayerFamily enc) (a : α) (K depth : ℕ)
    (init : Par → Context m) (moves : Par → PairedRowMotion m K)
    (read : Par → Node K → ℕ → ℕ → Dig) (place cap : Par → ℕ)
    (hinit : ComputableInSpace init encPar encContext fun x => (encPar x).length)
    (hscore : ComputableInSpace (fun x => ScoreWordTour.ControlParams.ofPlace (place x) (cap x))
      encPar ScoreWordTour.encControlParams fun x => (encPar x).length)
    (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (henv : ∀ t, (init t).ValidEnvironment) (hgroup : ∀ t, (init t).ValidGroup)
    (hkind : ∀ t, ∀ r ∈ (init t).row, r.task.kind.depth rounds ≤ depth) :
    let ef := ScoreTerminalTour.encFrame (encNode K) (encCandidate K)
    let eq := ScoreTerminalTour.encRequest (Node K) (Candidate K) (encNode K) (encCandidate K)
    let eb := ScoreTerminalTour.encAnswer (encNode K)
    ComputableInSpace (fun (t, f, o) =>
      let motion := graph p rounds N (init t) (moves t).left (moves t).back F a
      (ScoreTerminalTour.tour motion (place t) (read t)).act (cap t) f o)
      (Tour.encViewInput encPar ef eb) (Tour.encViewOutput ef eq eb)
      fun x => (Tour.encViewInput encPar ef eb x).length := by
  let motion t := graph p rounds N (init t) (moves t).left (moves t).back F a
  let ctl := control (K := K)
    (TerminalTour.control p rounds N F.dIn (default : Context m) (fun _ => true))
  have hfirst := first_inSpace p rounds N F.dIn K depth init hinit hN hdepth henv hgroup hkind
  have hnext := next_inSpace p rounds N F.dIn K depth init hinit hN hdepth henv hgroup hkind
  exact ScoreTerminalTour.view_inSpace motion read place cap ctl hscore (mark_inSpace K)
    (final_inSpace p rounds N F.dIn K) (index_inSpace p rounds N F.dIn K)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hfirst hnext
    (fun t b k => search_spec p rounds N F.dIn (init t) b k none hN)
    (fun t b k i => search_spec p rounds N F.dIn (init t) b k (some i) hN)

end ControlSpace

section Procedure

variable {Par : Type} {encPar : Par ↪ List Bool} (p : EstimatorParams) (rounds N ports K depth : ℕ)
  (init : Par → Context m) (cap : Par → ℕ) (start : Par → Tour.Frame (Node K) (Candidate K))
  (hinit : ComputableInSpace init encPar encContext fun x => (encPar x).length)
  (hcap : ComputableInSpace cap encPar encNat fun x => (encPar x).length)
  (hstart : ComputableInSpace start encPar (encFrame K) fun x => (encPar x).length)
  (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
  (henv : ∀ t, (init t).ValidEnvironment) (hgroup : ∀ t, (init t).ValidGroup)
  (hkind : ∀ t, ∀ r ∈ (init t).row, r.task.kind.depth rounds ≤ depth)

/-- The encoded controller for source and terminal searches. The caller supplies motion
replies and can initialize the same controller for forward, backward and tally searches. -/
noncomputable def rawProc : RawProc encPar (encQuery K) (encAnswer K) (encAnswer K) :=
  Tour.Control.rawProc
    (fun t => control (TerminalTour.control p rounds N ports (init t) (fun _ => true)))
    (fun t => Legal p rounds N ports (init t)) cap start hstart
    (view_inSpace p rounds N ports K depth init cap hinit hcap hN hdepth henv hgroup hkind)

variable {α : Type} {enc : α ↪ List Bool} (F : PairedTimeLayerFamily enc) (a : α)
  (M : Par → PairedRowMotion m K) (t : Par)

local notation "proc" =>
  rawProc p rounds N (PairedTimeLayerFamily.dIn F) K depth init cap start
    hinit hcap hstart hN hdepth henv hgroup hkind

local notation "searchFamily" =>
  (fun u => graph p rounds N (init u) (PairedRowMotion.left (M u)) (PairedRowMotion.back (M u)) F a)
local notation "requestOracle" =>
  oracle p rounds N (init t) (PairedRowMotion.left (M t)) (PairedRowMotion.back (M t)) F a
local notation "height" => (2 * TerminalFrame.stackClock p rounds N (init t) [] + 3)
local notation "sink" => Node.motion (K := K) (TerminalTour.Node.complete [])

include hgroup in
private theorem frame_bound :
    ∃ B, ∀ f, (searchFamily t).toControl.Legal (Legal p rounds N F.dIn (init t)) (cap t) f →
      (encFrame K f).length ≤ B := by
  obtain ⟨C, hC⟩ := saved_charge (m := m) (K := K) p rounds N F
  refine ⟨C * (TerminalFrame.stackClock p rounds N (init t) [] + 1) +
    4 * (encNat (cap t + 1)).length, fun f hf => ?_⟩
  have h := hC a (M t).left (M t).back (M t).left_eq_some_iff (hgroup t)
    (f := f) (q := .nop) ⟨hf, .inl rfl⟩ 0
  omega

include hgroup in
/-- Starting at a marked source that reaches the target, the forward search returns its
reverse position and moves to the target if the column fits the cap. Overflow restores
the original cursor. -/
theorem raw_forward {x : ℕ × Node K} (y : ℕ)
    (hx : Legal p rounds N F.dIn (init t) x.2)
    (hm : (searchFamily t).mark x.2 = true)
    (hr : (searchFamily t).Reach x (y, sink))
    (hs : start t = ⟨.out, cap t + 1, 0, x.2, .exit⟩) :
    ∃ u v, (searchFamily t).marks true height (y, sink) = u ++ x :: v ∧
      (proc).RunsTo t requestOracle ((proc).start t, none) x.1
        (if (u ++ x :: v).length ≤ cap t then (some (.inl v.length), y) else (none, x.1)) := by
  have hsound := graph_sound p rounds N (init t) (M t).left (M t).back F a
    (M t).left_eq_some_iff
  have hb := complete_below p rounds N (init t) (M t).left (M t).back F a y
  have he : (searchFamily t).step (y, sink) = none := rfl
  have hmem := hsound.mem_marks_of_reach (b := true) hx trivial hm hr hb
  obtain ⟨u, v, hmarks⟩ := List.mem_iff_append.mp hmem
  obtain ⟨_, hframe⟩ := frame_bound p rounds N K init cap hgroup F a M t
  have hview := view_inSpace p rounds N F.dIn K depth init cap hinit hcap
    hN hdepth henv hgroup hkind
  have hrun := Tour.Oracle.runsTo_up (tour := searchFamily)
    (P := fun t => Legal p rounds N F.dIn (init t)) (K := cap) (p := t) (start := start)
    (hstart := hstart) (hview := hview)
    (graph_oracle p rounds N (init t) (M t).left (M t).back F a) hframe hsound
    (show Legal p rounds N F.dIn (init t) sink from ⟨init t, rfl⟩) trivial hb he hmarks none
  refine ⟨u, v, hmarks, ?_⟩
  change (proc).RunsTo t requestOracle (start t, none) x.1 _
  rw [hs, ← hmarks]
  have hout (r : Answer K) : (searchFamily t).out r = r := rfl
  simp only [show (searchFamily t).final sink = true from rfl, and_true, hout] at hrun
  exact hrun

include hgroup in
/-- The backward controller returns the source at the supplied reverse position. An
out-of-range token or overflowing column rejects and preserves the target cursor. -/
theorem raw_backward (y tok : ℕ) (htok : tok ≤ cap t)
    (hs : start t = ⟨.chk true, cap t + 1, tok, sink, .enter⟩) :
    let starts := (searchFamily t).marks true height (y, sink)
    (proc).RunsTo t requestOracle ((proc).start t, none) y
      (if starts.length ≤ cap t then
        starts.reverse[tok]?.elim (none, y) (fun x => (some (.inr x.2), x.1))
      else (none, y)) := by
  let starts := (searchFamily t).marks true height (y, sink)
  have ho := graph_oracle p rounds N (init t) (M t).left (M t).back F a
  have hsound := graph_sound p rounds N (init t) (M t).left (M t).back F a
    (M t).left_eq_some_iff
  have hb := complete_below p rounds N (init t) (M t).left (M t).back F a y
  have hz : (searchFamily t).step (y, sink) = none := rfl
  have hp : Legal p rounds N F.dIn (init t) sink := ⟨init t, rfl⟩
  obtain ⟨_, hframe⟩ := frame_bound p rounds N K init cap hgroup F a M t
  have hview := view_inSpace p rounds N F.dIn K depth init cap hinit hcap
    hN hdepth henv hgroup hkind
  change (proc).RunsTo t requestOracle (start t, none) y
    (if starts.length ≤ cap t then
      starts.reverse[tok]?.elim (none, y) (fun x => (some (.inr x.2), x.1))
    else (none, y))
  rw [hs]
  by_cases hk : starts.length ≤ cap t ∧ tok < starts.length
  · let j := starts.length - (tok + 1)
    have hj : j < starts.length := by
      have := hk.2
      dsimp only [j]
      omega
    let x := starts[j]
    let u := starts.take j
    let v := starts.drop (j + 1)
    have hL : starts = u ++ x :: v := by
      change starts = starts.take j ++ starts[j] :: starts.drop (j + 1)
      rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
    have hv : v.length = tok := by
      change (starts.drop (j + 1)).length = tok
      rw [List.length_drop]
      have := hk.2
      dsimp only [j]
      omega
    have hpos : starts.reverse[tok]? = some x := by
      rw [List.getElem?_reverse hk.2]
      change starts[starts.length - 1 - tok]? = some starts[j]
      have he : starts.length - 1 - tok = j := by
        dsimp only [j]
        omega
      rw [he]
      exact List.getElem?_eq_getElem hj
    have hrun := Tour.Oracle.runsTo_down (tour := searchFamily)
      (P := fun t => Legal p rounds N F.dIn (init t)) (K := cap) (p := t) (start := start)
      (hstart := hstart) (hview := hview)
      ho hframe hsound hp trivial hb hz hL hk.1 none
    rw [hv] at hrun
    rw [ite_eq_left hk.1, hpos]
    exact hrun
  · have hfail : cap t < starts.length ∨ starts.length ≤ tok := by omega
    have hrun := Tour.Oracle.runsTo_down_none (tour := searchFamily)
      (P := fun t => Legal p rounds N F.dIn (init t)) (K := cap) (p := t) (start := start)
      (hstart := hstart) (hview := hview)
      ho hframe hsound hp trivial hb hz htok hfail none
    split
    · have hnone : starts.reverse[tok]? = none := List.getElem?_eq_none (by
        rw [List.length_reverse]
        exact hfail.resolve_left (by omega))
      rwa [hnone]
    · exact hrun

/-- Count the marked sources up to the cap and restore the target cursor. -/
theorem raw_tally (y : ℕ) (hs : start t = ⟨.tally, cap t + 1, 0, sink, .enter⟩) :
    let starts := (searchFamily t).marks true height (y, sink)
    (proc).RunsTo t requestOracle ((proc).start t, none) y
      (some (.inl (min (cap t) starts.length)), y) := by
  obtain ⟨_, hframe⟩ := frame_bound p rounds N K init cap hgroup F a M t
  have hview := view_inSpace p rounds N F.dIn K depth init cap hinit hcap
    hN hdepth henv hgroup hkind
  have hrun := Tour.Oracle.runsTo_tally (tour := searchFamily)
    (P := fun t => Legal p rounds N F.dIn (init t)) (K := cap) (p := t) (start := start)
    (hstart := hstart) (hview := hview)
    (graph_oracle p rounds N (init t) (M t).left (M t).back F a) hframe
    (graph_sound p rounds N (init t) (M t).left (M t).back F a (M t).left_eq_some_iff)
    (show Legal p rounds N F.dIn (init t) sink from ⟨init t, rfl⟩) trivial
    (complete_below p rounds N (init t) (M t).left (M t).back F a y)
    (show (searchFamily t).step (y, sink) = none from rfl) none
  change (proc).RunsTo t requestOracle (start t, none) y _
  rw [hs]
  exact hrun

end Procedure

section ScoredTally

open Cslib.StreamArithmetic

/-- A scored request carries a source-tour node and either a source or score predecessor index. -/
abbrev encScoredQuery (K : ℕ) :=
  ScoreTerminalTour.encRequest (Node K) (Candidate K) (encNode K) (encCandidate K)

/-- A score tally reply is rejection, a binary count, or the next scored node. -/
abbrev encScoredAnswer (K : ℕ) := ScoreTerminalTour.encAnswer (encNode K)

variable {Par α : Type} {encPar : Par ↪ List Bool} {enc : α ↪ List Bool}
  (F : PairedTimeLayerFamily enc) (a : α) (p : EstimatorParams) (rounds N K depth : ℕ)
  (init : Par → Context m) (moves : Par → PairedRowMotion m K)
  (read : Par → Node K → ℕ → ℕ → Dig) (place cap : Par → ℕ)
  (hinit : ComputableInSpace init encPar encContext fun x => (encPar x).length)
  (hplace : ComputableInSpace place encPar encNat fun x => (encPar x).length)
  (hplaceBound : place ≼ fun x => (encPar x).length)
  (hcap : ComputableInSpace cap encPar encNat fun x => (encPar x).length)
  (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
  (henv : ∀ t, (init t).ValidEnvironment) (hgroup : ∀ t, (init t).ValidGroup)
  (hkind : ∀ t, ∀ r ∈ (init t).row, r.task.kind.depth rounds ≤ depth)

local notation "motionFamily" =>
  (fun t => graph p rounds N (init t) (PairedRowMotion.left (moves t))
    (PairedRowMotion.back (moves t)) F a)
local notation "sink" => Node.motion (K := K) (TerminalTour.Node.complete [])

/-- Start a scored source tally at the completed target. Movement and digit reads are
requests to the evaluator, while candidate enumeration is performed by the view. -/
noncomputable def scoredTallyProc :
    RawProc encPar (encScoredQuery K) (encScoredAnswer K) (encScoredAnswer K) :=
  ScoreTerminalTour.tallyProc motionFamily read place cap
    (fun t => Legal p rounds N F.dIn (init t)) (fun _ => sink)
    hcap (budget_const sink) (scoredView_inSpace p rounds N F a K depth init moves read place cap
      hinit (ScoreWordTour.budget_controlParams hplace hplaceBound hcap)
      hN hdepth henv hgroup hkind)

/-- The scored source tally returns the capped bucket count and restores the shared word and
cursor. Its marks are exactly the recovered starts with the queried rounded word. -/
theorem scoredTally_runsTo (t : Par) (word y : ℕ) :
    let k := scoredTallyProc F a p rounds N K depth init moves read place cap
      hinit hplace hplaceBound hcap hN hdepth henv hgroup hkind
    let scored := ScoreTerminalTour.tour (motionFamily t) (place t) (read t)
    let height := 2 * TerminalFrame.stackClock p rounds N (init t) [] + 3 + (2 * (place t + 5) + 2)
    k.RunsTo t (ScoreTerminalTour.reply (motionFamily t) (place t) (read t)
      (oracle p rounds N (init t) (moves t).left (moves t).back F a))
      (k.start t, none) (word, y)
      (some (.inl (min (cap t) (scored.marks true height ((word, y), .motion sink)).length)),
        (word, y)) := by
  obtain ⟨C, hC⟩ := motion_register_bounds (m := m) (K := K) p rounds N F
  have hb := hC (hgroup t) a (moves t).left (moves t).back
  let B := C * (TerminalFrame.stackClock p rounds N (init t) [] + 1)
  have hn := fun k hk => (hb k hk).1
  have hi := fun k hk => (hb k hk).2
  have hview := scoredView_inSpace p rounds N F a K depth init moves read place cap
    hinit (ScoreWordTour.budget_controlParams hplace hplaceBound hcap) hN hdepth henv hgroup hkind
  exact ScoreTerminalTour.tallyProc_runsTo (encK := encNode K) (encI := encCandidate K)
    motionFamily read place cap (fun t => Legal p rounds N F.dIn (init t)) (fun _ => sink)
    hcap (budget_const sink) hview
    (graph_sound p rounds N (init t) (moves t).left (moves t).back F a (moves t).left_eq_some_iff)
    (graph_oracle p rounds N (init t) (moves t).left (moves t).back F a)
    (show Legal p rounds N F.dIn (init t) sink from ⟨init t, rfl⟩) trivial
    (complete_below p rounds N (init t) (moves t).left (moves t).back F a y) rfl
    (fun _ hf => ScoreTerminalTour.frame_length_le (motionFamily t) (place t) (read t)
      (encNode K) (encCandidate K) hf B B hn hi)

end ScoredTally

end SourceTour

private def exactMode (m : ℕ) : Request K → Option Bool
  | .kept (.inr (.inr _)) => some false
  | .visit (.inr i) => if (DescriptorTerminal.kindAt m i).isNone then some true else none
  | _ => none

private theorem exactMode_inSpace (m K : ℕ) :
    ComputableInSpace (exactMode m) (encRequest K) (encOption encBool)
      (fun q => (encRequest K q).length) := by
  let e := encOption encBool
  have hk := sumElim (budget_const (encIn := encOption encNat) (encB := e) none)
    (sumElim (budget_const (encIn := encNat) none) (budget_const (encIn := encNat) (some false)))
  have ht := budget_ite (budget_boolNot (budget_optionIsSome (DescriptorTerminal.kindAt_inSpace m)))
    (budget_const (encB := e) (some true)) (budget_const none)
  have hv := sumElim (budget_const (encIn := encNat) none) ht
  have hc := sumElim (budget_const (encIn := encFinite CandidateEqRequest) none) hv
  have hp := sumElim (budget_const (encIn := encDescriptorRepRequest) none) hc
  have hr := sumElim (budget_const (encIn := encDescriptorRetentionRequest) none) hp
  have hd := sumElim (budget_const (encIn := encFinite (DescriptorTerminal.Request K)) none)
    (sumElim (budget_const (encIn := encFinite (RowAction K)) none) hr)
  refine (budget_comp_linear (sumElim hk hd)
    (requestRepr_inSpace K)).of_enc_eq ?_
  rintro (q | q | a | q | q | q | r)
  · rcases q with q | q | q <;> rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · cases r with
    | inl => rfl
    | inr i =>
      let κ := DescriptorTerminal.kindAt m i
      change e (if κ.isNone then some true else none) =
        e (if !κ.isSome then some true else none)
      cases κ <;> rfl

/-- The cursor is a field representative, and the memory encodes a typed catalytic state. -/
def RegistersValid (modulus B n : ℕ) (s : ℕ × VertexMemory) : Prop :=
  s.1 < modulus ∧ ∃ T : VertexCatState B n, s.2 = VertexMemory.ofState T

/-- The store cost is linear in the field width and in the catalytic registers. -/
theorem RegistersValid.length_le {modulus B n : ℕ} {s : ℕ × VertexMemory}
    (h : RegistersValid modulus B n s) :
    (encPair encNat encVertexMemory s).length ≤
      2 * (encNat modulus).length + 12 * vertexCatBits B n + 21 := by
  obtain ⟨cursor, memory⟩ := s
  obtain ⟨hcursor, T, rfl⟩ := h
  have hfirst : (encNat cursor).length ≤ (encNat modulus).length :=
    length_encNat_mono hcursor.le
  have hmemory := length_encVertexMemory_le T
  rw [length_encPair]
  change 2 * (encNat cursor).length + 1 + (encVertexMemory (VertexMemory.ofState T)).length ≤ _
  omega

section ExactLeaf

variable {α : Type} {encA : α ↪ List Bool} (F : PairedTimeLayerFamily encA)
  (m l K N b ηBits rounds depth : ℕ) (p : EstimatorParams) (init : α → Context m)
  (hdepth : 20 + 8 * rounds ≤ depth)
  (henv : ∀ a, (init a).ValidEnvironment) (hgroup : ∀ a, (init a).ValidGroup)
  (hkind : ∀ a, ∀ r ∈ (init a).row, r.task.kind.depth rounds ≤ depth)

/-- Interpret a numbered exact descriptor in the reconstructed row. A successful visit
passes through the pending endpoint maps before returning. A missing row, a rejected
edge, or a request for another leaf leaves the cursor at its original source. -/
noncomputable def exactLeaf (v : (Stack m l K N b ηBits × ℕ) × α) :
    DescriptorTerminal.Reply K × ℕ :=
  let ((stack, x), a) := v
  let c := ProcSystem.reconstruct init (fun c q => c.step p rounds N q) (stack, a)
  if (exactMode m stack.1).isSome then
    c.row.elim (terminal false, x) fun row =>
      let root : ReplayRoot m rounds depth := ⟨init a, henv a, hgroup a, hkind a⟩
      let r := DescriptorTour.guardedExactTerminal F a p N
        (ReplayRoot.step p (N := N) hdepth) (fun q => !q.keepsScope)
        (fun (c, q) => c.val.endpointCheck p rounds N q)
        (stack, root) (row.leafContext c) row.query.ordinal x
      (terminal r.1, r.2)
  else (terminal false, x)

private theorem exactLeaf_cursor_lt (stack : Stack m l K N b ηBits)
    (a : α) {x : ℕ} (hx : x < (init a).modulus) :
    (exactLeaf F m l K N b ηBits rounds depth p init hdepth henv hgroup hkind
      ((stack, x), a)).2 < (init a).modulus := by
  let c := ProcSystem.reconstruct init (fun c q => c.step p rounds N q) (stack, a)
  have hm : c.modulus = (init a).modulus := Context.modulus_reconstruct p rounds N init a
    stack.1 stack.2
  have hcx : x < c.modulus := hm.symm ▸ hx
  simp only [exactLeaf]
  split
  · change (c.row.elim (terminal (K := K) false, x) _).2 < (init a).modulus
    cases hc : c.row with
    | none => simpa only [hc, Option.elim_none] using hx
    | some row =>
      simp only [Option.elim_some, ← hm]
      exact DescriptorTour.guardedExactTerminal_bounds F a p N _ _ _ _ _ row.query.ordinal hcx
  · exact hx

private theorem exactLeaf_map_frames (stack : Stack m l K N b ηBits) (x : ℕ) (a : α) :
    exactLeaf F m l K N b ηBits rounds depth p init hdepth henv hgroup hkind
      (((stack.1, stack.2.map fun (q, _) => (q, none)), x), a) =
    exactLeaf F m l K N b ηBits rounds depth p init hdepth henv hgroup hkind
      ((stack, x), a) := by
  rcases stack with ⟨q, waiting⟩
  let Z := Option (Σ k, (controller m l K N b ηBits k).Z)
  let root : ReplayRoot m rounds depth := ⟨init a, henv a, hgroup a, hkind a⟩
  let step := ReplayRoot.step p (m := m) (N := N) (K := K) hdepth
  let stop := fun req : Request K => !req.keepsScope
  let check := fun v : ReplayRoot m rounds depth × Request K =>
    v.1.val.endpointCheck p rounds N v.2
  have hguard (c : DescriptorTour.LeafContext m) (i : ℕ) :
      DescriptorTour.guardedExactTerminal F a p N step stop check
          ((q, waiting.map fun (r, _) => (r, (none : Z))), root) c i x =
        DescriptorTour.guardedExactTerminal F a p N step stop check ((q, waiting), root) c i x :=
    DescriptorTour.guardedExactTerminal_map_frames F a p N (fun _ : Z => (none : Z))
      step stop check root q waiting c i x
  dsimp only [step, stop, check, root] at hguard
  simp only [exactLeaf, ProcSystem.reconstruct_map_frames (fun _ => none), hguard]

/-- The forward exact leaf reconstructs row parameters and checks pending endpoint maps
in the common space of the encoded stack, cursor, and read-only input. -/
theorem exactLeaf_inSpace (hN : 0 < N)
    (hinit : ComputableInSpace init encA encContext fun a => Nat.log2 (encA a).length) :
    ComputableInSpace (exactLeaf F m l K N b ηBits rounds depth p init hdepth henv hgroup hkind)
      (encPair (encLeafInput m l K N b ηBits encNat) encA)
      (encPair (encFinite (DescriptorTerminal.Reply K)) encNat)
      (fun v => (encLeafInput m l K N b ηBits encNat v.1).length + Nat.log2 (encA v.2).length) := by
  let e := encLeafInput m l K N b ηBits encNat
  let E := encPair e encA
  let S := fun v : (Stack m l K N b ηBits × ℕ) × α => (e v.1).length + Nat.log2 (encA v.2).length
  have hcover : CoversContext e encA S := .refl _
  have hinput : (fun v : (Stack m l K N b ηBits × ℕ) × α => Nat.log2 (encA v.2).length) ≼ S :=
    .of_le fun _ => Nat.le_add_left _ _
  have regs := budget_registers hcover
  have hpar := budget_let (S := fun a => Nat.log2 (encA a).length) regs.fst'
    (reconstruct_inSpace m l K N b ηBits rounds p encA init hinit (.refl _) depth hN hdepth
      henv hgroup hkind) hcover hinput
  let rootEnc := encReplayRoot m rounds depth
  have hr : ComputableInSpace (fun v : (Stack m l K N b ηBits × ℕ) × α =>
      (⟨init v.2, henv v.2, hgroup v.2, hkind v.2⟩ : ReplayRoot m rounds depth))
      E rootEnc S := (budget_ofInput hinit hcover hinput).of_enc_eq fun _ => rfl
  have hrp := rootReplay_inSpace m l K N b ηBits rounds depth p hN hdepth
  have hstop := budget_boolNot (keepsScope_inSpace K)
  have hc := (endpointCheck_inSpace (K := K) (m := m) p rounds N).of_encIn_eq
    (encIn' := encPair rootEnc (encRequest K))
    (fun s : ReplayRoot m rounds depth × Request K => (s.1.val, s.2)) (fun _ => rfl)
  have hguard := DescriptorTour.guardedExactTerminal_inSpace F p N hrp hstop hc
  have hor := encContext_row_budget hpar
  have hrow := budget_optionGetD (emptyRow m) hor
  have hreg := budget_prod (budget_leafContext hpar hrow)
    (budget_prod (encKeptVisitInput_ordinal_budget (encRow_query_budget hrow)) regs.snd')
  have hrun := budget_let (S := fun a => Nat.log2 (encA a).length)
    (budget_prod hreg (budget_prod regs.fst' hr)) hguard hcover hinput
  have hnumber := budget_optionIsSome (budget_comp_linear (exactMode_inSpace m K) regs.fst'.fst')
  have hvalid := budget_boolAnd hnumber (budget_optionIsSome hor)
  have hbit := budget_finite (encC := encFinite (DescriptorTerminal.Reply K)) terminal hrun.fst'
  have hresult := budget_prod hbit hrun.snd'
  refine (budget_ite hvalid hresult
    (budget_prod (budget_const (terminal (K := K) false)) regs.snd')).of_enc_eq ?_
  rintro ⟨⟨stack, x⟩, a⟩
  cases hq : exactMode m stack.1 <;>
    cases hc : (ProcSystem.reconstruct init (fun c q => c.step p rounds N q) (stack, a)).row <;>
      simp [exactLeaf, hq, hc]

/-- Apply a candidate action to an accepted exact endpoint. The exact leaf resolves the
pending endpoint maps first. The operation retains only the original cursor and updated memory. -/
noncomputable def exactVisitLeaf (w : VertexWidths) (action : CandidateEndpointAction)
    (v : (Stack m l K N b ηBits × ℕ × VertexMemory) × α) : Reply K × ℕ × VertexMemory :=
  let ((stack, x, memory), a) := v
  let leaf := exactLeaf F m l K N b ηBits rounds depth p init hdepth henv hgroup hkind
    ((stack, x), a)
  if replyBit leaf.1 then
    let update := action.runNative w leaf.2 memory
    (comparisonReply update.1, x, update.2)
  else (comparisonReply (false, 0), x, memory)

/-- A restoring exact visit and its catalytic operation fit the common register budget. -/
theorem exactVisitLeaf_inSpace {β : Type} {encB : β ↪ List Bool} {V : β × α → ℕ}
    (hN : 0 < N)
    (hinit : ComputableInSpace init encA encContext fun a => Nat.log2 (encA a).length)
    {w : β × α → VertexWidths} {action : β × α → CandidateEndpointAction}
    {s : β × α → Stack m l K N b ηBits × ℕ × VertexMemory}
    (hcover : CoversContext encB encA V)
    (hinput : (fun z : β × α => Nat.log2 (encA z.2).length) ≼ V)
    (hw : ComputableInSpace w (encPair encB encA) encVertexWidths V)
    (hwidth : (fun z => (w z).size) ≼ V)
    (hact : ComputableInSpace action (encPair encB encA) (encFinite CandidateEndpointAction) V)
    (hs : ComputableInSpace s (encPair encB encA) (encLeafInput m l K N b ηBits
      (encPair encNat encVertexMemory)) V) :
    ComputableInSpace (fun z =>
      exactVisitLeaf F m l K N b ηBits rounds depth p init hdepth henv hgroup hkind
        (w z) (action z) (s z, z.2)) (encPair encB encA)
      (encPair (encReply K) (encPair encNat encVertexMemory)) V := by
  let e := encLeafInput m l K N b ηBits encNat
  have hr : ComputableInSpace (fun z => ((s z).1, (s z).2.1)) (encPair encB encA) e V :=
    budget_prod hs.fst' hs.snd'.fst'
  have hl := budget_let (S := fun a => Nat.log2 (encA a).length) hr
    (exactLeaf_inSpace F m l K N b ηBits rounds depth p init hdepth henv hgroup hkind
      hN hinit) hcover hinput
  have hb := budget_finite (encC := encBool) replyBit hl.fst'
  have hm := hs.snd'.snd'
  have hu := budget_candidateEndpointAction hw hact hl.snd' hm hwidth
  have hreply := budget_comp_linear (comparisonReply_space K) hu.fst'
  refine (budget_ite hb (budget_prod hreply (budget_prod hs.snd'.fst' hu.snd'))
    (budget_prod (budget_const (comparisonReply (K := K) (false, 0))) hs.snd')).of_enc_eq ?_
  intro z
  obtain ⟨stack, x, memory⟩ := s z
  simp only [exactVisitLeaf]

private theorem exactVisitLeaf_valid (a : α) (stack : Stack m l K N b ηBits)
    (action : CandidateEndpointAction) {B n : ℕ} {s : ℕ × VertexMemory}
    (hs : RegistersValid (init a).modulus B n s) :
    RegistersValid (init a).modulus B n
      (exactVisitLeaf F m l K N b ηBits rounds depth p init hdepth henv hgroup hkind
        (vertexWidths B n) action ((stack, s), a)).2 := by
  rcases s with ⟨x, memory⟩
  obtain ⟨hx, T, rfl⟩ := hs
  dsimp only [exactVisitLeaf]
  split
  · rw [CandidateEndpointAction.runNative_ofState]
    exact ⟨hx, _, rfl⟩
  · exact ⟨hx, T, rfl⟩

end ExactLeaf

private def requestLocalOp : Request K → Option DescriptorTerminal.LocalOp
  | .descriptor q => q.localOp
  | _ => none

private theorem requestLocalOp_inSpace (K : ℕ) :
    ComputableInSpace requestLocalOp (encRequest K)
      (encOption (encFinite DescriptorTerminal.LocalOp)) (fun q => (encRequest K q).length) :=
  let hd := of_finite (encIn := encFinite (DescriptorTerminal.Request K))
    (encB := encOption (encFinite DescriptorTerminal.LocalOp)) DescriptorTerminal.Request.localOp
  (budget_comp_linear (sumElim (budget_const (encIn := encKeptMotionRequest) none)
    (sumElim hd (budget_const (encIn := encRowOrCandidate K) none)))
    (requestRepr_inSpace K)).of_enc_eq (fun q => by cases q <;> rfl)

private def Request.isProductMotion : Request K → Bool
  | .descriptor q => q.productMotion.isSome
  | _ => false

private theorem productMotion_inSpace (K : ℕ) :
    ComputableInSpace (Request.isProductMotion (K := K)) (encRequest K) encBool
      (fun q => (encRequest K q).length) :=
  let h := of_finite (encIn := encFinite (DescriptorTerminal.Request K)) (encB := encBool)
    (fun q => q.productMotion.isSome)
  (budget_comp_linear (sumElim (budget_const (encIn := encKeptMotionRequest) false)
    (sumElim h (budget_const (encIn := encRowOrCandidate K) false)))
    (requestRepr_inSpace K)).of_enc_eq (fun q => by cases q <;> rfl)

private def Invocation.rejectProductMotion (i : Invocation m K) : Bool :=
  i.request.isProductMotion && i.base.row.isNone

private theorem rejectProductMotion_inSpace (m K : ℕ) :
    ComputableInSpace (Invocation.rejectProductMotion (m := m) (K := K))
      (encInvocation m K) encBool (fun i => (encInvocation m K i).length) := by
  let hi := budget_id (enc := encInvocation m K) (.refl _)
  let hq := budget_comp_linear (productMotion_inSpace K) (encInvocation_request_budget m K hi)
  let hr := encContext_row_budget (encInvocation_base_budget m K hi)
  exact budget_boolAnd hq ((budget_boolNot (budget_optionIsSome hr)).of_enc_eq fun i => by
    cases i.base.row <;> rfl)

/-- Inter-stage no-ops for the retained-list, retention and representative scans. -/
def Request.isNoop : Request K → Bool
  | .kept (.inl q) => q.isNone
  | .retention (.inr q) => q.isNone
  | .candidate q => q.isNone
  | .compare .noop => true
  | _ => false

private theorem noopRequest_inSpace (K : ℕ) :
    ComputableInSpace Request.isNoop (encRequest K) encBool (fun q => (encRequest K q).length) := by
  have hk := sumElim (encE := encBool)
    (optionElim (encA := encNat) true (budget_const false))
    (budget_const (encIn := encSum encNat encNat) false)
  have hr := sumElim (encE := encBool) (budget_const (encIn := encUnit) false)
    (optionElim (encA := Proc.encBoundPos) true (budget_const false))
  have hp := optionElim (encE := encBool)
    (encA := encSum encNat Proc.encBoundPos) true (budget_const false)
  have he := of_finite (encIn := encFinite CandidateEqRequest) (encB := encBool)
    (fun q => match q with
      | .noop => true
      | _ => false)
  have hv := sumElim he (budget_const (encIn := encVisitRoute) false)
  have hc := sumElim hr (sumElim hp hv)
  refine (budget_comp_linear (sumElim hk
    (sumElim (budget_const (encIn := encFinite (DescriptorTerminal.Request K)) false)
      (sumElim (budget_const (encIn := encFinite (RowAction K)) false) hc)))
    (requestRepr_inSpace K)).of_enc_eq ?_
  rintro (q | q | a | q | q | q | route)
  · rcases q with r | ij
    · cases r <;> rfl
    · rfl
  · rfl
  · rfl
  · rcases q with u | r
    · rfl
    · cases r <;> rfl
  · cases q <;> rfl
  · cases q <;> rfl
  · rfl

/-- Run a local descriptor operation from the reconstructed row, or reject if it is missing. -/
def Context.localResult (p : EstimatorParams) (rounds N : ℕ) (c : Context m)
    (op : DescriptorTerminal.LocalOp) (x : ℕ) : Bool × ℕ :=
  c.row.elim (false, x) fun row =>
    DescriptorTerminal.localResult (Desc.ofNat m N row.slack row.query.ordinal)
      {p with roof := c.roof} row.task rounds N row.query.budget row.slack c.modulus
      row.environment op x

private theorem Context.localResult_cursor_lt (p : EstimatorParams) (rounds N : ℕ)
    (c : Context m) (op : DescriptorTerminal.LocalOp) {x : ℕ} (hx : x < c.modulus) :
    (c.localResult p rounds N op x).2 < c.modulus := by
  cases hr : c.row with
  | none => simpa only [Context.localResult, hr, Option.elim_none] using hx
  | some row =>
    simp only [Context.localResult, hr, Option.elim_some]
    exact DescriptorTerminal.localResult_cursor_lt _ _ _ _ _ _ _ _ _ _ hx

/-- A local request uses the caller's row and has exactly the recursive controller's
local oracle behavior, for any implementations of the child operations. -/
theorem Context.localResult_eq_oracle (p : EstimatorParams) (rounds N : ℕ) (c : Context m)
    {q : DescriptorTerminal.Request K} {op : DescriptorTerminal.LocalOp} {r : Row m}
    (hq : q.localOp = some op) (hr : c.row = some r)
    (left : RowCallData m → ℕ → Option (Fin K × ℕ))
    (advance : RowCallData m → DescEndpointMap m → ℕ → Bool × ℕ)
    (undo : RowCallData m → Fin K → ℕ → ℕ) (x : ℕ) :
    let D := Desc.ofNat m N r.slack r.query.ordinal
    let result := (c.step p rounds N (.descriptor q)).localResult p rounds N op x
    ((.inr (.inl result.1) : DescriptorTerminal.Reply K), result.2) =
      DescriptorTerminal.oracle D {p with roof := c.roof} r.task rounds N r.query.budget
        r.slack c.modulus r.environment left advance undo q x := by
  simp only [step, Request.onReplay, replay, replayDescriptor, entersChild_of_local hq,
    Bool.false_eq_true,
    ↓reduceIte, localResult, hr, Option.elim_some]
  exact (DescriptorTerminal.oracle_local _ _ _ rounds N _ _ _ _
    left advance undo hq x).symm

private theorem budget_contextLocalResult {α : Type} {enc : α ↪ List Bool} {B : α → ℕ}
    (p : EstimatorParams) (rounds N : ℕ) {ctx : α → Context m}
    {op : α → DescriptorTerminal.LocalOp} {x : α → ℕ}
    (hc : ComputableInSpace ctx enc encContext B)
    (hop : ComputableInSpace op enc (encFinite DescriptorTerminal.LocalOp) B)
    (hx : ComputableInSpace x enc encNat B) :
    ComputableInSpace (fun a => (ctx a).localResult p rounds N (op a) (x a)) enc encCopyMove B := by
  have ho := encContext_row_budget hc
  have hr := budget_optionGetD (emptyRow m) ho
  have hl := budget_leafContext hc hr
  have hd := DescriptorTour.encLeafContext_slack_budget hl
  have hs := hd.length_le
  simp only [encUnary_apply, List.length_replicate] at hs
  have hδ := budget_unaryToNat hd
  have hD := budget_descOfNat m (budget_const N) hδ
    (encKeptVisitInput_ordinal_budget (encRow_query_budget hr))
  have hlocal := DescriptorTerminal.budget_localResult p rounds N hop hD
    (DescriptorTour.encLeafContext_task_budget hl) (DescriptorTour.encLeafContext_clock_budget hl)
    hδ hs (DescriptorTour.encLeafContext_modulus_budget hl)
    (DescriptorTour.encLeafContext_environment_budget hl) hx
    (DescriptorTour.encLeafContext_roof_budget hl)
  refine (budget_ite (budget_optionIsSome ho) hlocal
    (budget_prod (budget_const false) hx)).of_enc_eq fun a => ?_
  cases he : (ctx a).row <;> simp [Context.localResult, Row.leafContext, he]

/-- A reader receives the reconstructed invocation, then the binary cursor and memory. -/
noncomputable abbrev encReadRegisters (m K : ℕ) : Invocation m K × ℕ × VertexMemory ↪ List Bool :=
  encPair (encInvocation m K) (encPair encNat encVertexMemory)

/-- Run kept selections and recursive terminal descriptors on a common stack. An exact
candidate visit performs the active action at its mapped endpoint and preserves the cursor.
Local descriptor operations leave shared memory alone. The caller supplies the remaining
digit and paired-row operations. -/
noncomputable def system {α : Type} (m l K N b ηBits rounds : ℕ) (p : EstimatorParams)
    (encA : α ↪ List Bool) (F : PairedTimeLayerFamily encA) (widths : α → VertexWidths)
    (hw : ComputableInSpace widths encA encVertexWidths fun a => Nat.log2 (encA a).length)
    (hwidth : (fun a => (widths a).size) ≼ fun a => Nat.log2 (encA a).length)
    (init : α → Context m)
    (hinit : ComputableInSpace init encA encContext fun a => Nat.log2 (encA a).length)
    (depth : ℕ) (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (henv : ∀ a, (init a).ValidEnvironment) (hgroup : ∀ a, (init a).ValidGroup)
    (hkind : ∀ a, ∀ r ∈ (init a).row, r.task.kind.depth rounds ≤ depth)
    (read : (Invocation m K × ℕ × VertexMemory) × α → Reply K × ℕ × VertexMemory)
    (hread : ComputableInSpace read
      (encPair (encReadRegisters m K) encA) (encPair (encReply K) (encPair encNat encVertexMemory))
      fun s => (encReadRegisters m K s.1).length + Nat.log2 (encA s.2).length) :
    ProcSystem encA (encInvocation m K) (encRequest K) (encReply K)
      (encPair encNat encVertexMemory) :=
  let replay : Stack m l K N b ηBits × α → Context m :=
    ProcSystem.reconstruct init (fun c q => c.step p rounds N q)
  let inv : Stack m l K N b ηBits × α → Invocation m K := Invocation.reconstruct p rounds init
  let hReplay := reconstruct_inSpace m l K N b ηBits rounds p encA init hinit (.refl _)
    depth hN hdepth henv hgroup hkind
  let hinv := invocation_inSpace m l K N b ηBits rounds p encA init hReplay
  { κ := Kind
    finite := inferInstance
    kind := kind m
    proc := fun k => ((contextProc m l K N b ηBits k).comap
      Invocation.context (invocationContext_inSpace m K)).raw
    par := inv
    leaf := fun v =>
      let ((stack, x, memory), a) := v
      match exactMode m stack.1 with
      | some true =>
        exactVisitLeaf F m l K N b ηBits rounds depth p init hdepth henv hgroup hkind
          (widths a) (scopeAction stack) v
      | some false =>
        let r := exactLeaf F m l K N b ηBits rounds depth p init hdepth henv hgroup hkind
          ((stack, x), a)
        (.inl r.1, r.2, memory)
      | none =>
        if stack.1.isNoop then (.inl (terminal false), x, memory)
        else (requestLocalOp stack.1).elim
          (let call := inv (stack, a)
          if call.rejectRetentionRead b ηBits then (.inr (toDig 0), x, memory)
          else if call.rejectProductMotion then
            (descriptorVisitReply (.inr (.inl false)), x, memory)
          else read ((call, x, memory), a)) fun op =>
            let r := (replay (stack, a)).localResult p rounds N op x
            (.inl (.inr (.inl r.1)), r.2, memory)
    kind_space := kind_inSpace m K
    par_space := hinv
    leaf_space := by
      let encR := encLeafInput m l K N b ηBits (encPair encNat encVertexMemory)
      let S (v : (Stack m l K N b ηBits × ℕ × VertexMemory) × α) :=
        (encR v.1).length + Nat.log2 (encA v.2).length
      have hcover : CoversContext encR encA S := .refl _
      have hinput : (fun v => Nat.log2 (encA v.2).length) ≼ S :=
        .of_le fun _ => Nat.le_add_left _ _
      have regs := budget_registers hcover
      have hmode := budget_comp_linear (exactMode_inSpace m K) regs.fst'.fst'
      have he := budget_let (S := fun a => Nat.log2 (encA a).length)
        (budget_prod regs.fst' regs.snd'.fst')
        (exactLeaf_inSpace F m l K N b ηBits rounds depth p init hdepth henv hgroup hkind hN hinit)
        hcover hinput
      have hop := budget_comp_linear (requestLocalOp_inSpace K) regs.fst'.fst'
      have hpar := budget_let (S := fun a => Nat.log2 (encA a).length)
        regs.fst' hReplay hcover hinput
      have hlocal := budget_contextLocalResult p rounds N hpar
        (budget_optionGetD .singleRestore hop) regs.snd'.fst'
      let er := encFinite (DescriptorTerminal.Reply K)
      have hb := budget_finite (encC := er)
        (fun b => .inr (.inl b) : Bool → DescriptorTerminal.Reply K) hlocal.fst'
      have hi := budget_let (S := fun a => Nat.log2 (encA a).length)
        regs.fst' hinv hcover hinput
      have hcallback := budget_let (S := fun a => Nat.log2 (encA a).length)
        (budget_prod hi regs.snd') hread hcover hinput
      have hpaired := budget_ite (budget_comp_linear (rejectProductMotion_inSpace m K) hi)
        (budget_prod (budget_const (encB := encReply K)
          (descriptorVisitReply (.inr (.inl false)))) regs.snd') hcallback
      have hdigit := budget_ite (budget_comp_linear (rejectRetentionRead_inSpace m K b ηBits) hi)
        (budget_prod (budget_const (encB := encReply K) (.inr (toDig 0))) regs.snd') hpaired
      have hother := budget_ite (budget_optionIsSome hop)
        (budget_prod (budget_sumInl (encC := encDig) hb)
          (budget_prod hlocal.snd' regs.snd'.snd')) hdigit
      have hnoop := budget_comp_linear (noopRequest_inSpace K) regs.fst'.fst'
      have hdefault := budget_prod (budget_const (encB := encReply K) (.inl (terminal false)))
        regs.snd'
      have hmove := budget_prod (budget_sumInl (encC := encDig) he.fst')
        (budget_prod he.snd' regs.snd'.snd')
      have hact := budget_comp_linear (scopeAction_inSpace m l K N b ηBits) regs.fst'
      have hvisit := exactVisitLeaf_inSpace F m l K N b ηBits rounds depth p init
        hdepth henv hgroup hkind hN hinit hcover hinput (budget_ofInput hw hcover hinput)
        (hwidth.comp Prod.snd |>.trans hinput) hact regs
      have hrestore := budget_ite (budget_optionGetD false hmode) hvisit hmove
      refine (budget_ite (budget_optionIsSome hmode) hrestore (budget_ite hnoop hdefault hother))
        |>.of_enc_eq ?_
      rintro ⟨⟨stack, x, memory⟩, a⟩
      cases hq : exactMode m stack.1 with
      | none =>
        cases hn : stack.1.isNoop <;> cases ho : requestLocalOp stack.1 <;>
          simp [hq, hn, ho, replay, inv]
      | some restore => cases restore <;> simp [hq] }

section FrameCharge

variable {α : Type} {encA : α ↪ List Bool} (F : PairedTimeLayerFamily encA)
  (m l K N b ηBits rounds : ℕ) (p : EstimatorParams) (widths : α → VertexWidths)
  (hw : ComputableInSpace widths encA encVertexWidths fun a => Nat.log2 (encA a).length)
  (hwidth : (fun a => (widths a).size) ≼ fun a => Nat.log2 (encA a).length)
  (init : α → Context m)
  (hinit : ComputableInSpace init encA encContext fun a => Nat.log2 (encA a).length)
  (depth : ℕ) (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
  (henv : ∀ a, (init a).ValidEnvironment) (hgroup : ∀ a, (init a).ValidGroup)
  (hkind : ∀ a, ∀ r ∈ (init a).row, r.task.kind.depth rounds ≤ depth)
  (read : (Invocation m K × ℕ × VertexMemory) × α → Reply K × ℕ × VertexMemory)
  (hread : ComputableInSpace read
    (encPair (encReadRegisters m K) encA) (encPair (encReply K) (encPair encNat encVertexMemory))
    fun s => (encReadRegisters m K s.1).length + Nat.log2 (encA s.2).length)

local notation "P" =>
  system m l K N b ηBits rounds p encA F widths hw hwidth init hinit depth hN hdepth
    henv hgroup hkind read hread

/-- Starting a candidate comparison preserves the replayed row. The subsequent
comparison phases choose the endpoints. -/
theorem system_candidate_base (a : α) (pair : ℕ × ℕ) (waiting : List (P).Frame) :
    ((P).par ((.candidate (some (.inr pair)), waiting), a)).base =
      ((P).par ((.row .enter, waiting), a)).base := by
  rfl

/-- The native exact and local descriptor leaves preserve the field cursor and typed
catalytic memory. The remaining supplied operations must preserve the same invariant. -/
theorem system_leaf_valid (a : α) (B n : ℕ) (hw' : widths a = vertexWidths B n)
    (hreadValid : ∀ (i : Invocation m K) (s : ℕ × VertexMemory),
      RegistersValid (init a).modulus B n s →
        RegistersValid (init a).modulus B n (read ((i, s), a)).2)
    (stack : Request K × List (P).Frame) {s : ℕ × VertexMemory}
    (hs : RegistersValid (init a).modulus B n s) :
    RegistersValid (init a).modulus B n ((P).leaf ((stack, s), a)).2 := by
  change Stack m l K N b ηBits at stack
  obtain ⟨q, waiting⟩ := stack
  obtain ⟨x, memory⟩ := s
  cases hm : exactMode m q with
  | none =>
    simp only [system, hm]
    split
    · exact hs
    · cases requestLocalOp q with
      | none =>
        simp only [Option.elim_none]
        split
        · exact hs
        · split
          · exact hs
          · exact hreadValid (Invocation.reconstruct p rounds init ((q, waiting), a)) (x, memory) hs
      | some op =>
        let c := ProcSystem.reconstruct init (fun c q' => c.step p rounds N q') ((q, waiting), a)
        have hmod : c.modulus = (init a).modulus :=
          Context.modulus_reconstruct p rounds N init a q waiting
        have hx := Context.localResult_cursor_lt p rounds N c op (hmod.symm ▸ hs.1)
        exact ⟨hmod ▸ hx, hs.2⟩
  | some restore =>
    cases restore
    · simp only [system, hm]
      exact ⟨exactLeaf_cursor_lt F m l K N b ηBits rounds depth p init hdepth
        henv hgroup hkind (q, waiting) a hs.1, hs.2⟩
    · simp only [system, hm, hw']
      exact exactVisitLeaf_valid F m l K N b ηBits rounds depth p init hdepth henv hgroup hkind
        a (q, waiting) (scopeAction (q, waiting)) hs

/-- The forward leaf and its supplied reader depend on the invocation and shared registers. -/
theorem system_leaf_reconstruct
    (stack : Request K × List (P).Frame) (x : ℕ) (memory : VertexMemory) (a : α) :
    let i := (P).par (stack, a)
    (P).leaf ((stack, x, memory), a) =
      (P).leaf (((i.request, i.waiting.map fun req => (req, none)), x, memory), a) := by
  change Stack m l K N b ηBits at stack
  change (P).leaf ((stack, x, memory), a) =
    (P).leaf (((Invocation.reconstruct p rounds init (stack, a)).requestStack, x, memory), a)
  rw [Invocation.reconstruct_requestStack]
  obtain ⟨active, waiting⟩ := stack
  cases hm : exactMode m active with
  | none =>
    simp only [system, hm]
    rw [ProcSystem.reconstruct_map_frames (fun _ => none)]
    split
    · rfl
    · cases requestLocalOp active
      · rw [Invocation.reconstruct_map_frames p rounds init a (active, waiting)]
      · rfl
  | some restore =>
    have he := exactLeaf_map_frames F m l K N b ηBits rounds depth p init hdepth
      henv hgroup hkind (active, waiting) x a
    cases restore
    · simp only [system, hm, he]
    · simp only [system, hm, exactVisitLeaf, scopeAction_map_frames, he]

/-- A digit request saved by the retention controller reaches its reader with the
reconstructed invocation and original shared registers. -/
theorem system_retention_read (a : α) (parent : (P).Frame) (waiting : List (P).Frame)
    (hk : kind m parent.1 = some .retain) {z : (controller m l K N b ηBits .retain).Z}
    (operand place : ℕ)
    (hs : (controller m l K N b ηBits .retain).Saves
      ((P).par ((parent.1, waiting), a)).context z (.retention (.inr (some (operand, place)))))
    (s : ℕ × VertexMemory) :
    let stack := (.retention (.inr (some (operand, place))), parent :: waiting)
    (P).leaf ((stack, s), a) = read (((P).par (stack, a), s), a) := by
  change Request K × Option (Σ k, (controller m l K N b ηBits k).Z) at parent
  change List (Request K × Option (Σ k, (controller m l K N b ηBits k).Z)) at waiting
  obtain ⟨x, memory⟩ := s
  let req : Request K := .retention (.inr (some (operand, place)))
  have he := Invocation.reconstruct_cons p rounds init a req parent waiting
  have hguard : Invocation.rejectRetentionRead b ηBits
      (Invocation.reconstruct p rounds init ((req, parent :: waiting), a)) = false := by
    rw [he]
    exact retention_step_accepted p rounds N hk hs
  dsimp only [req] at hguard
  simp only [system, exactMode, Request.isNoop, requestLocalOp, Option.elim_none,
    Option.isNone_some, Bool.false_eq_true, ↓reduceIte, Invocation.rejectProductMotion,
    Invocation.reconstruct, Request.isProductMotion, Bool.false_and]
  exact ite_eq_right fun h => Bool.noConfusion (hguard.symm.trans h)

/-- A suspended forward controller pays from the incoming request and the current group's
slack. The charge includes the actual encoded frame, its stack delimiter, and twice the
outgoing request length for its next suspension. -/
private theorem system_frame_charge :
    ∃ C : ℕ, ∀ {i : Invocation m K} {q : KeptVisitInput} {k : (P).κ}
      {z : ((P).proc k).Z} {req : Request K},
      i.context.query = some q → q.producingGroup < groups q.budget →
      ((P).proc k).Saves i z req →
      ((P).encFrame (i.request, some ⟨k, z⟩)).length + 1 + 2 * (encRequest K req).length ≤
        2 * (encRequest K i.request).length + C * q.slack := by
  let cost := fun k : Kind => (controller_local_charge m l K N b ηBits k).choose
  let C := (Finset.univ : Finset Kind).sup cost
  refine ⟨2 * C + (2 * Nat.card Kind + 4), fun {i q k z req} hq hg hs => ?_⟩
  change Kind at k
  have hk : cost k ≤ C := Finset.le_sup (f := cost) (Finset.mem_univ k)
  have hlocal := ((controller_local_charge m l K N b ηBits k).choose_spec hq hg
    (show (controller m l K N b ηBits k).Saves i.context z req from hs)).trans
      (Nat.mul_le_mul_right q.slack hk)
  have htag := (length_encFinite_lt k).le
  have hconst := Nat.le_mul_of_pos_right (2 * Nat.card Kind + 4) q.slack_pos
  have hf : ((P).encFrame (i.request, some ⟨k, z⟩)).length =
      2 * (encRequest K i.request).length + 2 * (encFinite Kind k).length +
        ((controller m l K N b ηBits k).enc z).length + 3 :=
    (P).length_encFrame_some i.request k z
  rw [hf, Nat.add_mul, Nat.mul_assoc]
  change 2 * (encRequest K i.request).length + 2 * (encFinite Kind k).length +
      ((controller m l K N b ηBits k).enc z).length + 3 + 1 + 2 * (encRequest K req).length ≤ _
  omega

/-- The active invocation reserves space for the request it will save, plus the
remaining slack charges of its call chain. -/
def Invocation.need {m K : ℕ} (i : Invocation m K) (charge : ℕ) : ℕ :=
  2 * (encRequest K i.request).length + charge * i.rank

/-- Every suspended forward call decreases the reconstructed rank and pays for its full
encoded frame and stack delimiter from the decrease in available space. This includes
same-group catalytic phases, earlier groups, and lower-budget descriptor reads. -/
theorem system_call_charge :
    ∃ C : ℕ, ∀ {i : Invocation m K} {k : (P).κ}
      {z : ((P).proc k).Z} {req : Request K},
      i.base.ValidGroup → (P).kind i.request = some k → ((P).proc k).Saves i z req →
      (i.step p rounds N req).rank < i.rank ∧
      ((P).encFrame (i.request, some ⟨k, z⟩)).length + 1 + (i.step p rounds N req).need C ≤
        i.need C := by
  obtain ⟨C, hC⟩ := system_frame_charge F m l K N b ηBits rounds p widths hw hwidth init hinit
    depth hN hdepth henv hgroup hkind read hread
  refine ⟨C, fun {i k z req} hvalid hk hs => ?_⟩
  change Kind at k
  have hsave : (controller m l K N b ηBits k).Saves i.context z req := hs
  obtain ⟨q, hq⟩ := controller_saves_query hsave
  obtain ⟨root, hr, hb, hg⟩ := Invocation.query_base hq
  have hgroup' : q.producingGroup < groups q.budget := by
    simpa only [hb, hg] using hvalid root (Option.mem_def.mpr hr)
  have hroute := controller_calls hq hsave
  have hdrop : q.slack + (i.step p rounds N req).rank ≤ i.rank :=
    Invocation.slack_add_rankAt_step_le p rounds N (liftTier := id) (fun _ _ h => h)
      hvalid hq hk hroute
  have hcharge := hC hq hgroup' hs
  have hslack := q.slack_pos
  have hpay := Nat.mul_le_mul_left C hdrop
  rw [Nat.mul_add] at hpay
  refine ⟨by omega, ?_⟩
  simp only [Invocation.need]
  change
    ((P).encFrame (i.request, some ⟨k, z⟩)).length + 1 +
      (2 * (encRequest K req).length + C * (i.step p rounds N req).rank) ≤ _
  omega

/-- Give the forward stack its evaluator meaning. The leaf reader preserves the chosen
shared-register invariant. The root's available space bounds the whole stack, with one
delimiter bit for an unstarted frame. -/
noncomputable def systemMeaning (a : α) (Inv : ℕ × VertexMemory → Prop) (capacity live : ℕ)
    (hlive : ∀ s, Inv s → (encPair encNat encVertexMemory s).length ≤ live)
    (hInv : ∀ (i : Invocation m K) s, i.base.ValidGroup → kind m i.request = none → Inv s →
      Inv ((P).leaf (((i.request, i.waiting.map fun req => (req, none)), s), a)).2) :
    (P).Meaning a := by
  let sys := (P)
  let charge := system_call_charge F m l K N b ηBits rounds p widths hw hwidth init hinit
    depth hN hdepth henv hgroup hkind read hread
  let C := charge.choose
  have hreplay (q : Request K) (f : sys.Frame) (stack : List sys.Frame) :
      sys.par ((q, f :: stack), a) = (sys.par ((f.1, stack), a)).step p rounds N q :=
    Invocation.reconstruct_cons p rounds init a q f stack
  refine {
    step := Invocation.step p rounds N
    kind := fun i => kind m i.request
    leaf := fun i s => sys.leaf (((i.request, i.waiting.map fun req => (req, none)), s), a)
    Legal := fun i => i.base.ValidGroup ∧ i.need C ≤ capacity
    rank := Invocation.rank
    need := (·.need C)
    Inv := Inv
    W := max (capacity + 1) live
    par_cons := hreplay
    kind_eq := fun _ _ _ => rfl
    leaf_eq := ?_
    leaf_inv := fun _ _ hlegal hk hs => hInv _ _ hlegal.1 hk hs
    state_le := fun s hs => (hlive s hs).trans (Nat.le_max_right ..)
    entry_le := ?_
    call := ?_ }
  · intro q stack s _ _ _
    exact system_leaf_reconstruct F m l K N b ηBits rounds p widths hw hwidth init hinit depth
      hN hdepth henv hgroup hkind read hread (q, stack) s.1 s.2 a
  · intro q stack hlegal
    have hb : 2 * (encRequest K q).length + C * (sys.par ((q, stack), a)).rank ≤ capacity :=
      hlegal.2
    have hf : (sys.encFrame (q, none)).length = 2 * (encRequest K q).length + 1 := by
      change (encPair (encRequest K) (encOption sys.encZ) (q, none)).length = _
      rw [length_encPair, encOption_none]
      rfl
    exact (show (sys.encFrame (q, none)).length ≤ capacity + 1 by omega).trans
      (Nat.le_max_left ..)
  · intro q stack k z req hlegal hk hs
    let i := sys.par ((q, stack), a)
    have hvalid : i.base.ValidGroup := hlegal.1
    have hi : i.need C ≤ capacity := hlegal.2
    obtain ⟨hrank, hcost⟩ := charge.choose_spec (i := i) hvalid hk hs
    have hcost' : (sys.encFrame (q, some ⟨k, z⟩)).length + 1 +
        (i.step p rounds N req).need C ≤ i.need C := hcost
    have hnew : (i.step p rounds N req).base.ValidGroup :=
      i.base.validGroup_step p rounds N req hvalid
    have hchild : (i.step p rounds N req).need C ≤ capacity := by omega
    have hframe : (sys.encFrame (q, some ⟨k, z⟩)).length ≤ capacity := by omega
    exact ⟨⟨hnew, hchild⟩, hrank,
      hframe.trans ((Nat.le_add_right ..).trans (Nat.le_max_left ..)), hcost'⟩

/-- The forward controllers have finite scripts under any leaf interpretation. Once the
root and registers satisfy the meaning's invariants, the common evaluator runs to its value. -/
theorem system_calls_of_meaning (a : α) (X : (P).Meaning a)
    (q : Request K) (waiting : List (P).Frame) (s : ℕ × VertexMemory)
    (hq : X.Legal ((P).par ((q, waiting), a))) (hs : X.Inv s) :
    Calls (P).body (P).encFrame (encPair encNat encVertexMemory) a X.W waiting
      (((q, none), none), s) (X.need ((P).par ((q, waiting), a)))
      (X.value ((P).par ((q, waiting), a)) s) := by
  refine X.calls (fun i _ k _ registers _ => ?_) q waiting hq hs
  change Kind at k
  let controller := (contextProc m l K N b ηBits k).comap Invocation.context
    (invocationContext_inSpace m K)
  exact ⟨_, controller.runsTo_raw i (fun req => X.value (X.step i req)) registers⟩

end FrameCharge

namespace ContributionStack

open Cslib.StreamArithmetic (encNumReq zeroDig NumNode NumCtx)

/-- Local coordinates of a contribution. The candidate, clock and group come from the
forward request trace. -/
structure Call where
  /-- The signal being read. -/
  signal : Fin 2
  /-- The number of the summand. -/
  descriptor : ℕ
  /-- The output digit place. -/
  place : ℕ

/-- Frame the finite signal and binary descriptor index, then the binary digit place. -/
enc_structure encCall : Call where
  signal : (encFinite (Fin 2)), descriptor : encNat, place : encNat

open Cslib.StreamArithmetic.NumExpr

/-- Fixed numeric expressions used by the row evaluator. -/
inductive RowExprProgram where
  /-- Full size for the rank, or half size for the comparison and update. -/
  | size (half : Bool)
  /-- Exact threshold for the update, or buffered cutoff for retention. -/
  | threshold (buffered : Bool)
  /-- The next default in four times the input unit. -/
  | quarterDefault
  /-- The updated entry coordinate before the clamp. -/
  | entry (signal : Fin 2)
  deriving DecidableEq, Fintype

namespace RowExprProgram

/-- The operand labels of the selected expression. -/
@[expose] def Operand : RowExprProgram → Type
  | .size _ => Fin 2
  | .threshold _ => RetentionCutoffInput
  | .quarterDefault => DefaultDigitInput
  | .entry _ => EntryUpdateInput

/-- The signed-digit expression used by this row operation. -/
@[expose] def expr : (p : RowExprProgram) → Cslib.StreamArithmetic.NumExpr p.Operand
  | .size half => retentionSizeExpr half
  | .threshold false => retentionThresholdExpr
  | .threshold true => retentionCutoffExpr
  | .quarterDefault => defaultQuarterExpr
  | .entry _ => entryUpdateExpr

/-- The finite program tag and a valid node of that program. -/
abbrev Node := Σ p : RowExprProgram, p.expr.ScheduledNode

noncomputable instance (p : RowExprProgram) : Fintype p.expr.ScheduledNode := Fintype.ofFinite _
noncomputable instance : DecidableEq Node := Classical.decEq _

/-- Entry node of the selected program. -/
@[expose] def root (p : RowExprProgram) : Node :=
  ⟨p, ⟨.main p.expr, p.expr.main_mem_nodes⟩⟩

/-- Each row program enters the numeric scheduler at an operation. -/
theorem root_nonleaf (p : RowExprProgram) : p.root.2.val.leaf? = none := by
  cases p with
  | size half => exact retentionSizeExpr_nonleaf half
  | threshold buffered => cases buffered <;> rfl
  | quarterDefault => rfl
  | entry signal => rfl

private theorem shape (p : RowExprProgram) : p.expr.NoReciprocal ∧ p.expr.height < 32 := by
  cases p with
  | size half => exact retentionSizeExpr_shape half
  | threshold buffered =>
    cases buffered
    · exact retentionThresholdExpr_shape
    · exact retentionCutoffExpr_shape
  | quarterDefault => exact defaultQuarterExpr_shape
  | entry _ => exact entryUpdateExpr_shape

/-- Size and entry-update reads require a selected candidate. -/
@[expose] def needsCandidate : RowExprProgram → Bool
  | .size _ | .entry _ => true
  | .threshold _ | .quarterDefault => false

end RowExprProgram

/-- Extra digit places needed by a threshold-rank operand's full-size expression. -/
@[expose] def rankSizeReserve (threshold : Bool) : ℕ :=
  if threshold then (retentionSizeExpr false).height * (retentionSizeExpr false).gapBound else 0

/-- The extra places a program needs for its own arithmetic at the root. -/
@[expose] def RowExprProgram.depthBudget (p : RowExprProgram) : ℕ :=
  p.expr.height * gapBound p.expr

private def thresholdRankReserve : ℕ := 4 + rankSizeReserve true

private def exactThresholdBudget : ℕ :=
  (RowExprProgram.threshold false).depthBudget + thresholdRankReserve

private def defaultOperandReserve : ℕ :=
  max exactThresholdBudget 4

/-- Extra digit places reserved for programs called by the expression's leaves. -/
def RowExprProgram.reserve : RowExprProgram → ℕ
  | .size _ => 0
  | .threshold _ => thresholdRankReserve
  | .quarterDefault => defaultOperandReserve
  | .entry _ =>
    max (RowExprProgram.size true).depthBudget
      (max exactThresholdBudget
        (RowExprProgram.quarterDefault.depthBudget + defaultOperandReserve))

/-- A rank read reserves the descriptor sum width, its caller's lookahead, and the
numeric depth of a full-size operand. Set `lookahead` to four for the scan and zero
for a decoded operand. -/
abbrev rankReadBound (m l N rate : ℕ) (threshold : Bool)
    (lookahead place slack : ℕ) : Prop :=
  place + lookahead + rankSizeReserve threshold + (descriptorSumWidth m l N slack + 8) ≤
    rate * slack

private theorem rankReadBound_place {m l N rate lookahead place slack : ℕ} {threshold : Bool}
    (h : rankReadBound m l N rate threshold lookahead place slack) : place ≤ rate * slack :=
  (Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans h))

private theorem rankReadBound_operand {m l N rate place slack t : ℕ} {threshold : Bool}
    (h : rankReadBound m l N rate threshold 4 place slack) (ht : t ≤ place + 4) :
    rankReadBound m l N rate threshold 0 t slack := by
  unfold rankReadBound at h ⊢
  omega

/-- The operation of a signal read at one candidate. -/
inductive RowReadKind where
  /-- Read the input to the current group, before clamping. -/
  | input
  /-- Sum the current group's descriptor contributions. -/
  | increment
  /-- Resolve and read the clamped entry at the same endpoint in the preceding group. -/
  | previousEntry
  /-- Resolve a retained ordinal before evaluating its unscaled update. -/
  | resolveUpdate
  /-- Read the threshold rank or the rank of the first coordinates. -/
  | groupRank (threshold : Bool)
  /-- Evaluate one node of a fixed row expression. -/
  | expression (node : RowExprProgram.Node)
  /-- Read the floor when true or the previous default when false. -/
  | thresholdInput (floor : Bool)
  /-- Return the constant zero digit for an absent signal. -/
  | zero
  deriving DecidableEq, Fintype

/-- The signal and digit place of a row read. -/
structure RowSignalRead where
  /-- The requested signal. -/
  signal : Fin 2
  /-- The requested digit place. -/
  place : ℕ

/-- Frame the finite signal before the binary digit place. -/
enc_structure encRowSignalRead : RowSignalRead where
  signal : (encFinite (Fin 2)), place : encNat

/-- The operation performed after replaying a raw candidate address. -/
inductive RawRowReadKind where
  /-- Read the group's input at the candidate. -/
  | input
  /-- Read the unscaled update at the candidate. -/
  | update
  /-- Read the guarded rank operand at the candidate. -/
  | rankOperand (threshold : Bool)
  deriving DecidableEq, Fintype

/-- A raw candidate address in the current group. -/
structure RawRowAddress where
  /-- Which operation reads the raw candidate. -/
  kind : RawRowReadKind
  /-- Index in the list of raw candidates. -/
  index : ℕ
  deriving DecidableEq

/-- Frame the finite operation before the binary candidate index. -/
enc_structure encRawRowAddress : RawRowAddress where
  kind : (encFinite RawRowReadKind), index : encNat

/-- A row read selects a controller, a preceding-group clamped entry, or a current-group
raw candidate. The clamped address carries a retained ordinal, or `none` for the default. -/
abbrev RowReadTarget := RowReadKind ⊕ (Option ℕ ⊕ RawRowAddress)

/-- Tag the finite controller separately from the two binary address formats. -/
abbrev encRowReadTarget : RowReadTarget ↪ List Bool :=
  encSum (encFinite RowReadKind) (encSum (encOption encNat) encRawRowAddress)

/-- Frame the row read's target before the signal and digit place. -/
abbrev encRowReadCall := encPair encRowReadTarget encRowSignalRead

/-- Start one contribution or row read, or address a forward or operand call. -/
abbrev Route (K : ℕ) :=
  (Request K ⊕ Option (Bool × ℕ)) ⊕ (Call ⊕ (RowReadTarget × RowSignalRead))

/-- Tag a single descriptor separately from a row read. -/
abbrev encArithmeticCall := encSum encCall encRowReadCall

/-- Tag the forward and operand calls on the left and the arithmetic calls on the right. -/
abbrev encRoute (K : ℕ) : Route K ↪ List Bool :=
  encSum (encContributionRequest K) encArithmeticCall

/-- The guarded retention comparison reads the half-size stream or the buffered cutoff,
both in twice the input unit. -/
@[expose] def retentionProgram (cutoff : Bool) : RowExprProgram :=
  if cutoff then .threshold true else .size true

private def expressionRootReserve (p : RowExprProgram) : ℕ :=
  p.expr.height * gapBound p.expr + p.reserve

/-- The extra rate needed after a clamped digit request to pay for shifting, numeric
evaluation, and the input streams of either update program. The constant 19 covers
the clamp's 11 digit places and the input reader's 8 digit places. -/
def clampedUpdateOverhead (m l N : ℕ) : ℕ :=
  3 + descriptorSumWidth m l N 1 + 19 +
    max (expressionRootReserve .quarterDefault) (expressionRootReserve (.entry 0))

/-- If the clamp's caller reserves the update overhead, every digit requested by the
shift-and-clamp procedure fits the selected update expression's budget. -/
theorem clampedUpdateOverhead_admits (m l N rate readRate : ℕ) (defaultValue : Bool)
    (signal : Fin 2) {d t j : ℕ}
    (hd : 0 < d) (ht : t ≤ readRate * d)
    (hj : j ≤ t + 3 * d + (if defaultValue then 3 else 7) + 4)
    (hrate : readRate + clampedUpdateOverhead m l N ≤ rate) :
    let p : RowExprProgram := if defaultValue then .quarterDefault else .entry signal
    j + p.root.2.val.depth * gapBound p.expr +
      (descriptorSumWidth m l N d + 8 + p.reserve) ≤ rate * d := by
  let p : RowExprProgram := if defaultValue then .quarterDefault else .entry signal
  let extra := max (expressionRootReserve .quarterDefault) (expressionRootReserve (.entry 0))
  have hr : expressionRootReserve p ≤ extra := by
    cases defaultValue
    · exact Nat.le_max_right ..
    · exact Nat.le_max_left ..
  have hw : descriptorSumWidth m l N d ≤ descriptorSumWidth m l N 1 * d := by
    unfold descriptorSumWidth
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have hc : 19 + extra ≤ (19 + extra) * d := Nat.le_mul_of_pos_right _ hd
  have hbudget := Nat.mul_le_mul_right d hrate
  change (readRate + (3 + descriptorSumWidth m l N 1 + 19 + extra)) * d ≤ rate * d at hbudget
  simp only [Nat.add_mul] at hbudget hc
  change j + p.expr.height * gapBound p.expr +
    (descriptorSumWidth m l N d + 8 + p.reserve) ≤ rate * d
  dsimp only [expressionRootReserve] at hr
  split at hj <;> omega

/-- A sufficient digit budget per unit of slack for both expressions of the retention test. -/
def retentionExpressionRate (m l N b ηBits : ℕ) : ℕ :=
  retentionPlace (b + 2) 6 ηBits 1 + descriptorSumWidth m l N 1 + 8 +
    max (expressionRootReserve (retentionProgram false))
      (expressionRootReserve (retentionProgram true))

/-- The guarded comparison's last digit fits in either operand's expression budget. -/
theorem retentionExpressionRate_admits (m l N b ηBits rate : ℕ) (cutoff : Bool)
    {d t : ℕ} (hd : 0 < d) (ht : t ≤ retentionPlace (b + 2) 6 ηBits d)
    (hrate : retentionExpressionRate m l N b ηBits ≤ rate) :
    let p := retentionProgram cutoff
    t + p.root.2.val.depth * gapBound p.expr +
      (descriptorSumWidth m l N d + 8 + p.reserve) ≤ rate * d := by
  let p := retentionProgram cutoff
  let reserve := max (expressionRootReserve (retentionProgram false))
    (expressionRootReserve (retentionProgram true))
  have hr : expressionRootReserve p ≤ reserve := by
    cases cutoff
    · exact Nat.le_max_left ..
    · exact Nat.le_max_right ..
  have hp : retentionPlace (b + 2) 6 ηBits d ≤ retentionPlace (b + 2) 6 ηBits 1 * d := by
    let fixed := b + 2 + ηBits + 6
    change fixed + 16 * d ≤ (fixed + 16) * d
    rw [Nat.add_mul]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hd) _
  have hw : descriptorSumWidth m l N d ≤ descriptorSumWidth m l N 1 * d := by
    unfold descriptorSumWidth
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have hc : 8 + reserve ≤ (8 + reserve) * d := Nat.le_mul_of_pos_right _ hd
  have hbudget := Nat.mul_le_mul_right d hrate
  change (retentionPlace (b + 2) 6 ηBits 1 + descriptorSumWidth m l N 1 + 8 + reserve) * d ≤
    rate * d at hbudget
  simp only [Nat.add_mul] at hbudget hc
  change t + p.expr.height * gapBound p.expr +
    (descriptorSumWidth m l N d + 8 + p.reserve) ≤ rate * d
  dsimp only [expressionRootReserve] at hr
  omega

/-- Request an operand of the retention comparison at a binary digit place. -/
def retentionExpressionRoute (cutoff : Bool) (place : ℕ) : Route K :=
  .inr (.inr (.inl (.expression (retentionProgram cutoff).root), ⟨0, place⟩))

private theorem budget_retentionExpressionRoute {γ : Type} {enc : γ ↪ List Bool}
    {S : γ → ℕ} {cutoff : γ → Bool} {place : γ → ℕ}
    (hc : ComputableInSpace cutoff enc encBool S)
    (ht : ComputableInSpace place enc encNat S) :
    ComputableInSpace (fun x => retentionExpressionRoute (K := K) (cutoff x) (place x))
      enc (encRoute K) S :=
  let mode := budget_finite (encC := encFinite RowReadKind)
    (fun f => RowReadKind.expression (retentionProgram f).root) hc
  let target := budget_sumInl (encC := encSum (encOption encNat) encRawRowAddress) mode
  let payload := encRowSignalRead_mk_budget (budget_const 0) ht
  budget_sumInr (encB := encContributionRequest K)
    (budget_sumInr (encB := encCall) (budget_prod target payload))

private def forwardRoute (req : Request K) : Route K :=
  match req.retentionDigit with
  | some (operand, place) =>
    if operand ≤ 1 then retentionExpressionRoute (operand == 1) place else .inl (.inl req)
  | none => .inl (.inl req)

private theorem forwardRoute_space (K : ℕ) :
    ComputableInSpace (forwardRoute (K := K)) (encRequest K) (encRoute K)
      fun q => (encRequest K q).length := by
  let h := retentionDigit_inSpace K
  let pair := budget_optionGetD (0, 0) h
  have hc := budget_natLe pair.fst' (budget_const 1)
  have hcutoff := budget_boolNot (budget_natLt pair.fst' (budget_const 1))
  let right := budget_retentionExpressionRoute (K := K) hcutoff pair.snd'
  let left := budget_sumInl (encC := encArithmeticCall) (budget_sumInl (encC := encNumReq)
    (budget_id (enc := encRequest K) (.refl _)))
  refine (budget_ite (budget_boolAnd (budget_optionIsSome h) hc) right left).of_enc_eq ?_
  intro q
  cases hq : q.retentionDigit with
  | none => simp [forwardRoute, hq]
  | some pair =>
    obtain ⟨i, t⟩ := pair
    by_cases h : i ≤ 1
    · have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl <;> simp [forwardRoute, hq]
    · simp [forwardRoute, hq, h]

private theorem forwardRoute_cases (r : Request K) :
    forwardRoute r = .inl (.inl r) ∨ ∃ operand place, operand ≤ 1 ∧
      r = .retention (.inr (some (operand, place))) ∧
      forwardRoute r = retentionExpressionRoute (operand == 1) place := by
  cases r with
  | retention q =>
    rcases q with _ | _ | ⟨operand, place⟩
    · exact .inl rfl
    · exact .inl rfl
    · by_cases h : operand ≤ 1
      · exact .inr ⟨operand, place, h, rfl, by simp [forwardRoute, Request.retentionDigit, h]⟩
      · exact .inl (by simp [forwardRoute, Request.retentionDigit, h])
  | _ => exact .inl rfl

private theorem forwardRoute_length (r : Request K) :
    (encRoute K (forwardRoute r)).length ≤ (encRequest K r).length +
      (2 * Nat.card RowReadKind + 2 * Nat.card (Fin 2) + 6) := by
  rcases forwardRoute_cases r with h | ⟨operand, place, _, rfl, h⟩
  · rw [h]
    change (encRequest K r).length + 2 ≤ _
    omega
  · rw [h]
    let mode := RowReadKind.expression (retentionProgram (operand == 1)).root
    have hm := (length_encFinite_lt mode).le
    have hν := (length_encFinite_lt (0 : Fin 2)).le
    have hplace : (encNat place).length ≤
        (encRequest K (.retention (.inr (some (operand, place))))).length := by
      change (encNat place).length ≤
        (encRequestRepr K (.inr (.inr (.inr (.inl (.inr (some (operand, place)))))))).length
      simp only [encRequestRepr, encRowOrCandidate, encCandidateRequest,
        encDescriptorRetentionRequest, encRetentionRequest, Proc.encBoundPos, encSum_inl,
        encSum_inr, encOption_some, List.length_cons, length_encPair]
      omega
    change (encRowReadCall (.inl mode, ⟨0, place⟩)).length + 1 + 1 ≤ _
    dsimp only [encRowReadCall]
    simp only [length_encPair, encRowSignalRead_apply, encRowReadTarget, encSum_inl,
      List.length_cons]
    omega

private def Route.forward : Route K → Option (Request K)
  | .inl (.inl r) => some r
  | _ => none

private theorem forward_inSpace (K : ℕ) :
    ComputableInSpace (Route.forward (K := K)) (encRoute K) (encOption (encRequest K))
      fun r => (encRoute K r).length :=
  (sumElim (sumElim (budget_optionSome (budget_id (.refl _))) (budget_const none))
    (budget_const none)).of_enc_eq fun q => by rcases q with (r | r) | r <;> rfl

private def previousStep (ordinal : Option ℕ) : Request K :=
  .kept (.inr (.inl (ordinal.getD 0)))

private theorem Context.row_previousStep (p : EstimatorParams) (rounds N K : ℕ)
    (c : Context m) {r : Row m} (hr : c.row = some r) (hpos : 0 < r.query.producingGroup)
    (ordinal : Option ℕ) :
    (c.step p rounds N (previousStep (K := K) ordinal)).row =
      some {r with query := keptMotionContext r.query (.inr (.inl (ordinal.getD 0)))} := by
  simp [hr, previousStep, Context.step, Request.onReplay, Context.replay,
    Context.replayKept, Row.kept, earlierList, hpos.ne']

private theorem previousStep_space (K : ℕ) :
    ComputableInSpace (previousStep (K := K)) (encOption encNat) (encRequest K)
      fun q => (encOption encNat q).length := by
  have hn := budget_optionGetD 0 (budget_id (enc := encOption encNat) (.refl _))
  have hk := budget_sumInr (encB := encOption encNat) (budget_sumInl (encC := encNat) hn)
  have h := budget_sumInl
    (encC := encSum (encFinite (DescriptorTerminal.Request K)) (encRowOrCandidate K)) hk
  exact h.of_enc_eq fun _ => rfl

private def rawInputStep (index : ℕ) : Request K :=
  .kept (.inl (some index))

/-- A single-group ordinal scan uses the ordinary retention request for each raw
candidate and the kept-list no-op between tests. -/
def keepProbe (r : Option ℕ) : Route K :=
  .inl (.inl (.kept (.inl r)))

private theorem keepProbe_space (K : ℕ) :
    ComputableInSpace (keepProbe (K := K)) (encOption encNat) (encRoute K)
      fun r => (encOption encNat r).length := by
  have h : ComputableInSpace (fun r : Option ℕ => Request.kept (K := K) (.inl r))
      (encOption encNat) (encRequest K) fun r => (encOption encNat r).length :=
    (budget_sumInl (encC := encSum (encFinite (DescriptorTerminal.Request K)) (encRowOrCandidate K))
      (budget_sumInl (encC := encSum encNat encNat)
        (budget_id (enc := encOption encNat) (.refl _)))).of_enc_eq fun _ => rfl
  exact (budget_comp_linear (forwardRoute_space K) h).of_enc_eq fun _ => rfl

private noncomputable def keptScanOnStack {Par : Type} {e : Par ↪ List Bool} (K : ℕ)
    (scan : Proc e (encOption encNat) encBool (encOption encNat)) :
    Proc e (encRoute K) (encReply K) (encOption encNat) :=
  let send (p : Par × Option ℕ) := keepProbe (K := K) p.2
  let sendSpace := budget_comp_linear (keepProbe_space K) (snd e (encOption encNat))
  (scan.mapAsk send sendSpace).mapAns boolReply (boolReply_space K)

/-- Read one group's retention tests through the shared evaluator's ordinary route.
The enclosing ordinal request supplies the group's clock and raw scan limit. -/
noncomputable def ordinalRetentionProc (m walk K N : ℕ) :
    Proc encKeptVisitInput (encRoute K) (encReply K) (encOption encNat) :=
  keptScanOnStack K (descriptorKeptOrdinalProc m walk K N)

/-- The single-group scan uses the shared retention bits and returns the raw
candidate's ordinal, leaving both shared registers alone. -/
theorem run_ordinalRetentionProc {S : Type} (m walk K N : ℕ) (q : KeptVisitInput)
    (read : Route K → S → Reply K × S) (s : S) (keep : ℕ → Bool)
    (hn : (read (keepProbe none) s).2 = s)
    (hkeep : ∀ i < descriptorCandidateCount m walk K N (groups q.budget) q.producingGroup,
      read (keepProbe (some i)) s = (.inl (.inr (.inr (keep i))), s)) :
    ((ordinalRetentionProc m walk K N).script q).run read s =
      (if q.validCandidate m walk K N then Proc.trueOrdinal keep q.ordinal else none, s) := by
  rw [ordinalRetentionProc, keptScanOnStack, Proc.run_mapAns _ _ (fun _ _ => rfl)]
  change (((descriptorKeptOrdinalProc m walk K N).script q).mapAsk
    (keepProbe (K := K))).run (fun r u => (boolReply (read r u).1, (read r u).2)) s = _
  rw [Proc.run_mapAsk _ _ (fun _ _ => rfl)]
  refine run_descriptorKeptOrdinalProc m walk K N q _ s keep hn ?_
  intro i hi
  rw [hkeep i hi]
  rfl

/-- The scan's saved frame and routed retention request fit the replayed group's slack. -/
theorem ordinalRetentionProc_saves (m walk K N : ℕ) :
    ∃ C : ℕ, ∀ {q : KeptVisitInput} {z : (ordinalRetentionProc m walk K N).Z}
      {r : Route K}, (ordinalRetentionProc m walk K N).Saves q z r →
      (r = keepProbe none ∨
        ∃ i < descriptorCandidateCount m walk K N (groups q.budget) q.producingGroup,
          r = keepProbe (some i)) ∧
      ((ordinalRetentionProc m walk K N).enc z).length + (encRoute K r).length + 1 ≤
        C * q.slack := by
  obtain ⟨C, hC⟩ := descriptorKeptOrdinalProc_saves m walk K N
  refine ⟨C + 4, fun {q z r} hs => ?_⟩
  change ∃ t, (descriptorKeptOrdinalProc m walk K N).Saves q z t ∧
    r = keepProbe t at hs
  obtain ⟨t, ht, rfl⟩ := hs
  obtain ⟨hreq, hcost⟩ := hC ht
  refine ⟨hreq.elim (fun h => .inl (congrArg _ h))
    (fun ⟨i, hi, h⟩ => .inr ⟨i, hi, congrArg _ h⟩), ?_⟩
  change ((descriptorKeptOrdinalProc m walk K N).enc z).length +
    ((encOption encNat t).length + 4) + 1 ≤ (C + 4) * q.slack
  have hc : 4 ≤ 4 * q.slack := Nat.le_mul_of_pos_right _ q.slack_pos
  rw [Nat.add_mul]
  omega

private def Route.replay : Route K → Option (Request K)
  | .inr (.inr (.inr (.inl ordinal), _)) => some (previousStep ordinal)
  | .inr (.inr (.inr (.inr address), _)) => some (rawInputStep address.index)
  | r => r.forward

private theorem rawInputStep_space (K : ℕ) :
    ComputableInSpace (rawInputStep (K := K)) encNat (encRequest K)
      fun i => (encNat i).length :=
  (budget_sumInl (encC := encSum (encFinite (DescriptorTerminal.Request K)) (encRowOrCandidate K))
    (budget_sumInl (encC := encSum encNat encNat)
      (budget_optionSome (budget_id (enc := encNat) (.refl _))))).of_enc_eq (fun _ => rfl)

private theorem replay_inSpace (K : ℕ) :
    ComputableInSpace (Route.replay (K := K)) (encRoute K) (encOption (encRequest K))
      fun r => (encRoute K r).length := by
  let e := encOption (encRequest K)
  have hf := sumElim
    (budget_optionSome (budget_id (enc := encRequest K) (.refl _)))
    (budget_const (encIn := encNumReq) (encB := e) none)
  have hc := sumElim
    (budget_const (encIn := encFinite RowReadKind) (encB := e) none)
    (sumElim (budget_optionSome (previousStep_space K))
      (budget_optionSome (budget_comp_linear (rawInputStep_space K)
        (encRawRowAddress_index_budget (budget_id (.refl _))))))
  refine (sumElim hf
    (sumElim (budget_const (encIn := encCall) (encB := e) none)
      (budget_comp_linear hc (fst encRowReadTarget encRowSignalRead)))).of_enc_eq ?_
  rintro ((q | q) | (q | ⟨op | (ordinal | index), q⟩)) <;> rfl

private theorem length_previousStep (K : ℕ) (ordinal : Option ℕ) :
    (encRequest K (previousStep ordinal)).length ≤ (encOption encNat ordinal).length + 3 := by
  change (encNat (ordinal.getD 0)).length + 1 + 1 + 1 ≤ _
  cases ordinal <;> simp [encOption_none, encOption_some]

private theorem length_replay (K : ℕ) {route : Route K} {q : Request K}
    (h : route.replay = some q) : (encRequest K q).length ≤ (encRoute K route).length + 3 := by
  rcases route with (r | r) | (r | ⟨op | (ordinal | index), r⟩)
  · obtain rfl : r = q := Option.some.inj h
    change (encRequest K r).length ≤ (encRequest K r).length + 1 + 1 + 3
    omega
  · cases h
  · cases h
  · cases h
  · obtain rfl : previousStep ordinal = q := Option.some.inj h
    have ho := length_le_encPair_left encRowReadTarget encRowSignalRead (.inr (.inl ordinal), r)
    change (encOption encNat ordinal).length + 1 + 1 ≤
      (encRowReadCall (.inr (.inl ordinal), r)).length at ho
    change (encRequest K (previousStep ordinal)).length ≤
      (encRowReadCall (.inr (.inl ordinal), r)).length + 1 + 1 + 3
    have := length_previousStep K ordinal
    omega
  · obtain rfl : rawInputStep index.index = q := Option.some.inj h
    have ho := length_le_encPair_left encRowReadTarget encRowSignalRead
      (.inr (.inr index), r)
    change (encRawRowAddress index).length + 2 ≤
      (encRowReadCall (.inr (.inr index), r)).length at ho
    change (encNat index.index).length + 3 ≤
      (encRowReadCall (.inr (.inr index), r)).length + 5
    have hi : (encNat index.index).length ≤ (encRawRowAddress index).length :=
      length_le_encPair_right (encFinite RawRowReadKind) encNat (index.kind, index.index)
    omega

/-- Reconstructed forward registers and the compact contribution coordinates. The active
request distinguishes a contribution from its requested operand. -/
structure Parameters (m K : ℕ) where
  /-- The ordinary forward invocation. -/
  forward : Invocation m K
  /-- The request of the active frame. -/
  current : Route K
  /-- The coordinates of the active or immediately waiting contribution. -/
  call : Option Call

/-- Frame the forward invocation and active request before the optional contribution. -/
enc_structure encParameters (m : ℕ) (K : ℕ) : Parameters m K where
  forward : (encInvocation m K), current : (encRoute K), call : (encOption encCall)

private def Parameters.row (i : Parameters m K) : Row m :=
  i.forward.context.row.getD (emptyRow m)

private def emptyCall : Call := ⟨0, 0, 0⟩

private def Parameters.selected (i : Parameters m K) : Call :=
  i.call.getD emptyCall

private def Parameters.position (i : Parameters m K) : RowInputContext :=
  let q := i.row.query
  ⟨q.budget, q.producingGroup, i.selected.place, .descriptor, i.selected.descriptor⟩

private theorem budget_parameterRow (m K : ℕ) :
    ComputableInSpace (Parameters.row (m := m) (K := K)) (encParameters m K) encRow
      fun i => (encParameters m K i).length :=
  budget_optionGetD (emptyRow m)
    (encContext_row_budget (budget_comp_linear (invocationContext_inSpace m K)
      (encParameters_forward_budget m K (budget_id (.refl _)))))

private theorem budget_parameterSelected (m K : ℕ) :
    ComputableInSpace (Parameters.selected (m := m) (K := K)) (encParameters m K) encCall
      fun i => (encParameters m K i).length := by
  have hi := budget_id (enc := encParameters m K) (.refl _)
  have hc := encParameters_call_budget m K hi
  exact budget_optionGetD emptyCall hc

private theorem budget_parameterPosition (m K : ℕ) :
    ComputableInSpace (Parameters.position (m := m) (K := K))
      (encParameters m K) encRowInputContext fun i => (encParameters m K i).length :=
  let hq := encRow_query_budget (budget_parameterRow m K)
  let hs := budget_parameterSelected m K
  encRowInputContext_mk_budget (encKeptVisitInput_budget_budget hq)
    (encKeptVisitInput_producingGroup_budget hq) (encCall_place_budget hs)
    (budget_const RowInputCall.descriptor) (encCall_descriptor_budget hs)

private theorem budget_parameterValid (m K : ℕ) :
    ComputableInSpace (fun i : Parameters m K =>
      i.forward.context.row.isSome && i.call.isSome) (encParameters m K) encBool
      fun i => (encParameters m K i).length :=
  let hi := budget_id (enc := encParameters m K) (.refl _)
  let hf := encParameters_forward_budget m K hi
  budget_boolAnd
    (budget_optionIsSome (encContext_row_budget
      (budget_comp_linear (invocationContext_inSpace m K) hf)))
    (budget_optionIsSome (encParameters_call_budget m K hi))

private noncomputable def contributionController (m l K N rate : ℕ) :
    Proc (encParameters m K) (encRoute K) (encReply K) (encReply K) :=
  let k := scheduledContributionProc l K N rate Parameters.row Parameters.position
    (fun i => i.selected.signal) (budget_parameterRow m K) (budget_parameterPosition m K)
    (encCall_signal_budget (budget_parameterSelected m K))
  let k := k.guard zeroDig (budget_parameterValid m K)
  let lifted := k.mapAsk (Sum.inl ∘ Prod.snd)
    (budget_sumInl (encC := encArithmeticCall) (snd (encParameters m K) (encContributionRequest K)))
  lifted.map (Sum.inr ∘ Prod.snd)
    (budget_sumInr (encB := encFinite (DescriptorTerminal.Reply K))
      (snd (encParameters m K) encDig))


private def Route.rowRead : Route K → Option (RowReadTarget × RowSignalRead)
  | .inr (.inr q) => some q
  | _ => none

private theorem rowRead_inSpace (K : ℕ) :
    ComputableInSpace (Route.rowRead (K := K)) (encRoute K) (encOption encRowReadCall)
      fun r => (encRoute K r).length :=
  (sumElim (budget_const none)
    (sumElim (budget_const none) (budget_optionSome (budget_id (.refl _))))).of_enc_eq
      fun q => by rcases q with (r | r) | (r | r) <;> rfl

/-- Read the active row request's signal and place, or zero when it has no row read. -/
def Parameters.signalRead (i : Parameters m K) : RowSignalRead :=
  (i.current.rowRead.getD (.inl .increment, ⟨0, 0⟩)).2

private def Parameters.readPosition (op : RowInputCall) (i : Parameters m K) : RowInputContext :=
  let q := i.row.query
  ⟨q.budget, q.producingGroup, i.signalRead.place, op, 0⟩

private theorem budget_parameterRead (m K : ℕ) :
    ComputableInSpace (Parameters.signalRead (m := m) (K := K))
      (encParameters m K) encRowSignalRead fun i => (encParameters m K i).length := by
  let e := encParameters m K
  have hc : ComputableInSpace Parameters.current e (encRoute K) fun i => (e i).length :=
    encParameters_current_budget m K (budget_id (enc := e) (.refl _))
  have hi : ComputableInSpace (fun i => i.current.rowRead) e (encOption encRowReadCall)
      fun i => (e i).length := budget_comp_linear (rowRead_inSpace K) hc
  have hd := budget_optionGetD (encB := encRowReadCall) (.inl .increment, ⟨0, 0⟩) hi
  exact (budget_comp_linear (snd encRowReadTarget encRowSignalRead) hd).of_enc_eq
    fun _ => rfl

private theorem budget_readPosition (m K : ℕ) (op : RowInputCall) :
    ComputableInSpace (Parameters.readPosition (m := m) (K := K) op)
      (encParameters m K) encRowInputContext fun i => (encParameters m K i).length :=
  let hq := encRow_query_budget (budget_parameterRow m K)
  encRowInputContext_mk_budget (encKeptVisitInput_budget_budget hq)
    (encKeptVisitInput_producingGroup_budget hq)
    (encRowSignalRead_place_budget (budget_parameterRead m K))
    (budget_const op) (budget_const 0)

private def incrementAsk (i : Parameters m K) (q : RowInputRequest) : Route K :=
  let child := (i.readPosition .increment).step q
  if q.call = .descriptor then
    .inr (.inl ⟨i.signalRead.signal, child.operand, child.place⟩)
  else
    .inl (.inr none)

private theorem incrementAsk_space (m K : ℕ) :
    ComputableInSpace (fun x : Parameters m K × RowInputRequest => incrementAsk x.1 x.2)
      (encPair (encParameters m K) encRowInputRequest) (encRoute K)
      fun x => (encPair (encParameters m K) encRowInputRequest x).length := by
  let hi := fst (encParameters m K) encRowInputRequest
  let hq := snd (encParameters m K) encRowInputRequest
  have hp := budget_comp_linear (budget_readPosition m K .increment) hi
  have hc := budget_comp_linear RowInputContext.step_space (budget_prod hp hq)
  have hs := encRowSignalRead_signal_budget (budget_comp_linear (budget_parameterRead m K) hi)
  have call := encCall_mk_budget hs (encRowInputContext_operand_budget hc)
    (encRowInputContext_place_budget hc)
  let yes := budget_sumInr (encB := encContributionRequest K)
    (budget_sumInl (encC := encRowReadCall) call)
  refine (budget_ite (budget_finite (encC := encBool)
    (fun c : RowInputCall => decide (c = .descriptor)) (encRowInputRequest_call_budget hq))
    yes (budget_const (.inl (.inr none)))).of_enc_eq ?_
  intro x
  by_cases h : x.2.call = .descriptor <;> simp [incrementAsk, h]

private theorem budget_descriptorSumWidth {γ : Type} {enc : γ ↪ List Bool}
    {d S : γ → ℕ} (m l N : ℕ) (hd : ComputableInSpace d enc encNat S) :
    ComputableInSpace (fun x => descriptorSumWidth m l N (d x)) enc encNat S :=
  budget_natMul (budget_const (80 * l + 2 * N + kindCount m + 2))
    (budget_natAdd hd (budget_const 1))

private def Parameters.validRowRead (l N rate extra : ℕ) (i : Parameters m K) : Bool :=
  let q := i.row.query
  i.forward.context.row.isSome && q.validCandidate m l K N &&
    decide (i.signalRead.place + descriptorSumWidth m l N q.slack + extra ≤ rate * q.slack)

private theorem validRowRead_space (m l K N rate extra : ℕ) :
    ComputableInSpace (Parameters.validRowRead (m := m) (K := K) l N rate extra)
      (encParameters m K) encBool fun i => (encParameters m K i).length := by
  have hi := budget_id (enc := encParameters m K) (.refl _)
  have hrow := encContext_row_budget (budget_comp_linear (invocationContext_inSpace m K)
    (encParameters_forward_budget m K hi))
  have hq := encRow_query_budget (budget_parameterRow m K)
  have hs := budget_comp_linear KeptVisitInput.slack_space hq
  have hw := budget_descriptorSumWidth m l N hs
  have ht := budget_natAdd
    (budget_natAdd (encRowSignalRead_place_budget (budget_parameterRead m K)) hw)
    (budget_const extra)
  exact budget_boolAnd
    (budget_boolAnd (budget_optionIsSome hrow)
      (budget_comp_linear (KeptVisitInput.validCandidate_space m l K N) hq))
    (budget_natLe ht (budget_natMul (budget_const rate) hs))

private noncomputable def liftRowRead {m K : ℕ} {Q : Type} {e : Q ↪ List Bool}
    (k : Proc (encParameters m K) e encDig encDig)
    (ask : Parameters m K × Q → Route K)
    (hask : ComputableInSpace ask (encPair (encParameters m K) e) (encRoute K)
      fun x => (encPair (encParameters m K) e x).length) :
    Proc (encParameters m K) (encRoute K) (encReply K) (encReply K) :=
  let asks := k.mapAsk ask hask
  let digits := sumElim
    (budget_const (encIn := encFinite (DescriptorTerminal.Reply K)) (encB := encDig) zeroDig)
    (budget_id (enc := encDig) (.refl _))
  let replies := asks.mapAns (Sum.elim (fun _ => zeroDig) id) digits
  replies.map (Sum.inr ∘ Prod.snd)
    (budget_sumInr (encB := encFinite (DescriptorTerminal.Reply K))
      (snd (encParameters m K) encDig))

private def rowInputAsk (i : Parameters m K) (q : RowInputRequest) : Route K :=
  let child := (i.readPosition .input).step q
  if q.call = .increment ∨ q.call = .previousEntry then
    .inr (.inr (.inl (if q.call = .previousEntry then .previousEntry else .increment),
      ⟨i.signalRead.signal, child.place⟩))
  else
    .inl (.inr none)

private theorem rowInputAsk_space (m K : ℕ) :
    ComputableInSpace (fun x : Parameters m K × RowInputRequest => rowInputAsk x.1 x.2)
      (encPair (encParameters m K) encRowInputRequest) (encRoute K)
      fun x => (encPair (encParameters m K) encRowInputRequest x).length := by
  let hi := fst (encParameters m K) encRowInputRequest
  let hq := snd (encParameters m K) encRowInputRequest
  have hp := budget_comp_linear (budget_readPosition m K .input) hi
  have hc := budget_comp_linear RowInputContext.step_space (budget_prod hp hq)
  have hs := encRowSignalRead_signal_budget (budget_comp_linear (budget_parameterRead m K) hi)
  have hcall := encRowInputRequest_call_budget hq
  have op := budget_finite (encC := encFinite RowReadKind)
    (fun c : RowInputCall => if c = .previousEntry then .previousEntry else .increment) hcall
  let yes := budget_sumInr (encB := encContributionRequest K)
    (budget_sumInr (encB := encCall)
      (budget_prod (budget_sumInl (encC := encSum (encOption encNat) encRawRowAddress) op)
        (encRowSignalRead_mk_budget hs (encRowInputContext_place_budget hc))))
  refine (budget_ite (budget_finite (encC := encBool)
    (fun c : RowInputCall => decide (c = .increment ∨ c = .previousEntry)) hcall)
    yes (budget_const (.inl (.inr none)))).of_enc_eq ?_
  intro x
  by_cases h : x.2.call = .increment ∨ x.2.call = .previousEntry <;> simp [rowInputAsk, h]

private def rowReadOp (increment : Bool) : RowInputCall :=
  if increment then .increment else .input

private def rowReadKind (increment : Bool) : RowReadKind :=
  if increment then .increment else .input

/-- Use an explicitly supplied raw candidate for input, or inherit the current row address.
Increment reads always use the current address. -/
def rowReadRoute (increment : Bool) (index : Option ℕ) (call : RowSignalRead) : Route K :=
  let target := if increment then .inl .increment
    else index.elim (.inl .input) (fun i => .inr (.inr ⟨.input, i⟩))
  .inr (.inr (target, call))

private def rowReadLookahead (increment : Bool) : ℕ :=
  if increment then 4 else 8

private def rowReadAsk (increment : Bool) : Parameters m K → RowInputRequest → Route K :=
  if increment then incrementAsk else rowInputAsk

private theorem rowReadAsk_space (m K : ℕ) (increment : Bool) :
    ComputableInSpace (fun x : Parameters m K × RowInputRequest => rowReadAsk increment x.1 x.2)
      (encPair (encParameters m K) encRowInputRequest) (encRoute K)
      fun x => (encPair (encParameters m K) encRowInputRequest x).length := by
  cases increment
  · exact rowInputAsk_space m K
  · exact incrementAsk_space m K

private noncomputable def groupController (m l K N rate : ℕ) (increment : Bool) :
    Proc (encParameters m K) (encRoute K) (encReply K) (encReply K) :=
  let node := (RowInputContext.proc m l N increment).comap
    (Parameters.readPosition (rowReadOp increment)) (budget_readPosition m K (rowReadOp increment))
  let guarded := node.guard zeroDig (validRowRead_space m l K N rate (rowReadLookahead increment))
  liftRowRead guarded (fun x => rowReadAsk increment x.1 x.2) (rowReadAsk_space m K increment)

private theorem run_groupController {S : Type} (m l K N rate : ℕ) (increment : Bool)
    (i : Parameters m K) (oracle : Route K → S → Reply K × S)
    (read : RowInputRequest → S → Dig × S) (state : S)
    (hguard : i.validRowRead l N rate (rowReadLookahead increment) = true)
    (hread : ∀ q s, let result := oracle (rowReadAsk increment i q) s
      (result.1.elim (fun _ => zeroDig) id, result.2) = read q s) :
    ((groupController m l K N rate increment).script i).run oracle state =
      let result := ((RowInputContext.proc m l N increment).script
        (i.readPosition (rowReadOp increment))).run read state
      (.inr result.1, result.2) := by
  let node := (RowInputContext.proc m l N increment).comap
    (Parameters.readPosition (rowReadOp increment)) (budget_readPosition m K (rowReadOp increment))
  let guarded := node.guard zeroDig (validRowRead_space m l K N rate (rowReadLookahead increment))
  let digits (q : Route K) (s : S) :=
    let result := oracle q s
    (result.1.elim (fun _ => zeroDig) id, result.2)
  simp only [groupController, liftRowRead, Proc.script_map, Script.run_bind]
  rw [Proc.run_mapAns _ _ (oracle := digits) (fun _ _ => rfl)]
  change (let result := ((guarded.script i).mapAsk (rowReadAsk increment i)).run digits state
    ((.inr result.1 : Reply K), result.2)) = _
  rw [Proc.run_mapAsk (rowReadAsk increment i) _ (oracle := read) hread]
  dsimp only [guarded]
  rw [Proc.run_guard]
  simp only [hguard, ↓reduceIte]
  dsimp only [node]
  rw [Proc.script_comap]

private def Parameters.previousEntry (i : Parameters m K) : Option RowSignalRead :=
  i.current.rowRead.bind fun c => if c.1 = .inl .previousEntry then some c.2 else none

private theorem previousEntry_space (m K : ℕ) :
    ComputableInSpace (Parameters.previousEntry (m := m) (K := K)) (encParameters m K)
      (encOption encRowSignalRead) fun i => (encParameters m K i).length := by
  let e := encParameters m K
  have hc : ComputableInSpace Parameters.current e (encRoute K) fun i => (e i).length :=
    encParameters_current_budget m K (budget_id (enc := e) (.refl _))
  have hr : ComputableInSpace (fun i => i.current.rowRead) e (encOption encRowReadCall)
      fun i => (e i).length := budget_comp_linear (rowRead_inSpace K) hc
  have ht := sumElim
    (of_finite (encIn := encFinite RowReadKind) (encB := encBool)
      (fun op : RowReadKind => decide (op = .previousEntry)))
    (budget_const (encIn := encSum (encOption encNat) encRawRowAddress) false)
  have ho := budget_comp_linear ht (fst encRowReadTarget encRowSignalRead)
  have he := budget_ite ho (budget_optionSome (snd encRowReadTarget encRowSignalRead))
    (budget_const none)
  refine (budget_comp_linear (optionElim none he) hr).of_enc_eq ?_
  intro i
  cases h : i.current.rowRead with
  | none => simp [Parameters.previousEntry, h]
  | some c =>
    rcases c with ⟨op | ordinal, read⟩
    · cases op <;> simp [Parameters.previousEntry, h]
    · simp [Parameters.previousEntry, h]

private def Parameters.legalPrevious (l N rate : ℕ) (i : Parameters m K) : Bool :=
  let q := i.row.query
  i.previousEntry.isSome && i.forward.context.row.isSome && q.validCandidate m l K N &&
    decide (0 < q.producingGroup) && decide (i.signalRead.place ≤ rate * q.slack)

private theorem legalPrevious_space (m l K N rate : ℕ) :
    ComputableInSpace (Parameters.legalPrevious (m := m) (K := K) l N rate)
      (encParameters m K) encBool fun i => (encParameters m K i).length := by
  have hi := budget_id (enc := encParameters m K) (.refl _)
  have hr := encContext_row_budget (budget_comp_linear (invocationContext_inSpace m K)
    (encParameters_forward_budget m K hi))
  have hq := encRow_query_budget (budget_parameterRow m K)
  have hs := budget_comp_linear KeptVisitInput.slack_space hq
  have hv := budget_comp_linear (KeptVisitInput.validCandidate_space m l K N) hq
  have hg := budget_natLt (budget_const 0) (encKeptVisitInput_producingGroup_budget hq)
  have hp := budget_natLe (encRowSignalRead_place_budget (budget_parameterRead m K))
    (budget_natMul (budget_const rate) hs)
  exact budget_boolAnd (budget_boolAnd (budget_boolAnd
    (budget_boolAnd (budget_optionIsSome (previousEntry_space m K)) (budget_optionIsSome hr))
    hv) hg) hp

/-- An address in the preceding clamped row, with the signal and place to read. -/
structure ClampedRead where
  /-- The retained ordinal, or the default selection. -/
  ordinal : Option ℕ
  /-- The requested signal and place. -/
  read : RowSignalRead

/-- Frame the optional binary ordinal before the signal and digit place. -/
enc_structure encClampedRead : ClampedRead where
  ordinal : (encOption encNat), read : encRowSignalRead

/-- The selected address for a digit read in the reconstructed preceding group. -/
def Parameters.clampedEntry (i : Parameters m K) : Option ClampedRead :=
  match i.current with
  | .inr (.inr (.inr (.inl ordinal), signal)) => some ⟨ordinal, signal⟩
  | _ => none

private theorem clampedEntry_space (m K : ℕ) :
    ComputableInSpace (Parameters.clampedEntry (m := m) (K := K)) (encParameters m K)
      (encOption encClampedRead) fun i => (encParameters m K i).length := by
  let e := encParameters m K
  let out := encOption encClampedRead
  have hc : ComputableInSpace Parameters.current e (encRoute K) fun i => (e i).length :=
    encParameters_current_budget m K (budget_id (enc := e) (.refl _))
  have hr : ComputableInSpace (fun i => i.current.rowRead) e (encOption encRowReadCall)
      fun i => (e i).length := budget_comp_linear (rowRead_inSpace K) hc
  have he := sumElimSnd
    (budget_const (encIn := encPair encRowSignalRead (encFinite RowReadKind)) (encB := out) none)
    (sumElimSnd
      (budget_optionSome (encClampedRead_mk_budget (snd encRowSignalRead (encOption encNat))
        (fst encRowSignalRead (encOption encNat))))
      (budget_const (encIn := encPair encRowSignalRead encRawRowAddress) none))
  have hswap := budget_prod (snd encRowReadTarget encRowSignalRead)
    (fst encRowReadTarget encRowSignalRead)
  refine (budget_comp_linear (optionElim none (budget_comp_linear he hswap)) hr).of_enc_eq ?_
  rintro ⟨_, (q | q) | (q | ⟨op | (ordinal | index), q⟩), _⟩ <;> rfl

private def Parameters.legalClamped (rate : ℕ) (i : Parameters m K) : Bool :=
  i.clampedEntry.isSome && i.forward.context.row.isSome &&
    decide (i.signalRead.place ≤ rate * i.row.query.slack)

private theorem legalClamped_space (m K rate : ℕ) :
    ComputableInSpace (Parameters.legalClamped (m := m) (K := K) rate)
      (encParameters m K) encBool fun i => (encParameters m K i).length := by
  have hi := budget_id (enc := encParameters m K) (.refl _)
  have hr := encContext_row_budget (budget_comp_linear (invocationContext_inSpace m K)
    (encParameters_forward_budget m K hi))
  have hq := encRow_query_budget (budget_parameterRow m K)
  have hs := budget_comp_linear KeptVisitInput.slack_space hq
  have hp := budget_natLe (encRowSignalRead_place_budget (budget_parameterRead m K))
    (budget_natMul (budget_const rate) hs)
  exact budget_boolAnd
    (budget_boolAnd (budget_optionIsSome (clampedEntry_space m K)) (budget_optionIsSome hr)) hp

open Cslib.StreamArithmetic
  (encShiftClipPar shiftClipProc shiftClipProc_frame shiftClipProc_frame_none
    run_shiftClipProc shiftClipDigit)

private def Parameters.defaultSelection (i : Parameters m K) : Bool :=
  (i.clampedEntry.bind ClampedRead.ordinal).isNone

private theorem defaultSelection_space (m K : ℕ) :
    ComputableInSpace (Parameters.defaultSelection (m := m) (K := K)) (encParameters m K)
      encBool fun i => (encParameters m K i).length := by
  have h := optionElim false
    (budget_optionIsSome (encClampedRead_ordinal_budget (budget_id (.refl _))))
  refine (budget_boolNot (budget_comp_linear h (clampedEntry_space m K))).of_enc_eq ?_
  intro i
  cases hi : i.clampedEntry with
  | none => simp [Parameters.defaultSelection, hi]
  | some c => cases hc : c.ordinal <;> simp [Parameters.defaultSelection, hi, hc]

private def Parameters.clampShift (i : Parameters m K) : ℕ :=
  3 * i.row.query.slack + (if i.defaultSelection then 3 else 7)

private theorem clampShift_space (m K : ℕ) :
    ComputableInSpace (Parameters.clampShift (m := m) (K := K)) (encParameters m K)
      encNat fun i => (encParameters m K i).length :=
  budget_natAdd (budget_natMul (budget_const 3)
    (budget_comp_linear KeptVisitInput.slack_space
      (encRow_query_budget (budget_parameterRow m K))))
    (budget_ite (defaultSelection_space m K) (budget_const 3) (budget_const 7))

private def Parameters.clampEnabled (rate : ℕ) (i : Parameters m K) : Bool :=
  i.legalClamped rate && (!i.defaultSelection || decide (i.signalRead.signal = 0))

private theorem clampEnabled_space (m K rate : ℕ) :
    ComputableInSpace (Parameters.clampEnabled (m := m) (K := K) rate)
      (encParameters m K) encBool fun i => (encParameters m K i).length :=
  budget_boolAnd (legalClamped_space m K rate)
    (budget_boolOr (budget_boolNot (defaultSelection_space m K))
      (budget_finite (fun ν : Fin 2 => decide (ν = 0))
        (encRowSignalRead_signal_budget (budget_parameterRead m K))))

private def clampOperandKind (defaultValue : Bool) : RowReadKind :=
  if defaultValue then .expression (RowExprProgram.root .quarterDefault) else .resolveUpdate

/-- Read the quarter-default expression or resolve an explicit entry for an update. -/
def unscaledRoute (defaultValue : Bool) (signal : Fin 2) (place : ℕ) : Route K :=
  .inr (.inr (.inl (clampOperandKind defaultValue), ⟨signal, place⟩))

private def clampAsk (i : Parameters m K) (q : Option ℕ) : Route K :=
  q.elim (.inl (.inr none)) (unscaledRoute i.defaultSelection i.signalRead.signal)

private theorem clampAsk_space (m K : ℕ) :
    ComputableInSpace (fun x : Parameters m K × Option ℕ => clampAsk x.1 x.2)
      (encPair (encParameters m K) (encOption encNat)) (encRoute K)
      fun x => (encPair (encParameters m K) (encOption encNat) x).length := by
  let e := encParameters m K
  let hi := fst e encNat
  have hd := budget_finite (encC := encFinite RowReadKind) clampOperandKind
    (budget_comp_linear (defaultSelection_space m K) hi)
  have hs := encRowSignalRead_signal_budget (budget_comp_linear (budget_parameterRead m K) hi)
  have h := budget_sumInr (encB := encContributionRequest K)
    (budget_sumInr (encB := encCall)
      (budget_prod (budget_sumInl (encC := encSum (encOption encNat) encRawRowAddress) hd)
        (encRowSignalRead_mk_budget hs (snd e encNat))))
  exact optionElimSnd (budget_const (.inl (.inr none))) h

private noncomputable def clampController (m K rate : ℕ) :
    Proc (encParameters m K) (encRoute K) (encReply K) (encReply K) :=
  let k := shiftClipProc.comap (fun i : Parameters m K => (i.signalRead.place, i.clampShift))
    (budget_prod (encRowSignalRead_place_budget (budget_parameterRead m K)) (clampShift_space m K))
  liftRowRead (k.guard zeroDig (clampEnabled_space m K rate))
    (fun x => clampAsk x.1 x.2) (clampAsk_space m K)

private def Parameters.validUnscaledPlace (rate : ℕ) (i : Parameters m K) : Bool :=
  i.forward.context.row.isSome &&
    decide (i.signalRead.place ≤ (rate + 3) * i.row.query.slack + 11)

private theorem validUnscaledPlace_space (m K rate : ℕ) :
    ComputableInSpace (Parameters.validUnscaledPlace (m := m) (K := K) rate)
      (encParameters m K) encBool fun i => (encParameters m K i).length := by
  have hi := budget_id (enc := encParameters m K) (.refl _)
  have hr := encContext_row_budget (budget_comp_linear (invocationContext_inSpace m K)
    (encParameters_forward_budget m K hi))
  have hs := budget_comp_linear KeptVisitInput.slack_space
    (encRow_query_budget (budget_parameterRow m K))
  have hp := budget_natLe (encRowSignalRead_place_budget (budget_parameterRead m K))
    (budget_natAdd (budget_natMul (budget_const (rate + 3)) hs) (budget_const 11))
  exact budget_boolAnd (budget_optionIsSome hr) hp

private def oldOrdinalArguments (i : Parameters m K) : ℕ × ℕ :=
  let q := i.row.query
  (CandidateRow.oldLen (NormalizedMoments.compatibleCapacity K (groups q.budget))
    q.producingGroup, q.ordinal)

private theorem oldOrdinalArguments_space (m K : ℕ) :
    ComputableInSpace (oldOrdinalArguments (m := m) (K := K)) (encParameters m K) Proc.encBoundPos
      fun i => (encParameters m K i).length := by
  have hr := encRow_query_budget (budget_parameterRow m K)
  have hclock := encKeptVisitInput_budget_budget hr
  have hgroup := budget_groupCount (budget_unaryToNat hclock)
  have hj := encKeptVisitInput_producingGroup_budget hr
  have hlen := hclock.length_le
  simp only [encUnary_apply, List.length_replicate] at hlen
  have hS : (fun i : Parameters m K => i.row.query.slack) ≼
      fun i => (encParameters m K i).length :=
    (BigOLe.of_le fun _ => dyadicSlack_groups_le _ _).trans (hlen.add (.const 1 _))
  exact budget_prod (budget_descriptorOldLen K hgroup hj hS) (encKeptVisitInput_ordinal_budget hr)

private def oldCompareRoute (q : Option (ℕ ⊕ ℕ × ℕ)) : Route K :=
  .inl (.inl (.candidate q))

private theorem oldCompareRoute_space (K : ℕ) :
    ComputableInSpace (oldCompareRoute (K := K)) encDescriptorRepRequest (encRoute K)
      fun q => (encDescriptorRepRequest q).length :=
  budget_sumInl (encC := encArithmeticCall)
    (budget_sumInl (encC := encNumReq) (candidateRequest_space K))

private noncomputable def previousOrdinalProc (m K : ℕ) :
    Proc (encParameters m K) (encRoute K) (encReply K) (encOption encNat) :=
  let p := descriptorOldOrdinalProc.comap oldOrdinalArguments (oldOrdinalArguments_space m K)
  let ask := budget_comp_linear (oldCompareRoute_space K)
    (snd (encParameters m K) encDescriptorRepRequest)
  (p.mapAsk (oldCompareRoute ∘ Prod.snd) ask).mapAns boolReply (boolReply_space K)

private def clampedReadRoute (ordinal : Option ℕ) (call : RowSignalRead) : Route K :=
  .inr (.inr (.inr (.inl ordinal), call))

private theorem budget_clampedReadRoute {γ : Type} {enc : γ ↪ List Bool} {S : γ → ℕ}
    {ordinal : γ → Option ℕ} {call : γ → RowSignalRead}
    (ho : ComputableInSpace ordinal enc (encOption encNat) S)
    (hc : ComputableInSpace call enc encRowSignalRead S) :
    ComputableInSpace (fun x => clampedReadRoute (K := K) (ordinal x) (call x))
      enc (encRoute K) S :=
  let target := budget_sumInr (encB := encFinite RowReadKind)
    (budget_sumInl (encC := encRawRowAddress) ho)
  budget_sumInr (encB := encContributionRequest K)
    (budget_sumInr (encB := encCall) (budget_prod target hc))

private def clampedRoute (i : Parameters m K) (ordinal : Option ℕ) : Route K :=
  clampedReadRoute ordinal i.signalRead

private noncomputable def previousReadProc (m K : ℕ) :
    Proc (encPair (encParameters m K) (encOption encNat)) (encRoute K) (encReply K) (encReply K) :=
  let ei := encParameters m K
  let eo := encOption encNat
  let hp := budget_comp_linear (budget_parameterRead m K) (fst ei eo)
  Proc.ask (fun x => clampedRoute x.1 x.2) Prod.snd
    (budget_clampedReadRoute (snd ei eo) hp) (snd _ _)

private def Parameters.oldDefaultReady (rate : ℕ) (i : Parameters m K) : Bool :=
  i.forward.context.row.isSome && decide (0 < i.row.query.producingGroup) &&
    decide (0 < i.signalRead.place) && decide (i.signalRead.place ≤ rate * i.row.query.slack)

private theorem oldDefaultReady_space (m K rate : ℕ) :
    ComputableInSpace (Parameters.oldDefaultReady (m := m) (K := K) rate)
      (encParameters m K) encBool fun i => (encParameters m K i).length := by
  have hr := encContext_row_budget (budget_comp_linear (invocationContext_inSpace m K)
    (encParameters_forward_budget m K (budget_id (.refl _))))
  have hq := encRow_query_budget (budget_parameterRow m K)
  have hs := budget_comp_linear KeptVisitInput.slack_space hq
  have hg := encKeptVisitInput_producingGroup_budget hq
  have ht := encRowSignalRead_place_budget (budget_parameterRead m K)
  exact budget_boolAnd
    (budget_boolAnd (budget_boolAnd (budget_optionIsSome hr) (budget_natLt (budget_const 0) hg))
      (budget_natLt (budget_const 0) ht)) (budget_natLe ht (budget_natMul (budget_const rate) hs))

private def oldDefaultRoute (place : ℕ) : Route K :=
  clampedReadRoute none ⟨0, place - 1⟩

private noncomputable def oldDefaultController (m K rate : ℕ) :
    Proc (encParameters m K) (encRoute K) (encReply K) (encReply K) :=
  let hread := encRowSignalRead_place_budget (budget_parameterRead m K)
  let ask := budget_clampedReadRoute (budget_const none)
    (encRowSignalRead_mk_budget (budget_const 0) (budget_natPred hread))
  (Proc.ask (fun i => oldDefaultRoute i.signalRead.place) Prod.snd ask (snd _ _)).guard
    (.inr zeroDig) (oldDefaultReady_space m K rate)

private noncomputable def previousController (m l K N rate : ℕ) :
    Proc (encParameters m K) (encRoute K) (encReply K) (encReply K) :=
  ((previousOrdinalProc m K).seq (previousReadProc m K) (oldCompareRoute none)).guard
    (.inr zeroDig) (legalPrevious_space m l K N rate)

private theorem length_oldCompareRoute (K : ℕ) (q : Option (ℕ ⊕ ℕ × ℕ)) :
    (encRoute K (oldCompareRoute q)).length = (encDescriptorRepRequest q).length + 7 := by
  change (((encDescriptorRepRequest q).length + 1 + 1 + 1 + 1 + 1) + 1 + 1) = _
  omega

private theorem length_clampedReadRoute (ordinal : Option ℕ) (call : RowSignalRead) :
    (encRoute K (clampedReadRoute ordinal call)).length =
      2 * (encOption encNat ordinal).length + 2 * (encFinite (Fin 2) call.signal).length +
        (encNat call.place).length + 8 := by
  change (encRowReadCall (.inr (.inl ordinal), call)).length + 1 + 1 = _
  dsimp only [encRowReadCall]
  rw [length_encPair, encRowSignalRead_apply, length_encPair]
  simp only [encRowReadTarget, encSum_inr, encSum_inl, List.length_cons]
  omega

private theorem previousController_saves (m l K N rate : ℕ) :
    ∃ C : ℕ, ∀ {i : Parameters m K} {z : (previousController m l K N rate).Z} {req : Route K},
      (previousController m l K N rate).Saves i z req →
      ∃ r : Row m, i.forward.context.row = some r ∧ 0 < r.query.producingGroup ∧
        ((previousController m l K N rate).enc z).length + 2 * (encRoute K req).length + 1 ≤
          C * r.slack ∧
        let n := NormalizedMoments.compatibleCapacity K (groups r.query.budget)
        let count := CandidateRow.oldLen n r.query.producingGroup
        (req = oldCompareRoute none ∨
          (∃ j < count, req = oldCompareRoute (some (.inr (r.query.ordinal, j)))) ∨
          ∃ ordinal, req = clampedRoute i ordinal ∧ ∀ j, ordinal = some j → j < count) := by
  obtain ⟨D, hD⟩ := descriptorOldOrdinalProc_saves m l K N
  obtain ⟨I, hI⟩ := length_encNat_le_of_le_descriptorCandidateCount m l K N
  let tags := 4 * Nat.card (Fin 2) + 20
  let C := 2 * D + 6 * (I + 1) + 2 * rate + tags
  refine ⟨C, fun {i z req} hs => ?_⟩
  let p := previousOrdinalProc m K
  let k := previousReadProc m K
  let controller := previousController m l K N rate
  change (if i.legalPrevious l N rate then (p.seq k (oldCompareRoute none)).Saves i z req
    else False) at hs
  cases hrow : i.forward.context.row with
  | none => simp [Parameters.legalPrevious, hrow] at hs
  | some r =>
    have hr : i.row = r := by simp [Parameters.row, hrow]
    split at hs
    · rename_i hguard
      have hg' : (((i.previousEntry.isSome && true) &&
            r.query.validCandidate m l K N) && decide (0 < r.query.producingGroup) &&
            decide (i.signalRead.place ≤ rate * r.query.slack)) = true := by
        simpa only [Parameters.legalPrevious, hr, hrow, Option.isSome_some] using hguard
      obtain ⟨⟨⟨_, hcandidate⟩, hpos⟩, hplace⟩ := by
        simpa only [Bool.and_eq_true] using hg'
      have hd : 0 < r.slack := r.query.slack_pos
      have hg := (r.query.validCandidate_iff m l K N).mp hcandidate
      have ht : (encNat i.signalRead.place).length ≤ rate * r.slack :=
        (length_encNat_le_self _).trans (of_decide_eq_true hplace)
      have hbudget (amount : ℕ) (hle : amount ≤ C) :
          amount * r.slack ≤ C * r.slack := Nat.mul_le_mul_right _ hle
      refine ⟨r, rfl, of_decide_eq_true hpos, ?_⟩
      rcases Proc.saves_seq hs with ⟨z', hz, henc⟩ | ⟨ordinal, hres, hnext⟩
      · obtain ⟨q, hq, rfl⟩ :
            ∃ q, descriptorOldOrdinalProc.Saves (oldOrdinalArguments i) z' q ∧
              req = oldCompareRoute q := hz
        have hq' : descriptorOldOrdinalProc.Saves
            (CandidateRow.oldLen (NormalizedMoments.compatibleCapacity K (groups r.query.budget))
              r.query.producingGroup, r.query.ordinal) z' q := by
          simpa only [oldOrdinalArguments, hr] using hq
        obtain ⟨hreq, hlen⟩ := hD hg.1 hg.2 hq'
        change (p.enc z').length + (encDescriptorRepRequest q).length + 1 ≤ D * r.slack at hlen
        change (controller.enc z).length = (p.enc z').length + 1 at henc
        refine ⟨?_, ?_⟩
        · rw [henc, length_oldCompareRoute]
          have hoff := Nat.le_mul_of_pos_right 16 hd
          have hpay := hbudget (2 * D + 16) (by dsimp [C, tags]; omega)
          rw [Nat.add_mul, Nat.mul_assoc] at hpay
          omega
        · rcases hreq with rfl | ⟨j, hj, rfl⟩
          · exact .inl rfl
          · exact .inr (.inl ⟨j, hj, rfl⟩)
      · have hordinal (j : ℕ) (hj : ordinal = some j) :
            j < CandidateRow.oldLen
              (NormalizedMoments.compatibleCapacity K (groups r.query.budget))
              r.query.producingGroup := by
          subst ordinal
          change descriptorOldOrdinalProc.Res (oldOrdinalArguments i) (some j) at hres
          simpa only [oldOrdinalArguments, hr] using lt_of_res_descriptorOldOrdinalProc hres
        have ho : (encOption encNat ordinal).length ≤ (I + 1) * r.slack := by
          cases ordinal with
          | none => exact Nat.zero_le _
          | some j =>
            have hb : j ≤ descriptorCandidateCount m l K N
                (groups r.query.budget) r.query.producingGroup :=
              (hordinal j rfl).le.trans (Nat.le_add_right ..)
            have hl : (encNat j).length ≤ I * r.slack := hI hg.1 hb
            change (encNat j).length + 1 ≤ _
            rw [Nat.add_mul, Nat.one_mul]
            omega
        have hpay := hbudget (6 * (I + 1) + 2 * rate + tags) (by dsimp [C]; omega)
        rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc] at hpay
        rcases hnext with ⟨rfl, henc⟩ | ⟨z', hz, henc⟩
        · change (controller.enc z).length = 2 * (encOption encNat ordinal).length + 2 at henc
          have htag : 17 ≤ tags * r.slack := by
            have hc : Nat.card (Fin 2) = 2 := by simp
            exact (show 17 ≤ tags by dsimp [tags]; omega).trans (Nat.le_mul_of_pos_right tags hd)
          refine ⟨?_, .inl rfl⟩
          rw [henc, length_oldCompareRoute, encOption_none, List.length_nil]
          omega
        · change req = clampedRoute i ordinal at hz
          subst req
          change (controller.enc z).length = 2 * (encOption encNat ordinal).length + 0 + 3 at henc
          have htag : 4 * (encFinite (Fin 2) i.signalRead.signal).length + 20 ≤ tags * r.slack :=
            (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (length_encFinite_lt _).le) 20).trans
              (Nat.le_mul_of_pos_right tags hd)
          refine ⟨?_, .inr (.inr ⟨ordinal, rfl, hordinal⟩)⟩
          rw [henc, clampedRoute, length_clampedReadRoute]
          omega
    · exact hs.elim

/-- Evaluate the entry update at the resolved raw index, with an idle request for a miss. -/
def resolvedUpdateRoute (index : Option ℕ) (call : RowSignalRead) : Route K :=
  index.elim (.inl (.inr none)) (fun c => .inr (.inr (.inr (.inr ⟨.update, c⟩), call)))

private noncomputable def resolvedUpdateProc (m K : ℕ) :
    Proc (encPair (encParameters m K) (encOption encNat)) (encRoute K) (encReply K) (encReply K) :=
  let e := encParameters m K
  let hread := budget_comp_linear (budget_parameterRead m K) (fst e encNat)
  let hindex := encRawRowAddress_mk_budget (budget_const RawRowReadKind.update) (snd e encNat)
  let ask := budget_sumInr (encB := encContributionRequest K)
    (budget_sumInr (encB := encCall)
      (budget_prod (budget_sumInr (encB := encFinite RowReadKind)
        (budget_sumInr (encB := encOption encNat) hindex)) hread))
  Proc.ask (fun x => resolvedUpdateRoute x.2 x.1.signalRead) Prod.snd
    ((optionElimSnd (budget_const (.inl (.inr none))) ask).of_enc_eq
      (fun ⟨_, index⟩ => by cases index <;> rfl)) (snd _ _)

private noncomputable def keptIndexOnStack (m l K N : ℕ) :
    Proc (encParameters m K) (encRoute K) (encReply K) (encOption encNat) :=
  keptScanOnStack K ((descriptorKeptIndexProc m l K N).comap (fun i => i.row.query)
    (encRow_query_budget (budget_parameterRow m K)))

private noncomputable def resolveUpdateController (m l K N rate : ℕ) :
    Proc (encParameters m K) (encRoute K) (encReply K) (encReply K) :=
  ((keptIndexOnStack m l K N).seq (resolvedUpdateProc m K) (.inl (.inr none))).guard
    (.inr zeroDig) (validUnscaledPlace_space m K rate)

open Cslib.StreamArithmetic
  (IndexedDigitOffset encIndexedDigitOffset encIndexedDigitRequest RankPar rankDigits)

/-- Read a rank operand at the raw candidate index and requested place. -/
@[expose] def rankOperandRoute (threshold : Bool) (index place : ℕ) : Route K :=
  .inr (.inr (.inr (.inr ⟨.rankOperand threshold, index⟩), ⟨0, place⟩))

private def groupRankAsk (threshold : Bool) (i : Parameters m K) (q : Option IndexedDigitOffset) :
    Route K :=
  (IndexedDigitOffset.decodeRequest i.signalRead.place q).elim
    (.inl (.inr none)) (fun (c, t) => rankOperandRoute threshold c t)

private theorem groupRankAsk_space (m K : ℕ) (threshold : Bool) :
    ComputableInSpace (fun x : Parameters m K × Option IndexedDigitOffset =>
      groupRankAsk threshold x.1 x.2)
      (encPair (encParameters m K) (encOption encIndexedDigitOffset)) (encRoute K)
      fun x => (encPair (encParameters m K) (encOption encIndexedDigitOffset) x).length := by
  have hc := encRawRowAddress_mk_budget (budget_const (.rankOperand threshold : RawRowReadKind))
    (fst encNat encNat)
  have ht := encRowSignalRead_mk_budget (budget_const 0) (snd encNat encNat)
  have h := budget_sumInr (encB := encContributionRequest K)
    (budget_sumInr (encB := encCall)
      (budget_prod (budget_sumInr (encB := encFinite RowReadKind)
        (budget_sumInr (encB := encOption encNat) hc)) ht))
  have hr := optionElim (encE := encRoute K) (.inl (.inr none)) h
  have ht := encRowSignalRead_place_budget
    (budget_comp_linear (budget_parameterRead m K)
      (fst (encParameters m K) (encOption encIndexedDigitOffset)))
  have hq := IndexedDigitOffset.budget_decodeRequest ht
    (snd (encParameters m K) (encOption encIndexedDigitOffset))
  refine (budget_comp_linear hr hq).of_enc_eq ?_
  rintro ⟨i, r⟩
  cases h : IndexedDigitOffset.decodeRequest i.signalRead.place r <;>
    simp [groupRankAsk, rankOperandRoute, h]

private def Parameters.rankReadReady (l N rate : ℕ) (threshold : Bool)
    (lookahead : ℕ) (i : Parameters m K) : Bool :=
  i.forward.context.row.isSome &&
    decide (rankReadBound m l N rate threshold lookahead i.signalRead.place i.row.query.slack)

private theorem rankReadReady_space (m l K N rate : ℕ) (threshold : Bool) (lookahead : ℕ) :
    ComputableInSpace (Parameters.rankReadReady (m := m) (K := K) l N rate threshold lookahead)
      (encParameters m K) encBool fun i => (encParameters m K i).length := by
  let e := encParameters m K
  have hi := budget_id (enc := e) (.refl _)
  have hr := encContext_row_budget (budget_comp_linear (invocationContext_inSpace m K)
    (encParameters_forward_budget m K hi))
  have hs := budget_comp_linear KeptVisitInput.slack_space
    (encRow_query_budget (budget_parameterRow m K))
  have hw := budget_descriptorSumWidth m l N hs
  have hp := encRowSignalRead_place_budget (budget_parameterRead m K)
  have hx := budget_natAdd (budget_natAdd (budget_natAdd hp (budget_const lookahead))
    (budget_const (rankSizeReserve threshold))) (budget_natAdd hw (budget_const 8))
  exact budget_boolAnd (budget_optionIsSome hr)
    (budget_natLe hx (budget_natMul (budget_const rate) hs))

private theorem Parameters.rankReadReady_iff (i : Parameters m K) {r : Row m}
    (hrow : i.forward.context.row = some r) (l N rate : ℕ) (threshold : Bool) (lookahead : ℕ) :
    i.rankReadReady l N rate threshold lookahead = true ↔
      rankReadBound m l N rate threshold lookahead i.signalRead.place r.slack := by
  have hr : i.row = r := by simp [Parameters.row, hrow]
  simp [Parameters.rankReadReady, hrow, hr, Row.slack, KeptVisitInput.slack]

private noncomputable def groupRankController (m l K N rate : ℕ) (threshold : Bool) :
    Proc (encParameters m K) (encRoute K) (encReply K) (encReply K) :=
  let args (i : Parameters m K) := (i.row.query, i.signalRead.place)
  let hargs := budget_prod (encRow_query_budget (budget_parameterRow m K))
    (encRowSignalRead_place_budget (budget_parameterRead m K))
  let p := (descriptorGroupRankProc m l K N threshold).comap args hargs
  liftRowRead (p.guard zeroDig (rankReadReady_space m l K N rate threshold 4))
    (fun x => groupRankAsk threshold x.1 x.2) (groupRankAsk_space m K threshold)

/-- Identify the raw operand of a group rank. The candidate itself has already been
installed in the replayed row. -/
def Parameters.rankOperand (i : Parameters m K) : Option Bool :=
  match i.current with
  | .inr (.inr (.inr (.inr ⟨.rankOperand t, _⟩), _)) => some t
  | _ => none

private theorem rankOperand_space (m K : ℕ) :
    ComputableInSpace (Parameters.rankOperand (m := m) (K := K)) (encParameters m K)
      (encOption encBool) fun i => (encParameters m K i).length := by
  have h := budget_comp_linear (rowRead_inSpace K)
    (encParameters_current_budget m K (budget_id (.refl _)))
  have read := budget_finite (encC := encOption encBool)
    (fun k : RawRowReadKind => match k with | .rankOperand t => some t | _ => none)
    (encRawRowAddress_kind_budget (budget_id (.refl _)))
  have right := sumElim (budget_const (encIn := encOption encNat) none) read
  have target := sumElim (budget_const (encIn := encFinite RowReadKind) none) right
  refine (budget_comp_linear (optionElim none
    (budget_comp_linear target (fst encRowReadTarget encRowSignalRead))) h).of_enc_eq ?_
  rintro ⟨_, (q | q) | (q | ⟨op | (ordinal | ⟨mode, c⟩), q⟩), _⟩
  all_goals try rfl
  cases mode <;> rfl

private def rankRepresentative (K : ℕ) : Route K :=
  .inl (.inl (.retention (.inl ())))

private def rankDigitKind (threshold : Bool) : RowReadKind :=
  if threshold then .expression (RowExprProgram.root (.size false)) else .input

/-- The digit request made after the rank operand passes its representative guard. -/
def rankDigitRoute (threshold : Bool) (place : ℕ) : Route K :=
  .inr (.inr (.inl (rankDigitKind threshold), ⟨0, place⟩))

private noncomputable def rankRepresentativeProc (m K : ℕ) :
    Proc (encParameters m K) (encRoute K) (encReply K) encBool :=
  Proc.ask (fun _ => rankRepresentative K) (fun x => boolReply x.2)
    (budget_const _) (budget_comp_linear (boolReply_space K) (snd (encParameters m K) (encReply K)))

private noncomputable def rankSelectedProc (m K : ℕ) (threshold : Bool) :
    Proc (encPair (encParameters m K) encBool) (encRoute K) (encReply K) (encReply K) :=
  let e := encPair (encParameters m K) encBool
  let hread := budget_comp_linear (budget_parameterRead m K) (fst (encParameters m K) encBool)
  let call := encRowSignalRead_mk_budget (budget_const 0) (encRowSignalRead_place_budget hread)
  let mode := budget_const (encB := encFinite RowReadKind) (rankDigitKind threshold)
  let ask := budget_sumInr (encB := encContributionRequest K)
    (budget_sumInr (encB := encCall)
      (budget_prod (budget_sumInl (encC := encSum (encOption encNat) encRawRowAddress) mode) call))
  (Proc.ask (fun x => rankDigitRoute threshold x.1.signalRead.place) Prod.snd
    ask (snd e (encReply K))).guard (.inr zeroDig) (snd (encParameters m K) encBool)

private def Parameters.rankOperandEnabled (l N rate : ℕ) (threshold : Bool)
    (i : Parameters m K) : Bool :=
  i.rankOperand.isSome && (i.rankReadReady l N rate threshold 0 &&
    i.row.query.validCandidate m l K N)

private noncomputable def rankOperandController (m l K N rate : ℕ) (threshold : Bool) :
    Proc (encParameters m K) (encRoute K) (encReply K) (encReply K) :=
  ((rankRepresentativeProc m K).seq (rankSelectedProc m K threshold) (.inl (.inr none))).guard
    (.inr zeroDig) (budget_boolAnd (budget_optionIsSome (rankOperand_space m K))
      (budget_boolAnd (rankReadReady_space m l K N rate threshold 0)
        (budget_comp_linear (KeptVisitInput.validCandidate_space m l K N)
          (encRow_query_budget (budget_parameterRow m K)))))

/-- The arithmetic request that supplies a leaf of a row expression. -/
@[expose] def expressionLeaf : (p : RowExprProgram) → p.Operand → RowReadKind × Fin 2
  | .size _, signal => (.input, signal)
  | .threshold _, .oldDefault => (.thresholdInput false, 0)
  | .threshold _, .floor => (.thresholdInput true, 0)
  | .threshold _, .rank => (.groupRank true, 0)
  | .quarterDefault, .oldDefault => (.thresholdInput false, 0)
  | .quarterDefault, .threshold => (.expression (RowExprProgram.root (.threshold false)), 0)
  | .quarterDefault, .firstRank => (.groupRank false, 0)
  | .entry _, .halfSize => (.expression (RowExprProgram.root (.size true)), 0)
  | .entry _, .threshold => (.expression (RowExprProgram.root (.threshold false)), 0)
  | .entry signal, .coordinate => (.input, signal)
  | .entry signal, .quarterDefault =>
    if signal = 0 then (.expression (RowExprProgram.root .quarterDefault), 0) else (.zero, 0)

/-- The operand kinds used by a program's own leaves and by its nested expressions. -/
inductive RowExprProgram.Reads : RowExprProgram → RowReadKind → Prop
  | leaf {p : RowExprProgram} (label : p.Operand) : Reads p (expressionLeaf p label).1
  | nested {p : RowExprProgram} {sub : RowExprProgram.Node} {kind : RowReadKind}
      (label : p.Operand) (route : (expressionLeaf p label).1 = .expression sub)
      (read : Reads sub.1 kind) : Reads p kind

/-- A size computation only reads the two input coordinates. -/
theorem RowExprProgram.Reads.size_eq_input {half : Bool} {kind : RowReadKind}
    (h : Reads (.size half) kind) : kind = .input := by
  cases h with
  | leaf => rfl
  | nested _ h => cases h

/-- The digit reserve for a scheduled read, before the common row-input allowance. -/
def RowReadKind.reserve : RowReadKind → ℕ
  | .expression ⟨p, node⟩ => node.val.depth * gapBound p.expr + p.reserve
  | .groupRank threshold => 4 + rankSizeReserve threshold
  | _ => 0

private theorem expressionLeaf_reserve (p : RowExprProgram) (label : p.Operand) :
    (expressionLeaf p label).1.reserve ≤ p.reserve := by
  cases p with
  | size half => exact Nat.zero_le _
  | threshold buffered =>
    cases label
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact le_rfl
  | quarterDefault =>
    cases label
    · exact Nat.zero_le _
    · exact Nat.le_max_left ..
    · exact Nat.le_max_right ..
  | entry signal =>
    cases label with
    | halfSize => exact Nat.le_max_left ..
    | threshold => exact (Nat.le_max_left ..).trans (Nat.le_max_right ..)
    | coordinate => exact Nat.zero_le _
    | quarterDefault =>
      by_cases h : signal = 0
      · simp only [expressionLeaf, h, ↓reduceIte]
        change RowExprProgram.quarterDefault.depthBudget + defaultOperandReserve ≤
          max (RowExprProgram.size true).depthBudget
            (max exactThresholdBudget
              (RowExprProgram.quarterDefault.depthBudget + defaultOperandReserve))
        exact (Nat.le_max_right ..).trans (Nat.le_max_right ..)
      · simp [expressionLeaf, h, RowReadKind.reserve]

private def expressionTarget (p : RowExprProgram) (node : p.expr.ScheduledNode) :
    RowReadKind × Fin 2 :=
  (node.val.leaf?).elim (.expression ⟨p, node⟩, 0) (expressionLeaf p)

/-- A numeric child calls another node, an operand of the selected program, or the restoring
idle route. Each call retains the producing group and selected candidate. -/
def expressionAsk (p : RowExprProgram) (q : Option p.expr.OperandCall) : Route K :=
  q.elim (.inl (.inr none)) fun r =>
    let target := expressionTarget p r.node
    .inr (.inr (.inl target.1, ⟨target.2, r.place⟩))

/-- The canonical operands of each row expression, in the units of the retention streams. -/
@[expose] noncomputable def RowExprProgram.operandDigits {ι : Type} (x : RetentionInputDigits ι)
    (floor : ℕ → Dig) (positions : ℕ → Option ι) (capacity rank count : ℕ) (y : ι) :
    (program : RowExprProgram) → program.Operand → ℕ → Dig
  | .size _ => x.entry y
  | .threshold _ => x.cutoffOperand floor positions capacity count
  | .quarterDefault => x.defaultOperand floor positions capacity rank count
  | .entry signal => x.entryUpdateOperand floor positions capacity rank count y signal

/-- The digits supplied by input, rank, floor, and old-default requests. An expression
request is evaluated by its numeric controller. -/
@[expose] noncomputable def rowOperandDigit {ι : Type} (x : RetentionInputDigits ι)
    (floor : ℕ → Dig) (positions : ℕ → Option ι) (capacity rank count : ℕ) (y : ι) :
    RowReadKind → Fin 2 → ℕ → Option Dig
  | .input, signal, t => some (x.entry y signal t)
  | .groupRank threshold, _, t =>
    some (rankDigits (if threshold then capacity else rank) count
      (x.groupRankOperand threshold positions) t)
  | .thresholdInput true, _, t => some (floor t)
  | .thresholdInput false, _, t => some (x.oldDefault t)
  | .zero, _, _ => some zeroDig
  | _, _, _ => none

private theorem expressionAsk_space (K : ℕ) (p : RowExprProgram) :
    ComputableInSpace (expressionAsk (K := K) p) (encScheduledRequest p.expr)
      (encRoute K) fun q => (encScheduledRequest p.expr q).length := by
  let e := encOperandCall p.expr
  have h := budget_id (enc := e) (.refl _)
  have ht := budget_finite (encC := encPair (encFinite RowReadKind) (encFinite (Fin 2)))
    (expressionTarget p) (encOperandCall_node_budget p.expr h)
  let yes := budget_sumInr (encB := encContributionRequest K)
    (budget_sumInr (encB := encCall)
      (budget_prod (budget_sumInl (encC := encSum (encOption encNat) encRawRowAddress) ht.fst')
        (encRowSignalRead_mk_budget ht.snd' (encOperandCall_place_budget p.expr h))))
  exact optionElim (.inl (.inr none)) yes

private def Parameters.expressionCap (l N rate : ℕ) (p : RowExprProgram)
    (i : Parameters m K) : ℕ :=
  rate * i.row.query.slack - (descriptorSumWidth m l N i.row.query.slack + 8 + p.reserve)

private theorem budget_expressionAllowance {γ : Type} {enc : γ ↪ List Bool}
    {d S : γ → ℕ} (m l N : ℕ) (p : RowExprProgram) (hd : ComputableInSpace d enc encNat S) :
    ComputableInSpace (fun x => descriptorSumWidth m l N (d x) + 8 + p.reserve) enc encNat S :=
  budget_natAdd (budget_natAdd (budget_descriptorSumWidth m l N hd) (budget_const 8))
    (budget_const p.reserve)

private theorem expressionCap_space (m l K N rate : ℕ) (p : RowExprProgram) :
    ComputableInSpace (Parameters.expressionCap (m := m) (K := K) l N rate p)
      (encParameters m K) encNat fun i => (encParameters m K i).length := by
  have hs := budget_comp_linear KeptVisitInput.slack_space
    (encRow_query_budget (budget_parameterRow m K))
  exact budget_natSub (budget_natMul (budget_const rate) hs)
    (budget_expressionAllowance m l N p hs)

private theorem expressionNode_main (p : RowExprProgram) (node : p.expr.ScheduledNode) :
    ∃ e : Cslib.StreamArithmetic.NumExpr p.Operand,
      node.val = .main e ∧ e.height ≤ p.expr.height := by
  obtain ⟨e, he, _, hh⟩ := p.shape.1.node_main node.property
  exact ⟨e, he, hh⟩

private theorem expressionNode_eq_leaf (p : RowExprProgram) (node : p.expr.ScheduledNode)
    {label : p.Operand} (h : node.val.leaf? = some label) : node.val = .main (.leaf label) := by
  obtain ⟨e, he, _⟩ := expressionNode_main p node
  have hc : (NumNode.main e).leaf? = some label := he ▸ h
  rw [he]
  cases e <;> simp only [NumNode.leaf?, Option.some.injEq, reduceCtorEq] at hc
  subst label
  rfl

private theorem expressionNode_clock (p : RowExprProgram) (node : p.expr.ScheduledNode)
    (place : ℕ) : node.val.clock place 0 = place := by
  obtain ⟨e, he, _⟩ := expressionNode_main p node
  rw [he, NumNode.clock]

private theorem expressionNode_depth (p : RowExprProgram) (node : p.expr.ScheduledNode) :
    node.val.depth < 32 := by
  obtain ⟨e, he, hh⟩ := expressionNode_main p node
  rw [he, NumNode.depth]
  exact hh.trans_lt p.shape.2

private def Parameters.expressionContext (l N rate : ℕ) (p : RowExprProgram)
    (node : p.expr.ScheduledNode) (i : Parameters m K) : p.expr.ScheduleContext :=
  ⟨i.expressionCap l N rate p, some node, i.signalRead.place, 0⟩

private theorem expressionContext_space (m l K N rate : ℕ) (p : RowExprProgram)
    (node : p.expr.ScheduledNode) :
    ComputableInSpace (Parameters.expressionContext (m := m) (K := K) l N rate p node)
      (encParameters m K) (encScheduleContext p.expr)
      fun i => (encParameters m K i).length := by
  let e := encParameters m K
  have hl : (fun i : Parameters m K => i.row.query.slack) ≼ fun i => (e i).length := by
    have hb := encKeptVisitInput_budget_budget
      (encRow_query_budget (budget_parameterRow m K))
    have hlen : (fun i : Parameters m K => i.row.query.budget) ≼ fun i => (e i).length := by
      simpa only [encUnary_apply, List.length_replicate] using hb.length_le
    exact (BigOLe.of_le (fun _ => dyadicSlack_groups_le _ _)).trans (hlen.add (.const 1 _))
  have hbound : (fun i : Parameters m K => i.expressionCap l N rate p) ≼ fun i => (e i).length :=
    (BigOLe.of_le fun _ => Nat.sub_le ..).trans (hl.const_mul rate)
  have hcap := budget_comp (of_inO ComputableInO.natToUnary) (expressionCap_space m l K N rate p)
    hbound
  exact encScheduleContext_mk_budget p.expr hcap (budget_const (some node))
    (encRowSignalRead_place_budget (budget_parameterRead m K)) (budget_const 0)

private def Parameters.expressionEnabled (l N rate : ℕ) (p : RowExprProgram)
    (node : p.expr.ScheduledNode) (i : Parameters m K) : Bool :=
  i.forward.context.row.isSome && (!p.needsCandidate || i.row.query.validCandidate m l K N) &&
    decide (i.signalRead.place + node.val.depth * gapBound p.expr +
      (descriptorSumWidth m l N i.row.query.slack + 8 + p.reserve) ≤ rate * i.row.query.slack)

private theorem expressionEnabled_space (m l K N rate : ℕ) (p : RowExprProgram)
    (node : p.expr.ScheduledNode) :
    ComputableInSpace (Parameters.expressionEnabled (m := m) (K := K) l N rate p node)
      (encParameters m K) encBool fun i => (encParameters m K i).length := by
  have hr := encContext_row_budget (budget_comp_linear (invocationContext_inSpace m K)
    (encParameters_forward_budget m K (budget_id (.refl _))))
  have hq := encRow_query_budget (budget_parameterRow m K)
  have hs := budget_comp_linear KeptVisitInput.slack_space hq
  have hplace := encRowSignalRead_place_budget (budget_parameterRead m K)
  exact budget_boolAnd (budget_boolAnd (budget_optionIsSome hr)
    (budget_boolOr (budget_const (!p.needsCandidate))
      (budget_comp_linear (KeptVisitInput.validCandidate_space m l K N) hq)))
    (budget_natLe (budget_natAdd (budget_natAdd hplace
      (budget_const (node.val.depth * gapBound p.expr)))
      (budget_expressionAllowance m l N p hs)) (budget_natMul (budget_const rate) hs))

private theorem expressionContext_legal {i : Parameters m K} {l N rate : ℕ}
    {p : RowExprProgram} {node : p.expr.ScheduledNode}
    (h : i.expressionEnabled l N rate p node = true) :
    (i.expressionContext l N rate p node).Legal (i.expressionCap l N rate p) (gapBound p.expr) := by
  have hb := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  have hroom : i.signalRead.place + node.val.depth * gapBound p.expr ≤
      i.expressionCap l N rate p := by
    unfold Parameters.expressionCap
    omega
  unfold ScheduleContext.Legal
  refine ⟨rfl, (Nat.le_add_right ..).trans hroom, Nat.zero_le _, fun n hn => ?_⟩
  have he : node = n := Option.some.inj hn
  subst n
  exact (expressionNode_clock p node i.signalRead.place).symm ▸ hroom

private noncomputable def expressionController (m l K N rate : ℕ) (p : RowExprProgram)
    (node : p.expr.ScheduledNode) :
    Proc (encParameters m K) (encRoute K) (encReply K) (encReply K) :=
  let proc := (ScheduleContext.proc node).comap (Parameters.expressionContext l N rate p node)
    (expressionContext_space m l K N rate p node)
  liftRowRead (proc.guard zeroDig (expressionEnabled_space m l K N rate p node))
    (fun x => expressionAsk p x.2)
    (budget_comp_linear (expressionAsk_space K p)
      (snd (encParameters m K) (encScheduledRequest p.expr)))

private theorem expressionController_saved {l N rate : ℕ} {p : RowExprProgram}
    {node : p.expr.ScheduledNode} {i : Parameters m K}
    {z : (expressionController m l K N rate p node).Z} {req : Route K}
    (hs : (expressionController m l K N rate p node).Saves i z req) :
    i.expressionEnabled l N rate p node = true ∧
      ∃ q, (ScheduleContext.proc node).Saves (i.expressionContext l N rate p node) z q ∧
        req = expressionAsk p q := by
  change ∃ q, (if i.expressionEnabled l N rate p node then
    (ScheduleContext.proc node).Saves (i.expressionContext l N rate p node) z q
    else False) ∧ req = expressionAsk p q at hs
  obtain ⟨q, hs, hq⟩ := hs
  split at hs
  · exact ⟨‹_›, q, hs, hq⟩
  · exact hs.elim

private theorem run_expressionController {S : Type} (m l K N rate : ℕ) (p : RowExprProgram)
    (node : p.expr.ScheduledNode) (i : Parameters m K) (oracle : Route K → S → Reply K × S)
    (digits : p.Operand → ℕ → Dig) (state : S)
    (hguard : i.expressionEnabled l N rate p node = true) (hleaf : node.val.leaf? = none)
    (hread : ∀ {z q}, (expressionController m l K N rate p node).Saves i z (expressionAsk p q) →
      let result := oracle (expressionAsk p q) state
      (result.1.elim (fun _ => zeroDig) id, result.2) =
        node.answer i.signalRead.place 0 (fun signal t s => (digits signal t, s)) q state) :
    ((expressionController m l K N rate p node).script i).run oracle state =
      (.inr (NumCtx.dig digits ⟨node.val, i.signalRead.place, 0⟩), state) := by
  let c := i.expressionContext l N rate p node
  let proc := ScheduleContext.proc node
  let localProc := proc.comap (Parameters.expressionContext l N rate p node)
    (expressionContext_space m l K N rate p node)
  let guard := localProc.guard zeroDig (expressionEnabled_space m l K N rate p node)
  let read (q : Route K) (s : S) :=
    let result := oracle q s
    (result.1.elim (fun _ => zeroDig) id, result.2)
  let ideal := node.answer i.signalRead.place 0 (fun signal t (s : S) => (digits signal t, s))
  have hc := expressionContext_legal hguard
  have hideal : (proc.script c).run ideal state =
      (NumCtx.dig digits ⟨node.val, i.signalRead.place, 0⟩, state) :=
    (ScheduleContext.run_proc node c hleaf hc.2.1 hc.2.2.1 _ _).trans
      (NumCtx.run_eq_dig digits (fun _ _ => rfl) _)
  have hrun := proc.runsTo_raw c ideal state
  rw [hideal] at hrun
  have hagree (z : proc.Z) (q : Option p.expr.OperandCall) (s : S) (hs : proc.Saves c z q)
      (hm : s = state) : ideal q s = read (expressionAsk p q) s ∧ (ideal q s).2 = state := by
    subst s
    have hs' : (expressionController m l K N rate p node).Saves i z (expressionAsk p q) := by
      change ∃ r, (if i.expressionEnabled l N rate p node then proc.Saves c z r else False) ∧
        expressionAsk p q = expressionAsk p r
      exact ⟨q, by simpa only [hguard, ↓reduceIte] using hs, rfl⟩
    refine ⟨(hread (q := q) hs').symm, ?_⟩
    cases q with
    | none => simp only [ideal, ScheduledNode.answer]
    | some r =>
      simp only [ideal, ScheduledNode.answer, NumCtx.run_eq_dig digits (fun _ _ => rfl)]
  have heq := (proc.runsTo_raw c (fun q => read (expressionAsk p q)) state).unique
    (hrun.congr (Inv := (· = state)) hagree rfl).1
  simp only [expressionController, liftRowRead, Proc.script_map, Script.run_bind]
  rw [Proc.run_mapAns _ _ (oracle := read) (fun _ _ => rfl)]
  change (let result := ((guard.script i).mapAsk (expressionAsk p)).run read state
    ((.inr result.1 : Reply K), result.2)) = _
  rw [Proc.run_mapAsk (expressionAsk p) _ (fun _ _ => rfl)]
  dsimp only [guard]
  rw [Proc.run_guard]
  simp only [hguard, ↓reduceIte, localProc, Proc.script_comap]
  rw [← show c = i.expressionContext l N rate p node from rfl, heq]

private inductive ArithmeticKind where
  | contribution
  | row (increment : Bool)
  | previous
  | oldDefault
  | clamp
  | resolveUpdate
  | groupRank (threshold : Bool)
  | rankOperand (threshold : Bool)
  | expression (node : RowExprProgram.Node)
  deriving Fintype

section System

variable {α : Type} {encA : α ↪ List Bool}

/-- The framed binary cursor followed by the catalytic memory. -/
abbrev encState := encPair encNat encVertexMemory

variable (P : ProcSystem encA (encInvocation m K) (encRequest K) (encReply K) encState)

private theorem forwardAsk_space (m K : ℕ) :
    ComputableInSpace (fun x : Parameters m K × Request K => forwardRoute x.2)
      (encPair (encParameters m K) (encRequest K)) (encRoute K) fun x =>
        (encPair (encParameters m K) (encRequest K) x).length :=
  budget_comp_linear (forwardRoute_space K) (snd (encParameters m K) (encRequest K))

private noncomputable def ctrl (l N rate : ℕ) :
    P.κ ⊕ ArithmeticKind → RawProc (encParameters m K) (encRoute K) (encReply K) (encReply K)
  | .inl k => ((P.proc k).comap Parameters.forward
      (encParameters_forward_budget m K (budget_id (.refl _)))).mapAsk
        (fun (_, req) => forwardRoute req) (forwardAsk_space m K)
  | .inr .contribution => (contributionController m l K N rate).raw
  | .inr (.row increment) => (groupController m l K N rate increment).raw
  | .inr .previous => (previousController m l K N rate).raw
  | .inr .oldDefault => (oldDefaultController m K rate).raw
  | .inr .clamp => (clampController m K rate).raw
  | .inr .resolveUpdate => (resolveUpdateController m l K N rate).raw
  | .inr (.groupRank threshold) => (groupRankController m l K N rate threshold).raw
  | .inr (.rankOperand threshold) => (rankOperandController m l K N rate threshold).raw
  | .inr (.expression ⟨p, node⟩) => (expressionController m l K N rate p node).raw

private abbrev Frame (l N rate : ℕ) :=
  Route K × Option (Σ k, (ctrl P l N rate k).Z)

private noncomputable abbrev encFrame (l N rate : ℕ) : Frame P l N rate ↪ List Bool :=
  let _ := P.finite
  encPair (encRoute K) (encOption (encSigma (encFinite (P.κ ⊕ ArithmeticKind))
    fun k => (ctrl P l N rate k).enc))

private abbrev Trace (l N rate : ℕ) := Route K × List (Frame P l N rate)

private noncomputable abbrev encTrace (l N rate : ℕ) : Trace P l N rate ↪ List Bool :=
  encPair (encRoute K) (encList (encFrame P l N rate))

private def projectFrame (l N rate : ℕ) (f : Frame P l N rate) : Option P.Frame :=
  f.1.replay.map fun q => (q, none)

private def project (l N rate : ℕ) (x : Trace P l N rate) :
    Request K × List P.Frame :=
  (x.1.replay.getD (.row .enter), x.2.filterMap (projectFrame P l N rate))

private noncomputable abbrev encProjected :=
  encPair (encRequest K) (encList P.encFrame)

private theorem project_inSpace (l N rate : ℕ) :
    ComputableInSpace (project P l N rate) (encTrace P l N rate) (encProjected P)
      fun x => (encTrace P l N rate x).length := by
  let _ := P.finite
  let ef := encFrame P l N rate
  let el := encList P.encFrame
  let er := encRoute K
  let ez := encOption P.encZ
  let es := encOption (encSigma (encFinite (P.κ ⊕ ArithmeticKind)) fun k => (ctrl P l N rate k).enc)
  have ho : ComputableInSpace (projectFrame P l N rate) ef (encOption P.encFrame)
      fun x => (ef x).length := by
    have h := optionElim (encE := encOption P.encFrame) none
      (budget_optionSome (budget_prod (budget_id (enc := encRequest K) (.refl _))
        (budget_const (encB := ez) none)))
    refine (budget_comp_linear h (budget_comp_linear (replay_inSpace K) (fst er _))).of_enc_eq ?_
    intro f
    cases hq : f.1.replay <;> simp [projectFrame, hq]
  let step (f : Frame P l N rate) (r : List P.Frame) :=
    (projectFrame P l N rate f).elim r (fun x => x :: r)
  have hstep : ComputableInSpace (fun x => step x.2 x.1) (encPair el ef) el
      fun x => (encPair el ef x).length := by
    let b := fst el ef
    let a := budget_comp_linear ho (snd el ef)
    have h' := optionElimSnd (budget_id (enc := el) (.refl _))
      (budget_cons (snd el P.encFrame) (fst el P.encFrame))
    exact (budget_comp_linear h' (budget_prod b a)).of_enc_eq fun ⟨r, f⟩ => by
      cases hf : projectFrame P l N rate f <;> simp [step, hf]
  have hg (f : Frame P l N rate) (r : List P.Frame) :
      (el (step f r)).length ≤ (el r).length + 20 * ((ef f).length + 1) := by
    obtain ⟨route, z⟩ := f
    cases hq : route.replay with
    | none =>
      have hs : step (route, z) r = r := by simp [step, projectFrame, hq]
      rw [hs]
      exact Nat.le_add_right ..
    | some q =>
      have hlen := length_replay K hq
      have hf : (encRoute K route).length ≤ (ef (route, z)).length :=
        length_le_encPair_left er es (route, z)
      have hs : step (route, z) r = (q, none) :: r := by
        simp [step, projectFrame, hq]
      rw [hs]
      simp only [encList_cons, List.length_append, length_frame, ProcSystem.encFrame,
        length_encPair, encOption_none, List.length_nil, el]
      omega
  have hl := budget_foldr hstep hg (snd er (encList ef)) (budget_const [])
  have hq := budget_optionGetD (.row .enter) (budget_comp_linear (replay_inSpace K)
    (fst er (encList ef)))
  refine (budget_prod hq hl).of_enc_eq ?_
  rintro ⟨q, waiting⟩
  apply congrArg (encProjected P)
  change (q.replay.getD (.row .enter), waiting.filterMap (projectFrame P l N rate)) =
    (q.replay.getD (.row .enter), waiting.foldr step [])
  apply congrArg (Prod.mk (q.replay.getD (.row .enter)))
  induction waiting with
  | nil => rfl
  | cons f waiting ih =>
    simp only [List.foldr_cons, List.filterMap_cons, ih, step]
    cases projectFrame P l N rate f <;> rfl

private def Route.contribution : Route K → Option Call
  | .inr (.inl c) => some c
  | _ => none

private theorem contribution_inSpace (K : ℕ) :
    ComputableInSpace (Route.contribution (K := K)) (encRoute K) (encOption encCall)
      fun r => (encRoute K r).length :=
  (sumElim (budget_const none)
    (sumElim (budget_optionSome (budget_id (.refl _))) (budget_const none))).of_enc_eq
      fun q => by rcases q with (r | r) | (r | r) <;> rfl

private def activeCall (active parent : Route K) : Option Call :=
  active.elim (fun _ => parent.contribution) (Sum.elim some (fun _ => none))

private theorem activeCall_inSpace (K : ℕ) :
    ComputableInSpace (fun x : Route K × Route K => activeCall x.1 x.2)
      (encPair (encRoute K) (encRoute K)) (encOption encCall)
      fun x => (encPair (encRoute K) (encRoute K) x).length := by
  have hr := budget_comp_linear (contribution_inSpace K)
    (fst (encRoute K) (encContributionRequest K))
  have hl := budget_comp_linear
    (sumElim (budget_optionSome (budget_id (enc := encCall) (.refl _))) (budget_const none))
    (snd (encRoute K) encArithmeticCall)
  have h := sumElimSnd hr hl
  exact (budget_comp_linear h (budget_prod (snd (encRoute K) (encRoute K))
    (fst (encRoute K) (encRoute K)))).of_enc_eq fun ⟨q, _⟩ => by rcases q with q | (q | q) <;> rfl

private def parameters (l N rate : ℕ) (x : Trace P l N rate × α) : Parameters m K :=
  let (trace, a) := x
  let (q, waiting) := trace
  let parent := (waiting.headD (.inl (.inr none), none)).1
  ⟨P.par (project P l N rate trace, a), q, activeCall q parent⟩

private theorem parameters_inSpace (l N rate : ℕ) :
    ComputableInSpace (parameters P l N rate) (encPair (encTrace P l N rate) encA)
      (encParameters m K) fun x => (encTrace P l N rate x.1).length +
        Nat.log2 (encA x.2).length := by
  let et := encTrace P l N rate
  let V (x : Trace P l N rate × α) := (et x.1).length + Nat.log2 (encA x.2).length
  have hcover : CoversContext et encA V := .refl _
  have hinput : (fun x : Trace P l N rate × α => Nat.log2 (encA x.2).length) ≼ V :=
    .of_le fun _ => Nat.le_add_left _ _
  have regs := budget_registers hcover
  have hproj := budget_comp_linear (project_inSpace P l N rate) regs
  have hf := budget_let (S := fun a => Nat.log2 (encA a).length) hproj
    P.par_space hcover hinput
  have hparent := budget_headD (.inl (.inr none), none) regs.snd'
  have hc := budget_comp_linear (activeCall_inSpace K) (budget_prod regs.fst' hparent.fst')
  exact encParameters_mk_budget m K hf regs.fst' hc

private def kind :
    Route K → Option (P.κ ⊕ ArithmeticKind)
  | .inl (.inl req) => (P.kind req).map .inl
  | .inl (.inr _) => none
  | .inr (.inl _) => some (.inr .contribution)
  | .inr (.inr (.inl .increment, _)) => some (.inr (.row true))
  | .inr (.inr (.inl .input, _)) => some (.inr (.row false))
  | .inr (.inr (.inl .previousEntry, _)) => some (.inr .previous)
  | .inr (.inr (.inl .resolveUpdate, _)) => some (.inr .resolveUpdate)
  | .inr (.inr (.inl (.groupRank t), _)) => some (.inr (.groupRank t))
  | .inr (.inr (.inl (.expression node), _)) => some (.inr (.expression node))
  | .inr (.inr (.inl (.thresholdInput false), _)) => some (.inr .oldDefault)
  | .inr (.inr (.inl (.thresholdInput true), _)) => none
  | .inr (.inr (.inl .zero, _)) => none
  | .inr (.inr (.inr (.inl _), _)) => some (.inr .clamp)
  | .inr (.inr (.inr (.inr address), call)) =>
    match address.kind with
    | .input => some (.inr (.row false))
    | .update => some (.inr (.expression (RowExprProgram.root (.entry call.signal))))
    | .rankOperand t => some (.inr (.rankOperand t))

private theorem kind_inSpace :
    let _ := P.finite
    ComputableInSpace (kind P) (encRoute K) (encOption (encFinite (P.κ ⊕ ArithmeticKind)))
      fun q => (encRoute K q).length := by
  let _ := P.finite
  let e := encOption (encFinite (P.κ ⊕ ArithmeticKind))
  have hk := budget_comp_linear (optionElim (encE := e) none (of_finite (some ∘ Sum.inl)))
    P.kind_space
  have hop := of_finite (encIn := encFinite RowReadKind) (encB := e) (fun op : RowReadKind =>
    match op with
    | .input => some (.inr (.row false))
    | .increment => some (.inr (.row true))
    | .previousEntry => some (.inr .previous)
    | .resolveUpdate => some (.inr .resolveUpdate)
    | .groupRank t => some (.inr (.groupRank t))
    | .expression node => some (.inr (.expression node))
    | .thresholdInput false => some (.inr .oldDefault)
    | .thresholdInput true => none
    | .zero => none)
  have hraw := budget_finite (encC := e)
    (fun x : RawRowReadKind × Fin 2 => match x.1 with
      | .input => some (.inr (.row false))
      | .update => some (.inr (.expression (RowExprProgram.root (.entry x.2))))
      | .rankOperand t => some (.inr (.rankOperand t)))
    (budget_prod (encRawRowAddress_kind_budget (fst encRawRowAddress encRowSignalRead))
      (encRowSignalRead_signal_budget (snd encRawRowAddress encRowSignalRead)))
  have ht := sumElimFst
    (budget_comp_linear hop (fst (encFinite RowReadKind) encRowSignalRead))
    (sumElimFst (budget_const (encIn := encPair (encOption encNat) encRowSignalRead)
      (encB := e) (some (.inr .clamp))) hraw)
  refine (sumElim (sumElim hk (budget_const (encIn := encNumReq) (encB := e) none))
    (sumElim (budget_const (encIn := encCall) (some (.inr .contribution))) ht)).of_enc_eq ?_
  rintro ((q | q) | (q | q))
  · cases h : P.kind q <;> simp [kind, h, e]
  · rfl
  · rfl
  · rcases q with ⟨op | ordinal, q⟩
    · cases op <;> first | rfl | rename_i b; cases b <;> rfl
    · rcases ordinal with ordinal | ⟨b, i⟩
      · rfl
      · cases b <;> rfl

/-- The framed operand parameters followed by the cursor and catalytic memory. -/
abbrev encOperandRegisters (m K : ℕ) :=
  encPair (encParameters m K) encState

private def operand (i : Parameters m K) : Option (Bool × ℕ) :=
  i.current.elim (Sum.elim (fun _ => none) id) (fun _ => none)

private theorem operand_inSpace (m K : ℕ) :
    ComputableInSpace (operand (m := m) (K := K)) (encParameters m K) encNumReq
      fun i => (encParameters m K i).length := by
  have h := sumElim
    (sumElim (budget_const (encIn := encRequest K) (encB := encNumReq) none)
      (budget_id (enc := encNumReq) (.refl _)))
    (budget_const (encIn := encArithmeticCall) (encB := encNumReq) none)
  refine (budget_comp_linear h (encParameters_current_budget m K (budget_id (.refl _))))
    |>.of_enc_eq ?_
  rintro ⟨_, (q | q) | q, _⟩ <;> rfl

private def legalOperand (l N rate : ℕ) (i : Parameters m K) : Bool :=
  (operand i).any (fun bt =>
    i.forward.context.row.isSome && i.call.isSome &&
      i.row.acceptsContribution l K N rate i.position && decide (bt.2 ≤ i.selected.place + 20))

private theorem legalOperand_inSpace (m l K N rate : ℕ) :
    ComputableInSpace (legalOperand (m := m) (K := K) l N rate) (encParameters m K) encBool
      fun i => (encParameters m K i).length := by
  have ho := operand_inSpace m K
  have hp := budget_parameterPosition m K
  have hr := budget_parameterRow m K
  have hv := budget_parameterValid m K
  have hb := budget_acceptsContribution l K N rate hr hp
  have hbound := budget_natLe (budget_optionGetD (false, 0) ho).snd'
    (budget_natAdd (encCall_place_budget (budget_parameterSelected m K)) (budget_const 20))
  refine (budget_boolAnd (budget_optionIsSome ho) (budget_boolAnd (budget_boolAnd hv hb) hbound))
    |>.of_enc_eq ?_
  intro i
  cases he : operand i <;> simp [legalOperand, he]

private def Parameters.isFloorRead (i : Parameters m K) : Bool :=
  match i.current with
  | .inr (.inr (.inl (.thresholdInput true), _)) => true
  | _ => false

private theorem isFloorRead_space (m K : ℕ) :
    ComputableInSpace (Parameters.isFloorRead (m := m) (K := K)) (encParameters m K)
      encBool fun i => (encParameters m K i).length := by
  have hr := budget_comp_linear (rowRead_inSpace K)
    (encParameters_current_budget m K (budget_id (.refl _)))
  have ht := sumElim
    (of_finite (encIn := encFinite RowReadKind) (encB := encBool)
      (fun op : RowReadKind => match op with | .thresholdInput true => true | _ => false))
    (budget_const (encIn := encSum (encOption encNat) encRawRowAddress) false)
  refine (budget_comp_linear (optionElim false
    (budget_comp_linear ht (fst encRowReadTarget encRowSignalRead))) hr).of_enc_eq ?_
  rintro ⟨_, (q | q) | (q | ⟨op | addr, call⟩), _⟩
  all_goals try rfl
  cases op <;> first | rfl | rename_i floor; cases floor <;> rfl

private def Parameters.legalThresholdInput (rate : ℕ) (i : Parameters m K) : Bool :=
  i.isFloorRead && i.validUnscaledPlace rate

private theorem legalThresholdInput_space (m K rate : ℕ) :
    ComputableInSpace (Parameters.legalThresholdInput (m := m) (K := K) rate)
      (encParameters m K) encBool fun i => (encParameters m K i).length :=
  budget_boolAnd (isFloorRead_space m K)
    (validUnscaledPlace_space m K rate)

private def operandLeaf {α : Type} (l N rate : ℕ) (a : α)
    (reader : (Parameters m K × ℕ × VertexMemory) × α → Reply K × ℕ × VertexMemory)
    (i : Parameters m K) (s : ℕ × VertexMemory) : Reply K × ℕ × VertexMemory :=
  if legalOperand l N rate i || i.legalThresholdInput rate then
    reader ((i, s), a)
  else (.inr zeroDig, s)

/-- Run the scheduled contribution and the forward controllers on one evaluator stack.
The comparison enters the ordinary forward controller. Multiplication operands use the
coordinates of the immediately waiting contribution. A clamped read replays the selected row
and requests its unscaled update digits. Forward invocations receive the forward-only trace
with local saved states erased. -/
noncomputable def system (l N rate : ℕ)
    (read : (Parameters m K × ℕ × VertexMemory) × α → Reply K × ℕ × VertexMemory)
    (hread : ComputableInSpace read (encPair (encOperandRegisters m K) encA)
      (encPair (encReply K) encState)
      fun x => (encOperandRegisters m K x.1).length + Nat.log2 (encA x.2).length) :
    ProcSystem encA (encParameters m K) (encRoute K) (encReply K) encState where
  κ := P.κ ⊕ ArithmeticKind
  finite := let _ := P.finite; inferInstance
  kind := kind P
  proc := ctrl P l N rate
  par := parameters P l N rate
  leaf := fun ((trace, state), a) =>
    match trace.1 with
    | .inl (.inl _) => P.leaf (((project P l N rate trace), state), a)
    | _ =>
      let i := parameters P l N rate (trace, a)
      operandLeaf l N rate a read i state
  kind_space := kind_inSpace P
  par_space := parameters_inSpace P l N rate
  leaf_space := by
    let et := encTrace P l N rate
    let er := encPair et encState
    let V (x : (Trace P l N rate × ℕ × VertexMemory) × α) :=
      (er x.1).length + Nat.log2 (encA x.2).length
    have hcover : CoversContext er encA V := .refl _
    have hinput : (fun x : (Trace P l N rate × ℕ × VertexMemory) × α =>
        Nat.log2 (encA x.2).length) ≼ V := .of_le fun _ => Nat.le_add_left _ _
    have regs := budget_registers hcover
    have hproj := budget_comp_linear (project_inSpace P l N rate) regs.fst'
    have hf := budget_let (S := fun a => Nat.log2 (encA a).length)
      (budget_prod hproj regs.snd') P.leaf_space hcover hinput
    have hi := budget_let (S := fun a => Nat.log2 (encA a).length)
      regs.fst' (parameters_inSpace P l N rate) hcover hinput
    have hop := budget_let (S := fun a => Nat.log2 (encA a).length)
      (budget_prod hi regs.snd') hread hcover hinput
    have hv := budget_comp_linear (legalOperand_inSpace m l K N rate) hi
    have ht := budget_optionIsSome (budget_comp_linear (forward_inSpace K) regs.fst'.fst')
    have hzero := budget_prod (budget_const (encB := encReply K) (.inr zeroDig)) regs.snd'
    have hthreshold := budget_comp_linear (legalThresholdInput_space m K rate) hi
    have hroute := budget_boolOr hv hthreshold
    refine (budget_ite ht hf (budget_ite hroute hop hzero)).of_enc_eq ?_
    rintro ⟨⟨⟨(q | q) | q, waiting⟩, state⟩, a⟩ <;> rfl

variable {read : (Parameters m K × ℕ × VertexMemory) × α → Reply K × ℕ × VertexMemory}
  {hread : ComputableInSpace read (encPair (encOperandRegisters m K) encA)
    (encPair (encReply K) encState)
    fun x => (encOperandRegisters m K x.1).length + Nat.log2 (encA x.2).length}

/-- The procedure selected by a contribution entry on the shared stack. -/
def contributionKind (l N rate : ℕ) : (system P l N rate read hread).κ := Sum.inr .contribution

/-- The shared evaluator's copy of an ordinary forward controller. -/
def forwardKind (l N rate : ℕ) (k : P.κ) : (system P l N rate read hread).κ := Sum.inl k

private theorem system_forward_runsTo (l N rate : ℕ) (k : P.κ) {State : Type}
    {i : Parameters m K} {s : State} {t : Reply K × State}
    {oracle : Route K → State → Reply K × State}
    (h : (P.proc k).RunsTo i.forward (fun q => oracle (forwardRoute q))
      ((P.proc k).start i.forward, none) s t) :
    let proc := (system P l N rate read hread).proc (forwardKind P (hread := hread) l N rate k)
    proc.RunsTo i oracle (proc.start i, none) s t :=
  RawProc.RunsTo.mapAsk (forwardAsk_space m K)
    (RawProc.RunsTo.comap (encParameters_forward_budget m K (budget_id (.refl _))) h)

/-- The first action of an enabled scheduled contribution enters the ordinary forward
candidate comparison on the same stack. -/
theorem system_contribution_asks (l N rate : ℕ) (call : Call) (a : α)
    (waiting : List (system P l N rate read hread).Frame) {r : Row m}
    (hrow : ((system P l N rate read hread).par
      ((.inr (.inl call), waiting), a)).forward.context.row = some r)
    (hguard : r.acceptsContribution l K N rate
      ⟨r.query.budget, r.query.producingGroup, call.place, .descriptor, call.descriptor⟩ = true)
    (hsignal : call.signal = (Desc.ofNat m N r.query.slack call.descriptor).kind.signal) :
    let sys := system P l N rate read hread
    let arg := sys.par ((.inr (.inl call), waiting), a)
    let ckind := contributionKind P (hread := hread) l N rate
    let k := sys.proc ckind
    let newIndex := CandidateRow.oldLen (NormalizedMoments.compatibleCapacity K
      (groups r.query.budget)) r.query.producingGroup + call.descriptor
    sys.kind (.inr (.inl call)) = some ckind ∧
      k.view (arg, k.start arg, none) = .inl (k.start arg,
        .inl (.inl (.candidate (some (.inr (r.query.ordinal, newIndex)))))) := by
  refine ⟨rfl, ?_⟩
  let arg := parameters P l N rate ((.inr (.inl call), waiting), a)
  let k := contributionController m l K N rate
  have hr : arg.row = r := by
    change arg.forward.context.row = some r at hrow
    simp [Parameters.row, hrow]
  have hcall : arg.call = some call := rfl
  have hsel : arg.selected = call := by simp [Parameters.selected, hcall]
  have hg : arg.row.acceptsContribution l K N rate arg.position = true := by
    simpa only [Parameters.position, hr, hsel] using hguard
  have hv : (arg.forward.context.row.isSome && arg.call.isSome) = true := by
    change arg.forward.context.row = some r at hrow
    simp [hrow, hcall]
  let q := arg.row.contributionInput N rate arg.selected.signal arg.position
  have he : q.term.enabled := by
    simp [q, Row.contributionInput, Parameters.position, hr, hsel, hsignal]
  have ht := comparedDescriptorTermProc_initial q.term he
  let newIndex := CandidateRow.oldLen (NormalizedMoments.compatibleCapacity K
      (groups r.query.budget)) r.query.producingGroup + call.descriptor
  change k.view (arg, k.start arg, none) = .inl (k.start arg,
    .inl (.inl (.candidate (some (.inr (r.query.ordinal, newIndex))))))
  simp only [k, contributionController, scheduledContributionProc, contributionProc, Proc.map,
    Proc.mapAsk, Proc.mapAns, Proc.comap, Proc.guard, hv, hg, ↓reduceIte, Option.map_none]
  rw [ht]
  simp [contributionAsk, ContributionInput.compare, ContributionInput.summandCandidate,
    q, Row.contributionInput, Parameters.position, hr, hsel, newIndex]

/-- A suspended contribution charges its encoded frame, stack delimiter and twice the child
request length to the incoming request and the current row's slack. Its child is the candidate
equality for this descriptor or a multiplication request. A multiplication request carrying a
digit place passes the operand guard in the child trace. -/
private theorem system_contribution_call_charge (l N rate : ℕ) :
    let sys := system P l N rate read hread
    let k := contributionKind P (hread := hread) l N rate
    ∃ C : ℕ, ∀ {call : Call} {waiting : List sys.Frame} {a : α}
      {z : (sys.proc k).Z} {req : Route K},
      (sys.proc k).Saves (sys.par ((.inr (.inl call), waiting), a)) z req →
      let saved : sys.Frame := (.inr (.inl call), some ⟨k, z⟩)
      ∃ r : Row m,
        (sys.par ((.inr (.inl call), waiting), a)).forward.context.row = some r ∧
        r.acceptsContribution l K N rate
          ⟨r.query.budget, r.query.producingGroup, call.place, .descriptor, call.descriptor⟩ =
          true ∧
        (sys.encFrame saved).length + 1 + 2 * (encRoute K req).length ≤
          2 * (encRoute K (.inr (.inl call))).length + C * r.slack ∧
        (req = .inl (.inl (.candidate (some (.inr (r.query.ordinal,
            CandidateRow.oldLen (NormalizedMoments.compatibleCapacity K (groups r.query.budget))
              r.query.producingGroup + call.descriptor))))) ∨
          ∃ op, req = .inl (.inr op) ∧
            ∀ b t, op = some (b, t) →
              legalOperand l N rate (sys.par ((req, saved :: waiting), a)) = true) := by
  let sys := system P l N rate read hread
  let k := contributionKind P (hread := hread) l N rate
  let scheduled := scheduledContributionProc l K N rate Parameters.row Parameters.position
    (fun i => i.selected.signal) (budget_parameterRow m K) (budget_parameterPosition m K)
    (encCall_signal_budget (budget_parameterSelected m K))
  obtain ⟨D, hD⟩ := scheduledContribution_saves l K N rate Parameters.row Parameters.position
    (fun i => i.selected.signal) (budget_parameterRow m K) (budget_parameterPosition m K)
    (encCall_signal_budget (budget_parameterSelected m K))
  let _ := sys.finite
  let overhead := 2 * Nat.card sys.κ + 4
  refine ⟨2 * D + overhead, fun {call waiting a z req} hs => ?_⟩
  let arg := sys.par ((.inr (.inl call), waiting), a)
  let saved : sys.Frame := (.inr (.inl call), some ⟨k, z⟩)
  change ∃ request, (if (arg.forward.context.row.isSome && arg.call.isSome) then
    scheduled.Saves arg z request else False) ∧ req = .inl request at hs
  obtain ⟨request, hs, rfl⟩ := hs
  have hc : arg.call = some call := rfl
  have hsel : arg.selected = call := by simp [Parameters.selected, hc]
  cases hrow : arg.forward.context.row with
  | none => simp [hrow, hc] at hs
  | some r =>
    simp only [hrow, hc, Option.isSome_some, Bool.and_self, ↓reduceIte] at hs
    have hr : arg.row = r := by simp [Parameters.row, hrow]
    have hlocal := (hD (x := arg) hs).2.2.2
    let q := arg.row.contributionInput N rate arg.selected.signal arg.position
    change (if arg.row.acceptsContribution l K N rate arg.position then
      (contributionProc K).Saves q z request else False) at hs
    split at hs
    · rename_i hg
      refine ⟨r, rfl, ?_, ?_, ?_⟩
      · simpa only [Parameters.position, hr, hsel] using hg
      · have hf : (sys.encFrame saved).length =
            2 * (encRoute K (.inr (.inl call))).length + 2 * (encFinite sys.κ k).length +
              (scheduled.enc z).length + 3 := sys.length_encFrame_some (.inr (.inl call)) k z
        have htag : (encFinite sys.κ k).length ≤ Nat.card sys.κ :=
          (length_encFinite_lt k).le
        have hconst : 2 * Nat.card sys.κ + 4 ≤ overhead * r.query.slack :=
          Nat.le_mul_of_pos_right overhead r.query.slack_pos
        change (scheduled.enc z).length + (encContributionRequest K request).length + 1 ≤
          D * arg.row.query.slack at hlocal
        rw [hr] at hlocal
        have hlen : (encRoute K (.inl request)).length =
            (encContributionRequest K request).length + 1 := rfl
        change (sys.encFrame saved).length + 1 + 2 * (encRoute K (.inl request)).length ≤
          2 * (encRoute K (.inr (.inl call))).length + (2 * D + overhead) * r.query.slack
        rw [hf, hlen, Nat.add_mul, Nat.mul_assoc]
        omega
      · obtain ⟨child, hchild, rfl⟩ : ∃ child,
            comparedDescriptorTermProc.Saves q.term z child ∧
              request = contributionAsk K q child := hs
        rcases (comparedDescriptorTermProc_saves hchild).2 with ⟨rfl, _⟩ | ⟨op, rfl, _, hb⟩
        · exact .inl (by simp [contributionAsk, ContributionInput.compare,
            ContributionInput.summandCandidate, q, Row.contributionInput,
            Parameters.position, hr, hsel])
        · refine .inr ⟨op, rfl, fun b t ht => ?_⟩
          subst op
          have hplace : q.term.place ≤ call.place := by
            simp [q, Row.contributionInput, Parameters.position, hsel]
          have ht' := (hb b t rfl).trans (Nat.add_le_add_right hplace 20)
          change (arg.forward.context.row.isSome && arg.call.isSome &&
            arg.row.acceptsContribution l K N rate arg.position &&
            decide (t ≤ arg.selected.place + 20)) = true
          simp [hrow, hc, hg, hsel, ht']
    · exact hs.elim

private def bandTier (tier : Fin 64) : Fin 2048 :=
  ⟨32 * tier.val, by have := tier.isLt; omega⟩

private theorem bandTier_strictMono : StrictMono bandTier := by
  intro a b h
  change a.val < b.val at h
  change 32 * a.val < 32 * b.val
  omega

private def forwardBand (tier : Fin 8) : Fin 64 :=
  ⟨8 * tier.val, by have := tier.isLt; omega⟩

private def forwardTier (tier : Fin 8) : Fin 2048 := bandTier (forwardBand tier)

private theorem forwardTier_strictMono : StrictMono forwardTier := by
  apply bandTier_strictMono.comp
  intro a b h
  change a.val < b.val at h
  change 8 * a.val < 8 * b.val
  omega

private def routeBand (m : ℕ) : Route K → Fin 64
  | .inl (.inl r) => forwardBand (r.tier m)
  | .inl (.inr _) => 63
  | .inr (.inl _) => 28
  | .inr (.inr (.inl .input, _)) => 25
  | .inr (.inr (.inl .previousEntry, _)) => 26
  | .inr (.inr (.inl .increment, _)) => 27
  | .inr (.inr (.inl .resolveUpdate, _)) => 10
  | .inr (.inr (.inr (.inl _), _)) => 9
  | .inr (.inr (.inl (.groupRank _), _)) => 22
  | .inr (.inr (.inl (.expression _), _)) => 24
  | .inr (.inr (.inl (.thresholdInput _), _)) => 25
  | .inr (.inr (.inl .zero, _)) => 63
  | .inr (.inr (.inr (.inr address), _)) =>
    match address.kind with
    | .input => 25
    | .update => 11
    | .rankOperand _ => 23

private def expressionBand : RowExprProgram → ℕ
  | .size _ => 24
  | .threshold _ => 21
  | .quarterDefault => 14
  | .entry _ => 12

private theorem expressionLeaf_operand {ι : Type} (x : RetentionInputDigits ι)
    (floor : ℕ → Dig) (positions : ℕ → Option ι) (capacity rank count : ℕ) (y : ι)
    (program : RowExprProgram) (label : program.Operand) (t : ℕ) :
    let target := expressionLeaf program label
    let digits := RowExprProgram.operandDigits x floor positions capacity rank count y
    match target.1 with
    | .expression ⟨child, node⟩ =>
      (child.needsCandidate = true → program.needsCandidate = true) ∧ node.val.leaf? = none ∧
        NumCtx.dig (digits child) ⟨node.val, t, 0⟩ = digits program label t
    | kind => (kind = .input → program.needsCandidate = true) ∧
        rowOperandDigit x floor positions capacity rank count y kind target.2 t =
          some (digits program label t) := by
  cases program with
  | size half => exact ⟨fun _ => rfl, rfl⟩
  | threshold buffered => cases label <;> exact ⟨nofun, rfl⟩
  | quarterDefault =>
    cases label with
    | oldDefault => exact ⟨nofun, rfl⟩
    | threshold => exact ⟨nofun, (.threshold false : RowExprProgram).root_nonleaf, rfl⟩
    | firstRank => exact ⟨nofun, rfl⟩
  | entry signal =>
    cases label with
    | halfSize => exact ⟨fun _ => rfl, (.size true : RowExprProgram).root_nonleaf, rfl⟩
    | threshold => exact ⟨nofun, (.threshold false : RowExprProgram).root_nonleaf, rfl⟩
    | coordinate => exact ⟨fun _ => rfl, rfl⟩
    | quarterDefault =>
      by_cases h : signal = 0
      · simp only [expressionLeaf, h, ↓reduceIte, RowExprProgram.operandDigits,
          RetentionInputDigits.entryUpdateOperand]
        exact ⟨nofun, RowExprProgram.quarterDefault.root_nonleaf, rfl⟩
      · simp only [expressionLeaf, h, ↓reduceIte, RowExprProgram.operandDigits,
          RetentionInputDigits.entryUpdateOperand]
        exact ⟨nofun, rfl⟩

private def expressionTier (p : RowExprProgram) (node : p.expr.ScheduledNode) : Fin 2048 :=
  ⟨32 * expressionBand p + (31 - node.val.depth), by
    cases p <;> simp only [expressionBand] <;> omega⟩

private def routeTier (m : ℕ) (route : Route K) : Fin 2048 :=
  match route with
  | .inr (.inr (.inl (.expression ⟨p, node⟩), _)) => expressionTier p node
  | _ => bandTier (routeBand m route)

/-- Rank the reconstructed row and the active route on the combined stack. The spacing
between route bands leaves room for arithmetic expression nodes in the same producing group. -/
def Parameters.rank (i : Parameters m K) : ℕ :=
  i.forward.base.rankAt (routeTier m i.current)

private theorem Parameters.sameGroup_drop {parent child : Parameters m K}
    {base : Row m} {q : KeptVisitInput} (hb : parent.forward.base.row = some base)
    (hg : base.query.producingGroup < groups base.query.budget)
    (hclock : base.query.budget = q.budget)
    (hgroup : base.query.producingGroup = q.producingGroup)
    (hc : child.forward.base = parent.forward.base)
    (htier : routeTier m parent.current < routeTier m child.current) :
    q.slack + child.rank ≤ parent.rank := by
  let parentLevel : RowCallLevel 2048 := ⟨base.query.budget, ⟨base.query.producingGroup, hg⟩,
    routeTier m parent.current⟩
  let childLevel : RowCallLevel 2048 := ⟨base.query.budget, ⟨base.query.producingGroup, hg⟩,
    routeTier m child.current⟩
  have hpRank : parent.rank = parentLevel.rank := by
    simp [Parameters.rank, Context.rankAt, hb, hg, parentLevel]
  have hqRank : child.rank = childLevel.rank := by
    simp [Parameters.rank, Context.rankAt, hc, hb, hg, childLevel]
  have hslack : parentLevel.slack = q.slack := by
    simp only [parentLevel, RowCallLevel.slack, KeptVisitInput.slack, hclock, hgroup]
  have hd := RowCallLevel.slack_add_rank_le (caller := parentLevel) (callee := childLevel)
    (.inl ⟨rfl, .inl ⟨rfl, htier⟩⟩)
  rwa [hslack, ← hpRank, ← hqRank] at hd

/-- Start a node in the current row, or enter an explicit update at a resolved raw index. -/
@[expose] def expressionRoute (p : RowExprProgram) (node : p.expr.ScheduledNode)
    (call : RowSignalRead) (index : Option ℕ) : Route K :=
  index.elim (.inr (.inr (.inl (.expression ⟨p, node⟩), call)))
    (fun c => resolvedUpdateRoute (some c) call)

private theorem expressionAsk_replay (p : RowExprProgram) (q : Option p.expr.OperandCall) :
    (expressionAsk (K := K) p q).replay = none := by
  cases q <;> rfl

private theorem expressionAsk_length (p : RowExprProgram) (q : Option p.expr.OperandCall) :
    (encRoute K (expressionAsk p q)).length ≤ (q.map OperandCall.place).getD 0 +
      (2 * Nat.card RowReadKind + 2 * Nat.card (Fin 2) + 6) := by
  cases q with
  | none =>
    change 2 ≤ 0 + (2 * Nat.card RowReadKind + 2 * Nat.card (Fin 2) + 6)
    omega
  | some r =>
    let target := expressionTarget p r.node
    have hm := (length_encFinite_lt target.1).le
    have hν := (length_encFinite_lt target.2).le
    have ht := length_encNat_le_self r.place
    change (encRowReadCall (.inl target.1, ⟨target.2, r.place⟩)).length + 1 + 1 ≤ _
    dsimp only [encRowReadCall]
    simp only [length_encPair, encRowSignalRead_apply, encRowReadTarget, encSum_inl,
      List.length_cons, Option.map_some, Option.getD_some]
    omega

private theorem expressionAsk_tier (p : RowExprProgram) (node : p.expr.ScheduledNode)
    (q : Option p.expr.OperandCall) {c : p.expr.ScheduleContext} (hc : c.node = some node)
    (h : (c.step q).rank < c.rank) :
    expressionTier p node < routeTier m (expressionAsk (K := K) p q) := by
  cases q with
  | none =>
    change (expressionTier p node).val < (bandTier 63).val
    cases p <;> dsimp only [expressionTier, expressionBand, bandTier] <;> omega
  | some r =>
    have hd := ScheduleContext.depth_lt_of_step_rank_lt hc h
    change expressionTier p node <
      routeTier m (.inr (.inr (.inl (expressionTarget p r.node).1,
        ⟨(expressionTarget p r.node).2, r.place⟩)) : Route K)
    cases hv : r.node.val.leaf? with
    | none =>
      simp only [expressionTarget, hv, Option.elim_none, routeTier]
      change (expressionTier p node).val < (expressionTier p r.node).val
      have hn := expressionNode_depth p node
      dsimp only [expressionTier]
      omega
    | some label =>
      simp only [expressionTarget, hv, Option.elim_some]
      cases p with
      | size half =>
        change (expressionTier (.size half) node).val < (bandTier 25).val
        dsimp only [expressionTier, expressionBand, bandTier]
        omega
      | threshold buffered =>
        cases label <;>
          simp only [expressionLeaf, routeTier, routeBand, expressionTier, expressionBand, bandTier,
            Fin.lt_def] <;> omega
      | quarterDefault =>
        cases label <;>
          simp only [expressionLeaf, routeTier, routeBand, expressionTier, expressionBand, bandTier,
            RowExprProgram.root, Fin.lt_def] <;> omega
      | entry signal =>
        cases label <;> by_cases he : signal = 0 <;>
          simp [expressionLeaf, he, routeTier, routeBand, expressionTier, expressionBand, bandTier,
            RowExprProgram.root, Fin.lt_def] <;> omega

private theorem system_expression_transition (l N rate : ℕ)
    (henter : ∀ a (waiting : List P.Frame) (index : Option ℕ),
      let q := index.elim (.row .enter) rawInputStep
      (P.par ((q, waiting), a)).context = (P.par ((q, waiting), a)).base)
    (hkeep : ∀ a (waiting : List P.Frame) index,
      (P.par ((.row .enter, (rawInputStep index, none) :: waiting), a)).base =
        (P.par ((rawInputStep index, waiting), a)).base) :
    let sys := system P l N rate read hread
    ∀ p : RowExprProgram, ∃ C : ℕ, ∀ {node : p.expr.ScheduledNode}
      {call : RowSignalRead} {index : Option ℕ} {waiting : List sys.Frame} {a : α}
      {z : (sys.proc (Sum.inr (.expression ⟨p, node⟩))).Z} {req : Route K},
      let tag : sys.κ := .inr (.expression ⟨p, node⟩)
      let q : Route K := expressionRoute p node call index
      let parent := sys.par ((q, waiting), a)
      let saved : sys.Frame := (q, some ⟨tag, z⟩)
      let child := sys.par ((req, saved :: waiting), a)
      parent.forward.base.ValidGroup →
      (sys.proc tag).Saves parent z req →
      child.forward.base.ValidGroup ∧ child.rank < parent.rank ∧
        (sys.encFrame saved).length + 1 + (2 * (encRoute K req).length + C * child.rank) ≤
          2 * (encRoute K q).length + C * parent.rank := by
  intro sys p
  let _ := sys.finite
  obtain ⟨B, hB⟩ := ScheduleContext.saved_call_charge p.expr
  let tags := 2 * Nat.card RowReadKind + 2 * Nat.card (Fin 2) + 6
  let fixed := B + 2 * tags + 2 * Nat.card sys.κ + 4
  let C := 68 * rate + fixed
  refine ⟨C, fun {node call index waiting a z req} hv hs => ?_⟩
  let tag : sys.κ := .inr (.expression ⟨p, node⟩)
  let q : Route K := expressionRoute p node call index
  let parent := sys.par ((q, waiting), a)
  let proc := ScheduleContext.proc node
  let c := parent.expressionContext l N rate p node
  have hsave : (expressionController m l K N rate p node).Saves parent z req := hs
  obtain ⟨hguard, r, hlocalSave, hreq⟩ := expressionController_saved hsave
  subst req
  have hrow : parent.forward.context.row.isSome = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hguard).1).1
  obtain ⟨row, hrow⟩ := Option.isSome_iff_exists.mp hrow
  have hc : parent.forward.context = parent.forward.base := by
    cases index with
    | none => exact henter a _ none
    | some raw => exact henter a _ (some raw)
  have hb : parent.forward.base.row = some row := hc ▸ hrow
  have hrow' : parent.row = row := by simp [Parameters.row, hrow]
  have hg := hv row (Option.mem_def.mpr hb)
  obtain ⟨hnext, hrank, hcost⟩ := hB (expressionContext_legal hguard) rfl hlocalSave
  let saved : sys.Frame := (q, some ⟨tag, z⟩)
  let child := sys.par ((expressionAsk p r, saved :: waiting), a)
  have hbase : child.forward.base = parent.forward.base := by
    change (P.par (project P l N rate (expressionAsk p r, saved :: waiting), a)).base =
      (P.par (project P l N rate (q, waiting), a)).base
    simp only [project, expressionAsk_replay, Option.getD_none]
    cases index with
    | none => rfl
    | some raw => exact hkeep a _ raw
  have htier : routeTier m parent.current < routeTier m child.current := by
    refine lt_of_le_of_lt ?_ (expressionAsk_tier p node r rfl hrank)
    cases index with
    | none => exact le_rfl
    | some c =>
      change (bandTier 11).val ≤ (expressionTier p node).val
      cases p <;> dsimp only [bandTier, expressionTier, expressionBand] <;> omega
  have hdrop := Parameters.sameGroup_drop hb (q := row.query) hg rfl rfl hbase htier
  have hreq := expressionAsk_length (K := K) p r
  have hcap : parent.expressionCap l N rate p ≤ rate * row.query.slack := by
    unfold Parameters.expressionCap
    rw [hrow']
    exact Nat.sub_le ..
  have hlocal : (proc.enc z).length ≤ 66 * parent.expressionCap l N rate p + B :=
    (Nat.le_add_right ..).trans hcost
  have hrequest : (encRoute K (expressionAsk p r)).length ≤ rate * row.query.slack + tags := by
    rw [← ScheduleContext.step_place c r] at hreq
    exact hreq.trans (Nat.add_le_add_right (hnext.2.1.trans hcap) _)
  have hf : (sys.encFrame saved).length =
      2 * (encRoute K q).length + 2 * (encFinite sys.κ tag).length + (proc.enc z).length + 3 :=
    sys.length_encFrame_some q tag z
  have hk := (length_encFinite_lt tag).le
  have hpos := row.query.slack_pos
  have hfixed : fixed ≤ fixed * row.query.slack := Nat.le_mul_of_pos_right _ hpos
  have hscale : C * row.query.slack =
      68 * (rate * row.query.slack) + fixed * row.query.slack := by
    simp only [C, Nat.add_mul, Nat.mul_assoc]
  have hcap' := Nat.mul_le_mul_left 66 hcap
  have hlocalFrame : (sys.encFrame saved).length + 1 +
      2 * (encRoute K (expressionAsk p r)).length ≤
      2 * (encRoute K q).length + (68 * (rate * row.query.slack) + fixed) := by
    rw [hf]
    dsimp only [fixed]
    omega
  have hframe := hlocalFrame.trans
    (Nat.add_le_add_left (Nat.add_le_add_left hfixed _) _)
  rw [← hscale] at hframe
  have hpay := Nat.mul_le_mul_left C hdrop
  rw [Nat.mul_add] at hpay
  change child.forward.base.ValidGroup ∧ child.rank < parent.rank ∧
    (sys.encFrame saved).length + 1 +
      (2 * (encRoute K (expressionAsk p r)).length + C * child.rank) ≤
      2 * (encRoute K q).length + C * parent.rank
  exact ⟨hbase.symm ▸ hv, by omega, by omega⟩

/-- Every suspended contribution pays for its full frame by a decrease in the combined
stack rank. The forward evaluator's `system_candidate_base` supplies the replay law. -/
theorem system_contribution_transition (l N rate : ℕ)
    (hbase : ∀ a pair (waiting : List P.Frame),
      (P.par ((.candidate (some (.inr pair)), waiting), a)).base =
        (P.par ((.row .enter, waiting), a)).base) :
    let sys := system P l N rate read hread
    let kind := contributionKind P (hread := hread) l N rate
    ∃ C : ℕ, ∀ {call : Call} {waiting : List sys.Frame} {a : α}
      {z : (sys.proc kind).Z} {req : Route K},
      let parent := sys.par ((.inr (.inl call), waiting), a)
      let saved : sys.Frame := (.inr (.inl call), some ⟨kind, z⟩)
      let child := sys.par ((req, saved :: waiting), a)
      parent.forward.base.ValidGroup →
      (sys.proc kind).Saves parent z req →
      child.forward.base.ValidGroup ∧ child.rank < parent.rank ∧
        (sys.encFrame saved).length + 1 + (2 * (encRoute K req).length + C * child.rank) ≤
          2 * (encRoute K (.inr (.inl call))).length + C * parent.rank := by
  let sys := system P l N rate read hread
  let kind := contributionKind P (hread := hread) l N rate
  obtain ⟨C, hC⟩ := system_contribution_call_charge P (hread := hread) l N rate
  refine ⟨C, fun {call waiting a z req} hvalid hsave => ?_⟩
  let parent := sys.par ((.inr (.inl call), waiting), a)
  let saved : sys.Frame := (.inr (.inl call), some ⟨kind, z⟩)
  let child := sys.par ((req, saved :: waiting), a)
  obtain ⟨r, hr, _, hcost, hroute⟩ := hC hsave
  have hquery : parent.forward.context.query = some r.query := by
    exact congrArg (Option.map Row.query) hr
  obtain ⟨base, hb, hclock, hgroup⟩ := parent.forward.query_base hquery
  have hg := hvalid base (Option.mem_def.mpr hb)
  have hc : child.forward.base = parent.forward.base := by
    rcases hroute with h | ⟨op, h, _⟩
    · subst req
      exact hbase _ _ _
    · subst req
      rfl
  have htier : routeTier m parent.current < routeTier m child.current := by
    rcases hroute with h | ⟨op, h, _⟩
    · subst req
      change bandTier 28 < bandTier 32
      decide
    · subst req
      change bandTier 28 < bandTier 63
      decide
  have hd : r.slack + child.rank ≤ parent.rank :=
    Parameters.sameGroup_drop hb hg hclock hgroup hc htier
  have hpay := Nat.mul_le_mul_left C hd
  have hpos : 0 < r.slack := r.query.slack_pos
  rw [Nat.mul_add] at hpay
  change (sys.encFrame saved).length + 1 + 2 * (encRoute K req).length ≤
    2 * (encRoute K (.inr (.inl call))).length + C * r.slack at hcost
  refine ⟨hc.symm ▸ hvalid, ?_⟩
  change child.rank < parent.rank ∧
    (sys.encFrame saved).length + 1 + (2 * (encRoute K req).length + C * child.rank) ≤
      2 * (encRoute K (.inr (.inl call))).length + C * parent.rank
  exact ⟨by omega, by omega⟩

/-- The shared controller that resolves an earlier clamped row address. -/
def previousKind (l N rate : ℕ) : (system P l N rate read hread).κ := Sum.inr .previous

open Classical in
/-- The preceding-entry controller searches the old list and then reads the matching ordinal
or the default on a miss. The provided comparisons and addressed digit read restore the state. -/
private theorem previous_runsTo (l N rate : ℕ) {ι : Type} {s : Finset ι}
    {Δ : ℕ → ι → Fin 2 → ℝ} (X : CandidateRow s Δ)
    (call : RowSignalRead) (a : α) (waiting : List (system P l N rate read hread).Frame)
    (state : ℕ × VertexMemory)
    (oracle : Route K → ℕ × VertexMemory → Reply K × ℕ × VertexMemory)
    (digit : Dig) {r : Row m}
    (hrow : ((system P l N rate read hread).par
      ((.inr (.inr (.inl .previousEntry, call)), waiting), a)).forward.context.row = some r)
    (hcandidate : r.query.validCandidate m l K N = true)
    (hgroup : 0 < r.query.producingGroup) (hplace : call.place ≤ rate * r.slack)
    (hnoop : (oracle (.inl (.inl (.candidate none))) state).2 = state)
    (compare :
      let n := NormalizedMoments.compatibleCapacity K (groups r.query.budget)
      let j := r.query.producingGroup
      let c := r.query.ordinal
      ∀ i < CandidateRow.oldLen n j,
        oracle (.inl (.inl (.candidate (some (.inr (c, i)))))) state =
          (.inl (.inr (.inr (decide (X.cand n j c ≠ none ∧ X.cand n j c = X.cand n j i)))),
            state))
    (hreadDigit :
      let n := NormalizedMoments.compatibleCapacity K (groups r.query.budget)
      let ordinal := X.oldEndpointOrdinal n r.query.producingGroup r.query.ordinal
      oracle (.inr (.inr (.inr (.inl ordinal), call))) state = (.inr digit, state)) :
    let sys := system P l N rate read hread
    let arg := sys.par ((.inr (.inr (.inl .previousEntry, call)), waiting), a)
    let proc := sys.proc (previousKind P (hread := hread) l N rate)
    proc.RunsTo arg oracle (proc.start arg, none) state (.inr digit, state) := by
  let sys := system P l N rate read hread
  let arg := sys.par ((.inr (.inr (.inl .previousEntry, call)), waiting), a)
  let proc := previousController m l K N rate
  change arg.forward.context.row = some r at hrow
  have hr : arg.row = r := by simp [Parameters.row, hrow]
  have hc : arg.signalRead = call := rfl
  have hprev : arg.previousEntry = some call := rfl
  have hguard : arg.legalPrevious l N rate = true := by
    change call.place ≤ rate * r.query.slack at hplace
    simp [Parameters.legalPrevious, hrow, hr, hc, hprev, hcandidate, hgroup, hplace]
  let n := NormalizedMoments.compatibleCapacity K (groups r.query.budget)
  let j := r.query.producingGroup
  let c := r.query.ordinal
  let ordinal := X.oldEndpointOrdinal n j c
  let readBit (q : Route K) (s : ℕ × VertexMemory) :=
    let result := oracle q s
    (boolReply result.1, result.2)
  have hsearch : ((previousOrdinalProc m K).script arg).run oracle state = (ordinal, state) := by
    simp only [previousOrdinalProc]
    rw [Proc.run_mapAns _ _ (oracle := readBit) (fun _ _ => rfl)]
    change ((descriptorOldOrdinalProc.script (oldOrdinalArguments arg)).mapAsk oldCompareRoute).run
      readBit state = _
    rw [Proc.run_mapAsk oldCompareRoute _ (fun _ _ => rfl)]
    have hargs : oldOrdinalArguments arg = (CandidateRow.oldLen n j, c) := by
      simp only [oldOrdinalArguments, hr, n, j, c]
    rw [hargs]
    refine run_descriptorOldOrdinalProc X n j c _ state hnoop ?_
    intro i hi
    have hi' : oracle (.inl (.inl (.candidate (some (.inr (c, i)))))) state =
        (.inl (.inr (.inr (decide (X.cand n j c ≠ none ∧ X.cand n j c = X.cand n j i)))),
          state) := compare i hi
    simp only [readBit, oldCompareRoute, hi']
    rfl
  have he : (proc.script arg).run oracle state = (.inr digit, state) := by
    simp only [proc, previousController, Proc.run_guard, hguard, ↓reduceIte]
    change (oracle (oldCompareRoute none) state).2 = state at hnoop
    rw [Proc.script_seq, Proc.run_seqScript _ _ hsearch hnoop]
    change oracle (clampedRoute arg ordinal) state = _
    simpa only [clampedRoute, clampedReadRoute, hc, ordinal, n, j, c] using hreadDigit
  rw [← he]
  exact proc.runsTo_raw arg oracle state

/-- The clamping procedure for an already selected row address. -/
def clampKind (l N rate : ℕ) : (system P l N rate read hread).κ := Sum.inr .clamp

/-- The clamping controller reads the unscaled entry or quarter-default stream in the
replayed row. An omitted entry's second coordinate returns zero without an operand read. -/
private theorem clamped_runsTo (l N rate : ℕ) (ordinal : Option ℕ) (call : RowSignalRead)
    (a : α)
    (waiting : List (system P l N rate read hread).Frame) (state : ℕ × VertexMemory)
    (oracle : Route K → ℕ × VertexMemory → Reply K × ℕ × VertexMemory)
    (digits : ℕ → Dig)
    {r : Row m}
    (hrow : ((system P l N rate read hread).par
      ((.inr (.inr (.inr (.inl ordinal), call)), waiting), a)).forward.context.row = some r)
    (hplace : call.place ≤ rate * r.slack)
    (hreadDigit : ∀ j ≤ call.place + 3 * r.slack + (if ordinal.isNone then 3 else 7) + 4,
      oracle (unscaledRoute ordinal.isNone call.signal j) state = (.inr (digits j), state))
    (hnoop : (oracle (.inl (.inr none)) state).2 = state) :
    let sys := system P l N rate read hread
    let i := sys.par ((.inr (.inr (.inr (.inl ordinal), call)), waiting), a)
    let proc := sys.proc (clampKind P (hread := hread) l N rate)
    let digit := if ordinal.isNone && decide (call.signal ≠ 0) then zeroDig
      else shiftClipDigit (3 * r.slack + (if ordinal.isNone then 3 else 7)) digits call.place
    proc.RunsTo i oracle (proc.start i, none) state (.inr digit, state) := by
  let sys := system P l N rate read hread
  let i := sys.par ((.inr (.inr (.inr (.inl ordinal), call)), waiting), a)
  let proc := clampController m K rate
  change i.forward.context.row = some r at hrow
  have hr : i.row = r := by simp [Parameters.row, hrow]
  have hc : i.signalRead = call := rfl
  have hs : i.clampedEntry = some ⟨ordinal, call⟩ := rfl
  have hd : i.defaultSelection = ordinal.isNone := by simp [Parameters.defaultSelection, hs]
  have hg : i.legalClamped rate = true := by
    change call.place ≤ rate * r.query.slack at hplace
    simp [Parameters.legalClamped, hs, hrow, hr, hc, hplace]
  have hv : i.clampShift = 3 * r.slack + (if ordinal.isNone then 3 else 7) := by
    simp only [Parameters.clampShift, hr, hd, Row.slack, KeptVisitInput.slack]
  let digitsOf (q : Route K) (s : ℕ × VertexMemory) :=
    let result := oracle q s
    (result.1.elim (fun _ => zeroDig) id, result.2)
  let read (q : Option ℕ) := digitsOf (clampAsk i q)
  let shift := shiftClipProc.comap (fun i : Parameters m K => (i.signalRead.place, i.clampShift))
    (budget_prod (encRowSignalRead_place_budget (budget_parameterRead m K)) (clampShift_space m K))
  let guarded := shift.guard zeroDig (clampEnabled_space m K rate)
  have he : (proc.script i).run oracle state =
      (.inr (if ordinal.isNone && decide (call.signal ≠ 0) then zeroDig
        else shiftClipDigit (3 * r.slack + (if ordinal.isNone then 3 else 7)) digits call.place),
        state) := by
    simp only [proc, clampController, liftRowRead, Proc.script_map, Script.run_bind]
    rw [Proc.run_mapAns _ _ (oracle := digitsOf) (fun _ _ => rfl)]
    change (let result := ((guarded.script i).mapAsk (clampAsk i)).run digitsOf state
      ((.inr result.1 : Reply K), result.2)) = _
    rw [Proc.run_mapAsk (clampAsk i) _ (oracle := read) (fun _ _ => rfl)]
    dsimp only [guarded]
    rw [Proc.run_guard]
    by_cases h : ordinal.isNone && decide (call.signal ≠ 0)
    · have hguard : i.clampEnabled rate = false := by
        obtain ⟨h₁, h₂⟩ := by simpa only [Bool.and_eq_true] using h
        simp [Parameters.clampEnabled, hg, hd, hc, h₁, of_decide_eq_true h₂]
      simp only [hguard, Bool.false_eq_true, ↓reduceIte, h]
    · have hguard : i.clampEnabled rate = true := by
        simp only [Parameters.clampEnabled, hg, hd, hc, Bool.true_and]
        cases ho : ordinal.isNone <;> simp_all
      simp only [hguard, ↓reduceIte, h, shift, Proc.script_comap]
      have hrun := run_shiftClipProc (oracle := read) (s := state) (x := digits)
        call.place (3 * r.slack + (if ordinal.isNone then 3 else 7)) (fun j hj => by
          simp [read, digitsOf, clampAsk, hd, hc, hreadDigit j (by omega)]) hnoop
      rw [hc, hv, hrun]
      rfl
  change proc.raw.RunsTo i oracle (proc.start i, none) state _
  rw [← he]
  exact proc.runsTo_raw i oracle state

/-- The arithmetic controller that resolves a retained ordinal before an update. -/
def resolveUpdateKind (l N rate : ℕ) : (system P l N rate read hread).κ :=
  Sum.inr .resolveUpdate

/-- Resolve a retained ordinal using restoring retention tests, then read the unscaled update
at the resulting raw candidate. A missing ordinal returns the idle digit. -/
private theorem resolveUpdate_runsTo (l N rate : ℕ) (call : RowSignalRead) (a : α)
    (waiting : List (system P l N rate read hread).Frame) (state : ℕ × VertexMemory)
    (oracle : Route K → ℕ × VertexMemory → Reply K × ℕ × VertexMemory)
    (retained : ℕ → Bool) (digit : Option ℕ → Dig) {r : Row m}
    (hrow : ((system P l N rate read hread).par
      ((.inr (.inr (.inl .resolveUpdate, call)), waiting), a)).forward.context.row = some r)
    (hplace : call.place ≤ (rate + 3) * r.slack + 11)
    (hprobeIdle : (oracle (.inl (.inl (.kept (.inl none)))) state).2 = state)
    (hprobe : ∀ i < descriptorCandidateCount m l K N (groups r.query.budget)
      r.query.producingGroup,
      oracle (.inl (.inl (.kept (.inl (some i))))) state = (.inl (.inr (.inr (retained i))), state))
    (hidle : oracle (.inl (.inr none)) state = (.inr (digit none), state))
    (hreadDigit :
      let count := descriptorCandidateCount m l K N (groups r.query.budget) r.query.producingGroup
      ∀ c, nthCand count (fun c => retained c = true) r.query.ordinal = some c →
        oracle (resolvedUpdateRoute (some c) call) state = (.inr (digit (some c)), state)) :
    let sys := system P l N rate read hread
    let route : Route K := .inr (.inr (.inl .resolveUpdate, call))
    let i := sys.par ((route, waiting), a)
    let proc := sys.proc (resolveUpdateKind P (hread := hread) l N rate)
    let count := descriptorCandidateCount m l K N (groups r.query.budget) r.query.producingGroup
    let raw := nthCand count (fun c => retained c = true) r.query.ordinal
    proc.RunsTo i oracle (proc.start i, none) state (.inr (digit raw), state) := by
  let sys := system P l N rate read hread
  let i := sys.par ((.inr (.inr (.inl .resolveUpdate, call)), waiting), a)
  let proc := resolveUpdateController m l K N rate
  change i.forward.context.row = some r at hrow
  have hr : i.row = r := by simp [Parameters.row, hrow]
  have hc : i.signalRead = call := rfl
  have hg : i.validUnscaledPlace rate = true := by
    change call.place ≤ (rate + 3) * r.query.slack + 11 at hplace
    simp [Parameters.validUnscaledPlace, hrow, hr, hc, hplace]
  let count := descriptorCandidateCount m l K N (groups r.query.budget) r.query.producingGroup
  let raw := nthCand count (fun c => retained c = true) r.query.ordinal
  let decode (q : Route K) (s : ℕ × VertexMemory) :=
    let result := oracle q s
    (boolReply result.1, result.2)
  have hscan : ((keptIndexOnStack m l K N).script i).run oracle state = (raw, state) := by
    simp only [keptIndexOnStack, keptScanOnStack]
    rw [Proc.run_mapAns _ _ (oracle := decode) (fun _ _ => rfl)]
    change ((descriptorKeptIndexProc m l K N).script i.row.query
      |>.mapAsk (keepProbe (K := K))).run decode state = _
    rw [Proc.run_mapAsk (keepProbe (K := K)) _ (fun _ _ => rfl), hr]
    refine run_descriptorKeptIndexProc m l K N r.query _ state retained hprobeIdle ?_
    intro c hc
    simp [decode, keepProbe, hprobe c hc, boolReply, comparisonAnswer, replyBit]
  have he : (proc.script i).run oracle state = (.inr (digit raw), state) := by
    simp only [proc, resolveUpdateController, Proc.run_guard, hg, ↓reduceIte]
    rw [Proc.script_seq, Proc.run_seqScript _ _ hscan (congrArg Prod.snd hidle)]
    change oracle (resolvedUpdateRoute raw i.signalRead) state = _
    rw [hc]
    cases hj : raw with
    | none => exact hidle
    | some c => exact hreadDigit c hj
  change proc.raw.RunsTo i oracle (proc.start i, none) state _
  rw [← he]
  exact proc.runsTo_raw i oracle state

private theorem validGroup_of_row {c : Context m} {r : Row m} (hrow : c.row = some r)
    (hgroup : r.query.producingGroup < groups r.query.budget) : c.ValidGroup := by
  intro row hp
  have e : r = row := Option.some.inj (hrow.symm.trans (Option.mem_def.mp hp))
  exact e ▸ hgroup

private theorem groupRankController_saves (m l K N rate : ℕ) (threshold : Bool) :
    ∃ C : ℕ, ∀ {i : Parameters m K} {z : (groupRankController m l K N rate threshold).Z}
      {req : Route K}, i.forward.context.ValidGroup →
      (groupRankController m l K N rate threshold).Saves i z req →
      ∃ r : Row m, i.forward.context.row = some r ∧
        ((groupRankController m l K N rate threshold).enc z).length +
          2 * (encRoute K req).length + 1 ≤ C * r.slack ∧
        (req = .inl (.inr none) ∨ ∃ c t, req = rankOperandRoute threshold c t ∧
          c < descriptorCandidateCount m l K N (groups r.query.budget) r.query.producingGroup ∧
          t ≤ i.signalRead.place + 4 ∧ rankReadBound m l N rate threshold 0 t r.slack) := by
  obtain ⟨A, hA⟩ := descriptorGroupRankProc_saves m l K N rate threshold
  let tags := 4 * (2 * Nat.card RawRowReadKind + Nat.card (Fin 2)) + 30
  let C := 2 * A + 2 * rate + tags
  refine ⟨C, fun {i z req} hv hs => ?_⟩
  let p := descriptorGroupRankProc m l K N threshold
  change ∃ q, (if i.rankReadReady l N rate threshold 4 then
    p.Saves (i.row.query, i.signalRead.place) z q else False) ∧ req = groupRankAsk threshold i q
    at hs
  obtain ⟨q, hs, rfl⟩ := hs
  cases hrow : i.forward.context.row with
  | none => simp [Parameters.rankReadReady, hrow] at hs
  | some r =>
    have hr : i.row = r := by simp [Parameters.row, hrow]
    split at hs
    · rename_i hguard
      rw [hr] at hs
      have hg := hv r (Option.mem_def.mpr hrow)
      have hd : 0 < r.slack := r.query.slack_pos
      have hroom := (i.rankReadReady_iff hrow l N rate threshold 4).mp hguard
      have ht := rankReadBound_place hroom
      obtain ⟨hcost, hquery⟩ := hA hg ht hs
      change (p.enc z).length + 2 * (encOption encIndexedDigitOffset q).length + 1 ≤
        A * r.slack at hcost
      have hscale : C * r.slack = 2 * (A * r.slack) +
          2 * (rate * r.slack) + tags * r.slack := by
        simp only [C, Nat.add_mul, Nat.mul_assoc]
      have htags : 4 * (2 * Nat.card RawRowReadKind + Nat.card (Fin 2)) + 30 ≤ tags * r.slack :=
        Nat.le_mul_of_pos_right tags hd
      refine ⟨r, rfl, ?_⟩
      change ((p.enc z).length +
        2 * (encRoute K (groupRankAsk threshold i q)).length + 1 ≤ _) ∧ _
      cases hq : IndexedDigitOffset.decodeRequest i.signalRead.place q with
      | none =>
        have he : groupRankAsk threshold i q = (.inl (.inr none) : Route K) := by
          simp [groupRankAsk, hq]
        rw [he]
        refine ⟨?_, .inl rfl⟩
        rw [hscale]
        change (p.enc z).length + 2 * 2 + 1 ≤ _
        omega
      | some value =>
        obtain ⟨c, t⟩ := value
        have he : groupRankAsk threshold i q = (rankOperandRoute threshold c t : Route K) := by
          simp [groupRankAsk, hq]
        rw [he]
        obtain ⟨hi, hj⟩ := hquery c t hq
        refine ⟨?_, .inr ⟨c, t, rfl, hi, hj, rankReadBound_operand hroom hj⟩⟩
        have hindex : (encNat c).length ≤ (encOption encIndexedDigitOffset q).length := by
          rw [length_encNat_eq_size]
          exact IndexedDigitOffset.size_operand_decodeRequest_le hq
        have hplace := (length_encNat_le_self t).trans (hj.trans (Nat.add_le_add_right ht 4))
        have haddr : (encRoute K (rankOperandRoute threshold c t)).length =
            4 * (encFinite RawRowReadKind (.rankOperand threshold)).length +
              2 * (encNat c).length + 2 * (encFinite (Fin 2) 0).length +
                (encNat t).length + 10 := by
          change (encRowReadCall (.inr (.inr ⟨.rankOperand threshold, c⟩), ⟨0, t⟩)).length
            + 1 + 1 = _
          dsimp only [encRowReadCall]
          simp only [length_encPair, encRowSignalRead_apply, encRowReadTarget, encSum_inr,
            List.length_cons, encRawRowAddress_apply]
          omega
        have hb := (length_encFinite_lt (RawRowReadKind.rankOperand threshold)).le
        have hν := (length_encFinite_lt (0 : Fin 2)).le
        rw [haddr, hscale]
        omega
    · exact hs.elim

/-- The arithmetic controller for the threshold or first-coordinate rank. -/
def groupRankKind (l N rate : ℕ) (threshold : Bool) : (system P l N rate read hread).κ :=
  Sum.inr (.groupRank threshold)

/-- With restoring operand reads at the raw addresses, the controller returns the requested
rank digit and restores both shared registers. -/
theorem system_groupRank_runsTo (l N rate : ℕ) (threshold : Bool) (call : RowSignalRead)
    (a : α) (waiting : List (system P l N rate read hread).Frame) (state : ℕ × VertexMemory)
    (oracle : Route K → ℕ × VertexMemory → Reply K × ℕ × VertexMemory)
    (digits : ℕ → ℕ → Dig) {r : Row m}
    (hrow : ((system P l N rate read hread).par
      ((.inr (.inr (.inl (.groupRank threshold), call)), waiting), a)).forward.context.row = some r)
    (hplace : rankReadBound m l N rate threshold 4 call.place r.slack)
    (hgroup : r.query.producingGroup < groups r.query.budget)
    (hv : let p := descriptorGroupRankParams m l K N threshold r.query call.place
      |Finset.kthLargest p.rank (Finset.range p.count) (fun c =>
        streamVal fun j => (digits c j).val)| ≤ 1) :
    let sys := system P l N rate read hread
    let route : Route K := .inr (.inr (.inl (.groupRank threshold), call))
    let i := sys.par ((route, waiting), a)
    let proc := sys.proc (groupRankKind P (hread := hread) l N rate threshold)
    let p := descriptorGroupRankParams m l K N threshold r.query call.place
    (∀ {z c t}, proc.Saves i z (rankOperandRoute threshold c t) →
      oracle (rankOperandRoute threshold c t) state = (.inr (digits c t), state)) →
    (∀ {z}, proc.Saves i z (.inl (.inr none)) →
      oracle (.inl (.inr none)) state = (.inr zeroDig, state)) →
    proc.RunsTo i oracle (proc.start i, none) state
      (.inr (rankDigits p.rank p.count digits call.place), state) := by
  intro sys route i k par hreadDigit hidle
  let proc := groupRankController m l K N rate threshold
  change i.forward.context.row = some r at hrow
  have hr : i.row = r := by simp [Parameters.row, hrow]
  have hc : i.signalRead = call := rfl
  have hg := (i.rankReadReady_iff hrow l N rate threshold 4).mpr (hc.symm ▸ hplace)
  let p := descriptorGroupRankParams m l K N threshold r.query call.place
  let digit (q : Route K) : Dig :=
    match q with
    | .inr (.inr (.inr (.inr address), payload)) => digits address.index payload.place
    | _ => zeroDig
  let ideal (q : Route K) (s : ℕ × VertexMemory) := ((.inr (digit q) : Reply K), s)
  let digitsOf (q : Route K) (s : ℕ × VertexMemory) :=
    let result := ideal q s
    (result.1.elim (fun _ => zeroDig) id, result.2)
  let read (q : Option IndexedDigitOffset) := digitsOf (groupRankAsk threshold i q)
  let scan := (descriptorGroupRankProc m l K N threshold).comap
    (fun i : Parameters m K => (i.row.query, i.signalRead.place))
    (budget_prod (encRow_query_budget (budget_parameterRow m K))
      (encRowSignalRead_place_budget (budget_parameterRead m K)))
  let guarded := scan.guard zeroDig (rankReadReady_space m l K N rate threshold 4)
  have he : (proc.script i).run ideal state =
      (.inr (rankDigits p.rank p.count digits call.place), state) := by
    simp only [proc, groupRankController, liftRowRead, Proc.script_map, Script.run_bind]
    rw [Proc.run_mapAns _ _ (oracle := digitsOf) (fun _ _ => rfl)]
    change (let result := ((guarded.script i).mapAsk (groupRankAsk threshold i)).run digitsOf state
      ((.inr result.1 : Reply K), result.2)) = _
    rw [Proc.run_mapAsk (groupRankAsk threshold i) _ (oracle := read) (fun _ _ => rfl)]
    dsimp only [guarded]
    rw [Proc.run_guard]
    simp only [hg, ↓reduceIte, scan, Proc.script_comap]
    have hrun := run_descriptorGroupRankProc m l K N threshold r.query call.place state
      digits read (fun c t => by
        simp [read, digitsOf, groupRankAsk, hc, IndexedDigitOffset.decodeRequest_ofRequest,
          rankOperandRoute, ideal, digit]) rfl hv
    rw [hr, hc, hrun]
  have hrun := proc.runsTo_raw i ideal state
  rw [he] at hrun
  change proc.raw.RunsTo i oracle (proc.start i, none) state _
  refine (hrun.congr (Inv := (· = state)) ?_ rfl).1
  intro z req s hsave hs
  subst s
  have hvalid := validGroup_of_row hrow hgroup
  obtain ⟨row, hsome, _, hroute⟩ :=
    (groupRankController_saves m l K N rate threshold).choose_spec hvalid hsave
  have e : row = r := Option.some.inj (hsome.symm.trans hrow)
  subst row
  rcases hroute with rfl | ⟨c, t, rfl, _, _, _⟩
  · exact ⟨(hidle hsave).symm, rfl⟩
  · exact ⟨(hreadDigit hsave).symm, rfl⟩

/-- The guarded operand controller for either group rank. -/
def rankOperandKind (l N rate : ℕ) (threshold : Bool) : (system P l N rate read hread).κ :=
  Sum.inr (.rankOperand threshold)

/-- A rejected representative contributes the zero digit. An accepted one uses the full
size for the threshold, or signal zero of the group input for the first-coordinate rank.
The check and selected digit read restore the shared registers. -/
theorem system_rankOperand_runsTo (l N rate : ℕ) (threshold : Bool) (index : ℕ)
    (call : RowSignalRead) (a : α) (waiting : List (system P l N rate read hread).Frame)
    (state : ℕ × VertexMemory)
    (oracle : Route K → ℕ × VertexMemory → Reply K × ℕ × VertexMemory)
    (representative : Bool) (digit : Dig) {r : Row m}
    (hrow :
      let route : Route K := .inr (.inr (.inr (.inr ⟨.rankOperand threshold, index⟩), call))
      ((system P l N rate read hread).par ((route, waiting), a)).forward.context.row = some r)
    (hplace : rankReadBound m l N rate threshold 0 call.place r.slack)
    (hvalid : r.query.validCandidate m l K N = true) :
    let sys := system P l N rate read hread
    let route : Route K := .inr (.inr (.inr (.inr ⟨.rankOperand threshold, index⟩), call))
    let i := sys.par ((route, waiting), a)
    let proc := sys.proc (rankOperandKind P (hread := hread) l N rate threshold)
    (∀ {z}, proc.Saves i z (.inl (.inl (.retention (.inl ())))) →
      oracle (.inl (.inl (.retention (.inl ())))) state =
        (.inl (.inr (.inr representative)), state)) →
    (∀ {z}, proc.Saves i z (.inl (.inr none)) →
      (oracle (.inl (.inr none)) state).2 = state) →
    (representative = true → ∀ {z}, proc.Saves i z (rankDigitRoute threshold call.place) →
      oracle (rankDigitRoute threshold call.place) state = (.inr digit, state)) →
    proc.RunsTo i oracle (proc.start i, none) state
      (.inr (if representative then digit else zeroDig), state) := by
  intro sys route i k hrep hidle hreadDigit
  let proc := rankOperandController m l K N rate threshold
  change i.forward.context.row = some r at hrow
  have hr : i.row = r := by simp [Parameters.row, hrow]
  have hc : i.signalRead = call := rfl
  have htag : i.rankOperand = some threshold := rfl
  have hg := (i.rankReadReady_iff hrow l N rate threshold 0).mpr (hc.symm ▸ hplace)
  have hguard : i.rankOperandEnabled l N rate threshold = true := by
    simp [Parameters.rankOperandEnabled, htag, hg, hr, hvalid]
  have henabled : (i.rankOperand.isSome && (i.rankReadReady l N rate threshold 0 &&
      i.row.query.validCandidate m l K N)) = true := hguard
  let probe := rankRepresentativeProc m K
  let selected := rankSelectedProc m K threshold
  have hsave (z : proc.Z) (req : Route K)
      (h : (probe.seq selected (.inl (.inr none))).Saves i z req) :
      proc.Saves i z req := by
    change (if i.rankOperandEnabled l N rate threshold then
      (probe.seq selected (.inl (.inr none))).Saves i z req else False)
    simpa only [hguard, ↓reduceIte] using h
  have hprobe : proc.Saves i (.inl ()) (rankRepresentative K) :=
    hsave _ _ rfl
  have hres : probe.Res i representative := ⟨.inl (.inr (.inr representative)), by
    cases representative <;> rfl⟩
  have hsaveIdle : proc.Saves i (.inr (representative, none)) (.inl (.inr none)) :=
    hsave _ _ ⟨hres, .inl ⟨rfl, rfl⟩⟩
  have hscan : ((rankRepresentativeProc m K).script i).run oracle state =
      (representative, state) := by
    simp [rankRepresentativeProc, rankRepresentative, Proc.run_ask, hrep hprobe, boolReply,
      comparisonAnswer, replyBit]
  have he : (proc.script i).run oracle state =
      (.inr (if representative then digit else zeroDig), state) := by
    change ((rankOperandController m l K N rate threshold).script i).run oracle state = _
    simp only [rankOperandController, Proc.run_guard, henabled, ↓reduceIte]
    rw [Proc.script_seq, Proc.run_seqScript _ _ hscan (hidle hsaveIdle)]
    cases representative
    · rfl
    · have hs : selected.Saves (i, true) () (rankDigitRoute threshold call.place) := by
        change (if (true : Bool) then
          rankDigitRoute threshold call.place = rankDigitRoute threshold i.signalRead.place
          else False)
        simp only [hc, ↓reduceIte]
      have hselected :
          proc.Saves i (.inr (true, some ())) (rankDigitRoute threshold call.place) :=
        hsave _ _ ⟨hres, .inr ⟨(), rfl, hs⟩⟩
      change ((rankSelectedProc m K threshold).script (i, true)).run oracle state = _
      rw [rankSelectedProc, Proc.run_guard]
      change oracle (rankDigitRoute threshold i.signalRead.place) state = _
      rw [hc]
      exact hreadDigit rfl hselected
  change proc.raw.RunsTo i oracle (proc.start i, none) state _
  rw [← he]
  exact proc.runsTo_raw i oracle state

/-- The arithmetic controller for the preceding default. -/
def oldDefaultKind (l N rate : ℕ) : (system P l N rate read hread).κ := Sum.inr .oldDefault

/-- At the first group or at place zero the old-default digit is zero. Otherwise the only
call reads the previous group's clamped default at one place earlier and restores the state. -/
theorem system_oldDefault_runsTo (l N rate : ℕ) (call : RowSignalRead) (a : α)
    (waiting : List (system P l N rate read hread).Frame) (state : ℕ × VertexMemory)
    (oracle : Route K → (ℕ × VertexMemory) → Reply K × ℕ × VertexMemory)
    (digits : ℕ → Dig) :
    let sys := system P l N rate read hread
    let i := sys.par ((.inr (.inr (.inl (.thresholdInput false), call)), waiting), a)
    let proc := sys.proc (oldDefaultKind P (hread := hread) l N rate)
    ∀ {r : Row m}, i.forward.context.row = some r → call.place ≤ rate * r.slack →
      (∀ {z}, 0 < r.query.producingGroup → 0 < call.place →
        proc.Saves i z (.inr (.inr (.inr (.inl none), ⟨0, call.place - 1⟩))) →
        oracle (.inr (.inr (.inr (.inl none), ⟨0, call.place - 1⟩))) state =
          (.inr (digits (call.place - 1)), state)) →
      proc.RunsTo i oracle (proc.start i, none) state
        (.inr (if r.query.producingGroup ≠ 0 ∧ 1 ≤ call.place
          then digits (call.place - 1) else zeroDig), state) := by
  intro sys i proc r hrow hplace hreadDigit
  let controller := oldDefaultController m K rate
  have hr : i.row = r := by simp [Parameters.row, hrow]
  have hc : i.signalRead = call := rfl
  change call.place ≤ rate * r.query.slack at hplace
  have hrun := controller.runsTo_raw i oracle state
  have hguard : i.oldDefaultReady rate = true ↔
      r.query.producingGroup ≠ 0 ∧ 1 ≤ call.place := by
    simp only [Parameters.oldDefaultReady, hrow, hr, hc, hplace, decide_true, Option.isSome_some,
      Bool.true_and, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun h => ⟨Nat.ne_of_gt h.1, Nat.succ_le_of_lt h.2⟩,
      fun h => ⟨Nat.pos_of_ne_zero h.1, Nat.lt_of_succ_le h.2⟩⟩
  have he : (controller.script i).run oracle state =
        (.inr (if r.query.producingGroup ≠ 0 ∧ 1 ≤ call.place
          then digits (call.place - 1) else zeroDig), state) := by
    simp only [controller, oldDefaultController, Proc.run_guard]
    by_cases h : r.query.producingGroup ≠ 0 ∧ 1 ≤ call.place
    · have hsave : proc.Saves i () (oldDefaultRoute call.place) := by
        change (if i.oldDefaultReady rate then oldDefaultRoute call.place =
          oldDefaultRoute i.signalRead.place else False)
        simp only [hguard.mpr h, ↓reduceIte, hc]
      have hresult := hreadDigit (Nat.pos_of_ne_zero h.1) (Nat.lt_of_succ_le h.2) hsave
      rw [ite_eq_left h]
      simp only [hguard.mpr h, ↓reduceIte, Proc.run_ask, hc, oldDefaultRoute, clampedReadRoute,
        hresult]
    · have hfalse : ¬ i.oldDefaultReady rate = true := fun hh => h (hguard.mp hh)
      simp [hfalse, h]
  rw [he] at hrun
  exact hrun

/-- The arithmetic controller for a row expression node. -/
def expressionKind (l N rate : ℕ) (p : RowExprProgram) (node : p.expr.ScheduledNode) :
    (system P l N rate read hread).κ := Sum.inr (.expression ⟨p, node⟩)

/-- A saved operand read fits the expression's cap and leaves its downstream reserve intact. -/
theorem system_expression_read_bound (l N rate : ℕ) (p : RowExprProgram)
    (node : p.expr.ScheduledNode) (q : Route K)
    (a : α) (waiting : List (system P l N rate read hread).Frame) (target : RowReadKind)
    (operand : RowSignalRead) :
    let sys := system P l N rate read hread
    let i := sys.par ((q, waiting), a)
    let proc := sys.proc (expressionKind P (hread := hread) l N rate p node)
    ∀ {r : Row m} {z : proc.Z}, i.forward.context.row = some r →
      proc.Saves i z (.inr (.inr (.inl target, operand))) →
      operand.place + (descriptorSumWidth m l N r.slack + 8 + target.reserve) ≤
        rate * r.slack := by
  intro sys i proc r z hrow hsave
  have hs : (expressionController m l K N rate p node).Saves i z
      (.inr (.inr (.inl target, operand))) := hsave
  obtain ⟨henabled, req, hs, hreq⟩ := expressionController_saved hs
  obtain ⟨_, hcharge⟩ := ScheduleContext.saved_call_charge p.expr
  obtain ⟨hnext, _, _⟩ := hcharge (expressionContext_legal henabled) rfl hs
  cases req with
  | none => simp [expressionAsk] at hreq
  | some child =>
    let c := i.expressionContext l N rate p node
    have e : ((.inl target : RowReadTarget), operand) =
        (.inl (expressionTarget p child.node).1,
          ⟨(expressionTarget p child.node).2, child.place⟩) :=
      Sum.inr.inj (Sum.inr.inj hreq)
    have htarget := Sum.inl.inj (congrArg Prod.fst e)
    have hp : operand.place = child.place := congrArg (fun x => x.2.place) e
    have ht : (c.step (some child)).place = child.place :=
      ScheduleContext.step_place _ _
    have hl := hnext.2.1
    change (c.step (some child)).place ≤ _ at hl
    rw [ht] at hl
    have hcap : child.place + (expressionTarget p child.node).1.reserve ≤
        i.expressionCap l N rate p + p.reserve := by
      cases hleaf : child.node.val.leaf? with
      | none =>
        have hn : (c.step (some child)).node = some child.node :=
          ScheduleContext.step_node _ _
        have ho := ScheduleContext.step_outer_eq_zero p.shape.1 c (some child)
        have hd := hnext.2.2.2 child.node hn
        change child.node.val.clock (c.step (some child)).place (c.step (some child)).outer +
          child.node.val.depth * gapBound p.expr ≤ _ at hd
        rw [ht, ho, expressionNode_clock p child.node] at hd
        simp only [expressionTarget, hleaf, Option.elim_none, RowReadKind.reserve]
        omega
      | some label =>
        simp only [expressionTarget, hleaf, Option.elim_some]
        exact Nat.add_le_add hl (expressionLeaf_reserve p label)
    have hr : i.row = r := by simp [Parameters.row, hrow]
    unfold Parameters.expressionCap at hcap
    rw [hr] at hcap
    have hprec := of_decide_eq_true (Bool.and_eq_true_iff.mp henabled).2
    rw [hr] at hprec
    change operand.place + (descriptorSumWidth m l N r.query.slack + 8 + target.reserve) ≤
      rate * r.query.slack
    rw [hp, htarget]
    omega

/-- A rank request emitted by a threshold expression fits the rank scan's four extra
places and leaves room for computing a full-size operand. -/
theorem system_threshold_rank_bound (l N rate : ℕ) (buffered : Bool)
    (node : (RowExprProgram.threshold buffered).expr.ScheduledNode) (call : RowSignalRead)
    (a : α) (waiting : List (system P l N rate read hread).Frame) (operand : RowSignalRead) :
    let sys := system P l N rate read hread
    let p := RowExprProgram.threshold buffered
    let q : Route K := .inr (.inr (.inl (.expression ⟨p, node⟩), call))
    let i := sys.par ((q, waiting), a)
    let proc := sys.proc (expressionKind P (hread := hread) l N rate p node)
    ∀ {r : Row m} {z : proc.Z}, i.forward.context.row = some r →
      proc.Saves i z (.inr (.inr (.inl (.groupRank true), operand))) →
      rankReadBound m l N rate true 4 operand.place r.slack := by
  intro sys p q i proc r z hrow hsave
  have h := system_expression_read_bound P (hread := hread) l N rate p node q a waiting
    (.groupRank true) operand hrow hsave
  unfold rankReadBound
  dsimp only [RowReadKind.reserve] at h
  omega

/-- With room for the remaining numeric depth, a non-leaf node returns its expression digit
and restores the registers. It only needs correct replies at its saved call sites. -/
theorem system_expression_runsTo (l N rate : ℕ) (p : RowExprProgram)
    (node : p.expr.ScheduledNode) (q : Route K)
    (a : α) (waiting : List (system P l N rate read hread).Frame) (state : ℕ × VertexMemory)
    (oracle : Route K → (ℕ × VertexMemory) → Reply K × ℕ × VertexMemory)
    (digits : p.Operand → ℕ → Dig) :
    let sys := system P l N rate read hread
    let i := sys.par ((q, waiting), a)
    let proc := sys.proc (expressionKind P (hread := hread) l N rate p node)
    ∀ {r : Row m}, i.forward.context.row = some r →
      (p.needsCandidate = true → r.query.validCandidate m l K N = true) →
      i.signalRead.place + node.val.depth * gapBound p.expr +
        (descriptorSumWidth m l N r.slack + 8 + p.reserve) ≤ rate * r.slack →
      node.val.leaf? = none →
      (∀ {z req}, proc.Saves i z (expressionAsk p req) →
        let result := oracle (expressionAsk p req) state
        (result.1.elim (fun _ => zeroDig) id, result.2) =
          node.answer i.signalRead.place 0 (fun signal t s => (digits signal t, s)) req state) →
      proc.RunsTo i oracle (proc.start i, none) state
        (.inr (NumCtx.dig digits ⟨node.val, i.signalRead.place, 0⟩), state) := by
  intro sys i proc r hrow hvalid hplace hleaf hreadDigit
  change i.forward.context.row = some r at hrow
  have hr : i.row = r := by simp [Parameters.row, hrow]
  change i.signalRead.place + node.val.depth * gapBound p.expr +
    (descriptorSumWidth m l N r.slack + 8 + p.reserve) ≤ rate * r.slack at hplace
  have hv : (!p.needsCandidate || r.query.validCandidate m l K N) = true := by
    cases h : p.needsCandidate
    · rfl
    · simp [hvalid h]
  have hguard : i.expressionEnabled l N rate p node = true := by
    simp only [Parameters.expressionEnabled, hrow, hr, Option.isSome_some, hv,
      Bool.true_and, decide_eq_true_eq]
    exact hplace
  have he := run_expressionController m l K N rate p node i oracle digits state hguard hleaf
    (fun hs => hreadDigit hs)
  rw [← he]
  exact (expressionController m l K N rate p node).runsTo_raw i oracle state

/-- The shared arithmetic controller. The true branch computes the descriptor increment
and the false branch reads the input before clamping. -/
def groupKind (l N rate : ℕ) (increment : Bool) :
    (system P l N rate read hread).κ := Sum.inr (.row increment)

/-- An enabled increment returns the scheduled digit of the normalized descriptor sum.
The subordinate calls provide the individual signed digits and restore both registers. -/
theorem system_increment_runsTo (l N rate : ℕ) (call : RowSignalRead) (a : α)
    (waiting : List (system P l N rate read hread).Frame) (state : ℕ × VertexMemory)
    (oracle : Route K → ℕ × VertexMemory → Reply K × ℕ × VertexMemory)
    (term : ℕ → ℕ → Dig) {r : Row m}
    (hrow : ((system P l N rate read hread).par
      ((.inr (.inr (.inl .increment, call)), waiting), a)).forward.context.row = some r)
    (hcandidate : r.query.validCandidate m l K N = true)
    (hplace : call.place + descriptorSumWidth m l N r.slack + 4 ≤ rate * r.slack)
    (hnorm : |∑ i ∈ Finset.range (descCount m l N r.slack),
      streamVal (fun t => (term i t).val)| ≤ 1) :
    let sys := system P l N rate read hread
    let arg := sys.par ((.inr (.inr (.inl .increment, call)), waiting), a)
    let proc := sys.proc (groupKind P (hread := hread) l N rate true)
    (∀ {z i t}, i < descCount m l N r.slack →
      t ≤ call.place + descriptorSumWidth m l N r.slack + 4 →
      proc.Saves arg z (.inr (.inl ⟨call.signal, i, t⟩)) →
      oracle (.inr (.inl ⟨call.signal, i, t⟩)) state = (.inr (term i t), state)) →
    (∀ {z}, proc.Saves arg z (.inl (.inr none)) →
      oracle (.inl (.inr none)) state = (.inr zeroDig, state)) →
    proc.RunsTo arg oracle (proc.start arg, none) state
      (.inr (descriptorIncrementDigit m l N r.slack term call.place), state) := by
  intro sys arg raw hterm hnoop
  let proc := groupController m l K N rate true
  change arg.forward.context.row = some r at hrow
  have hr : arg.row = r := by simp [Parameters.row, hrow]
  have hc : arg.signalRead = call := rfl
  have hguard : arg.validRowRead l N rate 4 = true := by
    change call.place + descriptorSumWidth m l N r.query.slack + 4 ≤ rate * r.query.slack at hplace
    simp [Parameters.validRowRead, hrow, hr, hc, hcandidate, hplace]
  let p := arg.readPosition .increment
  have hp : p = ⟨r.query.budget, r.query.producingGroup, call.place, .increment, 0⟩ := by
    simp only [p, Parameters.readPosition, hr, hc]
  let ideal (q : Route K) (s : ℕ × VertexMemory) : Reply K × ℕ × VertexMemory :=
    (.inr (q.contribution.elim zeroDig fun c => term c.descriptor c.place), s)
  let readTerm (x : RowInputContext) (s : ℕ × VertexMemory) := (term x.operand x.place, s)
  have hs : ((RowInputContext.proc m l N true).script p).run
      (fun q s => if q.call = .descriptor then readTerm (p.step q) s else (zeroDig, s)) state =
        (descriptorIncrementDigit m l N r.slack term call.place, state) := by
    rw [hp]
    exact RowInputContext.runIncrement_spec m l N _ readTerm state term (fun _ _ _ => rfl) hnorm
  have he : (proc.script arg).run ideal state =
      (.inr (descriptorIncrementDigit m l N r.slack term call.place), state) := by
    change ((groupController m l K N rate true).script arg).run ideal state = _
    let localRead (q : RowInputRequest) (s : ℕ × VertexMemory) :=
      if q.call = .descriptor then readTerm (p.step q) s else (zeroDig, s)
    rw [run_groupController m l K N rate true arg ideal localRead state hguard]
    · change (let result := ((RowInputContext.proc m l N true).script p).run _ state
        (Sum.inr result.1, result.2)) = _
      rw [hs]
    · intro q s
      by_cases h : q.call = .descriptor <;>
        simp [rowReadAsk, incrementAsk, localRead, p, h, readTerm, ideal, Route.contribution]
  have hrun := proc.runsTo_raw arg ideal state
  rw [he] at hrun
  refine (hrun.congr (Inv := (· = state)) ?_ rfl).1
  intro z req s hsave hs
  subst s
  have hcall := hsave
  change ∃ request, (if arg.validRowRead l N rate 4 then
    (RowInputContext.proc m l N true).Saves p z request else False) ∧
      req = incrementAsk arg request at hsave
  obtain ⟨q, hq, rfl⟩ := hsave
  simp only [hguard, ↓reduceIte] at hq
  by_cases h : q.call = .descriptor
  · have ⟨_, _, _, hi, ht⟩ := RowInputContext.step_descriptor_bounds m l N hq h
    have hslack : p.slack = r.slack := by
      simp only [hp, RowInputContext.slack, Row.slack]
    have hplace' : p.place = call.place := by rw [hp]
    rw [hslack] at hi ht
    rw [hplace'] at ht
    simp only [incrementAsk, h, ↓reduceIte, hc, ideal, Route.contribution,
      Option.elim_some, and_true]
    have hroute : incrementAsk arg q = .inr (.inl ⟨call.signal, (p.step q).operand,
        (p.step q).place⟩) := by
      simp only [incrementAsk, h, ↓reduceIte, hc, p]
    exact (hterm hi ht (hroute ▸ hcall)).symm
  · have hroute : incrementAsk arg q = .inl (.inr none) := by
      simp only [incrementAsk, h, ↓reduceIte]
    have hz := hnoop (hroute ▸ hcall)
    simp [hroute, ideal, Route.contribution, hz]

/-- The input controller aligns the preceding clamped entry and the current increment.
Its oracle supplies the two streams only at the places requested by the schedule. -/
theorem system_rowInput_runsTo (l N rate : ℕ) (index : Option ℕ) (call : RowSignalRead) (a : α)
    (waiting : List (system P l N rate read hread).Frame) (state : ℕ × VertexMemory)
    (oracle : Route K → ℕ × VertexMemory → Reply K × ℕ × VertexMemory)
    (previous increment : ℕ → Dig) {r : Row m}
    (hrow : ((system P l N rate read hread).par
      ((rowReadRoute false index call, waiting), a)).forward.context.row = some r)
    (hcandidate : r.query.validCandidate m l K N = true)
    (hplace : call.place + descriptorSumWidth m l N r.slack + 8 ≤ rate * r.slack)
    (hprevNorm : 0 < r.query.producingGroup → |streamVal fun t => (previous t).val| ≤ 1)
    (hincNorm : |streamVal fun t => (increment t).val| ≤ 1) :
    let sys := system P l N rate read hread
    let arg := sys.par ((rowReadRoute false index call, waiting), a)
    let proc := sys.proc (groupKind P (hread := hread) l N rate false)
    (∀ {z t}, 0 < r.query.producingGroup → t ≤ call.place + 4 →
      proc.Saves arg z (.inr (.inr (.inl .previousEntry, ⟨call.signal, t⟩))) →
      oracle (.inr (.inr (.inl .previousEntry, ⟨call.signal, t⟩))) state =
        (.inr (previous t), state)) →
    (∀ {z t}, t + 3 * r.slack ≤ call.place + 4 →
      proc.Saves arg z (.inr (.inr (.inl .increment, ⟨call.signal, t⟩))) →
      oracle (.inr (.inr (.inl .increment, ⟨call.signal, t⟩))) state =
        (.inr (increment t), state)) →
    (∀ {z}, proc.Saves arg z (.inl (.inr none)) →
      oracle (.inl (.inr none)) state = (.inr zeroDig, state)) →
    proc.RunsTo arg oracle (proc.start arg, none) state
      (.inr (retentionInputDigit (decide (r.query.producingGroup = 0)) r.slack
        previous increment call.place), state) := by
  intro sys arg raw hprev hinc hnoop
  let proc := groupController m l K N rate false
  change arg.forward.context.row = some r at hrow
  have hr : arg.row = r := by simp [Parameters.row, hrow]
  have hc : arg.signalRead = call := by cases index <;> rfl
  have hguard : arg.validRowRead l N rate 8 = true := by
    change call.place + descriptorSumWidth m l N r.query.slack + 8 ≤ rate * r.query.slack at hplace
    simp [Parameters.validRowRead, hrow, hr, hc, hcandidate, hplace]
  let p := arg.readPosition .input
  have hp : p = ⟨r.query.budget, r.query.producingGroup, call.place, .input, 0⟩ := by
    simp only [p, Parameters.readPosition, hr, hc]
  have hslack : p.slack = r.slack := by simp only [hp, RowInputContext.slack, Row.slack]
  have hgroup : p.group = r.query.producingGroup := congrArg RowInputContext.group hp
  have hbasePlace : p.place = call.place := congrArg RowInputContext.place hp
  let digit (q : Route K) : Dig :=
    match q with
    | .inr (.inr (.inl .previousEntry, r)) => previous r.place
    | .inr (.inr (.inl .increment, r)) => increment r.place
    | _ => zeroDig
  let ideal (q : Route K) (s : ℕ × VertexMemory) := ((.inr (digit q) : Reply K), s)
  let readSignal (x : RowInputContext) (s : ℕ × VertexMemory) :=
    (if x.call = .previousEntry then previous x.place else increment x.place, s)
  have he : (proc.script arg).run ideal state =
      (.inr (retentionInputDigit (decide (r.query.producingGroup = 0)) r.slack
        previous increment call.place), state) := by
    change ((groupController m l K N rate false).script arg).run ideal state = _
    let localRead (q : RowInputRequest) (s : ℕ × VertexMemory) :=
      if q.call = .increment ∨ q.call = .previousEntry then readSignal (p.step q) s
      else (zeroDig, s)
    rw [run_groupController m l K N rate false arg ideal localRead state hguard]
    · have hresult := RowInputContext.runInput_spec m l N p readSignal state previous increment
        (fun _ t => rfl) (fun t => rfl)
        (fun h => hprevNorm (Nat.pos_of_ne_zero (hgroup ▸ h))) hincNorm
      change (let result := ((RowInputContext.proc m l N false).script p).run localRead state
        (Sum.inr result.1, result.2)) = _
      rw [show ((RowInputContext.proc m l N false).script p).run localRead state = _ from hresult,
        hgroup, hslack, hbasePlace]
    · intro q s
      have htag := RowInputContext.step_call (arg.readPosition .input) q
      cases h : q.call <;> simp [rowReadAsk, rowInputAsk, localRead, p, h, ideal, digit,
        readSignal, htag]
  have hrun := proc.runsTo_raw arg ideal state
  rw [he] at hrun
  refine (hrun.congr (Inv := (· = state)) ?_ rfl).1
  intro z req s hsave hs
  subst s
  have hcall := hsave
  change ∃ request, (if arg.validRowRead l N rate 8 then
    (RowInputContext.proc m l N false).Saves p z request else False) ∧
      req = rowInputAsk arg request at hsave
  obtain ⟨q, hq, rfl⟩ := hsave
  simp only [hguard, ↓reduceIte] at hq
  rcases (RowInputContext.input_saves m l N hq).1 with h | ⟨h, hg, _, ht, _⟩ | ⟨h, _, _, ht, _⟩
  · have hroute : rowInputAsk arg q = .inl (.inr none) := by
      simp only [rowInputAsk, h, reduceCtorEq, or_self, ↓reduceIte]
    have hz := hnoop (hroute ▸ hcall)
    simp [hroute, ideal, digit, hz]
  · have hg' : 0 < r.query.producingGroup := by rw [hgroup] at hg; omega
    rw [hbasePlace] at ht
    have hroute : rowInputAsk arg q = .inr (.inr (.inl .previousEntry,
        ⟨call.signal, (p.step q).place⟩)) := by
      simp only [rowInputAsk, h, reduceCtorEq, or_true, ↓reduceIte, hc, p]
    simpa only [hroute, ideal, digit, and_true] using (hprev hg' ht (hroute ▸ hcall)).symm
  · rw [hslack, hbasePlace] at ht
    have hroute : rowInputAsk arg q = .inr (.inr (.inl .increment,
        ⟨call.signal, (p.step q).place⟩)) := by
      simp only [rowInputAsk, h, true_or, ↓reduceIte, reduceCtorEq, hc, p]
    simpa only [hroute, ideal, digit, and_true] using (hinc ht (hroute ▸ hcall)).symm

private theorem length_incrementAsk_le (m l K N rate : ℕ) :
    ∃ C : ℕ, ∀ {i : Parameters m K} {q : RowInputRequest}
      {z : (RowInputContext.proc m l N true).Z},
      let p := (i.readPosition .increment)
      p.group < groups p.clock →
      p.place + descriptorSumWidth m l N p.slack + 4 ≤ rate * p.slack →
      (RowInputContext.proc m l N true).Saves p z q →
      (encRoute K (incrementAsk i q)).length ≤ C * p.slack ∧
        (incrementAsk i q = .inl (.inr none) ∨ ∃ c : Call, incrementAsk i q = .inr (.inl c)) := by
  obtain ⟨I, hI⟩ := length_encNat_le_of_le_descriptorCandidateCount m l K N
  let tags := 2 * Nat.card (Fin 2) + 4
  let C := 2 * I + rate + tags
  refine ⟨C, fun {i q z} hg hplace hs => ?_⟩
  let p := (i.readPosition .increment)
  have hd : 0 < p.slack := dyadicSlack_pos _ _
  by_cases hq : q.call = .descriptor
  · have ⟨_, _, _, hi, ht⟩ := RowInputContext.step_descriptor_bounds m l N hs hq
    have hbnd : (p.step q).operand ≤ descriptorCandidateCount m l K N
        (groups p.clock) p.group :=
      hi.le.trans (Nat.le_add_left _ _)
    have hiLen : (encNat (p.step q).operand).length ≤ I * p.slack := hI hg hbnd
    have htLen : (encNat (p.step q).place).length ≤ rate * p.slack :=
      (length_encNat_le_self _).trans (ht.trans hplace)
    have htTag : 2 * (encFinite (Fin 2) i.signalRead.signal).length + 4 ≤ tags * p.slack :=
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (length_encFinite_lt _).le) 4).trans
        (Nat.le_mul_of_pos_right tags hd)
    simp only [incrementAsk, hq, ↓reduceIte]
    refine ⟨?_, .inr ⟨_, rfl⟩⟩
    change (encCall ⟨i.signalRead.signal, (p.step q).operand, (p.step q).place⟩).length + 2 ≤
      C * p.slack
    rw [encCall_apply, length_encPair, length_encPair]
    dsimp only [C]
    simp only [Nat.add_mul, Nat.mul_assoc]
    omega
  · simp only [incrementAsk, hq, ↓reduceIte]
    refine ⟨?_, .inl trivial⟩
    change 2 ≤ _
    exact (show 2 ≤ C by dsimp [C, tags]; omega).trans (Nat.le_mul_of_pos_right _ hd)

private theorem length_rowInputAsk_le (m l K N rate : ℕ) :
    ∃ C : ℕ, ∀ {i : Parameters m K} {q : RowInputRequest}
      {z : (RowInputContext.proc m l N false).Z},
      let p := i.readPosition .input
      p.place + 8 ≤ rate * p.slack →
      (RowInputContext.proc m l N false).Saves p z q →
      (encRoute K (rowInputAsk i q)).length ≤ C * p.slack ∧
        (rowInputAsk i q = .inl (.inr none) ∨ ∃ call : RowSignalRead,
          rowInputAsk i q = .inr (.inr (.inl .increment, call)) ∨
            rowInputAsk i q = .inr (.inr (.inl .previousEntry, call))) := by
  let tags := 2 * Nat.card RowReadKind + 2 * Nat.card (Fin 2) + 6
  let C := rate + tags
  refine ⟨C, fun {i q z} hplace hs => ?_⟩
  let p := i.readPosition .input
  change p.place + 8 ≤ rate * p.slack at hplace
  have hd : 0 < p.slack := dyadicSlack_pos _ _
  have bound (op : RowReadKind) (h : (p.step q).place ≤ p.place + 4) :
      (encRoute K (.inr (.inr (.inl op, ⟨i.signalRead.signal, (p.step q).place⟩)))).length ≤
        C * p.slack := by
    have hl := length_encNat_le_self (p.step q).place
    have ht : (p.step q).place ≤ rate * p.slack := h.trans (by omega)
    have htags : 2 * (encFinite RowReadKind op).length +
        2 * (encFinite (Fin 2) i.signalRead.signal).length + 6 ≤ tags * p.slack := by
      have ho := (length_encFinite_lt op).le
      have hi := (length_encFinite_lt i.signalRead.signal).le
      exact (show _ ≤ tags by dsimp [tags]; omega).trans (Nat.le_mul_of_pos_right tags hd)
    change (encRowReadCall (.inl op, ⟨i.signalRead.signal, (p.step q).place⟩)).length + 2 ≤ _
    simp only [encRowReadCall, encRowReadTarget, length_encPair, encSum_inl,
      List.length_cons, encRowSignalRead_apply]
    dsimp only [C]
    rw [Nat.add_mul]
    omega
  rcases (RowInputContext.input_saves m l N hs).1 with hq | ⟨hq, _, _, ht, _⟩ | ⟨hq, _, _, ht, _⟩
  · simp only [rowInputAsk, hq, reduceCtorEq, false_or, ↓reduceIte]
    refine ⟨?_, .inl trivial⟩
    change 2 ≤ C * p.slack
    exact (show 2 ≤ C by dsimp [C, tags]; omega).trans (Nat.le_mul_of_pos_right _ hd)
  · have h : rowInputAsk i q = .inr (.inr (.inl .previousEntry,
        ⟨i.signalRead.signal, (p.step q).place⟩)) := by
      simp [rowInputAsk, hq, p]
    exact ⟨h ▸ bound .previousEntry ht, .inr ⟨_, .inr h⟩⟩
  · have h : rowInputAsk i q = .inr (.inr (.inl .increment,
        ⟨i.signalRead.signal, (p.step q).place⟩)) := by
      simp [rowInputAsk, hq, p]
    have ht' : (p.step q).place ≤ p.place + 4 := Nat.le_trans (Nat.le_add_right ..) ht
    exact ⟨h ▸ bound .increment ht', .inr ⟨_, .inl h⟩⟩

private theorem length_rowReadAsk_le (m l K N rate : ℕ) (increment : Bool) :
    ∃ C : ℕ, ∀ {i : Parameters m K} {q : RowInputRequest}
      {z : (RowInputContext.proc m l N increment).Z},
      let p := i.readPosition (rowReadOp increment)
      let req := rowReadAsk increment i q
      p.group < groups p.clock →
      p.place + descriptorSumWidth m l N p.slack + rowReadLookahead increment ≤ rate * p.slack →
      (RowInputContext.proc m l N increment).Saves p z q →
      (encRoute K req).length ≤ C * p.slack ∧ req.replay = none ∧
        ∀ rc : RowSignalRead,
          routeTier m (.inr (.inr (.inl (rowReadKind increment), rc)) : Route K) <
            routeTier m req := by
  cases increment
  · obtain ⟨C, hC⟩ := length_rowInputAsk_le m l K N rate
    refine ⟨C, fun {i q z} _ hp hs => ?_⟩
    change (i.readPosition .input).place +
      descriptorSumWidth m l N (i.readPosition .input).slack + 8 ≤
        rate * (i.readPosition .input).slack at hp
    obtain ⟨hcharge, hreq⟩ := hC (i := i) (q := q) (by omega) hs
    change (encRoute K (rowInputAsk i q)).length ≤ C * (i.readPosition .input).slack ∧
      (rowInputAsk i q).replay = none ∧
      ∀ rc : RowSignalRead, routeTier m (.inr (.inr (.inl .input, rc)) : Route K) <
        routeTier m (rowInputAsk i q)
    refine ⟨hcharge, ?_⟩
    rcases hreq with h | ⟨c, h | h⟩ <;> rw [h]
    · exact ⟨rfl, fun _ => show bandTier 25 < bandTier 63 from by decide⟩
    · exact ⟨rfl, fun _ => show bandTier 25 < bandTier 27 from by decide⟩
    · exact ⟨rfl, fun _ => show bandTier 25 < bandTier 26 from by decide⟩
  · obtain ⟨C, hC⟩ := length_incrementAsk_le m l K N rate
    refine ⟨C, fun {i q z} hg hp hs => ?_⟩
    obtain ⟨hcharge, hreq⟩ := hC (i := i) (q := q) hg hp hs
    change (encRoute K (incrementAsk i q)).length ≤ C * (i.readPosition .increment).slack ∧
      (incrementAsk i q).replay = none ∧
      ∀ rc : RowSignalRead, routeTier m (.inr (.inr (.inl .increment, rc)) : Route K) <
        routeTier m (incrementAsk i q)
    refine ⟨hcharge, ?_⟩
    rcases hreq with h | ⟨c, h⟩ <;> rw [h]
    · exact ⟨rfl, fun _ => show bandTier 27 < bandTier 63 from by decide⟩
    · exact ⟨rfl, fun _ => show bandTier 27 < bandTier 28 from by decide⟩

private theorem system_rowRead_transition (l N rate : ℕ) (increment : Bool)
    (henter : ∀ (a : α) (q : Request K) (waiting : List P.Frame),
      (P.par ((.row .enter, (q, none) :: waiting), a)).base =
        (P.par ((q, waiting), a)).base) :
    let sys := system P l N rate read hread
    let tag := groupKind P (hread := hread) l N rate increment
    ∃ C : ℕ, ∀ {index : Option ℕ} {call : RowSignalRead} {waiting : List sys.Frame} {a : α}
      {z : (sys.proc tag).Z} {req : Route K},
      let parent := sys.par ((rowReadRoute increment index call, waiting), a)
      let saved : sys.Frame := (rowReadRoute increment index call, some ⟨tag, z⟩)
      let child := sys.par ((req, saved :: waiting), a)
      parent.forward.base.ValidGroup →
      (sys.proc tag).Saves parent z req →
      child.forward.base.ValidGroup ∧ child.rank < parent.rank ∧
        (sys.encFrame saved).length + 1 + (2 * (encRoute K req).length + C * child.rank) ≤
          2 * (encRoute K (rowReadRoute increment index call)).length +
            C * parent.rank := by
  let sys := system P l N rate read hread
  let tag := groupKind P (hread := hread) l N rate increment
  let node := RowInputContext.proc m l N increment
  let _ := sys.finite
  obtain ⟨D, hD⟩ := RowInputContext.proc_saves m l N
  obtain ⟨callCharge, hCall⟩ := length_rowReadAsk_le m l K N rate increment
  let frameTags := 2 * Nat.card sys.κ + 4
  let C := D + 2 * callCharge + frameTags
  refine ⟨C, fun {index call waiting a z req} hvalid hsave => ?_⟩
  let parent := sys.par ((rowReadRoute increment index call, waiting), a)
  let saved : sys.Frame := (rowReadRoute increment index call, some ⟨tag, z⟩)
  let child := sys.par ((req, saved :: waiting), a)
  change ∃ request, (if parent.validRowRead l N rate (rowReadLookahead increment) then
    node.Saves (parent.readPosition (rowReadOp increment)) z request else False) ∧
      req = rowReadAsk increment parent request at hsave
  obtain ⟨q, hs, rfl⟩ := hsave
  cases hrow : parent.forward.context.row with
  | none => simp [Parameters.validRowRead, hrow] at hs
  | some r =>
    have hcall : parent.signalRead = call := by cases increment <;> cases index <;> rfl
    have hr : parent.row = r := by simp [Parameters.row, hrow]
    have hinc : parent.readPosition (rowReadOp increment) =
        ⟨r.query.budget, r.query.producingGroup, call.place, rowReadOp increment, 0⟩ := by
      simp only [Parameters.readPosition, hr, hcall]
    have hquery : parent.forward.context.query = some r.query :=
      congrArg (Option.map Row.query) hrow
    obtain ⟨base, hb, hclock, hgroup⟩ := parent.forward.query_base hquery
    have hg := hvalid base (Option.mem_def.mpr hb)
    have hrg : r.query.producingGroup < groups r.query.budget := by
      simpa only [hclock, hgroup] using hg
    let p := parent.readPosition (rowReadOp increment)
    have hpg : p.group < groups p.clock := by simpa [p, hinc] using hrg
    have hslack : p.slack = r.query.slack := by
      simp [p, hinc, RowInputContext.slack, KeptVisitInput.slack]
    simp only [Parameters.validRowRead, hrow, Option.isSome_some, Bool.true_and, hr,
      hcall] at hs
    split at hs
    · rename_i hguard
      have hplace := of_decide_eq_true (Bool.and_eq_true_iff.mp hguard).2
      have hplace' : p.place + descriptorSumWidth m l N p.slack + rowReadLookahead increment ≤
          rate * p.slack := by
        have hp : p.place = call.place := congrArg RowInputContext.place hinc
        rw [hp, hslack]
        exact hplace
      have hmode : p.call = rowReadOp increment := rfl
      have ⟨_, _, hlocal⟩ := hD (increment := increment) hpg hmode hs
      rw [hslack] at hlocal
      change (node.enc z).length + (encRowInputRequest q).length + 1 ≤ D * r.query.slack
        at hlocal
      obtain ⟨hlen, hroute, htier⟩ := hCall (i := parent) (q := q) hpg hplace' hs
      have he : child.forward.base = parent.forward.base := by
        change (P.par
          (project P l N rate (rowReadAsk increment parent q, saved :: waiting), a)).base =
          (P.par (project P l N rate (rowReadRoute increment index call, waiting), a)).base
        simp only [project, hroute, Option.getD_none]
        cases increment <;> cases index
        · rfl
        · exact henter _ _ _
        · rfl
        · rfl
      have htier' : routeTier m parent.current < routeTier m child.current := by
        have h := htier call
        cases increment <;> cases index <;> exact h
      rw [hslack] at hlen
      have hd := Parameters.sameGroup_drop hb hg hclock hgroup he htier'
      have hpos := r.query.slack_pos
      have hf : (sys.encFrame saved).length =
          2 * (encRoute K (rowReadRoute increment index call)).length +
            2 * (encFinite sys.κ tag).length + (node.enc z).length + 3 :=
        sys.length_encFrame_some (rowReadRoute increment index call) tag z
      have htag : (encFinite sys.κ tag).length ≤ Nat.card sys.κ := (length_encFinite_lt tag).le
      have ht : 2 * (encFinite sys.κ tag).length + 4 ≤ frameTags * r.query.slack :=
        (Nat.add_le_add_right (Nat.mul_le_mul_left 2 htag) 4).trans
          (Nat.le_mul_of_pos_right frameTags hpos)
      have hframe : (sys.encFrame saved).length + 1 +
          2 * (encRoute K (rowReadAsk increment parent q)).length ≤
          2 * (encRoute K (rowReadRoute increment index call)).length +
            C * r.query.slack := by
        rw [hf]
        dsimp only [C]
        simp only [Nat.add_mul, Nat.mul_assoc]
        omega
      have hpay := Nat.mul_le_mul_left C hd
      rw [Nat.mul_add] at hpay
      refine ⟨he.symm ▸ hvalid, ?_⟩
      change child.rank < parent.rank ∧ (sys.encFrame saved).length + 1 +
          (2 * (encRoute K (rowReadAsk increment parent q)).length + C * child.rank) ≤
          2 * (encRoute K (rowReadRoute increment index call)).length +
            C * parent.rank
      exact ⟨by omega, by omega⟩
    · exact hs.elim

/-- A standalone multiplication operand cannot call the reader with fabricated coordinates. -/
theorem system_rejects_unowned_operand (l N rate : ℕ) (place : Option (Bool × ℕ))
    (state : ℕ × VertexMemory) (a : α) :
    (system P l N rate read hread).leaf (((.inl (.inr place), []), state), a) =
      (.inr zeroDig, state) := by
  cases place <;>
    simp [system, operandLeaf, legalOperand, operand, Parameters.validUnscaledPlace,
      Parameters.legalThresholdInput,
      Parameters.isFloorRead, parameters, activeCall,
      Route.contribution]

private def Context.restrictCoefficient (c : Context m) (limit : ℕ) : Context m :=
  { c with row := c.row.filter fun r => decide (r.task.frame.a ≤ limit) }

private theorem budget_restrictCoefficient {α : Type} {enc : α ↪ List Bool} {V : α → ℕ}
    {context : α → Context m} {limit : α → ℕ}
    (hc : ComputableInSpace context enc encContext V)
    (hl : ComputableInSpace limit enc encNat V) :
    ComputableInSpace (fun x => Context.restrictCoefficient (context x) (limit x))
      enc encContext V := by
  have ho := encContext_row_budget hc
  have hr := budget_optionGetD (emptyRow m) ho
  have ha := encRowFrameData_a_budget (encRowTaskData_frame_budget (encRow_task_budget hr))
  refine (encContext_mk_budget (encContext_modulus_budget hc) (encContext_roof_budget hc)
    (budget_ite (budget_natLe ha hl) ho (budget_const none))).of_enc_eq ?_
  intro x
  cases he : (context x).row with
  | none => simp [Context.restrictCoefficient, he]
  | some r =>
    by_cases h : r.task.frame.a ≤ limit x <;>
      simp [Context.restrictCoefficient, he, Option.filter, h]

private theorem restrictCoefficient_exponent_le (c : Context m) (limit : ℕ) :
    (((Context.restrictCoefficient c limit).row.map fun r => r.task.frame.a).getD 0) ≤ limit := by
  cases hr : c.row with
  | none => simp [Context.restrictCoefficient, hr]
  | some r =>
    by_cases h : r.task.frame.a ≤ limit <;>
      simp [Context.restrictCoefficient, hr, Option.filter, h]

private abbrev OperandInput (α : Type) (m K : ℕ) :=
  (Parameters m K × ℕ × VertexMemory) × α

private def readOperands (N walk ζBits margin rate : ℕ) (limit : α → ℕ)
    (readValue : OperandInput α m K → Dig × ℕ × VertexMemory)
    (x : OperandInput α m K) : Reply K × ℕ × VertexMemory :=
  let ((i, state), a) := x
  match operand i with
  | some (false, t) =>
    let c := Context.restrictCoefficient i.forward.context (limit a)
    (.inr (c.coefficientRead N walk ζBits margin rate i.selected.descriptor t), state)
  | _ =>
    let (d, state') := readValue x
    (.inr d, state')

private theorem readOperands_inSpace (N walk ζBits margin rate : ℕ) (limit : α → ℕ)
    (hlimit : ComputableInSpace limit encA encNat fun a => Nat.log2 (encA a).length)
    (hlimitSize : limit ≼ fun a => Nat.log2 (encA a).length)
    (readValue : OperandInput α m K → Dig × ℕ × VertexMemory)
    (hvalue : ComputableInSpace readValue (encPair (encOperandRegisters m K) encA)
      (encPair encDig encState)
      fun x => (encOperandRegisters m K x.1).length + Nat.log2 (encA x.2).length) :
    ComputableInSpace (readOperands N walk ζBits margin rate limit readValue)
      (encPair (encOperandRegisters m K) encA) (encPair (encReply K) encState)
      fun x => (encOperandRegisters m K x.1).length + Nat.log2 (encA x.2).length := by
  let er := encOperandRegisters m K
  let V (x : OperandInput α m K) := (er x.1).length + Nat.log2 (encA x.2).length
  have hcover : CoversContext er encA V := .refl _
  have ha : (fun x : OperandInput α m K => Nat.log2 (encA x.2).length) ≼ V :=
    .of_le fun _ => Nat.le_add_left _ _
  have regs := budget_registers hcover
  have hbound := budget_ofInput hlimit hcover ha
  have hi := regs.fst'
  have hctx := budget_comp_linear (invocationContext_inSpace m K)
    (encParameters_forward_budget m K hi)
  have hc := budget_restrictCoefficient hctx hbound
  have he : (fun x : OperandInput α m K =>
      (((Context.restrictCoefficient x.1.1.forward.context (limit x.2)).row.map
        fun r => r.task.frame.a).getD 0)) ≼ V :=
    (BigOLe.of_le fun _ => restrictCoefficient_exponent_le ..).trans
      ((hlimitSize.comp Prod.snd).trans ha)
  have ho := budget_comp_linear (operand_inSpace m K) hi
  have hbt := budget_optionGetD (false, 0) ho
  have hn := encCall_descriptor_budget (budget_comp_linear (budget_parameterSelected m K) hi)
  have hd := budget_coefficientRead N walk ζBits margin rate hc hn hbt.snd' he
  have hcoeff := budget_prod (budget_sumInr (encB := encFinite (DescriptorTerminal.Reply K)) hd)
    regs.snd'
  have hval := budget_prod (budget_sumInr (encB := encFinite (DescriptorTerminal.Reply K))
    hvalue.fst') hvalue.snd'
  refine (budget_ite (budget_optionIsSome ho) (budget_ite hbt.fst' hval hcoeff) hval).of_enc_eq ?_
  rintro ⟨⟨i, state⟩, a⟩
  cases eo : operand i with
  | none => simp [readOperands, eo]
  | some bt =>
    obtain ⟨b, t⟩ := bt
    cases b <;> simp [readOperands, eo]

private def exactOrRecursive (F : PairedTimeLayerFamily encA) (N scale : ℕ)
    (readValue : OperandInput α m K → Dig × ℕ × VertexMemory)
    (x : OperandInput α m K) : Dig × ℕ × VertexMemory :=
  let ((i, state), a) := x
  if (operand i).isSome && (DescriptorTerminal.kindAt m i.selected.descriptor).isNone then
    let d := i.row.query.slack
    let D := Desc.ofNat m N d i.selected.descriptor
    let t := ((operand i).getD (false, 0)).2
    (F.exactPortDigit a scale ⟨state.1, D.left % N, D.exponent i.row.task.frame.a d, t⟩, state)
  else readValue x

private theorem exactOrRecursive_inSpace (F : PairedTimeLayerFamily encA) (N scale : ℕ)
    (readValue : OperandInput α m K → Dig × ℕ × VertexMemory)
    (hvalue : ComputableInSpace readValue (encPair (encOperandRegisters m K) encA)
      (encPair encDig encState)
      fun x => (encOperandRegisters m K x.1).length + Nat.log2 (encA x.2).length) :
    ComputableInSpace (exactOrRecursive F N scale readValue)
      (encPair (encOperandRegisters m K) encA) (encPair encDig encState)
      fun x => (encOperandRegisters m K x.1).length + Nat.log2 (encA x.2).length := by
  let V (x : OperandInput α m K) :=
    (encOperandRegisters m K x.1).length + Nat.log2 (encA x.2).length
  have hc : CoversContext (encOperandRegisters m K) encA V := .refl _
  have regs := budget_registers hc
  have hi := regs.fst'
  have hr := budget_comp_linear (budget_parameterRow m K) hi
  have hd := budget_comp_linear KeptVisitInput.slack_space (encRow_query_budget hr)
  have he := encRowFrameData_a_budget (encRowTaskData_frame_budget (encRow_task_budget hr))
  have hn := encCall_descriptor_budget (budget_comp_linear (budget_parameterSelected m K) hi)
  have ho := budget_comp_linear (operand_inSpace m K) hi
  have ht := (budget_optionGetD (false, 0) ho).snd'
  have hk := budget_boolAnd (budget_optionIsSome ho) (budget_boolNot (budget_optionIsSome
    (budget_comp_linear (DescriptorTerminal.kindAt_inSpace m) hn)))
  have hdigit := F.budget_exactDescriptorDigit m N scale hc regs.snd'.fst' hd he hn ht
  refine (budget_ite hk (budget_prod hdigit regs.snd') hvalue).of_enc_eq ?_
  rintro ⟨⟨i, state⟩, a⟩
  cases h : operand i <;> cases hk : DescriptorTerminal.kindAt m i.selected.descriptor <;>
    simp [exactOrRecursive, h, hk]

private def floorOrSupplied (b ηBits : ℕ)
    (readValue : OperandInput α m K → Dig × ℕ × VertexMemory)
    (x : OperandInput α m K) : Dig × ℕ × VertexMemory :=
  let ((i, state), _) := x
  if i.isFloorRead then (retentionFloorDigit b ηBits i.row.query.slack i.signalRead.place, state)
  else readValue x

private theorem floorOrSupplied_inSpace (b ηBits : ℕ)
    (readValue : OperandInput α m K → Dig × ℕ × VertexMemory)
    (hvalue : ComputableInSpace readValue (encPair (encOperandRegisters m K) encA)
      (encPair encDig encState)
      fun x => (encOperandRegisters m K x.1).length + Nat.log2 (encA x.2).length) :
    ComputableInSpace (floorOrSupplied b ηBits readValue)
      (encPair (encOperandRegisters m K) encA) (encPair encDig encState)
      fun x => (encOperandRegisters m K x.1).length + Nat.log2 (encA x.2).length := by
  let V (x : OperandInput α m K) :=
    (encOperandRegisters m K x.1).length + Nat.log2 (encA x.2).length
  have hc : CoversContext (encOperandRegisters m K) encA V := .refl _
  have regs := budget_registers hc
  have hi := regs.fst'
  have hs := budget_comp_linear KeptVisitInput.slack_space
    (encRow_query_budget (budget_comp_linear (budget_parameterRow m K) hi))
  have ht := encRowSignalRead_place_budget (budget_comp_linear (budget_parameterRead m K) hi)
  have hd := budget_retentionFloorDigit b ηBits hs ht
  exact budget_ite (budget_comp_linear (isFloorRead_space m K) hi) (budget_prod hd regs.snd') hvalue

/-- Dispatch arithmetic leaves on the shared stack. Coefficients, stage-zero values and the
dyadic floor have native readers that preserve both registers. The supplied reader handles
recursive descriptor values. The coefficient's exponent cap comes
from the input. -/
noncomputable def systemWithNativeOperands (F : PairedTimeLayerFamily encA)
    (l N rate walk ζBits margin scale b ηBits : ℕ) (limit : α → ℕ)
    (hlimit : ComputableInSpace limit encA encNat fun a => Nat.log2 (encA a).length)
    (hlimitSize : limit ≼ fun a => Nat.log2 (encA a).length)
    (readValue : (Parameters m K × ℕ × VertexMemory) × α → Dig × ℕ × VertexMemory)
    (hvalue : ComputableInSpace readValue (encPair (encOperandRegisters m K) encA)
      (encPair encDig encState)
      fun x => (encOperandRegisters m K x.1).length + Nat.log2 (encA x.2).length) :
    ProcSystem encA (encParameters m K) (encRoute K) (encReply K) encState :=
  let read := exactOrRecursive F N scale (floorOrSupplied b ηBits readValue)
  system P l N rate (readOperands N walk ζBits margin rate limit read)
    (readOperands_inSpace N walk ζBits margin rate limit hlimit hlimitSize read
      (exactOrRecursive_inSpace F N scale _ (floorOrSupplied_inSpace b ηBits readValue hvalue)))

private theorem parameters_of_owned_operand (l N rate : ℕ) {call : Call}
    (bit : Bool) (place : ℕ) (a : α) (parent : Frame P l N rate) (waiting : List (Frame P l N rate))
    (hparent : parent.1 = .inr (.inl call)) :
    let trace := (.inl (.inr (some (bit, place))), parent :: waiting)
    let i := parameters P l N rate (trace, a)
    ∀ {r : Row m}, i.forward.context.row = some r →
      r.acceptsContribution l K N rate
        ⟨r.query.budget, r.query.producingGroup, call.place, .descriptor, call.descriptor⟩ = true →
      place ≤ call.place + 20 →
      operand i = some (bit, place) ∧ i.selected = call ∧ i.row = r ∧
        legalOperand l N rate i = true := by
  intro trace i r hrow hvalid hplace
  have hop : operand i = some (bit, place) := rfl
  have hcall : i.call = some call := by
    change activeCall (.inl (.inr (some (bit, place)))) parent.1 = some call
    rw [hparent]
    rfl
  have hselected : i.selected = call := by simp [Parameters.selected, hcall]
  have hr : i.row = r := by simp [Parameters.row, hrow]
  refine ⟨hop, hselected, hr, ?_⟩
  simpa [legalOperand, hop, hrow, hcall, Parameters.position, hr, hselected, hplace] using hvalid

/-- On a live coefficient request, the shared stack reads the descriptor named by its
immediate caller and restores both registers. -/
theorem systemWithNativeOperands_coefficient (F : PairedTimeLayerFamily encA)
    (l N rate walk ζBits margin scale b ηBits : ℕ) {limit : α → ℕ}
    {hlimit : ComputableInSpace limit encA encNat fun a => Nat.log2 (encA a).length}
    {hlimitSize : limit ≼ fun a => Nat.log2 (encA a).length}
    {readValue : (Parameters m K × ℕ × VertexMemory) × α → Dig × ℕ × VertexMemory}
    {hvalue : ComputableInSpace readValue (encPair (encOperandRegisters m K) encA)
      (encPair encDig encState)
      fun x => (encOperandRegisters m K x.1).length + Nat.log2 (encA x.2).length}
    (call : Call) (place : ℕ) (a : α) (state : ℕ × VertexMemory) :
    let sys := systemWithNativeOperands P F l N rate walk ζBits margin scale b ηBits
      limit hlimit hlimitSize
      readValue hvalue
    ∀ (parent : sys.Frame) (waiting : List sys.Frame),
      parent.1 = .inr (.inl call) →
      let trace := (.inl (.inr (some (false, place))), parent :: waiting)
      let c := (sys.par (trace, a)).forward.context
      ∀ {r : Row m}, c.row = some r →
        r.acceptsContribution l K N rate
          ⟨r.query.budget, r.query.producingGroup, call.place, .descriptor, call.descriptor⟩ = true →
        place ≤ call.place + 20 → r.task.frame.a ≤ limit a →
        sys.leaf ((trace, state), a) =
          (.inr (c.coefficientRead N walk ζBits margin rate call.descriptor place), state) := by
  intro sys parent waiting hparent trace c r hrow hvalid hplace hmax
  let i := parameters P l N rate (trace, a)
  change i.forward.context.row = some r at hrow
  obtain ⟨hop, hselected, _, hv⟩ := parameters_of_owned_operand P l N rate false place a
    parent waiting hparent hrow hvalid hplace
  change operand i = some (false, place) at hop
  change i.selected = call at hselected
  change legalOperand l N rate i = true at hv
  have hrestrict : Context.restrictCoefficient i.forward.context (limit a) =
      i.forward.context := by
    generalize i.forward.context = ctx at hrow ⊢
    obtain ⟨_, _, row⟩ := ctx
    cases hrow
    simp [Context.restrictCoefficient, Option.filter, hmax]
  change (if legalOperand l N rate i || i.legalThresholdInput rate then
    readOperands N walk ζBits margin rate limit
      (exactOrRecursive F N scale (floorOrSupplied b ηBits readValue))
      ((i, state), a) else
    (.inr zeroDig, state)) = _
  simp only [hv, Bool.true_or, ↓reduceIte, readOperands, hop, hrestrict, hselected]
  rfl

/-- A stage-zero value request reads the numbered descriptor's outgoing port and bin at
the current source, and preserves both shared registers. -/
theorem systemWithNativeOperands_exact (F : PairedTimeLayerFamily encA)
    (l N rate walk ζBits margin scale b ηBits : ℕ) {limit : α → ℕ}
    {hlimit : ComputableInSpace limit encA encNat fun a => Nat.log2 (encA a).length}
    {hlimitSize : limit ≼ fun a => Nat.log2 (encA a).length}
    {readValue : (Parameters m K × ℕ × VertexMemory) × α → Dig × ℕ × VertexMemory}
    {hvalue : ComputableInSpace readValue (encPair (encOperandRegisters m K) encA)
      (encPair encDig encState)
      fun x => (encOperandRegisters m K x.1).length + Nat.log2 (encA x.2).length}
    (call : Call) (place : ℕ) (a : α) (state : ℕ × VertexMemory) :
    let sys := systemWithNativeOperands P F l N rate walk ζBits margin scale b ηBits
      limit hlimit hlimitSize
      readValue hvalue
    ∀ (parent : sys.Frame) (waiting : List sys.Frame),
      parent.1 = .inr (.inl call) →
      let trace := (.inl (.inr (some (true, place))), parent :: waiting)
      let c := (sys.par (trace, a)).forward.context
      ∀ {r : Row m}, c.row = some r →
        r.acceptsContribution l K N rate
          ⟨r.query.budget, r.query.producingGroup, call.place, .descriptor, call.descriptor⟩ = true →
        place ≤ call.place + 20 →
        let D := Desc.ofNat m N r.query.slack call.descriptor
        D.kind = .exact →
        sys.leaf ((trace, state), a) =
          (.inr (F.exactPortDigit a scale
            ⟨state.1, D.left % N, D.exponent r.task.frame.a r.query.slack, place⟩), state) := by
  intro sys parent waiting hparent trace c r hrow hvalid hplace D hkind
  let i := parameters P l N rate (trace, a)
  change i.forward.context.row = some r at hrow
  obtain ⟨hop, hselected, hr, hv⟩ := parameters_of_owned_operand P l N rate true place a
    parent waiting hparent hrow hvalid hplace
  change operand i = some (true, place) at hop
  change i.selected = call at hselected
  change i.row = r at hr
  change legalOperand l N rate i = true at hv
  have hk := (DescriptorTerminal.kindAt_eq_none_iff m N r.query.slack call.descriptor).2 hkind
  change (if legalOperand l N rate i || i.legalThresholdInput rate then
    readOperands N walk ζBits margin rate limit
      (exactOrRecursive F N scale (floorOrSupplied b ηBits readValue))
      ((i, state), a) else (.inr zeroDig, state)) = _
  simp [hv, readOperands, hop, exactOrRecursive, hselected, hk, hr, D]

/-- The native floor leaf reports the normalized dyadic floor digit of the replayed group
and restores both shared registers. -/
theorem systemWithNativeOperands_floor (F : PairedTimeLayerFamily encA)
    (l N rate walk ζBits margin scale b ηBits : ℕ) {limit : α → ℕ}
    {hlimit : ComputableInSpace limit encA encNat fun a => Nat.log2 (encA a).length}
    {hlimitSize : limit ≼ fun a => Nat.log2 (encA a).length}
    {readValue : (Parameters m K × ℕ × VertexMemory) × α → Dig × ℕ × VertexMemory}
    {hvalue : ComputableInSpace readValue (encPair (encOperandRegisters m K) encA)
      (encPair encDig encState)
      fun x => (encOperandRegisters m K x.1).length + Nat.log2 (encA x.2).length}
    (call : RowSignalRead) (a : α) (state : ℕ × VertexMemory) :
    let sys := systemWithNativeOperands P F l N rate walk ζBits margin scale b ηBits
      limit hlimit hlimitSize readValue hvalue
    ∀ waiting : List sys.Frame,
      let q : Route K := .inr (.inr (.inl (.thresholdInput true), call))
      let i := sys.par ((q, waiting), a)
      ∀ {r : Row m}, i.forward.context.row = some r →
      call.place ≤ rate * r.slack →
      sys.leaf ((((q, waiting), state), a)) =
        (.inr (retentionFloorDigit b ηBits r.slack call.place), state) := by
  intro sys waiting q i r hrow hplace
  have hr : i.row = r := by simp [Parameters.row, hrow]
  have hc : i.signalRead = call := rfl
  have ho : operand i = none := rfl
  have hfloor : i.isFloorRead = true := rfl
  have hp : call.place ≤ (rate + 3) * r.query.slack + 11 := by
    change call.place ≤ rate * r.query.slack at hplace
    rw [Nat.add_mul]
    omega
  have hg : i.legalThresholdInput rate = true := by
    simp [Parameters.legalThresholdInput, Parameters.validUnscaledPlace, hfloor, hrow, hr, hc, hp]
  change operandLeaf l N rate a
    (readOperands N walk ζBits margin rate limit
      (exactOrRecursive F N scale (floorOrSupplied b ηBits readValue))) i state = _
  simp [operandLeaf, hg, readOperands, ho, exactOrRecursive, floorOrSupplied, hfloor, hr, hc,
    Row.slack, KeptVisitInput.slack]

end System

section ForwardCharge

variable {α : Type} {encA : α ↪ List Bool} (F : PairedTimeLayerFamily encA)
  (m l K N b ηBits rounds : ℕ) (p : EstimatorParams) (widths : α → VertexWidths)
  (hw : ComputableInSpace widths encA encVertexWidths fun a => Nat.log2 (encA a).length)
  (hwidth : (fun a => (widths a).size) ≼ fun a => Nat.log2 (encA a).length)
  (init : α → Context m)
  (hinit : ComputableInSpace init encA encContext fun a => Nat.log2 (encA a).length)
  (depth : ℕ) (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
  (henv : ∀ a, (init a).ValidEnvironment) (hgroup : ∀ a, (init a).ValidGroup)
  (hkind : ∀ a, ∀ r ∈ (init a).row, r.task.kind.depth rounds ≤ depth)
  (read : (Invocation m K × ℕ × VertexMemory) × α → Reply K × ℕ × VertexMemory)
  (hread : ComputableInSpace read (encPair (encReadRegisters m K) encA)
    (encPair (encReply K) encState)
    fun x => (encReadRegisters m K x.1).length + Nat.log2 (encA x.2).length)
  {readOperand : (Parameters m K × ℕ × VertexMemory) × α → Reply K × ℕ × VertexMemory}
  {hoperand : ComputableInSpace readOperand (encPair (encOperandRegisters m K) encA)
    (encPair (encReply K) encState)
    fun x => (encOperandRegisters m K x.1).length + Nat.log2 (encA x.2).length}

local notation "P" =>
  ForwardTerminal.system m l K N b ηBits rounds p encA F widths hw hwidth init hinit depth
    hN hdepth henv hgroup hkind read hread

private theorem retentionExpressionRoute_tier (cutoff : Bool) (place : ℕ) :
    forwardTier Kind.retain.tier <
      routeTier m (retentionExpressionRoute (K := K) cutoff place) := by
  cases cutoff <;>
    simp only [retentionExpressionRoute, retentionProgram, Bool.false_eq_true,
      ite_false, ite_true, routeTier, RowExprProgram.root, expressionTier, expressionBand,
      forwardTier, forwardBand, Kind.tier, bandTier, Fin.lt_def] <;> omega

/-- Forward calls on the shared stack preserve their replay transition. Each call
releases enough rank to pay for the saved frame, delimiter and tagged child request. -/
theorem system_forward_transition (rate : ℕ) :
    let sys := system (P) l N rate readOperand hoperand
    ∃ C : ℕ, ∀ {q : Request K} {waiting : List sys.Frame} {a : α} {k : (P).κ}
      {z : (sys.proc (forwardKind (P) (hread := hoperand) l N rate k)).Z} {req : Route K},
      let tag := forwardKind (P) (hread := hoperand) l N rate k
      let parent := sys.par ((.inl (.inl q), waiting), a)
      let saved : sys.Frame := (.inl (.inl q), some ⟨tag, z⟩)
      let child := sys.par ((req, saved :: waiting), a)
      parent.forward.base.ValidGroup →
      (P).kind q = some k → (sys.proc tag).Saves parent z req →
      child.forward.base.ValidGroup ∧ child.rank < parent.rank ∧
        (sys.encFrame saved).length + 1 + (2 * (encRoute K req).length + C * child.rank) ≤
          2 * (encRoute K (.inl (.inl q))).length + C * parent.rank := by
  let base := (P)
  let sys := system base l N rate readOperand hoperand
  obtain ⟨C₀, hC₀⟩ := system_frame_charge F m l K N b ηBits rounds p widths hw hwidth init hinit
    depth hN hdepth henv hgroup hkind read hread
  let routeTags := 2 * Nat.card RowReadKind + 2 * Nat.card (Fin 2) + 6
  let overhead := 2 * Nat.card sys.κ + 2 * routeTags
  refine ⟨C₀ + overhead, fun {q waiting a k z req} hvalid hk hsave => ?_⟩
  let parent := sys.par ((.inl (.inl q), waiting), a)
  let tag := forwardKind base (hread := hoperand) l N rate k
  let saved : sys.Frame := (.inl (.inl q), some ⟨tag, z⟩)
  change ∃ r, (base.proc k).Saves parent.forward z r ∧ req = forwardRoute r at hsave
  obtain ⟨r, hs, rfl⟩ := hsave
  let child := sys.par ((forwardRoute r, saved :: waiting), a)
  have hreplay (active : Request K)
      (he : (forwardRoute r).replay.getD (.row .enter) = active) :
      child.forward = parent.forward.step p rounds N active := by
    change Invocation.reconstruct p rounds init
      (((forwardRoute r).replay.getD (.row .enter),
        (q, none) :: waiting.filterMap (projectFrame base l N rate)), a) = _
    rw [he]
    exact Invocation.reconstruct_cons p rounds init a active (q, none) _
  change Kind at k
  have hctl : (controller m l K N b ηBits k).Saves parent.forward.context z r := hs
  obtain ⟨query, hq⟩ := controller_saves_query hctl
  obtain ⟨row, hr, hclock, hgroup'⟩ := parent.forward.query_base hq
  have hg : query.producingGroup < groups query.budget := by
    simpa only [hclock, hgroup'] using hvalid row (Option.mem_def.mpr hr)
  have hcalls := controller_calls hq hctl
  have hchild : child.forward.base.ValidGroup ∧ query.slack + child.rank ≤ parent.rank := by
    rcases forwardRoute_cases r with h | ⟨operand, place, _, rfl, h⟩
    · have hstep := hreplay r (by rw [h]; rfl)
      refine ⟨?_, ?_⟩
      · rw [hstep]
        exact parent.forward.base.validGroup_step p rounds N r hvalid
      · unfold Parameters.rank
        change query.slack + child.forward.base.rankAt (routeTier m (forwardRoute r)) ≤
          parent.forward.base.rankAt (forwardTier (q.tier m))
        rw [hstep, h]
        exact Invocation.slack_add_rankAt_step_le p rounds N forwardTier_strictMono
          hvalid hq hk hcalls
    · have hk' : k = .retain := by cases k <;> simp [Kind.calls] at hcalls ⊢
      subst k
      have hstep := hreplay (.row .enter) (by rw [h]; rfl)
      have he : child.forward.base = parent.forward.base := by rw [hstep]; rfl
      have htier : routeTier m parent.current < routeTier m child.current := by
        change forwardTier (q.tier m) < routeTier m (forwardRoute (.retention (.inr
          (some (operand, place)))))
        rw [h]
        have hqt : q.tier m = Kind.retain.tier := by
          change ForwardTerminal.kind m q = some .retain at hk
          simp [Request.tier, hk]
        rw [hqt]
        exact retentionExpressionRoute_tier (K := K) m _ _
      exact ⟨he.symm ▸ hvalid, Parameters.sameGroup_drop hr (hvalid row (Option.mem_def.mpr hr))
        hclock hgroup' he htier⟩
  have hcost₀ := hC₀ hq hg hs
  let _ := base.finite
  let _ := sys.finite
  have hf₀ := base.length_encFrame_some q k z
  change (base.encFrame (q, some ⟨k, z⟩)).length + 1 + 2 * (encRequest K r).length ≤
    2 * (encRequest K q).length + C₀ * query.slack at hcost₀
  rw [hf₀] at hcost₀
  have htag : (encFinite sys.κ tag).length ≤ Nat.card sys.κ := (length_encFinite_lt tag).le
  have hconst := Nat.le_mul_of_pos_right overhead query.slack_pos
  have hf : (sys.encFrame saved).length =
      2 * (encRoute K (.inl (.inl q))).length + 2 * (encFinite sys.κ tag).length +
        ((base.proc k).enc z).length + 3 :=
    sys.length_encFrame_some (.inl (.inl q)) tag z
  have hrLength := forwardRoute_length r
  have hlocal : (sys.encFrame saved).length + 1 + 2 * (encRoute K (forwardRoute r)).length ≤
      2 * (encRoute K (.inl (.inl q))).length + (C₀ * query.slack + overhead) := by
    rw [hf]
    dsimp only [overhead]
    change (encRoute K (forwardRoute r)).length ≤ (encRequest K r).length + routeTags at hrLength
    omega
  have hframe := hlocal.trans (Nat.add_le_add_left (Nat.add_le_add_left hconst _) _)
  rw [← Nat.add_mul] at hframe
  have hpay := Nat.mul_le_mul_left (C₀ + overhead) hchild.2
  rw [Nat.mul_add] at hpay
  change child.forward.base.ValidGroup ∧ child.rank < parent.rank ∧
    (sys.encFrame saved).length + 1 +
      (2 * (encRoute K (forwardRoute r)).length + (C₀ + overhead) * child.rank) ≤
      2 * (encRoute K (.inl (.inl q))).length + (C₀ + overhead) * parent.rank
  have hpos := query.slack_pos
  exact ⟨hchild.1, by omega, by omega⟩

/-- A saved retention digit request keeps the selected candidate, and both expression
roots fit the calibrated digit budget. -/
theorem system_retention_expression_replay (rate : ℕ) (q : Request K) (a : α)
    (waiting : List (system (P) l N rate readOperand hoperand).Frame)
    (hkind : ForwardTerminal.kind m q = some Kind.retain) (operand place : ℕ)
    (hrate : retentionExpressionRate m l N b ηBits ≤ rate) :
    let sys := system (P) l N rate readOperand hoperand
    ∀ saved : sys.Frame, saved.1 = .inl (.inl q) →
      let parent := sys.par ((.inl (.inl q), waiting), a)
      ∀ {z : (controller m l K N b ηBits Kind.retain).Z},
      (controller m l K N b ηBits Kind.retain).Saves parent.forward.context z
        (.retention (.inr (some (operand, place)))) →
      let program := retentionProgram (operand == 1)
      let child := sys.par ((retentionExpressionRoute (operand == 1) place, saved :: waiting), a)
      ∃ r : Row m, parent.forward.context.row = some r ∧ child.forward.context.row = some r ∧
        r.query.validCandidate m l K N = true ∧
        place + program.root.2.val.depth * gapBound program.expr +
          (descriptorSumWidth m l N r.slack + 8 + program.reserve) ≤ rate * r.slack := by
  intro sys saved hframe parent z hs program child
  rcases saved with ⟨caller, savedState⟩
  change caller = .inl (.inl q) at hframe
  subst caller
  obtain ⟨query, req, _, hquery, hvalid, hreq, hsave, _⟩ := retention_saves hs
  have he : req = .inr (some (operand, place)) := Request.retention.inj hreq.symm
  subst req
  have ht : place ≤ retentionPlace (b + 2) 6 ηBits query.slack := by
    rcases ((descriptorRetentionProc_saves b ηBits).choose_spec hsave).1 with h | h |
      ⟨_, j, hj, _, hbound⟩
    · cases h
    · cases h
    · have hplace : place = j := congrArg Prod.snd (Option.some.inj (Sum.inr.inj hj))
      simpa only [hplace] using hbound
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp
    (show parent.forward.context.row.map Row.query = some query from hquery)
  refine ⟨r, hr, ?_, hvalid, ?_⟩
  · have hc : parent.forward.context = parent.forward.base :=
      Invocation.context_eq_of_retain hkind
    rw [hc] at hr
    change (Invocation.reconstruct p rounds init
      (((.row .enter : Request K), (q, none) :: waiting.filterMap
        (projectFrame (P) l N rate)), a)).context.row = some r
    rw [Invocation.reconstruct_cons]
    exact hr
  · exact retentionExpressionRate_admits m l N b ηBits rate (operand == 1) r.query.slack_pos
      ht hrate

/-- The retention controller selected on a shared forward stack. -/
def systemRetainKind (rate : ℕ) : (system (P) l N rate readOperand hoperand).κ := by
  change Kind ⊕ ArithmeticKind
  exact .inl .retain

private theorem Context.row_rawInputStep (index : ℕ) {base : Context m} {r : Row m}
    (hrow : base.row = some r) :
    (base.step p rounds N (rawInputStep (K := K) index)).row =
      some {r with query := {r.query with ordinal := index}} := by
  simp [Context.step, Request.onReplay, Context.replay, Context.replayKept, rawInputStep,
    Row.kept, earlierList, hrow, keptMotionContext_raw]

/-- An ordinal-group root enters the existing shared retention controller at the
requested raw candidate. Selecting a candidate does not change the replayed group
or the inherited task and environment. -/
theorem system_ordinalRetention_replay (rate : ℕ) (a : α)
    (req : TerminalFrame.OrdinalRequest) {owner : Context m} {row : Row m}
    (hinitRoot : init a = req.groupContext owner) (hrow : owner.row = some row)
    (hlag : req.lag ≤ row.query.producingGroup) (candidate : ℕ) :
    let sys := system (P) l N rate readOperand hoperand
    let route : Route K := keepProbe (some candidate)
    sys.kind route = some (systemRetainKind F m l K N b ηBits rounds p widths hw hwidth
      init hinit depth hN hdepth henv hgroup hkind read hread (hoperand := hoperand) rate) ∧
      (sys.par ((route, []), a)).forward.context.row =
        some { row with query := { req.replay row.query with ordinal := candidate } } := by
  intro sys route
  refine ⟨rfl, ?_⟩
  let q : Request K := .kept (.inl (some candidate))
  let stack : Stack m l K N b ηBits := (q, [])
  change (Invocation.reconstruct p rounds init (stack, a)).context.row = _
  rw [Invocation.context_eq_of_retain (show ForwardTerminal.kind m q = some .retain from rfl)]
  change ((init a).step p rounds N q).row = _
  rw [hinitRoot]
  exact Context.row_rawInputStep m (K := K) (N := N) (rounds := rounds) (p := p) candidate
    (TerminalFrame.OrdinalRequest.groupContext_row hrow hlag)

open Classical in
/-- The shared-stack retention controller asks for the two arithmetic expressions only after
a successful representative test. The supplied replies determine the retained bit. -/
private theorem retention_runsTo (rate : ℕ) (q : Request K) (a : α)
    (hrequest : ForwardTerminal.kind m q = some Kind.retain)
    (waiting : List (system (P) l N rate readOperand hoperand).Frame)
    (state : ℕ × VertexMemory)
    (oracle : Route K → (ℕ × VertexMemory) → Reply K × ℕ × VertexMemory)
    (representative : Bool) (size cutoff : ℕ → Dig) {query : KeptVisitInput}
    (hrow : ((system (P) l N rate readOperand hoperand).par
      ((.inl (.inl q), waiting), a)).forward.context.query = some query)
    (hcandidate : query.validCandidate m l K N = true)
    (hrep : oracle (.inl (.inl (.retention (.inl ())))) state =
      (.inl (.inr (.inr representative)), state))
    (hsize : representative → ∀ j ≤ retentionPlace (b + 2) 6 ηBits query.slack,
      oracle (retentionExpressionRoute false j) state = (.inr (size j), state))
    (hcutoff : representative → ∀ j ≤ retentionPlace (b + 2) 6 ηBits query.slack,
      oracle (retentionExpressionRoute true j) state = (.inr (cutoff j), state))
    (hidle : (oracle (.inl (.inl (.retention (.inr none)))) state).2 = state) :
    let sys := system (P) l N rate readOperand hoperand
    let i := sys.par ((.inl (.inl q), waiting), a)
    let tag := systemRetainKind F m l K N b ηBits rounds p widths hw hwidth init hinit depth
      hN hdepth henv hgroup hkind read hread (hoperand := hoperand) rate
    let proc := sys.proc tag
    let t := retentionPlace (b + 2) 6 ηBits query.slack
    sys.kind (.inl (.inl q)) = some tag ∧
      proc.RunsTo i oracle (proc.start i, none) state
        (.inl (.inr (.inr (retentionDecision t representative size cutoff))), state) := by
  let base := (P)
  let sys := system base l N rate readOperand hoperand
  let i := sys.par ((.inl (.inl q), waiting), a)
  let model (req : Request K) (s : ℕ × VertexMemory) := oracle (forwardRoute req) s
  change i.forward.context.query = some query at hrow
  have hrun := retention_runs (b := b) (ηBits := ηBits) hrow hcandidate model state
    representative size cutoff hrep
    (fun hr j hj => hsize hr j hj) (fun hr j hj => hcutoff hr j hj) hidle
  refine ⟨?_, system_forward_runsTo base (hread := hoperand) l N rate .retain
    (RawProc.RunsTo.comap (invocationContext_inSpace m K) hrun)⟩
  change (ForwardTerminal.kind m q).map Sum.inl = some (Sum.inl Kind.retain)
  rw [hrequest]
  rfl

/-- A clamped read replays one preceding-group step at the selected ordinal.
The signal request retains the default tag when there is no ordinal. Inside the schedule,
replaying one preceding step doubles the slack. -/
theorem system_clamped_replay (rate : ℕ) (source : RowReadKind)
    (sourceCall call : RowSignalRead) (ordinal : Option ℕ) (a : α) :
    let sys := system (P) l N rate readOperand hoperand
    ∀ (waiting : List sys.Frame) (saved : sys.Frame),
      saved.1 = .inr (.inr (.inl source, sourceCall)) →
      let parent := sys.par ((saved.1, waiting), a)
      let child := sys.par ((.inr (.inr (.inr (.inl ordinal), call)), saved :: waiting), a)
      ∀ {r : Row m}, parent.forward.context.row = some r → 0 < r.query.producingGroup →
        r.query.producingGroup < groups r.query.budget →
        let target := {r with query := keptMotionContext r.query (.inr (.inl (ordinal.getD 0)))}
        child.clampedEntry = some ⟨ordinal, call⟩ ∧ child.forward.context.row = some target ∧
          target.slack = 2 * r.slack := by
  intro sys waiting saved hs parent child r hr hp hg
  rcases saved with ⟨q, z⟩
  change q = .inr (.inr (.inl source, sourceCall)) at hs
  subst q
  refine ⟨rfl, ?_, ?_⟩
  · change (parent.forward.base.step p rounds N (previousStep (K := K) ordinal)).row = _
    exact Context.row_previousStep p rounds N K _ hr hp ordinal
  · change dyadicSlack
      (groups (keptMotionContext r.query (.inr (.inl (ordinal.getD 0)))).budget)
      (keptMotionContext r.query (.inr (.inl (ordinal.getD 0)))).producingGroup = 2 * r.slack
    rw [keptMotionContext_budget, keptMotionContext_producingGroup]
    have hpred : r.query.producingGroup - 1 + 1 = r.query.producingGroup := by omega
    simpa only [hpred, Row.slack] using
      (dyadicSlack_succ (m := groups r.query.budget) (i := r.query.producingGroup - 1)
        (by rwa [hpred]))

/-- The old-default call enters the preceding group with the default tag and the shifted
digit place using at most half of its clamp budget. -/
theorem system_oldDefault_target (rate : ℕ) (call : RowSignalRead) (a : α) :
    let sys := system (P) l N rate readOperand hoperand
    ∀ (waiting : List sys.Frame) (saved : sys.Frame),
      saved.1 = .inr (.inr (.inl (.thresholdInput false), call)) →
      let parent := sys.par ((saved.1, waiting), a)
      let entryRead : RowSignalRead := ⟨0, call.place - 1⟩
      let child := sys.par ((.inr (.inr (.inr (.inl none), entryRead)), saved :: waiting), a)
      ∀ {r : Row m}, parent.forward.context.row = some r →
      0 < r.query.producingGroup → r.query.producingGroup < groups r.query.budget →
      call.place ≤ rate * r.slack →
      let target := {r with query := keptMotionContext r.query (.inr (.inl 0))}
      child.clampedEntry = some ⟨none, entryRead⟩ ∧
        child.forward.context.row = some target ∧
        2 * entryRead.place ≤ rate * target.slack := by
  intro sys waiting saved hs parent entryRead child r hrow hpos hg hplace target
  obtain ⟨hentry, htarget, hslack⟩ := system_clamped_replay F m l K N b ηBits rounds p
    widths hw hwidth init hinit depth hN hdepth henv hgroup hkind read hread
    (hoperand := hoperand) rate (.thresholdInput false) call entryRead none a waiting saved hs
    hrow hpos hg
  refine ⟨hentry, htarget, ?_⟩
  change 2 * (call.place - 1) ≤ rate * target.slack
  rw [show target.slack = 2 * r.slack from hslack, Nat.mul_left_comm rate]
  exact Nat.mul_le_mul_left 2 ((Nat.sub_le ..).trans hplace)

private theorem Parameters.precedingGroup_drop (p : EstimatorParams) (rounds N : ℕ)
    {parent child : Parameters m K} {r : Row m} (hb : parent.forward.base.row = some r)
    (hvalid : parent.forward.base.ValidGroup) (hpos : 0 < r.query.producingGroup)
    (ordinal : Option ℕ)
    (he : child.forward.base =
      parent.forward.base.step p rounds N (previousStep (K := K) ordinal)) :
    child.forward.base.ValidGroup ∧ r.slack + child.rank ≤ parent.rank := by
  have hg := hvalid r (Option.mem_def.mpr hb)
  have hnext : child.forward.base.ValidGroup := he ▸
    parent.forward.base.validGroup_step p rounds N (previousStep (K := K) ordinal) hvalid
  let target : Row m :=
    { r with query := keptMotionContext r.query (.inr (.inl (ordinal.getD 0))) }
  have htarget : child.forward.base.row = some target := by
    rw [he]
    exact Context.row_previousStep p rounds N K _ hb hpos ordinal
  have ht := hnext target (Option.mem_def.mpr htarget)
  let parentLevel : RowCallLevel 2048 := ⟨r.query.budget, ⟨r.query.producingGroup, hg⟩,
    routeTier m parent.current⟩
  let childLevel : RowCallLevel 2048 :=
    ⟨target.query.budget, ⟨target.query.producingGroup, ht⟩, routeTier m child.current⟩
  have hp : parent.rank = parentLevel.rank := by
    simp [Parameters.rank, Context.rankAt, hb, hg, parentLevel]
  have hc : child.rank = childLevel.rank := by
    simp [Parameters.rank, Context.rankAt, htarget, ht, childLevel]
  have hgroup : childLevel.group.val + 1 = parentLevel.group.val := by
    change (keptMotionContext r.query (.inr (.inl (ordinal.getD 0)))).producingGroup + 1 =
      r.query.producingGroup
    rw [keptMotionContext_producingGroup]
    change r.query.producingGroup - 1 + 1 = r.query.producingGroup
    omega
  have hclock : childLevel.budget = parentLevel.budget :=
    keptMotionContext_budget _ _
  have hd := RowCallLevel.slack_add_rank_le (caller := parentLevel) (callee := childLevel)
    (.inl ⟨hclock, .inr hgroup⟩)
  refine ⟨hnext, ?_⟩
  simpa only [← hp, ← hc, parentLevel, RowCallLevel.slack, Row.slack] using hd

private theorem system_previous_transition (rate : ℕ) :
    let sys := system (P) l N rate readOperand hoperand
    let tag := previousKind (P) (hread := hoperand) l N rate
    ∃ C : ℕ, ∀ {call : RowSignalRead} {waiting : List sys.Frame} {a : α}
      {z : (sys.proc tag).Z} {req : Route K},
      let q : Route K := .inr (.inr (.inl .previousEntry, call))
      let parent := sys.par ((q, waiting), a)
      let saved : sys.Frame := (q, some ⟨tag, z⟩)
      let child := sys.par ((req, saved :: waiting), a)
      parent.forward.base.ValidGroup →
      (sys.proc tag).Saves parent z req →
      child.forward.base.ValidGroup ∧ child.rank < parent.rank ∧
        (sys.encFrame saved).length + 1 + (2 * (encRoute K req).length + C * child.rank) ≤
          2 * (encRoute K q).length + C * parent.rank := by
  let base := (P)
  let sys := system base l N rate readOperand hoperand
  let tag := previousKind base (hread := hoperand) l N rate
  let _ := sys.finite
  obtain ⟨D, hD⟩ := previousController_saves m l K N rate
  let tags := 2 * Nat.card sys.κ + 3
  let C := D + tags
  refine ⟨C, fun {call waiting a z req} hvalid hsave => ?_⟩
  let q : Route K := .inr (.inr (.inl .previousEntry, call))
  let parent := sys.par ((q, waiting), a)
  let saved : sys.Frame := (q, some ⟨tag, z⟩)
  let child := sys.par ((req, saved :: waiting), a)
  have hsave' : (previousController m l K N rate).Saves parent z req := hsave
  obtain ⟨r, hr, hpos, hlocal, hroute⟩ := hD hsave'
  have hb : parent.forward.base.row = some r := hr
  have hg := hvalid r (Option.mem_def.mpr hb)
  have hchild : child.forward.base.ValidGroup ∧ r.slack + child.rank ≤ parent.rank := by
    have same (he : child.forward.base = parent.forward.base)
        (ht : routeTier m parent.current < routeTier m child.current) :
        child.forward.base.ValidGroup ∧ r.slack + child.rank ≤ parent.rank :=
      ⟨he.symm ▸ hvalid, Parameters.sameGroup_drop hb hg rfl rfl he ht⟩
    rcases hroute with h | ⟨j, _, h⟩ | ⟨ordinal, h, _⟩
    · subst req
      exact same rfl (show bandTier 26 < bandTier 56 from by decide)
    · subst req
      exact same rfl (show bandTier 26 < bandTier 32 from by decide)
    · subst req
      exact Parameters.precedingGroup_drop (m := m) (K := K) p rounds N hb hvalid hpos ordinal rfl
  have htag : (encFinite sys.κ tag).length ≤ Nat.card sys.κ := (length_encFinite_lt tag).le
  have ht : 2 * (encFinite sys.κ tag).length + 3 ≤ tags * r.slack :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 htag) 3).trans
      (Nat.le_mul_of_pos_right tags r.query.slack_pos)
  have hf : (sys.encFrame saved).length =
      2 * (encRoute K q).length + 2 * (encFinite sys.κ tag).length +
        ((previousController m l K N rate).enc z).length + 3 :=
    sys.length_encFrame_some q tag z
  have hframe : (sys.encFrame saved).length + 1 + 2 * (encRoute K req).length ≤
      2 * (encRoute K q).length + C * r.slack := by
    rw [hf]
    dsimp only [C]
    rw [Nat.add_mul]
    omega
  have hpay := Nat.mul_le_mul_left C hchild.2
  rw [Nat.mul_add] at hpay
  change child.forward.base.ValidGroup ∧ child.rank < parent.rank ∧
    (sys.encFrame saved).length + 1 + (2 * (encRoute K req).length + C * child.rank) ≤
      2 * (encRoute K q).length + C * parent.rank
  have hpos' : 0 < r.slack := r.query.slack_pos
  exact ⟨hchild.1, by omega, by omega⟩

private theorem clampController_saves (m K rate : ℕ) :
    ∃ C : ℕ, ∀ {i : Parameters m K} {z : (clampController m K rate).Z} {req : Route K},
      (clampController m K rate).Saves i z req →
      ∃ r : Row m, i.forward.context.row = some r ∧
        ((clampController m K rate).enc z).length + 2 * (encRoute K req).length + 1 ≤
          C * r.slack ∧
        (req = .inl (.inr none) ∨ ∃ j ≤ i.signalRead.place + i.clampShift + 4,
          req = unscaledRoute i.defaultSelection i.signalRead.signal j) := by
  obtain ⟨A, hA⟩ := shiftClipProc_frame
  obtain ⟨B, hB⟩ := shiftClipProc_frame_none
  let tags := 4 * (Nat.card RowReadKind + Nat.card (Fin 2)) + 35
  let R := rate + 3
  let C := 2 * R + max A B + tags
  refine ⟨C, fun {i z req} hs => ?_⟩
  let t := i.signalRead.place
  let v := i.clampShift
  change ∃ q, (if i.clampEnabled rate then shiftClipProc.Saves (t, v) z q else False) ∧
    req = clampAsk i q at hs
  obtain ⟨q, hs, rfl⟩ := hs
  split at hs
  · rename_i hguard
    have hg : (i.legalClamped rate && (!i.defaultSelection || decide (i.signalRead.signal = 0))) =
        true := hguard
    obtain ⟨⟨⟨_, hrow⟩, hplace⟩, _⟩ := by
      simpa only [Parameters.legalClamped, Bool.and_eq_true] using hg
    cases hr : i.forward.context.row with
    | none => simp [hr] at hrow
    | some r =>
      have hrow' : i.row = r := by simp [Parameters.row, hr]
      have ht : t ≤ rate * r.slack := by
        simpa [t, hrow', Row.slack, KeptVisitInput.slack] using of_decide_eq_true hplace
      have hv : v ≤ 3 * r.slack + 7 := by
        simp only [v, Parameters.clampShift, hrow', Row.slack, KeptVisitInput.slack]
        split <;> omega
      have hmax : t + v + 4 ≤ R * r.slack + 11 := by
        dsimp only [R]
        rw [Nat.add_mul]
        omega
      have hslack : 0 < r.slack := r.query.slack_pos
      have htag : 4 * (Nat.card RowReadKind + Nat.card (Fin 2)) + 35 ≤ tags * r.slack :=
        Nat.le_mul_of_pos_right tags hslack
      have hscale : C * r.slack = 2 * (R * r.slack) +
          max A B * r.slack + tags * r.slack := by
        simp only [C, Nat.add_mul, Nat.mul_assoc]
      have hconst := Nat.le_mul_of_pos_right (max A B) hslack
      refine ⟨r, rfl, ?_, ?_⟩
      · change (shiftClipProc.enc z).length + 2 * (encRoute K (clampAsk i q)).length + 1 ≤ _
        cases q with
        | none =>
          have hz := hB hs
          have hB' := Nat.le_max_right A B
          change (shiftClipProc.enc z).length + 2 * 2 + 1 ≤ _
          rw [hscale]
          omega
        | some j =>
          obtain ⟨hj, hz⟩ := hA hs
          have hA' := Nat.le_max_left A B
          have hl := length_encNat_le_self j
          have hread :
              (encRoute K (clampAsk i (some j))).length =
                2 * (encFinite RowReadKind (clampOperandKind i.defaultSelection)).length +
                  2 * (encFinite (Fin 2) i.signalRead.signal).length +
                  (encNat j).length + 6 := by
            change (encRowReadCall (.inl (clampOperandKind i.defaultSelection),
              ⟨i.signalRead.signal, j⟩)).length + 1 + 1 = _
            dsimp only [encRowReadCall]
            rw [length_encPair, encRowSignalRead_apply, length_encPair]
            simp only [encRowReadTarget, encSum_inl, List.length_cons]
            omega
          have hd : (encFinite RowReadKind (clampOperandKind i.defaultSelection)).length ≤
              Nat.card RowReadKind := (length_encFinite_lt _).le
          have hν : (encFinite (Fin 2) i.signalRead.signal).length ≤ Nat.card (Fin 2) :=
            (length_encFinite_lt _).le
          rw [hread, hscale]
          omega
      · cases q with
        | none => exact .inl rfl
        | some j => exact .inr ⟨j, (hA hs).1, rfl⟩
  · exact hs.elim

/-- An emitted update read fits its entry or quarter-default expression when the clamp
caller reserves the update overhead. -/
theorem system_clamped_update_bound (l N rate readRate : ℕ) (ordinal : Option ℕ)
    (call : RowSignalRead)
    (a : α) (waiting : List (system (P) l N rate readOperand hoperand).Frame) (digit : ℕ)
    (hrate : readRate + clampedUpdateOverhead m l N ≤ rate) :
    let sys := system (P) l N rate readOperand hoperand
    let i := sys.par ((.inr (.inr (.inr (.inl ordinal), call)), waiting), a)
    let proc := sys.proc (clampKind (P) (hread := hoperand) l N rate)
    ∀ {r : Row m} {z : proc.Z}, i.forward.context.row = some r →
      call.place ≤ readRate * r.slack →
      proc.Saves i z (unscaledRoute ordinal.isNone call.signal digit) →
      let program :=
        if ordinal.isNone then RowExprProgram.quarterDefault else .entry call.signal
      digit + program.root.2.val.depth * gapBound program.expr +
        (descriptorSumWidth m l N r.slack + 8 + program.reserve) ≤ rate * r.slack := by
  intro sys i proc r z hrow hplace hsave program
  have hs : (clampController m K rate).Saves i z (unscaledRoute ordinal.isNone call.signal digit) :=
    hsave
  obtain ⟨row, hr, _, hroute⟩ := (clampController_saves m K rate).choose_spec hs
  have e : row = r := Option.some.inj (hr.symm.trans hrow)
  subst row
  have hrow' : i.row = r := by simp [Parameters.row, hrow]
  have hc : i.signalRead = call := rfl
  have hs' : i.clampedEntry = some ⟨ordinal, call⟩ := rfl
  have hd : i.defaultSelection = ordinal.isNone := by simp [Parameters.defaultSelection, hs']
  rcases hroute with h | ⟨j, hj, h⟩
  · cases h
  · have hpos : digit = j := by
      have hh := congrArg (fun route : Route K =>
        (route.rowRead.map fun x => x.2.place).getD 0) h
      simpa [hc, hd, unscaledRoute, Route.rowRead] using hh
    subst j
    have hj' : digit ≤ call.place + 3 * r.slack +
        (if ordinal.isNone then 3 else 7) + 4 := by
      simpa only [hc, Parameters.clampShift, hrow', hd, Row.slack,
        KeptVisitInput.slack, ← Nat.add_assoc] using hj
    exact clampedUpdateOverhead_admits m l N rate readRate ordinal.isNone call.signal
      r.query.slack_pos hplace hj' hrate

private theorem system_clamp_transition (rate : ℕ) :
    let sys := system (P) l N rate readOperand hoperand
    let tag : sys.κ := .inr .clamp
    ∃ C : ℕ, ∀ {ordinal : Option ℕ} {call : RowSignalRead} {waiting : List sys.Frame}
      {a : α} {z : (sys.proc tag).Z} {req : Route K},
      let q : Route K := .inr (.inr (.inr (.inl ordinal), call))
      let parent := sys.par ((q, waiting), a)
      let saved : sys.Frame := (q, some ⟨tag, z⟩)
      let child := sys.par ((req, saved :: waiting), a)
      parent.forward.base.ValidGroup →
      (sys.proc tag).Saves parent z req →
      child.forward.base.ValidGroup ∧ child.rank < parent.rank ∧
        (sys.encFrame saved).length + 1 + (2 * (encRoute K req).length + C * child.rank) ≤
          2 * (encRoute K q).length + C * parent.rank := by
  let sys := system (P) l N rate readOperand hoperand
  let tag : sys.κ := .inr .clamp
  let _ := sys.finite
  obtain ⟨D, hD⟩ := clampController_saves m K rate
  let tags := 2 * Nat.card sys.κ + 3
  let C := D + tags
  refine ⟨C, fun {ordinal call waiting a z req} hvalid hsave => ?_⟩
  let q : Route K := .inr (.inr (.inr (.inl ordinal), call))
  let parent := sys.par ((q, waiting), a)
  let saved : sys.Frame := (q, some ⟨tag, z⟩)
  let child := sys.par ((req, saved :: waiting), a)
  have hs : (clampController m K rate).Saves parent z req := hsave
  obtain ⟨r, hr, hlocal, hroute⟩ := hD hs
  have hb : parent.forward.base.row = some r := hr
  have hg := hvalid r (Option.mem_def.mpr hb)
  have he : child.forward.base = parent.forward.base := by
    rcases hroute with rfl | ⟨_, _, rfl⟩ <;> rfl
  have htier : routeTier m parent.current < routeTier m child.current := by
    rcases hroute with rfl | ⟨_, _, rfl⟩
    · exact show bandTier 9 < bandTier 63 from by decide
    · rename_i j _
      change bandTier 9 <
        routeTier m (unscaledRoute (K := K) parent.defaultSelection parent.signalRead.signal j)
      cases parent.defaultSelection <;>
        simp only [unscaledRoute, clampOperandKind, Bool.false_eq_true, ite_false, ite_true,
          routeTier, routeBand, expressionTier, expressionBand, bandTier, RowExprProgram.root,
          Fin.lt_def] <;> omega
  have hdrop : r.slack + child.rank ≤ parent.rank :=
    Parameters.sameGroup_drop hb hg rfl rfl he htier
  have htag : (encFinite sys.κ tag).length ≤ Nat.card sys.κ := (length_encFinite_lt tag).le
  have hslack : 0 < r.slack := r.query.slack_pos
  have htags : 2 * Nat.card sys.κ + 3 ≤ tags * r.slack :=
    Nat.le_mul_of_pos_right tags hslack
  have hf : (sys.encFrame saved).length =
      2 * (encRoute K q).length + 2 * (encFinite sys.κ tag).length +
        ((clampController m K rate).enc z).length + 3 :=
    sys.length_encFrame_some q tag z
  have hframe : (sys.encFrame saved).length + 1 + 2 * (encRoute K req).length ≤
      2 * (encRoute K q).length + C * r.slack := by
    rw [hf]
    dsimp only [C]
    rw [Nat.add_mul]
    omega
  have hpay := Nat.mul_le_mul_left C hdrop
  rw [Nat.mul_add] at hpay
  change child.forward.base.ValidGroup ∧ child.rank < parent.rank ∧
    (sys.encFrame saved).length + 1 + (2 * (encRoute K req).length + C * child.rank) ≤
      2 * (encRoute K q).length + C * parent.rank
  exact ⟨he.symm ▸ hvalid, by omega, by omega⟩

private theorem resolveUpdateController_saves (m l K N rate : ℕ) :
    ∃ C : ℕ, ∀ {i : Parameters m K} {z : (resolveUpdateController m l K N rate).Z}
      {req : Route K}, i.forward.context.ValidGroup →
      (resolveUpdateController m l K N rate).Saves i z req →
      ∃ r : Row m, i.forward.context.row = some r ∧
        ((resolveUpdateController m l K N rate).enc z).length + 2 * (encRoute K req).length + 1 ≤
          C * r.slack ∧
        let count := descriptorCandidateCount m l K N
          (groups r.query.budget) r.query.producingGroup
        (req = .inl (.inr none) ∨
          (∃ o, req = keepProbe o ∧ ∀ j, o = some j → j < count) ∨
          ∃ c, req = resolvedUpdateRoute (some c) i.signalRead ∧
            c < count) := by
  obtain ⟨A, hA⟩ := descriptorKeptIndexProc_saves m l K N
  obtain ⟨B, hB⟩ := length_encNat_le_of_le_descriptorCandidateCount m l K N
  let tags := 4 * (Nat.card (Fin 2) + 2 * Nat.card RawRowReadKind) + 60
  let C := 2 * A + 6 * (B + 1) + 2 * (rate + 3) + tags
  refine ⟨C, fun {i z req} hvalid hs => ?_⟩
  let scan := keptIndexOnStack m l K N
  let next := resolvedUpdateProc m K
  let controller := resolveUpdateController m l K N rate
  change (if i.validUnscaledPlace rate then
    (scan.seq next (.inl (.inr none))).Saves i z req else False) at hs
  cases hrow : i.forward.context.row with
  | none => simp [Parameters.validUnscaledPlace, hrow] at hs
  | some r =>
    have hr : i.row = r := by simp [Parameters.row, hrow]
    split at hs
    · rename_i hguard
      have ht : i.signalRead.place ≤ (rate + 3) * r.slack + 11 := by
        change i.signalRead.place ≤ (rate + 3) * r.query.slack + 11
        simpa [Parameters.validUnscaledPlace, hrow, hr] using hguard
      have hg := hvalid r (Option.mem_def.mpr hrow)
      have hd : 0 < r.slack := r.query.slack_pos
      have hscale : C * r.slack = 2 * (A * r.slack) + 6 * ((B + 1) * r.slack) +
          2 * ((rate + 3) * r.slack) + tags * r.slack := by
        simp only [C, Nat.add_mul, Nat.mul_assoc]
      have htags : 4 * (Nat.card (Fin 2) + 2 * Nat.card RawRowReadKind) + 60 ≤
          tags * r.slack :=
        Nat.le_mul_of_pos_right tags hd
      refine ⟨r, rfl, ?_⟩
      rcases Proc.saves_seq hs with ⟨z', hz, henc⟩ | ⟨o, hres, hnext⟩
      · obtain ⟨q, hq, rfl⟩ : ∃ q,
            (descriptorKeptIndexProc m l K N).Saves i.row.query z' q ∧ req = keepProbe q := hz
        rw [hr] at hq
        obtain ⟨hprobe, hlen⟩ := hA hg hq
        have hindex (j : ℕ) (hj : q = some j) :
            j < descriptorCandidateCount m l K N
              (groups r.query.budget) r.query.producingGroup := by
          rcases hprobe with hnone | ⟨k, hk, hsome⟩
          · rw [hnone] at hj
            cases hj
          · rw [hsome] at hj
            exact Option.some.inj hj ▸ hk
        change (scan.enc z').length + (encOption encNat q).length + 1 ≤ A * r.slack at hlen
        change (controller.enc z).length = (scan.enc z').length + 1 at henc
        have hqLen : (encRoute K (keepProbe q)).length = (encOption encNat q).length + 4 := rfl
        refine ⟨?_, .inr (.inl ⟨q, rfl, hindex⟩)⟩
        rw [henc, hqLen, hscale]
        omega
      · have ho : (encOption encNat o).length ≤ (B + 1) * r.slack := by
          cases o with
          | none => exact Nat.zero_le _
          | some c =>
            change (descriptorKeptIndexProc m l K N).Res i.row.query (some c) at hres
            rw [hr] at hres
            have hc := (lt_of_res_descriptorKeptIndexProc hres).le
            have hl : (encNat c).length ≤ B * r.slack := hB hg hc
            change (encNat c).length + 1 ≤ _
            rw [Nat.add_mul, Nat.one_mul]
            omega
        rcases hnext with ⟨rfl, henc⟩ | ⟨z', hz, henc⟩
        · change (controller.enc z).length = 2 * (encOption encNat o).length + 2 at henc
          refine ⟨?_, .inl rfl⟩
          rw [henc, hscale]
          change 2 * (encOption encNat o).length + 2 + 2 * 2 + 1 ≤ _
          omega
        · change req = resolvedUpdateRoute o i.signalRead at hz
          subst req
          change (controller.enc z).length = 2 * (encOption encNat o).length + 3 at henc
          cases o with
          | none =>
            refine ⟨?_, .inl rfl⟩
            rw [henc, hscale]
            change 2 * 0 + 3 + 2 * 2 + 1 ≤ _
            omega
          | some c =>
            have hc := lt_of_res_descriptorKeptIndexProc
              (show (descriptorKeptIndexProc m l K N).Res i.row.query (some c) from hres)
            rw [hr] at hc
            refine ⟨?_, .inr (.inr ⟨c, rfl, hc⟩)⟩
            have hlen : (encRoute K (resolvedUpdateRoute (some c) i.signalRead)).length ≤
                2 * (encOption encNat (some c)).length +
                  2 * (encFinite (Fin 2) i.signalRead.signal).length +
                  (encNat i.signalRead.place).length + 8 + 4 * Nat.card RawRowReadKind := by
              change (encRowReadCall (.inr (.inr ⟨.update, c⟩), i.signalRead)).length
                + 1 + 1 ≤ _
              dsimp only [encRowReadCall]
              simp only [length_encPair, encRowSignalRead_apply, encRowReadTarget, encSum_inr,
                encOption_some, List.length_cons, encRawRowAddress_apply]
              have htag := (length_encFinite_lt RawRowReadKind.update).le
              omega
            have hp := (length_encNat_le_self _).trans ht
            have hn : (encFinite (Fin 2) i.signalRead.signal).length ≤ Nat.card (Fin 2) :=
              (length_encFinite_lt _).le
            rw [henc, hscale]
            omega
    · exact hs.elim

private theorem Parameters.sameGroup_kept_step (p : EstimatorParams) (rounds N : ℕ)
    {parent child : Parameters m K} {r : Row m} (hr : parent.forward.base.row = some r)
    (hv : parent.forward.base.ValidGroup) (o : Option ℕ)
    (he : child.forward.base = parent.forward.base.step p rounds N (.kept (.inl o) : Request K))
    (ht : routeTier m parent.current < routeTier m child.current) :
    child.forward.base.ValidGroup ∧ r.slack + child.rank ≤ parent.rank := by
  have hg := hv r (Option.mem_def.mpr hr)
  refine ⟨he ▸ parent.forward.base.validGroup_step p rounds N (.kept (.inl o)) hv, ?_⟩
  have hrow : child.forward.base.row =
      some {r with query := keptMotionContext r.query (.inl o)} := by
    rw [he]
    simp [Context.step, Request.onReplay, Context.replay, Context.replayKept, hr,
      Row.kept, earlierList]
  let parentLevel : RowCallLevel 2048 := ⟨r.query.budget, ⟨r.query.producingGroup, hg⟩,
    routeTier m parent.current⟩
  let childLevel : RowCallLevel 2048 := ⟨r.query.budget, ⟨r.query.producingGroup, hg⟩,
    routeTier m child.current⟩
  have hbudget := keptMotionContext_budget r.query (.inl o)
  have hgroup := keptMotionContext_producingGroup r.query (.inl o)
  have hcRank : child.rank = childLevel.rank := by
    unfold Parameters.rank Context.rankAt
    rw [hrow]
    simp only [Option.elim_some, hbudget, hgroup, dite_eq_left hg, childLevel,
      RowCallLevel.rank, RowCallLevel.slack]
  have hpRank : parent.rank = parentLevel.rank := by
    simp [Parameters.rank, Context.rankAt, hr, hg, parentLevel]
  rw [hcRank, hpRank]
  exact RowCallLevel.slack_add_rank_le (caller := parentLevel)
    (callee := childLevel) (.inl ⟨rfl, .inl ⟨rfl, ht⟩⟩)

private theorem system_resolveUpdate_transition (rate : ℕ) :
    let sys := system (P) l N rate readOperand hoperand
    let tag : sys.κ := .inr .resolveUpdate
    ∃ C : ℕ, ∀ {call : RowSignalRead} {waiting : List sys.Frame}
      {a : α} {z : (sys.proc tag).Z} {req : Route K},
      let q : Route K := .inr (.inr (.inl .resolveUpdate, call))
      let parent := sys.par ((q, waiting), a)
      let saved : sys.Frame := (q, some ⟨tag, z⟩)
      let child := sys.par ((req, saved :: waiting), a)
      parent.forward.base.ValidGroup →
      (sys.proc tag).Saves parent z req →
      child.forward.base.ValidGroup ∧ child.rank < parent.rank ∧
        (sys.encFrame saved).length + 1 + (2 * (encRoute K req).length + C * child.rank) ≤
          2 * (encRoute K q).length + C * parent.rank := by
  let sys := system (P) l N rate readOperand hoperand
  let tag : sys.κ := .inr .resolveUpdate
  let _ := sys.finite
  obtain ⟨D, hD⟩ := resolveUpdateController_saves m l K N rate
  let tags := 2 * Nat.card sys.κ + 3
  let C := D + tags
  refine ⟨C, fun {call waiting a z req} hv hs => ?_⟩
  let q : Route K := .inr (.inr (.inl .resolveUpdate, call))
  let parent := sys.par ((q, waiting), a)
  let saved : sys.Frame := (q, some ⟨tag, z⟩)
  let child := sys.par ((req, saved :: waiting), a)
  have hc : parent.forward.context = parent.forward.base := rfl
  have hs' : (resolveUpdateController m l K N rate).Saves parent z req := hs
  obtain ⟨r, hr, hlocal, hroute⟩ := hD (hc ▸ hv) hs'
  rw [hc] at hr
  have hg := hv r (Option.mem_def.mpr hr)
  have hchild : child.forward.base.ValidGroup ∧ r.slack + child.rank ≤ parent.rank := by
    rcases hroute with h | ⟨o, h, _⟩ | ⟨c, h, _⟩
    · subst req
      exact ⟨hv, Parameters.sameGroup_drop hr hg rfl rfl rfl
        (show bandTier 10 < bandTier 63 from by decide)⟩
    · subst req
      refine Parameters.sameGroup_kept_step (m := m) (K := K) p rounds N hr hv o rfl ?_
      cases o
      · exact show bandTier 10 < bandTier 56 from by decide
      · exact show bandTier 10 < bandTier 16 from by decide
    · subst req
      exact Parameters.sameGroup_kept_step (m := m) (K := K) p rounds N hr hv (some c) rfl
        (show bandTier 10 < bandTier 11 from by decide)
  have hd : 0 < r.slack := r.query.slack_pos
  have htag : (encFinite sys.κ tag).length ≤ Nat.card sys.κ := (length_encFinite_lt tag).le
  have htags : 2 * Nat.card sys.κ + 3 ≤ tags * r.slack := Nat.le_mul_of_pos_right tags hd
  have hf : (sys.encFrame saved).length =
      2 * (encRoute K q).length + 2 * (encFinite sys.κ tag).length +
        ((resolveUpdateController m l K N rate).enc z).length + 3 :=
    sys.length_encFrame_some q tag z
  have hframe : (sys.encFrame saved).length + 1 + 2 * (encRoute K req).length ≤
      2 * (encRoute K q).length + C * r.slack := by
    rw [hf]
    dsimp only [C]
    rw [Nat.add_mul]
    omega
  have hpay := Nat.mul_le_mul_left C hchild.2
  rw [Nat.mul_add] at hpay
  change child.forward.base.ValidGroup ∧ child.rank < parent.rank ∧
    (sys.encFrame saved).length + 1 + (2 * (encRoute K req).length + C * child.rank) ≤
      2 * (encRoute K q).length + C * parent.rank
  exact ⟨hchild.1, by omega, by omega⟩

/-- A saved update request installs an in-range raw index in the same producing group and runs
the entry expression for the requested signal. -/
theorem system_resolved_update_replay (rate : ℕ) (call : RowSignalRead) (index : ℕ) (a : α) :
    let sys := system (P) l N rate readOperand hoperand
    let tag := resolveUpdateKind (P) (hread := hoperand) l N rate
    ∀ (waiting : List sys.Frame) (z : (sys.proc tag).Z),
      let q : Route K := .inr (.inr (.inl .resolveUpdate, call))
      let operand : Route K := resolvedUpdateRoute (some index) call
      let parent := sys.par ((q, waiting), a)
      let child := sys.par ((operand, (q, some ⟨tag, z⟩) :: waiting), a)
      ∀ {r : Row m}, parent.forward.context.row = some r →
      r.query.producingGroup < groups r.query.budget →
      (sys.proc tag).Saves parent z operand →
      let target := {r with query := {r.query with ordinal := index}}
      let program := RowExprProgram.entry call.signal
      child.forward.context.row = some target ∧
        target.query.validCandidate m l K N = true ∧ child.signalRead = call ∧
        sys.kind operand = some (expressionKind (P) (hread := hoperand) l N rate
          program program.root.2) := by
  intro sys tag waiting z q operand parent child r hrow hgroup hs target program
  have hvalid := validGroup_of_row hrow hgroup
  have hs' : (resolveUpdateController m l K N rate).Saves parent z operand := hs
  obtain ⟨row, hr, _, hroute⟩ := (resolveUpdateController_saves m l K N rate).choose_spec
    hvalid hs'
  have e : row = r := Option.some.inj (hr.symm.trans hrow)
  subst row
  rcases hroute with h | ⟨o, h, _⟩ | ⟨c, h, hi⟩
  · simp [operand, resolvedUpdateRoute] at h
  · simp [operand, resolvedUpdateRoute, keepProbe] at h
  · have eq : index = c ∧ call = parent.signalRead := by
      simpa only [operand, resolvedUpdateRoute, Option.elim_some, Sum.inr.injEq, Prod.mk.injEq,
        RawRowAddress.mk.injEq, true_and] using h
    obtain ⟨rfl, _⟩ := eq
    refine ⟨?_, (target.query.validCandidate_iff m l K N).mpr ⟨hgroup, hi⟩, rfl, rfl⟩
    change (parent.forward.base.step p rounds N (rawInputStep (K := K) index)).row = some target
    exact Context.row_rawInputStep m (K := K) (p := p) (rounds := rounds) (N := N) index hrow

/-- A saved rank operand installs an in-range raw candidate in the same producing group.
The child has enough digit places to read either the full size or the first signal. -/
theorem system_groupRank_operand_replay (rate : ℕ) (threshold : Bool) (call : RowSignalRead)
    (index place : ℕ) (a : α) :
    let sys := system (P) l N rate readOperand hoperand
    let tag := groupRankKind (P) (hread := hoperand) l N rate threshold
    ∀ (waiting : List sys.Frame) (z : (sys.proc tag).Z),
      let q : Route K := .inr (.inr (.inl (.groupRank threshold), call))
      let operand : Route K :=
        .inr (.inr (.inr (.inr ⟨.rankOperand threshold, index⟩), ⟨0, place⟩))
      let parent := sys.par ((q, waiting), a)
      let child := sys.par ((operand, (q, some ⟨tag, z⟩) :: waiting), a)
      ∀ {r : Row m}, parent.forward.context.row = some r →
      r.query.producingGroup < groups r.query.budget →
      (sys.proc tag).Saves parent z operand →
      let target := {r with query := {r.query with ordinal := index}}
      child.forward.context.row = some target ∧
        target.query.validCandidate m l K N = true ∧
        rankReadBound m l N rate threshold 0 place target.slack := by
  intro sys tag waiting z q operand parent child r hrow hgroup hs target
  have hvalid := validGroup_of_row hrow hgroup
  have hs' : (groupRankController m l K N rate threshold).Saves parent z operand := hs
  obtain ⟨row, hr, _, hroute⟩ :=
    (groupRankController_saves m l K N rate threshold).choose_spec hvalid hs'
  have e : row = r := Option.some.inj (hr.symm.trans hrow)
  subst row
  rcases hroute with h | ⟨c, t, h, hi, _, hb⟩
  · simp [operand] at h
  · have eq : index = c ∧ place = t := by
      simpa only [operand, rankOperandRoute, Sum.inr.injEq, Prod.mk.injEq,
        RawRowAddress.mk.injEq, RowSignalRead.mk.injEq, true_and] using h
    obtain ⟨rfl, rfl⟩ := eq
    refine ⟨?_, (target.query.validCandidate_iff m l K N).mpr ⟨hgroup, hi⟩, hb⟩
    change (parent.forward.base.step p rounds N (rawInputStep (K := K) index)).row = some target
    exact Context.row_rawInputStep m (K := K) (p := p) (rounds := rounds) (N := N) index hrow

private theorem system_groupRank_transition (rate : ℕ) (threshold : Bool) :
    let sys := system (P) l N rate readOperand hoperand
    let tag : sys.κ := .inr (.groupRank threshold)
    ∃ C : ℕ, ∀ {call : RowSignalRead} {waiting : List sys.Frame}
      {a : α} {z : (sys.proc tag).Z} {req : Route K},
      let q : Route K := .inr (.inr (.inl (.groupRank threshold), call))
      let parent := sys.par ((q, waiting), a)
      let saved : sys.Frame := (q, some ⟨tag, z⟩)
      let child := sys.par ((req, saved :: waiting), a)
      parent.forward.base.ValidGroup →
      (sys.proc tag).Saves parent z req →
      child.forward.base.ValidGroup ∧ child.rank < parent.rank ∧
        (sys.encFrame saved).length + 1 + (2 * (encRoute K req).length + C * child.rank) ≤
          2 * (encRoute K q).length + C * parent.rank := by
  let sys := system (P) l N rate readOperand hoperand
  let tag : sys.κ := .inr (.groupRank threshold)
  let _ := sys.finite
  obtain ⟨D, hD⟩ := groupRankController_saves m l K N rate threshold
  let tags := 2 * Nat.card sys.κ + 3
  let C := D + tags
  refine ⟨C, fun {call waiting a z req} hv hs => ?_⟩
  let q : Route K := .inr (.inr (.inl (.groupRank threshold), call))
  let parent := sys.par ((q, waiting), a)
  let saved : sys.Frame := (q, some ⟨tag, z⟩)
  let child := sys.par ((req, saved :: waiting), a)
  have hc : parent.forward.context = parent.forward.base := rfl
  have hs' : (groupRankController m l K N rate threshold).Saves parent z req := hs
  obtain ⟨r, hr, hlocal, hroute⟩ := hD (hc ▸ hv) hs'
  rw [hc] at hr
  have hg := hv r (Option.mem_def.mpr hr)
  have hchild : child.forward.base.ValidGroup ∧ r.slack + child.rank ≤ parent.rank := by
    rcases hroute with h | ⟨c, t, h, _, _, _⟩
    · subst req
      exact ⟨hv, Parameters.sameGroup_drop hr hg rfl rfl rfl
        (show bandTier 22 < bandTier 63 from by decide)⟩
    · subst req
      exact Parameters.sameGroup_kept_step (m := m) (K := K) p rounds N hr hv (some c) rfl
        (show bandTier 22 < bandTier 23 from by decide)
  have hd : 0 < r.slack := r.query.slack_pos
  have htag : (encFinite sys.κ tag).length ≤ Nat.card sys.κ := (length_encFinite_lt tag).le
  have htags : 2 * Nat.card sys.κ + 3 ≤ tags * r.slack := Nat.le_mul_of_pos_right tags hd
  have hf : (sys.encFrame saved).length =
      2 * (encRoute K q).length + 2 * (encFinite sys.κ tag).length +
        ((groupRankController m l K N rate threshold).enc z).length + 3 :=
    sys.length_encFrame_some q tag z
  have hframe : (sys.encFrame saved).length + 1 + 2 * (encRoute K req).length ≤
      2 * (encRoute K q).length + C * r.slack := by
    rw [hf]
    dsimp only [C]
    rw [Nat.add_mul]
    omega
  have hpay := Nat.mul_le_mul_left C hchild.2
  rw [Nat.mul_add] at hpay
  change child.forward.base.ValidGroup ∧ child.rank < parent.rank ∧
    (sys.encFrame saved).length + 1 + (2 * (encRoute K req).length + C * child.rank) ≤
      2 * (encRoute K q).length + C * parent.rank
  exact ⟨hchild.1, by omega, by omega⟩

private theorem rankOperandController_saves (m l K N rate : ℕ) :
    ∃ C : ℕ, ∀ {threshold : Bool} {i : Parameters m K}
      {z : (rankOperandController m l K N rate threshold).Z} {req : Route K},
      (rankOperandController m l K N rate threshold).Saves i z req →
      ∃ r : Row m, i.forward.context.row = some r ∧
        ((rankOperandController m l K N rate threshold).enc z).length +
          2 * (encRoute K req).length + 1 ≤ C * r.slack ∧
        (req = rankRepresentative K ∨ req = .inl (.inr none) ∨
          req = rankDigitRoute threshold i.signalRead.place) := by
  let tags := 4 * (Nat.card RowReadKind + Nat.card (Fin 2)) + 40
  let C := 2 * rate + tags
  refine ⟨C, fun {threshold i z req} hs => ?_⟩
  let probe := rankRepresentativeProc m K
  let read := rankSelectedProc m K threshold
  let controller := rankOperandController m l K N rate threshold
  change (if i.rankOperandEnabled l N rate threshold then
    (probe.seq read (.inl (.inr none))).Saves i z req else False) at hs
  cases hrow : i.forward.context.row with
  | none =>
    simp [Parameters.rankOperandEnabled, Parameters.rankReadReady, hrow] at hs
  | some r =>
    have hr : i.row = r := by simp [Parameters.row, hrow]
    split at hs
    · rename_i hguard
      have hready := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hguard).2).1
      have hroom := (i.rankReadReady_iff hrow l N rate threshold 0).mp hready
      have hp := rankReadBound_place hroom
      have hd : 0 < r.slack := r.query.slack_pos
      have htags : 4 * (Nat.card RowReadKind + Nat.card (Fin 2)) + 40 ≤ tags * r.slack :=
        Nat.le_mul_of_pos_right tags hd
      have hscale : C * r.slack = 2 * (rate * r.slack) + tags * r.slack := by
        simp only [C, Nat.add_mul, Nat.mul_assoc]
      refine ⟨r, rfl, ?_⟩
      rcases Proc.saves_seq hs with ⟨z', hz, henc⟩ | ⟨accept, _, hnext⟩
      · change req = rankRepresentative K at hz
        subst req
        change (controller.enc z).length = 0 + 1 at henc
        refine ⟨?_, .inl rfl⟩
        rw [henc, hscale]
        change 0 + 1 + 2 * 7 + 1 ≤ _
        omega
      · rcases hnext with ⟨rfl, henc⟩ | ⟨z', hz, henc⟩
        · change (controller.enc z).length = 2 * (encBool accept).length + 2 at henc
          have hb : (encBool accept).length = 1 := rfl
          refine ⟨?_, .inr (.inl rfl)⟩
          rw [henc, hb, hscale]
          change 2 * 1 + 2 + 2 * 2 + 1 ≤ _
          omega
        · change (if accept then req = rankDigitRoute threshold i.signalRead.place else False)
            at hz
          split at hz
          · subst req
            change (controller.enc z).length = 2 * (encBool accept).length + 3 at henc
            have hb : (encBool accept).length = 1 := rfl
            let mode := rankDigitKind threshold
            have hlen : (encRoute K (rankDigitRoute threshold i.signalRead.place)).length =
                2 * (encFinite RowReadKind mode).length + 2 * (encFinite (Fin 2) 0).length +
                  (encNat i.signalRead.place).length + 6 := by
              change (encRowReadCall (.inl mode, ⟨0, i.signalRead.place⟩)).length + 1 + 1 = _
              dsimp only [encRowReadCall]
              simp only [length_encPair, encRowSignalRead_apply, encRowReadTarget, encSum_inl,
                List.length_cons]
              omega
            have hm := (length_encFinite_lt mode).le
            have hν := (length_encFinite_lt (0 : Fin 2)).le
            have hplace := (length_encNat_le_self i.signalRead.place).trans hp
            refine ⟨?_, .inr (.inr rfl)⟩
            rw [henc, hb, hlen, hscale]
            omega
          · exact hz.elim
    · exact hs.elim

private theorem system_rankOperand_transition (rate : ℕ) :
    let sys := system (P) l N rate readOperand hoperand
    ∃ C : ℕ, ∀ {threshold : Bool} {index : ℕ}
      {call : RowSignalRead} {waiting : List sys.Frame} {a : α}
      {z : (sys.proc (Sum.inr (.rankOperand threshold))).Z} {req : Route K},
      let tag : sys.κ := .inr (.rankOperand threshold)
      let q : Route K := .inr (.inr (.inr (.inr ⟨.rankOperand threshold, index⟩), call))
      let parent := sys.par ((q, waiting), a)
      let saved : sys.Frame := (q, some ⟨tag, z⟩)
      let child := sys.par ((req, saved :: waiting), a)
      parent.forward.base.ValidGroup →
      (sys.proc tag).Saves parent z req →
      child.forward.base.ValidGroup ∧ child.rank < parent.rank ∧
        (sys.encFrame saved).length + 1 + (2 * (encRoute K req).length + C * child.rank) ≤
          2 * (encRoute K q).length + C * parent.rank := by
  let sys := system (P) l N rate readOperand hoperand
  let _ := sys.finite
  obtain ⟨D, hD⟩ := rankOperandController_saves m l K N rate
  let tags := 2 * Nat.card sys.κ + 3
  let C := D + tags
  refine ⟨C, fun {threshold index call waiting a z req} hv hs => ?_⟩
  let tag : sys.κ := .inr (.rankOperand threshold)
  let q : Route K := .inr (.inr (.inr (.inr ⟨.rankOperand threshold, index⟩), call))
  let parent := sys.par ((q, waiting), a)
  let saved : sys.Frame := (q, some ⟨tag, z⟩)
  let child := sys.par ((req, saved :: waiting), a)
  have hc : parent.forward.context = parent.forward.base := rfl
  have hs' : (rankOperandController m l K N rate threshold).Saves parent z req := hs
  obtain ⟨r, hr, hlocal, hroute⟩ := hD hs'
  rw [hc] at hr
  have hg := hv r (Option.mem_def.mpr hr)
  have hchild : child.forward.base.ValidGroup ∧ r.slack + child.rank ≤ parent.rank := by
    have same (he : child.forward.base = parent.forward.base)
        (ht : routeTier m parent.current < routeTier m child.current) :
        child.forward.base.ValidGroup ∧ r.slack + child.rank ≤ parent.rank :=
      ⟨he.symm ▸ hv, Parameters.sameGroup_drop hr hg rfl rfl he ht⟩
    rcases hroute with h | h | h
    · subst req
      exact same rfl (show bandTier 23 < bandTier 24 from by decide)
    · subst req
      exact same rfl (show bandTier 23 < bandTier 63 from by decide)
    · subst req
      apply same rfl
      cases threshold
      · exact show bandTier 23 < bandTier 25 from by decide
      · change (bandTier 23).val <
          (expressionTier (.size false) (RowExprProgram.root (.size false)).2).val
        dsimp only [bandTier, expressionTier, expressionBand]
        omega
  have hd : 0 < r.slack := r.query.slack_pos
  have htag : (encFinite sys.κ tag).length ≤ Nat.card sys.κ := (length_encFinite_lt tag).le
  have htags : 2 * Nat.card sys.κ + 3 ≤ tags * r.slack := Nat.le_mul_of_pos_right tags hd
  have hf : (sys.encFrame saved).length =
      2 * (encRoute K q).length + 2 * (encFinite sys.κ tag).length +
        ((rankOperandController m l K N rate threshold).enc z).length + 3 :=
    sys.length_encFrame_some q tag z
  have hframe : (sys.encFrame saved).length + 1 + 2 * (encRoute K req).length ≤
      2 * (encRoute K q).length + C * r.slack := by
    rw [hf]
    dsimp only [C]
    rw [Nat.add_mul]
    omega
  have hpay := Nat.mul_le_mul_left C hchild.2
  rw [Nat.mul_add] at hpay
  change child.forward.base.ValidGroup ∧ child.rank < parent.rank ∧
    (sys.encFrame saved).length + 1 + (2 * (encRoute K req).length + C * child.rank) ≤
      2 * (encRoute K q).length + C * parent.rank
  exact ⟨hchild.1, by omega, by omega⟩

private theorem system_oldDefault_transition (rate : ℕ) :
    let sys := system (P) l N rate readOperand hoperand
    let tag := oldDefaultKind (P) (hread := hoperand) l N rate
    ∃ C : ℕ, ∀ {call : RowSignalRead} {waiting : List sys.Frame} {a : α}
      {z : (sys.proc tag).Z} {req : Route K},
      let q : Route K := .inr (.inr (.inl (.thresholdInput false), call))
      let parent := sys.par ((q, waiting), a)
      let saved : sys.Frame := (q, some ⟨tag, z⟩)
      let child := sys.par ((req, saved :: waiting), a)
      parent.forward.base.ValidGroup →
      (sys.proc tag).Saves parent z req →
      child.forward.base.ValidGroup ∧ child.rank < parent.rank ∧
        (sys.encFrame saved).length + 1 + (2 * (encRoute K req).length + C * child.rank) ≤
          2 * (encRoute K q).length + C * parent.rank := by
  let sys := system (P) l N rate readOperand hoperand
  let tag := oldDefaultKind (P) (hread := hoperand) l N rate
  let _ := sys.finite
  let fixed := 2 * Nat.card sys.κ + 4 * Nat.card (Fin 2) + 20
  let C := 2 * rate + fixed
  refine ⟨C, fun {call waiting a z req} hvalid hsave => ?_⟩
  let q : Route K := .inr (.inr (.inl (.thresholdInput false), call))
  let parent := sys.par ((q, waiting), a)
  change (if parent.oldDefaultReady rate then req = oldDefaultRoute call.place else False) at hsave
  split at hsave
  · rename_i hready
    have hg := Bool.and_eq_true_iff.mp hready
    have htests := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hg.1).1
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp htests.1
    have hb : parent.forward.base.row = some r := hr
    have hrow : parent.row = r := by simp [Parameters.row, hr]
    have hpos : 0 < r.query.producingGroup := by
      simpa only [hrow, decide_eq_true_eq] using htests.2
    have hplace : call.place ≤ rate * r.query.slack := by
      have hc : parent.signalRead = call := rfl
      simpa only [hrow, hc, decide_eq_true_eq] using hg.2
    subst req
    let saved : sys.Frame := (q, some ⟨tag, z⟩)
    let child := sys.par ((oldDefaultRoute call.place, saved :: waiting), a)
    have hdrop := Parameters.precedingGroup_drop (m := m) (K := K) p rounds N (child := child)
      hb hvalid hpos none rfl
    have htag : (encFinite sys.κ tag).length ≤ Nat.card sys.κ := (length_encFinite_lt tag).le
    have hf : (sys.encFrame saved).length =
        2 * (encRoute K q).length + 2 * (encFinite sys.κ tag).length + 0 + 3 :=
      sys.length_encFrame_some q tag z
    have hreq := length_clampedReadRoute (K := K) none ⟨0, call.place - 1⟩
    change (encRoute K (oldDefaultRoute call.place)).length =
      2 * 0 + 2 * (encFinite (Fin 2) 0).length + (encNat (call.place - 1)).length + 8 at hreq
    have hlen : (encNat (call.place - 1)).length ≤ rate * r.slack :=
      (length_encNat_le_self _).trans ((Nat.sub_le ..).trans hplace)
    have hν := (length_encFinite_lt (0 : Fin 2)).le
    have hd : 0 < r.slack := r.query.slack_pos
    have hfixed : fixed ≤ fixed * r.slack := Nat.le_mul_of_pos_right _ hd
    have hlocal : (sys.encFrame saved).length + 1 +
        2 * (encRoute K (oldDefaultRoute call.place)).length ≤
        2 * (encRoute K q).length + (2 * (rate * r.slack) + fixed) := by
      rw [hf]
      dsimp only [fixed]
      omega
    have hscale : C * r.slack = 2 * (rate * r.slack) + fixed * r.slack := by
      simp only [C, Nat.add_mul, Nat.mul_assoc]
    have hframe := hlocal.trans
      (Nat.add_le_add_left (Nat.add_le_add_left hfixed _) _)
    rw [← hscale] at hframe
    have hpay := Nat.mul_le_mul_left C hdrop.2
    rw [Nat.mul_add] at hpay
    change child.forward.base.ValidGroup ∧ child.rank < parent.rank ∧
      (sys.encFrame saved).length + 1 +
        (2 * (encRoute K (oldDefaultRoute call.place)).length + C * child.rank) ≤
        2 * (encRoute K q).length + C * parent.rank
    exact ⟨hdrop.1, by omega, by omega⟩
  · exact hsave.elim

private def Parameters.stepAt (rate : ℕ) (a : α) (i : Parameters m K) (q : Route K) :
    Parameters m K :=
  parameters (P) l N rate
    ((q, (i.current, none) :: i.forward.waiting.map fun r => (.inl (.inl r), none)), a)

private theorem parameters_cons (rate : ℕ) (a : α)
    (q : Route K) (f : Frame (P) l N rate) (waiting : List (Frame (P) l N rate)) :
    parameters (P) l N rate ((q, f :: waiting), a) =
      Parameters.stepAt F m l K N b ηBits rounds p widths hw hwidth init hinit depth
        hN hdepth henv hgroup hkind read hread rate a
          (parameters (P) l N rate ((f.1, waiting), a)) q := by
  let base := (P)
  let prior := waiting.filterMap (projectFrame base l N rate)
  let embed (r : base.Frame) : Frame base l N rate := (.inl (.inl r.1), none)
  have he : (prior.map embed).filterMap (projectFrame base l N rate) = prior := by
    simp only [prior, List.filterMap_map, List.filterMap_filterMap]
    apply congrArg (fun f => waiting.filterMap f)
    funext frame
    simp only [projectFrame]
    cases frame.1.replay <;> rfl
  change parameters base l N rate ((q, f :: waiting), a) =
    parameters base l N rate ((q,
      (f.1, none) :: (prior.map Prod.fst).map (fun r => (.inl (.inl r), none))), a)
  simp only [List.map_map]
  change parameters base l N rate ((q, f :: waiting), a) =
    parameters base l N rate ((q, (f.1, none) :: prior.map embed), a)
  simp only [parameters, project, List.filterMap_cons, he]
  rfl


private theorem expression_child_context (rate : ℕ) (program : RowExprProgram)
    (node : program.expr.ScheduledNode) (call : RowSignalRead) (index : Option ℕ)
    (req : Option program.expr.OperandCall) {a : α} :
    let sys := system (P) l N rate readOperand hoperand
    let route : Route K := expressionRoute program node call index
    ∀ (waiting : List sys.Frame) (saved : sys.Frame), saved.1 = route →
      (sys.par ((expressionAsk program req, saved :: waiting), a)).forward.context =
        (sys.par ((route, waiting), a)).forward.context := by
  intro sys route waiting saved he
  rcases saved with ⟨parent, z⟩
  change parent = route at he
  subst parent
  change ((P).par (project (P) l N rate (expressionAsk program req,
    (route, z) :: waiting), a)).context =
      ((P).par (project (P) l N rate (route, waiting), a)).context
  simp only [project, expressionAsk_replay, Option.getD_none]
  cases index <;> rfl

private theorem arithmetic_zero_value (rate : ℕ) {a : α} :
    let sys := system (P) l N rate readOperand hoperand
    ∀ (A : sys.Meaning a) (waiting : List sys.Frame) (q : Route K) (state : ℕ × VertexMemory),
      let i := sys.par ((q, waiting), a)
      A.Occurs i → A.Inv state →
      (q = .inl (.inr none) ∨ ∃ call, q = .inr (.inr (.inl .zero, call))) →
      A.value i state = (.inr zeroDig, state) := by
  intro sys A waiting q state i hi hs hq
  have hk : sys.kind q = none := by rcases hq with rfl | ⟨_, rfl⟩ <;> rfl
  rw [A.value_leaf ((A.kind_eq q waiting hi.1).symm.trans hk),
    ← A.leaf_eq q waiting state hi.1 hk hs]
  rcases hq with rfl | ⟨_, rfl⟩ <;> rfl

/-- Row arithmetic on the shared stack agrees with the canonical retention, default, and
entry expressions. A primitive operand is a row input, a rank, the floor, or the old
default. The nested size, threshold, and quarter-default expressions use the same row. -/
theorem system_rowArithmetic_value (rate : ℕ) {a : α} {ι : Type}
    (x : RetentionInputDigits ι) (positions : ℕ → Option ι) (y : ι)
    (r : Row m) (state : ℕ × VertexMemory) (root : RowExprProgram) :
    let sys := system (P) l N rate readOperand hoperand
    let floor := retentionFloorDigit b ηBits r.slack
    let capacity := NormalizedMoments.compatibleCapacity K (groups r.query.budget)
      r.query.producingGroup
    let count := descriptorCandidateCount m l K N (groups r.query.budget) r.query.producingGroup
    let digits := RowExprProgram.operandDigits x floor positions capacity K count y
    ∀ (A : sys.Meaning a), A.Inv state →
      (∀ (kind : RowReadKind) (operand : RowSignalRead) (waiting : List sys.Frame) (digit : Dig),
        let child := sys.par ((.inr (.inr (.inl kind, operand)), waiting), a)
        root.Reads kind → A.Occurs child → child.forward.context.row = some r →
        (kind = .input → r.query.validCandidate m l K N = true) →
        operand.place + (descriptorSumWidth m l N r.slack + 8 + kind.reserve) ≤ rate * r.slack →
        kind ≠ .zero →
        rowOperandDigit x floor positions capacity K count y kind operand.signal operand.place =
          some digit →
        A.value child state = (.inr digit, state)) →
      ∀ (node : root.expr.ScheduledNode) (call : RowSignalRead) (index : Option ℕ)
        (waiting : List sys.Frame),
        let q : Route K := expressionRoute root node call index
        let i := sys.par ((q, waiting), a)
        let tag := expressionKind (P) (hread := hoperand) l N rate root node
        A.Occurs i → sys.kind q = some tag →
        i.forward.context.row = some r → node.val.leaf? = none →
        (root.needsCandidate = true → r.query.validCandidate m l K N = true) →
        call.place + node.val.depth * gapBound root.expr +
          (descriptorSumWidth m l N r.slack + 8 + root.reserve) ≤ rate * r.slack →
        A.value i state =
          (.inr (NumCtx.dig (digits root) ⟨node.val, call.place, 0⟩), state) := by
  intro sys floor capacity count digits A hstate hreadAtom
  have run (n : ℕ) : ∀ (program : RowExprProgram) (node : program.expr.ScheduledNode)
      (call : RowSignalRead) (index : Option ℕ) (waiting : List sys.Frame),
      let q : Route K := expressionRoute program node call index
      let i := sys.par ((q, waiting), a)
      let tag := expressionKind (P) (hread := hoperand) l N rate program node
      (∀ {kind}, program.Reads kind → root.Reads kind) →
      A.rank i = n → A.Occurs i → sys.kind q = some tag →
      i.forward.context.row = some r → node.val.leaf? = none →
      (program.needsCandidate = true → r.query.validCandidate m l K N = true) →
      call.place + node.val.depth * gapBound program.expr +
        (descriptorSumWidth m l N r.slack + 8 + program.reserve) ≤ rate * r.slack →
      A.value i state =
        (.inr (NumCtx.dig (digits program) ⟨node.val, call.place, 0⟩), state) := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro program node call index waiting q i tag hreads hn hi hk hrow hleaf hvalid hplace
      have hcall : i.signalRead = call := by cases index <;> rfl
      have hkindA := (A.kind_eq q waiting hi.1).symm.trans hk
      apply A.value_eq_of_runsTo hi hkindA hstate
      have hrun := system_expression_runsTo (P) (hread := hoperand) l N rate program node q
        a waiting state (fun req => A.value (A.step i req)) (digits program) hrow hvalid
        (by rwa [hcall]) hleaf
      rw [hcall] at hrun
      refine hrun ?_
      intro z req hsave
      obtain ⟨hc, hlt⟩ := hi.call hkindA hsave
      let frame : sys.Frame := (q, some ⟨tag, z⟩)
      let child := sys.par ((expressionAsk program req, frame :: waiting), a)
      have hstep : child = A.step i (expressionAsk program req) :=
        A.par_cons _ frame waiting
      rw [← hstep] at hc hlt ⊢
      have hcontext : child.forward.context = i.forward.context :=
        expression_child_context F m l K N b ηBits rounds p widths hw hwidth init hinit depth
          hN hdepth henv hgroup hkind read hread (hoperand := hoperand)
          rate program node call index req waiting frame rfl
      have hrow' : child.forward.context.row = some r :=
        (congrArg Context.row hcontext).trans hrow
      cases req with
      | none =>
        have hz := arithmetic_zero_value F m l K N b ηBits rounds p widths hw hwidth init hinit
          depth hN hdepth henv hgroup hkind read hread (hoperand := hoperand)
          rate A (frame :: waiting) (expressionAsk program none) state hc hstate (.inl rfl)
        change A.value child state = _ at hz
        change ((A.value child state).1.elim (fun _ => zeroDig) id, (A.value child state).2) = _
        rw [hz]
        rfl
      | some operand =>
        let target := expressionTarget program operand.node
        let childCall : RowSignalRead := ⟨target.2, operand.place⟩
        have hbound := system_expression_read_bound (P) (hread := hoperand) l N rate
          program node q a waiting target.1 childCall hrow hsave
        have evaluate (sub : RowExprProgram) (next : sub.expr.ScheduledNode)
            (he : target.1 = .expression ⟨sub, next⟩)
            (hne : next.val.leaf? = none)
            (hsub : ∀ {kind}, sub.Reads kind → root.Reads kind)
            (hneed : sub.needsCandidate = true → program.needsCandidate = true) :
            A.value child state =
              (.inr (NumCtx.dig (digits sub) ⟨next.val, operand.place, 0⟩), state) := by
          have hp : child =
              sys.par ((expressionRoute sub next childCall none, frame :: waiting), a) := by
            change sys.par ((.inr (.inr (.inl target.1, childCall)), frame :: waiting), a) = _
            rw [he]
            rfl
          have hb : childCall.place + next.val.depth * gapBound sub.expr +
              (descriptorSumWidth m l N r.slack + 8 + sub.reserve) ≤ rate * r.slack := by
            rw [he] at hbound
            simp only [RowReadKind.reserve] at hbound
            omega
          exact hp.symm ▸
            ih (A.rank child) (hn ▸ hlt) sub next childCall none (frame :: waiting)
              hsub (hp ▸ rfl) (hp ▸ hc) rfl (hp ▸ hrow') hne (hvalid ∘ hneed) hb
        have hout : node.val.outer operand.slot call.place 0 = 0 :=
          program.shape.1.outer_eq_zero node.property operand.slot call.place 0
        simp only [ScheduledNode.answer, OperandCall.context, hout,
          NumCtx.run_eq_dig (digits program) (fun _ _ => rfl)]
        change ((A.value child state).1.elim (fun _ => zeroDig) id, (A.value child state).2) = _
        cases hdest : operand.node.val.leaf? with
        | none =>
          have he : target.1 = .expression ⟨program, operand.node⟩ := by
            simp only [target, expressionTarget, hdest, Option.elim_none]
          rw [evaluate program operand.node he hdest hreads id]
          rfl
        | some label =>
          rw [expressionNode_eq_leaf program operand.node hdest, NumCtx.dig_leaf]
          have ht : target = expressionLeaf program label := by
            simp only [target, expressionTarget, hdest, Option.elim_some]
          have hspec := expressionLeaf_operand x floor positions capacity K count y program label
            operand.place
          dsimp only at hspec
          rw [← ht] at hspec
          have hv : A.value child state = (.inr (digits program label operand.place), state) := by
            by_cases he : ∃ sub, target.1 = .expression sub
            · obtain ⟨⟨sub, next⟩, he⟩ := he
              rw [he] at hspec
              obtain ⟨hneed, hnext, hdigit⟩ := hspec
              change NumCtx.dig (digits sub) ⟨next.val, operand.place, 0⟩ =
                digits program label operand.place at hdigit
              rw [← hdigit]
              exact evaluate sub next he hnext
                (fun h => hreads (.nested label ((congrArg Prod.fst ht).symm.trans he) h)) hneed
            · have hatom : (target.1 = .input → program.needsCandidate = true) ∧
                  rowOperandDigit x floor positions capacity K count y target.1 target.2
                    operand.place = some (digits program label operand.place) := by
                cases h : target.1 <;> simp only [h] at hspec ⊢
                all_goals first | exact hspec | exact (he ⟨_, h⟩).elim
              by_cases hz : target.1 = .zero
              · have hd : digits program label operand.place = zeroDig := by
                  rw [hz] at hatom
                  exact (Option.some.inj hatom.2).symm
                have hrq : expressionAsk (K := K) program (some operand) =
                    .inr (.inr (.inl .zero, childCall)) := by
                  change (.inr (.inr (.inl target.1, childCall)) : Route K) = _
                  rw [hz]
                rw [hd]
                exact arithmetic_zero_value F m l K N b ηBits rounds p widths hw hwidth init hinit
                  depth hN hdepth henv hgroup hkind read hread (hoperand := hoperand)
                  rate A (frame :: waiting) _ state hc hstate (.inr ⟨_, hrq⟩)
              · have hused : program.Reads target.1 :=
                  (congrArg Prod.fst ht).symm ▸ RowExprProgram.Reads.leaf label
                exact hreadAtom target.1 childCall (frame :: waiting) _
                  (hreads hused) hc hrow' (hvalid ∘ hatom.1) hbound hz hatom.2
          rw [hv]
          rfl
  intro node call index waiting q i tag
  exact run (A.rank i) root node call index waiting (fun h => h) rfl


private theorem saved_child_occurs
    {sys : ProcSystem encA (encParameters m K) (encRoute K) (encReply K) encState} {a : α}
    (A : sys.Meaning a) {q : Route K} {waiting : List sys.Frame} {tag : sys.κ}
    {z : (sys.proc tag).Z} {req : Route K}
    (hi : A.Occurs (sys.par ((q, waiting), a)))
    (hk : A.kind (sys.par ((q, waiting), a)) = some tag)
    (hs : (sys.proc tag).Saves (sys.par ((q, waiting), a)) z req) :
    let child := sys.par ((req, (q, some ⟨tag, z⟩) :: waiting), a)
    A.step (sys.par ((q, waiting), a)) req = child ∧ A.Occurs child := by
  intro child
  have he : child = A.step (sys.par ((q, waiting), a)) req :=
    A.par_cons req (q, some ⟨tag, z⟩) waiting
  exact ⟨he.symm, he.symm ▸ (hi.call hk hs).1⟩

private theorem system_rankOperand_value (rate : ℕ) {a : α} {ι : Type}
    (threshold : Bool) (place : ℕ) (x : RetentionInputDigits ι) (positions : ℕ → Option ι)
    (r : Row m) (state : ℕ × VertexMemory) :
    let sys := system (P) l N rate readOperand hoperand
    let index := r.query.ordinal
    let q : Route K := rankOperandRoute threshold index place
    ∀ (A : sys.Meaning a) (waiting : List sys.Frame),
      let i := sys.par ((q, waiting), a)
      A.Inv state → A.Occurs i → i.forward.context.row = some r →
      r.query.validCandidate m l K N = true →
      rankReadBound m l N rate threshold 0 place r.slack →
      (∀ stack : List sys.Frame,
        let child := sys.par ((rankRepresentative K, stack), a)
        A.Occurs child → child.forward.context.row = some r →
        A.value child state = (.inl (.inr (.inr (positions index).isSome)), state)) →
      (∀ {y}, positions index = some y → ∀ (read : RowSignalRead) (stack : List sys.Frame),
        let child := sys.par ((.inr (.inr (.inl .input, read)), stack), a)
        A.Occurs child → child.forward.context.row = some r →
        read.place + descriptorSumWidth m l N r.slack + 8 ≤ rate * r.slack →
        A.value child state = (.inr (x.entry y read.signal read.place), state)) →
      A.value i state = (.inr (x.groupRankOperand threshold positions index place), state) := by
  intro sys index q A waiting i hstate hi hrow hvalid hplace hrep hinput
  let tag := rankOperandKind (P) (hread := hoperand) l N rate threshold
  have hk : A.kind i = some tag := (A.kind_eq q waiting hi.1).symm.trans rfl
  let digit := x.groupRankOperand threshold positions index place
  have hmask : (if (positions index).isSome then digit else zeroDig) = digit := by
    cases hp : positions index
    · cases threshold <;> simp [digit, RetentionInputDigits.groupRankOperand,
        RetentionInputDigits.rankOperand, RetentionInputDigits.firstRankOperand, hp]
    · rfl
  apply A.value_eq_of_runsTo hi hk hstate
  change (sys.proc tag).RunsTo i (fun req => A.value (A.step i req))
    ((sys.proc tag).start i, none) state (.inr digit, state)
  rw [← hmask]
  refine system_rankOperand_runsTo (P) (hread := hoperand) l N rate threshold index ⟨0, place⟩
    a waiting state (fun req => A.value (A.step i req)) (positions index).isSome digit
    hrow hplace hvalid ?_ ?_ ?_
  · intro z hs
    obtain ⟨he, hc⟩ := saved_child_occurs (m := m) (K := K) A hi hk hs
    rw [he]
    exact hrep _ hc hrow
  · intro z hs
    obtain ⟨he, hc⟩ := saved_child_occurs (m := m) (K := K) A hi hk hs
    rw [he]
    have h := arithmetic_zero_value F m l K N b ηBits rounds p widths hw hwidth init hinit
      depth hN hdepth henv hgroup hkind read hread (hoperand := hoperand)
      rate A _ _ state hc hstate (.inl rfl)
    exact congrArg Prod.snd h
  · intro hp z hs
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hp
    obtain ⟨he, hc⟩ := saved_child_occurs (m := m) (K := K) A hi hk hs
    rw [he]
    cases threshold with
    | false =>
        have hb : place + descriptorSumWidth m l N r.slack + 8 ≤ rate * r.slack := by
          simpa only [rankReadBound, rankSizeReserve, Bool.false_eq_true, ↓reduceIte,
            Nat.add_zero, Nat.add_assoc] using hplace
        have h := hinput hy ⟨0, place⟩ _ hc hrow hb
        rw [show rankDigitRoute (K := K) false place =
          .inr (.inr (.inl .input, ⟨0, place⟩)) from rfl]
        simpa only [digit, RetentionInputDigits.groupRankOperand, Bool.false_eq_true, ↓reduceIte,
          RetentionInputDigits.firstRankOperand, hy, Option.elim_some] using h
    | true =>
        let size := RowExprProgram.size false
        have hb : place + size.root.2.val.depth * gapBound size.expr +
            (descriptorSumWidth m l N r.slack + 8 + size.reserve) ≤ rate * r.slack := by
          change place + 0 + size.root.2.val.depth * gapBound size.expr +
            (descriptorSumWidth m l N r.slack + 8) ≤ rate * r.slack at hplace
          simpa only [Nat.add_zero, size, RowExprProgram.reserve] using hplace
        have h := system_rowArithmetic_value F m l K N b ηBits rounds p widths hw hwidth init hinit
          depth hN hdepth henv hgroup hkind read hread (hoperand := hoperand)
          rate x positions y r state size A hstate (by
            intro mode operand stack result arg hused ha hrow' _ hbudget _ hresult
            have hok := hused.size_eq_input
            subst mode
            have heq : x.entry y operand.signal operand.place = result := Option.some.inj hresult
            rw [← heq]
            exact hinput hy operand stack ha hrow' (by
              simpa only [RowReadKind.reserve, Nat.add_zero, Nat.add_assoc] using hbudget))
          size.root.2 ⟨0, place⟩ none _ hc rfl hrow size.root_nonleaf (fun _ => hvalid) hb
        rw [show rankDigitRoute (K := K) true place =
          expressionRoute size size.root.2 ⟨0, place⟩ none from rfl]
        have hdigit : digit = NumCtx.dig (x.entry y) ⟨size.root.2.val, place, 0⟩ := by
          simp only [digit, RetentionInputDigits.groupRankOperand, ↓reduceIte,
            RetentionInputDigits.rankOperand, hy, Option.elim_some]
          rfl
        rw [hdigit]
        exact h

/-- The shared-stack rank scan returns the normalized rank of the canonical guarded
streams. The scan installs each raw index before its representative and input reads.
An absent representative contributes zero and needs no input read. -/
theorem system_groupRank_value (rate : ℕ) {a : α} {ι : Type}
    (threshold : Bool) (call : RowSignalRead) (x : RetentionInputDigits ι)
    (positions : ℕ → Option ι) (r : Row m) (state : ℕ × VertexMemory)
    (hnorm : ∀ y i, |streamVal (fun t => (x.entry y i t).val)| ≤ 1) :
    let sys := system (P) l N rate readOperand hoperand
    let q : Route K := .inr (.inr (.inl (.groupRank threshold), call))
    let par := descriptorGroupRankParams m l K N threshold r.query call.place
    ∀ (A : sys.Meaning a) (waiting : List sys.Frame),
      let i := sys.par ((q, waiting), a)
      A.Inv state → A.Occurs i → i.forward.context.row = some r →
      r.query.producingGroup < groups r.query.budget →
      rankReadBound m l N rate threshold 4 call.place r.slack →
      (∀ (index : ℕ) (stack : List sys.Frame),
        let target := {r with query := {r.query with ordinal := index}}
        let child := sys.par ((.inl (.inl (.retention (.inl ()))), stack), a)
        A.Occurs child → child.forward.context.row = some target →
        target.query.validCandidate m l K N = true →
        A.value child state = (.inl (.inr (.inr (positions index).isSome)), state)) →
      (∀ (index : ℕ) {y}, positions index = some y →
        ∀ (read : RowSignalRead) (stack : List sys.Frame),
          let target := {r with query := {r.query with ordinal := index}}
          let child := sys.par ((.inr (.inr (.inl .input, read)), stack), a)
          A.Occurs child → child.forward.context.row = some target →
          target.query.validCandidate m l K N = true →
          read.place + descriptorSumWidth m l N r.slack + 8 ≤ rate * r.slack →
          A.value child state = (.inr (x.entry y read.signal read.place), state)) →
      A.value i state =
        (.inr (rankDigits par.rank par.count (x.groupRankOperand threshold positions) call.place),
          state) := by
  intro sys q par A waiting i hstate hi hrow hrowGroup hplace hrep hinput
  let tag := groupRankKind (P) (hread := hoperand) l N rate threshold
  have hk : A.kind i = some tag := (A.kind_eq q waiting hi.1).symm.trans rfl
  have hv : |Finset.kthLargest par.rank (Finset.range par.count) (fun c =>
      streamVal (fun t => (x.groupRankOperand threshold positions c t).val))| ≤ 1 := by
    rw [abs_of_nonneg Finset.kthLargest_nonneg]
    exact Finset.kthLargest_le (by norm_num) fun c _ =>
      (abs_le.mp (x.groupRankOperand_norm hnorm threshold positions c)).2
  apply A.value_eq_of_runsTo hi hk hstate
  refine system_groupRank_runsTo (P) (hread := hoperand) l N rate threshold call a waiting
    state (fun q' => A.value (A.step i q')) (x.groupRankOperand threshold positions)
    hrow hplace hrowGroup hv ?_ ?_
  · intro z index place hs
    obtain ⟨he, hc⟩ := saved_child_occurs (m := m) (K := K) A hi hk hs
    rw [he]
    obtain ⟨ht, hvalid, htPlace⟩ :=
      system_groupRank_operand_replay F m l K N b ηBits rounds p widths hw hwidth init hinit
        depth hN hdepth henv hgroup hkind read hread (hoperand := hoperand)
        rate threshold call index place a waiting z hrow hrowGroup hs
    let target : Row m := {r with query := {r.query with ordinal := index}}
    exact system_rankOperand_value F m l K N b ηBits rounds p widths hw hwidth init hinit
      depth hN hdepth henv hgroup hkind read hread (hoperand := hoperand)
      rate threshold place x positions target state A ((q, some ⟨tag, z⟩) :: waiting)
      hstate hc ht hvalid htPlace
      (fun stack hc ht => hrep index stack hc ht hvalid)
      (fun hy read stack hc ht hb => hinput index hy read stack hc ht hvalid hb)
  · intro z hs
    obtain ⟨he, hc⟩ := saved_child_occurs (m := m) (K := K) A hi hk hs
    rw [he]
    exact arithmetic_zero_value F m l K N b ηBits rounds p widths hw hwidth init hinit
      depth hN hdepth henv hgroup hkind read hread (hoperand := hoperand)
      rate A _ _ state hc hstate (.inl rfl)


private theorem rowRead_child_context (rate : ℕ) (increment : Bool) (index : Option ℕ)
    (call : RowSignalRead) (req : Route K) (hreq : req.replay = none) {a : α} :
    let sys := system (P) l N rate readOperand hoperand
    let route : Route K := rowReadRoute increment index call
    ∀ (waiting : List sys.Frame) (saved : sys.Frame), saved.1 = route →
      (sys.par ((req, saved :: waiting), a)).forward.context =
        (sys.par ((route, waiting), a)).forward.context := by
  intro sys route waiting saved he
  rcases saved with ⟨parent, z⟩
  change parent = route at he
  subst parent
  change ((P).par (project (P) l N rate (req, (route, z) :: waiting), a)).context =
      ((P).par (project (P) l N rate (route, waiting), a)).context
  simp only [project, hreq, Option.getD_none]
  cases increment <;> cases index <;> rfl

private theorem system_increment_value (rate : ℕ) {a : α}
    (call : RowSignalRead) (term : ℕ → ℕ → Dig)
    (r : Row m) (state : ℕ × VertexMemory)
    (hnorm : |∑ i ∈ Finset.range (descCount m l N r.slack),
      streamVal (fun t => (term i t).val)| ≤ 1) :
    let sys := system (P) l N rate readOperand hoperand
    let q : Route K := rowReadRoute true none call
    ∀ (A : sys.Meaning a) (waiting : List sys.Frame),
      let i := sys.par ((q, waiting), a)
      A.Inv state → A.Occurs i → i.forward.context.row = some r →
      r.query.validCandidate m l K N = true →
      call.place + descriptorSumWidth m l N r.slack + 4 ≤ rate * r.slack →
      (∀ j < descCount m l N r.slack, ∀ t ≤ rate * r.slack, ∀ stack : List sys.Frame,
        let child := sys.par ((.inr (.inl ⟨call.signal, j, t⟩), stack), a)
        A.Occurs child → child.forward.context.row = some r →
        A.value child state = (.inr (term j t), state)) →
      A.value i state =
        (.inr (descriptorIncrementDigit m l N r.slack term call.place), state) := by
  intro sys q A waiting i hstate hi hrow hvalid hplace hterm
  let tag := groupKind (P) (hread := hoperand) l N rate true
  have hk : A.kind i = some tag := (A.kind_eq q waiting hi.1).symm.trans rfl
  apply A.value_eq_of_runsTo hi hk hstate
  refine system_increment_runsTo (P) (hread := hoperand) l N rate call a waiting state
    (fun req => A.value (A.step i req)) term hrow hvalid hplace hnorm ?_ ?_
  · intro z j t hj ht hs
    obtain ⟨he, hc⟩ := saved_child_occurs (m := m) (K := K) A hi hk hs
    rw [he]
    have hcontext :=
      rowRead_child_context F m l K N b ηBits rounds p widths hw hwidth init hinit depth
        hN hdepth henv hgroup hkind read hread (hoperand := hoperand)
        rate true none call (.inr (.inl ⟨call.signal, j, t⟩)) rfl (a := a) waiting
        (q, some ⟨tag, z⟩) rfl
    exact hterm j hj t (ht.trans hplace) _ hc ((congrArg Context.row hcontext).trans hrow)
  · intro z hs
    obtain ⟨he, hc⟩ := saved_child_occurs (m := m) (K := K) A hi hk hs
    rw [he]
    exact arithmetic_zero_value F m l K N b ηBits rounds p widths hw hwidth init hinit
      depth hN hdepth henv hgroup hkind read hread (hoperand := hoperand)
      rate A _ _ state hc hstate (.inl rfl)

/-- The input evaluator reads the preceding clamped digit when the group is positive and
sums the current numbered contributions at the same raw candidate. The normalized operands
produce the canonical input digit, with both shared registers restored. -/
theorem system_rowInput_value (rate : ℕ) {a : α} (index : Option ℕ)
    (call : RowSignalRead) (previous : ℕ → Dig) (term : ℕ → ℕ → Dig)
    (r : Row m) (state : ℕ × VertexMemory)
    (hprevNorm : 0 < r.query.producingGroup → |streamVal fun t => (previous t).val| ≤ 1)
    (htermNorm : |∑ i ∈ Finset.range (descCount m l N r.slack),
      streamVal (fun t => (term i t).val)| ≤ 1) :
    let sys := system (P) l N rate readOperand hoperand
    let q : Route K := rowReadRoute false index call
    let increment := descriptorIncrementDigit m l N r.slack term
    ∀ (A : sys.Meaning a) (waiting : List sys.Frame),
      let i := sys.par ((q, waiting), a)
      A.Inv state → A.Occurs i → i.forward.context.row = some r →
      r.query.validCandidate m l K N = true →
      call.place + descriptorSumWidth m l N r.slack + 8 ≤ rate * r.slack →
      (∀ t ≤ rate * r.slack, 0 < r.query.producingGroup → ∀ stack : List sys.Frame,
        let child := sys.par
          ((.inr (.inr (.inl .previousEntry, ⟨call.signal, t⟩)), stack), a)
        A.Occurs child → child.forward.context.row = some r →
        A.value child state = (.inr (previous t), state)) →
      (∀ j < descCount m l N r.slack, ∀ t ≤ rate * r.slack, ∀ stack : List sys.Frame,
        let child := sys.par ((.inr (.inl ⟨call.signal, j, t⟩), stack), a)
        A.Occurs child → child.forward.context.row = some r →
        A.value child state = (.inr (term j t), state)) →
      A.value i state = (.inr (retentionInputDigit (decide (r.query.producingGroup = 0))
        r.slack previous increment call.place), state) := by
  intro sys q increment A waiting i hstate hi hrow hvalid hplace hprev hterm
  let tag := groupKind (P) (hread := hoperand) l N rate false
  have hk : A.kind i = some tag := (A.kind_eq q waiting hi.1).symm.trans (by
    cases index <;> rfl)
  have hnorm : |streamVal fun t => (increment t).val| ≤ 1 := by
    simpa only [increment, descriptorIncrementDigit_sum m l N r.slack term htermNorm]
      using htermNorm
  have childContext (req : Route K) (hreq : req.replay = none) (z : (sys.proc tag).Z) :
      (sys.par ((req, (q, some ⟨tag, z⟩) :: waiting), a)).forward.context.row = some r := by
    have h := rowRead_child_context F m l K N b ηBits rounds p widths hw hwidth init hinit depth
      hN hdepth henv hgroup hkind read hread (hoperand := hoperand)
      rate false index call req hreq (a := a) waiting (q, some ⟨tag, z⟩) rfl
    exact (congrArg Context.row h).trans hrow
  apply A.value_eq_of_runsTo hi hk hstate
  refine system_rowInput_runsTo (P) (hread := hoperand) l N rate index call a waiting state
    (fun req => A.value (A.step i req)) previous increment hrow hvalid hplace
    hprevNorm hnorm ?_ ?_ ?_
  · intro z t hg ht hs
    obtain ⟨he, hc⟩ := saved_child_occurs (m := m) (K := K) A hi hk hs
    rw [he]
    exact hprev t (by omega) hg _ hc (childContext _ rfl z)
  · intro z t ht hs
    obtain ⟨he, hc⟩ := saved_child_occurs (m := m) (K := K) A hi hk hs
    rw [he]
    exact system_increment_value F m l K N b ηBits rounds p widths hw hwidth init hinit
      depth hN hdepth henv hgroup hkind read hread (hoperand := hoperand)
      rate ⟨call.signal, t⟩ term r state htermNorm A ((q, some ⟨tag, z⟩) :: waiting)
      hstate hc (childContext _ rfl z) hvalid
      (by change t + descriptorSumWidth m l N r.slack + 4 ≤ rate * r.slack; omega) hterm
  · intro z hs
    obtain ⟨he, hc⟩ := saved_child_occurs (m := m) (K := K) A hi hk hs
    rw [he]
    exact arithmetic_zero_value F m l K N b ηBits rounds p widths hw hwidth init hinit
      depth hN hdepth henv hgroup hkind read hread (hoperand := hoperand)
      rate A _ _ state hc hstate (.inl rfl)


open Classical in
private noncomputable def oracleWithAnswers {Q β σ : Type}
    (state : σ) (oracle : Q → σ → β × σ) (answer : Q → Option (β × σ))
    (q : Q) (s : σ) : β × σ :=
  if s = state then (answer q).getD (oracle q s) else oracle q s

private noncomputable abbrev oracleWithRestoringAnswers {Q β σ : Type} (state : σ)
    (oracle : Q → σ → β × σ) (answer : Q → Option β) :=
  oracleWithAnswers state oracle (fun q => (answer q).map (·, state))

private theorem value_eq_of_answers
    {sys : ProcSystem encA (encParameters m K) (encRoute K) (encReply K) encState} {a : α}
    (A : sys.Meaning a) {i : Parameters m K} {tag : sys.κ} {state : ℕ × VertexMemory}
    {result : Reply K × ℕ × VertexMemory}
    (answer : Route K → Option (Reply K × ℕ × VertexMemory))
    (hi : A.Occurs i) (hk : A.kind i = some tag) (hstate : A.Inv state)
    (hrun : (sys.proc tag).RunsTo i
      (oracleWithAnswers state (fun q => A.value (A.step i q)) answer)
      ((sys.proc tag).start i, none) state result)
    (hread : ∀ {z q}, (sys.proc tag).Saves i z q →
      (answer q).elim True (fun reply => A.value (A.step i q) state = reply)) :
    A.value i state = result := by
  apply A.value_eq_of_runsTo hi hk hstate
  refine (hrun.congr (Inv := A.Inv) ?_ hstate).1
  intro z req live hs hlive
  have hInv := A.value_inv (hi.call hk hs).1 hlive
  have he : oracleWithAnswers state (fun q => A.value (A.step i q)) answer req live =
      A.value (A.step i req) live := by
    by_cases h : live = state
    · subst live
      cases ha : answer req with
      | none => simp only [oracleWithAnswers, ↓reduceIte, ha, Option.getD_none]
      | some reply =>
        simp only [oracleWithAnswers, ↓reduceIte, ha, Option.getD_some]
        exact (show A.value (A.step i req) state = reply from by
          simpa only [ha, Option.elim_some] using hread hs).symm
    · simp only [oracleWithAnswers, h, ↓reduceIte]
  exact ⟨he, he.symm ▸ hInv⟩

private theorem value_eq_of_restoring_answers
    {sys : ProcSystem encA (encParameters m K) (encRoute K) (encReply K) encState} {a : α}
    (A : sys.Meaning a) {i : Parameters m K} {tag : sys.κ} {state : ℕ × VertexMemory}
    {result : Reply K × ℕ × VertexMemory} (answer : Route K → Option (Reply K))
    (hi : A.Occurs i) (hk : A.kind i = some tag) (hstate : A.Inv state)
    (hrun : (sys.proc tag).RunsTo i
      (oracleWithRestoringAnswers state (fun q => A.value (A.step i q)) answer)
      ((sys.proc tag).start i, none) state result)
    (hread : ∀ {z q}, (sys.proc tag).Saves i z q →
      (answer q).elim True (fun reply => A.value (A.step i q) state = (reply, state))) :
    A.value i state = result := by
  refine value_eq_of_answers (m := m) (K := K) A
    (fun q => (answer q).map (·, state)) hi hk hstate hrun ?_
  intro z q hs
  cases h : answer q with
  | none => simp only [Option.map_none, Option.elim_none]
  | some reply =>
    simpa only [h, Option.map_some, Option.elim_some] using hread hs

private theorem forward_noop_value (rate : ℕ) {a : α} (q : Request K)
    (hkind : ForwardTerminal.kind m q = none) (hexact : exactMode m q = none)
    (hnoop : q.isNoop) :
    let sys := system (P) l N rate readOperand hoperand
    ∀ (A : sys.Meaning a) (waiting : List sys.Frame) (state : ℕ × VertexMemory),
      let route : Route K := .inl (.inl q)
      let i := sys.par ((route, waiting), a)
      A.Occurs i → A.Inv state → A.value i state = (.inl (.inr (.inr false)), state) := by
  intro sys A waiting state route i hi hs
  have hk : sys.kind route = none := by
    change (ForwardTerminal.kind m q).map Sum.inl = none
    rw [hkind]
    rfl
  rw [A.value_leaf ((A.kind_eq route waiting hi.1).symm.trans hk),
    ← A.leaf_eq route waiting state hi.1 hk hs]
  change (P).leaf (((q, waiting.filterMap (projectFrame (P) l N rate)), state), a) = _
  rcases state with ⟨cursor, memory⟩
  simp only [ForwardTerminal.system, hexact, hnoop, ↓reduceIte, terminal]

/-- An ordinal scan reads retention values on the shared stack. The evaluator's
kept-list no-op supplies the restoring idle reply between candidate tests. -/
theorem system_ordinalRetention_run (rate : ℕ) {a : α} (q : KeptVisitInput)
    (keep : ℕ → Bool) (state : ℕ × VertexMemory) :
    let sys := system (P) l N rate readOperand hoperand
    ∀ (A : sys.Meaning a) (waiting : Route K → List sys.Frame),
      let invocation (r : Route K) := sys.par ((r, waiting r), a)
      A.Inv state →
      A.Occurs (invocation (keepProbe none)) →
      (∀ i < descriptorCandidateCount m l K N (groups q.budget) q.producingGroup,
        A.value (invocation (keepProbe (some i))) state = (.inl (.inr (.inr (keep i))), state)) →
      ((ordinalRetentionProc m l K N).script q).run
          (fun r => A.value (invocation r)) state =
        (if q.validCandidate m l K N then Proc.trueOrdinal keep q.ordinal else none, state) := by
  intro sys A waiting invocation hstate hidle hkeep
  apply run_ordinalRetentionProc m l K N q _ state keep _ hkeep
  exact congrArg Prod.snd
    (forward_noop_value F m l K N b ηBits rounds p widths hw hwidth init hinit
      depth hN hdepth henv hgroup hkind read hread (hoperand := hoperand)
      rate (.kept (.inl none)) rfl rfl rfl A (waiting (keepProbe none)) state hidle hstate)

/-- A numbered exact visit applies the inherited action at the endpoint surviving all
pending maps. Failure leaves both registers intact, and success restores the source cursor. -/
theorem system_exactVisit_value (rate descriptor : ℕ) {a : α}
    (hkindAt : DescriptorTerminal.kindAt m descriptor = none)
    (r : Row m) (state : ℕ × VertexMemory) (endpoint : Option ℕ) :
    let sys := system (P) l N rate readOperand hoperand
    let route : Route K := .inl (.inl (.visit (.inr descriptor)))
    ∀ (A : sys.Meaning a) (waiting : List sys.Frame),
      let i := sys.par ((route, waiting), a)
      let c := i.forward.context
      A.Occurs i → A.Inv state → c.row = some r →
      DescriptorTour.exactTerminal F a p N
          ⟨r.task, c.roof, r.query.budget, r.slack, c.modulus, r.environment⟩
          r.query.ordinal state.1 =
        endpoint.elim (false, state.1) (fun y => (true, y)) →
      let resolved := endpoint.bind (i.forward.resolveEndpoint (init a) p rounds N)
      let answer := resolved.elim ((false, 0), state.2)
        (fun y => i.forward.action.runNative (widths a) y state.2)
      A.value i state = (comparisonReply answer.1, state.1, answer.2) := by
  intro sys route A waiting i c hi hs hrow hendpoint resolved answer
  have hk : sys.kind route = none := by
    change ((DescriptorTerminal.kindAt m descriptor).map Kind.visitDescriptor).map Sum.inl = _
    rw [hkindAt]
    rfl
  rw [A.value_leaf ((A.kind_eq route waiting hi.1).symm.trans hk),
    ← A.leaf_eq route waiting state hi.1 hk hs]
  let q : Request K := .visit (.inr descriptor)
  let stack : Stack m l K N b ηBits := (q, waiting.filterMap (projectFrame (P) l N rate))
  change (P).leaf ((stack, state), a) = _
  have hinv : Invocation.reconstruct p rounds init (stack, a) = i.forward := rfl
  have hc : ProcSystem.reconstruct init (fun c q => c.step p rounds N q) (stack, a) = c := rfl
  have hmod : c.modulus = (init a).modulus :=
    Context.modulus_reconstruct p rounds N init a stack.1 stack.2
  have hm : exactMode m stack.1 = some true := by
    simp only [stack, q, exactMode, hkindAt, Option.isNone_none, ↓reduceIte]
  let root : ReplayRoot m rounds depth := ⟨init a, henv a, hgroup a, hkind a⟩
  rcases state with ⟨x, memory⟩
  have hg := DescriptorTour.guardedExactTerminal_of_endpoint F a p N
    (ReplayRoot.step p (N := N) hdepth) (fun q => !q.keepsScope)
    (fun (c, q) => c.val.endpointCheck p rounds N q) (stack, root) (r.leafContext c)
    r.query.ordinal x hendpoint
  have hsScan (y : ℕ) :
      DescEndpointMap.scanStack (ReplayRoot.step p (N := N) hdepth) (fun q => !q.keepsScope)
          (fun (c, q) => c.val.endpointCheck p rounds N q) (stack, root)
          (r.leafContext c).modulus y =
        i.forward.resolveEndpoint (init a) p rounds N y := by
    change DescEndpointMap.scanStack _ _ _ (stack, root) c.modulus y = _
    rw [hmod, ← hinv, Invocation.resolveEndpoint_reconstruct p rounds init a stack y]
    exact ReplayRoot.scanStack_val p hdepth root stack.1 stack.2 y
  have hsBind :
      endpoint.bind (DescEndpointMap.scanStack (ReplayRoot.step p (N := N) hdepth)
        (fun q => !q.keepsScope) (fun (c, q) => c.val.endpointCheck p rounds N q)
        (stack, root) (r.leafContext c).modulus) = resolved :=
    congrArg (endpoint.bind) (funext hsScan)
  have he : exactLeaf F m l K N b ηBits rounds depth p init hdepth henv hgroup hkind
      ((stack, x), a) = resolved.elim (terminal false, x) (fun y => (terminal true, y)) := by
    simp only [exactLeaf, hm, Option.isSome_some, ↓reduceIte, hc, hrow, Option.elim_some]
    change (terminal (K := K) (DescriptorTour.guardedExactTerminal F a p N _ _ _
        (stack, root) (r.leafContext c) r.query.ordinal x).1,
      (DescriptorTour.guardedExactTerminal F a p N _ _ _
        (stack, root) (r.leafContext c) r.query.ordinal x).2) = _
    rw [hg, hsBind]
    cases resolved <;> rfl
  have ha : scopeAction stack = i.forward.action := rfl
  simp only [ForwardTerminal.system, hm, exactVisitLeaf, he, ha, answer]
  cases resolved <;> rfl


private theorem forward_child_invocation (rate : ℕ) {a : α} (caller req : Request K)
    (hreplay : (forwardRoute req).replay = some req) :
    let sys := system (P) l N rate readOperand hoperand
    ∀ (waiting : List sys.Frame) (saved : sys.Frame), saved.1 = .inl (.inl caller) →
      (sys.par ((forwardRoute req, saved :: waiting), a)).forward =
        (sys.par ((.inl (.inl caller), waiting), a)).forward.step p rounds N req := by
  intro sys waiting saved hs
  rcases saved with ⟨route, z⟩
  change route = .inl (.inl caller) at hs
  subst route
  change Invocation.reconstruct p rounds init
    (((forwardRoute req).replay.getD (.row .enter),
      (caller, none) :: waiting.filterMap (projectFrame (P) l N rate)), a) = _
  rw [hreplay]
  exact Invocation.reconstruct_cons p rounds init a req (caller, none) _

private theorem forward_child_resolve (rate : ℕ) {a : α} (caller req : Request K)
    (hreplay : (forwardRoute req).replay = some req) (hscope : req.keepsScope = true)
    (hcheck : ∀ c : Context m, c.endpointCheck p rounds N req = none) :
    let sys := system (P) l N rate readOperand hoperand
    ∀ (waiting : List sys.Frame) (saved : sys.Frame), saved.1 = .inl (.inl caller) →
      ∀ y < (init a).modulus,
        (sys.par ((forwardRoute req, saved :: waiting), a)).forward.resolveEndpoint
            (init a) p rounds N y =
          (sys.par ((.inl (.inl caller), waiting), a)).forward.resolveEndpoint
            (init a) p rounds N y := by
  intro sys waiting saved hs y hy
  rcases saved with ⟨route, z⟩
  change route = .inl (.inl caller) at hs
  subst route
  let older := waiting.filterMap (projectFrame (P) l N rate)
  change (Invocation.reconstruct p rounds init
      (((forwardRoute req).replay.getD (.row .enter), (caller, none) :: older),
        a)).resolveEndpoint (init a) p rounds N y =
    (Invocation.reconstruct p rounds init ((caller, older), a)).resolveEndpoint
      (init a) p rounds N y
  simp only [hreplay, Option.getD_some]
  rw [Invocation.resolveEndpoint_reconstruct_cons p rounds init a req
    (caller, none) older y hscope]
  simp [Option.filter_some, hy, hcheck]

private theorem Invocation.row_in_base {i : Invocation m K} {r : Row m}
    (hrow : i.context.row = some r) :
    ∃ b c, i.base.row = some b ∧ r = {b with query := {b.query with ordinal := c}} := by
  cases hside : i.request.comparisonSide with
  | none =>
    exact ⟨r, r.query.ordinal, by simpa only [Invocation.context, hside] using hrow, rfl⟩
  | some side =>
    cases hpair : i.pair with
    | none => simp [Invocation.context, hside, hpair] at hrow
    | some pair =>
      obtain ⟨current, earlier⟩ := pair
      cases hb : i.base.row with
      | none => simp [Invocation.context, hside, hpair, Context.replayKept, hb] at hrow
      | some b =>
        have htarget : r = {b with query :=
            {b.query with ordinal := if side then current else earlier}} := by
          simp only [Invocation.context, hside, hpair, Context.replayKept, hb, Option.bind_some,
            Row.kept, earlierList, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            keptMotionContext_raw, Option.some.injEq] at hrow
          exact hrow.symm
        exact ⟨b, if side then current else earlier, rfl, htarget⟩

private theorem Invocation.row_after_visit {i : Invocation m K} {r : Row m}
    (hrow : i.context.row = some r) (next : ℕ ⊕ ℕ)
    (hpos : next.elim (fun _ => 0 < r.query.producingGroup) (fun _ => True)) :
    (i.step p rounds N (.visit next)).context.row =
      some {r with query := keptMotionContext r.query (.inr next)} := by
  obtain ⟨b, c, hb, he⟩ := Invocation.row_in_base (m := m) (K := K) (i := i) hrow
  subst r
  change (i.base.replayKept (.inr next)).row = _
  cases next with
  | inl ordinal =>
    change 0 < b.query.producingGroup at hpos
    simp [Context.replayKept, hb, Row.kept, earlierList, hpos.ne', keptMotionContext]
  | inr descriptor =>
    simp [Context.replayKept, hb, Row.kept, earlierList, keptMotionContext]

/-- Dispatch a raw candidate to its preceding-list or descriptor route. Both routes keep the
current endpoint action, including a comparison phase. An invalid index returns absence. -/
theorem system_candidateVisit_value (rate : ℕ) {a : α} (q : Request K)
    (hrequest : ForwardTerminal.kind m q = some Kind.visitCandidate) (r : Row m)
    (state : ℕ × VertexMemory) (result : (Bool × ZMod 2) × ℕ × VertexMemory) :
    let sys := system (P) l N rate readOperand hoperand
    let route : Route K := .inl (.inl q)
    let selected := descriptorCandidateRoute K (groups r.query.budget)
      r.query.producingGroup r.query.ordinal
    ∀ (A : sys.Meaning a) (waiting : List sys.Frame),
      let i := sys.par ((route, waiting), a)
      A.Inv state → A.Occurs i → i.forward.context.row = some r →
      (r.query.validCandidate m l K N = true → ∀ stack : List sys.Frame,
        let child := sys.par ((.inl (.inl (.visit selected)), stack), a)
        let target := {r with query := keptMotionContext r.query (.inr selected)}
        A.Occurs child → child.forward.context.row = some target →
        child.forward.action = i.forward.action →
        (∀ y < (init a).modulus, child.forward.resolveEndpoint (init a) p rounds N y =
          i.forward.resolveEndpoint (init a) p rounds N y) →
        A.value child state = (comparisonReply result.1, result.2)) →
      let answer := if r.query.validCandidate m l K N then result else ((false, 0), state)
      A.value i state = (comparisonReply answer.1, answer.2) := by
  intro sys route selected A waiting i hstate hi hrow hvisit answer
  let tag := forwardKind (P) (hread := hoperand) l N rate Kind.visitCandidate
  have hk : A.kind i = some tag := (A.kind_eq route waiting hi.1).symm.trans (by
    change (ForwardTerminal.kind m q).map Sum.inl = some tag
    rw [hrequest]
    rfl)
  let oracle (req : Route K) := A.value (A.step i req)
  let readVisit (next : ℕ ⊕ ℕ) (s : ℕ × VertexMemory) :=
    let out := oracle (.inl (.inl (.visit next))) s
    (comparisonAnswer out.1, out.2)
  have hquery : i.forward.context.query = some r.query := congrArg (Option.map Row.query) hrow
  have hrun := candidateVisit_runs (m := m) (l := l) (K := K) (N := N) (b := b) (ηBits := ηBits)
    hquery (fun req => oracle (forwardRoute req)) readVisit (fun _ _ => rfl) state
  have hlift := system_forward_runsTo (P) (hread := hoperand) l N rate Kind.visitCandidate
    (RawProc.RunsTo.comap (invocationContext_inSpace m K) hrun)
  let outcome := if r.query.validCandidate m l K N then readVisit selected state
    else ((false, 0), state)
  have heq : outcome = answer := by
    by_cases hv : r.query.validCandidate m l K N = true
    · let z := (descriptorCandidateRouteProc m l K N).start r.query
      have hs : (descriptorCandidateRouteProc m l K N).Saves r.query z selected :=
        (descriptorCandidateRouteProc_saves_iff m l K N).mpr ⟨hv, rfl⟩
      have hs' : (sys.proc tag).Saves i z (.inl (.inl (.visit selected))) := by
        change ∃ reqF, (controller m l K N b ηBits .visitCandidate).Saves
          i.forward.context z reqF ∧ .inl (.inl (.visit selected)) = forwardRoute reqF
        refine ⟨.visit selected, ?_, rfl⟩
        change (if i.forward.context.query.isSome then
          ∃ next, (descriptorCandidateRouteProc m l K N).Saves
            (i.forward.context.query.getD ⟨0, 0, 0⟩) z next ∧
              (Request.visit selected : Request K) = .visit next
          else False)
        simp only [hquery, Option.isSome_some, ↓reduceIte, Option.getD_some]
        exact ⟨selected, hs, rfl⟩
      obtain ⟨he, hc⟩ := saved_child_occurs (m := m) (K := K) A hi hk hs'
      have hstep := forward_child_invocation F m l K N b ηBits rounds p widths hw hwidth init hinit
        depth hN hdepth henv hgroup hkind read hread (hoperand := hoperand)
        rate q (.visit selected) rfl (a := a) waiting (route, some ⟨tag, z⟩) rfl
      have hpos : selected.elim (fun _ => 0 < r.query.producingGroup) (fun _ => True) := by
        have hb := ((descriptorCandidateRouteProc_saves m l K N).choose_spec hs).1
        cases hsRoute : selected with
        | inl ordinal =>
          rw [hsRoute] at hb
          exact hb.1
        | inr descriptor => trivial
      have htarget := congrArg (fun inv : Invocation m K => inv.context.row) hstep
      rw [Invocation.row_after_visit (m := m) (K := K) (p := p) (rounds := rounds) (N := N)
        hrow selected hpos] at htarget
      have hsAction := congrArg Invocation.action hstep
      have hsResolve := forward_child_resolve F m l K N b ηBits rounds p
        widths hw hwidth init hinit depth hN hdepth henv hgroup hkind read hread
        (hoperand := hoperand) rate q (.visit selected) rfl rfl (fun _ => rfl)
        (a := a) waiting (route, some ⟨tag, z⟩) rfl
      have hvalue := hvisit hv _ hc htarget hsAction hsResolve
      have hreadVisit : readVisit selected state = result := by
        dsimp only [readVisit, oracle]
        change (let out := A.value (A.step i (.inl (.inl (.visit selected)))) state
          (comparisonAnswer out.1, out.2)) = result
        rw [he, hvalue]
        exact Prod.ext (comparisonAnswer_reply (K := K) _) rfl
      simp only [outcome, answer, hv, ↓reduceIte, hreadVisit]
    · simp [outcome, answer, hv]
  have hactual : (sys.proc tag).RunsTo i oracle ((sys.proc tag).start i, none)
      state (comparisonReply outcome.1, outcome.2) := hlift
  rw [heq] at hactual
  exact A.value_eq_of_runsTo hi hk hstate hactual


open Classical in
/-- Scan the replayed group's retention decisions and apply the endpoint action at the
selected raw candidate. Restoring row entry uses this scan only at a positive clock.
A missing ordinal returns absence. -/
theorem system_listVisit_value (rate : ℕ) {a : α} (q : Request K) (entry : Bool)
    (hrequest : ForwardTerminal.kind m q = some (if entry then .enterVisit else .visitList))
    (retained : ℕ → Bool)
    (r : Row m) (state : ℕ × VertexMemory) (result : (Bool × ZMod 2) × ℕ × VertexMemory) :
    let sys := system (P) l N rate readOperand hoperand
    let route : Route K := .inl (.inl q)
    let count := descriptorCandidateCount m l K N (groups r.query.budget) r.query.producingGroup
    let selected := nthCand count (fun i => retained i = true) r.query.ordinal
    ∀ (A : sys.Meaning a) (waiting : List sys.Frame),
      let i := sys.par ((route, waiting), a)
      A.Inv state → A.Occurs i → i.forward.context.row = some r →
      r.query.producingGroup < groups r.query.budget → (entry → 0 < r.query.budget) →
      (∀ c < count, ∀ stack : List sys.Frame,
        let child := sys.par ((.inl (.inl (.kept (.inl (some c)))), stack), a)
        let target := {r with query := {r.query with ordinal := c}}
        A.Occurs child → child.forward.context.row = some target →
        A.value child state = (.inl (.inr (.inr (retained c))), state)) →
      (∀ c, selected = some c → ∀ stack : List sys.Frame,
        let child := sys.par ((.inl (.inl (.candidate (some (.inl c)))), stack), a)
        let target := {r with query := {r.query with ordinal := c}}
        A.Occurs child → child.forward.context.row = some target →
        child.forward.action = i.forward.action →
        (∀ y < (init a).modulus, child.forward.resolveEndpoint (init a) p rounds N y =
          i.forward.resolveEndpoint (init a) p rounds N y) →
        A.value child state = (comparisonReply result.1, result.2)) →
      let answer := selected.elim ((false, 0), state) (fun _ => result)
      A.value i state = (comparisonReply answer.1, answer.2) := by
  intro sys route count selected A waiting i hstate hi hrow hg hclock hkeep hvisit output
  let code := if entry then Kind.enterVisit else Kind.visitList
  let tag := forwardKind (P) (hread := hoperand) l N rate code
  have hk : A.kind i = some tag := (A.kind_eq route waiting hi.1).symm.trans (by
    change (ForwardTerminal.kind m q).map Sum.inl = some tag
    rw [hrequest]
    rfl)
  have hbase : i.forward.base.row = some r :=
    i.forward.context_eq_of_non_candidate (by
      change ForwardTerminal.kind m q ≠ some Kind.visitCandidate
      rw [hrequest]
      cases entry <;> decide) ▸ hrow
  let answer : Route K → Option (Reply K × ℕ × VertexMemory)
    | .inl (.inl (.kept (.inl none))) => some (.inl (.inr (.inr false)), state)
    | .inl (.inl (.kept (.inl (some c)))) => some (.inl (.inr (.inr (retained c))), state)
    | .inl (.inl (.candidate (some (.inl c)))) =>
      if selected = some c then some (comparisonReply result.1, result.2) else none
    | _ => none
  let model := oracleWithAnswers state (fun req => A.value (A.step i req)) answer
  have hquery : i.forward.context.query = some r.query := congrArg (Option.map Row.query) hrow
  have hrun := listVisit_runs (m := m) (l := l) (K := K) (N := N) (b := b) (ηBits := ηBits)
    hquery (fun req => model (forwardRoute req)) state retained
    (by simp [model, oracleWithAnswers, forwardRoute, Request.retentionDigit, answer])
    (fun c _ => by simp [model, oracleWithAnswers, forwardRoute, Request.retentionDigit, answer])
    (fun _ _ => result) (fun c hc => by
      simp [model, oracleWithAnswers, forwardRoute, Request.retentionDigit, answer,
        show selected = some c from hc])
  have hrun' : (controller m l K N b ηBits code).RunsTo i.forward.context
      (fun req => model (forwardRoute req)) ((controller m l K N b ηBits code).start
        i.forward.context, none) state (comparisonReply output.1, output.2) := by
    cases entry with
    | false => exact hrun
    | true => exact enterVisit_runs hquery (hclock rfl) hrun
  have hlift := system_forward_runsTo (P) (hread := hoperand) l N rate code
    (RawProc.RunsTo.comap (invocationContext_inSpace m K) hrun')
  refine value_eq_of_answers (m := m) (K := K) A answer hi hk hstate hlift ?_
  intro z req hs
  obtain ⟨he, hc⟩ := saved_child_occurs (m := m) (K := K) A hi hk hs
  rw [he]
  change ∃ reqF, (controller m l K N b ηBits code).Saves i.forward.context z reqF ∧
    req = forwardRoute reqF at hs
  obtain ⟨reqF, hs, rfl⟩ := hs
  have hz : (sys.proc tag).Z = (controller m l K N b ηBits .visitList).Z := by
    cases entry <;> rfl
  let frame := cast hz z
  have hsList : (controller m l K N b ηBits .visitList).Saves i.forward.context frame reqF := by
    cases entry with
    | false => exact hs
    | true =>
      change (if !decide ((i.forward.context.query.getD ⟨0, 0, 0⟩).budget = 0) then
        (controller m l K N b ηBits .visitList).Saves i.forward.context z reqF else False) at hs
      have hframe : frame = z := cast_eq hz z
      simpa only [hframe, hquery, Option.getD_some, (hclock rfl).ne', decide_false,
        Bool.not_false, ↓reduceIte] using hs
  change (if i.forward.context.query.isSome then
    ∃ sub, (descriptorKeptVisitProc m l K N).Saves (i.forward.context.query.getD ⟨0, 0, 0⟩)
      frame sub ∧ reqF = listVisitAsk sub else False) at hsList
  simp only [hquery, Option.isSome_some, ↓reduceIte, Option.getD_some] at hsList
  obtain ⟨sub, hsave, rfl⟩ := hsList
  rcases ((descriptorKeptVisitProc_saves m l K N).choose_spec hg hsave).1 with rfl |
    ⟨c, hcBound, rfl | rfl⟩
  · exact forward_noop_value F m l K N b ηBits rounds p widths hw hwidth init hinit
      depth hN hdepth henv hgroup hkind read hread (hoperand := hoperand)
      rate (.kept (.inl none)) rfl rfl rfl A _ state hc hstate
  · have ht := Context.row_rawInputStep m (K := K) (p := p) (rounds := rounds) (N := N) c hbase
    exact hkeep c hcBound _ hc ht
  · by_cases hselected : selected = some c
    · have hstep := forward_child_invocation F m l K N b ηBits rounds p widths hw hwidth init
        hinit depth hN hdepth henv hgroup hkind read hread (hoperand := hoperand)
        rate q (.candidate (some (.inl c))) rfl (a := a) waiting (route, some ⟨tag, z⟩) rfl
      have hchild := congrArg (fun inv : Invocation m K => inv.context.row) hstep
      have htarget := hchild.trans
        (Context.row_rawInputStep m (K := K) (p := p) (rounds := rounds) (N := N) c hbase)
      have haction := congrArg Invocation.action hstep
      have hresolve := forward_child_resolve F m l K N b ηBits rounds p
        widths hw hwidth init hinit depth hN hdepth henv hgroup hkind read hread
        (hoperand := hoperand) rate q (.candidate (some (.inl c))) rfl rfl
        (fun _ => rfl) (a := a) waiting (route, some ⟨tag, z⟩) rfl
      have hr := hvisit c hselected _ hc htarget haction hresolve
      simpa only [answer, forwardRoute, listVisitAsk, Request.retentionDigit, hselected,
        ↓reduceIte, Option.elim_some] using hr
    · simp only [answer, forwardRoute, listVisitAsk, Request.retentionDigit, hselected,
        ↓reduceIte, Option.elim_none]


/-- A restoring lower-row entry with zero clock returns absence without a list request.
The same guard covers a missing reconstructed row. -/
theorem system_enterVisit_value_zero (rate : ℕ) {a : α} (q : Request K)
    (hrequest : ForwardTerminal.kind m q = some Kind.enterVisit) (state : ℕ × VertexMemory) :
    let sys := system (P) l N rate readOperand hoperand
    let route : Route K := .inl (.inl q)
    ∀ (A : sys.Meaning a) (waiting : List sys.Frame),
      let i := sys.par ((route, waiting), a)
      A.Inv state → A.Occurs i →
      (i.forward.context.query.getD ⟨0, 0, 0⟩).budget = 0 →
      A.value i state = (comparisonReply (false, 0), state) := by
  intro sys route A waiting i hstate hi hzero
  let tag := forwardKind (P) (hread := hoperand) l N rate Kind.enterVisit
  have hk : A.kind i = some tag := (A.kind_eq route waiting hi.1).symm.trans (by
    change (ForwardTerminal.kind m q).map Sum.inl = some tag
    rw [hrequest]
    rfl)
  let oracle (req : Route K) := A.value (A.step i req)
  have hrun := enterVisit_runs_zero (m := m) (l := l) (K := K) (N := N) (b := b) (ηBits := ηBits)
    hzero (fun req => oracle (forwardRoute req)) state
  exact A.value_eq_of_runsTo hi hk hstate
    (system_forward_runsTo (P) (hread := hoperand) l N rate Kind.enterVisit
      (RawProc.RunsTo.comap (invocationContext_inSpace m K) hrun))

/-- A restoring terminal delegation enters the reconstructed lower row in the same endpoint
scope. Its endpoint map runs before the caller's maps. A present child spends at least the
producing group's slack from the descriptor clock. -/
theorem system_terminalVisit_target (rate descriptor : ℕ)
    (q : DescriptorTerminal.Request K) (hdelegate : q.delegatesTerminal = true)
    {a : α} (r : Row m) :
    let sys := system (P) l N rate readOperand hoperand
    let caller : Request K := .visit (.inr descriptor)
    let request := descriptorVisitAsk q
    ∀ (waiting : List sys.Frame) (saved : sys.Frame), saved.1 = .inl (.inl caller) →
      let parent := sys.par ((saved.1, waiting), a)
      let child := sys.par ((.inl (.inl request), saved :: waiting), a)
      let call := parent.forward.context.terminalRead p rounds N q
      parent.forward.context.row = some r →
      child.forward.context.row = call.map (Row.ofCall ∘ Desc.TerminalReadCall.row) ∧
        child.forward.action = parent.forward.action ∧
        child.forward.waiting = caller :: parent.forward.waiting ∧
        (∀ y, child.forward.resolveEndpoint (init a) p rounds N y =
          (((some y).filter (· < (init a).modulus)).bind fun z =>
            call.elim (some z) (fun d => d.endpoint.resolve z)).bind
              (parent.forward.resolveEndpoint (init a) p rounds N)) ∧
        ∀ {target}, call = some target → target.row.clock + r.slack ≤ r.query.budget := by
  intro sys caller request waiting saved hs parent child call hrow
  have hrequest : request = .row (.visit q) := by
    simp only [request, descriptorVisitAsk, hdelegate, ↓reduceIte]
  have hreplay : (forwardRoute request).replay = some request := by rw [hrequest]; rfl
  have hstep := forward_child_invocation F m l K N b ηBits rounds p widths hw hwidth init hinit
    depth hN hdepth henv hgroup hkind read hread (hoperand := hoperand)
    rate caller request hreplay (a := a) waiting saved hs
  have hcaller : parent.forward.request = caller := by
    change (sys.par ((saved.1, waiting), a)).forward.request = caller
    rw [hs]
    rfl
  have hbase : parent.forward.context = parent.forward.base := by
    simp only [Invocation.context, hcaller, caller, Request.comparisonSide,
      Request.comparisonEndpoint, Option.elim_none]
  have hf : forwardRoute request = .inl (.inl request) := by rw [hrequest]; rfl
  rw [hf] at hstep
  have hchild : child.forward = (sys.par ((.inl (.inl caller), waiting), a)).forward.step
      p rounds N request := hstep
  have he : (sys.par ((.inl (.inl caller), waiting), a)).forward = parent.forward := by
    simp only [parent, hs]
  rw [he, hrequest] at hchild
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [call]
    rw [hchild, hbase]
    simp only [Invocation.context, Invocation.step, Request.comparisonSide,
      Request.comparisonEndpoint, Option.elim_none, Context.step, Request.onReplay,
      Context.replay, Context.replayDescriptor, entersChild, Context.childRow, hdelegate,
      q.productMotion_of_delegate hdelegate, Option.isSome_none, Bool.true_or,
      Bool.false_eq_true, Option.map_map, ↓reduceIte]
  · rw [hchild]
    simp only [Invocation.step, actionStep, Request.keepsScope, hdelegate, ↓reduceIte]
  · rw [hchild]
    exact congrArg (· :: parent.forward.waiting) hcaller
  · intro y
    have hrs := Invocation.resolveEndpoint_reconstruct_cons p rounds init a (.row (.visit q))
      (caller, none) (waiting.filterMap (projectFrame (P) l N rate)) y hdelegate
    dsimp only at hrs
    rw [Invocation.reconstruct_cons] at hrs
    change ((sys.par ((.inl (.inl caller), waiting), a)).forward.step p rounds N
      (.row (.visit q))).resolveEndpoint (init a) p rounds N y = _ at hrs
    have hparent :
        Invocation.reconstruct p rounds init
          (((caller, waiting.filterMap (projectFrame (P) l N rate)) :
            Stack m l K N b ηBits), a) = parent.forward := he
    rw [he, hparent, ← hbase] at hrs
    rw [hchild, hrs]
    simp only [Context.endpointCheck, Option.elim_map, Function.comp_def, call]
  · intro target ht
    exact Context.terminalRead_drop p rounds N parent.forward.context q hrow ht


private theorem system_descriptorLocal_value (rate : ℕ) {a : α}
    (q : DescriptorTerminal.Request K) {op : DescriptorTerminal.LocalOp}
    (hop : q.localOp = some op) (state : ℕ × VertexMemory) :
    let sys := system (P) l N rate readOperand hoperand
    let route : Route K := .inl (.inl (.descriptor q))
    ∀ (A : sys.Meaning a) (waiting : List sys.Frame),
      let i := sys.par ((route, waiting), a)
      A.Inv state → A.Occurs i →
      let result := i.forward.base.localResult p rounds N op state.1
      A.value i state = (descriptorVisitReply (.inr (.inl result.1)), result.2, state.2) := by
  intro sys route A waiting i hstate hi result
  have hk : sys.kind route = none := by
    change (ForwardTerminal.kind m (.descriptor q)).map Sum.inl = none
    simp only [ForwardTerminal.kind, q.delegatesTerminal_of_local hop, Bool.false_eq_true,
      ↓reduceIte, Option.map_none]
  rw [A.value_leaf ((A.kind_eq route waiting hi.1).symm.trans hk),
    ← A.leaf_eq route waiting state hi.1 hk hstate]
  change (P).leaf (((.descriptor q, waiting.filterMap (projectFrame (P) l N rate)), state), a) = _
  rcases state with ⟨x, memory⟩
  simp only [ForwardTerminal.system, exactMode, Request.isNoop, Bool.false_eq_true,
    ↓reduceIte, requestLocalOp, hop, Option.elim_some]
  rfl

private theorem system_descriptorPaired_value (rate : ℕ) {a : α}
    (q : DescriptorTerminal.Request K) {inverse : Option (Fin K)}
    (hmotion : q.productMotion = some inverse) (hdelegate : q.delegatesTerminal = false)
    (hlocal : q.localOp = none) (state : ℕ × VertexMemory) :
    let sys := system (P) l N rate readOperand hoperand
    let route : Route K := .inl (.inl (.descriptor q))
    ∀ (A : sys.Meaning a) (waiting : List sys.Frame),
      let i := sys.par ((route, waiting), a)
      A.Inv state → A.Occurs i →
      A.value i state = if i.forward.base.row.isNone then
        (descriptorVisitReply (.inr (.inl false)), state)
      else read ((i.forward, state), a) := by
  intro sys route A waiting i hstate hi
  have hk : sys.kind route = none := by
    change (ForwardTerminal.kind m (.descriptor q)).map Sum.inl = none
    simp only [ForwardTerminal.kind, hdelegate, Bool.false_eq_true, ↓reduceIte, Option.map_none]
  rw [A.value_leaf ((A.kind_eq route waiting hi.1).symm.trans hk),
    ← A.leaf_eq route waiting state hi.1 hk hstate]
  change (P).leaf (((.descriptor q, waiting.filterMap (projectFrame (P) l N rate)), state), a) = _
  rcases state with ⟨x, memory⟩
  simp only [ForwardTerminal.system, exactMode, Request.isNoop, Bool.false_eq_true, ↓reduceIte,
    requestLocalOp, hlocal, Option.elim_none, Invocation.rejectRetentionRead,
    Invocation.rejectProductMotion, Invocation.reconstruct, Request.retentionDigit,
    Request.isProductMotion, hmotion, Option.any_none, Option.isSome_some, Bool.true_and]
  rfl


/-- The shared evaluator follows the restoring descriptor oracle. Local motions and rejected
child calls are discharged directly. The hypotheses supply present lower-row reads in
the inherited scope and the motions on the reconstructed left rows. -/
theorem system_descriptorVisit_value (rate descriptor : ℕ) {a : α}
    (r : Row m) {κ : DescriptorTerminal.Kind}
    (hkindAt : DescriptorTerminal.kindAt m descriptor = some κ)
    (hordinal : r.query.ordinal = descriptor) (state : ℕ × VertexMemory)
    (o : DescriptorVisitOracle m K (ℕ × VertexMemory) (Bool × ZMod 2))
    (hcursor : ∀ s, o.cursor s = s.1) (hmove : ∀ x s, o.move x s = (x, s.2)) :
    let sys := system (P) l N rate readOperand hoperand
    let route : Route K := .inl (.inl (.visit (.inr descriptor)))
    ∀ (A : sys.Meaning a) (waiting : List sys.Frame),
      let i := sys.par ((route, waiting), a)
      let c := i.forward.context
      let D := Desc.ofNat m N r.slack r.query.ordinal
      let oracle := DescriptorTerminal.visitOracle (false, 0) D {p with roof := c.roof} r.task
        rounds N r.query.budget r.slack c.modulus r.environment o
      A.Inv state → A.Occurs i → c.row = some r →
      (∀ (q : DescriptorTerminal.Request K) (target : Desc.TerminalReadCall m)
          (live : ℕ × VertexMemory) (saved : sys.Frame), saved.1 = route →
        let child := sys.par ((.inl (.inl (.row (.visit q))), saved :: waiting), a)
        A.Inv live → A.Occurs child → c.terminalRead p rounds N q = some target →
        child.forward.context.row = some (Row.ofCall target.row) →
        child.forward.action = i.forward.action →
        (∀ y, child.forward.resolveEndpoint (init a) p rounds N y =
          (((some y).filter (· < (init a).modulus)).bind target.endpoint.resolve).bind
            (i.forward.resolveEndpoint (init a) p rounds N)) →
        target.row.clock + r.slack ≤ r.query.budget →
        let out := o.read target.row target.endpoint live
        A.value child live = (comparisonReply out.1, out.2)) →
      (∀ (q : DescriptorTerminal.Request K) (inverse : Option (Fin K)) (first : RowCallData m)
          (live : ℕ × VertexMemory) (saved : sys.Frame),
        saved.1 = route → q.productMotion = some inverse →
        let child := sys.par ((.inl (.inl (.descriptor q)), saved :: waiting), a)
        A.Inv live → A.Occurs child → c.firstRead p rounds N = some first →
        child.forward.context.row = some (Row.ofCall first) →
        child.forward.action = .test → first.clock + r.slack ≤ r.query.budget →
        let out := oracle q live
        read ((child.forward, live), a) = (descriptorVisitReply out.1, out.2)) →
      let out := D.restoringVisit (false, 0) {p with roof := c.roof} r.task
        rounds N r.query.budget r.slack c.modulus r.environment o state
      A.value i state = (comparisonReply out.1, out.2) := by
  intro sys route A waiting i c D oracle hstate hi hrow hterminal hpaired result
  let code := Kind.visitDescriptor κ
  let tag := forwardKind (P) (hread := hoperand) l N rate code
  have htag : A.kind i = some tag := (A.kind_eq route waiting hi.1).symm.trans (by
    change ((DescriptorTerminal.kindAt m descriptor).map Kind.visitDescriptor).map Sum.inl = _
    rw [hkindAt]
    rfl)
  let model (req : Route K) (live : ℕ × VertexMemory) : Reply K × ℕ × VertexMemory :=
    match req with
    | .inl (.inl (.row (.visit q))) | .inl (.inl (.descriptor q)) =>
      let out := oracle q live
      (descriptorVisitReply out.1, out.2)
    | _ => (comparisonReply (false, 0), live)
  have hroute (q : DescriptorTerminal.Request K) :
      forwardRoute (descriptorVisitAsk q) = .inl (.inl (descriptorVisitAsk q)) := by
    unfold descriptorVisitAsk
    split <;> rfl
  have hreadModel q live :
      model (forwardRoute (descriptorVisitAsk q)) live =
        (descriptorVisitReply (oracle q live).1, (oracle q live).2) := by
    rw [hroute]
    unfold descriptorVisitAsk
    split <;> rfl
  have hrun := descriptorVisit_runs (l := l) (b := b) (ηBits := ηBits) p hrow
    (hordinal.symm ▸ hkindAt) o (fun req => model (forwardRoute req)) hreadModel state
  have hlift := system_forward_runsTo (P) (hread := hoperand) l N rate code
    (RawProc.RunsTo.comap (invocationContext_inSpace m K) hrun)
  apply A.value_eq_of_runsTo hi htag hstate
  refine (hlift.congr (Inv := A.Inv) ?_ hstate).1
  intro z req live hs hlive
  obtain ⟨he, hchild⟩ := saved_child_occurs (m := m) (K := K) A hi htag hs
  rw [he]
  have hvalue : A.value (sys.par ((req, (route, some ⟨tag, z⟩) :: waiting), a)) live =
      model req live := by
    change ∃ reqF, (controller m l K N b ηBits code).Saves c z reqF ∧
      req = forwardRoute reqF at hs
    obtain ⟨reqF, hs, rfl⟩ := hs
    let visit := DescriptorTerminal.visitProc K (false, (0 : ZMod 2)) (fun _ => true)
    change (if c.query.isSome then
      ∃ q, (visit κ).Saves () z q ∧ reqF = descriptorVisitAsk q else False) at hs
    have hquery : c.query = some r.query := congrArg (Option.map Row.query) hrow
    simp only [hquery, Option.isSome_some, ↓reduceIte] at hs
    obtain ⟨q, _, rfl⟩ := hs
    rw [hreadModel]
    by_cases hdelegate : q.delegatesTerminal = true
    · have htarget := system_terminalVisit_target F m l K N b ηBits rounds p
        widths hw hwidth init hinit depth hN hdepth henv hgroup hkind read hread
        (hoperand := hoperand) rate descriptor q hdelegate (a := a) r waiting
        (route, some ⟨tag, z⟩) rfl hrow
      have hroute' : forwardRoute (descriptorVisitAsk q) = .inl (.inl (.row (.visit q))) := by
        rw [hroute]
        simp only [descriptorVisitAsk, hdelegate, ↓reduceIte]
      rw [hroute'] at hchild ⊢
      have horacle : oracle q live =
          ((c.terminalRead p rounds N q).elim ((false, 0), live)
            (fun t => o.read t.row t.endpoint live)).map (fun b => .inr (.inr b)) id := by
        unfold Context.terminalRead
        rw [hrow]
        exact DescriptorTerminal.visitOracle_terminal D {p with roof := c.roof} r.task
          rounds N r.query.budget r.slack c.modulus r.environment (false, 0) o hdelegate live
      rw [horacle]
      rw [show descriptorVisitAsk q = .row (.visit q) by
        simp only [descriptorVisitAsk, hdelegate, ↓reduceIte]] at htarget
      obtain ⟨htrow, hscope, _, hresolve, hdrop⟩ := htarget
      change _ = (c.terminalRead p rounds N q).map (Row.ofCall ∘ Desc.TerminalReadCall.row)
        at htrow
      cases hcall : c.terminalRead p rounds N q with
      | none =>
        have hempty := htrow.trans (congrArg (Option.map (Row.ofCall ∘
          Desc.TerminalReadCall.row)) hcall)
        exact system_enterVisit_value_zero F m l K N b ηBits rounds p
          widths hw hwidth init hinit depth hN hdepth henv hgroup hkind read hread
          (hoperand := hoperand) rate (.row (.visit q))
          (by simp only [ForwardTerminal.kind, rowKind, hdelegate, ↓reduceIte])
          live A _ hlive hchild (by simp [Context.query, hempty])
      | some t =>
        exact hterminal q t live (route, some ⟨tag, z⟩) rfl hlive hchild hcall
          (htrow.trans (congrArg (Option.map (Row.ofCall ∘ Desc.TerminalReadCall.row)) hcall))
          hscope (fun y => by
            have he := hresolve y
            change _ = (((some y).filter (· < (init a).modulus)).bind fun z =>
              (c.terminalRead p rounds N q).elim (some z) (fun d => d.endpoint.resolve z)).bind
                (i.forward.resolveEndpoint (init a) p rounds N) at he
            simpa only [hcall, Option.elim_some] using he) (hdrop hcall)
    · have hd : q.delegatesTerminal = false := Bool.eq_false_iff.mpr hdelegate
      have hroute' : forwardRoute (descriptorVisitAsk q) = .inl (.inl (.descriptor q)) := by
        rw [hroute]
        simp only [descriptorVisitAsk, hd, Bool.false_eq_true, ↓reduceIte]
      rw [hroute'] at hchild ⊢
      have hreq : descriptorVisitAsk q = .descriptor q := by
        simp only [descriptorVisitAsk, hd, Bool.false_eq_true, ↓reduceIte]
      have hstep := forward_child_invocation F m l K N b ηBits rounds p
        widths hw hwidth init hinit depth hN hdepth henv hgroup hkind read hread
        (hoperand := hoperand) rate (.visit (.inr descriptor)) (descriptorVisitAsk q)
        (by rw [hreq]; rfl) (a := a) waiting (route, some ⟨tag, z⟩) rfl
      rw [hroute', hreq] at hstep
      have hbase := congrArg Invocation.base hstep
      change _ = c.step p rounds N (.descriptor q) at hbase
      cases hop : q.localOp with
      | none =>
        obtain ⟨inverse, hmotion⟩ := q.exists_productMotion hd hop
        have hleft := congrArg Context.row hbase
        simp only [Context.step, Request.onReplay, Context.replay, Context.replayDescriptor,
          entersChild, Context.childRow, hd, Bool.false_or, hmotion, Option.isSome_some,
          ↓reduceIte] at hleft
        have haction := congrArg Invocation.action hstep
        change _ = actionStep i.forward.action (.descriptor q) at haction
        simp only [actionStep, Request.keepsScope, hd, Bool.false_eq_true, ↓reduceIte,
          Request.boundaryAction, Request.comparisonEndpoint, Option.elim_none] at haction
        have hleaf := system_descriptorPaired_value F m l K N b ηBits rounds p
          widths hw hwidth init hinit depth hN hdepth henv hgroup hkind read hread
          (hoperand := hoperand) rate q hmotion hd hop live A _ hlive hchild
        rw [hleft] at hleaf
        cases hfirst : c.firstRead p rounds N with
        | none =>
          have horacle : oracle q live = (.inr (.inl false), live) := by
            have heq := DescriptorTerminal.visitOracle_productMotion D {p with roof := c.roof}
              r.task rounds N r.query.budget r.slack c.modulus r.environment (false, 0)
              o hmotion live
            have he : D.productLeftCall {p with roof := c.roof} r.task rounds N r.query.budget
                r.slack c.modulus r.environment = none := by
              simpa [Context.firstRead, hrow, D] using hfirst
            simp only [he, Option.bind_none, Option.elim_none] at heq
            change oracle q live = _ at heq
            rw [heq]
            cases inverse <;> rfl
          simpa only [hfirst, horacle, Option.map_none, Option.isNone_none, ↓reduceIte] using hleaf
        | some first =>
          have hrowFirst := hleft.trans (congrArg (Option.map Row.ofCall) hfirst)
          have hr := hpaired q inverse first live (route, some ⟨tag, z⟩) rfl
            hmotion hlive hchild hfirst hrowFirst haction (c.firstRead_drop p rounds N hrow hfirst)
          simp only [hfirst, Option.map_some, Option.isNone_some, Bool.false_eq_true,
            ↓reduceIte] at hleaf
          exact hleaf.trans hr
      | some op =>
        have hsame : c.step p rounds N (.descriptor q) = c := by
          simp only [Context.step, Request.onReplay, Context.replay, Context.replayDescriptor,
            entersChild_of_local hop, Bool.false_eq_true, ↓reduceIte]
        rw [hsame] at hbase
        have hlocal := system_descriptorLocal_value F m l K N b ηBits rounds p
          widths hw hwidth init hinit depth hN hdepth henv hgroup hkind read hread
          (hoperand := hoperand) rate q hop live A _ hlive hchild
        dsimp only at hlocal
        rw [hbase] at hlocal
        have ho := DescriptorTerminal.visitOracle_local D {p with roof := c.roof} r.task
          rounds N r.query.budget r.slack c.modulus r.environment (false, 0) o hop live
          (by rw [hcursor, hmove])
        change oracle q live = _ at ho
        rw [hlocal, ho]
        simp only [Context.localResult, hrow, Option.elim_some, hcursor, hmove, D]
  exact ⟨hvalue.symm, hvalue ▸ A.value_inv hchild hlive⟩


open Classical in
/-- The shared comparison visits the selected endpoint on either side in the scope of its
catalytic phase. The boolean answer tests equality of present endpoints, and the full comparison
restores the original cursor and catalytic memory. -/
theorem system_candidateEquality_value (rate : ℕ) {a : α} {B n : ℕ}
    (current earlier : ℕ) (positions : ℕ → Option ℕ) (r : Row m)
    (cursor : ℕ) (memory : VertexCatState B n)
    (hwidthPos : ∀ i y, positions i = some y → y < 2 ^ n) :
    let sys := system (P) l N rate readOperand hoperand
    let route : Route K := .inl (.inl (.candidate (some (.inr (current, earlier)))))
    let endpoint (right : Bool) := positions (if right then current else earlier)
    let visit (action : CandidateEndpointAction) (right : Bool) (s : ℕ × VertexMemory) :=
      let out := (endpoint right).elim ((false, 0), s.2)
        (fun y => action.runNative (vertexWidths B n) y s.2)
      (out.1, s.1, out.2)
    let state := (cursor, VertexMemory.ofState memory)
    ∀ (A : sys.Meaning a) (waiting : List sys.Frame),
      let i := sys.par ((route, waiting), a)
      A.Inv state → A.Occurs i → i.forward.context.row = some r →
      r.query.validCandidate m l K N = true →
      (∀ req action right, req.endpoint = some (action, right) →
        ∀ (stack : List sys.Frame) (s : ℕ × VertexMemory),
          let child := sys.par ((.inl (.inl (.compare req)), stack), a)
          let index := if right then current else earlier
          let target := {r with query := {r.query with ordinal := index}}
          A.Occurs child → child.forward.context.row = some target →
          child.forward.action = action → A.Inv s →
          let answer := visit action right s
          A.value child s = (comparisonReply answer.1, answer.2)) →
      A.value i state =
        (.inl (.inr (.inr (decide (positions earlier ≠ none ∧ positions earlier =
          positions current)))), state) := by
  intro sys route endpoint visit state A waiting i hstate hi hrow hvalid hvisit
  let tag := forwardKind (P) (hread := hoperand) l N rate Kind.compare
  have hk : A.kind i = some tag := (A.kind_eq route waiting hi.1).symm.trans rfl
  let oracle := candidateEqOracle visit
  let model (q : Route K) (s : ℕ × VertexMemory) : Reply K × ℕ × VertexMemory :=
    match q with
    | .inl (.inl (.compare .noop)) => (.inl (.inr (.inr false)), s)
    | .inl (.inl (.compare request)) => (comparisonReply (oracle request s).1, (oracle request s).2)
    | _ => (.inl (.inr (.inr false)), s)
  have heq := run_candidateEqOracle endpoint (represent := VertexMemory.ofState) visit cursor memory
    (fun side y hy => hwidthPos _ y hy) (by
      intro action right cat
      cases hpos : endpoint right with
      | none => simp [visit, hpos]
      | some y =>
        have h := action.runNative_ofState y cat
        simpa [visit, hpos] using h)
  have hquery : i.forward.context.query = some r.query := congrArg (Option.map Row.query) hrow
  have hrun := comparison_runs (m := m) (l := l) (K := K) (N := N) (b := b) (ηBits := ηBits)
    hquery hvalid (fun q => model (forwardRoute q)) oracle (by
      intro req s
      cases req with
      | noop => rfl
      | valid _ | visit _ =>
        exact Prod.ext (comparisonAnswer_reply (K := K) _) rfl) state state _ heq
  have hlift := system_forward_runsTo (P) (hread := hoperand) l N rate Kind.compare
    (RawProc.RunsTo.comap (invocationContext_inSpace m K) hrun)
  apply A.value_eq_of_runsTo hi hk hstate
  refine (hlift.congr (Inv := A.Inv) ?_ hstate).1
  intro z req live hs hlive
  obtain ⟨he, hc⟩ := saved_child_occurs (m := m) (K := K) A hi hk hs
  have hInv := A.value_inv (hi.call hk hs).1 hlive
  suffices hh : model req live = A.value (A.step i req) live by
    exact ⟨hh, hh.symm ▸ hInv⟩
  rw [he]
  change ∃ reqF, (controller m l K N b ηBits .compare).Saves i.forward.context z reqF ∧
    req = forwardRoute reqF at hs
  obtain ⟨reqF, hs, rfl⟩ := hs
  change (if i.forward.context.query.elim false (KeptVisitInput.validCandidate m l K N) then
    ∃ call, candidateEqProc.Saves () z call ∧ reqF = .compare call else False) at hs
  simp only [hquery, Option.elim_some, hvalid, ↓reduceIte] at hs
  obtain ⟨reqEq, _, rfl⟩ := hs
  cases haction : reqEq.endpoint with
  | none =>
    have hnone : reqEq = .noop := by
      cases reqEq <;> simp [CandidateEqRequest.endpoint] at haction ⊢
    subst reqEq
    exact (forward_noop_value F m l K N b ηBits rounds p widths hw hwidth init hinit
      depth hN hdepth henv hgroup hkind read hread (hoperand := hoperand)
      rate (.compare .noop) rfl rfl rfl A _ live hc hlive).symm
  | some selected =>
    obtain ⟨action, right⟩ := selected
    let stack : List sys.Frame := (route, some ⟨tag, z⟩) :: waiting
    let child := sys.par ((.inl (.inl (.compare reqEq)), stack), a)
    have hstep : child.forward = i.forward.step p rounds N (.compare reqEq) := by
      exact Invocation.reconstruct_cons p rounds init a (.compare reqEq)
        (.candidate (some (.inr (current, earlier))), none) _
    have hb : i.forward.base.row = some r := hrow
    have hpair : i.forward.request.candidatePair = some (current, earlier) := rfl
    have htarget : child.forward.context.row =
        some {r with query := {r.query with ordinal := if right then current else earlier}} := by
      rw [hstep]
      have hside : (Request.compare reqEq : Request K).comparisonSide = some right := by
        simp only [Request.comparisonSide, Request.comparisonEndpoint, haction, Option.elim_some,
          Function.comp_apply]
      simp only [Invocation.context, Invocation.step, hside, hpair, Context.step, Request.onReplay,
        Context.replay]
      exact Context.row_rawInputStep m (K := K) (p := p) (rounds := rounds) (N := N)
        (if right then current else earlier) hb
    have hscope : child.forward.action = action := by
      rw [hstep]
      simp only [Invocation.step, actionStep, Request.keepsScope, Request.boundaryAction,
        Request.comparisonEndpoint, haction, Option.elim_some, Bool.false_eq_true, ↓reduceIte]
    have h := hvisit reqEq action right haction stack live hc htarget hscope hlive
    cases reqEq with
    | valid _ | visit _ =>
      simpa only [model, forwardRoute, Request.retentionDigit, oracle, candidateEqOracle,
        haction, Option.elim_some, stack] using h.symm
    | noop => cases haction

open Classical in
/-- The shared representative scan keeps the first present candidate at each endpoint.
The presence and equality requests use the same producing row, and restore both registers. -/
theorem system_representative_value (rate : ℕ) {a : α} {ι : Type}
    (positions : ℕ → Option ι) (r : Row m) (state : ℕ × VertexMemory) :
    let sys := system (P) l N rate readOperand hoperand
    let route : Route K := .inl (.inl (.retention (.inl ())))
    let index := r.query.ordinal
    ∀ (A : sys.Meaning a) (waiting : List sys.Frame),
      let i := sys.par ((route, waiting), a)
      A.Inv state → A.Occurs i → i.forward.context.row = some r →
      r.query.validCandidate m l K N = true →
      (∀ stack : List sys.Frame,
        let child := sys.par ((.inl (.inl (.candidate (some (.inl index)))), stack), a)
        A.Occurs child → child.forward.context.row = some r → child.forward.action = .test →
        A.value child state = (comparisonReply ((positions index).isSome, 0), state)) →
      (∀ j < index, ∀ stack : List sys.Frame,
        let child := sys.par ((.inl (.inl (.candidate (some (.inr (index, j))))), stack), a)
        A.Occurs child → child.forward.context.row = some r →
        let equal := decide (positions j ≠ none ∧ positions j = positions index)
        A.value child state = (.inl (.inr (.inr equal)), state)) →
      A.value i state = (.inl (.inr (.inr (decide (IsRep positions index)))), state) := by
  intro sys route index A waiting i hstate hi hrow hvalid hpresence hequality
  let tag := forwardKind (P) (hread := hoperand) l N rate Kind.representative
  have hk : A.kind i = some tag := (A.kind_eq route waiting hi.1).symm.trans rfl
  let model (q : Route K) (s : ℕ × VertexMemory) : Reply K × ℕ × VertexMemory :=
    match q with
    | .inl (.inl (.candidate (some (.inl c)))) =>
      (comparisonReply ((positions c).isSome, 0), s)
    | .inl (.inl (.candidate (some (.inr (c, j))))) =>
      (.inl (.inr (.inr (decide (positions j ≠ none ∧ positions j = positions c)))), s)
    | _ => (.inl (.inr (.inr false)), s)
  have hquery : i.forward.context.query = some r.query := congrArg (Option.map Row.query) hrow
  have hrun := representative_runs (m := m) (l := l) (K := K) (N := N) (b := b) (ηBits := ηBits)
    hquery hvalid (fun req => model (forwardRoute req)) state positions rfl rfl (fun _ _ => rfl)
  have hlift := system_forward_runsTo (P) (hread := hoperand) l N rate Kind.representative
    (RawProc.RunsTo.comap (invocationContext_inSpace m K) hrun)
  apply A.value_eq_of_runsTo hi hk hstate
  refine (hlift.congr (Inv := (· = state)) ?_ rfl).1
  intro z req live hs hlive
  subst live
  obtain ⟨he, hc⟩ := saved_child_occurs (m := m) (K := K) A hi hk hs
  change ∃ reqF, (controller m l K N b ηBits .representative).Saves i.forward.context z reqF ∧
    req = forwardRoute reqF at hs
  obtain ⟨reqF, hs, rfl⟩ := hs
  obtain ⟨query, hq, hroute, _⟩ := (representative_charge m l K N b ηBits).choose_spec hs
  have hsame : query = r.query := Option.some.inj (hq.symm.trans hquery)
  subst query
  rcases hroute with rfl | rfl | ⟨j, hj, rfl⟩
  · refine ⟨?_, rfl⟩
    rw [he]
    exact (forward_noop_value F m l K N b ηBits rounds p widths hw hwidth init hinit
      depth hN hdepth henv hgroup hkind read hread (hoperand := hoperand)
      rate (.candidate none) rfl rfl rfl A _ state hc hstate).symm
  · refine ⟨?_, rfl⟩
    rw [he]
    have htarget : (i.forward.base.step p rounds N (rawInputStep (K := K) index)).row = some r :=
      Context.row_rawInputStep m (K := K) (p := p) (rounds := rounds) (N := N) index hrow
    exact (hpresence _ hc htarget rfl).symm
  · refine ⟨?_, rfl⟩
    rw [he]
    exact (hequality j hj _ hc hrow).symm


open Classical in
/-- The shared evaluator makes the prescribed finite-prefix retention comparison. It reads
the half-size and buffered cutoff after the representative check succeeds, and restores
the cursor and catalytic memory. -/
theorem system_retention_value (rate : ℕ) {a : α} {ι : Type} (q : Request K)
    (hrequest : ForwardTerminal.kind m q = some Kind.retain)
    (x : RetentionInputDigits ι) (positions : ℕ → Option ι) (r : Row m)
    (state : ℕ × VertexMemory) (hrate : retentionExpressionRate m l N b ηBits ≤ rate) :
    let sys := system (P) l N rate readOperand hoperand
    let route : Route K := .inl (.inl q)
    let floor := retentionFloorDigit b ηBits r.slack
    let capacity := NormalizedMoments.compatibleCapacity K (groups r.query.budget)
      r.query.producingGroup
    let count := descriptorCandidateCount m l K N (groups r.query.budget) r.query.producingGroup
    let pos := positions r.query.ordinal
    let size := fun j => pos.elim zeroDig (fun y => x.compareSize y j)
    let cutoff := x.cutoff floor positions capacity count
    ∀ (A : sys.Meaning a) (waiting : List sys.Frame),
      let i := sys.par ((route, waiting), a)
      A.Inv state → A.Occurs i → i.forward.context.row = some r →
      r.query.validCandidate m l K N = true →
      (∀ stack : List sys.Frame,
        let child := sys.par ((.inl (.inl (.retention (.inl ()))), stack), a)
        A.Occurs child → child.forward.context.row = some r →
        A.value child state = (.inl (.inr (.inr pos.isSome)), state)) →
      (∀ {y}, pos = some y → ∀ (mode : Bool) (kind : RowReadKind) (operand : RowSignalRead)
        (stack : List sys.Frame) (digit : Dig),
        let child := sys.par ((.inr (.inr (.inl kind, operand)), stack), a)
        (retentionProgram mode).Reads kind → A.Occurs child →
        child.forward.context.row = some r →
        operand.place + (descriptorSumWidth m l N r.slack + 8 + kind.reserve) ≤ rate * r.slack →
        kind ≠ .zero →
        rowOperandDigit x floor positions capacity K count y kind operand.signal operand.place =
          some digit →
        A.value child state = (.inr digit, state)) →
      A.value i state = (.inl (.inr (.inr (retentionDecision
        (retentionPlace (b + 2) 6 ηBits r.slack) pos.isSome size cutoff))), state) := by
  intro sys route floor capacity count pos size cutoff A waiting i hstate hi hrow hvalid
    hrep hreadAtom
  let tag := systemRetainKind F m l K N b ηBits rounds p widths hw hwidth init hinit depth
    hN hdepth henv hgroup hkind read hread (hoperand := hoperand) rate
  let answer : Route K → Option (Reply K)
    | .inl (.inl (.retention (.inl ()))) => some (.inl (.inr (.inr pos.isSome)))
    | .inl (.inl (.retention (.inr none))) => some (.inl (.inr (.inr false)))
    | .inr (.inr (.inl (.expression ⟨.size true, _⟩), operand)) =>
      if pos.isSome then some (.inr (size operand.place)) else none
    | .inr (.inr (.inl (.expression ⟨.threshold true, _⟩), operand)) =>
      if pos.isSome then some (.inr (cutoff operand.place)) else none
    | _ => none
  have routeAnswer (mode : Bool) (t : ℕ) :
      answer (retentionExpressionRoute mode t) =
        if pos.isSome then some (.inr (if mode then cutoff t else size t)) else none := by
    cases mode <;> rfl
  let model := oracleWithRestoringAnswers state (fun req => A.value (A.step i req)) answer
  have hquery : i.forward.context.query = some r.query := congrArg (Option.map Row.query) hrow
  obtain ⟨hkindSys, hrun⟩ :=
    retention_runsTo F m l K N b ηBits rounds p widths hw hwidth init hinit depth
      hN hdepth henv hgroup hkind read hread (hoperand := hoperand)
      rate q a hrequest waiting state model pos.isSome size cutoff hquery hvalid
      (by simp [model, oracleWithRestoringAnswers, oracleWithAnswers, answer])
      (fun hr _ _ => by
        simp [model, oracleWithRestoringAnswers, oracleWithAnswers, routeAnswer, hr])
      (fun hr _ _ => by
        simp [model, oracleWithRestoringAnswers, oracleWithAnswers, routeAnswer, hr])
      (by simp [model, oracleWithRestoringAnswers, oracleWithAnswers, answer])
  have hk : A.kind i = some tag := (A.kind_eq route waiting hi.1).symm.trans hkindSys
  refine value_eq_of_restoring_answers (m := m) (K := K) A answer hi hk hstate hrun ?_
  intro z req hs
  obtain ⟨he, hc⟩ := saved_child_occurs (m := m) (K := K) A hi hk hs
  rw [he]
  change ∃ reqF, (controller m l K N b ηBits .retain).Saves i.forward.context z reqF ∧
    req = forwardRoute reqF at hs
  obtain ⟨reqF, hs, rfl⟩ := hs
  obtain ⟨query, rq, _, hrq, _, hroute, hsRq, _⟩ := retention_saves hs
  have heq : query = r.query := Option.some.inj (hrq.symm.trans hquery)
  subst query
  subst reqF
  rcases ((descriptorRetentionProc_saves b ηBits).choose_spec hsRq).1 with rfl | rfl |
    ⟨operand, j, rfl, hop, _⟩
  · have hb : i.forward.base.row = some r := by
      rwa [i.forward.context_eq_of_retain hrequest] at hrow
    exact hrep _ hc hb
  · exact forward_noop_value F m l K N b ηBits rounds p widths hw hwidth init hinit
      depth hN hdepth henv hgroup hkind read hread (hoperand := hoperand)
      rate (.retention (.inr none)) rfl rfl rfl A _ state hc hstate
  · let mode := (operand == 1)
    let program := retentionProgram mode
    have hroute : forwardRoute (.retention (.inr (some (operand, j)))) =
        (retentionExpressionRoute mode j : Route K) := by
      rcases hop with rfl | rfl <;> rfl
    rw [hroute] at hc ⊢
    rw [routeAnswer]
    by_cases hrepBit : pos.isSome
    · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hrepBit
      obtain ⟨row, hparent, hchild, hvalidRow, hbudget⟩ :=
        system_retention_expression_replay F m l K N b ηBits rounds p widths hw hwidth init
          hinit depth hN hdepth henv hgroup hkind read hread (hoperand := hoperand)
          rate q a waiting hrequest operand j hrate (route, some ⟨tag, z⟩) rfl hs
      have e : row = r := Option.some.inj (hparent.symm.trans hrow)
      subst row
      have hform : retentionExpressionRoute mode j =
          (expressionRoute program program.root.2 ⟨0, j⟩ none : Route K) := rfl
      have hd := system_rowArithmetic_value F m l K N b ηBits rounds p widths hw hwidth init
        hinit depth hN hdepth henv hgroup hkind read hread (hoperand := hoperand)
        rate x positions y r state program A hstate
        (fun kind operand stack digit hused hocc hrow' _ hbound hzero hspec =>
          hreadAtom hy mode kind operand stack digit hused hocc hrow' hbound hzero hspec)
        program.root.2 ⟨0, j⟩ none ((route, some ⟨tag, z⟩) :: waiting)
        (hform ▸ hc) rfl (hform ▸ hchild) program.root_nonleaf (fun _ => hvalidRow) hbudget
      rw [← hform] at hd
      simp only [hrepBit, ↓reduceIte, Option.elim_some]
      have hcanonical (mode' : Bool) :
          let p := retentionProgram mode'
          NumCtx.dig (RowExprProgram.operandDigits x floor positions capacity K count y p)
            ⟨p.root.2.val, j, 0⟩ = if mode' then cutoff j else size j := by
        cases mode' with
        | false =>
          change x.compareSize y j = size j
          simp only [size, hy, Option.elim_some]
        | true => rfl
      exact hd.trans (congrArg (fun d => ((.inr d : Reply K), state)) (hcanonical mode))
    · simp only [ite_eq_right hrepBit, Option.elim_none]


open Classical in
/-- The preceding-row read compares the current endpoint with the old list, reads the
first matching ordinal or the default in the preceding group, and restores both registers. -/
theorem system_previous_value (rate : ℕ) {a : α} {ι : Type} {s : Finset ι}
    {Δ : ℕ → ι → Fin 2 → ℝ} (X : CandidateRow s Δ) (call : RowSignalRead)
    (digits : Option ℕ → Dig) (r : Row m) (state : ℕ × VertexMemory) :
    let sys := system (P) l N rate readOperand hoperand
    let route : Route K := .inr (.inr (.inl .previousEntry, call))
    let n := NormalizedMoments.compatibleCapacity K (groups r.query.budget)
    let j := r.query.producingGroup
    let c := r.query.ordinal
    ∀ (A : sys.Meaning a) (waiting : List sys.Frame),
      let i := sys.par ((route, waiting), a)
      A.Inv state → A.Occurs i → i.forward.context.row = some r →
      r.query.validCandidate m l K N = true → 0 < j → call.place ≤ rate * r.slack →
      (∀ k < CandidateRow.oldLen n j, ∀ stack : List sys.Frame,
        let child := sys.par ((.inl (.inl (.candidate (some (.inr (c, k))))), stack), a)
        A.Occurs child → child.forward.context.row = some r →
        A.value child state =
          (.inl (.inr (.inr (decide (X.cand n j c ≠ none ∧ X.cand n j c = X.cand n j k)))),
            state)) →
      (∀ (ordinal : Option ℕ), (∀ k, ordinal = some k → k < CandidateRow.oldLen n j) →
        ∀ stack : List sys.Frame,
          let target := {r with query := keptMotionContext r.query (.inr (.inl (ordinal.getD 0)))}
          let child := sys.par ((.inr (.inr (.inr (.inl ordinal), call)), stack), a)
          A.Occurs child → child.forward.context.row = some target →
          2 * call.place ≤ rate * target.slack →
          A.value child state = (.inr (digits ordinal), state)) →
      A.value i state = (.inr (digits (X.oldEndpointOrdinal n j c)), state) := by
  intro sys route n j c A waiting i hstate hi hrow hvalid hpos hplace hcompare hreadDigit
  let tag := previousKind (P) (hread := hoperand) l N rate
  have hk : A.kind i = some tag := (A.kind_eq route waiting hi.1).symm.trans rfl
  let model (q : Route K) (s : ℕ × VertexMemory) : Reply K × ℕ × VertexMemory :=
    match q with
    | .inl (.inl (.candidate (some (.inr (left, right))))) =>
      let equal := decide (X.cand n j left ≠ none ∧ X.cand n j left = X.cand n j right)
      (.inl (.inr (.inr equal)), s)
    | .inr (.inr (.inr (.inl ordinal), _)) => (.inr (digits ordinal), s)
    | _ => (.inl (.inr (.inr false)), s)
  have hrun := previous_runsTo (P) (hread := hoperand) l N rate X call a waiting state model
    (digits (X.oldEndpointOrdinal n j c)) hrow hvalid hpos hplace rfl (fun _ _ => rfl) rfl
  apply A.value_eq_of_runsTo hi hk hstate
  refine (hrun.congr (Inv := (· = state)) ?_ rfl).1
  intro z req live hs hlive
  subst live
  have hsave : (previousController m l K N rate).Saves i z req := hs
  obtain ⟨row, hr, _, _, hreq⟩ := (previousController_saves m l K N rate).choose_spec hsave
  have e : row = r := Option.some.inj (hr.symm.trans hrow)
  subst row
  have hcall : i.signalRead = call := rfl
  rcases hreq with rfl | ⟨k, hklt, rfl⟩ | ⟨ordinal, he, hordinal⟩
  · obtain ⟨he, hc⟩ := saved_child_occurs (m := m) (K := K) A hi hk hs
    refine ⟨?_, rfl⟩
    rw [he]
    exact (forward_noop_value F m l K N b ηBits rounds p widths hw hwidth init hinit
      depth hN hdepth henv hgroup hkind read hread (hoperand := hoperand)
      rate (.candidate none) rfl rfl rfl A _ state hc hstate).symm
  · obtain ⟨he, hc⟩ := saved_child_occurs (m := m) (K := K) A hi hk hs
    refine ⟨?_, rfl⟩
    rw [he]
    exact (hcompare k hklt _ hc hrow).symm
  · change req = clampedReadRoute ordinal i.signalRead at he
    rw [hcall] at he
    subst req
    obtain ⟨he, hc⟩ := saved_child_occurs (m := m) (K := K) A hi hk hs
    refine ⟨?_, rfl⟩
    rw [he]
    have hg := ((r.query.validCandidate_iff m l K N).mp hvalid).1
    obtain ⟨_, htarget, hslack⟩ :=
      system_clamped_replay F m l K N b ηBits rounds p widths hw hwidth init hinit depth
        hN hdepth henv hgroup hkind read hread (hoperand := hoperand) rate .previousEntry
        call call ordinal a waiting (route, some ⟨tag, z⟩) rfl hrow hpos hg
    exact (hreadDigit ordinal hordinal _ hc htarget (by
      rw [hslack, Nat.mul_left_comm rate]
      exact Nat.mul_le_mul_left 2 hplace)).symm

/-- An old-default operand reads signal zero one place earlier in the previous group.
At group zero or place zero it returns the zero digit without a lower call. -/
theorem system_oldDefault_value (rate : ℕ) {a : α} (call : RowSignalRead)
    (digits : ℕ → Dig) (r : Row m) (state : ℕ × VertexMemory) :
    let sys := system (P) l N rate readOperand hoperand
    let route : Route K := .inr (.inr (.inl (.thresholdInput false), call))
    ∀ (A : sys.Meaning a) (waiting : List sys.Frame),
      let i := sys.par ((route, waiting), a)
      A.Inv state → A.Occurs i → i.forward.context.row = some r →
      r.query.producingGroup < groups r.query.budget → call.place ≤ rate * r.slack →
      (0 < r.query.producingGroup → 0 < call.place → ∀ stack : List sys.Frame,
        let entry : RowSignalRead := ⟨0, call.place - 1⟩
        let child := sys.par ((.inr (.inr (.inr (.inl none), entry)), stack), a)
        let target := {r with query := keptMotionContext r.query (.inr (.inl 0))}
        A.Occurs child → child.forward.context.row = some target →
        2 * entry.place ≤ rate * target.slack →
        A.value child state = (.inr (digits (call.place - 1)), state)) →
      A.value i state = (.inr (if r.query.producingGroup ≠ 0 ∧ 1 ≤ call.place
        then digits (call.place - 1) else zeroDig), state) := by
  intro sys route A waiting i hstate hi hrow hg hplace hreadDigit
  let tag := oldDefaultKind (P) (hread := hoperand) l N rate
  have hk : A.kind i = some tag := (A.kind_eq route waiting hi.1).symm.trans rfl
  apply A.value_eq_of_runsTo hi hk hstate
  refine system_oldDefault_runsTo (P) (hread := hoperand) l N rate call a waiting state
    (fun req => A.value (A.step i req)) digits hrow hplace ?_
  intro z hpos ht hs
  obtain ⟨he, hc⟩ := saved_child_occurs (m := m) (K := K) A hi hk hs
  rw [he]
  obtain ⟨_, htarget, hbudget⟩ :=
    system_oldDefault_target F m l K N b ηBits rounds p widths hw hwidth init hinit
      depth hN hdepth henv hgroup hkind read hread (hoperand := hoperand)
      rate call a waiting (route, some ⟨tag, z⟩) rfl hrow hpos hg hplace
  exact hreadDigit hpos ht _ hc htarget hbudget


open Classical in
private theorem resolveUpdate_value (rate : ℕ) {a : α} (call : RowSignalRead)
    (retained : ℕ → Bool) (digits : ℕ → Dig) (r : Row m) (state : ℕ × VertexMemory) :
    let sys := system (P) l N rate readOperand hoperand
    let route : Route K := .inr (.inr (.inl .resolveUpdate, call))
    let count := descriptorCandidateCount m l K N (groups r.query.budget) r.query.producingGroup
    let raw := nthCand count (fun c => retained c = true) r.query.ordinal
    ∀ (A : sys.Meaning a) (waiting : List sys.Frame),
      let i := sys.par ((route, waiting), a)
      A.Inv state → A.Occurs i → i.forward.context.row = some r →
      r.query.producingGroup < groups r.query.budget →
      call.place ≤ (rate + 3) * r.slack + 11 →
      (∀ c < count, ∀ stack : List sys.Frame,
        let target := {r with query := {r.query with ordinal := c}}
        let child := sys.par ((.inl (.inl (.kept (.inl (some c)))), stack), a)
        A.Occurs child → child.forward.context.row = some target →
        A.value child state = (.inl (.inr (.inr (retained c))), state)) →
      (∀ c, raw = some c → ∀ stack : List sys.Frame,
        let target := {r with query := {r.query with ordinal := c}}
        let child := sys.par ((resolvedUpdateRoute (some c) call, stack), a)
        A.Occurs child → child.forward.context.row = some target →
        target.query.validCandidate m l K N = true →
        A.value child state = (.inr (digits c), state)) →
      A.value i state = (.inr (raw.elim zeroDig digits), state) := by
  intro sys route count raw A waiting i hstate hi hrow hrowGroup hplace hprobe hreadDigit
  let tag := resolveUpdateKind (P) (hread := hoperand) l N rate
  have hk : A.kind i = some tag := (A.kind_eq route waiting hi.1).symm.trans rfl
  -- A saved frame may contain a different in-range index. Only the scanned index
  -- needs an update specification; all other update requests use the actual oracle.
  let answer : Route K → Option (Reply K)
    | .inl (.inl (.kept (.inl (some c)))) => some (.inl (.inr (.inr (retained c))))
    | .inl (.inl (.kept (.inl none))) => some (.inl (.inr (.inr false)))
    | .inl (.inr none) => some (.inr zeroDig)
    | .inr (.inr (.inr (.inr address), _)) =>
      if raw = some address.index then some (.inr (digits address.index)) else none
    | _ => none
  let model := oracleWithRestoringAnswers state (fun req => A.value (A.step i req)) answer
  have hrun := resolveUpdate_runsTo (P) (hread := hoperand) l N rate call a waiting state
    model retained (fun o => o.elim zeroDig digits) hrow hplace
    (by simp [model, oracleWithRestoringAnswers, oracleWithAnswers, answer])
    (fun c _ => by simp [model, oracleWithRestoringAnswers, oracleWithAnswers, answer])
    (by simp [model, oracleWithRestoringAnswers, oracleWithAnswers, answer])
    (fun c hc => by
      simp [model, oracleWithRestoringAnswers, oracleWithAnswers, answer, resolvedUpdateRoute,
        show raw = some c from hc])
  refine value_eq_of_restoring_answers (m := m) (K := K) A answer hi hk hstate hrun ?_
  intro z req hs
  obtain ⟨he, hc⟩ := saved_child_occurs (m := m) (K := K) A hi hk hs
  rw [he]
  have hsave : (resolveUpdateController m l K N rate).Saves i z req := hs
  obtain ⟨row, hr, _, hroute⟩ :=
    (resolveUpdateController_saves m l K N rate).choose_spec
      (validGroup_of_row hrow hrowGroup) hsave
  have erow : row = r := Option.some.inj (hr.symm.trans hrow)
  subst row
  rcases hroute with rfl | ⟨ordinal, rfl, hordinal⟩ | ⟨c, hroute, _⟩
  · have hresult := arithmetic_zero_value F m l K N b ηBits rounds p widths hw hwidth init hinit
      depth hN hdepth henv hgroup hkind read hread (hoperand := hoperand)
      rate A _ _ state hc hstate (.inl rfl)
    exact hresult
  · cases ordinal with
    | none =>
      exact forward_noop_value F m l K N b ηBits rounds p widths hw hwidth init hinit
        depth hN hdepth henv hgroup hkind read hread (hoperand := hoperand)
        rate (.kept (.inl none)) rfl rfl rfl A _ state hc hstate
    | some c =>
      have htarget :
          (sys.par ((keepProbe (some c), (route, some ⟨tag, z⟩) :: waiting),
            a)).forward.context.row = some {r with query := {r.query with ordinal := c}} := by
        change (i.forward.base.step p rounds N (rawInputStep (K := K) c)).row = _
        exact Context.row_rawInputStep m (K := K) (p := p) (rounds := rounds) (N := N) c hrow
      have hresult := hprobe c (hordinal c rfl) _ hc htarget
      exact hresult
  · change req = resolvedUpdateRoute (some c) call at hroute
    subst req
    by_cases hselected : raw = some c
    · obtain ⟨htarget, hvalid, _, _⟩ :=
        system_resolved_update_replay F m l K N b ηBits rounds p widths hw hwidth init hinit
          depth hN hdepth henv hgroup hkind read hread (hoperand := hoperand)
          rate call c a waiting z hrow hrowGroup hs
      have hresult := hreadDigit c hselected _ hc htarget hvalid
      simpa only [answer, resolvedUpdateRoute, Option.elim_some, ↓reduceIte, hselected]
        using hresult
    · simp only [answer, resolvedUpdateRoute, Option.elim_some, ↓reduceIte, hselected,
        Option.elim_none]


open Classical in
/-- Clamping selects the quarter-default stream or resolves the retained ordinal and reads its
raw update stream. An unresolved retained ordinal and the default's second signal give zero. -/
theorem system_clamped_value (rate readRate : ℕ) {a : α} (ordinal : Option ℕ)
    (call : RowSignalRead) (retained : ℕ → Bool) (entry : ℕ → ℕ → Dig)
    (quarterDefault : ℕ → Dig) (r : Row m) (state : ℕ × VertexMemory)
    (hrate : readRate + clampedUpdateOverhead m l N ≤ rate) :
    let sys := system (P) l N rate readOperand hoperand
    let route : Route K := .inr (.inr (.inr (.inl ordinal), call))
    let count := descriptorCandidateCount m l K N (groups r.query.budget) r.query.producingGroup
    let raw := nthCand count (fun c => retained c = true) r.query.ordinal
    let program := if ordinal.isNone then RowExprProgram.quarterDefault else .entry call.signal
    ∀ (A : sys.Meaning a) (waiting : List sys.Frame),
      let i := sys.par ((route, waiting), a)
      A.Inv state → A.Occurs i → i.forward.context.row = some r →
      r.query.producingGroup < groups r.query.budget →
      call.place ≤ readRate * r.slack →
      (ordinal.isSome → ∀ c < count, ∀ stack : List sys.Frame,
        let target := {r with query := {r.query with ordinal := c}}
        let child := sys.par ((.inl (.inl (.kept (.inl (some c)))), stack), a)
        A.Occurs child → child.forward.context.row = some target →
        A.value child state = (.inl (.inr (.inr (retained c))), state)) →
      (ordinal.isSome → ∀ c, raw = some c → ∀ j (stack : List sys.Frame),
        let target := {r with query := {r.query with ordinal := c}}
        let child := sys.par ((resolvedUpdateRoute (some c) ⟨call.signal, j⟩, stack), a)
        A.Occurs child → child.forward.context.row = some target →
        target.query.validCandidate m l K N = true →
        j + program.root.2.val.depth * gapBound program.expr +
          (descriptorSumWidth m l N r.slack + 8 + program.reserve) ≤ rate * r.slack →
        A.value child state = (.inr (entry c j), state)) →
      (ordinal.isNone → ∀ j (stack : List sys.Frame),
        let child := sys.par ((unscaledRoute true call.signal j, stack), a)
        A.Occurs child → child.forward.context.row = some r →
        j + program.root.2.val.depth * gapBound program.expr +
          (descriptorSumWidth m l N r.slack + 8 + program.reserve) ≤ rate * r.slack →
        A.value child state = (.inr (quarterDefault j), state)) →
      let digit :=
        if ordinal.isNone then
          if call.signal = 0 then shiftClipDigit (3 * r.slack + 3) quarterDefault call.place
          else zeroDig
        else raw.elim zeroDig (fun c => shiftClipDigit (3 * r.slack + 7) (entry c) call.place)
      A.value i state = (.inr digit, state) := by
  intro sys route count raw program A waiting i hstate hi hrow hrowGroup hplace
    hprobe hentry hdefault digit
  let digits := if ordinal.isNone then quarterDefault else raw.elim (fun _ => zeroDig) entry
  let tag := clampKind (P) (hread := hoperand) l N rate
  have hk : A.kind i = some tag := (A.kind_eq route waiting hi.1).symm.trans rfl
  have hp : call.place ≤ rate * r.slack :=
    hplace.trans (Nat.mul_le_mul_right _ (by omega))
  let readDigit (q : Route K) : Dig :=
    match q with
    | .inr (.inr (_, operand)) => digits operand.place
    | _ => zeroDig
  let model (q : Route K) (s : ℕ × VertexMemory) : Reply K × ℕ × VertexMemory :=
    (.inr (readDigit q), s)
  have hdigit :
      (if ordinal.isNone && decide (call.signal ≠ 0) then zeroDig
        else shiftClipDigit (3 * r.slack + (if ordinal.isNone then 3 else 7)) digits call.place) =
        digit := by
    cases ordinal with
    | none => by_cases h : call.signal = 0 <;> simp [digit, digits, h]
    | some ordinal =>
      cases hraw : raw with
      | none => simp [digit, digits, hraw, Cslib.StreamArithmetic.shiftClipDigit_zero]
      | some c => simp [digit, digits, hraw]
  have hrun := clamped_runsTo (P) (hread := hoperand) l N rate ordinal call a waiting state
    model digits hrow hp (fun _ _ => rfl) rfl
  rw [hdigit] at hrun
  apply A.value_eq_of_runsTo hi hk hstate
  refine (hrun.congr (Inv := (· = state)) ?_ rfl).1
  intro z req live hs hlive
  subst live
  have hsave : (clampController m K rate).Saves i z req := hs
  obtain ⟨row, hr, _, hreq⟩ := (clampController_saves m K rate).choose_spec hsave
  have erow : row = r := Option.some.inj (hr.symm.trans hrow)
  subst row
  have hcall : i.signalRead = call := rfl
  have haddress : i.clampedEntry = some ⟨ordinal, call⟩ := rfl
  have hselection : i.defaultSelection = ordinal.isNone := by
    simp [Parameters.defaultSelection, haddress]
  rcases hreq with rfl | ⟨j, hj, hroute⟩
  · obtain ⟨he, hc⟩ := saved_child_occurs (m := m) (K := K) A hi hk hs
    refine ⟨?_, rfl⟩
    rw [he]
    exact (arithmetic_zero_value F m l K N b ηBits rounds p widths hw hwidth init hinit
      depth hN hdepth henv hgroup hkind read hread (hoperand := hoperand)
      rate A _ _ state hc hstate (.inl rfl)).symm
  · change req = unscaledRoute i.defaultSelection i.signalRead.signal j at hroute
    rw [hcall, hselection] at hroute
    subst req
    obtain ⟨he, hc⟩ := saved_child_occurs (m := m) (K := K) A hi hk hs
    refine ⟨?_, rfl⟩
    rw [he]
    have hroom := system_clamped_update_bound F m l K N b ηBits rounds p widths hw hwidth init
      hinit depth hN hdepth henv hgroup hkind read hread (hoperand := hoperand)
      l N rate readRate ordinal call a waiting j hrate hrow hplace hs
    have hchild :
        (sys.par ((unscaledRoute ordinal.isNone call.signal j,
          (route, some ⟨tag, z⟩) :: waiting), a)).forward.context.row = some r := by
      exact hrow
    cases ordinal with
    | none => exact (hdefault rfl j _ hc hchild hroom).symm
    | some ordinal =>
      have hr : i.row = r := by simp [Parameters.row, hrow]
      have hpad : j ≤ (rate + 3) * r.slack + 11 := by
        have hj' : j ≤ call.place + (3 * r.slack + 7) + 4 := by
          simpa only [hcall, Parameters.clampShift, hr, hselection, Option.isNone_some,
            Bool.false_eq_true, ↓reduceIte, Row.slack, KeptVisitInput.slack] using hj
        rw [Nat.add_mul]
        omega
      have hd : digits j = raw.elim zeroDig (fun c => entry c j) := by
        change (raw.elim (fun _ => zeroDig) entry) j = _
        cases raw <;> rfl
      change ((.inr (digits j) : Reply K), state) = _
      rw [hd]
      exact (resolveUpdate_value F m l K N b ηBits rounds p widths hw hwidth init hinit
        depth hN hdepth henv hgroup hkind read hread (hoperand := hoperand)
        rate ⟨call.signal, j⟩ retained (fun c => entry c j) r state A
        ((route, some ⟨tag, z⟩) :: waiting) hstate hc hchild hrowGroup hpad
        (hprobe rfl) (fun c hraw stack hc hr hv => hentry rfl c hraw j stack hc hr hv hroom)).symm


private def leafAt (rate : ℕ) (a : α)
    (reader : (Parameters m K × ℕ × VertexMemory) × α → Reply K × ℕ × VertexMemory)
    (i : Parameters m K) (s : ℕ × VertexMemory) : Reply K × ℕ × VertexMemory :=
  match i.current with
  | .inl (.inl _) => (P).leaf ((i.forward.requestStack, s), a)
  | _ => operandLeaf (m := m) (l := l) (K := K) (N := N) (rate := rate) a reader i s

/-- Bounded call semantics for the forward and arithmetic controllers on one evaluator stack.
Leaf readers must preserve the chosen cursor and memory invariant. -/
noncomputable def systemMeaning (rate : ℕ) (a : α) (Inv : ℕ × VertexMemory → Prop)
    (capacity live : ℕ) (hlive : ∀ s, Inv s → (encState s).length ≤ live)
    (hForwardInv : ∀ (i : Invocation m K) s, i.base.ValidGroup →
      (P).kind i.request = none → Inv s →
      Inv ((P).leaf (((i.request, i.waiting.map fun q => (q, none)), s), a)).2)
    (hOperandInv : ∀ (i : Parameters m K) s, i.forward.base.ValidGroup → Inv s →
      Inv (readOperand ((i, s), a)).2) :
    (system (P) l N rate readOperand hoperand).Meaning a := by
  let base := (P)
  let sys := system base l N rate readOperand hoperand
  let step := Parameters.stepAt F m l K N b ηBits rounds p widths hw hwidth init hinit depth
    hN hdepth henv hgroup hkind read hread rate a
  let leaf := leafAt F m l K N b ηBits rounds p widths hw hwidth init hinit depth
    hN hdepth henv hgroup hkind read hread rate a readOperand
  let forward := system_forward_transition F m l K N b ηBits rounds p widths hw hwidth init
    hinit depth hN hdepth henv hgroup hkind read hread (hoperand := hoperand) rate
  let contribution := system_contribution_transition base (hread := hoperand) l N rate
    (system_candidate_base F m l K N b ηBits rounds p widths hw hwidth init hinit depth
      hN hdepth henv hgroup hkind read hread)
  have henter (a' : α) (q : Request K) (waiting : List base.Frame) :
      (base.par ((.row .enter, (q, none) :: waiting), a')).base =
        (base.par ((q, waiting), a')).base := rfl
  let incrementCharge := system_rowRead_transition base (hread := hoperand) l N rate true henter
  let inputCharge := system_rowRead_transition base (hread := hoperand) l N rate false henter
  let previousCharge := system_previous_transition F m l K N b ηBits rounds p widths hw hwidth
    init hinit depth hN hdepth henv hgroup hkind read hread (hoperand := hoperand) rate
  let clampCharge := system_clamp_transition F m l K N b ηBits rounds p widths hw hwidth
    init hinit depth hN hdepth henv hgroup hkind read hread (hoperand := hoperand) rate
  let defaultCharge := system_oldDefault_transition F m l K N b ηBits rounds p widths hw
    hwidth init hinit depth hN hdepth henv hgroup hkind read hread (hoperand := hoperand) rate
  let previousBound := max previousCharge.choose defaultCharge.choose
  let arithmeticCharge := max incrementCharge.choose (max inputCharge.choose previousBound)
  let priorCharge := max forward.choose (max contribution.choose arithmeticCharge)
  let resolveCharge := system_resolveUpdate_transition F m l K N b ηBits rounds p widths hw
    hwidth init hinit depth hN hdepth henv hgroup hkind read hread (hoperand := hoperand) rate
  let rankCharge (threshold : Bool) :=
    system_groupRank_transition F m l K N b ηBits rounds p widths hw hwidth init hinit depth
      hN hdepth henv hgroup hkind read hread (hoperand := hoperand) rate threshold
  let rowCharge := max priorCharge (max clampCharge.choose resolveCharge.choose)
  let operandCharge := system_rankOperand_transition F m l K N b ηBits rounds p widths hw
    hwidth init hinit depth hN hdepth henv hgroup hkind read hread (hoperand := hoperand) rate
  let rankCharges := max (rankCharge false).choose (rankCharge true).choose
  let exprCharge := system_expression_transition base (hread := hoperand) l N rate
    (by intro a waiting index; cases index <;> rfl) (fun _ _ _ => rfl)
  let exprBound := Finset.univ.sup fun p : RowExprProgram => (exprCharge p).choose
  let C := max (max rowCharge rankCharges) (max operandCharge.choose exprBound)
  let need (i : Parameters m K) := 2 * (encRoute K i.current).length + C * i.rank
  have hreplay (q : Route K) (f : sys.Frame) (stack : List sys.Frame) :
      sys.par ((q, f :: stack), a) = step (sys.par ((f.1, stack), a)) q :=
    parameters_cons F m l K N b ηBits rounds p widths hw hwidth init hinit depth
      hN hdepth henv hgroup hkind read hread rate a q f stack
  refine {
    step := step
    kind := fun i => sys.kind i.current
    leaf := leaf
    Legal := fun i => i.forward.base.ValidGroup ∧ need i ≤ capacity ∧
      ∀ q, i.current = .inl (.inl q) → i.forward.request = q
    rank := Parameters.rank
    need := need
    Inv := Inv
    W := max (capacity + 1) live
    par_cons := hreplay
    kind_eq := fun _ _ _ => rfl
    leaf_eq := ?_
    leaf_inv := ?_
    state_le := fun s hs => (hlive s hs).trans (Nat.le_max_right ..)
    entry_le := ?_
    call := ?_ }
  · rintro ((q | q) | (q | q)) waiting s _ _ _
    · exact system_leaf_reconstruct F m l K N b ηBits rounds p widths hw hwidth init hinit
        depth hN hdepth henv hgroup hkind read hread (project base l N rate (.inl (.inl q), waiting))
          s.1 s.2 a
    · rfl
    · rfl
    · rfl
  · intro i s hlegal hk hs
    have hguard : Inv (operandLeaf (m := m) (l := l) (K := K) (N := N) (rate := rate)
        a readOperand i s).2 := by
      unfold operandLeaf
      split
      · exact hOperandInv _ _ hlegal.1 hs
      · exact hs
    rcases hq : i.current with (q | q) | q
    · change kind base i.current = none at hk
      rw [hq] at hk
      have hNone : base.kind q = none := by simpa [kind] using hk
      have hRequest := hlegal.2.2 q hq
      have hLeaf : leaf i s = base.leaf ((i.forward.requestStack, s), a) := by
        simp only [leaf, leafAt, hq, base]
      rw [hLeaf]
      exact hForwardInv _ _ hlegal.1 ((congrArg base.kind hRequest).trans hNone) hs
    · simpa only [leaf, leafAt, hq] using hguard
    · simpa only [leaf, leafAt, hq] using hguard
  · intro q waiting hlegal
    have hc : 2 * (encRoute K q).length + C * (sys.par ((q, waiting), a)).rank ≤ capacity :=
      hlegal.2.1
    have hf : (sys.encFrame (q, none)).length = 2 * (encRoute K q).length + 1 := by
      change (encPair (encRoute K) (encOption sys.encZ) (q, none)).length = _
      rw [length_encPair, encOption_none]
      rfl
    exact (show (sys.encFrame (q, none)).length ≤ capacity + 1 by omega).trans
      (Nat.le_max_left ..)
  · intro q waiting k z req hlegal hk hs
    let i := sys.par ((q, waiting), a)
    let saved : sys.Frame := (q, some ⟨k, z⟩)
    let child := sys.par ((req, saved :: waiting), a)
    have hvalid : i.forward.base.ValidGroup := hlegal.1
    have hcapacity : need i ≤ capacity := hlegal.2.1
    rw [← hreplay req saved waiting]
    have priorFits {D : ℕ} (h : D ≤ priorCharge) : D ≤ C :=
      ((h.trans (Nat.le_max_left ..)).trans (Nat.le_max_left ..)).trans (Nat.le_max_left ..)
    have inputFits : inputCharge.choose ≤ C :=
      priorFits ((((Nat.le_max_left ..).trans (Nat.le_max_right ..)).trans
        (Nat.le_max_right ..)).trans (Nat.le_max_right ..))
    have exprFits (program : RowExprProgram) : (exprCharge program).choose ≤ C :=
      (Finset.le_sup (f := fun p : RowExprProgram => (exprCharge p).choose)
        (Finset.mem_univ program)).trans ((Nat.le_max_right ..).trans (Nat.le_max_right ..))
    have hcall : ∃ D ≤ C, child.forward.base.ValidGroup ∧ child.rank < i.rank ∧
        (sys.encFrame saved).length + 1 + (2 * (encRoute K req).length + D * child.rank) ≤
          2 * (encRoute K q).length + D * i.rank := by
      rcases q with (q | q) | (call | increment)
      · change (base.kind q).map Sum.inl = some k at hk
        obtain ⟨tag, htag, rfl⟩ := Option.map_eq_some_iff.mp hk
        exact ⟨forward.choose, priorFits (Nat.le_max_left ..),
          forward.choose_spec hvalid htag hs⟩
      · change none = some k at hk
        contradiction
      · change some (Sum.inr .contribution) = some k at hk
        cases hk
        exact ⟨contribution.choose, priorFits ((Nat.le_max_left ..).trans (Nat.le_max_right ..)),
          contribution.choose_spec hvalid hs⟩
      · rcases increment with ⟨op | ordinal, call⟩
        · cases op
          · change some (Sum.inr (.row false)) = some k at hk
            cases hk
            exact ⟨inputCharge.choose, inputFits,
              inputCharge.choose_spec (index := none) hvalid hs⟩
          · change some (Sum.inr (.row true)) = some k at hk
            cases hk
            exact ⟨incrementCharge.choose,
              priorFits ((Nat.le_max_left ..).trans
                ((Nat.le_max_right ..).trans (Nat.le_max_right ..))),
              incrementCharge.choose_spec (index := none) hvalid hs⟩
          · change some (Sum.inr .previous) = some k at hk
            cases hk
            exact ⟨previousCharge.choose,
              priorFits (((((Nat.le_max_left ..).trans (Nat.le_max_right ..)).trans
                (Nat.le_max_right ..)).trans (Nat.le_max_right ..)).trans (Nat.le_max_right ..)),
              previousCharge.choose_spec hvalid hs⟩
          · change some (Sum.inr .resolveUpdate) = some k at hk
            cases hk
            exact ⟨resolveCharge.choose, ((Nat.le_max_right ..).trans
              (Nat.le_max_right ..)).trans ((Nat.le_max_left ..).trans (Nat.le_max_left ..)),
              resolveCharge.choose_spec hvalid hs⟩
          · rename_i threshold
            change some (Sum.inr (.groupRank threshold)) = some k at hk
            cases hk
            have hC : (rankCharge threshold).choose ≤ C := by
              cases threshold
              · exact (Nat.le_max_left ..).trans
                  ((Nat.le_max_right ..).trans (Nat.le_max_left ..))
              · exact (Nat.le_max_right ..).trans
                  ((Nat.le_max_right ..).trans (Nat.le_max_left ..))
            exact ⟨_, hC, (rankCharge threshold).choose_spec hvalid hs⟩
          · rename_i node
            change some (Sum.inr (.expression node)) = some k at hk
            cases hk
            obtain ⟨program, node⟩ := node
            exact ⟨_, exprFits program, (exprCharge program).choose_spec
              (index := none) hvalid hs⟩
          · rename_i floor
            cases floor
            · change some (Sum.inr .oldDefault) = some k at hk
              cases hk
              exact ⟨defaultCharge.choose,
                priorFits (((((Nat.le_max_right ..).trans (Nat.le_max_right ..)).trans
                  (Nat.le_max_right ..)).trans (Nat.le_max_right ..)).trans (Nat.le_max_right ..)),
                defaultCharge.choose_spec hvalid hs⟩
            · change none = some k at hk
              contradiction
          · change none = some k at hk
            contradiction
        · cases ordinal with
          | inl ordinal =>
            change some (Sum.inr .clamp) = some k at hk
            cases hk
            exact ⟨clampCharge.choose, ((Nat.le_max_left ..).trans
              (Nat.le_max_right ..)).trans ((Nat.le_max_left ..).trans (Nat.le_max_left ..)),
              clampCharge.choose_spec hvalid hs⟩
          | inr address =>
            rcases address with ⟨mode, index⟩
            cases mode
            · change some (Sum.inr (.row false)) = some k at hk
              cases hk
              exact ⟨inputCharge.choose, inputFits,
                inputCharge.choose_spec (index := some index) hvalid hs⟩
            · let root := RowExprProgram.root (.entry call.signal)
              change some (Sum.inr (.expression root)) = some k at hk
              cases hk
              let program := RowExprProgram.entry call.signal
              exact ⟨_, exprFits program, (exprCharge program).choose_spec
                (index := some index) (node := root.2) hvalid hs⟩
            · rename_i threshold
              change some (Sum.inr (.rankOperand threshold)) = some k at hk
              cases hk
              exact ⟨_, (Nat.le_max_left ..).trans (Nat.le_max_right ..),
                operandCharge.choose_spec hvalid hs⟩
    obtain ⟨D, hD, hg, hrank, hcost⟩ := hcall
    have hspace : (sys.encFrame saved).length + 1 + need child ≤ need i := by
      obtain ⟨extra, he⟩ := Nat.exists_eq_add_of_le hD
      have hextra := Nat.mul_le_mul_left extra hrank.le
      change (sys.encFrame saved).length + 1 +
          (2 * (encRoute K req).length + C * child.rank) ≤
        2 * (encRoute K q).length + C * i.rank
      rw [he, Nat.add_mul, Nat.add_mul]
      omega
    have hchild : need child ≤ capacity := by omega
    have hframe : (sys.encFrame saved).length ≤ capacity := by omega
    have hrequest q' (hq' : req = .inl (.inl q')) : child.forward.request = q' := by
      subst req
      rfl
    exact ⟨⟨hg, hchild, hrequest⟩, hrank,
      hframe.trans ((Nat.le_add_right ..).trans (Nat.le_max_left ..)), hspace⟩

/-- The shared evaluator follows the finite scripts of its forward and arithmetic controllers. -/
theorem system_calls_of_meaning (rate : ℕ) (a : α)
    (X : (system (P) l N rate readOperand hoperand).Meaning a)
    (q : Route K) (waiting : List (system (P) l N rate readOperand hoperand).Frame)
    (s : ℕ × VertexMemory)
    (hq : X.Legal ((system (P) l N rate readOperand hoperand).par ((q, waiting), a)))
    (hs : X.Inv s) :
    let sys := system (P) l N rate readOperand hoperand
    Calls sys.body sys.encFrame encState a X.W waiting (((q, none), none), s)
      (X.need (sys.par ((q, waiting), a))) (X.value (sys.par ((q, waiting), a)) s) := by
  refine X.calls (fun i _ k _ registers _ => ?_) q waiting hq hs
  change (Kind ⊕ ArithmeticKind) at k
  rcases k with k | flag
  · let old := (contextProc m l K N b ηBits k).comap Invocation.context
      (invocationContext_inSpace m K)
    let proc := (old.comap Parameters.forward
      (encParameters_forward_budget m K (budget_id (.refl _)))).mapAsk
        (fun (_, req) => forwardRoute req) (forwardAsk_space m K)
    exact ⟨_, proc.runsTo_raw i (fun req => X.value (X.step i req)) registers⟩
  · cases flag with
    | contribution =>
      exact ⟨_, (contributionController m l K N rate).runsTo_raw i
        (fun req => X.value (X.step i req)) registers⟩
    | row increment =>
      exact ⟨_, (groupController m l K N rate increment).runsTo_raw i
        (fun req => X.value (X.step i req)) registers⟩
    | previous =>
      exact ⟨_, (previousController m l K N rate).runsTo_raw i
        (fun req => X.value (X.step i req)) registers⟩
    | oldDefault =>
      exact ⟨_, (oldDefaultController m K rate).runsTo_raw i
        (fun req => X.value (X.step i req)) registers⟩
    | clamp =>
      exact ⟨_, (clampController m K rate).runsTo_raw i
        (fun req => X.value (X.step i req)) registers⟩
    | resolveUpdate =>
      exact ⟨_, (resolveUpdateController m l K N rate).runsTo_raw i
        (fun req => X.value (X.step i req)) registers⟩
    | groupRank threshold =>
      exact ⟨_, (groupRankController m l K N rate threshold).runsTo_raw i
        (fun req => X.value (X.step i req)) registers⟩
    | expression node =>
      obtain ⟨p, n⟩ := node
      exact ⟨_, (expressionController m l K N rate p n).runsTo_raw i
        (fun req => X.value (X.step i req)) registers⟩
    | rankOperand threshold =>
      exact ⟨_, (rankOperandController m l K N rate threshold).runsTo_raw i
        (fun req => X.value (X.step i req)) registers⟩

end ForwardCharge

end ContributionStack

end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal
