/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.VectorPrefixCombine
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcSystemEval
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcGuard
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# Reconstructing vector prefix calls

A prefix request carries a signed displacement from the waiting digit place. A group keeps the
prefix count it was selected from and reconstructs its slack from the table clock. A flat operand
records its displacement for the cursor test and earlier digit read. These requests suffice to
recompute the working context from the stack.

## Main results

* `VectorPrefixContext.budget_step`: advance a reconstructed context in the register budget.
* `VectorPrefixContext.length_step_le`: bound context growth by the size of the new request.
* `VectorPrefixProcKind.system`: run the prefix, group and operand procedures on a single stack.
* `VectorPrefixProcKind.proc_callRank_lt`: every saved request descends in the schedule's rank.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib Cslib.RowCompression Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace
open Cslib.SignedDigitStream Cslib.StreamArithmetic

/-- The kinds of requests within one vector prefix evaluation. -/
inductive VectorPrefixCall where
  /-- Read a partial sum. A missing displacement starts at the initial partial sum. -/
  | prefixSum
  /-- Read the aligned group of the current prefix addition. -/
  | group
  /-- Read one flat operand of the group. -/
  | operand
  /-- Check the walk at the cursor. -/
  | check
  /-- Read the scheduled digit of the earlier line. -/
  | digit
  /-- Answer zero and preserve the cursor. -/
  | noop
  deriving Fintype

/-- A request tag and an optional relative operand place. -/
structure VectorPrefixRequest where
  /-- Which operation the evaluator requests. -/
  call : VectorPrefixCall
  /-- Relative place when the caller issues an arithmetic request. -/
  offset : Option VectorSumOffset

noncomputable section

/-- Frame the finite call tag before the optional signed binary operand displacement. -/
enc_structure encVectorPrefixRequest : VectorPrefixRequest where
  call : (encFinite VectorPrefixCall), offset : (encOption encVectorSumOffset)

end

/-- Parameters reconstructed while evaluating a single vector prefix. -/
structure VectorPrefixContext where
  /-- Budget of the vector table, encoded in unary to cover group reconstruction. -/
  clock : ℕ
  /-- Number of groups in the current prefix, including the selected group. -/
  count : ℕ
  /-- Digit place relative to the current arithmetic unit. -/
  place : ℕ
  /-- Whether the group request reached its first digit. -/
  aligned : Bool
  /-- The current request, so its encoding can be charged to the caller. -/
  request : VectorPrefixRequest
  /-- Flat operand request, retained while checking and reading the earlier line. -/
  pending : Option VectorSumOffset

noncomputable section

/-- Frame the unary clock, binary count and place, alignment bit and call tag before the operand. -/
enc_structure encVectorPrefixContext : VectorPrefixContext where
  clock : encUnary, count : encNat, place : encNat, aligned : encBool,
  request : encVectorPrefixRequest, pending : (encOption encVectorSumOffset)

end

namespace VectorPrefixContext

/-- The operation associated with this context. -/
abbrev call (p : VectorPrefixContext) : VectorPrefixCall := p.request.call

/-- The current group is the last one in the partial sum. -/
def slack (p : VectorPrefixContext) : ℕ := dyadicSlack (groups p.clock) (p.count - 1)

private def stepCall (lines : ℕ) (tag : VectorPrefixCall) (p : VectorPrefixContext)
    (q : Option VectorSumOffset) : VectorPrefixContext :=
  match tag with
  | .prefixSum =>
    match vecSumAbsolute p.place q with
    | none => p
    | some (_, j) => { p with count := p.count - 1, place := j }
  | .group =>
    let target := (vecSumAbsolute p.place q).bind fun (_, j) =>
      vecPrefixGroupPlace lines p.clock p.slack j
    { p with place := target.getD p.place, aligned := target.isSome }
  | .operand => { p with pending := q }
  | .check | .digit | .noop => p

/-- Interpret the compact request above its waiting caller. -/
def step (lines : ℕ) (p : VectorPrefixContext) (q : VectorPrefixRequest) : VectorPrefixContext :=
  { stepCall lines q.call p q.offset with request := q }

/-- The reconstructed context records the current request. -/
@[simp] theorem step_request (lines : ℕ) (p : VectorPrefixContext) (q : VectorPrefixRequest) :
    (p.step lines q).request = q := by simp [step]

/-- The group slack never exceeds the table clock plus one, including at the empty prefix. -/
theorem slack_le (p : VectorPrefixContext) : p.slack ≤ p.clock + 1 :=
  dyadicSlack_groups_le _ _

/-- Recover the group's binary slack from the current clock and prefix count. -/
theorem budget_slack {α : Type} {enc : α ↪ List Bool} {S : α → ℕ} {p : α → VectorPrefixContext}
    (hp : ComputableInSpace p enc encVectorPrefixContext S) :
    ComputableInSpace (fun x => (p x).slack) enc encNat S :=
  budget_vectorGroupSlack (budget_unaryToNat (encVectorPrefixContext_clock_budget hp))
    (budget_natPred (encVectorPrefixContext_count_budget hp))

open Classical in
private theorem budget_stepCall (lines : ℕ) (tag : VectorPrefixCall) {α : Type}
    {enc : α ↪ List Bool} {S : α → ℕ} {p : α → VectorPrefixContext}
    {q : α → Option VectorSumOffset} (hp : ComputableInSpace p enc encVectorPrefixContext S)
    (hq : ComputableInSpace q enc (encOption encVectorSumOffset) S) :
    ComputableInSpace (fun x => stepCall lines tag (p x) (q x)) enc encVectorPrefixContext S := by
  let hM := encVectorPrefixContext_clock_budget hp
  let hcount := encVectorPrefixContext_count_budget hp
  let hplace := encVectorPrefixContext_place_budget hp
  let halign := encVectorPrefixContext_aligned_budget hp
  let hcall := encVectorPrefixContext_request_budget hp
  let hpending := encVectorPrefixContext_pending_budget hp
  let habs := budget_vecSumAbsolute hplace hq
  let hj := (budget_optionGetD (0, 0) habs).snd'
  cases tag with
  | prefixSum =>
    refine (budget_ite (budget_optionIsSome habs)
      (encVectorPrefixContext_mk_budget hM (budget_natPred hcount) hj halign hcall hpending)
      hp).of_enc_eq ?_
    intro x
    cases h : vecSumAbsolute (p x).place (q x) <;> simp [stepCall, h]
  | group =>
    let htarget := budget_ite (budget_optionIsSome habs)
      (budget_vecPrefixGroupPlace lines (budget_unaryToNat hM) (budget_slack hp) hj)
      (budget_const none)
    have he : ComputableInSpace (fun x => (vecSumAbsolute (p x).place (q x)).bind
        fun (_, j) => vecPrefixGroupPlace lines (p x).clock (p x).slack j)
        enc (encOption encNat) S := by
      refine htarget.of_enc_eq ?_
      intro x
      cases h : vecSumAbsolute (p x).place (q x) with
      | none => simp
      | some z => rcases z with ⟨i, j⟩; simp
    let hsome := budget_optionIsSome he
    let hd := budget_ite hsome (budget_optionGetD 0 he) hplace
    refine (encVectorPrefixContext_mk_budget hM hcount hd hsome hcall hpending).of_enc_eq ?_
    intro x
    cases h : vecSumAbsolute (p x).place (q x) with
    | none => simp [stepCall, h]
    | some z =>
      obtain ⟨i, j⟩ := z
      cases htarget' : vecPrefixGroupPlace lines (p x).clock (p x).slack j <;>
        simp [stepCall, h, htarget']
  | operand => exact encVectorPrefixContext_mk_budget hM hcount hplace halign hcall hq
  | check | digit | noop => exact hp

/-- Advance a reconstructed context with the stored call, in the same register budget. -/
theorem budget_step {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {p : α → VectorPrefixContext} {q : α → VectorPrefixRequest} (lines : ℕ)
    (hp : ComputableInSpace p enc encVectorPrefixContext S)
    (hq : ComputableInSpace q enc encVectorPrefixRequest S) :
    ComputableInSpace (fun x => (p x).step lines (q x)) enc encVectorPrefixContext S := by
  let tag := encVectorPrefixRequest_call_budget hq
  have h := finite_cases (tagEncoding := encFinite VectorPrefixCall)
    (branch := fun tag x => stepCall lines tag (p x) (q x).offset) tag
    (fun tag => budget_stepCall lines tag hp (encVectorPrefixRequest_offset_budget hq))
  exact encVectorPrefixContext_mk_budget (encVectorPrefixContext_clock_budget h)
    (encVectorPrefixContext_count_budget h) (encVectorPrefixContext_place_budget h)
    (encVectorPrefixContext_aligned_budget h) hq (encVectorPrefixContext_pending_budget h)

private theorem length_context (p : VectorPrefixContext) :
    (encVectorPrefixContext p).length =
      2 * p.clock + 2 * p.count.size + 2 * p.place.size +
        2 * (encVectorPrefixRequest p.request).length + 7 +
        (encOption encVectorSumOffset p.pending).length := by
  have hc := Nat.size_eq_bits_len p.count
  have hp := Nat.size_eq_bits_len p.place
  simp [encVectorPrefixContext_apply, encUnary_apply, encBool_apply]
  omega

private theorem length_offset_le (q : VectorPrefixRequest) :
    (encOption encVectorSumOffset q.offset).length ≤ (encVectorPrefixRequest q).length := by
  rw [encVectorPrefixRequest_apply, length_encPair]
  dsimp only
  omega

private theorem size_absolute_le {p : ℕ} {q : Option VectorSumOffset} {i j : ℕ}
    (h : vecSumAbsolute p q = some (i, j)) :
    j.size ≤ p.size + (encOption encVectorSumOffset q).length + 1 := by
  cases q with
  | none => simp [vecSumAbsolute] at h
  | some r =>
    have hl : r.distance.size ≤ (encOption encVectorSumOffset (some r)).length := by
      rw [encOption_some, List.length_cons, encVectorSumOffset_apply, length_encPair,
        length_encPair]
      dsimp only
      rw [length_encNat_eq_size r.distance]
      omega
    obtain ⟨_, rfl⟩ := Option.some.inj (show some (r.operand,
      if r.forward then p + r.distance else p - r.distance) = some (i, j) from h)
    split
    · have hsize := length_encNat_add_le_add p r.distance
      simp only [length_encNat_eq_size] at hsize
      omega
    · exact (Nat.size_le_size (Nat.sub_le _ _)).trans (by omega)

private theorem length_stepCall_le (lines : ℕ) (p : VectorPrefixContext)
    (q : VectorPrefixRequest) :
    (encVectorPrefixContext (stepCall lines q.call p q.offset)).length ≤
      (encVectorPrefixContext p).length + 2 * ((encVectorPrefixRequest q).length + 1) := by
  have hlen := length_offset_le q
  rcases q with ⟨tag, offset⟩
  cases tag with
  | prefixSum =>
    change (encVectorPrefixContext (stepCall lines .prefixSum p offset)).length ≤ _
    cases h : vecSumAbsolute p.place offset with
    | none => simp [stepCall, h]
    | some ij =>
      obtain ⟨i, j⟩ := ij
      have hj := size_absolute_le h
      have hc := Nat.size_le_size (Nat.sub_le p.count 1)
      simp only [stepCall, h, length_context]
      dsimp only at hlen ⊢
      omega
  | group =>
    change (encVectorPrefixContext (stepCall lines .group p offset)).length ≤ _
    cases h : vecSumAbsolute p.place offset with
    | none => simp [stepCall, h]
    | some ij =>
      obtain ⟨i, j⟩ := ij
      have hj := size_absolute_le h
      cases ht : vecPrefixGroupPlace lines p.clock p.slack j with
      | none => simp [stepCall, h, ht]
      | some u =>
        have hu := Nat.size_le_size (show u ≤ j from by
          have := vecPrefixGroupPlace_eq_some_iff.mp ht
          omega)
        simp only [stepCall, h, Option.bind_some, ht, Option.getD_some, length_context]
        dsimp only at hlen ⊢
        omega
  | operand =>
    simp only [stepCall, length_context]
    dsimp only at hlen
    omega
  | check | digit | noop =>
    simp only [stepCall]
    omega

/-- Recomputing a child can add only a constant times the length of its request to the
encoded context. No frame has to keep a copy of the absolute place or unary clock. -/
theorem length_step_le (lines : ℕ) (p : VectorPrefixContext) (q : VectorPrefixRequest) :
    (encVectorPrefixContext (p.step lines q)).length ≤
      (encVectorPrefixContext p).length + 4 * ((encVectorPrefixRequest q).length + 1) := by
  let next := stepCall lines q.call p q.offset
  have hnext := length_stepCall_le lines p q
  have hstamp : (encVectorPrefixContext (p.step lines q)).length ≤
      (encVectorPrefixContext next).length + 2 * (encVectorPrefixRequest q).length := by
    simp only [step, length_context, next]
    omega
  change (encVectorPrefixContext next).length ≤ _ at hnext
  omega

/-- Recover the pending earlier operand from its compact request and the current group place. -/
noncomputable def operandPlan (walk : ℕ) (p : VectorPrefixContext) : Option VecGroupDigitPlan :=
  vectorOperandPlan p.clock walk p.slack p.place p.pending

/-- The unary table clock pays for decoding the group word, even on an arbitrary stack. -/
theorem budget_operandPlan {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {p : α → VectorPrefixContext} (walk : ℕ)
    (hp : ComputableInSpace p enc encVectorPrefixContext S) :
    ComputableInSpace (fun x => (p x).operandPlan walk) enc (encOption encVecGroupDigitPlan) S := by
  have hM := encVectorPrefixContext_clock_budget hp
  refine budget_vectorOperandPlan walk (budget_unaryToNat hM) (budget_slack hp)
    (encVectorPrefixContext_place_budget hp) (encVectorPrefixContext_pending_budget hp) ?_
  refine .trans ⟨1, fun x => ?_⟩ hM.length_le
  simpa only [one_mul, encUnary_apply, List.length_replicate] using (p x).slack_le

private theorem slack_budget_unary (p : VectorPrefixContext) :
    p.slack ≤ (encVectorPrefixContext p).length := by
  rw [length_context]
  have := p.slack_le
  omega

private theorem budget_groupParameters :
    ComputableInSpace (fun p : VectorPrefixContext => (p.slack, p.place))
      encVectorPrefixContext (encPair encUnary encNat)
      fun p => (encVectorPrefixContext p).length := by
  have hp := budget_id (enc := encVectorPrefixContext) (.refl _)
  have hd := budget_comp (of_inO ComputableInO.natToUnary) (budget_slack hp)
    (.of_le slack_budget_unary)
  exact budget_prod hd (encVectorPrefixContext_place_budget hp)

end VectorPrefixContext

namespace VectorPrefixRequest

private def prefixAsk (q : Option VectorSumOffset) : VectorPrefixRequest :=
  match q with
  | none => ⟨.noop, none⟩
  | some r =>
    if r.operand = 0 then ⟨.group, q⟩
    else if r.operand = 1 then ⟨.prefixSum, q⟩
    else ⟨.noop, none⟩

private def groupAsk (q : Option VectorSumOffset) : VectorPrefixRequest :=
  if q.isSome then ⟨.operand, q⟩ else ⟨.noop, none⟩

private def operandAsk : VectorOperandRequest → VectorPrefixRequest
  | .check => ⟨.check, none⟩
  | .digit => ⟨.digit, none⟩
  | .resume => ⟨.noop, none⟩

private theorem budget_prefixAsk {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {q : α → Option VectorSumOffset}
    (hq : ComputableInSpace q enc (encOption encVectorSumOffset) S) :
    ComputableInSpace (fun x => prefixAsk (q x)) enc encVectorPrefixRequest S := by
  let operand := encVectorSumOffset_operand_budget (budget_optionGetD ⟨0, false, 0⟩ hq)
  let hcall (tag : VectorPrefixCall) := encVectorPrefixRequest_mk_budget (budget_const tag) hq
  have hzero : ComputableInSpace (fun _ : α => ⟨.noop, none⟩) enc encVectorPrefixRequest S :=
    budget_const (⟨.noop, none⟩ : VectorPrefixRequest)
  refine (budget_ite (budget_optionIsSome hq)
    (budget_ite (budget_natEq operand (budget_const 0)) (hcall .group)
      (budget_ite (budget_natEq operand (budget_const 1)) (hcall .prefixSum) hzero)) hzero
      ).of_enc_eq ?_
  intro x
  cases h : q x with
  | none => simp [prefixAsk]
  | some r =>
    by_cases h0 : r.operand = 0
    · simp [prefixAsk, h0]
    · by_cases h1 : r.operand = 1 <;> simp [prefixAsk, h0, h1]

private theorem budget_groupAsk {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {q : α → Option VectorSumOffset}
    (hq : ComputableInSpace q enc (encOption encVectorSumOffset) S) :
    ComputableInSpace (fun x => groupAsk (q x)) enc encVectorPrefixRequest S :=
  budget_ite (budget_optionIsSome hq)
    (encVectorPrefixRequest_mk_budget (budget_const VectorPrefixCall.operand) hq)
    (budget_const (encB := encVectorPrefixRequest) ⟨.noop, none⟩)

end VectorPrefixRequest

/-- Arithmetic procedures in the vector-prefix schedule. The other requests are leaves. -/
inductive VectorPrefixProcKind where
  /-- Sum a group and the earlier prefix. -/
  | prefixSum
  /-- Scan the current group's operands. -/
  | group
  /-- Read a guarded operand. -/
  | operand
  deriving Fintype

namespace VectorPrefixProcKind

/-- Decode the procedure kind without reconstructing the context. -/
def ofCall : VectorPrefixCall → Option VectorPrefixProcKind
  | .prefixSum => some .prefixSum
  | .group => some .group
  | .operand => some .operand
  | .check | .digit | .noop => none

private noncomputable def prefixSumProc :
    Proc encVectorPrefixContext encVectorPrefixRequest encDig encDig :=
  let hp := budget_id (enc := encVectorPrefixContext) (.refl _)
  let it := vectorPrefixFoldProc.comap VectorPrefixContext.place
    (encVectorPrefixContext_place_budget hp)
  let enabled := budget_boolNot (budget_natEq (encVectorPrefixContext_count_budget hp)
    (budget_const 0))
  (it.guard zeroDig enabled).mapAsk (fun (_, q) => VectorPrefixRequest.prefixAsk q)
    (VectorPrefixRequest.budget_prefixAsk
      (snd encVectorPrefixContext (encOption encVectorSumOffset)))

private noncomputable def groupProc (lines walk : ℕ) :
    Proc encVectorPrefixContext encVectorPrefixRequest encDig encDig :=
  let hp := budget_id (enc := encVectorPrefixContext) (.refl _)
  let it := (vectorGroupProc lines walk).comap (fun p => (p.slack, p.place))
    VectorPrefixContext.budget_groupParameters
  (it.guard zeroDig (encVectorPrefixContext_aligned_budget hp)).mapAsk
    (fun (_, q) => VectorPrefixRequest.groupAsk q)
    (VectorPrefixRequest.budget_groupAsk
      (snd encVectorPrefixContext (encOption encVectorSumOffset)))

private noncomputable def operandProc (walk : ℕ) :
    Proc encVectorPrefixContext encVectorPrefixRequest encDig encDig :=
  let hp := budget_id (enc := encVectorPrefixContext) (.refl _)
  let hplan := VectorPrefixContext.budget_operandPlan walk hp
  let hpos := encVecGroupDigitPlan_positive_budget
    (budget_optionGetD ⟨0, false, ⟨⟨0, []⟩, 0⟩⟩ hplan)
  let it := vectorOperandProc.comap _ hpos
  (it.guard zeroDig (budget_optionIsSome hplan)).mapAsk
    (fun (_, q) => VectorPrefixRequest.operandAsk q)
    (budget_finite VectorPrefixRequest.operandAsk
      (snd encVectorPrefixContext encVectorOperandRequest))

/-- The native procedure for each vector prefix operation, using the reconstructed parameters. -/
noncomputable def proc (lines walk : ℕ) : VectorPrefixProcKind →
    Proc encVectorPrefixContext encVectorPrefixRequest encDig encDig
  | .prefixSum => prefixSumProc
  | .group => groupProc lines walk
  | .operand => operandProc walk

/-- The current request followed by the waiting frames, where each frame stores its request
and an optional tagged arithmetic state. -/
noncomputable abbrev encRegisters (lines walk : ℕ) :=
  encPair encVectorPrefixRequest (encList (encPair encVectorPrefixRequest
    (encOption (encSigma (encFinite VectorPrefixProcKind) fun k => (proc lines walk k).enc))))

/-- The reconstructed parameters and current request, framed before the shared state. -/
noncomputable abbrev encLeafRegisters {σ : Type} (encS : σ ↪ List Bool) :=
  encPair (encPair encVectorPrefixContext encVectorPrefixRequest) encS

private theorem budget_parameters {α : Type} {encA : α ↪ List Bool}
    {init : α → VectorPrefixContext} (lines walk : ℕ)
    (hinit : ComputableInSpace init encA encVectorPrefixContext fun a => Nat.log2 (encA a).length) :
    ComputableInSpace (ProcSystem.reconstruct init (VectorPrefixContext.step lines))
      (encPair (encRegisters lines walk) encA) encVectorPrefixContext fun x =>
        (encRegisters lines walk x.1).length + Nat.log2 (encA x.2).length :=
  ProcSystem.reconstruct_space hinit
    (VectorPrefixContext.budget_step lines (fst encVectorPrefixContext encVectorPrefixRequest)
      (snd encVectorPrefixContext encVectorPrefixRequest))
    (VectorPrefixContext.length_step_le lines)

/-- The vector-prefix procedures share one stack. The caller supplies the initial context and
leaf operations for the cursor test and earlier digit. Each arithmetic procedure keeps just its
own finite tag and relative request while its parameters are recomputed from the stack. -/
noncomputable def system {α σ : Type} (encA : α ↪ List Bool) (encS : σ ↪ List Bool)
    (lines walk : ℕ) (init : α → VectorPrefixContext)
    (hinit : ComputableInSpace init encA encVectorPrefixContext fun a => Nat.log2 (encA a).length)
    (leaf : (((VectorPrefixContext × VectorPrefixRequest) × σ) × α) → Dig × σ)
    (hleaf : ComputableInSpace leaf (encPair (encLeafRegisters encS) encA) (encPair encDig encS)
      fun x => (encLeafRegisters encS x.1).length + Nat.log2 (encA x.2).length) :
    ProcSystem encA encVectorPrefixContext encVectorPrefixRequest encDig encS where
  κ := VectorPrefixProcKind
  finite := inferInstance
  kind q := ofCall q.call
  proc k := (proc lines walk k).raw
  par := ProcSystem.reconstruct init (VectorPrefixContext.step lines)
  leaf := fun ((regs, s), a) =>
    leaf (((ProcSystem.reconstruct init (VectorPrefixContext.step lines) (regs, a), regs.1), s), a)
  kind_space := budget_finite ofCall
    (encVectorPrefixRequest_call_budget (budget_id (.refl _)))
  par_space := budget_parameters lines walk hinit
  leaf_space := by
    let encR := encRegisters lines walk
    let encStack := encPair encR encS
    have hregs := budget_registers (encR := encStack) (encA := encA) (.refl _)
    have hp := budget_subst (budget_parameters lines walk hinit)
      ((ComputableInLogSpace.fst encR encS).comp' (.fst encStack encA)) (.refl _)
      (.of_le fun x => by
        change (encR x.1.1).length + Nat.log2 (encA x.2).length ≤
          (encPair encR encS x.1).length + Nat.log2 (encA x.2).length
        have hlen : (encPair encR encS x.1).length =
            2 * (encR x.1.1).length + (encS x.1.2).length + 1 := by
          rw [length_encPair]
          omega
        rw [hlen]
        omega)
    have hout := budget_prod (budget_prod hp hregs.fst'.fst') hregs.snd'
    exact budget_let (S := fun a => Nat.log2 (encA a).length)
      hout hleaf (.refl _) (.of_le fun _ => Nat.le_add_left _ _)

/-- The order on the vector prefix calls. A prefix can read the group at its current count or
recurse at a smaller count. The group and operand phases stay at the same count. -/
def callRank (p : VectorPrefixContext) : ℕ :=
  4 * p.count + match p.call with
    | .prefixSum => 3
    | .group => 2
    | .operand => 1
    | .check | .digit | .noop => 0

private theorem prefixRank_lt (lines : ℕ) {p : VectorPrefixContext} (hp : p.call = .prefixSum)
    (hc : 0 < p.count) (r : Option VectorSumOffset) :
    callRank (p.step lines (VectorPrefixRequest.prefixAsk r)) < callRank p := by
  cases r with
  | none => simp [callRank, VectorPrefixRequest.prefixAsk, VectorPrefixContext.step,
      VectorPrefixContext.stepCall, hp]
  | some o =>
    by_cases h0 : o.operand = 0
    · simp [callRank, VectorPrefixRequest.prefixAsk, VectorPrefixContext.step,
        VectorPrefixContext.stepCall, hp, h0]
    · by_cases h1 : o.operand = 1
      · simp [callRank, VectorPrefixRequest.prefixAsk, VectorPrefixContext.step,
          VectorPrefixContext.stepCall, vecSumAbsolute, hp, h1]
        omega
      · simp [callRank, VectorPrefixRequest.prefixAsk, VectorPrefixContext.step,
          VectorPrefixContext.stepCall, hp, h0, h1]

/-- Every saved call of a vector prefix procedure descends in the reconstructed context's rank. -/
theorem proc_callRank_lt (lines walk : ℕ) {p : VectorPrefixContext} {k : VectorPrefixProcKind}
    {z : (proc lines walk k).Z} {q : VectorPrefixRequest} (hkind : ofCall p.call = some k)
    (h : (proc lines walk k).Saves p z q) : callRank (p.step lines q) < callRank p := by
  cases k with
  | prefixSum =>
    have hp : p.call = .prefixSum := by cases he : p.call <;> simp [ofCall, he] at hkind ⊢
    obtain ⟨r, hr, rfl⟩ := h
    have hc : 0 < p.count := by
      by_contra! hle
      have he : p.count = 0 := by omega
      simp [Proc.guard, he] at hr
    exact prefixRank_lt lines hp hc r
  | group =>
    have hp : p.call = .group := by cases he : p.call <;> simp [ofCall, he] at hkind ⊢
    obtain ⟨r, -, rfl⟩ := h
    cases r <;> simp [callRank, VectorPrefixRequest.groupAsk, VectorPrefixContext.step,
      VectorPrefixContext.stepCall, hp]
  | operand =>
    have hp : p.call = .operand := by cases he : p.call <;> simp [ofCall, he] at hkind ⊢
    obtain ⟨r, -, rfl⟩ := h
    cases r <;> simp [callRank, VectorPrefixRequest.operandAsk, VectorPrefixContext.step,
      VectorPrefixContext.stepCall, hp]

private theorem length_request_le (q : VectorPrefixRequest) :
    (encVectorPrefixRequest q).length ≤
      (encOption encVectorSumOffset q.offset).length + (2 * Nat.card VectorPrefixCall + 1) := by
  have htag := length_encFinite_lt q.call
  rw [encVectorPrefixRequest_apply, length_encPair]
  dsimp only
  omega

private theorem length_prefixAsk_le (r : Option VectorSumOffset) :
    (encVectorPrefixRequest (VectorPrefixRequest.prefixAsk r)).length ≤
      (encOption encVectorSumOffset r).length + (2 * Nat.card VectorPrefixCall + 1) := by
  refine (length_request_le _).trans (Nat.add_le_add_right ?_ _)
  cases r with
  | none => rfl
  | some r =>
    by_cases h0 : r.operand = 0
    · simp [VectorPrefixRequest.prefixAsk, h0]
    · by_cases h1 : r.operand = 1 <;> simp [VectorPrefixRequest.prefixAsk, h0, h1]

private theorem length_groupAsk_le (r : Option VectorSumOffset) :
    (encVectorPrefixRequest (VectorPrefixRequest.groupAsk r)).length ≤
      (encOption encVectorSumOffset r).length + (2 * Nat.card VectorPrefixCall + 1) := by
  refine (length_request_le _).trans (Nat.add_le_add_right ?_ _)
  cases r <;> rfl

/-- The arithmetic state saved by a vector procedure and the new request together use
space linear in the current group slack, independently of the absolute digit place. -/
theorem proc_saved_length_le (lines walk : ℕ) :
    ∃ C : ℕ, ∀ {p : VectorPrefixContext} {k : VectorPrefixProcKind} {z : (proc lines walk k).Z}
      {q : VectorPrefixRequest}, (proc lines walk k).Saves p z q →
        ((proc lines walk k).enc z).length + (encVectorPrefixRequest q).length ≤
          C * (p.slack + 1) := by
  obtain ⟨B, hB⟩ := vectorOperandProc_length
  let c := 80 * walk + lines + 2
  let tag := 2 * Nat.card VectorPrefixCall + 1
  refine ⟨15 * c + 300 + tag + B, ?_⟩
  intro p k z q h
  have hscale (n : ℕ) : n ≤ n * (p.slack + 1) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left n (Nat.succ_pos p.slack)
  cases k with
  | prefixSum =>
    obtain ⟨r, hr, rfl⟩ := h
    have hs : vectorPrefixFoldProc.Saves p.place z r := by
      by_cases h0 : p.count = 0
      · simp [Proc.guard, h0] at hr
      · simpa [Proc.guard, Proc.comap, h0] using hr
    obtain ⟨hz, hq, -⟩ := vectorPrefixFoldProc_saves hs
    have hlen := length_prefixAsk_le r
    change (vectorPrefixFoldProc.enc z).length +
      (encVectorPrefixRequest (VectorPrefixRequest.prefixAsk r)).length ≤ _
    change _ ≤ (encOption encVectorSumOffset r).length + tag at hlen
    have hb := hscale (15 * c + 300 + tag + B)
    omega
  | group =>
    obtain ⟨r, hr, rfl⟩ := h
    have hs : (vectorGroupProc lines walk).Saves (p.slack, p.place) z r := by
      by_cases ha : p.aligned
      · simpa [Proc.guard, Proc.comap, ha] using hr
      · simp [Proc.guard, ha] at hr
    obtain ⟨hz, hq, -⟩ := vectorGroupProc_saves hs
    have hw : (vecGroupCount lines walk p.slack).size ≤ c * (p.slack + 1) + 1 :=
      vecGroupCount_size_le lines walk p.slack
    have hlen := length_groupAsk_le r
    change ((vectorGroupProc lines walk).enc z).length +
      (encVectorPrefixRequest (VectorPrefixRequest.groupAsk r)).length ≤ _
    change _ ≤ (encOption encVectorSumOffset r).length + tag at hlen
    change ((vectorGroupProc lines walk).enc z).length ≤ (12 * c + 132) * (p.slack + 1) at hz
    have hb := hscale (168 + tag + B)
    rw [Nat.add_mul, Nat.mul_assoc] at hz
    rw [show 15 * c + 300 + tag + B = 15 * c + 132 + (168 + tag + B) by omega,
      Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
    omega
  | operand =>
    obtain ⟨r, -, rfl⟩ := h
    have hl := length_request_le (VectorPrefixRequest.operandAsk r)
    have hzero : (VectorPrefixRequest.operandAsk r).offset = none := by cases r <;> rfl
    rw [hzero] at hl
    have hn : (encOption encVectorSumOffset none).length ≤ 1 := by decide
    change (vectorOperandProc.enc z).length +
      (encVectorPrefixRequest (VectorPrefixRequest.operandAsk r)).length ≤ _
    change _ ≤ (encOption encVectorSumOffset none).length + tag at hl
    have hz := hB z
    have hscale := hscale (15 * c + 300 + tag + B)
    omega

end VectorPrefixProcKind

end Matrix.HierarchyParams.H4RankEnvironment
