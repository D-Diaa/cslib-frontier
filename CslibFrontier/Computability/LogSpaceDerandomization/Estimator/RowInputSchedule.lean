/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CallBudget
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorIncrementProc
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RetentionInputProc
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import Mathlib.Tactic.DeriveFintype

/-!
# Routing row input digits

A row input reads the previous group's clamped entry and this group's
descriptor sum. The two scans pass only an operand and a relative digit place
to their callees. The table budget and absolute places are reconstructed.
The previous-entry request moves to the preceding group. Descriptor requests
stay in the group that produced them.

## Main definitions

* `RowInputRequest`: requests stored on the row stack.
* `RowInputContext.step`: reconstruction of a callee's group and place.
* `RowInputContext.proc`: the input and increment scans with these requests.

## Main results

* `RowInputContext.proc_saves`: the saved frame and child request fit in the decrease
  of the estimator stack budget.
* `RowInputContext.run_spec`: the two scans compute an input digit with the supplied leaves.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib.RowCompression Cslib.SignedDigitStream Cslib.StreamArithmetic
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

/-- Which operation will read a digit of the input or an operand. -/
inductive RowInputCall where
  /-- Read the input to the current group. -/
  | input
  /-- Read the current group's increment. -/
  | increment
  /-- Read the clamped entry produced by the preceding group. -/
  | previousEntry
  /-- Read one descriptor's contribution. -/
  | descriptor
  /-- Return a zero digit. -/
  | noop
  deriving DecidableEq, Fintype

/-- A compact request identifies the operation and carries its relative operand, when needed. -/
structure RowInputRequest where
  /-- The operation to perform. -/
  call : RowInputCall
  /-- The operand and relative digit place. -/
  offset : Option IndexedDigitOffset

noncomputable section

/-- Frame the finite operation tag before the optionally tagged relative operand. -/
enc_structure encRowInputRequest : RowInputRequest where
  call : (encFinite RowInputCall), offset : (encOption encIndexedDigitOffset)

end

/-- The reconstructed coordinates of a row input operation. -/
structure RowInputContext where
  /-- The table budget. -/
  clock : ℕ
  /-- The group being evaluated. -/
  group : ℕ
  /-- The absolute digit place. -/
  place : ℕ
  /-- The requested operation. -/
  call : RowInputCall
  /-- The selected descriptor index, when the operation reads a descriptor. -/
  operand : ℕ

noncomputable section

/-- Frame the unary table budget, binary group, binary place and finite operation before
the binary descriptor index. -/
enc_structure encRowInputContext : RowInputContext where
  clock : encUnary, group : encNat, place : encNat,
  call : (encFinite RowInputCall), operand : encNat

end

namespace RowInputRequest

private def inputAsk (q : Option IndexedDigitOffset) : RowInputRequest :=
  match q with
  | none => ⟨.noop, none⟩
  | some r => ⟨if r.operand = 0 then .previousEntry else .increment, q⟩

private def incrementAsk (q : Option IndexedDigitOffset) : RowInputRequest :=
  ⟨if q.isSome then .descriptor else .noop, q⟩

private theorem budget_inputAsk {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {q : α → Option IndexedDigitOffset}
    (hq : ComputableInSpace q enc (encOption encIndexedDigitOffset) S) :
    ComputableInSpace (fun x => inputAsk (q x)) enc encRowInputRequest S := by
  let r := encIndexedDigitOffset_operand_budget (budget_optionGetD ⟨0, false, 0⟩ hq)
  let tag (kind : RowInputCall) := encRowInputRequest_mk_budget (budget_const kind) hq
  refine (budget_ite (budget_optionIsSome hq)
    (budget_ite (budget_natEq r (budget_const 0)) (tag .previousEntry) (tag .increment))
    (tag .noop)).of_enc_eq ?_
  intro x
  cases q x with
  | none => rfl
  | some r => by_cases h : r.operand = 0 <;> simp [inputAsk, h]

private theorem budget_incrementAsk {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {q : α → Option IndexedDigitOffset}
    (hq : ComputableInSpace q enc (encOption encIndexedDigitOffset) S) :
    ComputableInSpace (fun x => incrementAsk (q x)) enc encRowInputRequest S :=
  encRowInputRequest_mk_budget
    (budget_ite (budget_optionIsSome hq)
      (budget_const RowInputCall.descriptor) (budget_const RowInputCall.noop)) hq

private theorem length_request (q : RowInputRequest) :
    (encRowInputRequest q).length =
      (encOption encIndexedDigitOffset q.offset).length +
        2 * (encFinite RowInputCall q.call).length + 1 := by
  rw [encRowInputRequest_apply, length_encPair]
  dsimp only
  omega

end RowInputRequest

namespace RowInputContext

/-- The slack of the context's group. -/
def slack (p : RowInputContext) : ℕ := dyadicSlack (groups p.clock) p.group

/-- Reconstruct the coordinates of the next reader. The root request has no offset,
and uses the input's initial place. -/
def step (p : RowInputContext) (q : RowInputRequest) : RowInputContext :=
  let (i, t) := (IndexedDigitOffset.decodeRequest p.place q.offset).getD (0, p.place)
  { clock := p.clock, group := if q.call = .previousEntry then p.group - 1 else p.group
    place := t, call := q.call, operand := i }

/-- Context reconstruction stays in the space of the encoded context and request. -/
theorem step_space : ComputableInSpace (fun x : RowInputContext × RowInputRequest => step x.1 x.2)
    (encPair encRowInputContext encRowInputRequest) encRowInputContext
    fun x => (encPair encRowInputContext encRowInputRequest x).length := by
  let hp := fst encRowInputContext encRowInputRequest
  let hq := snd encRowInputContext encRowInputRequest
  let hcall := encRowInputRequest_call_budget hq
  let hg := encRowInputContext_group_budget hp
  let ht := encRowInputContext_place_budget hp
  let hr := IndexedDigitOffset.budget_decodeRequest ht (encRowInputRequest_offset_budget hq)
  let hd := budget_ite (budget_optionIsSome hr) (budget_optionGetD (0, 0) hr)
    (budget_prod (budget_const 0) ht)
  let hgroup := budget_ite
    (budget_finite (encC := encBool) (fun k : RowInputCall => decide (k = .previousEntry)) hcall)
    (budget_natSub hg (budget_const 1)) hg
  refine (encRowInputContext_mk_budget (encRowInputContext_clock_budget hp) hgroup hd.snd'
    hcall hd.fst').of_enc_eq ?_
  rintro ⟨p, q⟩
  cases h : IndexedDigitOffset.decodeRequest p.place q.offset <;> simp [step, h]

private theorem length_context (p : RowInputContext) :
    (encRowInputContext p).length = 2 * p.clock + 2 * p.group.size + 2 * p.place.size +
      2 * (encFinite RowInputCall p.call).length + p.operand.size + 4 := by
  rw [encRowInputContext_apply]
  simp only [length_encPair, encUnary_apply, List.length_replicate, length_encNat_eq_size]
  omega

/-- Extending the reconstructed context costs only space proportional to the saved request.
The absolute place and the table clock need not be stored in a waiting frame. -/
theorem length_step_le (p : RowInputContext) (q : RowInputRequest) :
    (encRowInputContext (p.step q)).length ≤ (encRowInputContext p).length +
      (4 * Nat.card RowInputCall + 4) * ((encRowInputRequest q).length + 1) := by
  let next := p.step q
  have hoffset := RowInputRequest.length_request q
  have htag := length_encFinite_lt (α := RowInputCall) q.call
  have hmargin := Nat.le_mul_of_pos_right (4 * Nat.card RowInputCall)
    (Nat.succ_pos (encRowInputRequest q).length)
  have hg : (if q.call = .previousEntry then p.group - 1 else p.group).size ≤ p.group.size := by
    split_ifs
    · exact Nat.size_le_size (Nat.sub_le ..)
    · exact le_rfl
  change (encRowInputContext next).length ≤ _
  rw [length_context, length_context, Nat.add_mul]
  cases h : IndexedDigitOffset.decodeRequest p.place q.offset with
  | none =>
    simp only [next, step, h, Option.getD_none, Nat.size_zero]
    omega
  | some ij =>
    obtain ⟨i, t⟩ := ij
    have hi := IndexedDigitOffset.size_operand_decodeRequest_le h
    have ht := IndexedDigitOffset.size_decodeRequest_le h
    simp only [next, step, h, Option.getD_some]
    omega

private theorem budget_slack {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {p : α → RowInputContext} (hp : ComputableInSpace p enc encRowInputContext S) :
    ComputableInSpace (fun x => (p x).slack) enc encNat S :=
  budget_groupSlack (budget_unaryToNat (encRowInputContext_clock_budget hp))
    (encRowInputContext_group_budget hp)

private def inputParameters (p : RowInputContext) : RetentionInputQuery :=
  ⟨decide (p.group = 0), p.slack, p.place⟩

private theorem inputParameters_space :
    ComputableInSpace inputParameters encRowInputContext encRetentionInputQuery
      fun x => (encRowInputContext x).length := by
  let hp := budget_id (enc := encRowInputContext) (BigOLe.refl _)
  exact encRetentionInputQuery_mk_budget
    (budget_natEq (encRowInputContext_group_budget hp) (budget_const 0))
    (budget_slack hp) (encRowInputContext_place_budget hp)

private def incrementParameters (p : RowInputContext) : DescriptorIncrementQuery :=
  ⟨p.slack, p.place⟩

private theorem incrementParameters_space :
    ComputableInSpace incrementParameters encRowInputContext encDescriptorIncrementQuery
      fun x => (encRowInputContext x).length := by
  let hp := budget_id (enc := encRowInputContext) (BigOLe.refl _)
  let hc := encRowInputContext_clock_budget hp
  have hclock : (fun x : RowInputContext => x.clock) ≼ fun x => (encRowInputContext x).length := by
    simpa only [encUnary_apply, List.length_replicate] using hc.length_le
  have hslack : (fun x : RowInputContext => x.slack) ≼ fun x => (encRowInputContext x).length :=
    .trans (.of_le fun x => dyadicSlack_groups_le _ _) (hclock.add (.const 1 _))
  exact encDescriptorIncrementQuery_mk_budget
    (budget_comp (g := fun n : ℕ => n) (of_inO ComputableInO.natToUnary) (budget_slack hp) hslack)
    (encRowInputContext_place_budget hp)

/-- The input and increment digit procedures on a common request format.
The `true` procedure computes the increment. -/
noncomputable def proc (m l N : ℕ) (increment : Bool) :
    Proc encRowInputContext encRowInputRequest encDig encDig :=
  let hq := snd encRowInputContext (encOption encIndexedDigitOffset)
  if increment then
    ((descriptorIncrementProc m l N).comap incrementParameters incrementParameters_space).mapAsk
      (fun p => RowInputRequest.incrementAsk p.2) (RowInputRequest.budget_incrementAsk hq)
  else
    (retentionInputProc.comap inputParameters inputParameters_space).mapAsk
      (fun p => RowInputRequest.inputAsk p.2) (RowInputRequest.budget_inputAsk hq)

/-- The arithmetic route either stays in the group at a later tier or reads a clamped
entry in the preceding group. -/
def tier : RowInputCall → Fin 3
  | .input | .previousEntry => 0
  | .increment => 1
  | .descriptor | .noop => 2

/-- View the reconstructed row context as a level of the estimator stack. -/
def level (p : RowInputContext) (h : p.group < groups p.clock) : RowCallLevel 3 :=
  ⟨p.clock, ⟨p.group, h⟩, tier p.call⟩

private theorem decoded_operand {p : ℕ} {r : Option IndexedDigitOffset} {i j : ℕ}
    (h : IndexedDigitOffset.decodeRequest p r = some (i, j)) :
    ∃ q, r = some q ∧ q.operand = i := by
  cases r with
  | none => simp [IndexedDigitOffset.decodeRequest] at h
  | some q =>
    exact ⟨q, rfl, (Prod.mk.inj (Option.some.inj h)).1⟩

private theorem saved_input_group (m l N : ℕ) {p : RowInputContext}
    {z : (proc m l N false).Z} {q : RowInputRequest}
    (h : (proc m l N false).Saves p z q) :
    let child := p.step q
    (child.group + 1 = p.group ∨
      (child.group = p.group ∧ (q.call = .increment ∨ q.call = .noop))) ∧
    ((proc m l N false).enc z).length + (encRowInputRequest q).length + 1 ≤
      3 * p.slack + 148 + 4 * Nat.card RowInputCall := by
  obtain ⟨r, hr, rfl⟩ := h
  have hr' : retentionInputProc.Saves (inputParameters p) z r := hr
  obtain ⟨hsize, hroute⟩ := retentionInputProc_saves hr'
  have hoffset : (RowInputRequest.inputAsk r).offset = r := by cases r <;> rfl
  have hlen := RowInputRequest.length_request (RowInputRequest.inputAsk r)
  have htag := length_encFinite_lt (α := RowInputCall) (RowInputRequest.inputAsk r).call
  change ((proc m l N false).enc z).length + (encOption encIndexedDigitOffset r).length + 1 ≤
    3 * p.slack + 147 at hsize
  dsimp only
  refine ⟨?_, by rw [hoffset] at hlen; omega⟩
  rcases hroute with rfl | ⟨t, -, -, hfirst, ht⟩ | ⟨t, -, -, ht⟩
  · exact .inr ⟨rfl, .inr rfl⟩
  · obtain ⟨offset, rfl, hoperand⟩ := decoded_operand ht
    have hg : p.group ≠ 0 := of_decide_eq_false hfirst
    left
    simp [step, RowInputRequest.inputAsk, hoperand]
    omega
  · obtain ⟨offset, rfl, hoperand⟩ := decoded_operand ht
    right
    simp [step, RowInputRequest.inputAsk, hoperand]

private theorem saved_increment_group (m l N C : ℕ)
    (hbound : ∀ {p : DescriptorIncrementQuery} {z : (descriptorIncrementProc m l N).Z}
      {r : Option IndexedDigitOffset}, (descriptorIncrementProc m l N).Saves p z r →
      ((descriptorIncrementProc m l N).enc z).length +
        ((encOption encIndexedDigitOffset) r).length + 1 ≤ C * (p.slack + 1))
    {p : RowInputContext} {z : (proc m l N true).Z} {q : RowInputRequest}
    (h : (proc m l N true).Saves p z q) :
    let child := p.step q
    (child.group = p.group ∧ (q.call = .descriptor ∨ q.call = .noop)) ∧
    ((proc m l N true).enc z).length + (encRowInputRequest q).length + 1 ≤
      C * (p.slack + 1) + 1 + 4 * Nat.card RowInputCall := by
  obtain ⟨r, hr, rfl⟩ := h
  have hr' : (descriptorIncrementProc m l N).Saves (incrementParameters p) z r := hr
  have hsize := hbound hr'
  have hlen := RowInputRequest.length_request (RowInputRequest.incrementAsk r)
  have htag := length_encFinite_lt (α := RowInputCall) (RowInputRequest.incrementAsk r).call
  change ((proc m l N true).enc z).length + (encOption encIndexedDigitOffset r).length + 1 ≤
    C * (p.slack + 1) at hsize
  dsimp only
  have hoffset : (RowInputRequest.incrementAsk r).offset = r := rfl
  refine ⟨?_, by rw [hoffset] at hlen; omega⟩
  cases r with
  | none => exact ⟨rfl, .inr rfl⟩
  | some r => exact ⟨rfl, .inl rfl⟩

/-- Every arithmetic call releases at least one group-slack charge in the estimator stack.
The local frame, saved child request and delimiter take space linear in that charge. -/
theorem proc_saves (m l N : ℕ) :
    ∃ C : ℕ, ∀ {increment : Bool} {p : RowInputContext} {q : RowInputRequest}
      {z : (proc m l N increment).Z}
      (hp : p.group < groups p.clock),
      p.call = (if increment then .increment else .input) →
      (proc m l N increment).Saves p z q →
      let next := p.step q
      ∃ hn : next.group < groups next.clock,
        p.slack + (next.level hn).rank ≤ (p.level hp).rank ∧
        ((proc m l N increment).enc z).length + (encRowInputRequest q).length + 1 ≤
          C * p.slack := by
  obtain ⟨C, hsize⟩ := descriptorIncrementProc_saves m l N
  let c := 4 * Nat.card RowInputCall + 1
  refine ⟨2 * C + 150 + c, fun {increment p q z} hp hcall h => ?_⟩
  let next := p.step q
  have hclock : next.clock = p.clock := rfl
  have hnextCall : next.call = q.call := rfl
  have hd : 0 < p.slack := dyadicSlack_pos _ _
  have pay (hn : next.group < groups next.clock)
      (hgroup : next.group + 1 = p.group ∨ (next.group = p.group ∧ tier p.call < tier q.call)) :
      p.slack + (next.level hn).rank ≤ (p.level hp).rank := by
    change (p.level hp).slack + (next.level hn).rank ≤ (p.level hp).rank
    apply RowCallLevel.slack_add_rank_le
    refine .inl ⟨hclock, ?_⟩
    rcases hgroup with hg | ⟨hg, ht⟩
    · exact .inr hg
    · refine .inl ⟨hg, ?_⟩
      change tier p.call < tier next.call
      rw [hnextCall]
      exact ht
  have hc : c ≤ c * p.slack := Nat.le_mul_of_pos_right c hd
  have hc0 : c = 4 * Nat.card RowInputCall + 1 := rfl
  cases increment
  · obtain ⟨hg, hw⟩ := saved_input_group m l N h
    change next.group + 1 = p.group ∨
      (next.group = p.group ∧ (q.call = .increment ∨ q.call = .noop)) at hg
    have hn : next.group < groups next.clock := by
      rw [hclock]
      rcases hg with hg | ⟨hg, _⟩ <;> omega
    refine ⟨hn, pay hn (hg.imp_right ?_), ?_⟩
    · rintro ⟨hg, hc | hc⟩ <;> exact ⟨hg, by rw [hcall, hc]; decide⟩
    · rw [Nat.add_mul, Nat.add_mul]
      omega
  · obtain ⟨⟨hg, hk⟩, hw⟩ := saved_increment_group m l N C (fun hr => (hsize hr).1) h
    change next.group = p.group at hg
    have hn : next.group < groups next.clock := by rw [hclock, hg]; exact hp
    refine ⟨hn, pay hn (.inr ⟨hg, ?_⟩), ?_⟩
    · rcases hk with hk | hk <;> rw [hcall, hk] <;> decide
    · have hC : C * (p.slack + 1) ≤ 2 * C * p.slack := by
        rw [Nat.mul_comm 2 C, Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (by omega)
      rw [Nat.add_mul, Nat.add_mul]
      omega

private theorem inputAsk_encoded (t i : ℕ) :
    RowInputRequest.inputAsk (IndexedDigitOffset.ofRequest t (some (0, i))) =
      ⟨.previousEntry, IndexedDigitOffset.ofRequest t (some (0, i))⟩ ∧
    RowInputRequest.inputAsk (IndexedDigitOffset.ofRequest t (some (1, i))) =
      ⟨.increment, IndexedDigitOffset.ofRequest t (some (1, i))⟩ := by
  by_cases h : t ≤ i <;>
    simp [RowInputRequest.inputAsk, IndexedDigitOffset.ofRequest, h]

private theorem incrementAsk_encoded (t i j : ℕ) :
    RowInputRequest.incrementAsk (IndexedDigitOffset.ofRequest t (some (i, j))) =
      ⟨.descriptor, IndexedDigitOffset.ofRequest t (some (i, j))⟩ := by
  by_cases h : t ≤ j <;>
    simp [RowInputRequest.incrementAsk, IndexedDigitOffset.ofRequest, h]

private theorem step_encoded (p : RowInputContext) (tag : RowInputCall) (i t : ℕ) :
    p.step ⟨tag, IndexedDigitOffset.ofRequest p.place (some (i, t))⟩ =
      ⟨p.clock, if tag = .previousEntry then p.group - 1 else p.group, t, tag, i⟩ := by
  unfold step
  rw [IndexedDigitOffset.decodeRequest_ofRequest]
  rfl

private noncomputable def runIncrement {S : Type} (m l N : ℕ) (p : RowInputContext)
    (read : RowInputContext → S → Dig × S) (s : S) : Dig × S :=
  ((proc m l N true).script p).run (fun q state =>
    if q.call = .descriptor then read (p.step q) state else (zeroDig, state)) s

/-- Run the row input and its descriptor sum. The external reader supplies previous entries
and individual descriptor contributions at their reconstructed coordinates. -/
noncomputable def run {S : Type} (m l N : ℕ) (p : RowInputContext)
    (read : RowInputContext → S → Dig × S) (s : S) : Dig × S :=
  ((proc m l N false).script p).run (fun q state =>
    let next := p.step q
    match q.call with
    | .previousEntry => read next state
    | .increment => runIncrement m l N next read state
    | _ => (zeroDig, state)) s

/-- The routed scans recover the previous entry and sum the numbered descriptors in the
specified units. The supplied leaves preserve the state. -/
theorem run_spec {S : Type} (m l N : ℕ) (p : RowInputContext)
    (read : RowInputContext → S → Dig × S) (s : S)
    (previous : ℕ → Dig) (term : ℕ → ℕ → Dig)
    (hprev : p.group ≠ 0 → ∀ t,
      read ⟨p.clock, p.group - 1, t, .previousEntry, 0⟩ s = (previous t, s))
    (hterm : ∀ i < descCount m l N p.slack, ∀ t,
      read ⟨p.clock, p.group, t, .descriptor, i⟩ s = (term i t, s))
    (hprevNorm : p.group ≠ 0 → |streamVal fun t => (previous t).val| ≤ 1)
    (hnorm : |∑ i ∈ Finset.range (descCount m l N p.slack),
      streamVal (fun t => (term i t).val)| ≤ 1) :
    run m l N p read s =
      (retentionInputDigit (decide (p.group = 0)) p.slack previous
        (descriptorIncrementDigit m l N p.slack term) p.place, s) := by
  let increment := descriptorIncrementDigit m l N p.slack term
  have hinc (t : ℕ) :
      runIncrement m l N ⟨p.clock, p.group, t, .increment, 1⟩ read s = (increment t, s) := by
    let context : RowInputContext := ⟨p.clock, p.group, t, .increment, 1⟩
    change runIncrement m l N context read s = _
    unfold runIncrement
    change (((descriptorIncrementProc m l N).script (incrementParameters context)).mapAsk
      RowInputRequest.incrementAsk).run _ s = _
    rw [Proc.run_mapAsk RowInputRequest.incrementAsk _ (fun _ _ => rfl)]
    apply run_descriptorIncrementProc
    · intro i hi j
      rw [incrementAsk_encoded]
      change read (context.step ⟨.descriptor,
        IndexedDigitOffset.ofRequest context.place (some (i, j))⟩) s = _
      rw [step_encoded]
      exact hterm i hi j
    · rfl
    · exact hnorm
  have hincNorm : |streamVal fun t => (increment t).val| ≤ 1 := by
    dsimp only [increment]
    rw [descriptorIncrementDigit_sum _ _ _ _ _ hnorm]
    exact hnorm
  unfold run
  change ((retentionInputProc.script (inputParameters p)).mapAsk
    RowInputRequest.inputAsk).run _ s = _
  rw [Proc.run_mapAsk RowInputRequest.inputAsk _ (fun _ _ => rfl)]
  refine run_retentionInputProc _ previous increment _ s
    (fun h => hprevNorm (of_decide_eq_false h)) hincNorm ?_ ?_ rfl
  · intro h t
    let ask := RowInputRequest.inputAsk (IndexedDigitOffset.ofRequest p.place (some (0, t)))
    change (match ask.call with
      | .previousEntry => read (p.step ask) s
      | .increment => runIncrement m l N (p.step ask) read s
      | _ => (zeroDig, s)) = _
    dsimp only [ask]
    rw [(inputAsk_encoded p.place t).1, step_encoded]
    exact hprev (of_decide_eq_false h) t
  · intro t
    have hr := (inputAsk_encoded p.place t).2
    simpa [inputParameters, hr, step_encoded] using hinc t

end RowInputContext

end Matrix.HierarchyParams.H4RankEnvironment
