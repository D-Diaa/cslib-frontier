/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.StreamArithmetic.NumProc
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# Requests of a fixed numeric expression

A numeric node's two local operand slots name nodes of the enclosing expression. The
procedure tags each operand request with its destination. The slot determines how the
caller reconstructs the outer digit place of a reciprocal.

## Main definitions

* `Cslib.StreamArithmetic.NumExpr.OperandCall`: a node, slot and requested digit place.
* `Cslib.StreamArithmetic.NumExpr.ScheduledNode.proc`: the arithmetic procedure with these
  requests.
* `Cslib.StreamArithmetic.NumExpr.ScheduleContext`: the node and places reconstructed above
  the waiting frames, with a cap for the unary places required by the procedures.

## Main results

* `Cslib.StreamArithmetic.NumExpr.ScheduledNode.run_proc`: the tagged requests give the
  same run as the numeric expression, including the final state.
* `Cslib.StreamArithmetic.NumExpr.ScheduledNode.saves_some`: each saved frame is
  paid by the caller's clock and its request goes to a shallower node.
* `Cslib.StreamArithmetic.NumExpr.ScheduleContext.length_step_le`: the reconstruction step
  adds length proportional to the request.
-/

public section

namespace Cslib.StreamArithmetic.NumExpr

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace Cslib.SignedDigitStream

variable {ι : Type} {e : NumExpr ι}

/-- A node of the expression being evaluated. -/
abbrev ScheduledNode (e : NumExpr ι) := {n : NumNode ι // n ∈ e.nodes}

instance (e : NumExpr ι) : Finite e.ScheduledNode := e.finite_nodes.to_subtype

/-- A request for an operand of the current numeric node. -/
structure OperandCall (e : NumExpr ι) where
  /-- The node that supplies the answer. -/
  node : e.ScheduledNode
  /-- The slot of this operand at the caller. -/
  slot : Bool
  /-- The requested digit place. -/
  place : ℕ

noncomputable section

/-- Frame the finite destination node, slot bit and binary digit place in that order. -/
enc_structure encOperandCall (e : NumExpr ι) : OperandCall e logspace where
  node : (encFinite (ScheduledNode e)), slot : encBool, place : encNat

/-- An absent request or the framed operand call. -/
abbrev encScheduledRequest (e : NumExpr ι) := encOption (encOperandCall e)

end

/-- Interpret this request above the caller's node and digit places. -/
@[expose] def OperandCall.context (q : e.OperandCall) (caller : NumCtx ι) : NumCtx ι :=
  ⟨q.node.val, q.place, caller.node.outer q.slot caller.place caller.outer⟩

namespace ScheduledNode

private def child (n : e.ScheduledNode) (slot : Bool) : Option e.ScheduledNode :=
  (n.val.child slot).pmap (fun m hm => ⟨m, hm⟩) fun _ hm => child_mem_nodes n.property hm

private def route (n : e.ScheduledNode) : Option (Bool × ℕ) → Option e.OperandCall
  | none => none
  | some (slot, place) => (n.child slot).map fun m => ⟨m, slot, place⟩

private theorem budget_route (n : e.ScheduledNode) :
    ComputableInSpace (fun p : (ℕ × ℕ) × Option (Bool × ℕ) => n.route p.2)
      (encPair encNumPar encNumReq) (encScheduledRequest e) fun p =>
        (encPair encNumPar encNumReq p).length := by
  have hp := snd encNumPar (encPair encBool encNat)
  have branch (b : Bool) : ComputableInSpace
      (fun p : (ℕ × ℕ) × (Bool × ℕ) => (n.child b).map fun m => (⟨m, b, p.2.2⟩ : e.OperandCall))
      (encPair encNumPar (encPair encBool encNat)) (encScheduledRequest e)
      fun p => (encPair encNumPar (encPair encBool encNat) p).length := by
    cases h : n.child b with
    | none => exact budget_const none
    | some m =>
      exact budget_optionSome
        (encOperandCall_mk_budget e (budget_const m) (budget_const b) hp.snd')
  have present := (budget_ite hp.fst' (branch true) (branch false)).of_enc_eq
    (g := fun p : (ℕ × ℕ) × (Bool × ℕ) => n.route (some p.2)) (fun p => by
      rcases p with ⟨_, b, j⟩
      cases b <;> rfl)
  refine (optionElimSnd (f := fun _ => none) (budget_const none) present).of_enc_eq ?_
  rintro ⟨_, _ | _⟩ <;> rfl

/-- The node's procedure, with its local operand requests routed to their destination nodes. -/
noncomputable def proc (n : e.ScheduledNode) :
    Proc encNumPar (encScheduledRequest e) encDig encDig :=
  n.val.proc.mapAsk (fun p => n.route p.2) (budget_route n)

/-- Answer a routed request by evaluating its node above the caller's digit places. -/
noncomputable def answer {S : Type} (n : e.ScheduledNode) (t k : ℕ)
    (read : ι → ℕ → S → Dig × S) (q : Option e.OperandCall) (s : S) : Dig × S :=
  match q with
  | none => (zeroDig, s)
  | some r => NumCtx.run read (r.context ⟨n.val, t, k⟩) s

/-- The scheduled procedure realizes the recursive digit run at a non-leaf node. The
destinations identify the same children and reconstruct their outer places from the caller. -/
theorem run_proc {S : Type} (n : e.ScheduledNode) (hleaf : n.val.leaf? = none)
    (t k : ℕ) (read : ι → ℕ → S → Dig × S) (s : S) :
    ((proc n).script (t, k)).run (answer n t k read) s = NumCtx.run read ⟨n.val, t, k⟩ s := by
  rw [NumCtx.run_node read hleaf]
  apply Proc.run_mapAsk n.route
  rintro (_ | ⟨b, j⟩) state
  · rfl
  · cases h : n.val.child b <;> simp [route, child, answer, NumCtx.step, OperandCall.context, h]

/-- Every present request saved by the scheduled node goes to a shallower operand. Its frame
is paid by the decrease from the caller's clock. Both the requested place and the child clock
are bounded by the caller's clock plus the node's gap. -/
theorem saves_some {n : e.ScheduledNode} {t k : ℕ} {z : (proc n).Z} {r : e.OperandCall}
    (h : (proc n).Saves (t, k) z (some r)) :
    let c : NumCtx ι := ⟨n.val, t, k⟩
    let next := r.context c
    next.node.depth < c.node.depth ∧
      ((proc n).enc z).length + 64 * next.clock ≤ n.val.slack + 64 * c.clock ∧
      max next.place next.clock ≤ c.clock + n.val.gap := by
  obtain ⟨q, hq, hr⟩ := h
  obtain _ | ⟨b, j⟩ := q
  · simp [route] at hr
  have hr' : some r = route n (some (b, j)) := hr
  cases he : n.val.child b with
  | none => simp [route, child, he] at hr'
  | some m =>
    have eq : r = ⟨⟨m, child_mem_nodes n.property he⟩, b, j⟩ := by
      simpa only [route, child, Option.pmap_some' he, Option.map_some, Option.some.injEq] using hr'
    subst r
    have hstep : (⟨n.val, t, k⟩ : NumCtx ι).step (b, j) =
        some ((⟨⟨m, child_mem_nodes n.property he⟩, b, j⟩ : e.OperandCall).context ⟨n.val, t, k⟩) :=
      by simp [NumCtx.step, OperandCall.context, he]
    obtain ⟨next, hnext, hlength, hclock⟩ := NumNode.length_saves_some_le hq
    rw [hstep] at hnext
    cases Option.some.inj hnext
    exact ⟨NumCtx.depth_step_lt hstep, hlength, hclock⟩

/-- An empty request is a local no-op. Its frame fits in the caller's clock and allowance. -/
theorem saves_none {n : e.ScheduledNode} {t k : ℕ} {z : (proc n).Z}
    (h : (proc n).Saves (t, k) z none) :
    ((proc n).enc z).length ≤ n.val.slack + 64 * n.val.clock t k := by
  obtain ⟨q, hq, hr⟩ := h
  obtain _ | ⟨b, j⟩ := q
  · exact NumNode.length_saves_none_le hq
  obtain ⟨next, hnext, -, -⟩ := NumNode.length_saves_some_le hq
  cases he : n.val.child b with
  | none => simp [NumCtx.step, he] at hnext
  | some m =>
    change none = route n (some (b, j)) at hr
    simp [route, child, he] at hr

end ScheduledNode

/-- The node and digit places reconstructed from the waiting numeric frames. -/
structure ScheduleContext (e : NumExpr ι) where
  /-- A bound for the unary places required by the node procedures. -/
  cap : ℕ
  /-- The current node, absent at an empty request. -/
  node : Option e.ScheduledNode
  /-- The digit place requested of the node. -/
  place : ℕ
  /-- The outer place for reciprocal subexpressions. -/
  outer : ℕ

noncomputable section

/-- Frame the unary cap, optional finite node, binary place and binary outer place in order. -/
enc_structure encScheduleContext (e : NumExpr ι) : ScheduleContext e logspace where
  cap : encUnary, node : (encOption (encFinite (ScheduledNode e))),
  place : encNat, outer : encNat

end

namespace ScheduleContext

private def outerFor (p : e.ScheduleContext) (slot : Bool) : ℕ :=
  p.node.elim 0 fun n => n.val.outer slot p.place p.outer

/-- Reconstruct the child's places from the waiting caller and the tagged operand request. -/
def step (p : e.ScheduleContext) : Option e.OperandCall → e.ScheduleContext
  | none => ⟨p.cap, none, 0, 0⟩
  | some r => ⟨p.cap, some r.node, r.place, p.outerFor r.slot⟩

private theorem budget_outerFor {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {p : α → e.ScheduleContext} {slot : α → Bool}
    (hp : ComputableInSpace p enc (encScheduleContext e) S)
    (hb : ComputableInSpace slot enc encBool S) :
    ComputableInSpace (fun x => (p x).outerFor (slot x)) enc encNat S := by
  have ht := encScheduleContext_place_budget e hp
  have hk := encScheduleContext_outer_budget e hp
  have hcase (n : Option e.ScheduledNode) : ComputableInSpace
      (fun x => n.elim 0 fun n' => n'.val.outer (slot x) (p x).place (p x).outer) enc encNat S := by
    cases n with
    | none => exact budget_const 0
    | some n =>
      cases hn : n.val with
      | main f =>
        cases f <;> simp only [Option.elim_some, hn, NumNode.outer]
        all_goals first
          | exact budget_const 0
          | exact (budget_ite hb (budget_natPred ht) ht).of_enc_eq fun x => by
              cases slot x <;> rfl
      | half f => simpa only [Option.elim_some, hn, NumNode.outer] using hk
      | prod f => simpa only [Option.elim_some, hn, NumNode.outer] using hk
      | alpha f => simp only [Option.elim_some, hn, NumNode.outer]; exact budget_const 0
      | beta f => simp only [Option.elim_some, hn, NumNode.outer]; exact budget_const 0
      | suffix f => simp only [Option.elim_some, hn, NumNode.outer]; exact budget_const 0
  exact finite_cases (tagEncoding := encOption (encFinite e.ScheduledNode))
    (encScheduleContext_node_budget e hp) hcase

/-- Context reconstruction uses space linear in the encoded context and request. -/
theorem step_space (e : NumExpr ι) :
    ComputableInSpace (fun p : e.ScheduleContext × Option e.OperandCall => p.1.step p.2)
      (encPair (encScheduleContext e) (encScheduledRequest e)) (encScheduleContext e)
      fun p => (encPair (encScheduleContext e) (encScheduledRequest e) p).length := by
  let hc := budget_id (enc := encScheduleContext e) (.refl _)
  let c := fst (encScheduleContext e) (encOperandCall e)
  let r := snd (encScheduleContext e) (encOperandCall e)
  let hnone := encScheduleContext_mk_budget e (encScheduleContext_cap_budget e hc)
    (budget_const none) (budget_const 0) (budget_const 0)
  let hsome := encScheduleContext_mk_budget e (encScheduleContext_cap_budget e c)
    (budget_optionSome (encOperandCall_node_budget e r)) (encOperandCall_place_budget e r)
    (budget_outerFor c (encOperandCall_slot_budget e r))
  refine (optionElimSnd hnone hsome).of_enc_eq ?_
  rintro ⟨p, _ | q⟩ <;> rfl

private theorem outerFor_le (p : e.ScheduleContext) (slot : Bool) :
    p.outerFor slot ≤ max p.place p.outer := by
  cases h : p.node with
  | none => simp [outerFor, h]
  | some n =>
    cases hn : n.val with
    | main f =>
      cases f <;> cases slot <;>
        simp only [outerFor, h, Option.elim_some, hn, NumNode.outer,
          Bool.cond_false, Bool.cond_true]
      all_goals omega
    | half f => simp [outerFor, h, hn, NumNode.outer]
    | prod f => simp [outerFor, h, hn, NumNode.outer]
    | alpha f => simp [outerFor, h, hn, NumNode.outer]
    | beta f => simp [outerFor, h, hn, NumNode.outer]
    | suffix f => simp [outerFor, h, hn, NumNode.outer]

/-- Folding the tagged requests adds at most a constant times their encoded lengths to the
context. The cap is carried unchanged and each outer place comes from the previous context. -/
theorem length_step_le (p : e.ScheduleContext) (q : Option e.OperandCall) :
    (encScheduleContext e (p.step q)).length ≤
      (encScheduleContext e p).length + 2 * ((encScheduledRequest e q).length + 1) := by
  cases q with
  | none =>
    simp only [step, encScheduleContext_apply, encScheduledRequest, encOption_none, length_encPair,
      List.length_nil, length_encNat_eq_size, Nat.size_zero]
    omega
  | some r =>
    have ho : (encNat (p.outerFor r.slot)).length ≤
        (encNat p.place).length + (encNat p.outer).length := by
      simp only [length_encNat_eq_size]
      have h := p.outerFor_le r.slot
      rcases le_total p.place p.outer with hp | hk
      · exact (Nat.size_le_size (h.trans_eq (max_eq_right hp))).trans (Nat.le_add_left _ _)
      · exact (Nat.size_le_size (h.trans_eq (max_eq_left hk))).trans (Nat.le_add_right _ _)
    simp only [step, encScheduleContext_apply, encScheduledRequest, encOption_some,
      List.length_cons, encOperandCall_apply, length_encPair]
    omega

/-- Convert the places to the unary parameters of a numeric node. The cap bounds
the production of these unary fields, even on arbitrary encoded requests. -/
def parameters (p : e.ScheduleContext) : ℕ × ℕ := (min p.place p.cap, min p.outer p.cap)

private theorem parameters_space (e : NumExpr ι) :
    ComputableInSpace parameters (encScheduleContext e) encNumPar
      fun p => (encScheduleContext e p).length := by
  let h := budget_id (enc := encScheduleContext e) (.refl _)
  have hcap := encScheduleContext_cap_budget e h
  have hlen : (fun p : e.ScheduleContext => p.cap) ≼ fun p => (encScheduleContext e p).length := by
    simpa only [encUnary_apply, List.length_replicate] using hcap.length_le
  have conv {f : e.ScheduleContext → ℕ}
      (hf : ComputableInSpace f (encScheduleContext e) encNat
        fun p => (encScheduleContext e p).length) :
      ComputableInSpace (fun p => min (f p) p.cap) (encScheduleContext e) encUnary
        fun p => (encScheduleContext e p).length := by
    have hbound : (fun p => min (f p) p.cap) ≼ fun p => (encScheduleContext e p).length :=
      (BigOLe.of_le fun (p : e.ScheduleContext) => min_le_right (f p) p.cap).trans hlen
    exact budget_comp (of_inO ComputableInO.natToUnary)
      (budget_natMin hf (budget_unaryToNat hcap)) hbound
  exact budget_prod (conv (encScheduleContext_place_budget e h))
    (conv (encScheduleContext_outer_budget e h))

/-- Run a scheduled node on places reconstructed from its waiting caller. -/
noncomputable def proc (n : e.ScheduledNode) :
    Proc (encScheduleContext e) (encScheduledRequest e) encDig encDig :=
  (ScheduledNode.proc n).comap parameters (parameters_space e)

/-- At places within the cap, the procedure realizes the recursive digit run at the node. -/
theorem run_proc {S : Type} (n : e.ScheduledNode) (c : e.ScheduleContext)
    (hleaf : n.val.leaf? = none) (ht : c.place ≤ c.cap) (hk : c.outer ≤ c.cap)
    (read : ι → ℕ → S → Dig × S) (s : S) :
    ((proc n).script c).run (ScheduledNode.answer n c.place c.outer read) s =
      NumCtx.run read ⟨n.val, c.place, c.outer⟩ s := by
  rw [proc, Proc.script_comap, parameters, min_eq_left ht, min_eq_left hk]
  exact ScheduledNode.run_proc n hleaf c.place c.outer read s

end ScheduleContext

end Cslib.StreamArithmetic.NumExpr
