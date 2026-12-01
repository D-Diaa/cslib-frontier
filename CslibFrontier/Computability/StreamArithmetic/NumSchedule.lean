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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words

/-!
# Requests of a fixed numeric expression

A numeric node's two local operand slots name nodes of the enclosing expression. The
procedure tags each operand request with its destination. The slot determines how the
caller reconstructs the outer digit place of a reciprocal.

## Main definitions

* `Cslib.StreamArithmetic.NumExpr.OperandCall`: a node, slot and requested digit place.
* `Cslib.StreamArithmetic.NumExpr.ScheduledNode.proc`: the arithmetic procedure with these
  requests.

## Main results

* `Cslib.StreamArithmetic.NumExpr.ScheduledNode.run_proc`: the tagged requests give the
  same run as the numeric expression, including the final state.
* `Cslib.StreamArithmetic.NumExpr.ScheduledNode.saves_some`: each saved frame is
  paid by the caller's clock and its request goes to a shallower node.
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

end Cslib.StreamArithmetic.NumExpr
