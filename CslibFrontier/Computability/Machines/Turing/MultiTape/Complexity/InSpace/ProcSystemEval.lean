/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcSystem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FoldRight
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ListSlice
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases

/-!
# The values of a system of procedures

A system of procedures whose calls descend in a rank has a value at every parameter: the result of
the run of the procedure, with the values of the parameters of its requests. So a system defines its
own semantics, and its correctness is a separate statement by induction on the rank. If a procedure
without a script has no run, the value is a default, and the recursion does not return.

The parameters of a request are those of the waiting frame below it and of the request: they
contain what the request means.

## Main definitions

* `Turing.MultiTapeTM.ProcSystem.Meaning`: the semantics of a system: the meaning of a request from
  that of its caller, the procedures and leaves of a meaning, and the rank.
* `Turing.MultiTapeTM.ProcSystem.Meaning.value`: the value at a meaning.

## Main results

* `Turing.MultiTapeTM.ProcSystem.Meaning.value_proc`,
  `Turing.MultiTapeTM.ProcSystem.Meaning.value_leaf`: the value is that of the script or the leaf.
* `Turing.MultiTapeTM.ProcSystem.Meaning.value_eq_of_runsTo`: the value is that of a run.
* `Turing.MultiTapeTM.ProcSystem.Meaning.calls`: the recursion returns the value, if all procedures
  have runs.
-/

public section

namespace Turing.MultiTapeTM

namespace ProcSystem

variable {α Par Req β σ : Type} {encA : α ↪ List Bool} {encPar : Par ↪ List Bool}
  {encReq : Req ↪ List Bool} {encB : β ↪ List Bool} {encS : σ ↪ List Bool}

section Reconstruct

open ComputableInSpace

variable {Z : Type} {encZ : Z ↪ List Bool}

/-- The framed active request followed by the waiting frames, closest caller first. Each
frame puts its framed request before its local procedure state. -/
abbrev encRequestStack (encReq : Req ↪ List Bool) (encZ : Z ↪ List Bool) :=
  encPair encReq (encList (encPair encReq encZ))

/-- Project the requests in an evaluator stack onto another request type, dropping scopes
without an image and replacing the saved procedure state by a fixed value. -/
theorem projectRequests_space {Req' Z' : Type} {encReq' : Req' ↪ List Bool}
    {encZ' : Z' ↪ List Bool} (project : Req → Option Req') (idle : Req') (empty : Z')
    (hproject : ComputableInSpace project encReq (encOption encReq') fun q => (encReq q).length) :
    ComputableInSpace (fun x : Req × List (Req × Z) => ((project x.1).getD idle,
      x.2.filterMap fun f => (project f.1).map (fun q => (q, empty))))
      (encRequestStack encReq encZ) (encRequestStack encReq' encZ')
      fun x => (encRequestStack encReq encZ x).length := by
  let ef := encPair encReq encZ
  let eg := encPair encReq' encZ'
  let out := encList eg
  let frame (f : Req × Z) := (project f.1).map fun q => (q, empty)
  let step (f : Req × Z) (tail : List (Req' × Z')) := (frame f).elim tail (· :: tail)
  have hf : ComputableInSpace frame ef (encOption eg) fun f => (ef f).length := by
    refine (budget_comp_linear (optionElim (encE := encOption eg) none
      (budget_optionSome (budget_prod (budget_id (enc := encReq') (.refl _))
        (budget_const (encB := encZ') empty))))
      (budget_comp_linear hproject (fst encReq encZ))).of_enc_eq ?_
    intro f
    cases h : project f.1 <;> simp [frame, h]
  obtain ⟨C, hC⟩ := hf.length_le
  have hstep : ComputableInSpace (fun x => step x.2 x.1) (encPair out ef) out
      fun x => (encPair out ef x).length := by
    exact (budget_comp_linear (optionElimSnd (budget_id (enc := out) (.refl _))
      (budget_cons (snd out eg) (fst out eg)))
      (budget_prod (fst out ef) (budget_comp_linear hf (snd out ef)))).of_enc_eq fun _ => rfl
  have hgrow (f : Req × Z) (tail : List (Req' × Z')) :
      (out (step f tail)).length ≤ (out tail).length + (2 * C + 1) * ((ef f).length + 1) := by
    cases h : frame f with
    | none => simp [step, h]
    | some g =>
      have hb := hC f
      change (encOption eg (frame f)).length ≤ C * ((ef f).length + 1) at hb
      rw [h, encOption_some, List.length_cons] at hb
      simp only [step, h, Option.elim_some, out, encList_cons, List.length_append, length_frame,
        Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      omega
  have hlist := budget_foldr hstep hgrow (snd encReq (encList ef)) (budget_const [])
  have hreq := budget_optionGetD idle (budget_comp_linear hproject (fst encReq (encList ef)))
  refine (budget_prod hreq hlist).of_enc_eq ?_
  intro x
  apply congrArg (encRequestStack encReq' encZ')
  apply congrArg (Prod.mk ((project x.1).getD idle))
  induction x.2 with
  | nil => rfl
  | cons f tail ih =>
    simp only [List.foldr_cons, List.filterMap_cons, ih, step, frame]
    cases project f.1 <;> rfl

/-- Reconstruct the current parameters by applying each request in call order. The waiting
frames are stored with the immediate caller first. Their procedure states are immaterial. -/
@[expose] def reconstruct (init : α → Par) (step : Par → Req → Par)
    (x : (Req × List (Req × Z)) × α) : Par :=
  let ((q, frames), a) := x
  step (frames.foldr (fun frame p => step p frame.1) (init a)) q

/-- Adding a waiting caller applies its child's request to the caller's parameters. -/
theorem reconstruct_cons (init : α → Par) (step : Par → Req → Par)
    (a : α) (q : Req) (f : Req × Z) (l : List (Req × Z)) :
    reconstruct init step ((q, f :: l), a) = step (reconstruct init step ((f.1, l), a)) q := by
  simp [reconstruct]

/-- Reconstruction only uses the requests. Changing saved local states leaves it unchanged. -/
theorem reconstruct_map_frames {Z' : Type} (f : Z → Z') (init : α → Par)
    (step : Par → Req → Par) (a : α) (q : Req) (waiting : List (Req × Z)) :
    reconstruct init step ((q, waiting.map (fun (r, z) => (r, f z))), a) =
      reconstruct init step ((q, waiting), a) := by
  induction waiting generalizing q with
  | nil => rfl
  | cons frame waiting ih =>
    rw [List.map_cons, reconstruct_cons, reconstruct_cons]
    exact congrArg (fun p => step p q) (ih frame.1)

private theorem waitingStep_inSpace {step : Par → Req → Par}
    (hstep : ComputableInSpace (fun x : Par × Req => step x.1 x.2)
      (encPair encPar encReq) encPar fun x => (encPair encPar encReq x).length) :
    ComputableInSpace (fun (p, frame) => step p frame.1)
      (encPair encPar (encPair encReq encZ)) encPar fun x =>
        (encPair encPar (encPair encReq encZ) x).length :=
  budget_comp_linear hstep
    (budget_prod (fst encPar (encPair encReq encZ)) (snd encPar (encPair encReq encZ)).fst')

/-- Recompute parameters within a common budget that covers the stack and initialization.
Each request may lengthen the parameters by a constant times its encoded length plus one. -/
theorem reconstruct_budget {init : α → Par} {step : Par → Req → Par} {C : ℕ}
    {S : α → ℕ} {B : (Req × List (Req × Z)) × α → ℕ}
    (hinit : ComputableInSpace init encA encPar S)
    (hstep : ComputableInSpace (fun x : Par × Req => step x.1 x.2)
      (encPair encPar encReq) encPar fun x => (encPair encPar encReq x).length)
    (hgrow : ∀ p q, (encPar (step p q)).length ≤ (encPar p).length + C * ((encReq q).length + 1))
    (hstack : (fun x => (encRequestStack encReq encZ x.1).length +
      Nat.log2 (encA x.2).length) ≼ B) (hS : (fun x => S x.2) ≼ B) :
    ComputableInSpace (reconstruct (Z := Z) init step)
      (encPair (encRequestStack encReq encZ) encA) encPar B := by
  let encFrame := encPair encReq encZ
  have hregs := budget_registers hstack
  have hbase := budget_ofInput hinit hstack hS
  have hg (frame : Req × Z) (p : Par) :
      (encPar (step p frame.1)).length ≤ (encPar p).length + C * ((encFrame frame).length + 1) := by
    refine (hgrow p frame.1).trans (Nat.add_le_add_left (Nat.mul_le_mul_left C ?_) _)
    dsimp only [encFrame]
    rw [length_encPair]
    omega
  have hfold := budget_foldr (waitingStep_inSpace hstep) hg hregs.snd' hbase
  exact (budget_comp_linear hstep (budget_prod hfold hregs.fst')).of_enc_eq fun _ => rfl

/-- Reconstruct parameters when every replayed request preserves a common length invariant.
This permits a request to replace the current parameters with larger registers, provided the
new registers still fit the bound. The invariant and bound can depend on the input and stack. -/
theorem reconstruct_invariant {init : α → Par} {step : Par → Req → Par}
    {S : α → ℕ} {B W : (Req × List (Req × Z)) × α → ℕ}
    {Inv : ((Req × List (Req × Z)) × α) → Par → Prop}
    (hinit : ComputableInSpace init encA encPar S)
    (hstep : ComputableInSpace (fun x : Par × Req => step x.1 x.2)
      (encPair encPar encReq) encPar fun x => (encPair encPar encReq x).length)
    (hstack : (fun x => (encRequestStack encReq encZ x.1).length +
      Nat.log2 (encA x.2).length) ≼ B) (hS : (fun x => S x.2) ≼ B)
    (hbase : ∀ s, Inv s (init s.2))
    (hkeep : ∀ active waiting a f p, f ∈ waiting →
      Inv ((active, waiting), a) p → Inv ((active, waiting), a) (step p f.1))
    (hsize : ∀ s p, Inv s p → (encPar p).length ≤ W s) (hW : W ≼ B) :
    ComputableInSpace (reconstruct (Z := Z) init step)
      (encPair (encRequestStack encReq encZ) encA) encPar B := by
  have hr := budget_registers hstack
  have hi := budget_ofInput hinit hstack hS
  have hf := budget_foldr_invariant (waitingStep_inSpace hstep) hr.snd' hi hbase
    (fun ⟨⟨active, waiting⟩, a⟩ f p hm => hkeep active waiting a f p hm) hsize hW
  exact (budget_comp_linear hstep (budget_prod hf hr.fst')).of_enc_eq (fun _ => rfl)

/-- Parameters can be recomputed in space linear in the stored frames and logarithmic in the
read-only input. Each request may lengthen the parameters by a constant times its length. -/
theorem reconstruct_space {init : α → Par} {step : Par → Req → Par} {C : ℕ}
    (hinit : ComputableInSpace init encA encPar fun a => Nat.log2 (encA a).length)
    (hstep : ComputableInSpace (fun x : Par × Req => step x.1 x.2)
      (encPair encPar encReq) encPar fun x => (encPair encPar encReq x).length)
    (hgrow : ∀ p q, (encPar (step p q)).length ≤ (encPar p).length + C * ((encReq q).length + 1)) :
    ComputableInSpace (reconstruct (Z := Z) init step)
      (encPair (encRequestStack encReq encZ) encA) encPar fun x =>
        (encRequestStack encReq encZ x.1).length + Nat.log2 (encA x.2).length :=
  reconstruct_budget hinit hstep hgrow (.refl _) (.of_le fun _ => Nat.le_add_left _ _)

/-- Reconstruct the indexed caller's parameters together with the request it sent. Index
zero selects the immediate caller and the active request. An index beyond the waiting stack
returns no caller. The local state attached to the active request is immaterial. -/
def callerAt [Inhabited Z] (root : Par) (step : Par → Req → Par)
    (stack : Req × List (Req × Z)) (i : ℕ) : Option (Par × Req) :=
  match ((stack.1, default) :: stack.2).drop i with
  | child :: caller :: waiting =>
    some (reconstruct id step ((caller.1, waiting), root), child.1)
  | _ => none

/-- The immediate parent's parameters are those reconstructed for the first waiting frame. -/
theorem callerAt_zero [Inhabited Z] (root : Par) (step : Par → Req → Par)
    (q : Req) (f : Req × Z) (waiting : List (Req × Z)) :
    callerAt root step (q, f :: waiting) 0 =
      some (reconstruct id step ((f.1, waiting), root), q) := by
  rfl

/-- Past the immediate caller, indexing proceeds with that caller as the active request. -/
theorem callerAt_succ [Inhabited Z] (root : Par) (step : Par → Req → Par)
    (q : Req) (f : Req × Z) (waiting : List (Req × Z)) (i : ℕ) :
    callerAt root step (q, f :: waiting) (i + 1) = callerAt root step (f.1, waiting) i := by
  simp only [callerAt, List.drop_succ_cons]
  cases i with
  | zero => cases waiting <;> rfl
  | succ => rfl

/-- An indexed reconstruction uses workspace linear in the saved request stack, the
encoded initial registers, and the index. It reconstructs a single caller at a time. -/
theorem callerAt_inSpace [Inhabited Req] [Inhabited Z] {step : Par → Req → Par}
    (hreplay : ComputableInSpace (reconstruct (Z := Z) id step)
      (encPair (encRequestStack encReq encZ) encPar) encPar fun s =>
        (encPair (encRequestStack encReq encZ) encPar s).length) :
    ComputableInSpace (fun ((stack, root), i) => callerAt root step stack i)
      (encPair (encPair (encRequestStack encReq encZ) encPar) encNat)
      (encOption (encPair encPar encReq)) fun s =>
        (encPair (encPair (encRequestStack encReq encZ) encPar) encNat s).length := by
  let eFrame := encPair encReq encZ
  let eStack := encRequestStack encReq encZ
  let eRoot := encPair eStack encPar
  let e := encPair eRoot encNat
  have hid : ComputableInSpace id e e (fun s => (e s).length) := of_inO ComputableInO.id'
  have hstack := hid.fst'.fst'
  have hroot := hid.fst'.snd'
  have hframes := budget_cons (budget_prod hstack.fst' (budget_const (encB := encZ) default))
    hstack.snd'
  have hdrop := budget_comp_linear (listDrop eFrame) (budget_prod hframes hid.snd')
  have hparents := budget_tail hdrop
  have hchild := (budget_headD (default, default) hdrop).fst'
  have hparent := (budget_headD (default, default) hparents).fst'
  have hp := budget_comp_linear hreplay
    (budget_prod (budget_prod hparent (budget_tail hparents)) hroot)
  refine (budget_ite (budget_isEmpty hparents) (budget_const none)
    (budget_optionSome (budget_prod hp hchild))).of_enc_eq ?_
  rintro ⟨⟨⟨q, frames⟩, root⟩, i⟩
  cases he : ((q, (default : Z)) :: frames).drop i with
  | nil => simp [callerAt, he]
  | cons child rest =>
    cases rest <;> simp [callerAt, he]

end Reconstruct

section RequestReplay

open ComputableInSpace

/-- Frame the native parameters, then the active request and the waiting requests
in order from the immediate caller outward. Saved procedure states are absent. -/
abbrev encReplayParameters (ep : Par ↪ List Bool) (eq : Req ↪ List Bool) :=
  encPair ep (encPair eq (encList eq))

variable (P : ProcSystem encA encPar encReq encB encS)

private theorem replayParameters_space :
    let _ := P.finite
    let e := encRequestStack encReq (encOption P.encZ)
    ComputableInSpace (fun x : (Req × List P.Frame) × α =>
      (P.par x, (x.1.1, x.1.2.map Prod.fst))) (encPair e encA)
      (encReplayParameters encPar encReq) fun x => (e x.1).length + (encA x.2).length.log2 := by
  let _ := P.finite
  let z := encOption P.encZ
  let e := encRequestStack encReq z
  let cover : CoversContext e encA _ := .refl _
  have input := budget_registers cover
  have waiting := budget_listMap (fst encReq z) input.snd'
  exact budget_prod P.par_space (budget_prod input.fst' waiting)

/-- Make the request history available when giving a recursive semantics.
Controllers still use their original parameters, and the added request data
is reconstructed from the current stack. -/
@[expose] noncomputable def withRequestTrace :
    ProcSystem encA (encReplayParameters encPar encReq) encReq encB encS where
  κ := P.κ
  finite := P.finite
  kind := P.kind
  proc k := (P.proc k).comap Prod.fst (fst encPar (encPair encReq (encList encReq)))
  leaf := P.leaf
  par x :=
    let ((request, waiting), _) := x
    (P.par x, (request, waiting.map Prod.fst))
  kind_space := P.kind_space
  leaf_space := P.leaf_space
  par_space := by exact replayParameters_space P

/-- Recomputing parameters with a request trace preserves the interpreter
transition, with the original frame and state encodings. -/
theorem withRequestTrace_body : P.withRequestTrace.body = P.body := by
  funext input
  rcases input with ⟨⟨⟨⟨⟨q, z⟩, answer⟩, waiting⟩, s⟩, a⟩
  cases h : P.kind q with
  | none =>
    have lifted : P.withRequestTrace.kind q = none := h
    exact (P.withRequestTrace.body_leaf_of_kind lifted z answer waiting s a).trans
      (P.body_leaf_of_kind h z answer waiting s a).symm
  | some k =>
    have lifted : P.withRequestTrace.kind q = some k := h
    exact (P.withRequestTrace.body_proc_of_kind lifted z answer waiting s a).trans
      (P.body_proc_of_kind h z answer waiting s a).symm

/-- Recover the parameters of a new request from the caller's request trace. The
temporary replay uses empty saved states, so callers must show that their
parameter reconstruction depends only on the requests. -/
noncomputable def replayRequest (a : α) (caller : Par × (Req × List Req)) (q : Req) :
    Par × (Req × List Req) :=
  let (request, callers) := caller.2
  let waiting := request :: callers
  (P.par ((q, waiting.map fun req => (req, none)), a), (q, waiting))

/-- The trace extension satisfies the recursive parameter law when the native
parameters are independent of saved procedure states. -/
theorem withRequestTrace_par_cons (a : α)
    (erased : ∀ q (waiting : List P.Frame),
      P.par ((q, waiting.map (fun f => (f.1, none))), a) = P.par ((q, waiting), a))
    (q : Req) (f : P.Frame) (waiting : List P.Frame) :
    P.withRequestTrace.par ((q, f :: waiting), a) =
      P.replayRequest a (P.withRequestTrace.par ((f.1, waiting), a)) q := by
  change (P.par ((q, f :: waiting), a), (q, f.1 :: waiting.map Prod.fst)) =
    (P.par ((q, ((f.1 :: waiting.map Prod.fst).map fun req => (req, none))), a),
      (q, f.1 :: waiting.map Prod.fst))
  rw [← List.map_cons, List.map_map]
  exact congrArg (fun p => (p, q, (f :: waiting).map Prod.fst)) (erased q (f :: waiting)).symm

/-- Recover a leaf's reply from the request trace and shared state. This is the
leaf equation for a system whose leaves depend on the requests and input. -/
theorem withRequestTrace_leaf (a : α)
    (erased : ∀ q (waiting : List P.Frame) s,
      P.leaf (((q, waiting.map (fun f => (f.1, none))), s), a) = P.leaf (((q, waiting), s), a))
    (q : Req) (waiting : List P.Frame) (s : σ) :
    let (_, active, callers) := P.withRequestTrace.par ((q, waiting), a)
    P.withRequestTrace.leaf (((q, waiting), s), a) =
      P.leaf (((active, callers.map fun req => (req, none)), s), a) := by
  change P.leaf (((q, waiting), s), a) =
    P.leaf (((q, (waiting.map Prod.fst).map fun req => (req, none)), s), a)
  rw [List.map_map]
  exact (erased q waiting s).symm

/-- The native run of a controller also runs with the enriched parameters. -/
theorem withRequestTrace_runsTo {k : P.κ} {params : Par × (Req × List Req)}
    {oracle : Req → σ → β × σ} {frame : (P.proc k).Z × Option β} {s : σ} {out : β × σ}
    (run : (P.proc k).RunsTo params.1 oracle frame s out) :
    (P.withRequestTrace.proc k).RunsTo params oracle frame s out :=
  run.comap (fst encPar (encPair encReq (encList encReq)))

end RequestReplay

/-- **The semantics of a system** on an input `a`: the meaning of a request is a parameter that is
computed from the meaning of the caller. The legal meanings descend in a rank along the calls, and
pay for the frames that wait. -/
structure Meaning (P : ProcSystem encA encPar encReq encB encS) (a : α) where
  /-- The meaning of a request of a caller. -/
  step : Par → Req → Par
  /-- The kind of a meaning. -/
  kind : Par → Option P.κ
  /-- The answer of a leaf. -/
  leaf : Par → σ → β × σ
  /-- The legal meanings. -/
  Legal : Par → Prop
  /-- The rank. -/
  rank : Par → ℕ
  /-- The space of a meaning. -/
  need : Par → ℕ
  /-- The legal states. -/
  Inv : σ → Prop
  /-- A bound of the frames and states. -/
  W : ℕ
  par_cons : ∀ (q : Req) (f : P.Frame) (l : List P.Frame),
    P.par ((q, f :: l), a) = step (P.par ((f.1, l), a)) q
  kind_eq : ∀ (q : Req) (l : List P.Frame), Legal (P.par ((q, l), a)) →
    P.kind q = kind (P.par ((q, l), a))
  leaf_eq : ∀ (q : Req) (l : List P.Frame) s, Legal (P.par ((q, l), a)) → P.kind q = none →
    Inv s → P.leaf (((q, l), s), a) = leaf (P.par ((q, l), a)) s
  leaf_inv : ∀ p s, Legal p → kind p = none → Inv s → Inv (leaf p s).2
  state_le : ∀ s, Inv s → (encS s).length ≤ W
  entry_le : ∀ (q : Req) (l : List P.Frame), Legal (P.par ((q, l), a)) →
    (P.encFrame (q, none)).length ≤ W
  call : ∀ (q : Req) (l : List P.Frame) k z q', Legal (P.par ((q, l), a)) →
    P.kind q = some k → (P.proc k).Saves (P.par ((q, l), a)) z q' →
      Legal (step (P.par ((q, l), a)) q') ∧
      rank (step (P.par ((q, l), a)) q') < rank (P.par ((q, l), a)) ∧
      (P.encFrame (q, some ⟨k, z⟩)).length ≤ W ∧
      (P.encFrame (q, some ⟨k, z⟩)).length + 1 + need (step (P.par ((q, l), a)) q') ≤
        need (P.par ((q, l), a))

namespace Meaning

variable {P : ProcSystem encA encPar encReq encB encS} {a : α} (X : P.Meaning a) [Inhabited β]

open Classical in
/-- The value at a meaning, with a bound of the depth of the calls. -/
noncomputable def valueBelow : ℕ → Par → σ → β × σ
  | 0, _, s => (default, s)
  | n + 1, p, s => (X.kind p).elim (X.leaf p s) fun k =>
      if h : ∃ t, (P.proc k).RunsTo p (fun q => valueBelow n (X.step p q))
          ((P.proc k).start p, none) s t then h.choose else (default, s)

/-- **The value at a meaning.** -/
noncomputable def value (p : Par) : σ → β × σ := X.valueBelow (X.rank p + 1) p

/-- The meanings of requests above waiting frames. -/
@[expose] def Occurs (p : Par) : Prop := X.Legal p ∧ ∃ q l, p = P.par ((q, l), a)

variable {X}

omit [Inhabited β] in
theorem Occurs.call {p : Par} (hp : X.Occurs p) {k : P.κ} (hk : X.kind p = some k)
    {z : (P.proc k).Z} {q' : Req} (h : (P.proc k).Saves p z q') :
    X.Occurs (X.step p q') ∧ X.rank (X.step p q') < X.rank p := by
  obtain ⟨hp, q, l, rfl⟩ := hp
  have hk' := (X.kind_eq q l hp).trans hk
  obtain ⟨h₁, h₂, -⟩ := X.call q l k z q' hp hk' h
  exact ⟨⟨h₁, q', (q, some ⟨k, z⟩) :: l, (X.par_cons q' (q, some ⟨k, z⟩) l).symm⟩, h₂⟩

/-- A bound above the rank does not matter, and the values keep the legal states. -/
theorem valueBelow_eq {p : Par} (hp : X.Occurs p) {n : ℕ} (hn : X.rank p < n) {s : σ}
    (hs : X.Inv s) : X.valueBelow n p s = X.value p s ∧ X.Inv (X.valueBelow n p s).2 := by
  have key : ∀ m n, ∀ p, X.Occurs p → X.rank p < n → X.rank p < m → ∀ s, X.Inv s →
      X.valueBelow n p s = X.valueBelow m p s ∧ X.Inv (X.valueBelow n p s).2 := by
    intro m
    induction m with
    | zero => intro n p _ _ h; exact absurd h (Nat.not_lt_zero _)
    | succ m ih =>
      intro n p hp hn hm s hs
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      rw [valueBelow, valueBelow]
      rcases hk : X.kind p with _ | k
      · exact ⟨rfl, X.leaf_inv p s hp.1 hk hs⟩
      · simp only [Option.elim_some]
        have ho (z : (P.proc k).Z) (q : Req) (s : σ) (hz : (P.proc k).Saves p z q) (hs : X.Inv s) :
            X.valueBelow n (X.step p q) s = X.valueBelow m (X.step p q) s ∧
              X.Inv (X.valueBelow n (X.step p q) s).2 := by
          obtain ⟨h₁, h₂⟩ := hp.call hk hz
          exact ih n _ h₁ (by omega) (by omega) s hs
        have ho' (z : (P.proc k).Z) (q : Req) (s : σ) (hz : (P.proc k).Saves p z q) (hs : X.Inv s) :
            X.valueBelow m (X.step p q) s = X.valueBelow n (X.step p q) s ∧
              X.Inv (X.valueBelow m (X.step p q) s).2 := by
          obtain ⟨h₁, h₂⟩ := ho z q s hz hs
          exact ⟨h₁.symm, h₁ ▸ h₂⟩
        by_cases h : ∃ t, (P.proc k).RunsTo p (fun q => X.valueBelow n (X.step p q))
            ((P.proc k).start p, none) s t
        · obtain ⟨h₁, h₂⟩ := h.choose_spec.congr ho hs
          have h' : ∃ t, (P.proc k).RunsTo p (fun q => X.valueBelow m (X.step p q))
            ((P.proc k).start p, none) s t := ⟨_, h₁⟩
          rw [dite_eq_left h, dite_eq_left h']
          exact ⟨h₁.unique h'.choose_spec, h₂⟩
        · have h' : ¬∃ t, (P.proc k).RunsTo p (fun q => X.valueBelow m (X.step p q))
            ((P.proc k).start p, none) s t := fun ⟨t, ht⟩ => h ⟨t, (ht.congr ho' hs).1⟩
          rw [dite_eq_right h, dite_eq_right h']
          exact ⟨rfl, hs⟩
  exact key _ _ p hp hn (Nat.lt_succ_self _) s hs

theorem value_leaf {p : Par} (hk : X.kind p = none) (s : σ) : X.value p s = X.leaf p s := by
  rw [value, valueBelow, hk]
  rfl

/-- **The value is that of a run** of the procedure with the values of its requests. -/
theorem value_eq_of_runsTo {p : Par} (hp : X.Occurs p) {k : P.κ} (hk : X.kind p = some k) {s : σ}
    (hs : X.Inv s) {t : β × σ} (h : (P.proc k).RunsTo p (fun q => X.value (X.step p q))
      ((P.proc k).start p, none) s t) : X.value p s = t := by
  have ho (z : (P.proc k).Z) (q : Req) (s : σ) (hz : (P.proc k).Saves p z q) (hs : X.Inv s) :
      X.value (X.step p q) s = X.valueBelow (X.rank p) (X.step p q) s ∧
        X.Inv (X.value (X.step p q) s).2 := by
    obtain ⟨h₁, h₂⟩ := hp.call hk hz
    have h₃ := valueBelow_eq h₁ h₂ hs
    exact ⟨h₃.1.symm, h₃.1 ▸ h₃.2⟩
  have h' : ∃ t, (P.proc k).RunsTo p (fun q => X.valueBelow (X.rank p) (X.step p q))
      ((P.proc k).start p, none) s t := ⟨t, (h.congr ho hs).1⟩
  rw [value, valueBelow, hk]
  simp only [Option.elim_some]
  rw [dite_eq_left h']
  exact h'.choose_spec.unique (h.congr ho hs).1

/-- **The value at a procedure with a script** is its run with the values of the requests. -/
theorem value_proc {p : Par} (hp : X.Occurs p) {k : P.κ} (hk : X.kind p = some k)
    {p₀ : Proc encPar encReq encB encB} (hk₀ : P.proc k = p₀.raw) {s : σ} (hs : X.Inv s) :
    X.value p s = (p₀.script p).run (fun q => X.value (X.step p q)) s :=
  value_eq_of_runsTo hp hk hs (hk₀ ▸ p₀.runsTo_raw p _ s)

theorem value_inv {p : Par} (hp : X.Occurs p) {s : σ} (hs : X.Inv s) :
    X.Inv (X.value p s).2 := (valueBelow_eq hp (Nat.lt_succ_self _) hs).2

/-- The value agrees with a specification that matches the leaves and is realized by
one run of each procedure when the procedure receives the specification's child answers. -/
theorem value_eq_of_spec {spec : Par → σ → β × σ}
    (hleaf : ∀ p, X.Occurs p → X.kind p = none → ∀ s, X.Inv s → X.leaf p s = spec p s)
    (hrun : ∀ p, X.Occurs p → ∀ k, X.kind p = some k → ∀ s, X.Inv s →
      (P.proc k).RunsTo p (fun q => spec (X.step p q))
        ((P.proc k).start p, none) s (spec p s))
    {p : Par} (hp : X.Occurs p) {s : σ} (hs : X.Inv s) : X.value p s = spec p s := by
  induction hn : X.rank p using Nat.strong_induction_on generalizing p s with
  | _ n ih =>
    cases hk : X.kind p with
    | none => exact (value_leaf hk s).trans (hleaf p hp hk s hs)
    | some k =>
      apply value_eq_of_runsTo hp hk hs
      refine ((hrun p hp k hk s hs).congr (Inv := X.Inv) ?_ hs).1
      intro z q state hz hstate
      obtain ⟨hchild, hlt⟩ := hp.call hk hz
      have he := ih _ (hn ▸ hlt) hchild hstate rfl
      exact ⟨he.symm, he ▸ value_inv hchild hstate⟩

/-- The recursion returns the value when the procedures have runs and the values of reachable
requests satisfy the answer predicate. -/
theorem calls (hX : ∀ p, X.Occurs p → ∀ k, X.kind p = some k → ∀ s, X.Inv s → ∃ t,
      (P.proc k).RunsTo p (fun q => X.value (X.step p q)) ((P.proc k).start p, none) s t)
    (q : Req) (l : List P.Frame) (h : X.Legal (P.par ((q, l), a))) {s : σ}
    (hs : X.Inv s) (AnswerOk : β → Prop := fun _ => True)
    (hanswer : ∀ p, X.Occurs p → ∀ s, X.Inv s → AnswerOk (X.value p s).1 := by
      intros
      trivial) :
    Calls P.body P.encFrame encS a X.W l (((q, none), none), s)
      (X.need (P.par ((q, l), a))) (X.value (P.par ((q, l), a)) s) AnswerOk := by
  induction hr : X.rank (P.par ((q, l), a)) using Nat.strong_induction_on generalizing q l s with
  | _ r ih =>
    have hp : X.Occurs (P.par ((q, l), a)) := ⟨h, q, l, rfl⟩
    have hv := hanswer _ hp s hs
    rcases hk : P.kind q with _ | k
    · rw [value_leaf ((X.kind_eq q l h).symm.trans hk), ← X.leaf_eq q l s h hk hs] at hv ⊢
      exact P.calls_leaf hk (X.entry_le q l h) (X.state_le s hs) AnswerOk hv
    · have hk' := (X.kind_eq q l h).symm.trans hk
      obtain ⟨t, ht⟩ := hX _ hp k hk' s hs
      rw [value_eq_of_runsTo hp hk' hs ht] at hv ⊢
      refine P.calls_raw hk rfl (Inv := X.Inv) ht (X.entry_le q l h)
        (fun z q' hz => (X.call q l k z q' h hk hz).2.2.1) X.state_le
        (fun z q' s hz hs => ?_) hs hv
      obtain ⟨h₁, h₂, -, h₃⟩ := X.call q l k z q' h hk hz
      have hcons := X.par_cons q' (q, some ⟨k, z⟩) l
      have hp' := (hp.call hk' hz).1
      refine ⟨value_inv hp' hs, X.need (X.step (P.par ((q, l), a)) q'), h₃, ?_⟩
      have := ih _ (hr ▸ h₂) q' ((q, some ⟨k, z⟩) :: l) (by rw [hcons]; exact h₁) hs
        (by rw [hcons])
      rwa [hcons] at this

end Meaning

end ProcSystem

end Turing.MultiTapeTM
