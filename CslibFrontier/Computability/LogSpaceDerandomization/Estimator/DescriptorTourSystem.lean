/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorTour
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcSystem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Sum

/-!
# Exact descriptor tours in the procedure evaluator

A waiting tour frame retains its leaf context. The exact leaves read that context and the shared
cursor when the tour requests a move. The procedure parameters supply the independent control
geometry and the direction of the search.

## Main results

* `DescriptorTour.system_calls` embeds a raw tour run into the shared evaluator, with a bound on
  the tour frame, leaf request, cursor and answers.
* `DescriptorTour.exists_inSpace_run` certifies the run of every well-formed forward or backward
  exact invocation with linear extra workspace in those sizes and logarithmic input access.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment.DescriptorTour

open Cslib.Complexity Cslib.LogSpaceEstimation Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInSpace

/-- The row context for leaf moves and the control data needed to invoke the tour. -/
structure Invocation (m : ℕ) where
  /-- The row and group context used by the exact moves. -/
  context : LeafContext m
  /-- The tour's geometry and direction. -/
  call : TourCall

variable {m : ℕ}

noncomputable section

/-- Frame the move context before the tour's control data. -/
enc_structure encInvocation : Invocation m where
  context : (encLeafContext (m := m)), call : encTourCall

end

/-- A request starts a tour or performs a move for its caller. -/
abbrev SystemRequest (m : ℕ) := Invocation m ⊕ Request

/-- A sum tag, followed by either the invocation or the exact leaf request. -/
noncomputable abbrev encSystemRequest : SystemRequest m ↪ List Bool :=
  encSum encInvocation encRequest

private noncomputable def systemProc (m : ℕ) :
    RawProc encTourCall (encSystemRequest (m := m)) encAnswer encAnswer :=
  rawProc.mapAsk (fun (_, q) => .inr q) (budget_sumInr (snd encTourCall encRequest))

private abbrev SystemFrame (m : ℕ) := SystemRequest m × Option (Σ _ : Unit, (systemProc m).Z)

private noncomputable abbrev encSystemFrame : SystemFrame m ↪ List Bool :=
  encPair encSystemRequest (encOption (encSigma (encFinite Unit) fun _ => (systemProc m).enc))

private noncomputable abbrev encStack : SystemRequest m × List (SystemFrame m) ↪ List Bool :=
  encPair encSystemRequest (encList encSystemFrame)

private def emptyCall : TourCall := ⟨⟨0, 0, 0⟩, .inl 0⟩

private def emptyContext : LeafContext m :=
  ⟨⟨⟨0, 0, 0, 0, 0, [], []⟩, 0, .bin, false⟩, 0, 0, 0, 0,
    fun _ => (fun _ => 0, fun _ => 0)⟩

private def parentContext (l : List (SystemFrame m)) : Option (LeafContext m) :=
  (l.headD (.inr .nop, none)).1.elim (fun v => some v.context) (fun _ => none)

private theorem parentContext_inSpace :
    ComputableInSpace (parentContext (m := m)) (encList encSystemFrame) (encOption encLeafContext)
      fun l => (encList encSystemFrame l).length := by
  let el := encList (encSystemFrame (m := m))
  have h := budget_headD (.inr .nop, none) (budget_id (enc := el) (.refl _))
  have hc := sumElim (encA := encInvocation (m := m)) (encB := encRequest)
    (budget_optionSome (encInvocation_context_budget (budget_id (.refl _)))) (budget_const none)
  exact (budget_comp_linear hc h.fst').of_enc_eq fun _ => rfl

private def systemPar {α : Type} : (SystemRequest m × List (SystemFrame m)) × α → TourCall :=
  fun ((q, _), _) => q.elim Invocation.call (fun _ => emptyCall)

private theorem systemPar_inSpace {α : Type} (encA : α ↪ List Bool) :
    ComputableInSpace systemPar (encPair (encStack (m := m)) encA) encTourCall
      fun x => (encStack x.1).length + Nat.log2 (encA x.2).length := by
  have regs := budget_registers (encR := encStack (m := m)) (encA := encA) (.refl _)
  have h := budget_comp_linear (sumElim (encB := encRequest)
    (encInvocation_call_budget (budget_id (.refl _))) (budget_const emptyCall)) regs.fst'
  exact h.of_enc_eq fun _ => rfl

private abbrev StackInput (m : ℕ) := (SystemRequest m × List (SystemFrame m)) × ℕ

private noncomputable abbrev encStackInput : StackInput m ↪ List Bool := encPair encStack encNat

private def leafRegisters (x : StackInput m) : LeafContext m × Request × ℕ :=
  let ((q, l), s) := x
  let c := parentContext l
  (c.getD emptyContext, if c.isSome then q.elim (fun _ => .nop) id else .nop, s)

private theorem leafRegisters_inSpace {α : Type} (encA : α ↪ List Bool) :
    ComputableInSpace (fun x => leafRegisters x.1) (encPair (encStackInput (m := m)) encA)
      encLeafRegisters fun x => (encStackInput x.1).length + Nat.log2 (encA x.2).length := by
  have regs := budget_registers (encR := encStackInput (m := m)) (encA := encA) (.refl _)
  have hc := budget_comp_linear parentContext_inSpace regs.fst'.snd'
  have hq := budget_comp_linear (sumElim (encA := encInvocation)
    (budget_const (encB := encRequest) Request.nop) (budget_id (.refl _))) regs.fst'.fst'
  have hq' := budget_ite (budget_optionIsSome hc) hq (budget_const Request.nop)
  exact budget_prod (budget_optionGetD emptyContext hc) (budget_prod hq' regs.snd')

private noncomputable def leafAnswer {α : Type} {encA : α ↪ List Bool}
    (F : PairedTimeLayerFamily encA) (p : EstimatorParams) (N : ℕ)
    (x : StackInput m × α) : Answer × ℕ :=
  let (c, q, s) := leafRegisters x.1
  exactOracle F x.2 { p with roof := c.roof } c.task N c.clock c.slack c.modulus c.environment q s

private theorem leafAnswer_inSpace {α : Type} {encA : α ↪ List Bool}
    (F : PairedTimeLayerFamily encA) (p : EstimatorParams) (N : ℕ) :
    ComputableInSpace (leafAnswer (m := m) F p N) (encPair encStackInput encA) encLeafOutput
      fun x => (encStackInput x.1).length + Nat.log2 (encA x.2).length := by
  have h := budget_let (encR := encStackInput (m := m)) (encA := encA)
    (encS := encLeafRegisters (m := m)) (encC := encLeafOutput)
    (S := fun a => Nat.log2 (encA a).length)
    (leafRegisters_inSpace encA) (exactOracle_inSpace F p N) (.refl _)
    (.of_le fun _ => Nat.le_add_left _ _)
  exact h.of_enc_eq fun _ => rfl

/-- Interpret exact descriptor tours with the shared procedure evaluator and cursor. -/
noncomputable def system {α : Type} {encA : α ↪ List Bool} (F : PairedTimeLayerFamily encA)
    (p : EstimatorParams) (N : ℕ) :
    ProcSystem encA encTourCall (encSystemRequest (m := m)) encAnswer encNat where
  κ := Unit
  finite := inferInstance
  kind q := q.elim (fun _ => some ()) (fun _ => none)
  proc _ := systemProc m
  par := systemPar
  leaf := leafAnswer F p N
  kind_space := sumElim (budget_const (some ())) (budget_const none)
  par_space := systemPar_inSpace encA
  leaf_space := leafAnswer_inSpace F p N

/-- A leaf directly below a waiting tour runs the exact move in that tour's context. -/
private theorem system_leaf {α : Type} {encA : α ↪ List Bool} (F : PairedTimeLayerFamily encA)
    (p : EstimatorParams) (N : ℕ) (a : α) (v : Invocation m) (q : Request) (s : ℕ)
    (z : Option (Σ k, ((system (m := m) F p N).proc k).Z))
    (l : List (system (m := m) F p N).Frame) :
    (system F p N).leaf (((.inr q, (.inl v, z) :: l), s), a) =
      exactOracle F a { p with roof := v.context.roof } v.context.task N
        v.context.clock v.context.slack
        v.context.modulus v.context.environment q s := by
  simp only [system, leafAnswer, leafRegisters, parentContext]
  rfl

/-- A common encoded-length bound for the tour frame, leaf request, cursor, and answer. -/
noncomputable def workspace (v : Invocation m) : ℕ :=
  let g := v.call.geometry
  32 + 2 * (encSystemRequest (.inl v)).length + 4 * (encNat (g.bound + 1)).length +
    6 * (encNat g.count).length + 5 * (encNat g.ports).length +
    (encNat v.context.modulus).length

/-- A raw tour run transports to the shared evaluator above any waiting stack. Its only child
is a leaf, so the stack charge above the caller is at most the encoded tour frame plus one. -/
theorem system_calls {α : Type} {encA : α ↪ List Bool} (F : PairedTimeLayerFamily encA)
    (p : EstimatorParams) (N : ℕ) (a : α) (v : Invocation m) {s : ℕ} {r : Answer × ℕ}
    (l : List (system (m := m) F p N).Frame) (hP : F.dim a ≤ v.context.modulus)
    (hports : v.call.geometry.ports = F.dIn) (hs : s < v.context.modulus)
    (hrun : rawProc.RunsTo v.call
      (exactOracle F a { p with roof := v.context.roof } v.context.task N
        v.context.clock v.context.slack
        v.context.modulus v.context.environment) (rawProc.start v.call, none) s r)
    (hr : (encAnswer r.1).length ≤ workspace v) :
    let S := system (m := m) F p N
    Calls S.body S.encFrame encNat a (workspace v) l
      (((.inl v, none), none), s) (workspace v + 1) r
      (fun ans => (encAnswer ans).length ≤ workspace v) := by
  let S := system (m := m) F p N
  let c := v.context
  let g := v.call.geometry
  let oracle := exactOracle F a { p with roof := c.roof } c.task N c.clock c.slack
    c.modulus c.environment
  let oracle' : SystemRequest m → ℕ → Answer × ℕ := fun q =>
    q.elim (fun _ x => (none, x)) oracle
  have run : (S.proc ()).RunsTo v.call oracle' ((S.proc ()).start v.call, none) s r := by
    have hr' := RawProc.RunsTo.mapAsk (k := rawProc) (oracle' := oracle')
      (encQ' := encSystemRequest) (f := fun (_, q) => Sum.inr q)
      (budget_sumInr (snd encTourCall encRequest)) hrun
    exact hr'
  have hf₀ : (S.encFrame (.inl v, none)).length ≤ workspace v := by
    change (encSystemFrame (.inl v, none)).length ≤ _
    simp only [encSystemFrame, length_encPair, encOption_none, List.length_nil]
    dsimp only [workspace]
    omega
  have cursorBound (x : ℕ) (hx : x < c.modulus) : (encNat x).length ≤ workspace v := by
    have hb := length_encNat_mono hx.le
    change (encNat x).length ≤ _
    dsimp only [workspace]
    change (encNat x).length ≤ _ + (encNat c.modulus).length
    omega
  have savesFrame (z : (S.proc ()).Z) (q : SystemRequest m) (hz : (S.proc ()).Saves v.call z q) :
      (S.encFrame (.inl v, some ⟨(), z⟩)).length ≤ workspace v := by
    obtain ⟨req, hsave, rfl⟩ := hz
    have hlen := frame_length_le hsave.1
    dsimp only at hlen
    have hunit : (encFinite Unit ()).length ≤ 1 :=
      (length_encFinite_lt ()).le.trans (by simp)
    change (encSystemFrame (.inl v, some ⟨(), z⟩)).length ≤ _
    simp only [encSystemFrame, length_encPair, encOption_some, List.length_cons, length_encSigma]
    change 2 * (encSystemRequest (.inl v)).length + 1 +
      (2 * (encFinite Unit ()).length + 1 + (encFrame z).length + 1) ≤ _
    dsimp only [workspace]
    omega
  refine ProcSystem.calls_raw (P := S) (k := ()) (p := v.call) (Inv := (· < c.modulus)) rfl rfl run
    hf₀ savesFrame cursorBound ?_ hs hr
  intro z q x hz hx
  obtain ⟨req, hsave, rfl⟩ := hz
  have hsize := request_length_le hsave
  have hq : (S.encFrame (.inr req, none)).length ≤ workspace v := by
    change (encSystemFrame (.inr req, none)).length ≤ _
    simp only [encSystemFrame, length_encPair, encOption_none, List.length_cons, List.length_nil,
      encSystemRequest, encSum_inr]
    dsimp only [workspace]
    omega
  have bounds := exactOracle_bounds F a { p with roof := c.roof } c.task N c.clock c.slack
    c.modulus c.environment hP
    (q := req) hx
  have ha : (encAnswer (oracle req x).1).length ≤ workspace v := by
    have hmax : (encNat (max F.dIn 2)).length ≤ (encNat g.ports).length + (encNat 2).length := by
      rw [← hports]
      change (encNat (max g.ports 2)).length ≤ _
      rw [Nat.max_def]
      split <;> omega
    have hconst : (encNat 2).length ≤ 4 := by decide
    dsimp only [workspace]
    have hanswer := bounds.1
    change (encAnswer (oracle req x).1).length ≤ 2 + (encNat (max F.dIn 2)).length at hanswer
    dsimp only [g] at hmax
    omega
  refine ⟨bounds.2, 0, ?_, ?_⟩
  · have hh := savesFrame z (.inr req) ⟨req, hsave, rfl⟩
    omega
  · let waiting : List S.Frame := (.inl v, some ⟨(), z⟩) :: l
    have hl : S.leaf (((.inr req, waiting), x), a) = oracle req x :=
      system_leaf F p N a v req x (some ⟨(), z⟩) l
    have hb : (encAnswer (S.leaf (((.inr req, waiting), x), a)).1).length ≤ workspace v :=
      hl ▸ ha
    have hr' := S.calls_leaf (l := waiting) (n := 0) rfl hq (cursorBound x hx)
      (fun ans => (encAnswer ans).length ≤ workspace v) hb
    change Calls S.body S.encFrame encNat a (workspace v) waiting
      (((.inr req, none), none), x) 0 (oracle req x) _
    exact hl ▸ hr'

private abbrev goodDirection (g : ControlParams) : ℕ ⊕ ℕ → Prop :=
  Sum.elim (· < g.count) (· ≤ g.bound)

private theorem invocation_runs {α : Type} {encA : α ↪ List Bool} (F : PairedTimeLayerFamily encA)
    (p : EstimatorParams) (N : ℕ) (a : α) (v : Invocation m) {s : ℕ}
    (hP : F.dim a ≤ v.context.modulus) (hs : s < v.context.modulus)
    (hc : v.call.geometry.count = descCount m p.walk N v.context.slack)
    (hp : v.call.geometry.ports = F.dIn)
    (hv : goodDirection v.call.geometry v.call.direction) :
    ∃ r, rawProc.RunsTo v.call
      (exactOracle F a { p with roof := v.context.roof } v.context.task N
        v.context.clock v.context.slack
        v.context.modulus v.context.environment) (rawProc.start v.call, none) s r ∧
      (encAnswer r.1).length ≤ workspace v := by
  obtain ⟨c, ⟨⟨K, count, ports⟩, dir⟩⟩ := v
  change count = descCount m p.walk N c.slack at hc
  change ports = _ at hp
  subst count ports
  cases dir with
  | inl i =>
    obtain ⟨r, hr, _, hlen, _⟩ :=
      rawProc_runs_forward F a { p with roof := c.roof } c.task N c.clock c.slack
        c.modulus c.environment K (i := i) hP hv hs
    refine ⟨r, hr, ?_⟩
    have hb : (encNat K).length ≤ (encNat (K + 1)).length :=
      length_encNat_mono (Nat.le_succ K)
    dsimp only [workspace]
    omega
  | inr j =>
    obtain ⟨r, hr, _, hlen, _⟩ :=
      rawProc_runs_backward F a { p with roof := c.roof } c.task N c.clock c.slack
        c.modulus c.environment K j hP hs hv
    change (encAnswer r.1).length ≤ 3 + (encNat (descCount m p.walk N c.slack)).length at hlen
    refine ⟨r, hr, ?_⟩
    dsimp only [workspace]
    omega

/-- The shared evaluator computes the answer and next cursor of a well-formed exact tour.
Its extra workspace is linear in the invocation's encoded size charges and the logarithm of
its input length. A rejected search still has a run, as in the raw tour. -/
theorem exists_inSpace_run {α : Type} {encA : α ↪ List Bool}
    (F : PairedTimeLayerFamily encA) (p : EstimatorParams) (N : ℕ)
    {init : α → Invocation m × ℕ} {S : α → ℕ}
    (hinit : ComputableInSpace init encA (encPair encInvocation encNat) S)
    (hP : ∀ a, F.dim a ≤ (init a).1.context.modulus)
    (hs : ∀ a, (init a).2 < (init a).1.context.modulus)
    (hc : ∀ a, (init a).1.call.geometry.count = descCount m p.walk N (init a).1.context.slack)
    (hp : ∀ a, (init a).1.call.geometry.ports = F.dIn)
    (hv : ∀ a, Sum.elim (· < (init a).1.call.geometry.count) (· ≤ (init a).1.call.geometry.bound)
      (init a).1.call.direction) :
    ∃ run : α → Answer × ℕ,
      ComputableInSpace run encA encLeafOutput
        (fun a => S a + 3 * workspace (init a).1 + 1 + Nat.log2 (encA a).length) ∧
      ∀ a,
        let v := (init a).1
        rawProc.RunsTo v.call
          (exactOracle F a { p with roof := v.context.roof } v.context.task N
        v.context.clock v.context.slack
            v.context.modulus v.context.environment) (rawProc.start v.call, none) (init a).2
          (run a) := by
  have hex a := invocation_runs F p N a (init a).1 (hP a) (hs a) (hc a) (hp a) (hv a)
  choose run hrun hlen using hex
  refine ⟨run, ?_, hrun⟩
  have hinit' := budget_prod (budget_sumInl (encC := encRequest) hinit.fst') hinit.snd'
  have h := (system (m := m) F p N).computableInSpace_with_answers hinit'
    (W := fun a => workspace (init a).1) (B := fun a => workspace (init a).1 + 1)
    (b := fun a => workspace (init a).1)
    (AnswerOk := fun a ans => (encAnswer ans).length ≤ workspace (init a).1)
    (fun _ _ h => h) (fun a =>
      system_calls F p N a (init a).1 [] (hP a) (hp a) (hs a) (hrun a) (hlen a))
  exact h.weaken (.of_le fun _ => by omega)

end Matrix.HierarchyParams.H4RankEnvironment.DescriptorTour
