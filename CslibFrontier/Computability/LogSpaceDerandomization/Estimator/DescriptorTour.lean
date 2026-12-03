/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ExactMoveSpace
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RecursiveVisit
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.PredecessorTourSpace
public import CslibFrontier.Computability.StreamArithmetic.ScoreTerminalTour
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcGuard
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import Mathlib.Data.List.Nodup

/-!
# The exact branch of the estimator descriptor tour

The tour uses a numbered descriptor at a start, and the same number and an incoming port at
the intermediate node after an exact move. Every successful exact descriptor ends at the
same control node. The exact leaf requests reconstruct the descriptor using the row's slack.
The cursor changes only in the leaves and is shared by the search.

## Main results

* `exactTerminal_inSpace` and `exactTerminal_eq_pos`: native forward motion to the mathematical
  endpoint of a numbered exact descriptor.
* `DescriptorTour.frame_length_le` and `DescriptorTour.request_length_le`: the binary frame and
  admitted request lengths in terms of the descriptor count, in-degree and start bound.
* `DescriptorTour.firstCandidate_inSpace` and `DescriptorTour.nextCandidate_inSpace`: enumerating
  predecessors takes linear workspace in the binary arguments.
* `DescriptorTour.actIndexed_inSpace` certifies the complete indexed control step.
* `DescriptorTour.rawProc_runs_forward` and `DescriptorTour.rawProc_runs_backward` give runs
  with bounded answers and cursors, including rejected requests.
* `DescriptorTour.rawProc_runs_pair` shows that the raw procedure follows the tour and reverses
  it from the reported token when the number of starts fits the bound.
* `DescriptorTour.act_eq_exactTour`: indexed candidate control agrees with graph traversal.
* `DescriptorTour.exactTour_sound` proves that the predecessors undo the steps and preserve the
  bounds on the descriptor, port and shared cursor.
* `DescriptorTour.exactOracle_inSpace` certifies the exact leaf interpreter with read-only input.
* `DescriptorTour.exactOracle_bounds` bounds its answer and the next cursor.
* `DescriptorTour.exactTour_oracle` relates the exact leaf requests and their answers to the graph,
  including preservation of the cursor on rejection.
* `DescriptorTour.exactTour_below` bounds the predecessor tree by three levels.
* `DescriptorTour.exactTour_step_iff_pos` identifies the exact starting edges using the descriptor
  endpoint in the row.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment.DescriptorTour

open Cslib.Complexity Cslib.Probability Cslib.LogSpaceEstimation Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInSpace
open Cslib.Complexity.PairedTimeLayerFamily

/-- Only the descriptor number and the inverse token are saved as node data. -/
inductive Node where
  /-- Start at a numbered descriptor. -/
  | start (index : ℕ)
  /-- An exact descriptor reached its endpoint through this incoming port. -/
  | exact (index incoming : ℕ)
  /-- The common terminal node at an accepted endpoint. -/
  | done

/-- The inverse leaf has one candidate. At the common end, a candidate specifies the
descriptor and its incoming port. -/
inductive Candidate where
  /-- Invert the exact move. -/
  | source
  /-- Recover the intermediate node with a particular inverse token. -/
  | exact (index incoming : ℕ)
  deriving DecidableEq

/-- Sum tags for start, intermediate and terminal, followed by the binary descriptor number
and, at the intermediate node, the binary incoming port. -/
enc_inductive encNode : Node where
  | start : encNat
  | exact : encNat, encNat
  | done

/-- A tag for the inverse leaf or a pair with the framed binary descriptor and binary port. -/
enc_inductive encCandidate : Candidate where
  | source
  | exact : encNat, encNat

attribute [nolint defsWithUnderscore] encNode_toSum encNode_elim
  encCandidate_toSum encCandidate_elim

/-- The phase, binary counters, node and candidate control of the exact tour, in that order. -/
abbrev encFrame := Tour.encFrame encNode encCandidate

private def candidateAt (ports cursor : ℕ) : Candidate :=
  .exact (cursor / ports) (cursor % ports)

private theorem candidateAt_injective (ports : ℕ) : Function.Injective (candidateAt ports) := by
  intro i j h
  have hd : i / ports = j / ports := (Candidate.exact.inj h).1
  have hm : i % ports = j % ports := (Candidate.exact.inj h).2
  calc
    i = ports * (i / ports) + i % ports := (Nat.div_add_mod i ports).symm
    _ = ports * (j / ports) + j % ports := by rw [hd, hm]
    _ = j := Nat.div_add_mod j ports

private theorem candidateAt_index {ports incoming : ℕ} (index : ℕ) (h : incoming < ports) :
    candidateAt ports (ports * index + incoming) = .exact index incoming := by
  simp [candidateAt, Nat.mul_add_div (by omega : 0 < ports), Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]

private def exactCandidates (count ports : ℕ) : List Candidate :=
  (List.range (count * ports)).map (candidateAt ports)

private theorem exactCandidates_eq_product (count ports : ℕ) :
    exactCandidates count ports =
      ((List.range count).product (List.range ports)).map (fun (i, q) => Candidate.exact i q) := by
  induction count with
  | zero => simp [exactCandidates, List.product]
  | succ count ih =>
    calc
      exactCandidates (count + 1) ports =
          exactCandidates count ports ++ (List.range ports).map (Candidate.exact count) := by
        change (List.range ((count + 1) * ports)).map (candidateAt ports) = _
        rw [Nat.succ_mul, List.range_add, List.map_append, List.map_map]
        refine congrArg (exactCandidates count ports ++ ·) (List.map_congr_left ?_)
        intro j hj
        change candidateAt ports (count * ports + j) = Candidate.exact count j
        rw [Nat.mul_comm count ports]
        exact candidateAt_index count (List.mem_range.mp hj)
      _ = _ := by
        rw [ih, List.range_succ]
        simp [List.product]

private theorem mem_exactCandidates {count ports i q : ℕ} :
    Candidate.exact i q ∈ exactCandidates count ports ↔ i < count ∧ q < ports := by
  unfold exactCandidates
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨index, hb, h⟩
    have hp : 0 < ports := Nat.pos_of_ne_zero (fun he => by simp [he] at hb)
    obtain ⟨rfl, rfl⟩ := Candidate.exact.inj h
    exact ⟨(Nat.div_lt_iff_lt_mul hp).2 hb, Nat.mod_lt _ hp⟩
  · rintro ⟨hi, hq⟩
    refine ⟨ports * i + q, ?_, candidateAt_index i hq⟩
    have h := Nat.mul_le_mul_right ports hi
    rw [Nat.succ_mul] at h
    rw [Nat.mul_comm ports i]
    omega

/-- A request for an exact leaf, or for resumption with the same cursor. -/
inductive Request where
  /-- Resume without moving. -/
  | nop
  /-- Visit a numbered descriptor. -/
  | exactVisit (index : ℕ)
  /-- Reverse a numbered descriptor with its incoming port. -/
  | exactUnvisit (index incoming : ℕ)

/-- Sum tags for no-op, visit and unvisit, with the binary descriptor and, for unvisit, the
binary port. -/
enc_inductive encRequest : Request where
  | nop
  | exactVisit : encNat
  | exactUnvisit : encNat, encNat

attribute [nolint defsWithUnderscore] encRequest_toSum encRequest_elim

/-- An answer is a rejection, a leaf port or start ordinal, or a start node. -/
abbrev Answer := Option (ℕ ⊕ Node)

/-- The optional answer tag, then a sum tag for a binary number or a node. -/
abbrev encAnswer : Answer ↪ List Bool := encOption (encSum encNat encNode)

variable {α : Type} {enc : α ↪ List Bool} (F : PairedTimeLayerFamily enc) (a : α)
  {m : ℕ} (p : EstimatorParams) (τ : RowTaskData m) (N M d P : ℕ) (σ : EnvData 3)

private noncomputable def visit (index x : ℕ) : Option ℕ × ℕ :=
  (Desc.ofNat m N d index).exactVisit F a p τ N M d P σ x

private noncomputable def unvisit (index q y : ℕ) : Option ℕ × ℕ :=
  (Desc.ofNat m N d index).exactUnvisit F a p τ N M d P σ y q

private def nodeAnswer (k : ℕ → Node) : Option Answer → Option Node
  | some (some (.inl q)) => some (k q)
  | _ => none

private def moveResult {S : Type} (k : ℕ → Node) (r : Option ℕ × S) : Option (S × Node) :=
  r.1.map fun q => (r.2, k q)

private theorem moveResult_eq_some {S : Type} {k : ℕ → Node} {r : Option ℕ × S} {y : S} {n : Node} :
    moveResult k r = some (y, n) ↔ ∃ q, r = (some q, y) ∧ k q = n := by
  simp only [moveResult, Option.map_eq_some_iff, Prod.ext_iff, and_assoc]

private theorem moveResult_eq_none {S : Type} {k : ℕ → Node} {r : Option ℕ × S} :
    moveResult k r = none ↔ r.1 = none :=
  Option.map_eq_none_iff

private theorem nodeAnswer_move {S : Type} (k : ℕ → Node) (r : Option ℕ × S) :
    (nodeAnswer k (some (r.1.map Sum.inl))).map (r.2, ·) = moveResult k r := by
  cases r with
  | mk port cursor => cases port <;> rfl

/-- The paired leaf interpreter returns the port and moves the shared cursor. -/
def moveOracle {S : Type} (forward : ℕ → S → Option ℕ × S)
    (backward : ℕ → ℕ → S → Option ℕ × S) : Request → S → Answer × S
  | .nop, x => (none, x)
  | .exactVisit i, x =>
    let r := forward i x
    (r.1.map Sum.inl, r.2)
  | .exactUnvisit i q, y =>
    let r := backward i q y
    (r.1.map Sum.inl, r.2)

/-- The exact leaf interpreter reconstructs its descriptor from the request index. -/
noncomputable def exactOracle : Request → ℕ → Answer × ℕ :=
  moveOracle (visit F a p τ N M d P σ) (unvisit F a p τ N M d P σ)


/-- The visit reply carries the incoming port of the numbered exact descriptor. -/
theorem exactOracle_visit (i x : ℕ) :
    exactOracle F a p τ N M d P σ (.exactVisit i) x =
      let r := (Desc.ofNat m N d i).exactVisit F a p τ N M d P σ x
      (r.1.map Sum.inl, r.2) := by
  unfold exactOracle moveOracle visit
  rfl

/-- The unvisit reply carries the outgoing port recovered from the complete reverse test. -/
theorem exactOracle_unvisit (i q y : ℕ) :
    exactOracle F a p τ N M d P σ (.exactUnvisit i q) y =
      let r := (Desc.ofNat m N d i).exactUnvisit F a p τ N M d P σ y q
      (r.1.map Sum.inl, r.2) := by
  unfold exactOracle moveOracle unvisit
  rfl


section LeafSpace

/-- The row and group context shared by the exact tour's leaf requests. -/
structure LeafContext (m : ℕ) where
  /-- The row task in its stored representation. -/
  task : RowTaskData m
  /-- The input-dependent upper exponent of a bin. -/
  roof : ℕ
  /-- The row's table budget. -/
  clock : ℕ
  /-- The slack of the group supplying the descriptor. -/
  slack : ℕ
  /-- The field modulus. -/
  modulus : ℕ
  /-- The row's environment. -/
  environment : EnvData 3

noncomputable section

/-- Frame the row task, binary roof and clock, unary slack and binary modulus before the
environment. -/
enc_structure encLeafContext : LeafContext m where
  task : (encRowTaskData (m := m)), roof : encNat, clock : encNat,
  slack : encUnary, modulus : encNat,
  environment : (encEnvData 3)

/-- Frame the group context and request before the binary shared cursor. -/
abbrev encLeafRegisters : LeafContext m × Request × ℕ ↪ List Bool :=
  encPair encLeafContext (encPair encRequest encNat)

/-- Frame the leaf registers before the read-only input. -/
abbrev encLeafInput {α : Type} (encA : α ↪ List Bool) :
    (LeafContext m × Request × ℕ) × α ↪ List Bool := encPair encLeafRegisters encA

/-- Frame the returned answer before the binary cursor. -/
abbrev encLeafOutput : Answer × ℕ ↪ List Bool := encPair encAnswer encNat

end

private def LeafContext.numbered (c : LeafContext m) (N i x : ℕ) : ExactVisitRegisters m :=
  ⟨Desc.ofNat m N c.slack i, c.task, c.roof, c.clock, c.slack, c.modulus, c.environment, x⟩

private noncomputable abbrev leafWorkspace {α : Type} (encA : α ↪ List Bool)
    (x : (LeafContext m × Request × ℕ) × α) : ℕ :=
  (encLeafRegisters x.1).length + Nat.log2 (encA x.2).length

private theorem budget_numbered {X : Type} {encX : X ↪ List Bool} {S : X → ℕ}
    {ctx : X → LeafContext m} {i x : X → ℕ}
    (hc : ComputableInSpace ctx encX encLeafContext S)
    (hi : ComputableInSpace i encX encNat S) (hx : ComputableInSpace x encX encNat S) :
    ComputableInSpace (fun v => (ctx v).numbered N (i v) (x v))
      encX encExactVisitRegisters S :=
  let hs := encLeafContext_slack_budget hc
  encExactVisitRegisters_mk_budget (budget_descOfNat m (budget_const N) (budget_unaryToNat hs) hi)
    (encLeafContext_task_budget hc) (encLeafContext_roof_budget hc)
    (encLeafContext_clock_budget hc) hs
    (encLeafContext_modulus_budget hc) (encLeafContext_environment_budget hc) hx

private theorem budget_moveAnswer {X : Type} {encX : X ↪ List Bool} {S : X → ℕ}
    {g : X → Option ℕ × ℕ} (hg : ComputableInSpace g encX encExactMove S) :
    ComputableInSpace (fun x => ((g x).1.map Sum.inl, (g x).2)) encX encLeafOutput S := by
  have htag := optionElim (encE := encAnswer) none
    (budget_optionSome (budget_sumInl (encC := encNode) (budget_id (.refl _))))
  have h := budget_prod (budget_comp_linear htag hg.fst') hg.snd'
  refine h.of_enc_eq ?_
  intro x
  cases g x with
  | mk port cursor => cases port <;> rfl

/-- Interpret the three exact-tour requests using registers and logarithmic access to the
original input. The descriptor is reconstructed from the request index. The workspace bound
charges the stored registers and group slack. -/
theorem exactOracle_inSpace :
    ComputableInSpace (fun ((c, q, x), a) =>
      exactOracle F a { p with roof := c.roof } c.task N c.clock c.slack
        c.modulus c.environment q x)
      (encLeafInput (m := m) enc) encLeafOutput
      fun (reg, a) => (encLeafRegisters reg).length + Nat.log2 (enc a).length := by
  have hcover : CoversContext (encLeafRegisters (m := m)) enc (leafWorkspace enc) := .refl _
  have hinput : (fun x => Nat.log2 (enc x.2).length) ≼ leafWorkspace (m := m) enc :=
    .of_le fun _ => Nat.le_add_left _ _
  have hregs := budget_registers hcover
  have hc := hregs.fst'
  have hq := hregs.snd'.fst'
  have hx := hregs.snd'.snd'
  have hvisit := budget_comp_linear encRequest_exactVisit_matches_inSpace hq
  have hunvisit := budget_comp_linear encRequest_exactUnvisit_matches_inSpace hq
  have hi := budget_optionGetD 0 (budget_comp_linear encRequest_exactVisit_field0?_inSpace hq)
  have hri := budget_optionGetD 0 (budget_comp_linear encRequest_exactUnvisit_field0?_inSpace hq)
  have hrp := budget_optionGetD 0 (budget_comp_linear encRequest_exactUnvisit_field1?_inSpace hq)
  have hv := budget_let (S := fun a => Nat.log2 (enc a).length)
    (budget_numbered N hc hi hx) (exactVisit_inSpace F p N) hcover hinput
  have hr := budget_let (S := fun a => Nat.log2 (enc a).length)
    (budget_prod (budget_numbered N hc hri hx) hrp)
    (exactUnvisit_inSpace F p N) hcover hinput
  have hidentity := budget_prod (budget_const (encB := encAnswer) none) hx
  refine (budget_ite hvisit (budget_moveAnswer hv)
    (budget_ite hunvisit (budget_moveAnswer hr) hidentity)).of_enc_eq ?_
  rintro ⟨⟨c, q, x⟩, a⟩
  cases q <;> rfl

/-- A forward terminal descriptor needs the row context and binary descriptor index, framed
before the binary cursor. -/
noncomputable abbrev encExactTerminalRegisters : LeafContext m × ℕ × ℕ ↪ List Bool :=
  encPair encLeafContext (encPair encNat encNat)

/-- Follow a numbered exact descriptor. The terminal caller gets a success bit and the next
cursor. The raw visit still checks the descriptor and both endpoint masks. -/
noncomputable def exactTerminal (c : LeafContext m) (i x : ℕ) : Bool × ℕ :=
  let r := visit F a {p with roof := c.roof} c.task N c.clock c.slack
    c.modulus c.environment i x
  (r.1.isSome, r.2)

/-- The numbered terminal reports the exact visit's endpoint and restores the source on failure. -/
theorem exactTerminal_eq_endpoint (c : LeafContext m) (i x : ℕ) :
    let result := (Desc.ofNat m N c.slack i).exactVisit F a {p with roof := c.roof}
      c.task N c.clock c.slack c.modulus c.environment x
    exactTerminal F a p N c i x =
      (result.1.map fun _ => result.2).elim (false, x) (fun y => (true, y)) := by
  intro result
  change (result.1.isSome, result.2) = _
  cases he : result.1 with
  | none =>
    have hr : result = (none, x) :=
      (Desc.ofNat m N c.slack i).exactVisit_of_none F a {p with roof := c.roof}
        c.task N c.clock c.slack c.modulus c.environment x he
    simp [hr]
  | some port => rfl

/-- The terminal leaf uses the exact visit's native workspace and returns a Boolean answer. -/
theorem exactTerminal_inSpace :
    ComputableInSpace (fun ((c, i, x), a) => exactTerminal F a p N c i x)
      (encPair (encExactTerminalRegisters (m := m)) enc) (encPair encBool encNat)
      fun (reg, a) => (encExactTerminalRegisters reg).length + Nat.log2 (enc a).length := by
  let er := encExactTerminalRegisters (m := m)
  let S (x : (LeafContext m × ℕ × ℕ) × α) := (er x.1).length + Nat.log2 (enc x.2).length
  have hcover : CoversContext er enc S := .refl _
  have hinput : (fun x => Nat.log2 (enc x.2).length) ≼ S := .of_le fun _ => Nat.le_add_left _ _
  have hregs := budget_registers hcover
  have hv := budget_let (S := fun a => Nat.log2 (enc a).length)
    (budget_numbered N hregs.fst' hregs.snd'.fst' hregs.snd'.snd')
    (exactVisit_inSpace F p N) hcover hinput
  exact budget_prod (budget_optionIsSome hv.fst') hv.snd'

/-- The framed exact descriptor registers followed by the terminal caller's suspended stack. -/
noncomputable abbrev encGuardedExactRegisters {Par Req Z : Type}
    (encPar : Par ↪ List Bool) (encReq : Req ↪ List Bool) (encZ : Z ↪ List Bool) :=
  encPair (encExactTerminalRegisters (m := m)) (DescEndpointMap.encStackContext encReq encZ encPar)

/-- Follow the exact edge and apply the pending terminal maps. A failed edge or rejected
terminal check returns to the original source. Terminal checks are local computations
over the suspended requests. -/
noncomputable def guardedExactTerminal {Par Req Z : Type} [Inhabited Z]
    (step : Par → Req → Par) (stop : Req → Bool)
    (check : Par × Req → Option (DescEndpointMap m))
    (stack : (Req × List (Req × Z)) × Par) (c : LeafContext m) (i x : ℕ) : Bool × ℕ :=
  let r := exactTerminal F a p N c i x
  if r.1 then
    (DescEndpointMap.scanStack step stop check stack c.modulus r.2).elim (false, x)
      (fun y => (true, y))
  else (false, x)

/-- The guarded leaf applies the pending completions to the unguarded endpoint.
A missing endpoint or a rejected completion leaves the source unchanged. -/
theorem guardedExactTerminal_of_endpoint {Par Req Z : Type} [Inhabited Z]
    (step : Par → Req → Par) (stop : Req → Bool) (check : Par × Req → Option (DescEndpointMap m))
    (stack : (Req × List (Req × Z)) × Par) (c : LeafContext m) (i x : ℕ) {endpoint : Option ℕ}
    (h : exactTerminal F a p N c i x = endpoint.elim (false, x) (fun y => (true, y))) :
    guardedExactTerminal F a p N step stop check stack c i x =
      (endpoint.bind (DescEndpointMap.scanStack step stop check stack c.modulus)).elim
        (false, x) (fun y => (true, y)) := by
  rw [guardedExactTerminal, h]
  cases endpoint <;> rfl

/-- Guarding an exact terminal visit uses requests alone from the supplied stack. -/
theorem guardedExactTerminal_map_frames {Par Req Z Z' : Type} [Inhabited Z] [Inhabited Z']
    (f : Z → Z') (step : Par → Req → Par) (stop : Req → Bool)
    (check : Par × Req → Option (DescEndpointMap m)) (root : Par) (q : Req)
    (waiting : List (Req × Z)) (c : LeafContext m) (i x : ℕ) :
    guardedExactTerminal F a p N step stop check
        ((q, waiting.map (fun (r, z) => (r, f z))), root) c i x =
      guardedExactTerminal F a p N step stop check ((q, waiting), root) c i x := by
  simp only [guardedExactTerminal, DescEndpointMap.scanStack_map_frames f]

/-- The guarded exact leaf uses space linear in the exact registers and the encoded stack,
plus logarithmic workspace in the original read-only input. -/
theorem guardedExactTerminal_inSpace {Par Req Z : Type}
    [Inhabited Par] [Inhabited Req] [Inhabited Z]
    {encPar : Par ↪ List Bool} {encReq : Req ↪ List Bool} {encZ : Z ↪ List Bool}
    {step : Par → Req → Par} {stop : Req → Bool}
    {check : Par × Req → Option (DescEndpointMap m)}
    (hreplay : ComputableInSpace (ProcSystem.reconstruct (Z := Z) id step)
      (DescEndpointMap.encStackContext encReq encZ encPar) encPar fun s =>
        (DescEndpointMap.encStackContext encReq encZ encPar s).length)
    (hstop : ComputableInSpace stop encReq encBool fun x => (encReq x).length)
    (hcheck : ComputableInSpace check (encPair encPar encReq) (encOption encDescEndpointMap)
      fun s => (encPair encPar encReq s).length) :
    ComputableInSpace (fun (((c, i, x), stack), a) =>
      guardedExactTerminal F a p N step stop check stack c i x)
      (encPair (encGuardedExactRegisters (m := m) encPar encReq encZ) enc)
      (encPair encBool encNat) fun (reg, a) =>
        (encGuardedExactRegisters (m := m) encPar encReq encZ reg).length +
          Nat.log2 (enc a).length := by
  let er := encGuardedExactRegisters (m := m) encPar encReq encZ
  let S := fun reg : _ × α => (er reg.1).length + Nat.log2 (enc reg.2).length
  have hr := budget_registers (encR := er) (encA := enc) (BigOLe.refl S)
  have hinput : (fun r : _ × α => Nat.log2 (enc r.2).length) ≼ S :=
    .of_le fun _ => Nat.le_add_left _ _
  have he := budget_let (S := fun a => Nat.log2 (enc a).length) hr.fst'
    (exactTerminal_inSpace F p N) (.refl _) hinput
  have hx := hr.fst'.snd'.snd'
  have hP := encLeafContext_modulus_budget hr.fst'.fst'
  have hg := budget_comp_linear (DescEndpointMap.scanStack_inSpace hreplay hstop hcheck)
    (budget_prod hr.snd' (budget_prod hP he.snd'))
  have hs := budget_boolAnd he.fst' (budget_optionIsSome hg)
  refine (budget_prod hs (budget_ite hs (budget_optionGetD 0 hg) hx)).of_enc_eq ?_
  rintro ⟨⟨⟨c, i, x⟩, stack⟩, a⟩
  rcases hm : exactTerminal F a p N c i x with ⟨ok, y⟩
  cases ok <;> cases hc : DescEndpointMap.scanStack step stop check stack c.modulus y <;>
    simp [guardedExactTerminal, hm, hc]

/-- The guarded commit preserves the field range of the shared cursor. -/
theorem guardedExactTerminal_bounds {Par Req Z : Type} [Inhabited Z]
    (step : Par → Req → Par) (stop : Req → Bool) (check : Par × Req → Option (DescEndpointMap m))
    (stack : (Req × List (Req × Z)) × Par) (c : LeafContext m) (i : ℕ) {x : ℕ}
    (hx : x < c.modulus) : (guardedExactTerminal F a p N step stop check stack c i x).2 <
      c.modulus := by
  dsimp only [guardedExactTerminal]
  split
  · cases h : DescEndpointMap.scanStack step stop check stack c.modulus
        (exactTerminal F a p N c i x).2 with
    | none => exact hx
    | some y => exact DescEndpointMap.scanStack_lt h
  · exact hx

/-- The oracle returns a port of bounded encoded length and keeps the cursor within the field
modulus. -/
theorem exactOracle_bounds (hP : F.dim a ≤ P) {q : Request} {x : ℕ} (hx : x < P) :
    let r := exactOracle F a p τ N M d P σ q x
    (encAnswer r.1).length ≤ 2 + (encNat (max F.dIn 2)).length ∧ r.2 < P := by
  have hport (i : ℕ) (hi : i ≤ max F.dIn 2) :
      (encAnswer (some (.inl i))).length ≤ 2 + (encNat (max F.dIn 2)).length := by
    have := length_encNat_mono hi
    simp only [encAnswer, encOption_some, encSum_inl, List.length_cons]
    omega
  cases q with
  | nop => simp [exactOracle, moveOracle, encAnswer, hx]
  | exactVisit i =>
    rcases hr : visit F a p τ N M d P σ i x with ⟨_ | port, y⟩
    · have h := (Desc.ofNat m N d i).exactVisit_of_none F a p τ N M d P σ x
        (show (visit F a p τ N M d P σ i x).1 = none by rw [hr])
      change visit F a p τ N M d P σ i x = (none, x) at h
      rw [hr] at h
      obtain ⟨_, rfl⟩ := Prod.mk.inj h
      simp [exactOracle, moveOracle, hr, encAnswer, hx]
    · obtain ⟨hy, hq⟩ := (Desc.ofNat m N d i).exactVisit_bounds F a p τ N M d P σ x hr
      simpa only [exactOracle, moveOracle, hr, Option.map_some] using
        ⟨hport port (hq.le.trans (le_max_left _ _)), hy.trans_le hP⟩
  | exactUnvisit i j =>
    rcases hr : unvisit F a p τ N M d P σ i j x with ⟨_ | port, y⟩
    · have h := (Desc.ofNat m N d i).exactUnvisit_of_none F a p τ N M d P σ x j
        (show (unvisit F a p τ N M d P σ i j x).1 = none by rw [hr])
      change unvisit F a p τ N M d P σ i j x = (none, x) at h
      rw [hr] at h
      obtain ⟨_, rfl⟩ := Prod.mk.inj h
      simp [exactOracle, moveOracle, hr, encAnswer, hx]
    · let D := Desc.ofNat m N d i
      obtain ⟨hv, hp⟩ := (D.exactUnvisit_eq_some_iff F a p τ N M d P σ).mp hr
      have he := D.exactVisit_outPort F a p τ N M d P σ y hv
      obtain ⟨hy, hb, -, -⟩ := F.bounds_of_outPortNat_eq_some a he
      rw [← hp] at hb
      simpa only [exactOracle, moveOracle, hr, Option.map_some] using
        ⟨hport port (hb.le.trans (le_max_right _ _)), hy.trans_le hP⟩

end LeafSpace

/-- The bounds on the data in a node of the exact descriptor tour. -/
@[expose] def Legal (count dIn : ℕ) : Node → Prop
  | .start i => i < count
  | .exact i q => i < count ∧ q < dIn
  | .done => True

/-- The exact tour's requests and answers depend on the node and candidate. Its descriptor
and incoming-port counts determine the candidates at the common end. -/
def control (count ports : ℕ) : Tour.Control Node Candidate Request Answer where
  cands
    | .start _ => []
    | .exact _ _ => [.source]
    | .done => exactCandidates count ports
  idx
    | .exact i q => .exact i q
    | _ => .source
  mark
    | .start _ => true
    | _ => false
  final
    | .done => true
    | _ => false
  out r := r
  nop := .nop
  ask
    | .exact i q, .source => .exactUnvisit i q
    | _, _ => .nop
  got
    | .exact i _, .source, r => nodeAnswer (fun _ => .start i) r
    | .done, .exact i q, _ => some (.exact i q)
    | _, _, _ => none
  askUp
    | .start i => .exactVisit i
    | _ => .nop
  gotUp
    | .start i, r => nodeAnswer (.exact i) r
    | .exact _ _, _ => some .done
    | .done, _ => none
/-- The common end enumerates exactly the valid descriptor and incoming-port pairs. -/
@[simp] theorem exact_mem_cands_done {count ports i q : ℕ} :
    Candidate.exact i q ∈ (control count ports).cands .done ↔ i < count ∧ q < ports :=
  mem_exactCandidates

/-- The two-edge traversal of a paired move. The intermediate node remembers the returned
port, which becomes part of the canonical index into the predecessors of the terminal node. -/
def moveTour {S : Type} (count ports : ℕ) (forward : ℕ → S → Option ℕ × S)
    (backward : ℕ → ℕ → S → Option ℕ × S) : Tour S Node Candidate Request Answer where
  step
    | (x, .start i) => moveResult (.exact i) (forward i x)
    | (y, .exact _ _) => some (y, .done)
    | (_, .done) => none
  pre
    | (y, .exact i q), .source => moveResult (fun _ => .start i) (backward i q y)
    | (y, .done), .exact i q => some (y, .exact i q)
    | _, _ => none
  toControl := control count ports

/-- The paired traversal specialized to the exact descriptors of one group. -/
noncomputable def exactTour : Tour ℕ Node Candidate Request Answer :=
  moveTour (descCount m p.walk N d) F.dIn (visit F a p τ N M d P σ) (unvisit F a p τ N M d P σ)

private theorem length_encNode_le {count ports : ℕ} {node : Node}
    (h : Legal count ports node) :
    (encNode node).length ≤ 3 + 2 * (encNat count).length + (encNat ports).length := by
  cases node with
  | start i =>
    have hi := length_encNat_mono (Nat.le_of_lt h)
    simp only [encNode_apply, encNode_toSum, encSum_inl, List.length_cons]
    omega
  | exact i q =>
    have hi := length_encNat_mono (Nat.le_of_lt h.1)
    have hq := length_encNat_mono (Nat.le_of_lt h.2)
    simp only [encNode_apply, encNode_toSum, encSum_inl, encSum_inr, List.length_cons,
      length_encPair]
    omega
  | done => simp [encNode_apply, encNode_toSum, encUnit]; omega

private theorem length_encCandidate_le {count ports : ℕ} {i : Candidate}
    (h : i ∈ exactCandidates count ports) :
    (encCandidate i).length ≤ 2 + 2 * (encNat count).length + (encNat ports).length := by
  cases i with
  | source => simp [encCandidate_apply, encCandidate_toSum, encUnit]; omega
  | exact i q =>
    obtain ⟨hi, hq⟩ := mem_exactCandidates.mp h
    have h₁ := length_encNat_mono hi.le
    have h₂ := length_encNat_mono hq.le
    simp only [encCandidate_apply, encCandidate_toSum, encSum_inr, length_encPair,
      List.length_cons]
    omega

variable {F a p τ N M d P σ}

/-- A legal exact frame fits in a fixed number of binary registers, even when the descriptor
range is large. -/
theorem frame_length_le {count ports K : ℕ} {f : Tour.Frame Node Candidate}
    (h : (control count ports).Legal (Legal count ports) K f) :
    (encFrame f).length ≤ 30 + 4 * (encNat (K + 1)).length +
      6 * (encNat count).length + 3 * (encNat ports).length := by
  let B := 3 + 2 * (encNat count).length + (encNat ports).length
  let I := 2 + 2 * (encNat count).length + (encNat ports).length
  have hcand (i) (hi : i ∈ (control count ports).cands f.node) :
      (encCandidate i).length ≤ I := by
    cases hn : f.node with
    | start j => simp [control, hn] at hi
    | exact j q =>
      have he : i = .source := by simpa [control, hn] using hi
      subst i
      simp [I, encCandidate_apply, encCandidate_toSum, encUnit]
      omega
    | done => exact length_encCandidate_le (by simpa [control, hn] using hi)
  have := h.length_encFrame_le encNode encCandidate B I (length_encNode_le h.node) hcand
  change (Tour.encFrame encNode encCandidate f).length ≤ _
  dsimp only [B, I] at this
  omega

/-- An admitted request carries at most the descriptor number and port of its saved frame. -/
theorem request_length_le {count ports K : ℕ} {f : Tour.Frame Node Candidate} {r : Request}
    (h : (control count ports).Saves (Legal count ports) K f r) :
    (encRequest r).length ≤ 3 + 2 * (encNat count).length +
      (encNat ports).length := by
  obtain ⟨hf, rfl | ⟨i, _, rfl⟩ | ⟨_, rfl⟩⟩ := h
  · simp [control, encRequest_apply, encRequest_toSum, encUnit]; omega
  · have hn := hf.node
    cases he : f.node with
    | exact j q =>
      cases i with
      | source =>
        rw [he] at hn
        have h₁ := length_encNat_mono (Nat.le_of_lt hn.1)
        have h₂ := length_encNat_mono (Nat.le_of_lt hn.2)
        simp only [control, encRequest_apply, encRequest_toSum, encSum_inr,
          List.length_cons, length_encPair]
        omega
      | exact _ _ => simp [control, encRequest_apply, encRequest_toSum, encUnit]; omega
    | start _ | done => simp [control, encRequest_apply, encRequest_toSum, encUnit]; omega
  · have hn := hf.node
    cases he : f.node with
    | start j =>
      rw [he] at hn
      have h₁ := length_encNat_mono (Nat.le_of_lt hn)
      simp only [control, encRequest_apply, encRequest_toSum, encSum_inl, encSum_inr,
        List.length_cons]
      omega
    | exact _ _ | done => simp [control, encRequest_apply, encRequest_toSum, encUnit]; omega

variable (F a p τ N M d P σ)

/-- The first candidate can be computed by decoding an endpoint of the index interval. -/
def firstCandidate (count ports : ℕ) (forward : Bool) : Node → Tour.Sub Candidate
  | .start _ => .exit
  | .exact .. => .ask .source
  | .done =>
    let bound := count * ports
    Tour.atOrExit bound (candidateAt ports) (if forward then 0 else bound - 1)

private def nextAt (count ports : ℕ) (forward : Bool) (index incoming : ℕ) :
    Tour.Sub Candidate :=
  if index < count ∧ incoming < ports then
    let cursor := ports * index + incoming
    if forward then Tour.atOrExit (count * ports) (candidateAt ports) (cursor + 1)
    else if 0 < cursor then .ask (candidateAt ports (cursor - 1)) else .exit
  else .exit

/-- The next candidate is the successor or predecessor of the row-major index.
An invalid candidate or an exhausted interval exits the enumeration. -/
def nextCandidate (count ports : ℕ) (forward : Bool) (node : Node) (i : Candidate) :
    Tour.Sub Candidate :=
  match node, i with
  | .done, .exact index incoming => nextAt count ports forward index incoming
  | _, _ => .exit

section
variable {X : Type} {encX : X ↪ List Bool} {S : X → ℕ} {count ports cursor : X → ℕ}

private theorem budget_candidateAt (hp : ComputableInSpace ports encX encNat S)
    (hi : ComputableInSpace cursor encX encNat S) :
    ComputableInSpace (fun x => candidateAt (ports x) (cursor x)) encX encCandidate S :=
  (encCandidate_exact_inSpace (budget_natDiv hi hp) (budget_natMod hi hp)).weaken
    ⟨2, fun _ => by dsimp; omega⟩

private theorem budget_atOrExit (hn : ComputableInSpace count encX encNat S)
    (hp : ComputableInSpace ports encX encNat S)
    (hi : ComputableInSpace cursor encX encNat S) :
    ComputableInSpace (fun x => Tour.atOrExit (count x) (candidateAt (ports x)) (cursor x))
      encX (Tour.encSub encCandidate) S :=
  budget_iteProp (budget_natLt hi hn)
    (Tour.budget_subCandidate (budget_const false) (budget_candidateAt hp hi))
    (budget_const (Tour.Sub.exit : Tour.Sub Candidate))

/-- The enumeration stores the binary descriptor count and port count, then the direction. -/
abbrev encEnumeration : ℕ × ℕ × Bool ↪ List Bool := encPair encNat (encPair encNat encBool)

private theorem firstAt_inSpace :
    ComputableInSpace (fun (count, ports, fwd) =>
      let limit := count * ports
      Tour.atOrExit limit (candidateAt ports) (if fwd then 0 else limit - 1))
      encEnumeration (Tour.encSub encCandidate) fun x => (encEnumeration x).length := by
  have hcount := fst encNat (encPair encNat encBool)
  have hrest := snd encNat (encPair encNat encBool)
  have hlimit := budget_natMul hcount hrest.fst'
  exact budget_atOrExit hlimit hrest.fst'
    (budget_ite hrest.snd' (budget_const 0) (budget_natSub hlimit (budget_const 1)))

end

/-- Finding the first predecessor candidate uses workspace linear in the encoded
counts, direction and node. -/
theorem firstCandidate_inSpace :
    ComputableInSpace (fun ((count, ports, fwd), node) => firstCandidate count ports fwd node)
      (encPair encEnumeration encNode) (Tour.encSub encCandidate)
      fun x => (encPair encEnumeration encNode x).length := by
  have h := encNode_elim_inSpace (S0 := fun _ => 0) (S1 := fun _ => 0)
    (budget_const (encIn := encPair encEnumeration encNat) (encB := Tour.encSub encCandidate) .exit)
    (budget_const (.ask .source)) (budget_comp_linear firstAt_inSpace (fst encEnumeration encUnit))
  refine (h.of_enc_eq ?_).weaken ⟨4, ?_⟩
  · rintro ⟨⟨count, ports, fwd⟩, _ | _ | _⟩ <;> rfl
  · rintro ⟨x, i | ⟨i, q⟩ | _⟩ <;>
      simp only [encNode_elim, encNode_toSum, Sum.elim_inl, Sum.elim_inr, length_encPair,
        encNode_apply, encSum_inl, encSum_inr, List.length_cons] <;> omega

private theorem nextAt_inSpace :
    ComputableInSpace (fun ((count, ports, fwd), index, port) => nextAt count ports fwd index port)
      (encPair encEnumeration (encPair encNat encNat)) (Tour.encSub encCandidate)
      fun x => (encPair encEnumeration (encPair encNat encNat) x).length := by
  have hparams := fst encEnumeration (encPair encNat encNat)
  have hcand := snd encEnumeration (encPair encNat encNat)
  have hp := hparams.snd'.fst'
  have hn := hparams.fst'
  have hi := budget_natAdd (budget_natMul hp hcand.fst') hcand.snd'
  have hfwd := budget_atOrExit (budget_natMul hn hp) hp (budget_natAdd hi (budget_const 1))
  have hprev := Tour.budget_subCandidate (budget_const false)
    (budget_candidateAt hp (budget_natSub hi (budget_const 1)))
  have hback := budget_iteProp (budget_natLt (budget_const 0) hi) hprev
    (budget_const (Tour.Sub.exit : Tour.Sub Candidate))
  exact budget_iteProp (budget_decideAnd (budget_natLt hcand.fst' hn) (budget_natLt hcand.snd' hp))
    (budget_ite hparams.snd'.snd' hfwd hback) (budget_const (Tour.Sub.exit : Tour.Sub Candidate))

private theorem nextFromCandidate_inSpace :
    ComputableInSpace (fun ((count, ports, fwd), i) => nextCandidate count ports fwd .done i)
      (encPair encEnumeration encCandidate) (Tour.encSub encCandidate)
      fun x => (encPair encEnumeration encCandidate x).length := by
  have h := encCandidate_elim_inSpace (S0 := fun _ => 0) (budget_const .exit) nextAt_inSpace
  refine (h.of_enc_eq ?_).weaken ⟨3, ?_⟩
  · rintro ⟨⟨count, ports, fwd⟩, _ | _⟩ <;> rfl
  · rintro ⟨x, _ | ⟨i, q⟩⟩ <;>
      simp only [encCandidate_elim, encCandidate_toSum, Sum.elim_inl, Sum.elim_inr, length_encPair,
        encCandidate_apply, encSum_inl, encSum_inr, List.length_cons] <;> omega

/-- Store the enumeration parameters, framed current candidate and node in that order. -/
abbrev encNextInput := encPair (encPair encEnumeration encCandidate) encNode

/-- Advancing the predecessor candidate requires only space linear in the encoded arguments. -/
theorem nextCandidate_inSpace :
    ComputableInSpace (fun (((count, ports, fwd), i), node) => nextCandidate count ports fwd node i)
      encNextInput (Tour.encSub encCandidate) fun x => (encNextInput x).length := by
  let encCtx := encPair encEnumeration encCandidate
  have h := encNode_elim_inSpace (S0 := fun _ => 0) (S1 := fun _ => 0)
    (budget_const .exit) (budget_const .exit)
    (budget_comp_linear nextFromCandidate_inSpace (fst encCtx encUnit))
  refine (h.of_enc_eq ?_).weaken ⟨4, ?_⟩
  · rintro ⟨⟨⟨count, ports, fwd⟩, i⟩, _ | _ | _⟩ <;> cases i <;> rfl
  · rintro ⟨x, i | ⟨i, q⟩ | _⟩ <;>
      simp only [encNextInput, encCtx, encNode_elim, encNode_toSum, Sum.elim_inl, Sum.elim_inr,
        length_encPair, encNode_apply, encSum_inl, encSum_inr, List.length_cons] <;> omega

section Native

private theorem nodeCases_inSpace {X Y : Type} {encX : X ↪ List Bool} {encY : Y ↪ List Bool}
    {start : X × ℕ → Y} {edge : X × ℕ × ℕ → Y} {done : X → Y}
    (hs : ComputableInSpace start (encPair encX encNat) encY
      fun x => (encPair encX encNat x).length)
    (he : ComputableInSpace edge (encPair encX (encPair encNat encNat)) encY
      fun x => (encPair encX (encPair encNat encNat) x).length)
    (hd : ComputableInSpace done encX encY fun x => (encX x).length) :
    ComputableInSpace (fun (x, node) => match node with
      | Node.start i => start (x, i)
      | .exact i q => edge (x, i, q)
      | .done => done x)
      (encPair encX encNode) encY fun x => (encPair encX encNode x).length := by
  have h := encNode_elim_inSpace hs he (budget_comp_linear hd (fst encX encUnit))
  refine (h.of_enc_eq ?_).weaken ⟨4, ?_⟩
  · rintro ⟨x, i | ⟨i, q⟩ | _⟩ <;> rfl
  · rintro ⟨x, i | ⟨i, q⟩ | _⟩ <;>
      simp only [encNode_elim, encNode_toSum, Sum.elim_inl, Sum.elim_inr, encNode_apply,
        encSum_inl, encSum_inr, length_encPair, List.length_cons] <;> omega

private abbrev encReply := encOption encAnswer
private abbrev encNodeResult := encOption encNode
private abbrev encPorts := encPair encNat encNat

private theorem nodeAnswer_inSpace {X : Type} {encX : X ↪ List Bool}
    {k : X × ℕ → Node}
    (hk : ComputableInSpace k (encPair encX encNat) encNode
      fun x => (encPair encX encNat x).length) :
    ComputableInSpace (fun (x, r) => nodeAnswer (fun q => k (x, q)) r)
      (encPair encX encReply) encNodeResult fun x => (encPair encX encReply x).length := by
  have hsum := sumElimSnd (encB := encNode) (budget_optionSome hk) (budget_const none)
  have ho := optionElimSnd (encP := encX) (budget_const none) hsum
  have hh := optionElimSnd (encP := encX) (budget_const none) ho
  exact hh.of_enc_eq fun ⟨x, r⟩ => by rcases r with (_ | (_ | (q | n))) <;> rfl

private theorem exactIdx_inSpace :
    ComputableInSpace (control 0 0).idx encNode encCandidate fun x => (encNode x).length := by
  have h := encCandidate_exact_inSpace (fst encNat encNat) (snd encNat encNat)
  have hpair := h.weaken ((BigOLe.refl _).add (BigOLe.refl _))
  exact (budget_comp_linear (optionElim Candidate.source hpair)
    encNode_exact_payload?_inSpace).of_enc_eq fun x => by cases x <;> rfl

private theorem exactAsk_inSpace :
    ComputableInSpace (fun (node, i) => (control 0 0).ask node i)
      (encPair encNode encCandidate) encRequest
      fun x => (encPair encNode encCandidate x).length := by
  let en := encPair encNode encCandidate
  have hp := budget_comp_linear encNode_exact_payload?_inSpace (fst encNode encCandidate)
  have he := encRequest_exactUnvisit_inSpace (fst encNat encNat) (snd encNat encNat)
  have he' := he.weaken ((BigOLe.refl _).add (BigOLe.refl _))
  have hc := budget_comp_linear encCandidate_source_matches_inSpace (snd encNode encCandidate)
  exact (budget_ite hc (budget_comp_linear (optionElim Request.nop he') hp)
    (budget_const (encIn := en) .nop)).of_enc_eq fun (node, i) => by
      cases node <;> cases i <;> rfl

private theorem exactAskUp_inSpace :
    ComputableInSpace (control 0 0).askUp encNode encRequest fun x => (encNode x).length := by
  exact (budget_comp_linear (optionElim Request.nop (encRequest_exactVisit_inSpace
    (budget_id (.refl _)))) encNode_start_field0?_inSpace).of_enc_eq fun x => by
      cases x <;> rfl

private theorem exactGot_inSpace :
    ComputableInSpace (fun (node, i, r) => (control 0 0).got node i r)
      (Tour.encGotInput encNode encCandidate encAnswer) encNodeResult
      fun x => (Tour.encGotInput encNode encCandidate encAnswer x).length := by
  let ec := encPair encCandidate encReply
  have hctx := fst ec encPorts
  have ha := hctx.snd'
  have hindex := (snd ec encPorts).fst'
  have hresponse := nodeAnswer_inSpace (encNode_start_inSpace (fst encNat encNat))
  have hs := budget_comp_linear encCandidate_source_matches_inSpace hctx.fst'
  have hedge := budget_ite hs (budget_comp_linear hresponse (budget_prod hindex ha))
    (budget_const none)
  have hc := budget_comp_linear encCandidate_exact_payload?_inSpace (fst encCandidate encReply)
  have he := encNode_exact_inSpace (fst encNat encNat) (snd encNat encNat)
  have he' := he.weaken ((BigOLe.refl _).add (BigOLe.refl _))
  have hd := budget_comp_linear (optionElim none (budget_optionSome he')) hc
  have hg := budget_comp_linear (nodeCases_inSpace (budget_const none) hedge hd)
    (budget_prod (snd encNode ec) (fst encNode ec))
  exact hg.of_enc_eq fun (node, i, r) => by cases node <;> cases i <;> rfl

private theorem exactGotUp_inSpace :
    ComputableInSpace (fun (node, r) => (control 0 0).gotUp node r)
      (encPair encNode encReply) encNodeResult fun x => (encPair encNode encReply x).length := by
  have he := encNode_exact_inSpace (fst encNat encNat) (snd encNat encNat)
  have he' := he.weaken ((BigOLe.refl _).add (BigOLe.refl _))
  have hs := budget_comp_linear (nodeAnswer_inSpace he')
    (budget_prod (snd encReply encNat) (fst encReply encNat))
  have hg := budget_comp_linear (nodeCases_inSpace hs (budget_const (some Node.done))
      (budget_const none)) (budget_prod (snd encNode encReply) (fst encNode encReply))
  exact hg.of_enc_eq fun (node, r) => by cases node <;> rfl

/-- The dimensions of the exact tour's indexed control. -/
structure ControlParams where
  /-- The maximum number of starts for the tour to accept. -/
  bound : ℕ
  /-- The number of descriptor indices. -/
  count : ℕ
  /-- The number of incoming ports. -/
  ports : ℕ

/-- Frame the binary start bound and descriptor count before the binary incoming-port count. -/
enc_structure encControlParams : ControlParams where
  bound : encNat, count : encNat, ports : encNat

/-- A step uses indexed candidate enumeration with the geometry in the call. -/
def act (params : ControlParams) (f : Tour.Frame Node Candidate) (o : Option Answer) :
    (Tour.Frame Node Candidate × Request) ⊕ Answer :=
  (control params.count params.ports).actWithCandidates
    (firstCandidate params.count params.ports) (nextCandidate params.count params.ports)
    params.bound f o

private theorem firstCandidate_view_inSpace {Par : Type} {encP : Par ↪ List Bool}
    {ctl : Par → ControlParams}
    (hctl : ComputableInSpace ctl encP encControlParams fun x => (encP x).length) :
    ComputableInSpace (fun (p, b, node) => firstCandidate (ctl p).count (ctl p).ports b node)
      (Tour.encFirstInput encP encNode) (Tour.encSub encCandidate)
      fun x => (Tour.encFirstInput encP encNode x).length := by
  have hp := budget_comp_linear hctl (fst encP (encPair encBool encNode))
  have hf := snd encP (encPair encBool encNode)
  exact budget_comp_linear firstCandidate_inSpace (budget_prod
    (budget_prod (encControlParams_count_budget hp)
      (budget_prod (encControlParams_ports_budget hp) hf.fst')) hf.snd')

private theorem nextCandidate_view_inSpace {Par : Type} {encP : Par ↪ List Bool}
    {ctl : Par → ControlParams}
    (hctl : ComputableInSpace ctl encP encControlParams fun x => (encP x).length) :
    ComputableInSpace (fun (p, b, node, i) => nextCandidate (ctl p).count (ctl p).ports b node i)
      (Tour.encNextInput encP encNode encCandidate) (Tour.encSub encCandidate)
      fun x => (Tour.encNextInput encP encNode encCandidate x).length := by
  let ec := encPair encBool (encPair encNode encCandidate)
  have hp := budget_comp_linear hctl (fst encP ec)
  have hv := snd encP ec
  have hargs := budget_prod (encControlParams_count_budget hp)
    (budget_prod (encControlParams_ports_budget hp) hv.fst')
  exact budget_comp_linear nextCandidate_inSpace
    (budget_prod (budget_prod hargs hv.snd'.snd') hv.snd'.fst')

/-- The count bound, descriptor count and port count are read from the stored parameters.
Certifying the tour control only uses the request and answer rules of the graph. -/
theorem actIndexed_inSpace :
    ComputableInSpace (fun (ctl, f, o) => act ctl f o)
      (Tour.encViewInput encControlParams encFrame encAnswer)
      (Tour.encViewOutput encFrame encRequest encAnswer)
      fun x => (Tour.encViewInput encControlParams encFrame encAnswer x).length := by
  have hid := budget_id (enc := encControlParams) (.refl _)
  have hfirst := firstCandidate_view_inSpace hid
  have hnext := nextCandidate_view_inSpace hid
  have hm := encNode_start_matches_inSpace.of_enc_eq
    (g := (control 0 0).mark) fun node => by cases node <;> rfl
  have hd := encNode_done_matches_inSpace.of_enc_eq
    (g := (control 0 0).final) fun node => by cases node <;> rfl
  exact Tour.actWithCandidates_inSpace (control 0 0) ControlParams.bound
    (fun ctl => firstCandidate ctl.count ctl.ports)
    (fun ctl => nextCandidate ctl.count ctl.ports) (fun _ => (control 0 0).idx)
    (encControlParams_bound_budget (budget_id (.refl _))) hfirst hnext hm hd (budget_id (.refl _))
    (budget_comp_linear exactIdx_inSpace (snd encControlParams encNode)) exactAsk_inSpace
    exactGot_inSpace exactAskUp_inSpace
    exactGotUp_inSpace

end Native

private theorem firstCandidate_eq (count ports : ℕ) (b : Bool) (node : Node) :
    firstCandidate count ports b node =
      Tour.go ((control count ports).order b node) := by
  cases node with
  | start i => cases b <;> rfl
  | exact i r => cases b <;> rfl
  | done =>
    cases b
    · exact (Tour.go_reverse_map_range (candidateAt ports) (count * ports)).symm
    · exact (Tour.go_map_range (candidateAt ports) (count * ports)).symm

private theorem nextCandidate_eq (count ports : ℕ) (b : Bool) (node : Node) (i : Candidate) :
    nextCandidate count ports b node i =
      Tour.go (Tour.after i ((control count ports).order b node)) := by
  cases node with
  | start index => cases b <;> rfl
  | exact index incoming =>
    cases b <;> cases i <;> simp [nextCandidate, control, Tour.Control.order, Tour.after, Tour.go]
  | done =>
    cases i with
    | source =>
      have hn : Candidate.source ∉ exactCandidates count ports := by
        simp [exactCandidates, candidateAt]
      have h : Candidate.source ∉ (control count ports).order b .done := by
        simpa [Tour.Control.mem_order, control] using hn
      rw [Tour.after_of_not_mem h]
      rfl
    | exact index incoming =>
      by_cases h : index < count ∧ incoming < ports
      · let cursor := ports * index + incoming
        have hwidth : cursor < count * ports := by
          have hmul := Nat.mul_le_mul_right ports h.1
          rw [Nat.succ_mul] at hmul
          change ports * index + incoming < count * ports
          rw [Nat.mul_comm ports index]
          have := h.2
          omega
        have he := candidateAt_index index h.2
        have hstep := Tour.go_after_map_range (candidateAt ports)
          (fun _ _ _ _ he => candidateAt_injective ports he) hwidth b
        change candidateAt ports cursor = .exact index incoming at he
        rw [he] at hstep
        simpa [nextCandidate, nextAt, Tour.Control.order, control, exactCandidates, h, cursor]
          using hstep.symm
      · have hn : Candidate.exact index incoming ∉ exactCandidates count ports :=
          fun hm => h (mem_exactCandidates.mp hm)
        have hnot : Candidate.exact index incoming ∉
            (control count ports).order b .done := by
          simpa [Tour.Control.mem_order, control] using hn
        rw [Tour.after_of_not_mem hnot]
        simp [nextCandidate, nextAt, h, Tour.go]


open Cslib.StreamArithmetic in
/-- Composing a paired traversal with score assembly uses the same indexed geometry as the
original traversal. The score precision and candidate count are supplied as view parameters. -/
theorem scoredView_inSpace {Par S : Type} {encP : Par ↪ List Bool}
    {ctl : Par → ControlParams} {place : Par → ℕ}
    (forward : Par → ℕ → S → Option ℕ × S)
    (backward : Par → ℕ → ℕ → S → Option ℕ × S) (read : Par → Node → S → ℕ → Dig)
    (hctl : ComputableInSpace ctl encP encControlParams fun x => (encP x).length)
    (hscore : ComputableInSpace
      (fun p => ScoreWordTour.ControlParams.ofPlace (place p) (ctl p).bound)
      encP ScoreWordTour.encControlParams fun x => (encP x).length) :
    let ef := ScoreTerminalTour.encFrame encNode encCandidate
    let eq := ScoreTerminalTour.encRequest Node Candidate encNode encCandidate
    let eb := ScoreTerminalTour.encAnswer encNode
    ComputableInSpace (fun (p, f, o) =>
      let motion := moveTour (ctl p).count (ctl p).ports (forward p) (backward p)
      (ScoreTerminalTour.tour motion (place p) (read p)).act (ctl p).bound f o)
      (Tour.encViewInput encP ef eb) (Tour.encViewOutput ef eq eb)
      fun x => (Tour.encViewInput encP ef eb x).length := by
  let motion p := moveTour (ctl p).count (ctl p).ports (forward p) (backward p)
  have hm := encNode_start_matches_inSpace.of_enc_eq
    (g := (control 0 0).mark) fun node => by cases node <;> rfl
  have hf := encNode_done_matches_inSpace.of_enc_eq
    (g := (control 0 0).final) fun node => by cases node <;> rfl
  exact ScoreTerminalTour.view_inSpace motion read place (fun p => (ctl p).bound)
    (control 0 0) hscore hm hf exactIdx_inSpace (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (firstCandidate_view_inSpace hctl) (nextCandidate_view_inSpace hctl)
    (fun p b k => firstCandidate_eq (ctl p).count (ctl p).ports b k)
    (fun p b k i => nextCandidate_eq (ctl p).count (ctl p).ports b k i)

private theorem act_eq_control (p : ControlParams) (f : Tour.Frame Node Candidate)
    (o : Option Answer) :
    act p f o = (control p.count p.ports).act p.bound f o := by
  have hfirst := funext fun b => funext (firstCandidate_eq p.count p.ports b)
  have hnext := funext fun b => funext fun k => funext (nextCandidate_eq p.count p.ports b k)
  rw [act, Tour.Control.act, hfirst, hnext]

/-- The indexed step agrees with the graph traversal in both directions. -/
theorem act_eq_exactTour (K : ℕ) (f : Tour.Frame Node Candidate) (o : Option Answer) :
    act ⟨K, descCount m p.walk N d, F.dIn⟩ f o =
      (exactTour F a p τ N M d P σ).toControl.act K f o :=
  act_eq_control _ _ _

/-- A reconstructed exact-tour call supplies its geometry and direction. -/
structure TourCall where
  /-- The start bound, descriptor count and incoming port count. -/
  geometry : ControlParams
  /-- A numbered descriptor for a forward call, or a start ordinal for a backward call. -/
  direction : ℕ ⊕ ℕ

/-- Frame the geometry before a direction tag and the binary descriptor or start ordinal. -/
enc_structure encTourCall : TourCall where
  geometry : encControlParams, direction : (encSum encNat encNat)

/-- Start at a descriptor going forward or at the common end going backward. -/
@[expose] def initialFrame (p : TourCall) : Tour.Frame Node Candidate :=
  match p.direction with
  | .inl i => ⟨.out, p.geometry.bound + 1, 0, .start i, .exit⟩
  | .inr tok => ⟨.chk true, p.geometry.bound + 1, tok, .done, .enter⟩

/-- The initial frame is assembled from the encoded bound and direction. -/
theorem initialFrame_inSpace :
    ComputableInSpace initialFrame encTourCall encFrame fun x => (encTourCall x).length := by
  have hK := budget_natSucc (fst encNat encNat)
  have hnum := snd encNat encNat
  have hforward := Tour.encFrame_mk_budget encNode encCandidate (budget_const .out) hK
    (budget_const 0) (encNode_start_inSpace hnum) (budget_const .exit)
  have hreverse := Tour.encFrame_mk_budget encNode encCandidate (budget_const (.chk true)) hK
    hnum (budget_const .done) (budget_const .enter)
  have hi := budget_id (enc := encTourCall) (.refl _)
  have h := budget_comp_linear (sumElimSnd hforward hreverse) (budget_prod
    (encControlParams_bound_budget (encTourCall_geometry_budget hi))
    (encTourCall_direction_budget hi))
  exact h.of_enc_eq fun ⟨_, tag⟩ => by cases tag <;> rfl

/-- The procedure step uses the geometry reconstructed for this call. -/
theorem view_inSpace :
    ComputableInSpace (fun (p, f, o) =>
        (control p.geometry.count p.geometry.ports).act p.geometry.bound f o)
      (Tour.encViewInput encTourCall encFrame encAnswer)
      (Tour.encViewOutput encFrame encRequest encAnswer)
      fun x => (Tour.encViewInput encTourCall encFrame encAnswer x).length := by
  let er := encPair encFrame (encOption encAnswer)
  exact (budget_comp_linear actIndexed_inSpace (budget_prod
    (encTourCall_geometry_budget (fst encTourCall er)) (snd encTourCall er))).of_enc_eq
      fun (p, f, o) => congrArg (Tour.encViewOutput encFrame encRequest encAnswer)
        (act_eq_control p.geometry f o).symm

/-- Run either direction of the exact descriptor tour using the call's geometry.
The shared cursor is held by the interpreter's leaves. -/
@[expose] def rawProc : RawProc encTourCall encRequest encAnswer encAnswer :=
  Tour.Control.rawProc (fun p => control p.geometry.count p.geometry.ports)
    (fun p => Legal p.geometry.count p.geometry.ports) (fun p => p.geometry.bound)
    initialFrame initialFrame_inSpace view_inSpace

private theorem unvisit_eq_some_iff {i q y port x : ℕ} :
    unvisit F a p τ N M d P σ i q y = (some port, x) ↔
      visit F a p τ N M d P σ i x = (some q, y) ∧ port = (Desc.ofNat m N d i).left % N :=
  (Desc.ofNat m N d i).exactUnvisit_eq_some_iff F a p τ N M d P σ

private theorem visit_eq_some_bounds {i x q y : ℕ}
    (h : visit F a p τ N M d P σ i x = (some q, y)) :
    x < F.dim a ∧ y < F.dim a ∧ q < F.dIn := by
  have he := (Desc.ofNat m N d i).exactVisit_outPort F a p τ N M d P σ x h
  obtain ⟨hx, -, hy, hq⟩ := F.bounds_of_outPortNat_eq_some a he
  exact ⟨hx, hy, hq⟩

section RetainedMove

variable {S : Type} (lookup : ℕ → S → Option ℕ)
    (forward : ℕ → S → Option ℕ × S) (backward : ℕ → ℕ → S → Option ℕ × S)
    (width : ℕ)

/-- Move from a retained ordinal using its representative descriptor. The returned token
stores that descriptor number as the quotient and its raw incoming port as the remainder. -/
def retainedForward (i : ℕ) (x : S) : Option ℕ × S :=
  match lookup i x with
  | none => (none, x)
  | some d =>
    let r := forward d x
    (r.1.map (fun q => d * width + q), r.2)

/-- Reverse the representative encoded by the incoming token and return the retained ordinal
after checking it at the recovered source. A mismatch replays the raw move to restore the target. -/
def retainedBackward (i token : ℕ) (y : S) : Option ℕ × S :=
  let d := token / width
  let r := backward d (token % width) y
  match r.1 with
  | none => r
  | some _ =>
    if lookup i r.2 = some d then (some i, r.2) else (none, (forward d r.2).2)

private theorem retainedForward_eq_some {i token : ℕ} {x y : S} :
    retainedForward lookup forward width i x = (some token, y) ↔
      ∃ d q, lookup i x = some d ∧ forward d x = (some q, y) ∧ token = d * width + q := by
  cases h : lookup i x with
  | none => simp [retainedForward, h]
  | some d =>
    simp only [retainedForward, h, Prod.mk.injEq, Option.map_eq_some_iff, Option.some.injEq]
    constructor
    · rintro ⟨⟨q, hq, ht⟩, hy⟩
      exact ⟨d, q, rfl, Prod.ext hq hy, ht.symm⟩
    · rintro ⟨_, q, rfl, hq, rfl⟩
      exact ⟨⟨q, congrArg Prod.fst hq, rfl⟩, congrArg Prod.snd hq⟩

/-- The packed reverse token fits the product of the descriptor count and raw port width. -/
theorem retainedMove_bounds {count : ℕ} {Q : S → Prop}
    (hlookup : ∀ {i x d}, lookup i x = some d → d < count)
    (hforward : ∀ {d x q y}, forward d x = (some q, y) → Q x ∧ Q y ∧ q < width)
    {i token : ℕ} {x y : S}
    (h : retainedForward lookup forward width i x = (some token, y)) :
    Q x ∧ Q y ∧ token < count * width := by
  obtain ⟨d, q, hd, hf, rfl⟩ := (retainedForward_eq_some lookup forward width).mp h
  obtain ⟨hx, hy, hq⟩ := hforward hf
  have hdw := Nat.mul_le_mul_right width (Nat.succ_le_of_lt (hlookup hd))
  rw [Nat.succ_mul] at hdw
  exact ⟨hx, hy, by omega⟩

/-- A representative round trip uses exactly the packed token of the forward move.
A raw predecessor that names a different representative cannot produce a reverse edge. -/
theorem retainedMove_inverse (hwidth : 0 < width)
    (hport : ∀ {d q x y}, forward d x = (some q, y) → q < width)
    (hinv : ∀ {d q x y}, (∃ port, backward d q y = (some port, x)) ↔
      forward d x = (some q, y))
    {i token : ℕ} {x y : S} :
    (∃ port, retainedBackward lookup forward backward width i token y = (some port, x)) ↔
      retainedForward lookup forward width i x = (some token, y) := by
  let d := token / width
  let q := token % width
  rw [retainedForward_eq_some]
  constructor
  · rintro ⟨port, h⟩
    change (match (backward d q y).1 with
      | none => backward d q y
      | some _ => if lookup i (backward d q y).2 = some d then (some i, (backward d q y).2)
        else (none, (forward d (backward d q y).2).2)) = (some port, x) at h
    rcases hb : backward d q y with ⟨_ | src, z⟩
    · simp [hb] at h
    · by_cases hr : lookup i z = some d
      · have he := (Prod.mk.inj
          (show (some i, z) = (some port, x) by simpa [hb, hr] using h)).2
        subst z
        exact ⟨d, q, hr, hinv.mp ⟨src, hb⟩, (Nat.div_add_mod token width).symm.trans
          (by simp [d, q, Nat.mul_comm])⟩
      · simp [hb, hr] at h
  · rintro ⟨d', q', hd, hf, rfl⟩
    have hq := hport hf
    have hdiv : (d' * width + q') / width = d' := by
      rw [Nat.mul_comm d' width, Nat.mul_add_div hwidth, Nat.div_eq_of_lt hq, Nat.add_zero]
    have hmod : (d' * width + q') % width = q' := by
      rw [Nat.mul_comm d' width, Nat.mul_add_mod, Nat.mod_eq_of_lt hq]
    obtain ⟨src, hb⟩ := hinv.mpr hf
    exact ⟨i, by simp [retainedBackward, hdiv, hmod, hb, hd]⟩

/-- Rejected representative moves preserve their shared state in either direction. On a
reverse rejection after a raw move, restoration follows from replaying that raw edge. -/
theorem retainedMove_restore
    (hforward : ∀ d x, (forward d x).1 = none → (forward d x).2 = x)
    (hbackward : ∀ d q y, (backward d q y).1 = none → (backward d q y).2 = y)
    (hinv : ∀ {d q x y}, (∃ port, backward d q y = (some port, x)) ↔
      forward d x = (some q, y)) :
    (∀ i x, (retainedForward lookup forward width i x).1 = none →
      (retainedForward lookup forward width i x).2 = x) ∧
    (∀ i token y, (retainedBackward lookup forward backward width i token y).1 = none →
      (retainedBackward lookup forward backward width i token y).2 = y) := by
  constructor
  · intro i x h
    cases hr : lookup i x with
    | none => simp [retainedForward, hr]
    | some d =>
      simp only [retainedForward, hr, Option.map_eq_none_iff] at h
      simpa only [retainedForward, hr] using hforward d x h
  · intro i token y h
    let d := token / width
    let q := token % width
    rcases hr : backward d q y with ⟨_ | port, x⟩
    · have he := hbackward d q y (congrArg Prod.fst hr)
      simpa [retainedBackward, d, q, hr] using he
    · by_cases hl : lookup i x = some d
      · dsimp only [d, q] at hr hl
        simp [retainedBackward, hr, hl] at h
      · have he := hinv.mp ⟨port, hr⟩
        dsimp only [d, q] at hr hl he
        simp [retainedBackward, hr, hl, he]

end RetainedMove

/-- Parameters of a retained backward move. The token packs the descriptor and incoming port. -/
structure RetainedBackCall where
  /-- The retained ordinal to check at the recovered source. -/
  ordinal : ℕ
  /-- The packed reverse token. -/
  token : ℕ
  /-- The raw incoming-port width. -/
  width : ℕ

/-- Frame the binary ordinal and token before the binary incoming-port width. -/
enc_structure encRetainedBackCall : RetainedBackCall where
  ordinal : encNat, token : encNat, width : encNat

/-- Either look up the ordinal at the current source, or run a raw descriptor move. -/
noncomputable abbrev encRetainedMoveRequest := encSum encNat encRequest

/-- Local stages of the retained reverse move. -/
inductive BackFrame where
  /-- Decode the packed incoming port. -/
  | start
  /-- Read the outcome of the raw reverse move. -/
  | reversed
  /-- Check the representative at the recovered source. -/
  | checking
  /-- Return failure after the replay restores the target. -/
  | replayed

/-- Encode the four reverse-move stages by tags. -/
enc_inductive encBackFrame : BackFrame where
  | start
  | reversed
  | checking
  | replayed

private abbrev encPortAnswer := encOption encNat
private abbrev encBackViewIn := encProcViewInput encRetainedBackCall encBackFrame encPortAnswer
private noncomputable abbrev encBackViewOut :=
  encProcViewOutput encBackFrame encRetainedMoveRequest encPortAnswer

private def retainedBackView :
    RetainedBackCall × (BackFrame × Option (Option ℕ)) →
      (BackFrame × (ℕ ⊕ Request)) ⊕ Option ℕ
  | (p, .start, _) =>
    .inl (.reversed, .inr (.exactUnvisit (p.token / p.width) (p.token % p.width)))
  | (p, .reversed, some (some _)) => .inl (.checking, .inl p.ordinal)
  | (p, .checking, answer) =>
    if answer = some (some (p.token / p.width)) then .inr (some p.ordinal)
    else .inl (.replayed, .inr (.exactVisit (p.token / p.width)))
  | _ => .inr none

private theorem retainedBackView_inSpace :
    ComputableInSpace retainedBackView encBackViewIn encBackViewOut
      fun x => (encBackViewIn x).length := by
  let ec := encPair encRetainedBackCall (encOption encPortAnswer)
  let en := encPair ec encNat
  let eu := encPair ec encUnit
  let ez := encBackFrame
  let eq := encRetainedMoveRequest
  let result := encPortAnswer
  have hc := fst ec encUnit
  have hp := hc.fst'
  have ht := encRetainedBackCall_token_budget hp
  have hw := encRetainedBackCall_width_budget hp
  have ha := encRequest_exactUnvisit_inSpace (budget_natDiv ht hw) (budget_natMod ht hw)
  have he := ha.weaken ((BigOLe.refl _).add (BigOLe.refl _))
  have hs := budget_sumInl (encC := result) (budget_prod (budget_const (encB := ez) .reversed)
    (budget_sumInr (encB := encNat) he))
  have hrev : ComputableInSpace
      (fun ((p, _), _) => Sum.inl (BackFrame.checking, Sum.inl p.ordinal))
      en encBackViewOut fun x => (en x).length := by
    have hc' := fst ec encNat
    exact budget_sumInl (budget_prod (budget_const (encB := ez) .checking)
      (budget_sumInl (encC := encRequest) (encRetainedBackCall_ordinal_budget hc'.fst')))
  have hsome := optionElimSnd (budget_const (encB := encBackViewOut) (Sum.inr none)) hrev
  have hsome := budget_comp_linear hsome (budget_prod (fst ec encPortAnswer)
    (snd ec encPortAnswer))
  have hr := budget_comp_linear (optionElimSnd
    (budget_const (encB := encBackViewOut) (Sum.inr none)) hsome)
    (budget_prod hc hc.snd')
  have hd := budget_natDiv ht hw
  have hg := budget_decideEq hc.snd' (budget_optionSome (budget_optionSome hd))
  have hon := budget_sumInr (encB := encPair ez eq)
    (budget_optionSome (encRetainedBackCall_ordinal_budget hp))
  have hoff := budget_sumInl (encC := result) (budget_prod (budget_const (encB := ez) .replayed)
    (budget_sumInr (encB := encNat) (encRequest_exactVisit_inSpace hd)))
  have hcheck := budget_ite hg hon hoff
  let ev := encPair ec ez
  have hview := encBackFrame_elim_inSpace hs hr hcheck
    (budget_const (encIn := eu) (encB := encBackViewOut) (Bs := fun _ => 0) (Sum.inr none))
  have hlinear : ComputableInSpace _ ev encBackViewOut (fun x => (ev x).length) :=
    hview.weaken ⟨5, by
      rintro ⟨x, k⟩
      cases k <;> simp only [ev, ez, encBackFrame_elim, encBackFrame_toSum, encUnit,
        Cslib.Encoding.encSubsingleton_apply, encBackFrame_apply, Sum.elim_inl, Sum.elim_inr,
        encSum_inl, encSum_inr, length_encPair, List.length_cons, List.length_nil] <;> omega⟩
  let ep := encPair ez (encOption encPortAnswer)
  have hx := snd encRetainedBackCall ep
  have h := budget_comp_linear hlinear (budget_prod
    (budget_prod (fst encRetainedBackCall ep) hx.snd') hx.fst')
  refine h.of_enc_eq ?_
  rintro ⟨p, k, o⟩
  cases k with
  | reversed => rcases o with _ | (_ | j) <;> rfl
  | checking =>
    by_cases h : o = some (some (p.token / p.width))
    · subst o
      simp [retainedBackView, encBackFrame_elim, encBackFrame_toSum]
    · simp [retainedBackView, encBackFrame_elim, encBackFrame_toSum, h]
  | start | replayed => rfl

/-- Reverse a retained token with a source-side representative check and a replay on rejection. -/
noncomputable def retainedBackProc :
    RawProc encRetainedBackCall encRetainedMoveRequest (encOption encNat) (encOption encNat) where
  Z := BackFrame
  enc := encBackFrame
  start _ := .start
  view := retainedBackView
  Saves p z q := ∃ x, retainedBackView (p, x) = .inl (z, q)
  start_space := budget_const _
  view_space := retainedBackView_inSpace

/-- A waiting reverse move saves only a stage tag. Its child request carries the retained
ordinal, or the descriptor and port decoded from the token. -/
theorem retainedBackProc_saves {p : RetainedBackCall} {z : retainedBackProc.Z}
    {q : ℕ ⊕ Request} (h : retainedBackProc.Saves p z q) :
    (q = .inl p.ordinal ∨ q = .inr (.exactVisit (p.token / p.width)) ∨
      q = .inr (.exactUnvisit (p.token / p.width) (p.token % p.width))) ∧
      (retainedBackProc.enc z).length + (encRetainedMoveRequest q).length + 1 ≤
        3 * (encNat p.token).length + (encNat p.ordinal).length + 8 := by
  have hcase : q = .inl p.ordinal ∨ q = .inr (.exactVisit (p.token / p.width)) ∨
      q = .inr (.exactUnvisit (p.token / p.width) (p.token % p.width)) := by
    rcases h with ⟨⟨stage, answer⟩, hview⟩
    cases stage with
    | start => exact .inr (.inr (Prod.mk.inj (Sum.inl.inj hview)).2.symm)
    | reversed =>
      rcases answer with _ | (_ | j)
      · cases hview
      · cases hview
      · exact .inl (Prod.mk.inj (Sum.inl.inj hview)).2.symm
    | checking =>
      by_cases hr : answer = some (some (p.token / p.width))
      · simp [retainedBackView, hr] at hview
      · simp only [retainedBackView, hr, ↓reduceIte, Sum.inl.injEq] at hview
        exact .inr (.inl (Prod.mk.inj hview).2.symm)
    | replayed => cases hview
  refine ⟨hcase, ?_⟩
  have hframe : (retainedBackProc.enc z).length ≤ 3 := by
    change (encBackFrame z).length ≤ 3
    cases z <;> decide
  have hdiv := length_encNat_mono (Nat.div_le_self p.token p.width)
  have hmod := length_encNat_mono (Nat.mod_le p.token p.width)
  rcases hcase with rfl | rfl | rfl
  all_goals
    simp only [encRetainedMoveRequest, encSum_inl, encSum_inr, encRequest_apply,
      encRequest_toSum, length_encPair, List.length_cons]
    omega

/-- The scan is restoring. Raw descriptor moves supply and return the shared state. -/
def retainedMoveOracle {S : Type} (lookup : ℕ → S → Option ℕ)
    (forward : ℕ → S → Option ℕ × S) (backward : ℕ → ℕ → S → Option ℕ × S) :
    (ℕ ⊕ Request) → S → Option ℕ × S
  | .inl i, x => (lookup i x, x)
  | .inr (.exactVisit d), x => forward d x
  | .inr (.exactUnvisit d q), y => backward d q y
  | .inr .nop, x => (none, x)

/-- The reverse procedure implements retained movement, including the replay branch. -/
theorem retainedBackProc_runsTo {S : Type} (lookup : ℕ → S → Option ℕ)
    (forward : ℕ → S → Option ℕ × S) (backward : ℕ → ℕ → S → Option ℕ × S)
    (p : RetainedBackCall) (y : S) :
    retainedBackProc.RunsTo p (retainedMoveOracle lookup forward backward)
      (retainedBackProc.start p, none) y
      (retainedBackward lookup forward backward p.width p.ordinal p.token y) := by
  let d := p.token / p.width
  let q := p.token % p.width
  have hstart : retainedBackView (p, .start, none) =
      .inl (.reversed, .inr (.exactUnvisit d q)) := rfl
  refine .ask hstart ⟨_, hstart⟩ ?_
  change retainedBackProc.RunsTo p _ (.reversed, some (backward d q y).1)
    (backward d q y).2 _
  rcases hb : backward d q y with ⟨_ | port, x⟩
  · dsimp only [d, q] at hb
    simpa only [retainedBackward, hb] using
      (show retainedBackProc.RunsTo p (retainedMoveOracle lookup forward backward)
        (.reversed, some none) x (none, x) from .ret rfl)
  · have hcheck : retainedBackView (p, .reversed, some (some port)) =
        .inl (.checking, .inl p.ordinal) := rfl
    refine .ask hcheck ⟨_, hcheck⟩ ?_
    change retainedBackProc.RunsTo p _ (.checking, some (lookup p.ordinal x)) x _
    dsimp only [d, q] at hb
    by_cases h : lookup p.ordinal x = some (p.token / p.width)
    · simpa only [retainedBackward, hb, h, ↓reduceIte] using
        (show retainedBackProc.RunsTo p (retainedMoveOracle lookup forward backward)
          (.checking, some (some (p.token / p.width))) x (some p.ordinal, x)
          from .ret (by simp [retainedBackProc, retainedBackView]))
    · simp only [retainedBackward, hb, h, ↓reduceIte]
      have hreplay : retainedBackView (p, .checking, some (lookup p.ordinal x)) =
          .inl (.replayed, .inr (.exactVisit d)) := by simp [retainedBackView, h, d]
      exact .ask hreplay ⟨_, hreplay⟩ (.ret rfl)

/-- Parameters of a retained forward move. -/
structure RetainedForwardCall where
  /-- The retained ordinal to look up at the source. -/
  ordinal : ℕ
  /-- The producing group's exclusive candidate bound. -/
  count : ℕ
  /-- The width used to pack the raw incoming port. -/
  width : ℕ

/-- Frame the binary ordinal and candidate bound before the binary incoming-port width. -/
enc_structure encRetainedForwardCall : RetainedForwardCall where
  ordinal : encNat, count : encNat, width : encNat

private def boundedDescriptor : RetainedForwardCall × Option ℕ → Option ℕ
  | (p, some d) => if d < p.count then some d else none
  | (_, none) => none

private theorem boundedDescriptor_inSpace :
    ComputableInSpace boundedDescriptor (encPair encRetainedForwardCall encPortAnswer)
      encPortAnswer fun x => (encPair encRetainedForwardCall encPortAnswer x).length := by
  have hd := snd encRetainedForwardCall encNat
  have hc := encRetainedForwardCall_count_budget (fst encRetainedForwardCall encNat)
  refine (optionElimSnd (budget_const none)
    (budget_ite (budget_natLt hd hc) (budget_optionSome hd) (budget_const none))).of_enc_eq ?_
  rintro ⟨p, _ | d⟩
  · rfl
  · by_cases h : d < p.count <;> simp [boundedDescriptor, h]

private noncomputable def retainedLookupProc :
    Proc encRetainedForwardCall encRetainedMoveRequest encPortAnswer encPortAnswer :=
  Proc.ask (fun p => .inl p.ordinal) boundedDescriptor
    (budget_sumInl (encC := encRequest)
      (encRetainedForwardCall_ordinal_budget (budget_id (.refl _))))
    boundedDescriptor_inSpace

private abbrev encForwardStage := encPair encRetainedForwardCall encPortAnswer

private def packedAnswer : (RetainedForwardCall × Option ℕ) × Option ℕ → Option ℕ
  | ((p, d), ans) => ans.map fun q => d.getD 0 * p.width + q

private theorem packedAnswer_inSpace :
    ComputableInSpace packedAnswer (encPair encForwardStage encPortAnswer) encPortAnswer
      fun x => (encPair encForwardStage encPortAnswer x).length := by
  have hp := fst encForwardStage encNat
  have hw := encRetainedForwardCall_width_budget hp.fst'
  have hd := budget_optionGetD 0 hp.snd'
  have ha := budget_natAdd (budget_natMul hd hw) (snd encForwardStage encNat)
  refine (optionElimSnd (budget_const none) (budget_optionSome ha)).of_enc_eq ?_
  rintro ⟨⟨p, d⟩, _ | q⟩ <;> rfl

private noncomputable def retainedVisitProc :
    Proc encForwardStage encRetainedMoveRequest encPortAnswer encPortAnswer :=
  let hd := budget_optionGetD 0 (snd encRetainedForwardCall encPortAnswer)
  (Proc.ask (fun p => .inr (.exactVisit (p.2.getD 0))) packedAnswer
    (budget_sumInr (encB := encNat) (encRequest_exactVisit_inSpace hd)) packedAnswer_inSpace).guard
    none (budget_optionIsSome (snd encRetainedForwardCall encPortAnswer))

/-- Look up a retained ordinal and follow its representative. The next frame stores only the
descriptor number, which must be below the producing group's bound. The final answer packs
the descriptor and returned incoming port. -/
noncomputable def retainedForwardProc :
    Proc encRetainedForwardCall encRetainedMoveRequest (encOption encNat) (encOption encNat) :=
  retainedLookupProc.seq retainedVisitProc (.inr .nop)

/-- The saved descriptor fits the search bound even if the lookup supplies an arbitrary number.
The only other requests are the initial ordinal lookup and the sequencing no-op. -/
theorem retainedForwardProc_saves {p : RetainedForwardCall} {z : retainedForwardProc.Z}
    {q : ℕ ⊕ Request} (h : retainedForwardProc.Saves p z q) :
    (q = .inl p.ordinal ∨ q = .inr .nop ∨ ∃ d < p.count, q = .inr (.exactVisit d)) ∧
      (retainedForwardProc.enc z).length + (encRetainedMoveRequest q).length + 1 ≤
        3 * (encNat p.count).length + (encNat p.ordinal).length + 10 := by
  rcases Proc.saves_seq h with ⟨w, hw, hlen⟩ | ⟨r, hr, hw⟩
  · have hq : q = .inl p.ordinal := hw
    subst q
    have hwlen : (retainedLookupProc.enc w).length = 0 := rfl
    change (retainedForwardProc.enc z).length = _ at hlen
    refine ⟨.inl rfl, ?_⟩
    change (retainedForwardProc.enc z).length +
      (encRetainedMoveRequest (.inl p.ordinal)).length + 1 ≤ _
    have hq : (encRetainedMoveRequest (.inl p.ordinal)).length = (encNat p.ordinal).length + 1 :=
      rfl
    omega
  · have hin : ∀ {d}, r = some d → d < p.count := by
      intro d hd
      obtain ⟨a, ha⟩ := hr
      subst r
      cases a with
      | none => cases ha
      | some a =>
        by_cases hlt : a < p.count
        · have he : d = a := by simpa [boundedDescriptor, hlt] using ha
          exact he ▸ hlt
        · simp [boundedDescriptor, hlt] at ha
    have hrap : (encPortAnswer r).length ≤ (encNat p.count).length + 1 := by
      cases r with
      | none => simp [encPortAnswer]
      | some d => exact Nat.succ_le_succ (length_encNat_mono (hin rfl).le)
    rcases hw with ⟨rfl, hlen⟩ | ⟨w, hw, hlen⟩
    · change (retainedForwardProc.enc z).length = _ at hlen
      have hq : (encRetainedMoveRequest (.inr .nop)).length = 2 := rfl
      exact ⟨.inr (.inl rfl), by omega⟩
    · cases r with
      | none => exact False.elim hw
      | some d =>
        have hq : q = .inr (.exactVisit d) := hw
        subst q
        have hwlen : (retainedVisitProc.enc w).length = 0 := rfl
        change (retainedForwardProc.enc z).length = _ at hlen
        refine ⟨.inr (.inr ⟨d, hin rfl, rfl⟩), ?_⟩
        change (retainedForwardProc.enc z).length +
          (encRetainedMoveRequest (.inr (.exactVisit d))).length + 1 ≤ _
        have hq : (encRetainedMoveRequest (.inr (.exactVisit d))).length = (encNat d).length + 3 :=
          rfl
        have hd := length_encNat_mono (hin rfl).le
        omega

/-- The forward procedure returns the packed token of the representative move and its cursor. -/
theorem retainedForwardProc_runsTo {S : Type} (lookup : ℕ → S → Option ℕ)
    (forward : ℕ → S → Option ℕ × S) (backward : ℕ → ℕ → S → Option ℕ × S)
    (p : RetainedForwardCall) (x : S) (hbound : ∀ d, lookup p.ordinal x = some d → d < p.count) :
    retainedForwardProc.raw.RunsTo p (retainedMoveOracle lookup forward backward)
      (retainedForwardProc.raw.start p, none) x
      (retainedForward lookup forward p.width p.ordinal x) := by
  have hr := Proc.runsTo_raw retainedForwardProc p (retainedMoveOracle lookup forward backward) x
  have hlookup : (retainedLookupProc.script p).run (retainedMoveOracle lookup forward backward) x =
      (lookup p.ordinal x, x) := by
    change (boundedDescriptor (p, lookup p.ordinal x), x) = _
    cases h : lookup p.ordinal x with
    | none => rfl
    | some d => simp [boundedDescriptor, hbound d h]
  have he : (retainedForwardProc.script p).run (retainedMoveOracle lookup forward backward) x =
      retainedForward lookup forward p.width p.ordinal x := by
    rw [retainedForwardProc, Proc.script_seq, Proc.run_seqScript _ _ hlookup rfl]
    cases h : lookup p.ordinal x <;>
      simp [retainedVisitProc, Proc.run_guard, Proc.run_ask, packedAnswer, retainedForward, h,
        retainedMoveOracle]
  rwa [he] at hr


section PairedMotion

variable {S : Type} {count ports : ℕ} {forward : ℕ → S → Option ℕ × S}
    {backward : ℕ → ℕ → S → Option ℕ × S}

private theorem moveTour_pre_eq_some
    (hinv : ∀ {i q y x}, (∃ port, backward i q y = (some port, x)) ↔
      forward i x = (some q, y))
    {x y : S} {i q : ℕ} {c : Candidate} {k : Node} :
    (moveTour count ports forward backward).pre (y, .exact i q) c = some (x, k) ↔
      c = .source ∧ k = .start i ∧ forward i x = (some q, y) := by
  cases c with
  | source =>
    simp [moveTour, control, moveResult_eq_some, hinv, eq_comm (a := Node.start i), and_comm]
  | exact _ _ => simp [moveTour, control]

/-- Paired leaves give a sound predecessor graph when a successful move stays within the
cursor and port bounds. The index at the terminal uses the returned port. -/
theorem moveTour_sound {Q : S → Prop}
    (hinv : ∀ {i q y x}, (∃ port, backward i q y = (some port, x)) ↔
      forward i x = (some q, y))
    (hbounds : ∀ {i x q y}, forward i x = (some q, y) → Q x ∧ Q y ∧ q < ports) :
    (moveTour count ports forward backward).Sound (Legal count ports) Q where
  step_eq := by
    rintro ⟨y, i | ⟨i, q⟩ | _⟩ ⟨x, k⟩ c _ _ hc he
    · simp [moveTour, control] at hc
    · obtain ⟨rfl, rfl, hv⟩ :=
        (moveTour_pre_eq_some (forward := forward) (backward := backward) hinv).mp he
      exact ⟨moveResult_eq_some.mpr ⟨q, hv, rfl⟩, rfl⟩
    · cases c with
      | source => simp [moveTour, control] at he
      | exact i q =>
        simp only [moveTour, control, Option.some.injEq] at he
        cases he
        exact ⟨rfl, rfl⟩
  pre_eq := by
    rintro ⟨y, k⟩ ⟨x, i | ⟨i, q⟩ | _⟩ hl _ he
    · obtain ⟨q, hv, rfl⟩ := moveResult_eq_some.mp he
      exact ⟨by simp [moveTour, control],
        (moveTour_pre_eq_some (forward := forward) (backward := backward) hinv).mpr ⟨rfl, rfl, hv⟩⟩
    · simp only [moveTour, control, Option.some.injEq] at he
      cases he
      exact ⟨mem_exactCandidates.mpr hl, rfl⟩
    · simp [moveTour, control] at he
  pre_legal := by
    rintro ⟨y, i | ⟨i, q⟩ | _⟩ ⟨x, k⟩ c hl hy hc he
    · simp [moveTour, control] at hc
    · obtain ⟨_, rfl, hv⟩ :=
        (moveTour_pre_eq_some (forward := forward) (backward := backward) hinv).mp he
      exact ⟨hl.1, (hbounds hv).1⟩
    · cases c with
      | source => simp [moveTour, control] at he
      | exact i q =>
        simp only [moveTour, control, Option.some.injEq] at he
        cases he
        exact ⟨mem_exactCandidates.mp hc, hy⟩
  step_legal := by
    rintro ⟨y, k⟩ ⟨x, i | ⟨i, q⟩ | _⟩ hl hx he
    · obtain ⟨q, hv, rfl⟩ := moveResult_eq_some.mp he
      obtain ⟨-, hy, hq⟩ := hbounds hv
      exact ⟨⟨hl, hq⟩, hy⟩
    · simp only [moveTour, control, Option.some.injEq] at he
      cases he
      exact ⟨trivial, hx⟩
    · simp [moveTour, control] at he
  nodup := by
    rintro (i | ⟨i, q⟩ | _) <;> simp only [moveTour, control]
    · exact List.nodup_nil
    · exact List.nodup_singleton _
    · rw [exactCandidates_eq_product]
      apply (List.nodup_range.product List.nodup_range).map
      rintro ⟨i, q⟩ ⟨j, r⟩ h
      cases h
      rfl
  mark_cands := by
    rintro (i | ⟨i, q⟩ | _) h <;> simp_all [moveTour, control]

end PairedMotion

/-- The exact graph uses the correct index for each predecessor and preserves legal nodes
and field representatives. -/
theorem exactTour_sound (hP : F.dim a ≤ P) :
    (exactTour F a p τ N M d P σ).Sound
      (Legal (descCount m p.walk N d) F.dIn) (· < P) :=
  moveTour_sound (fun {i q y x} => by
    have hinv (port : ℕ) :=
      unvisit_eq_some_iff F a p τ N M d P σ (i := i) (q := q) (y := y) (x := x) (port := port)
    exact ⟨fun ⟨j, h⟩ => ((hinv j).mp h).1, fun h => ⟨_, (hinv _).mpr ⟨h, rfl⟩⟩⟩)
    (fun h => by
      obtain ⟨hx, hy, hq⟩ := visit_eq_some_bounds F a p τ N M d P σ h
      exact ⟨hx.trans_le hP, hy.trans_le hP, hq⟩)

/-- If rejected leaves restore the cursor, the paired request interpreter realizes the graph. -/
theorem moveTour_oracle {S : Type} {count ports : ℕ} {Q : S → Prop}
    {forward : ℕ → S → Option ℕ × S} {backward : ℕ → ℕ → S → Option ℕ × S}
    (hforward : ∀ i x, (forward i x).1 = none → (forward i x).2 = x)
    (hbackward : ∀ i q y, (backward i q y).1 = none → (backward i q y).2 = y) :
    (moveTour count ports forward backward).Oracle (Legal count ports) Q
      (moveOracle forward backward) where
  nop _ := rfl
  ask := by
    intro k c y _ hc _
    rcases k with i | ⟨i, q⟩ | _
    · simp [moveTour, control] at hc
    · obtain rfl : c = .source := by simpa [moveTour, control] using hc
      refine ⟨nodeAnswer_move _ _, fun h => ?_⟩
      exact hbackward i q y (moveResult_eq_none.mp h)
    · cases c with
      | source => simp [moveTour, control, exactCandidates, candidateAt] at hc
      | exact i q => simp [moveTour, control, moveOracle]
  askUp := by
    intro k x _ _
    rcases k with i | ⟨i, q⟩ | _
    · refine ⟨nodeAnswer_move _ _, fun h => ?_⟩
      exact hforward i x (moveResult_eq_none.mp h)
    · simp [moveTour, control, moveOracle]
    · simp [moveTour, control, moveOracle]

/-- Interpreting the exact requests realizes the predecessor and step of the graph. -/
theorem exactTour_oracle :
    (exactTour F a p τ N M d P σ).Oracle
      (Legal (descCount m p.walk N d) F.dIn) (· < P) (exactOracle F a p τ N M d P σ) :=
  moveTour_oracle
    (fun i x h => congrArg Prod.snd
      ((Desc.ofNat m N d i).exactVisit_of_none F a p τ N M d P σ x h))
    (fun i q y h => congrArg Prod.snd
      ((Desc.ofNat m N d i).exactUnvisit_of_none F a p τ N M d P σ y q h))

/-- The paired traversal has predecessor height at most three even at artificial nodes. -/
theorem moveTour_below {S : Type} (count ports : ℕ) (forward : ℕ → S → Option ℕ × S)
    (backward : ℕ → ℕ → S → Option ℕ × S) (s : S × Node) :
    (moveTour count ports forward backward).Below 3 s := by
  let t := moveTour count ports forward backward
  have hexact (n : ℕ) (y : S) (i q : ℕ) : t.Below (n + 2) (y, .exact i q) := by
    refine Or.inr fun c _ (x, k) he => ?_
    cases c with
    | source =>
      obtain ⟨_, _, rfl⟩ := moveResult_eq_some.mp he
      exact Or.inl rfl
    | exact _ _ => cases he
  rcases s with ⟨x, i | ⟨i, q⟩ | _⟩
  · exact Or.inl rfl
  · exact hexact 1 x i q
  · refine Or.inr fun c _ y he => ?_
    cases c with
    | source => simp [moveTour, control] at he
    | exact i q =>
      simp only [moveTour, control, Option.some.injEq] at he
      cases he
      exact hexact 0 x i q


/-- The exact descriptor traversal has predecessor height at most three. -/
theorem exactTour_below (s : ℕ × Node) :
    (exactTour F a p τ N M d P σ).Below 3 s :=
  moveTour_below _ _ _ _ s


private theorem moveTour_start_ends {S : Type} (count ports : ℕ) (forward : ℕ → S → Option ℕ × S)
    (backward : ℕ → ℕ → S → Option ℕ × S) (x : S) (i : ℕ) :
    let t := moveTour count ports forward backward
    let r := forward i x
    let z := r.1.elim (x, Node.start i) (fun _ => (r.2, Node.done))
    t.Reach (x, .start i) z ∧ t.step z = none := by
  rcases he : forward i x with ⟨_ | q, y⟩
  · exact ⟨.refl, by simp [moveTour, he, moveResult]⟩
  · have hfirst : (moveTour count ports forward backward).step (x, .start i) =
        some (y, .exact i q) := by simp [moveTour, he, moveResult]
    exact ⟨.tail (.tail .refl hfirst) rfl, rfl⟩

/-- A start reaches the terminal at exactly the endpoint of its successful forward leaf. -/
theorem moveTour_reach_done_iff {S : Type} (count ports : ℕ) (forward : ℕ → S → Option ℕ × S)
    (backward : ℕ → ℕ → S → Option ℕ × S) (x : S) (i : ℕ) (y : S) :
    (moveTour count ports forward backward).Reach (x, .start i) (y, .done) ↔
      ∃ q, forward i x = (some q, y) := by
  have hs := moveTour_start_ends count ports forward backward x i
  constructor
  · intro h
    have hu := h.unique hs.1 rfl hs.2
    rcases he : forward i x with ⟨_ | q, z⟩
    · simp [he] at hu
    · simp only [he, Option.elim_some, Prod.mk.injEq, and_true] at hu
      exact ⟨q, by rw [hu]⟩
  · rintro ⟨q, hq⟩
    simpa only [hq, Option.elim_some] using hs.1


/-- The terminal's marks are exactly the legal starts whose forward leaf reaches its cursor. -/
theorem moveTour_mem_marks_done {S : Type} {count ports : ℕ} {x y : S} {k : Node} {direction : Bool}
    {Q : S → Prop} {forward : ℕ → S → Option ℕ × S}
    {backward : ℕ → ℕ → S → Option ℕ × S}
    (hs : (moveTour count ports forward backward).Sound (Legal count ports) Q) (hy : Q y) :
    (x, k) ∈ (moveTour count ports forward backward).marks direction 3 (y, .done) ↔
      Q x ∧ ∃ i < count, k = .start i ∧ ∃ q, forward i x = (some q, y) := by
  constructor
  · intro hm
    obtain ⟨hmark, hlegal, hx, hr⟩ := hs.mem_marks (y := (y, .done)) trivial hy hm
    cases k with
    | start i =>
      exact ⟨hx, i, hlegal, rfl, (moveTour_reach_done_iff count ports forward backward x i y).mp hr⟩
    | exact | done => cases hmark
  · rintro ⟨hx, i, hi, rfl, hq⟩
    exact hs.mem_marks_of_reach hi hx rfl
      ((moveTour_reach_done_iff count ports forward backward x i y).mpr hq)
      (moveTour_below count ports forward backward _)


-- Only the control data of this graph is used to construct the shared raw procedure.
private def graphForCall {S : Type} (t : Tour S Node Candidate Request Answer) (p : TourCall) :
    Tour S Node Candidate Request Answer :=
  { t with toControl := control p.geometry.count p.geometry.ports }

private theorem moveTour_runs_up {S : Type} {count ports K i : ℕ} {x : S} {Q : S → Prop}
    {forward : ℕ → S → Option ℕ × S} {backward : ℕ → ℕ → S → Option ℕ × S}
    (hs : (moveTour count ports forward backward).Sound (Legal count ports) Q)
    (ho : (moveTour count ports forward backward).Oracle (Legal count ports) Q
      (moveOracle forward backward)) {z : S × Node} {u v : List (S × Node)}
    (hz : Q z.1) (hznode : Legal count ports z.2)
    (hterminal : (moveTour count ports forward backward).step z = none)
    (hL : (moveTour count ports forward backward).marks true 3 z = u ++ (x, .start i) :: v) :
    let geom : ControlParams := ⟨K, count, ports⟩
    let call : TourCall := ⟨geom, .inl i⟩
    rawProc.RunsTo call (moveOracle forward backward)
      (rawProc.start call, none) x
      (if (u ++ (x, Node.start i) :: v).length ≤ K ∧
          (moveTour count ports forward backward).final z.2 = true then
        (some (.inl v.length), z.1) else (none, x)) := by
  let t := moveTour count ports forward backward
  let family := graphForCall t
  let geom : ControlParams := ⟨K, count, ports⟩
  let call : TourCall := ⟨geom, .inl i⟩
  have hold (f : Tour.Frame Node Candidate)
      (hf : (control geom.count geom.ports).Legal (Legal geom.count geom.ports) K f) :=
    frame_length_le hf
  have hr := Tour.Oracle.runsTo_up (tour := family)
    (P := fun p => Legal p.geometry.count p.geometry.ports) (K := fun p => p.geometry.bound)
    (p := call) (start := initialFrame) (hstart := initialFrame_inSpace) (hview := view_inSpace)
    ho hold hs
    hznode hz (moveTour_below count ports forward backward z) hterminal hL none
  change rawProc.RunsTo call (moveOracle forward backward) (initialFrame call, none) x
    (if (t.marks true 3 z).length ≤ K ∧ t.final z.2 = true then
      (some (.inl v.length), z.1) else (none, x)) at hr
  rwa [show t.marks true 3 z = _ from hL] at hr

private theorem rawProc_runs_up {K i x : ℕ} {z : ℕ × Node} {u v : List (ℕ × Node)}
    (hP : F.dim a ≤ P) (hz : z.1 < P) (hznode : Legal (descCount m p.walk N d) F.dIn z.2)
    (hterminal : (exactTour F a p τ N M d P σ).step z = none)
    (hL : (exactTour F a p τ N M d P σ).marks true 3 z = u ++ (x, .start i) :: v) :
    let geom : ControlParams := ⟨K, descCount m p.walk N d, F.dIn⟩
    let call : TourCall := ⟨geom, .inl i⟩
    rawProc.RunsTo call (exactOracle F a p τ N M d P σ)
      (rawProc.start call, none) x
      (if (u ++ (x, Node.start i) :: v).length ≤ K ∧
          (exactTour F a p τ N M d P σ).final z.2 = true then
        (some (.inl v.length), z.1) else (none, x)) :=
  moveTour_runs_up (exactTour_sound F a p τ N M d P σ hP)
    (exactTour_oracle F a p τ N M d P σ) hz hznode hterminal hL

/-- Above the start cap, the paired traversal rejects both directions and restores their
respective cursors. The test uses the full predecessor count before saturation. -/
theorem moveTour_runs_overflow {S : Type} {count ports K i tok : ℕ} {x y : S} {Q : S → Prop}
    {forward : ℕ → S → Option ℕ × S} {backward : ℕ → ℕ → S → Option ℕ × S}
    (hs : (moveTour count ports forward backward).Sound (Legal count ports) Q)
    (ho : (moveTour count ports forward backward).Oracle (Legal count ports) Q
      (moveOracle forward backward))
    (hy : Q y) (htok : tok ≤ K) {u v : List (S × Node)}
    (hL : (moveTour count ports forward backward).marks true 3 (y, .done) =
      u ++ (x, .start i) :: v)
    (hK : K < (u ++ (x, Node.start i) :: v).length) :
    let geometry : ControlParams := ⟨K, count, ports⟩
    let up : TourCall := ⟨geometry, .inl i⟩
    let down : TourCall := ⟨geometry, .inr tok⟩
    let oracle := moveOracle forward backward
    rawProc.RunsTo up oracle (rawProc.start up, none) x (none, x) ∧
      rawProc.RunsTo down oracle (rawProc.start down, none) y (none, y) := by
  let t := moveTour count ports forward backward
  let geometry : ControlParams := ⟨K, count, ports⟩
  let call : TourCall := ⟨geometry, .inr tok⟩
  have hold (f : Tour.Frame Node Candidate)
      (hf : (control count ports).Legal (Legal count ports) K f) :=
    frame_length_le hf
  have hz : t.step (y, .done) = none := rfl
  have hl : Legal count ports .done := trivial
  have hno : ¬ (u ++ (x, Node.start i) :: v).length ≤ K := Nat.not_le.mpr hK
  constructor
  · simpa only [hno, false_and, ↓reduceIte] using moveTour_runs_up (K := K) hs ho hy hl hz hL
  · exact Tour.Oracle.runsTo_down_none (tour := graphForCall t)
      (P := fun p => Legal p.geometry.count p.geometry.ports)
      (K := fun p => p.geometry.bound) (p := call) (start := initialFrame)
      (hstart := initialFrame_inSpace) (hview := view_inSpace)
      ho hold hs hl hy (moveTour_below count ports forward backward _) hz htok
      (.inl (hL ▸ hK)) none

/-- On any legal descriptor and cursor, the forward raw call has a run. It keeps the cursor
within the field modulus, and a successful answer carries an ordinal bounded by the start cap. -/
theorem rawProc_runs_forward (K : ℕ) {i x : ℕ} (hP : F.dim a ≤ P)
    (hi : i < descCount m p.walk N d) (hx : x < P) :
    let call : TourCall := ⟨⟨K, descCount m p.walk N d, F.dIn⟩, .inl i⟩
    ∃ r, rawProc.RunsTo call (exactOracle F a p τ N M d P σ) (rawProc.start call, none) x r ∧
      (r.1 = none ∧ r.2 = x ∨ ∃ j ≤ K, r.1 = some (.inl j)) ∧
        (encAnswer r.1).length ≤ 2 + (encNat K).length ∧ r.2 < P := by
  let t := exactTour F a p τ N M d P σ
  have hs := exactTour_sound F a p τ N M d P σ hP
  let r := visit F a p τ N M d P σ i x
  let z := r.1.elim (x, Node.start i) (fun _ => (r.2, Node.done))
  have ⟨hr, hstep⟩ : t.Reach (x, .start i) z ∧ t.step z = none :=
    moveTour_start_ends _ _ _ _ x i
  obtain ⟨hznode, hz⟩ := hs.reach_legal hr hi hx
  have hm : (x, Node.start i) ∈ t.marks true 3 z :=
    hs.mem_marks_of_reach hi hx rfl hr (exactTour_below F a p τ N M d P σ z)
  obtain ⟨u, v, hL⟩ := List.mem_iff_append.mp hm
  have hrun := rawProc_runs_up F a p τ N M d P σ (K := K) hP hz hznode hstep hL
  dsimp only at hrun ⊢
  split_ifs at hrun with h
  · have hlen : v.length ≤ K := by
      have hK := h.1
      simp only [List.length_append, List.length_cons] at hK
      omega
    refine ⟨_, hrun, Or.inr ⟨_, hlen, rfl⟩, ?_, hz⟩
    have := length_encNat_mono hlen
    simp only [encAnswer, encOption_some, encSum_inl, List.length_cons]
    omega
  · exact ⟨_, hrun, Or.inl ⟨rfl, rfl⟩, by simp [encAnswer], hx⟩

/-- A token within the cap is always handled. The backward call either returns a bounded start
and its cursor or rejects the token and keeps the original cursor. -/
theorem rawProc_runs_backward (K tok : ℕ) {y : ℕ} (hP : F.dim a ≤ P)
    (hy : y < P) (htok : tok ≤ K) :
    let count := descCount m p.walk N d
    let call : TourCall := ⟨⟨K, count, F.dIn⟩, .inr tok⟩
    ∃ r, rawProc.RunsTo call (exactOracle F a p τ N M d P σ) (rawProc.start call, none) y r ∧
      (r.1 = none ∧ r.2 = y ∨ ∃ i < count, r.1 = some (.inr (.start i)) ∧
        (r.2, .start i) ∈ (exactTour F a p τ N M d P σ).marks true 3 (y, .done)) ∧
        (encAnswer r.1).length ≤ 3 + (encNat count).length ∧ r.2 < P := by
  let t := exactTour F a p τ N M d P σ
  let legal (p : TourCall) := Legal p.geometry.count p.geometry.ports
  let family := graphForCall t
  let geom : ControlParams := ⟨K, descCount m p.walk N d, F.dIn⟩
  let call : TourCall := ⟨geom, .inr tok⟩
  have hold (f : Tour.Frame Node Candidate)
      (hf : (control geom.count geom.ports).Legal (Legal geom.count geom.ports) K f) :=
    frame_length_le hf
  have hs := exactTour_sound F a p τ N M d P σ hP
  have ho := exactTour_oracle F a p τ N M d P σ
  have hb := exactTour_below F a p τ N M d P σ (y, .done)
  have he : t.step (y, .done) = none := rfl
  have hg : Legal geom.count geom.ports .done := trivial
  let marks := t.marks true 3 (y, .done)
  by_cases hk : marks.length ≤ K ∧ tok < marks.length
  · let j := marks.length - (tok + 1)
    have hj : j < marks.length := by have := hk.2; dsimp only [j]; omega
    let x := marks[j]
    let u := marks.take j
    let v := marks.drop (j + 1)
    have hL : marks = u ++ x :: v := by
      change marks = marks.take j ++ marks[j] :: marks.drop (j + 1)
      rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
    have hv : v.length = tok := by
      change (marks.drop (j + 1)).length = tok
      rw [List.length_drop]
      have := hk.2
      dsimp only [j]
      omega
    have hxmem : x ∈ marks := List.getElem_mem hj
    obtain ⟨hmark, hnode, hx, -⟩ := hs.mem_marks hg hy hxmem
    have hstart : ∃ i, x.2 = .start i := by
      cases h : x.2 with
      | start i => exact ⟨i, rfl⟩
      | exact | done =>
        change (control geom.count geom.ports).mark x.2 = true at hmark
        simp [h, control] at hmark
    obtain ⟨i, hi⟩ := hstart
    have hindex : i < geom.count := by
      change Legal geom.count geom.ports x.2 at hnode
      simpa only [hi, Legal] using hnode
    have hrun := Tour.Oracle.runsTo_down (tour := family) (P := legal)
      (K := fun p => p.geometry.bound) (p := call) (start := initialFrame)
      (hstart := initialFrame_inSpace) (hview := view_inSpace)
      ho hold hs hg hy hb he hL hk.1 none
    change rawProc.RunsTo call (exactOracle F a p τ N M d P σ)
      (initialFrame ⟨geom, .inr v.length⟩, none) y (some (.inr x.2), x.1) at hrun
    dsimp only
    have hreached : (x.1, Node.start i) ∈ marks := by rw [← hi]; exact hxmem
    refine ⟨(some (.inr (.start i)), x.1), ?_, Or.inr ⟨i, hindex, rfl, hreached⟩, ?_, hx⟩
    · change rawProc.RunsTo call (exactOracle F a p τ N M d P σ)
        (initialFrame call, none) y (some (.inr (.start i)), x.1)
      rw [hv, hi] at hrun
      exact hrun
    · have hsize := length_encNat_mono hindex.le
      simp only [encAnswer, encOption_some, encSum_inr, encNode_apply, encNode_toSum, encSum_inl,
        List.length_cons]
      change (encNat i).length + 1 + 1 + 1 ≤ 3 + (encNat geom.count).length
      omega
  · have hfail : K < marks.length ∨ marks.length ≤ tok := by omega
    have hrun := Tour.Oracle.runsTo_down_none (tour := family) (P := legal)
      (K := fun p => p.geometry.bound) (p := call) (start := initialFrame)
      (hstart := initialFrame_inSpace) (hview := view_inSpace)
      ho hold hs hg hy hb he htok hfail none
    exact ⟨(none, y), hrun, Or.inl ⟨rfl, rfl⟩, by simp [encAnswer], hy⟩

/-- For an endpoint with at most `K` starts, the raw procedure moves to the endpoint and back.
The token is the number of starts after this descriptor in the tour order. -/
theorem moveTour_runs_pair {S : Type} {count ports K i : ℕ} {x y : S} {u v : List (S × Node)}
    {Q : S → Prop} {forward : ℕ → S → Option ℕ × S}
    {backward : ℕ → ℕ → S → Option ℕ × S}
    (hs : (moveTour count ports forward backward).Sound (Legal count ports) Q)
    (ho : (moveTour count ports forward backward).Oracle (Legal count ports) Q
      (moveOracle forward backward)) (hy : Q y)
    (hL : (moveTour count ports forward backward).marks true 3 (y, .done) = u ++ (x, .start i) :: v)
    (hK : (u ++ (x, Node.start i) :: v).length ≤ K) :
    let geometry : ControlParams := ⟨K, count, ports⟩
    let oracle := moveOracle forward backward
    let forward : TourCall := ⟨geometry, .inl i⟩
    let backward : TourCall := ⟨geometry, .inr v.length⟩
    rawProc.RunsTo forward oracle (rawProc.start forward, none) x (some (.inl v.length), y) ∧
      rawProc.RunsTo backward oracle (rawProc.start backward, none) y
        (some (.inr (.start i)), x) := by
  let t := moveTour count ports forward backward
  let legal (p : TourCall) := Legal p.geometry.count p.geometry.ports
  let family := graphForCall t
  let geom : ControlParams := ⟨K, count, ports⟩
  have hold (f : Tour.Frame Node Candidate)
      (hf : (control geom.count geom.ports).Legal (Legal geom.count geom.ports) K f) :=
    frame_length_le hf
  have hb := moveTour_below count ports forward backward (y, .done)
  have he : t.step (y, .done) = none := rfl
  have hg : Legal geom.count geom.ports .done := trivial
  have hc : (t.marks true 3 (y, .done)).length ≤ K := hL ▸ hK
  dsimp only
  constructor
  · have hr := moveTour_runs_up (K := K) hs ho hy hg he hL
    have hfinal : (moveTour count ports forward backward).final .done = true := rfl
    simpa only [hK, hfinal, and_self, ↓reduceIte] using hr
  · exact Tour.Oracle.runsTo_down (tour := family) (P := legal)
      (K := fun p => p.geometry.bound) (p := ⟨geom, .inr v.length⟩) (start := initialFrame)
      (hstart := initialFrame_inSpace) (hview := view_inSpace)
      ho hold hs hg hy hb he hL hc none
/-- The exact descriptor traversal returns the token that reverses a successful move. -/
theorem rawProc_runs_pair {K i x y : ℕ} {u v : List (ℕ × Node)}
    (hP : F.dim a ≤ P) (hy : y < P)
    (hL : (exactTour F a p τ N M d P σ).marks true 3 (y, .done) = u ++ (x, .start i) :: v)
    (hK : (u ++ (x, Node.start i) :: v).length ≤ K) :
    let geometry : ControlParams := ⟨K, descCount m p.walk N d, F.dIn⟩
    let oracle := exactOracle F a p τ N M d P σ
    let forward : TourCall := ⟨geometry, .inl i⟩
    let backward : TourCall := ⟨geometry, .inr v.length⟩
    rawProc.RunsTo forward oracle (rawProc.start forward, none) x (some (.inl v.length), y) ∧
      rawProc.RunsTo backward oracle (rawProc.start backward, none) y
        (some (.inr (.start i)), x) :=
  moveTour_runs_pair (exactTour_sound F a p τ N M d P σ hP)
    (exactTour_oracle F a p τ N M d P σ) hy hL hK

variable {HP : FourthRootHierarchyParams 16 1 16 32 8}
  {P : ℕ} [Fact P.Prime] {B : HierarchyBase HP} {E : ℕ → Estimates P HP} {N : ℕ} [NeZero N]
  (Q : PortSystem B E N) (τ : RowTask P HP) (M d : ℕ) (σ : Environment P 3)

/-- A numbered exact descriptor starts an edge at precisely its mathematical endpoint,
and the intermediate node retains the incoming port for that edge. -/
theorem exactTour_step_iff_pos (i : ℕ) (x y : ZMod P) (hP : F.dim a ≤ P)
    (hkind : (Desc.ofNat HP.m N d i).kind = .exact)
    (hb : ∀ x q, Q.base x q = F.basePort a P x q.val) :
    (Desc.ofNat HP.m N d i).pos Q p τ M d σ x = some y ↔
      ∃ q, (exactTour F a p (.ofTask τ) N M d P (ofEnv σ)).step (x.val, .start i) =
        some (y.val, .exact i q) := by
  rw [(Desc.ofNat HP.m N d i).exactVisit_eq_some_iff F a hkind p Q τ M d σ x y hP (hb _ _)]
  simp only [exactTour, moveTour, control, moveResult_eq_some, Node.exact.injEq, true_and]
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨q, q, hq, rfl⟩
  · rintro ⟨q, _, hq, rfl⟩
    exact ⟨_, hq⟩

/-- The terminal interpreter gives the mathematical endpoint of an exact descriptor. An absent
endpoint returns failure with the source cursor. -/
theorem exactTerminal_eq_pos (i : ℕ) (x : ZMod P) (hP : F.dim a ≤ P)
    (hkind : (Desc.ofNat HP.m N d i).kind = .exact)
    (hb : ∀ x q, Q.base x q = F.basePort a P x q.val) :
    exactTerminal F a p N ⟨.ofTask τ, p.roof, M, d, P, ofEnv σ⟩ i x.val =
      ((Desc.ofNat HP.m N d i).pos Q p τ M d σ x).elim (false, x.val)
        (fun y => (true, y.val)) := by
  let D := Desc.ofNat HP.m N d i
  have hs (y : ZMod P) := D.exactVisit_eq_some_iff F a hkind p Q τ M d σ x y hP (hb _ _)
  let r := D.exactVisit F a p (.ofTask τ) N M d P (ofEnv σ) x.val
  rw [exactTerminal_eq_endpoint]
  change (r.1.map fun _ => r.2).elim (false, x.val) _ =
    (D.pos Q p τ M d σ x).elim (false, x.val) _
  cases hy : D.pos Q p τ M d σ x with
  | some y =>
    obtain ⟨q, hq⟩ := (hs y).mp hy
    change r = (some q, y.val) at hq
    rw [hq]
    rfl
  | none =>
    rcases hr : r with ⟨_ | q, z⟩
    · rfl
    · obtain ⟨hz, -⟩ := D.exactVisit_bounds F a p (.ofTask τ) N M d P (ofEnv σ) x.val hr
      have h := (hs (z : ZMod P)).mpr ⟨q, by
        rw [ZMod.val_natCast_of_lt (hz.trans_le hP)]
        exact hr⟩
      rw [hy] at h
      cases h


end Matrix.HierarchyParams.H4RankEnvironment.DescriptorTour
