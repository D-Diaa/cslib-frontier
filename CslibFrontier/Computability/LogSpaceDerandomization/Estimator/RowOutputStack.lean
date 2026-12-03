/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RetainedScoreProc
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RowOutputProc
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcAnswer

/-!
# Score arithmetic on the ordinal evaluator stack

The score read starts the numeric schedule at a retained ordinal and a binary digit place.
Arithmetic calls preserve the ordinal and the unary cap. The underlying evaluator receives
ordinary row and ordinal requests with numeric frames omitted and saved procedure states erased.
-/

public section

noncomputable section

namespace Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.ContributionStack.RowOutputStack

open Cslib.StreamArithmetic Cslib.StreamArithmetic.NumExpr
open Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

variable {e : NumExpr RowOutputInput} {K : ℕ}

/-- The selected retained ordinal and the requested output digit place. -/
structure Entry where
  /-- Index in the current group's retained list. -/
  ordinal : ℕ
  /-- The output's digit place. -/
  place : ℕ

/-- Frame the binary ordinal before the binary digit place. -/
enc_structure encEntry : Entry where
  ordinal : encNat, place : encNat

/-- Run a shared estimator call, start the row output, or resume a numeric operand. -/
abbrev Request (e : NumExpr RowOutputInput) (K : ℕ) :=
  OrdinalStack.Request K ⊕ (Entry ⊕ Option e.OperandCall)

/-- Tag the shared request separately from the root and numeric requests. -/
abbrev encRequest (e : NumExpr RowOutputInput) (K : ℕ) : Request e K ↪ List Bool :=
  encSum (OrdinalStack.encRequest K) (encSum encEntry (encScheduledRequest e))

/-- Attach the score place to the selected ordinal only when the guard requests its value. -/
@[expose] def scoreRequest (place : ℕ) : SourceTour.RoutedScoreRequest K → Request e K
  | .inl q => .inl q
  | .inr ordinal => .inr (.inl ⟨ordinal, place⟩)

private theorem scoreRequest_space (e : NumExpr RowOutputInput) (K : ℕ) :
    ComputableInSpace (fun x : ℕ × SourceTour.RoutedScoreRequest K => scoreRequest x.1 x.2)
      (encPair encNat (SourceTour.encRoutedScoreRequest K)) (encRequest e K)
      fun x => (encPair encNat (SourceTour.encRoutedScoreRequest K) x).length := by
  have shared := budget_sumInl (encC := encSum encEntry (encScheduledRequest e))
    (snd encNat (OrdinalStack.encRequest K))
  have entry := budget_sumInr (encB := OrdinalStack.encRequest K)
    (budget_sumInl (encC := encScheduledRequest e)
      (encEntry_mk_budget (snd encNat encNat) (fst encNat encNat)))
  exact (sumElimSnd shared entry).of_enc_eq fun ⟨_, q⟩ => by cases q <;> rfl

/-- The retained-score procedure uses the combined evaluator's numeric root request
when the exposure comparison succeeds. The parent supplies the output place. -/
def scoreProc (e : NumExpr RowOutputInput) (m walk capacity N K : ℕ) (c : RowAccessClass)
    (θ : ℝ) (b precision : ℕ) :
    Proc (encPair (SourceTour.encRetainedSourceInput K) encNat) (encRequest e capacity)
      (OrdinalStack.encReply capacity) encDig :=
  let input := SourceTour.encRetainedSourceInput K
  let par := encPair input encNat
  let req := SourceTour.encRoutedScoreRequest capacity
  let scan := (SourceTour.routedRetainedScoreProc m walk capacity N K c θ b precision).comap
    Prod.fst (fst input encNat)
  let h := budget_prod ((fst par req).snd') (snd par req)
  scan.mapAsk (fun ⟨(_, place), q⟩ => scoreRequest place q)
    (budget_comp_linear (scoreRequest_space e capacity) h)

private def baseRequest : Request e K → Option (OrdinalStack.Request K)
  | .inl q => some q
  | .inr _ => none

private theorem baseRequest_space (e : NumExpr RowOutputInput) (K : ℕ) :
    ComputableInSpace (baseRequest (e := e) (K := K)) (encRequest e K)
      (encOption (OrdinalStack.encRequest K)) fun r => (encRequest e K r).length :=
  (sumElim (budget_optionSome (budget_id (enc := OrdinalStack.encRequest K) (.refl _)))
    (budget_const (encIn := encSum encEntry (encScheduledRequest e)) none)).of_enc_eq
    fun q => by cases q <;> rfl

/-- Keep numeric operands on the new schedule and forward shared row requests. -/
@[expose] def outputRequest : RowOutputRequest e K → Request e K
  | .inl r => .inr (.inr r)
  | .inr r => .inl (.inr (.inr r))

private theorem outputRequest_space (e : NumExpr RowOutputInput) (K : ℕ) :
    ComputableInSpace (outputRequest (e := e) (K := K)) (encRowOutputRequest e K)
      (encRequest e K) fun r => (encRowOutputRequest e K r).length :=
  (sumElim (budget_sumInr (encB := OrdinalStack.encRequest K)
    (budget_sumInr (encB := encEntry) (budget_id (enc := encScheduledRequest e) (.refl _))))
    (budget_sumInl (encC := encSum encEntry (encScheduledRequest e))
      (budget_sumInr (encB := encUnit)
        (budget_sumInr (encB := encOption TerminalFrame.encOrdinalRequest)
          (budget_id (enc := encRoute K) (.refl _)))))).of_enc_eq
    fun q => by cases q <;> rfl

/-- Start or advance the numeric schedule. A root keeps the unary cap and reserves
its fixed lookahead before admitting the requested place. Ordinary calls preserve
both the retained ordinal and the waiting arithmetic context. -/
@[expose] def step (p : RowOutputRegisters e) : Request e K → RowOutputRegisters e
  | .inl _ => p
  | .inr (.inl start) =>
    ⟨ScheduleContext.root e p.numeric.cap
      (min start.place (p.numeric.cap - e.height * gapBound e)), start.ordinal⟩
  | .inr (.inr q) => {p with numeric := p.numeric.step q}

private theorem step_space (e : NumExpr RowOutputInput) (K : ℕ) :
    let input := encPair (encRowOutputRegisters e) (encRequest e K)
    ComputableInSpace (fun x => step x.1 x.2) input (encRowOutputRegisters e)
      fun x => (input x).length := by
  let ep := encRowOutputRegisters e
  have hc := encScheduleContext_cap_budget e
    (encRowOutputRegisters_numeric_budget e (fst ep encEntry))
  have ht := budget_natMin (encEntry_place_budget (snd ep encEntry))
    (budget_natSub (budget_unaryToNat hc) (budget_const (e.height * gapBound e)))
  have hroot := encRowOutputRegisters_mk_budget e (ScheduleContext.budget_root e hc ht)
    (encEntry_ordinal_budget (snd ep encEntry))
  let eq := encScheduledRequest e
  have hn := encRowOutputRegisters_numeric_budget e (fst ep eq)
  have hop := encRowOutputRegisters_mk_budget e
    (budget_comp_linear (ScheduleContext.step_space e) (budget_prod hn (snd ep eq)))
    (encRowOutputRegisters_ordinal_budget e (fst ep eq))
  exact (sumElimSnd (fst ep (OrdinalStack.encRequest K)) (sumElimSnd hroot hop)).of_enc_eq
    fun ⟨_, q⟩ => by rcases q with _ | _ | _ <;> rfl

private theorem step_grow (e : NumExpr RowOutputInput) (K : ℕ) :
    ∃ C : ℕ, ∀ (p : RowOutputRegisters e) (q : Request e K),
      (encRowOutputRegisters e (step p q)).length ≤
        (encRowOutputRegisters e p).length + C * ((encRequest e K q).length + 1) := by
  refine ⟨4 * Nat.card e.ScheduledNode + 20, fun p q => ?_⟩
  rcases q with q | start | q
  · exact Nat.le_add_right ..
  · have ht := Turing.MultiTapeTM.length_encNat_mono
      (Nat.min_le_left start.place (p.numeric.cap - e.height * gapBound e))
    have hnode := (length_encFinite_lt (⟨.main e, e.main_mem_nodes⟩ : e.ScheduledNode)).le
    simp only [step, ScheduleContext.root, encRowOutputRegisters_apply, encScheduleContext_apply,
      encRequest, encEntry_apply, encSum_inr, encSum_inl, List.length_cons, length_encPair,
      encOption_some, Nat.add_mul, Nat.mul_assoc]
    have hpaid : Nat.card e.ScheduledNode ≤
        Nat.card e.ScheduledNode * ((encRequest e K (.inr (.inl start))).length + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    simp only [encRequest, encEntry_apply, encSum_inr, encSum_inl, List.length_cons,
      length_encPair] at hpaid
    have hb : (encNat (0 : ℕ)).length = 0 := rfl
    have hnode' : (encFinite e.ScheduledNode ⟨.main e, e.main_mem_nodes⟩).length ≤
        Nat.card e.ScheduledNode := hnode
    omega
  · have h := ScheduleContext.length_step_le p.numeric q
    simp only [step, encRowOutputRegisters_apply, encRequest, encSum_inr, List.length_cons,
      length_encPair, Nat.add_mul, Nat.mul_assoc]
    omega

/-- The arithmetic root has the original unary cap and exact entry when its place
leaves space for the expression's lookahead. -/
theorem step_entry (p : RowOutputRegisters e) (entry : Entry)
    (hplace : entry.place + e.height * gapBound e ≤ p.numeric.cap) :
    step p (.inr (.inl entry) : Request e K) =
      ⟨ScheduleContext.root e p.numeric.cap entry.place, entry.ordinal⟩ := by
  have ht : entry.place ≤ p.numeric.cap - e.height * gapBound e := by omega
  simp only [step, Nat.min_eq_left ht]

private theorem step_cap (p : RowOutputRegisters e) (q : Request e K) :
    (step p q).numeric.cap = p.numeric.cap := by
  rcases q with _ | _ | r
  · rfl
  · rfl
  · exact ScheduleContext.step_cap p.numeric r

/-- The score controller's script is its retained-source run with the exposed digit
callback addressed to the numeric entry. -/
theorem scoreProc_runsTo {S : Type} (e : NumExpr RowOutputInput) (m walk capacity N K : ℕ)
    (c : RowAccessClass) (θ : ℝ) (b precision : ℕ) (q : KeptVisitInput) (k : SourceTour.Node K)
    (place : ℕ) (oracle : Request e capacity → S → OrdinalStack.Reply capacity × S)
    (s : S) (result : Dig × S) :
    let source := SourceTour.routedRetainedScoreProc m walk capacity N K c θ b precision
    let p := scoreProc e m walk capacity N K c θ b precision
    source.raw.RunsTo (q, k) (fun r => oracle (scoreRequest place r))
      (source.start (q, k), none) s result →
    p.raw.RunsTo ((q, k), place) oracle (p.start ((q, k), place), none) s result := by
  intro source p h
  let input := SourceTour.encRetainedSourceInput K
  let req := SourceTour.encRoutedScoreRequest capacity
  let par := encPair input encNat
  have args := budget_prod ((fst par req).snd') (snd par req)
  have h' := RawProc.RunsTo.comap (x' := ((q, k), place)) (fst input encNat) h
  exact RawProc.RunsTo.mapAsk (oracle' := oracle)
    (budget_comp_linear (scoreRequest_space e capacity) args) h'

/-- The score reader retains its local frame under request translation. Only the
numeric entry adds a digit place and reframes the ordinal. -/
theorem scoreProc_saves (e : NumExpr RowOutputInput) (m walk capacity N K : ℕ)
    (c : RowAccessClass) (θ : ℝ) (b precision : ℕ) :
    let source := SourceTour.routedRetainedScoreProc m walk capacity N K c θ b precision
    let p := scoreProc e m walk capacity N K c θ b precision
    ∀ {q : KeptVisitInput} {k : SourceTour.Node K} {place : ℕ} {z : p.Z}
      {req : Request e capacity},
      p.Saves ((q, k), place) z req →
      ∃ (r : SourceTour.RoutedScoreRequest capacity) (saved : source.Z),
        source.Saves (q, k) saved r ∧ req = scoreRequest place r ∧
        (p.enc z).length + 2 * (encRequest e capacity req).length + 1 =
          (source.enc saved).length + 2 * (SourceTour.encRoutedScoreRequest capacity r).length + 1 +
            (match r with
            | .inl _ => 0
            | .inr i => 2 * ((encNat i).length + (encNat place).length + 2)) := by
  intro source p q k place z req hs
  let saved : source.Z := by exact z
  change ∃ r, source.Saves (q, k) saved r ∧ req = scoreRequest place r at hs
  obtain ⟨r, hr, rfl⟩ := hs
  refine ⟨r, saved, hr, rfl, ?_⟩
  change (source.enc saved).length +
    2 * (encRequest e capacity (scoreRequest place r)).length + 1 = _
  rcases r with r | i
  · rfl
  · simp only [scoreRequest, encRequest, SourceTour.encRoutedScoreRequest, encSum_inr,
      encSum_inl, List.length_cons, encEntry_apply, length_encPair]
    omega

open Cslib.LogSpaceEstimation Cslib.RowCompression TerminalFrame NormalizedMoments in
/-- A translated read adds the encoded digit place only to the numeric entry.
Earlier-group retention requests keep the slack bound of their replayed group. -/
theorem scoreProc_saves_bound (e : NumExpr RowOutputInput) (m walk capacity N K : ℕ)
    (c : RowAccessClass) (θ : ℝ) (b precision : ℕ) :
    let p := scoreProc e m walk capacity N K c θ b precision
    ∃ C : ℕ, ∀ {q : KeptVisitInput} {k : SourceTour.Node K} {j : ℕ} {z : p.Z}
      {r : Request e capacity}, p.Saves ((q, k), j) z r →
      ∃ source : SourceTour.RetainedScoreRequest, r = scoreRequest j
        (SourceTour.retainedScoreRoute source) ∧
        let charge := (p.enc z).length + 2 * (encRequest e capacity r).length + 4
        match source with
        | .retention req =>
          ∃ f, SourceTour.retainedAddress k = some f ∧ ∃ lag ≤ f.groupLag,
            (req = none ∨ ∃ i, req = some ⟨lag, i⟩ ∧
              ((⟨lag, i⟩ : OrdinalRequest).replay q).validCandidate
                m walk capacity N = true) ∧
            charge ≤ C * dyadicSlack (groups q.budget) (q.producingGroup - lag)
        | .idle => charge ≤ C
        | .exposure i req =>
          i < compatibleCapacity capacity 1 0 ∧
            (req = none ∨ ∃ k j, j ≤ precision ∧ req = some (k, j)) ∧ charge ≤ C
        | .digit i =>
          i < compatibleCapacity capacity 1 0 ∧ charge ≤ C + 2 * (encNat j).length := by
  intro p
  obtain ⟨B, hB⟩ :=
    SourceTour.routedRetainedScoreProc_saves m walk capacity N K c θ b precision
  let cap := compatibleCapacity capacity 1 0
  let C := B + 2 * (encNat cap).length + 7
  refine ⟨C, fun {q k j z r} hs => ?_⟩
  obtain ⟨request, saved, hsave, rfl, he⟩ :=
    scoreProc_saves e m walk capacity N K c θ b precision hs
  obtain ⟨source, rfl, hsrc⟩ := hB hsave
  refine ⟨source, rfl, ?_⟩
  cases source with
  | retention req =>
    obtain ⟨f, hf, lag, hlag, hv, hl⟩ := hsrc
    refine ⟨f, hf, lag, hlag, hv, ?_⟩
    have hpos := dyadicSlack_pos (groups q.budget) (q.producingGroup - lag)
    have hstep := Nat.le_mul_of_pos_right (2 * (encNat cap).length + 7) hpos
    simp only [p, C, SourceTour.retainedScoreRoute, Nat.add_zero, Nat.add_mul] at he hl ⊢
    rw [Nat.add_mul] at hstep
    omega
  | idle =>
    simp only [p, C, SourceTour.retainedScoreRoute, Nat.add_zero] at he hsrc ⊢
    omega
  | exposure i req =>
    obtain ⟨hi, hreq, hl⟩ := hsrc
    refine ⟨hi, hreq, ?_⟩
    simp only [p, C, SourceTour.retainedScoreRoute, Nat.add_zero] at he hl ⊢
    omega
  | digit i =>
    obtain ⟨hi, hl⟩ := hsrc
    refine ⟨hi, ?_⟩
    have hlen : (encNat i).length ≤ (encNat cap).length :=
      Turing.MultiTapeTM.length_encNat_mono hi.le
    simp only [p, C, SourceTour.retainedScoreRoute] at he hl ⊢
    omega

private def arithmeticKind (q : Entry ⊕ Option e.OperandCall) : Option e.ScheduledNode :=
  match q with
  | .inl _ => some ⟨.main e, e.main_mem_nodes⟩
  | .inr r => r.map OperandCall.node

private theorem arithmeticKind_space (e : NumExpr RowOutputInput) :
    let enc := encSum encEntry (encScheduledRequest e)
    ComputableInSpace (arithmeticKind (e := e)) enc
      (encOption (encFinite e.ScheduledNode)) fun r => (enc r).length := by
  let en := encFinite e.ScheduledNode
  have hroot := budget_const (encIn := encEntry) (encB := encOption en)
    (Bs := fun q => (encEntry q).length)
    (some (⟨.main e, e.main_mem_nodes⟩ : e.ScheduledNode))
  have hopen := optionElim (encE := encOption en) none
    (budget_optionSome (encOperandCall_node_budget e (budget_id (.refl _))))
  exact (sumElim hroot hopen).of_enc_eq fun q => by rcases q with _ | _ | _ <;> rfl

private def decodeAnswer : OrdinalStack.Reply K → Option (Reply K)
  | .inr (.inr r) => some r
  | _ => none

private theorem decodeAnswer_space (K : ℕ) :
    ComputableInSpace (decodeAnswer (K := K)) (OrdinalStack.encReply K)
      (encOption (encReply K)) fun r => (OrdinalStack.encReply K r).length :=
  (sumElim (budget_const (encIn := encBool) none)
    (sumElim (budget_const (encIn := encOption encNat) none)
      (budget_optionSome (budget_id (.refl _))))).of_enc_eq
    fun r => by rcases r with _ | _ | _ <;> rfl

section System

variable {α Par σ : Type} {encA : α ↪ List Bool} {encPar : Par ↪ List Bool}
  {encS : σ ↪ List Bool}
  (P : ProcSystem encA encPar (OrdinalStack.encRequest K) (OrdinalStack.encReply K) encS)

/-- Frame the numeric context before the underlying evaluator's parameters. -/
abbrev encParameters (e : NumExpr RowOutputInput) (encPar : Par ↪ List Bool) :=
  encPair (encRowOutputRegisters e) encPar

private def kind : Request e K → Option (P.κ ⊕ e.ScheduledNode)
  | .inl q => (P.kind q).map .inl
  | .inr q => (arithmeticKind q).map .inr

private theorem kind_space :
    let _ := P.finite
    ComputableInSpace (kind (e := e) P) (encRequest e K)
      (encOption (encFinite (P.κ ⊕ e.ScheduledNode))) fun q => (encRequest e K q).length := by
  let _ := P.finite
  let out := encOption (encFinite (P.κ ⊕ e.ScheduledNode))
  have hbase := optionElim (encA := encFinite P.κ) (encE := out) none
    (of_finite (some ∘ Sum.inl))
  have hnum := optionElim (encA := encFinite e.ScheduledNode) (encE := out) none
    (of_finite (some ∘ Sum.inr))
  refine (sumElim (budget_comp_linear hbase P.kind_space)
    (budget_comp_linear hnum (arithmeticKind_space e))).of_enc_eq ?_
  intro q
  rcases q with q | q
  · cases h : P.kind q <;> simp [kind, h, out]
  · cases h : arithmeticKind q <;> simp [kind, h, out]

private def controller :
    P.κ ⊕ e.ScheduledNode → RawProc (encParameters e encPar) (encRequest e K)
      (OrdinalStack.encReply K) (OrdinalStack.encReply K)
  | .inl k =>
    let p := (P.proc k).comap Prod.snd (snd (encRowOutputRegisters e) encPar)
    p.mapAsk (Sum.inl ∘ Prod.snd) (budget_sumInl (snd _ _))
  | .inr n =>
    let p := (rowOutputProc K n).raw.comap Prod.fst (fst (encRowOutputRegisters e) encPar)
    let p := p.mapAnswers decodeAnswer (fun r => .inr (.inr r)) (decodeAnswer_space K)
      (budget_sumInr (budget_sumInr (budget_id (.refl _))))
    let asks := budget_comp_linear (outputRequest_space e K)
      (snd (encParameters e encPar) (encRowOutputRequest e K))
    p.mapAsk (fun x => outputRequest x.2) asks

private abbrev Saved := Option (Σ k, (controller (e := e) P k).Z)

private abbrev encSaved : Saved (e := e) P ↪ List Bool :=
  let _ := P.finite
  encOption (encSigma (encFinite (P.κ ⊕ e.ScheduledNode)) fun k => (controller (e := e) P k).enc)

private abbrev encTrace := ProcSystem.encRequestStack (encRequest e K) (encSaved (e := e) P)

private def project (x : Request e K × List (Request e K × Saved (e := e) P)) :
    OrdinalStack.Request K × List P.Frame :=
  ((baseRequest x.1).getD (.inr (.inl none)),
    x.2.filterMap fun f => (baseRequest f.1).map (fun q => (q, none)))

private theorem project_space :
    ComputableInSpace (project (e := e) P) (encTrace (e := e) P)
      (ProcSystem.encRequestStack (OrdinalStack.encRequest K) (encOption P.encZ))
      fun x => (encTrace (e := e) P x).length :=
  ProcSystem.projectRequests_space (baseRequest (e := e) (K := K)) (.inr (.inl none)) none
    (baseRequest_space e K)

private def initial (e : NumExpr RowOutputInput) (cap : ℕ) : RowOutputRegisters e :=
  ⟨⟨cap, none, 0, 0⟩, 0⟩

private theorem initial_space (cap : α → ℕ)
    (hcap : ComputableInSpace cap encA encUnary fun a => (encA a).length.log2) :
    ComputableInSpace (fun a => initial e (cap a)) encA (encRowOutputRegisters e)
      fun a => (encA a).length.log2 :=
  encRowOutputRegisters_mk_budget e
    (encScheduleContext_mk_budget e hcap (budget_const none) (budget_const 0) (budget_const 0))
    (budget_const 0)

/-- Interpret the fixed row expression alongside the ordinary ordinal evaluator. The
cap is derived once from the input. Numeric requests are routed on the same stack
and preserve the underlying row replay context. -/
def system (cap : α → ℕ)
    (hcap : ComputableInSpace cap encA encUnary fun a => (encA a).length.log2) :
    ProcSystem encA (encParameters e encPar) (encRequest e K) (OrdinalStack.encReply K) encS where
  κ := P.κ ⊕ e.ScheduledNode
  finite := let _ := P.finite; inferInstance
  kind := kind P
  proc := controller P
  par := fun (trace, a) =>
    (ProcSystem.reconstruct (fun a => initial e (cap a)) step (trace, a),
      P.par (project P trace, a))
  leaf := fun ((trace, s), a) =>
    (baseRequest trace.1).elim (.inr (.inr (.inr zeroDig)), s) fun _ =>
      P.leaf ((project P trace, s), a)
  kind_space := kind_space P
  par_space := by
    obtain ⟨C, hC⟩ := step_grow e K
    let et := encTrace (e := e) P
    have hcover : CoversContext et encA _ := .refl _
    have hinput : (fun x : _ × α => (encA x.2).length.log2) ≼
        (fun x => (et x.1).length + (encA x.2).length.log2) := .of_le fun _ => Nat.le_add_left _ _
    have hnum := ProcSystem.reconstruct_space (encZ := encSaved (e := e) P)
      (initial_space (e := e) cap hcap) (step_space e K) hC
    have hbase := budget_comp_linear (project_space (e := e) P) (budget_registers hcover)
    exact budget_prod hnum (budget_let (S := fun a => (encA a).length.log2)
      hbase P.par_space hcover hinput)
  leaf_space := by
    let er := encPair (encTrace (e := e) P) encS
    have hcover : CoversContext er encA _ := .refl _
    have hinput : (fun x : _ × α => (encA x.2).length.log2) ≼
        (fun x => (er x.1).length + (encA x.2).length.log2) := .of_le fun _ => Nat.le_add_left _ _
    have regs := budget_registers hcover
    have hbase := budget_comp_linear (project_space (e := e) P) regs.fst'
    have hleaf := budget_let (S := fun a => (encA a).length.log2)
      (budget_prod hbase regs.snd') P.leaf_space hcover hinput
    have hq := budget_comp_linear (baseRequest_space e K) regs.fst'.fst'
    have hidle := budget_prod (budget_const (encB := OrdinalStack.encReply K)
      (.inr (.inr (.inr zeroDig)))) regs.snd'
    refine (budget_ite (budget_optionIsSome hq) hleaf hidle).of_enc_eq ?_
    rintro ⟨⟨⟨q, waiting⟩, s⟩, a⟩
    cases h : baseRequest q <;> simp [h]

variable (cap : α → ℕ)
  (hcap : ComputableInSpace cap encA encUnary fun a => (encA a).length.log2)

local notation "sys" => system (e := e) P cap hcap

/-- A numeric controller keeps its node tag when installed on the combined stack. -/
def numericKind (node : e.ScheduledNode) : (sys).κ := Sum.inr node

/-- The score callback starts the main expression. -/
theorem system_entry_kind (entry : Entry) :
    (sys).kind (.inr (.inl entry)) =
      some (numericKind P cap hcap ⟨.main e, e.main_mem_nodes⟩) := by
  unfold system kind numericKind arithmeticKind
  rfl

/-- The underlying evaluator replays only shared ordinal and row requests. -/
def baseWaiting (waiting : List (sys).Frame) : List P.Frame :=
  waiting.filterMap fun f => (baseRequest f.1).map (fun q => (q, none))

/-- At a shared callback, the existing evaluator's parameters come from the projected
waiting requests. Numeric root and operand frames introduce no row-context step. -/
theorem system_base_context (q : OrdinalStack.Request K) (waiting : List (sys).Frame) (a : α) :
    ((sys).par ((.inl q, waiting), a)).2 = P.par ((q, baseWaiting P cap hcap waiting), a) := by
  unfold system project baseWaiting baseRequest
  rfl

private theorem project_erase (q : Request e K) (waiting : List (sys).Frame) :
    project P (q, waiting.map fun f => (f.1, none)) = project P (q, waiting) := by
  simp only [project, List.filterMap_map, Function.comp_def]
  rfl

/-- The arithmetic and ordinary parameters depend only on the waiting requests. -/
theorem system_par_erase (q : Request e K) (waiting : List (sys).Frame) (a : α) :
    (sys).par ((q, waiting.map fun f => (f.1, none)), a) = (sys).par ((q, waiting), a) := by
  let init := fun a => initial e (cap a)
  change (ProcSystem.reconstruct init step ((q, waiting.map fun f => (f.1, none)), a),
      P.par (project P (q, waiting.map fun f => (f.1, none)), a)) =
    (ProcSystem.reconstruct init step ((q, waiting), a), P.par (project P (q, waiting), a))
  rw [ProcSystem.reconstruct_map_frames (fun _ => none), project_erase P cap hcap]

/-- The ordinary leaf sees the same requests when saved numeric states are erased. -/
theorem system_leaf_erase (q : Request e K) (waiting : List (sys).Frame) (a : α) (s : σ) :
    (sys).leaf (((q, waiting.map fun f => (f.1, none)), s), a) =
      (sys).leaf (((q, waiting), s), a) := by
  change (baseRequest q).elim _ (fun _ =>
    P.leaf ((project P (q, waiting.map fun f => (f.1, none)), s), a)) =
      (baseRequest q).elim _ (fun _ => P.leaf ((project P (q, waiting), s), a))
  rw [project_erase P cap hcap]

/-- The cap is replayed from the read-only input rather than stored in a waiting frame. -/
theorem system_cap (q : Request e K) (waiting : List (sys).Frame) (a : α) :
    ((sys).par ((q, waiting), a)).1.numeric.cap = cap a := by
  change (ProcSystem.reconstruct (fun a => initial e (cap a)) step
    ((q, waiting), a)).numeric.cap = _
  simp only [ProcSystem.reconstruct, step_cap]
  induction waiting with
  | nil => rfl
  | cons f tail ih => simpa only [List.foldr_cons, step_cap] using ih

/-- The numeric entry installs the selected ordinal and the requested place when the
input cap covers the output place and the expression's lookahead. -/
theorem system_entry_context (entry : Entry) (waiting : List (sys).Frame) (a : α)
    (hplace : entry.place + e.height * gapBound e ≤ cap a) :
    ((sys).par ((.inr (.inl entry), waiting), a)).1 =
      ⟨ScheduleContext.root e (cap a) entry.place, entry.ordinal⟩ := by
  let init := fun a => initial e (cap a)
  let p := waiting.foldr (fun frame ctx => step ctx frame.1) (init a)
  have h := system_cap P cap hcap (.inr (.inl entry)) waiting a
  change (step p (.inr (.inl entry) : Request e K)).numeric.cap = cap a at h
  rw [step_cap] at h
  change step p (.inr (.inl entry) : Request e K) = _
  rw [step_entry p entry (h.symm ▸ hplace), h]

/-- A present arithmetic operand uses the waiting numeric context. Its root's
retained ordinal and cap survive the numeric call. -/
theorem system_output_context (q : Option e.OperandCall) (saved : (sys).Frame)
    (waiting : List (sys).Frame) (a : α) :
    let parent := ((sys).par ((saved.1, waiting), a)).1
    ((sys).par ((.inr (.inr q), saved :: waiting), a)).1 =
      {parent with numeric := parent.numeric.step q} := by
  exact ProcSystem.reconstruct_cons (fun a => initial e (cap a)) step a
    (.inr (.inr q)) saved waiting

/-- The shared evaluator executes the routed numeric node's raw run. Its replies
carry the same signed digit and shared state as the node procedure. -/
theorem system_output_runsTo (q : Request e K) (n : e.ScheduledNode)
    (waiting : List (sys).Frame) (a : α) (s : σ) (out : Reply K × σ)
    (leaf : RowOutputRequest e K → σ → Reply K × σ)
    (oracle : Request e K → σ → OrdinalStack.Reply K × σ)
    (hread : ∀ r live,
      oracle (outputRequest r) live = (leaf r live).map (fun v => .inr (.inr v)) id) :
    let i := (sys).par ((q, waiting), a)
    let p := (sys).proc (numericKind P cap hcap n)
    let numeric := (rowOutputProc K n).raw
    numeric.RunsTo i.1 leaf (numeric.start i.1, none) s out →
    p.RunsTo i oracle (p.start i, none) s (out.map (fun v => .inr (.inr v)) id) := by
  intro i p numeric h
  have h' := h.comap (fst (encRowOutputRegisters e) encPar)
  change (controller (e := e) P (.inr n)).RunsTo i oracle _ s _
  unfold controller
  refine RawProc.RunsTo.mapAsk _ ?_
  apply RawProc.RunsTo.mapAnswers h'
  intro r live
  rw [hread]
  exact ⟨rfl, rfl⟩

/-- A score entry returns the row expression's prescribed signed digit. The shared
oracle supplies the restoring clamped and numeric operand replies for this entry. -/
theorem system_entry_runsTo {ι : Type} (entry : Entry) (waiting : List (sys).Frame)
    (a : α) (s : σ) (x : RetentionInputDigits ι) (pos : ℕ → Option ι) (count : ℕ) (y : ι)
    (hplace : entry.place + e.height * gapBound e ≤ cap a) (hleaf : (NumNode.main e).leaf? = none)
    (read : RowOutputRequest e K → σ → Reply K × σ)
    (oracle : Request e K → σ → OrdinalStack.Reply K × σ)
    (hroute : ∀ r live,
      oracle (outputRequest r) live = (read r live).map (fun v => .inr (.inr v)) id) :
    let root : e.ScheduledNode := ⟨.main e, e.main_mem_nodes⟩
    let digit := x.rowOutputOperand pos K count y
    let i := (sys).par ((.inr (.inl entry), waiting), a)
    let p := (sys).proc (numericKind P cap hcap root)
    (∀ q live, read (rowOutputAsk entry.ordinal q) live =
      (ScheduledNode.answer root entry.place 0 (fun i j u => (digit i j, u)) q live).map
        Sum.inr id) →
    p.RunsTo i oracle (p.start i, none) s
      (.inr (.inr (.inr (x.rowOutputDigits e pos K count y entry.place))), s) := by
  intro root digit i p hread
  let result := ((.inr (x.rowOutputDigits e pos K count y entry.place) : Reply K), s)
  change p.RunsTo i oracle (p.start i, none) s (result.map (fun v => .inr (.inr v)) id)
  apply system_output_runsTo P cap hcap (.inr (.inl entry)) root waiting a s result
    read oracle hroute
  have hctx := system_entry_context P cap hcap entry waiting a hplace
  have hle : entry.place ≤ cap a := (Nat.le_add_right ..).trans hplace
  have hr := run_rowOutputProc root
    (⟨ScheduleContext.root e (cap a) entry.place, entry.ordinal⟩ : RowOutputRegisters e)
    hleaf hle (Nat.zero_le _) (fun i j u => (digit i j, u)) read s hread
  have he : ((rowOutputProc K root).script i.1).run read s = result := by
    change ((rowOutputProc K root).script ((sys).par ((.inr (.inl entry), waiting), a)).1).run
      read s = _
    rw [hctx, hr]
    change (NumCtx.run (fun i j u => (digit i j, u)) ⟨.main e, entry.place, 0⟩ s).map
      Sum.inr id = _
    rw [NumCtx.run_eq_dig digit (fun _ _ => rfl)]
    rfl
  rw [← he]
  exact (rowOutputProc K root).runsTo_raw i.1 read s

/-- A numeric controller pays for its full shared-stack frame and routed child request
from the numeric cap and the retained ordinal's encoded length. The internal operand
also keeps the scheduler's strict depth decrease. -/
theorem system_output_charge :
    ∃ C : ℕ, ∀ {q : Request e K} {n : e.ScheduledNode} {waiting : List (sys).Frame} {a : α}
      {z : ((sys).proc (numericKind P cap hcap n)).Z} {req : Request e K},
      let i := (sys).par ((q, waiting), a)
      let saved : (sys).Frame := (q, some ⟨numericKind P cap hcap n, z⟩)
      i.1.numeric.Legal i.1.numeric.cap (gapBound e) → i.1.numeric.node = some n →
      ((sys).proc (numericKind P cap hcap n)).Saves i z req →
      ∃ source : Option e.OperandCall, req = outputRequest (rowOutputAsk i.1.ordinal source) ∧
        (i.1.numeric.step source).Legal i.1.numeric.cap (gapBound e) ∧
        (i.1.numeric.step source).rank < i.1.numeric.rank ∧
        ((sys).encFrame saved).length + 1 + 2 * (encRequest e K req).length ≤
          2 * (encRequest e K q).length +
            C * (i.1.numeric.cap + (encNat i.1.ordinal).length + 1) := by
  obtain ⟨D, hD⟩ := rowOutputProc_saves e K
  let evaluator := (sys)
  let _ := evaluator.finite
  let tags := 2 * Nat.card evaluator.κ + 8
  refine ⟨D + tags, fun {q n waiting a z req} hp hn hs => ?_⟩
  let i := evaluator.par ((q, waiting), a)
  let tag := numericKind P cap hcap n
  let saved : evaluator.Frame := (q, some ⟨tag, z⟩)
  change ∃ r, (rowOutputProc K n).Saves i.1 z r ∧ req = outputRequest r at hs
  obtain ⟨r, hr, rfl⟩ := hs
  obtain ⟨child, hr', hlegal, hdepth, _, hcost⟩ := hD hp hn hr
  let budget := i.1.numeric.cap + (encNat i.1.ordinal).length + 1
  have htag : (encFinite evaluator.κ tag).length ≤ Nat.card evaluator.κ :=
    (length_encFinite_lt tag).le
  have htags : 2 * Nat.card evaluator.κ + 8 ≤ tags * budget :=
    Nat.le_mul_of_pos_right tags (Nat.succ_pos _)
  have hreq : (encRequest e K (outputRequest r)).length ≤
      (encRowOutputRequest e K r).length + 2 := by
    cases r <;> simp only [outputRequest, encRequest, encRowOutputRequest, OrdinalStack.encRequest,
      encSum_inl, encSum_inr, List.length_cons] <;> omega
  have hf := evaluator.length_encFrame_some q tag z
  refine ⟨child, congrArg outputRequest hr', hlegal, hdepth, ?_⟩
  change (evaluator.encFrame saved).length + 1 + 2 * (encRequest e K (outputRequest r)).length ≤ _
  rw [hf]
  change 2 * (encRequest e K q).length + 2 * (encFinite evaluator.κ tag).length +
    ((rowOutputProc K n).enc z).length + 3 + 1 + 2 * (encRequest e K (outputRequest r)).length ≤
      2 * (encRequest e K q).length + (D + tags) * budget
  change ((rowOutputProc K n).enc z).length + 2 * (encRowOutputRequest e K r).length + 1 ≤
    D * budget at hcost
  rw [Nat.add_mul]
  omega

end System
end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.ContributionStack.RowOutputStack

end
