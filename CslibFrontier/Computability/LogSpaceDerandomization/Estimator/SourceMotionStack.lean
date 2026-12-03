/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.GuardedSourceMotion
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ScoreStack
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FoldRight
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcAnswer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcGuard

/-!
# Guarded source motion on the estimator stack

A guarded source query suspends over a finite callback tag. The active tag and the immediately
waiting query reconstruct the move, undo, or exposure parameters. The outer exposure procedure
sends its ordinal and arithmetic requests to the base evaluator. Its suspended frames keep only
the local exposure state and the base request. The waiting child-guard tag activates the
scope encoded by its immediate source query during base replay. The projection reconstructs
these requests without saving a second copy of the address. Local motion reads the cursor
at a leaf. The supplied paired-motion controller can make calls on the assembled stack.
-/

public section

noncomputable section

namespace Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.SourceTour.GuardedMotion.Stack

open Cslib.Complexity Cslib.StreamArithmetic Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace
open Cslib.Encoding (encSigma)
open ContributionStack

/-- The guarded evaluator dispatches exposure and ordinal checks, paired
motion, and local motion. The undo tags replay the forward edge. -/
inductive Callback
  | exposure | guard | move | undo | localMove | localUndo
  deriving Fintype

/-- Forget the dispatch choice and recover the guard controller request. -/
def Callback.request : Callback → Request
  | .exposure | .guard => .guard
  | .move | .localMove => .move
  | .undo | .localUndo => .undo

/-- Check whether this tag enters the state-reading local leaf. -/
def Callback.isLocal : Callback → Bool
  | .localMove | .localUndo => true
  | _ => false

/-- The guarded source query and its callbacks, tagged separately from the base requests. -/
abbrev Call (Q : Type) (K : ℕ) := Q ⊕ (Query K ⊕ Callback)

/-- A base tag or a tag followed by a framed query or finite callback. -/
abbrev encCall {Q : Type} (eq : Q ↪ List Bool) (K : ℕ) :=
  encSum eq (encSum (encQuery K) (encFinite Callback))

/-- Tag a base reply separately from a guard bit or a source motion reply. -/
abbrev encStackReply {B : Type} (eb : B ↪ List Bool) (K : ℕ) := encSum eb (encReply K)

/-- The base parameters, followed by the active guarded query and the callback's optional
replayed row and motion query. -/
abbrev encParameters {Par : Type} (ep : Par ↪ List Bool) (m K : ℕ) :=
  encPair ep (encPair (encQuery K) (encOption (encMotionSite m K)))

/-- The native unguarded motion receives the query reconstructed at its callback. -/
abbrev MotionProc {Q B : Type} (eq : Q ↪ List Bool) (eb : B ↪ List Bool) (m K : ℕ) :=
  RawProc (encOption (encMotionSite m K)) (encCall eq K) (encStackReply eb K) (encAnswer K)

/-- Product callbacks enter the shared stack by a finite tag and decode the
corresponding guard bit, returned port or terminal reply. -/
structure ProductCallbacks {Q B : Type} (eq : Q ↪ List Bool) (eb : B ↪ List Bool)
    (K : ℕ) where
  /-- Route a local test, lower move or undo onto the common stack. -/
  send : ProductVisit.Request K → Call Q K
  /-- A finite-tag route does not need the waiting query or the live cursor. -/
  send_space : ComputableInSpace send (encFinite (ProductVisit.Request K)) (encCall eq K)
    fun r => (encFinite (ProductVisit.Request K) r).length
  /-- Recover the product payload from the stack's reply. -/
  read : B ⊕ (Bool ⊕ Answer K) → Option (ProductVisit.Answer K Bool)
  /-- The reply payload is decoded in linear space in the returned registers. -/
  read_space : ComputableInSpace read (encStackReply eb K)
    (encOption (encFinite (ProductVisit.Answer K Bool))) fun r => (encStackReply eb K r).length

/-- Run native paired motion inside the guarded evaluator with its product
callbacks routed to the shared stack. The original source address stays in the waiting query. -/
def nativePairedMotion {Q B : Type} {eq : Q ↪ List Bool} {eb : B ↪ List Bool} {m K : ℕ}
    (callbacks : ProductCallbacks eq eb K) (p : EstimatorParams) (rounds N depth : ℕ)
    (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth) : MotionProc eq eb m K :=
  let proc := SourceTour.PairedStack.motionProc p m K rounds N depth hN hdepth
  let translated := proc.raw.mapAnswers callbacks.read id callbacks.read_space
    (budget_id (enc := encAnswer K) (.refl _))
  translated.mapAsk (fun x => callbacks.send x.2)
    (budget_comp_linear callbacks.send_space (snd _ _))

/-- The guarded embedding keeps the native phase and dispatches each finite
callback against the same source query, with a constant charge for fixed ports and routing. -/
theorem nativePairedMotion_charge {Q B : Type} {eq : Q ↪ List Bool} {eb : B ↪ List Bool}
    {m K : ℕ}
    (callbacks : ProductCallbacks eq eb K) (p : EstimatorParams) (rounds N depth : ℕ)
    (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth) :
    let program := nativePairedMotion (m := m) callbacks p rounds N depth hN hdepth
    ∃ C : ℕ, ∀ {site z next}, program.Saves site z next →
      ∃ (tag : ProductVisit.Request K), next = callbacks.send tag ∧
        (program.enc z).length + (encCall eq K next).length ≤ C := by
  intro program
  obtain ⟨C, hC⟩ := SourceTour.PairedStack.motionProc_length p m K rounds N depth hN hdepth
  obtain ⟨D, hD⟩ := callbacks.send_space.length_le
  refine ⟨C + D * (C + 1), ?_⟩
  intro site z next hs
  obtain ⟨tag, _, rfl⟩ := hs
  have hc := hC z tag
  have htag : (encFinite (ProductVisit.Request K) tag).length + 1 ≤ C + 1 := by omega
  have hlen := (hD tag).trans (Nat.mul_le_mul_left D htag)
  exact ⟨tag, rfl, Nat.add_le_add (by exact Nat.le_of_add_right_le hc) hlen⟩

/-- A matching run lifts to the guarded stack when its callbacks return the
corresponding decoded answer and live state. -/
theorem nativePairedMotion_runsTo {Q B S : Type} {eq : Q ↪ List Bool} {eb : B ↪ List Bool}
    {m K : ℕ} (callbacks : ProductCallbacks eq eb K)
    (p : EstimatorParams) (rounds N depth : ℕ) (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (site : Option (Context m × Query K)) (s : S) (out : Answer K × S)
    (productReply : ProductVisit.Request K → S → ProductVisit.Answer K Bool × S)
    (reply : Call Q K → S → (B ⊕ (Bool ⊕ Answer K)) × S)
    (hreply : ∀ tag live,
      callbacks.read (reply (callbacks.send tag) live).1 = some (productReply tag live).1 ∧
      (reply (callbacks.send tag) live).2 = (productReply tag live).2) :
    let core := SourceTour.PairedStack.motionProc p m K rounds N depth hN hdepth
    let program := nativePairedMotion (m := m) callbacks p rounds N depth hN hdepth
    core.raw.RunsTo site productReply (core.start site, none) s out →
    program.RunsTo site reply (program.start site, none) s out := by
  intro core program h
  have raw := RawProc.RunsTo.mapAnswers (p := core.raw)
    (decode := callbacks.read) (encode := id) (hdecode := callbacks.read_space)
    (hencode := budget_id (enc := encAnswer K) (.refl _))
    (c := (core.start site, none)) h hreply
  exact raw.mapAsk (budget_comp_linear callbacks.send_space (snd _ _))

/-- Frame the optional replay site and the shared state before the read-only input. -/
abbrev encLocalMotionInput {α S : Type} (ea : α ↪ List Bool) (es : S ↪ List Bool)
    (m K : ℕ) :=
  encPair (encPair (encOption (encMotionSite m K)) es) ea

/-- Paired motion can call the evaluator. Local motion directly reads its
replayed row, cursor and original input. -/
structure MotionBackend {Q B α S : Type} (eq : Q ↪ List Bool) (eb : B ↪ List Bool)
    (ea : α ↪ List Bool) (es : S ↪ List Bool) (m K : ℕ) where
  /-- Controller for a product edge with an incoming index. -/
  paired : MotionProc eq eb m K
  /-- Local moves read the shared state and restore it on rejection. -/
  localStep : ((Option (Context m × Query K) × S) × α) → Answer K × S
  /-- Space bound in the compact replay registers and the logarithmic input length. -/
  local_space : ComputableInSpace localStep (encLocalMotionInput ea es m K)
    (encPair (encAnswer K) es)
    fun x => (encPair (encOption (encMotionSite m K)) es x.1).length +
      (ea x.2).length.log2

  /-- If a base request needs source motion, recover its guarded query. -/
  baseQuery : Q → Option (Query K)
  /-- Base request dispatch reads only the compact encoded request. -/
  baseQuery_space : ComputableInSpace baseQuery eq (encOption (encQuery K))
    fun q => (eq q).length
  /-- Translate the guarded answer to the base request's reply format. -/
  baseReply : Answer K → B ⊕ (Bool ⊕ Answer K)
  /-- The reply adapter uses only the returned motion node. -/
  baseReply_space : ComputableInSpace baseReply (encAnswer K) (encStackReply eb K)
    fun r => (encAnswer K r).length

/-- A source guard checks an inner ordinal or returns a local decision. -/
abbrev ChildGuardProc {Q B : Type} (eq : Q ↪ List Bool) (eb : B ↪ List Bool) (m K : ℕ) :=
  RawProc (encOption (encMotionSite m K)) (encCall eq K) (encStackReply eb K) encBool

/-- The added procedure kinds, distinguished independently of their replayed parameters. -/
inductive Kind
  | guarded | exposure | childGuard | motion | baseMotion
  deriving Fintype

variable {α Par Q B S : Type} {ea : α ↪ List Bool} {ep : Par ↪ List Bool}
  {eq : Q ↪ List Bool} {eb : B ↪ List Bool} {es : S ↪ List Bool} {m K capacity : ℕ}
  (base : ProcSystem ea ep eq eb es) (idle : Q)
  (rowContext : Par → Context m)
  (hcontext : ComputableInSpace rowContext ep encContext fun p => (ep p).length)
  (rowCall : OrdinalStack.Request capacity → Q)
  (hcall : ComputableInSpace rowCall (OrdinalStack.encRequest capacity) eq
    fun q => (OrdinalStack.encRequest capacity q).length)
  (rowReply : B → Option (OrdinalStack.Reply capacity))
  (hreply : ComputableInSpace rowReply eb (encOption (OrdinalStack.encReply capacity))
    fun b => (eb b).length)
  (motion : MotionBackend eq eb ea es m K) (childGuard : ChildGuardProc eq eb m K)
  (walk N : ℕ) (classify : RowAccessClass) (θ : ℝ) (b precision : ℕ)

local notation "er" => encCall eq K
local notation "ei" => encStackReply eb K
local notation "param" => encParameters ep m K

private def newKind : Query K ⊕ Callback → Option Kind
  | .inl _ => some .guarded
  | .inr .exposure => some .exposure
  | .inr .guard => some .childGuard
  | .inr .move | .inr .undo => some .motion
  | .inr .localMove | .inr .localUndo => none

private theorem newKind_space :
    ComputableInSpace (newKind (K := K)) (encSum (encQuery K) (encFinite Callback))
      (encOption (encFinite Kind)) fun q => (encSum (encQuery K) (encFinite Callback) q).length :=
  (sumElim (budget_const (encIn := encQuery K) (some Kind.guarded))
    (of_finite (fun r : Callback => newKind (K := K) (.inr r)))).of_enc_eq
    fun q => by cases q <;> rfl

private def kind : Call Q K → Option (base.κ ⊕ Kind)
  | .inl q =>
    if (motion.baseQuery q).isSome then some (.inr .baseMotion) else (base.kind q).map .inl
  | .inr q => (newKind q).map .inr

private theorem kind_space :
    let _ := base.finite
    ComputableInSpace (kind base motion) er (encOption (encFinite (base.κ ⊕ Kind)))
      fun q => (er q).length := by
  let _ := base.finite
  let ek := encOption (encFinite (base.κ ⊕ Kind))
  have keep := budget_comp_linear (optionElim (encE := ek) none (of_finite (some ∘ Sum.inl)))
    base.kind_space
  have route := budget_ite (budget_optionIsSome motion.baseQuery_space)
    (budget_const (encB := ek) (some (.inr Kind.baseMotion))) keep
  have add := budget_comp_linear (optionElim (encE := ek) none (of_finite (some ∘ Sum.inr)))
    (newKind_space (K := K))
  refine (sumElim route add).of_enc_eq ?_
  intro q
  rcases q with q | (q | tag)
  · cases h : motion.baseQuery q <;> cases hk : base.kind q <;> simp [kind, h, hk, ek]
  · rfl
  · cases tag <;> rfl

private def basePart : Call Q K → Option Q
  | .inl q => some q
  | .inr _ => none

private theorem basePart_space :
    ComputableInSpace (basePart (Q := Q) (K := K)) er (encOption eq) fun q => (er q).length :=
  (sumElim (budget_optionSome (budget_id (enc := eq) (.refl _)))
    (budget_const (encIn := encSum (encQuery K) (encFinite Callback)) none)).of_enc_eq
    fun q => by cases q <;> rfl

private def entryPart : Call Q K → Option (Query K)
  | .inr (.inl q) => some q
  | _ => none

private theorem entryPart_space :
    ComputableInSpace (entryPart (Q := Q) (K := K)) er (encOption (encQuery K))
      fun q => (er q).length :=
  (sumElim (budget_const (encIn := eq) none) (sumElim (budget_optionSome
    (budget_id (enc := encQuery K) (.refl _)))
    (budget_const (encIn := encFinite Callback) none))).of_enc_eq fun q => by
    rcases q with _ | (_ | _) <;> rfl

private def tagPart : Call Q K → Option Callback
  | .inr (.inr r) => some r
  | _ => none

private theorem tagPart_space :
    ComputableInSpace (tagPart (Q := Q) (K := K)) er (encOption (encFinite Callback))
      fun q => (er q).length :=
  (sumElim (budget_const (encIn := eq) none) (sumElim
    (budget_const (encIn := encQuery K) none) (budget_optionSome
      (budget_id (enc := encFinite Callback) (.refl _))))).of_enc_eq fun q => by
    rcases q with _ | (_ | _) <;> rfl

private def chooseCallback : Request × Bool × Bool → Callback
  | (.guard, outer, _) => if outer then .exposure else .guard
  | (.move, _, paired) => if paired then .move else .localMove
  | (.undo, _, paired) => if paired then .undo else .localUndo

/-- Choose a finite callback tag from the waiting query. Only product edges
with an incoming port enter the recursive motion controller. -/
def routeCallback {K : ℕ} (q : Query K) (r : Request) : Callback :=
  chooseCallback (r, ((guardedSource q).bind retainedAddress).isSome,
    ((motionQuery q r).bind pairedAddress).isSome)

private theorem routeCallback_space (K : ℕ) :
    let input := encPair (encQuery K) (encFinite Request)
    ComputableInSpace (fun x => routeCallback x.1 x.2) input (encFinite Callback)
      fun x => (input x).length := by
  intro input
  let en := encQuery K
  let et := encFinite Request
  have subject := budget_comp_linear (guardedSource_inSpace K) (fst en et)
  have outer := budget_comp_linear (optionElim none (retainedAddress_inSpace K)) subject
  have address := budget_comp_linear (optionElim none (pairedAddress_inSpace K))
    (motionQuery_inSpace K)
  let ec := encPair et (encPair encBool encBool)
  have choose : ComputableInSpace chooseCallback ec (encFinite Callback) fun x => (ec x).length :=
    of_finite _
  refine (budget_comp_linear choose
    (budget_prod (snd en et) (budget_prod (budget_optionIsSome outer)
      (budget_optionIsSome address)))).of_enc_eq ?_
  intro x
  unfold routeCallback
  cases guardedSource x.1 <;> cases motionQuery x.1 x.2 <;> rfl

private theorem taggedReply_space :
    ComputableInSpace (Sum.elim (fun _ => none) some : B ⊕ (Bool ⊕ Answer K) → _)
      ei (encOption (encReply K)) fun r => (ei r).length :=
  sumElim (budget_const (encIn := eb) none)
    (budget_optionSome (budget_id (enc := encReply K) (.refl _)))

private def optionalExposure (m walk capacity N K : ℕ) (c : RowAccessClass) (θ : ℝ)
    (b precision : ℕ) : Proc (encOption (encMotionSite m K))
      (OrdinalStack.encRequest capacity) (OrdinalStack.encReply capacity) encBool :=
  let input := encOption (encMotionSite m K)
  let h := budget_id (enc := input) (.refl _)
  let fallback : Context m × Query K := (⟨0, 0, none⟩, .nop)
  let p : Proc input (OrdinalStack.encRequest capacity) (OrdinalStack.encReply capacity) encBool :=
    (outerExposureProc m walk capacity N K c θ b precision).comap (encP' := input)
      (fun x => x.getD fallback) (budget_optionGetD fallback h)
  p.guard false (budget_optionIsSome h)

/-- Decode only the ordinal answer from the callback's base-evaluator reply. -/
def childGuardReply :
    B ⊕ (Bool ⊕ Answer K) → Option ℕ :=
  Sum.elim (fun b => (rowReply b).elim none OrdinalStack.decodeOrdinal) (fun _ => none)

include hreply in
private theorem childGuardReply_space :
    ComputableInSpace (childGuardReply (K := K) rowReply) ei (encOption encNat)
      fun r => (ei r).length := by
  have decode := optionElim (encA := OrdinalStack.encReply capacity) none
    (OrdinalStack.decodeOrdinal_inSpace capacity)
  refine (sumElim (budget_comp_linear decode hreply) (budget_const none)).of_enc_eq ?_
  intro answer
  cases answer <;> rfl

private def childGuardRequest (r : Option TerminalFrame.OrdinalRequest) : Call Q K :=
  .inl (rowCall (.inr (.inl r)))

include hcall in
private theorem childGuardRequest_space :
    let eo := encOption TerminalFrame.encOrdinalRequest
    ComputableInSpace (childGuardRequest (K := K) rowCall) eo er fun r => (eo r).length := by
  intro eo
  have group : ComputableInSpace (fun r => .inr (.inl r)) eo (OrdinalStack.encRequest capacity)
      fun r => (eo r).length :=
    budget_sumInr (budget_sumInl (budget_id (.refl _)))
  exact budget_sumInl (budget_comp_linear hcall group)

/-- The native child guard replays the site and sends its compact single-group
ordinal requests to the base evaluator. Its suspended state is the existing
child ordinal scan's frame. -/
def nativeChildGuard (useRow : OrdinalStack.Request capacity → Q)
    (hUse : ComputableInSpace useRow (OrdinalStack.encRequest capacity) eq
      fun q => (OrdinalStack.encRequest capacity q).length)
    (decodeRow : B → Option (OrdinalStack.Reply capacity))
    (hDecode : ComputableInSpace decodeRow eb (encOption (OrdinalStack.encReply capacity))
      fun b => (eb b).length)
    (p : EstimatorParams) (rounds N depth : ℕ) (hN : 0 < N)
    (hdepth : 20 + 8 * rounds ≤ depth) :
    Proc (encOption (encMotionSite m K)) er ei encBool :=
  let e := encOption (encMotionSite m K)
  let r := encOption TerminalFrame.encOrdinalRequest
  let c := (childOrdinalProc m p.walk capacity N).comap (childOrdinalSite p rounds N depth)
    (childOrdinalSite_inSpace p m K rounds N depth hN hdepth)
  let send := budget_comp_linear (childGuardRequest_space (K := K) useRow hUse) (snd e r)
  let c := c.mapAsk (fun x => childGuardRequest useRow x.2) send
  c.mapAns (childGuardReply decodeRow) (childGuardReply_space decodeRow hDecode)

/-- A run of the native guard agrees with the existing ordinal scan when given
the same replies. With restoring group replies the run leaves the cursor and
catalytic registers in their original state. -/
theorem nativeChildGuard_runsTo (p : EstimatorParams) (rounds N depth : ℕ) (hN : 0 < N)
    (hdepth : 20 + 8 * rounds ≤ depth) (input : Option (Context m × Query K))
    (oracle : Call Q K → S → (B ⊕ (Bool ⊕ Answer K)) × S)
    (read : Option TerminalFrame.OrdinalRequest → S → Option ℕ × S)
    (s : S) (pass : Bool)
    (hread : ∀ r live, (oracle (.inl (rowCall (.inr (.inl r)))) live).map
      (childGuardReply rowReply) id = read r live)
    (hrun : ((childOrdinalProc m p.walk capacity N).script
      (childOrdinalSite p rounds N depth input)).run read s = (pass, s)) :
    let proc := nativeChildGuard rowCall hcall rowReply hreply p rounds N depth hN hdepth
    proc.raw.RunsTo input oracle (proc.start input, none) s (pass, s) := by
  intro proc
  have native := proc.runsTo_raw input oracle s
  suffices h : (proc.script input).run oracle s = (pass, s) by
    rwa [h] at native
  let next (q : Call Q K) (live : S) := (oracle q live).map (childGuardReply rowReply) id
  change ((nativeChildGuard rowCall hcall rowReply hreply p rounds N depth hN hdepth).script
    input).run oracle s = (pass, s)
  rw [nativeChildGuard, Proc.run_mapAns _ _ (oracle := next) (fun _ _ => rfl)]
  change ((((childOrdinalProc m p.walk capacity N).script
      (childOrdinalSite p rounds N depth input)).mapAsk (childGuardRequest rowCall)).run
        next s) = (pass, s)
  rw [Proc.run_mapAsk (childGuardRequest rowCall) _ (oracle := read) hread]
  exact hrun

private theorem nativeChildGuard_charge (p : EstimatorParams) (rounds N depth : ℕ) (hN : 0 < N)
    (hdepth : 20 + 8 * rounds ≤ depth) :
    let proc := nativeChildGuard rowCall hcall rowReply hreply p rounds N depth hN hdepth
    ∃ C : ℕ, ∀ {input : Option (Context m × Query K)} {z : proc.Z} {next : Call Q K},
      proc.Saves input z next →
      ∃ (r : Option TerminalFrame.OrdinalRequest) (f : TerminalFrame) (owner : Context m)
        (q : KeptVisitInput) (lag : ℕ),
        next = .inl (rowCall (.inr (.inl r))) ∧
        childOrdinalSite p rounds N depth input = .inr (f, owner) ∧ owner.query = some q ∧
        lag ≤ f.groupLag ∧
        (r = none ∨ ∃ c, r = some ⟨lag, c⟩ ∧
          ((⟨lag, c⟩ : TerminalFrame.OrdinalRequest).replay q).validCandidate
            m p.walk capacity N = true) ∧
        (proc.enc z).length + 2 * (er next).length + 1 ≤
          C * Cslib.RowCompression.dyadicSlack (groups q.budget) (q.producingGroup - lag) := by
  intro proc
  obtain ⟨C, hC⟩ := childOrdinalProc_saves m p.walk capacity N
  obtain ⟨D, hD⟩ := (childGuardRequest_space (K := K) rowCall hcall).length_le
  refine ⟨(2 * D + 1) * C, ?_⟩
  intro input z next hs
  change ∃ r, (childOrdinalProc m p.walk capacity N).Saves
    (childOrdinalSite p rounds N depth input) z r ∧ next = childGuardRequest rowCall r at hs
  obtain ⟨r, hr, rfl⟩ := hs
  obtain ⟨f, owner, q, hsite, hq, lag, hl, hv, hcost⟩ := hC hr
  refine ⟨r, f, owner, q, lag, rfl, hsite, hq, hl, hv, ?_⟩
  have hlen : 2 * (er (childGuardRequest rowCall r)).length ≤
      (2 * D) * ((encOption TerminalFrame.encOrdinalRequest r).length + 1) := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 (hD r)
  have hpay := Nat.mul_le_mul_left (2 * D + 1) hcost
  rw [← Nat.mul_assoc] at hpay
  change ((childOrdinalProc m p.walk capacity N).enc z).length +
      2 * (er (childGuardRequest rowCall r)).length + 1 ≤ _
  simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul] at hpay hlen ⊢
  omega

private def baseMotionResult (reply : B ⊕ (Bool ⊕ Answer K)) : B ⊕ (Bool ⊕ Answer K) :=
  match reply with
  | .inr (.inr answer) => motion.baseReply answer
  | _ => .inr (.inr none)

private def baseMotionProc : Proc param er ei ei := by
  have translate : ComputableInSpace (baseMotionResult motion) ei ei (fun x => (ei x).length) :=
    (sumElim (budget_const (encIn := eb) (encB := ei) (.inr (.inr none)))
      (sumElim (budget_const (encIn := encBool) (encB := ei) (.inr (.inr none)))
        motion.baseReply_space)).of_enc_eq
        fun x => by rcases x with _ | (_ | _) <;> rfl
  exact Proc.ask (fun x => .inr (.inl x.2.1))
    (fun x => baseMotionResult motion x.2)
    (budget_sumInr (budget_sumInl (snd ep _).fst'))
    (budget_comp_linear translate (snd param ei))

private def controller : base.κ ⊕ Kind → RawProc param er ei ei
  | .inl k =>
    let p := (base.proc k).comap Prod.fst (fst ep _)
    let p := p.mapAnswers (Sum.elim some (fun _ => none)) Sum.inl
      (sumElim (budget_optionSome (budget_id (.refl _))) (budget_const none))
      (budget_sumInl (budget_id (.refl _)))
    p.mapAsk (Sum.inl ∘ Prod.snd) (budget_sumInl (snd _ _))
  | .inr .guarded =>
    let p := (rawProc K).comap (fun x => x.2.1) (snd ep _).fst'
    let p := p.mapAnswers (Sum.elim (fun _ => none) some) (Sum.inr ∘ Sum.inr)
      taggedReply_space (budget_sumInr (budget_sumInr (budget_id (.refl _))))
    let address := (fst param (encFinite Request)).snd'.fst'
    let tag := snd param (encFinite Request)
    let route := budget_comp_linear (routeCallback_space K) (budget_prod address tag)
    p.mapAsk (fun x => .inr (.inr (routeCallback x.1.2.1 x.2)))
      (budget_sumInr (budget_sumInr route))
  | .inr .exposure =>
    let p := (optionalExposure m walk capacity N K classify θ b precision).raw.comap
      (fun x => x.2.2) (snd ep _).snd'
    let p := p.mapAnswers (Sum.elim rowReply (fun _ => none)) (Sum.inr ∘ Sum.inl)
      (sumElim hreply (budget_const none)) (budget_sumInr (budget_sumInl (budget_id (.refl _))))
    let send := budget_comp_linear hcall (snd param (OrdinalStack.encRequest capacity))
    p.mapAsk (fun x => .inl (rowCall x.2)) (budget_sumInl send)
  | .inr .childGuard =>
    let p := childGuard.comap (fun x => x.2.2) (snd ep _).snd'
    p.mapAnswers some (Sum.inr ∘ Sum.inl) (budget_optionSome (budget_id (.refl _)))
      (budget_sumInr (budget_sumInl (budget_id (.refl _))))
  | .inr .motion =>
    let p := motion.paired.comap (fun x => x.2.2) (snd ep _).snd'
    p.mapAnswers some (Sum.inr ∘ Sum.inr) (budget_optionSome (budget_id (.refl _)))
      (budget_sumInr (budget_sumInr (budget_id (.refl _))))
  | .inr .baseMotion => (baseMotionProc (ep := ep) motion).raw

local notation "ctrl" => controller base rowCall hcall rowReply hreply motion childGuard
  walk N classify θ b precision

private abbrev Saved := Option (Σ k, (ctrl k).Z)

local notation "saved" => Saved base rowCall hcall rowReply hreply motion childGuard
  walk N classify θ b precision

private abbrev encSaved : saved ↪ List Bool :=
  let _ := base.finite
  encOption (encSigma (encFinite (base.κ ⊕ Kind)) fun k => (ctrl k).enc)

local notation "ez" => encSaved base rowCall hcall rowReply hreply motion childGuard
  walk N classify θ b precision

local notation "trace" => Call Q K × List (Call Q K × saved)
local notation "encTrace" => ProcSystem.encRequestStack er ez

private def scopeFrame (r : ForwardTerminal.Request capacity) : base.Frame :=
  (rowCall (.inr (.inr (.inl (.inl r)))), none)

private def scopeWaiting (q : Query K) : List base.Frame :=
  let origin := ((guardedSource q).map childOrdinalScope).getD []
  (TerminalFrame.scopeRequests capacity m origin).map (scopeFrame base rowCall)

include hcall in
private theorem scopeWaiting_space :
    ComputableInSpace (scopeWaiting (K := K) (m := m) base rowCall) (encQuery K)
      (encList base.encFrame) fun q => (encQuery K q).length := by
  let e := ForwardTerminal.encRequest capacity
  let out := encList base.encFrame
  have hr : ComputableInSpace (fun r => .inr (.inr (.inl (.inl r)))) e
      (OrdinalStack.encRequest capacity) fun r => (e r).length :=
    budget_sumInr (budget_sumInr (budget_sumInl (budget_sumInl (budget_id (.refl _)))))
  have hf : ComputableInSpace (scopeFrame base rowCall) e base.encFrame fun r => (e r).length :=
    budget_prod (budget_comp_linear hcall hr) (budget_const none)
  obtain ⟨C, hC⟩ := hf.length_le
  have hstep : ComputableInSpace
      (fun x : List base.Frame × ForwardTerminal.Request capacity => scopeFrame base rowCall x.2 ::
        x.1) (encPair out e) out fun x => (encPair out e x).length :=
    budget_cons (budget_comp_linear hf (snd out e)) (fst out e)
  have hg (r : ForwardTerminal.Request capacity) (tail : List base.Frame) :
      (out (scopeFrame base rowCall r :: tail)).length ≤
        (out tail).length + (2 * C + 1) * ((e r).length + 1) := by
    have hc : 2 * (base.encFrame (scopeFrame base rowCall r)).length ≤
        2 * C * ((e r).length + 1) := by
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 (hC r)
    simp only [out, encList_cons, List.length_append, length_frame, Nat.add_mul, Nat.one_mul]
    omega
  have hscope := budget_optionGetD [] (budget_comp_linear
    (optionElim (encA := encNode K) (encE := encOption (encList encTerminalFrame)) none
      (budget_optionSome (childOrdinalScope_inSpace K))) (guardedSource_inSpace K))
  have hs := budget_comp_linear (TerminalFrame.scopeRequests_inSpace capacity m) hscope
  refine (budget_foldr hstep hg hs (budget_const [])).of_enc_eq ?_
  intro q
  have hfold (frames : List (ForwardTerminal.Request capacity)) :
      frames.foldr (fun r tail => scopeFrame base rowCall r :: tail) [] =
        frames.map (scopeFrame base rowCall) := by
    induction frames with
    | nil => rfl
    | cons r frames ih => simp only [List.foldr_cons, List.map_cons, ih]
  unfold scopeWaiting
  rw [hfold]
  cases guardedSource q <;> rfl

-- The first list is the scope proposed by the next older source frame. Only
-- the adjacent child-guard frame can move it into the replay list.
private def waitingStep (q : Call Q K) (acc : List base.Frame × List base.Frame) :
    List base.Frame × List base.Frame :=
  match q with
  | .inl r => ([], (r, none) :: acc.2)
  | .inr (.inl source) => (scopeWaiting (m := m) base rowCall source, acc.2)
  | .inr (.inr .guard) => ([], acc.1 ++ acc.2)
  | .inr (.inr _) => ([], acc.2)

include hcall in
private theorem waitingStep_space :
    let ef := encList base.encFrame
    let ea := encPair ef ef
    ComputableInSpace (fun x => waitingStep (m := m) base rowCall x.2 x.1) (encPair ea er) ea
      fun x => (encPair ea er x).length := by
  intro ef ea
  have hbase := budget_prod (budget_const (encB := ef) [])
    (budget_cons (budget_prod (snd ea eq) (budget_const none)) (fst ea eq).snd')
  have hquery := budget_prod
    (budget_comp_linear (scopeWaiting_space (K := K) (m := m) base rowCall hcall)
      (snd ea (encQuery K))) (fst ea (encQuery K)).snd'
  let et := encFinite Callback
  let acc := fst ea et
  have happend := (acc.fst'.append acc.snd' (fun x => encList_append _ x.1.1 x.1.2)).weaken
    (.add (.refl _) (.refl _))
  have keep : ComputableInSpace (fun x : (List base.Frame × List base.Frame) × Callback =>
      match x.2 with | .guard => true | _ => false) (encPair ea et) encBool
      fun x => (encPair ea et x).length :=
    budget_comp_linear (of_finite (encB := encBool)
      (fun r : Callback => match r with | .guard => true | _ => false)) (snd ea et)
  have htag := budget_prod (budget_const (encB := ef) [])
    (budget_ite keep happend acc.snd')
  refine (sumElimSnd hbase (sumElimSnd hquery htag)).of_enc_eq ?_
  rintro ⟨acc, r | (q | tag)⟩
  · rfl
  · rfl
  · cases tag <;> rfl

private def projectedWaiting (waiting : List (Call Q K × saved)) : List base.Frame :=
  (waiting.foldr (fun f => waitingStep (m := m) base rowCall f.1) ([], [])).2

private theorem projectedWaiting_space :
    let input := encList (encPair er ez)
    ComputableInSpace
      (projectedWaiting (m := m) base rowCall hcall rowReply hreply motion childGuard
        walk N classify θ b precision) input (encList base.encFrame)
      fun x => (input x).length := by
  intro input
  let ef := encList base.encFrame
  let ea := encPair ef ef
  let ed := encPair er ez
  have hs := budget_comp_linear (waitingStep_space (m := m) base rowCall hcall)
    (budget_prod (fst ea ed) (snd ea ed).fst')
  obtain ⟨C, hC⟩ := (scopeWaiting_space (K := K) (m := m) base rowCall hcall).length_le
  have hg (f : Call Q K × saved) (acc : List base.Frame × List base.Frame) :
      (ea (waitingStep (m := m) base rowCall f.1 acc)).length ≤
        (ea acc).length + (2 * C + 8) * ((ed f).length + 1) := by
    obtain ⟨request, z⟩ := f
    have hlen := length_le_encPair_left er ez (request, z)
    rcases request with r | (q | tag)
    · change (eq r).length + 1 ≤ (ed (.inl r, z)).length at hlen
      simp only [waitingStep, ea, ef, length_encPair, encList_nil, List.length_nil,
        encList_cons, List.length_append, length_frame, ProcSystem.encFrame, encOption_none,
        Nat.add_mul]
      omega
    · change (encQuery K q).length + 2 ≤ (ed (.inr (.inl q), z)).length at hlen
      have hquery : 2 * (ef (scopeWaiting (m := m) base rowCall q)).length ≤
          2 * C * ((encQuery K q).length + 1) := by
        simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 (hC q)
      have hcharge := Nat.mul_le_mul_left (2 * C)
        (show (encQuery K q).length + 1 ≤ (ed (.inr (.inl q), z)).length + 1 by omega)
      simp only [waitingStep, ea, ef, length_encPair, Nat.add_mul]
      change 2 * ((encList base.encFrame) (scopeWaiting (m := m) base rowCall q)).length ≤ _
        at hquery
      omega
    · cases tag <;>
        simp only [waitingStep, ea, ef, length_encPair, encList_nil, List.length_nil,
          encList_append, List.length_append, Nat.add_mul] <;> omega
  exact (budget_foldr hs hg (budget_id (.refl _)) (budget_const ([], []))).snd'

private def baseTrace (x : trace) : Q × List base.Frame :=
  ((basePart x.1).getD idle, projectedWaiting (m := m) base rowCall hcall rowReply hreply motion
    childGuard walk N classify θ b precision x.2)

local notation "project" => baseTrace (m := m) base idle rowCall hcall rowReply hreply motion
  childGuard walk N classify θ b precision

private theorem baseTrace_space :
    ComputableInSpace (baseTrace (m := m) base idle rowCall hcall rowReply hreply motion
      childGuard walk N classify θ b precision) encTrace
      (ProcSystem.encRequestStack eq (encOption base.encZ))
      fun x => (encTrace x).length := by
  let ef := encList (encPair er ez)
  have active := budget_optionGetD idle (budget_comp_linear basePart_space (fst er ef))
  have waiting := budget_comp_linear
    (projectedWaiting_space (m := m) base rowCall hcall rowReply hreply motion childGuard
      walk N classify θ b precision) (snd er ef)
  exact budget_prod active waiting

/-- Recover the original query for either guard and the underlying query for a move. -/
@[expose] def callbackQuery (parent : Query K) (tag : Callback) : Option (Query K) :=
  match tag with
  | .exposure | .guard => some parent
  | _ => motionQuery parent tag.request

private theorem callbackQuery_space :
    ComputableInSpace (fun x : Query K × Callback => callbackQuery x.1 x.2)
      (encPair (encQuery K) (encFinite Callback)) (encOption (encQuery K))
      fun x => (encPair (encQuery K) (encFinite Callback) x).length := by
  let en := encQuery K
  let tag := encFinite Callback
  let et := encFinite Request
  have guard := budget_comp_linear (of_finite (encB := encBool)
    (fun r : Callback => match r with | .exposure | .guard => true | _ => false)) (snd en tag)
  have move := budget_comp_linear (of_finite (encB := et) Callback.request) (snd en tag)
  refine (budget_ite guard (budget_optionSome (fst en tag))
    (budget_comp_linear (motionQuery_inSpace K) (budget_prod (fst en tag) move))).of_enc_eq ?_
  rintro ⟨q, r⟩
  cases r <;> rfl

private def callback (x : trace) : Option (Query K) := do
  let tag ← tagPart x.1
  let q ← entryPart (x.2.headD (.inl idle, none)).1
  callbackQuery q tag

private theorem callback_space :
    ComputableInSpace (callback base idle rowCall hcall rowReply hreply motion childGuard
      walk N classify θ b precision) encTrace (encOption (encQuery K))
      fun x => (encTrace x).length := by
  let et := encFinite Callback
  let en := encQuery K
  let ef := encPair er ez
  let el := encList ef
  have htag := budget_comp_linear tagPart_space (fst er el)
  have hhead := (budget_headD (.inl idle, none) (snd er el)).fst'
  have hquery := budget_comp_linear entryPart_space hhead
  have hboth := optionElimSnd (budget_const (encIn := et) none)
    (budget_comp_linear (callbackQuery_space (K := K))
      (budget_prod (snd et en) (fst et en)))
  have h := optionElimSnd (budget_const (encIn := encOption en) none)
    (budget_comp_linear hboth (budget_prod (snd (encOption en) et) (fst (encOption en) et)))
  exact (budget_comp_linear h (budget_prod hquery htag)).of_enc_eq fun x => by
    unfold callback
    cases tagPart x.1 <;> cases entryPart (x.2.headD (.inl idle, none)).1 <;> rfl

private def activeQuery : Call Q K → Query K
  | .inl q => (motion.baseQuery q).getD .nop
  | .inr (.inl q) => q
  | .inr (.inr _) => .nop

private theorem activeQuery_space :
    ComputableInSpace (activeQuery motion) er (encQuery K) fun q => (er q).length :=
  (sumElim (budget_optionGetD .nop motion.baseQuery_space)
    (sumElim (budget_id (enc := encQuery K) (.refl _))
      (budget_const (encIn := encFinite Callback) .nop))).of_enc_eq
        fun q => by rcases q with q | (q | tag) <;> rfl

private def parameters (x : trace × α) :=
  let p := base.par (project x.1, x.2)
  let callback := (callback base idle rowCall hcall rowReply hreply motion childGuard
    walk N classify θ b precision x.1).map fun q => (rowContext p, q)
  (p, activeQuery motion x.1.1, callback)

include hcontext in
private theorem parameters_space :
    ComputableInSpace (parameters base idle rowContext rowCall hcall rowReply hreply motion
      childGuard walk N classify θ b precision) (encPair encTrace ea) param
      fun x => (encTrace x.1).length + (ea x.2).length.log2 := by
  let budget := fun x : trace × α => (encTrace x.1).length + (ea x.2).length.log2
  have covered : CoversContext encTrace ea budget := .refl _
  have logBound : (fun x => (ea x.2).length.log2) ≼ budget := .of_le fun _ => Nat.le_add_left _ _
  have regs := budget_registers covered
  have p := budget_let (S := fun a => (ea a).length.log2)
    (budget_comp_linear (baseTrace_space base idle rowCall hcall rowReply hreply motion
      childGuard walk N classify θ b precision) regs) base.par_space covered logBound
  have entry := budget_comp_linear (activeQuery_space motion) regs.fst'
  have q := budget_comp_linear (callback_space base idle rowCall hcall rowReply hreply motion
    childGuard walk N classify θ b precision) regs
  have h := optionElimSnd (budget_const (encIn := encContext (m := m)) none)
    (budget_optionSome (budget_id (enc := encMotionSite m K) (.refl _)))
  have hcallback := budget_comp_linear h (budget_prod (budget_comp_linear hcontext p) q)
  exact (budget_prod p (budget_prod entry hcallback)).of_enc_eq fun x => by
    unfold parameters
    cases callback base idle rowCall hcall rowReply hreply motion childGuard
      walk N classify θ b precision x.1 <;> rfl

private def leaf (x : (trace × S) × α) : (B ⊕ (Bool ⊕ Answer K)) × S :=
  match x.1.1.1 with
  | .inl _ => (base.leaf ((project x.1.1, x.1.2), x.2)).map Sum.inl id
  | .inr (.inr tag) =>
    if tag.isLocal then
      let (_, _, site) := parameters base idle rowContext rowCall hcall rowReply hreply motion
        childGuard walk N classify θ b precision (x.1.1, x.2)
      (motion.localStep ((site, x.1.2), x.2)).map (Sum.inr ∘ Sum.inr) id
    else (.inr (.inr none), x.1.2)
  | .inr (.inl _) => (.inr (.inr none), x.1.2)

include hcontext in
private theorem leaf_space :
    let input := encPair encTrace es
    ComputableInSpace (leaf base idle rowContext rowCall hcall rowReply hreply motion childGuard
      walk N classify θ b precision) (encPair input ea) (encPair ei es)
      fun x => (input x.1).length + (ea x.2).length.log2 := by
  intro input
  let budget := fun x : (trace × S) × α => (input x.1).length + (ea x.2).length.log2
  have covered : CoversContext input ea budget := .refl _
  have logBound : (fun x => (ea x.2).length.log2) ≼ budget := .of_le fun _ => Nat.le_add_left _ _
  have regs := budget_registers covered
  have call := budget_comp_linear (baseTrace_space base idle rowCall hcall rowReply hreply motion
    childGuard walk N classify θ b precision) regs.fst'
  have reply := budget_let (S := fun a => (ea a).length.log2) (budget_prod call regs.snd')
    base.leaf_space covered logBound
  have chosen := budget_optionIsSome (budget_comp_linear basePart_space regs.fst'.fst')
  have tag := budget_optionGetD .exposure (budget_comp_linear tagPart_space regs.fst'.fst')
  have isLocal := budget_comp_linear (of_finite (encB := encBool) Callback.isLocal) tag
  have params := budget_let (S := fun a => (ea a).length.log2) regs.fst'
    (parameters_space base idle rowContext hcontext rowCall hcall rowReply hreply motion
      childGuard walk N classify θ b precision) covered logBound
  have localReply := budget_let (S := fun a => (ea a).length.log2)
    (budget_prod params.snd'.snd' regs.snd') motion.local_space covered logBound
  have reject := budget_prod (budget_const (encB := ei) (.inr (.inr none))) regs.snd'
  refine (budget_ite chosen (budget_prod (budget_sumInl reply.fst') reply.snd')
    (budget_ite isLocal (budget_prod (budget_sumInr (budget_sumInr localReply.fst'))
      localReply.snd') reject)).of_enc_eq ?_
  rintro ⟨⟨⟨q, _⟩, _⟩, _⟩
  rcases q with _ | (_ | tag)
  · rfl
  · rfl
  · cases tag <;> rfl

/-- Add guarded source motion to an estimator evaluator. Each callback reads only the
active tag and its immediate waiting query. Base replay keeps the original request order
and inserts terminal scopes at waiting child guards. Exposure uses the same base stack. -/
def system : ProcSystem ea param er ei es where
  κ := base.κ ⊕ Kind
  finite := let _ := base.finite; inferInstance
  kind := kind base motion
  proc := ctrl
  par := parameters base idle rowContext rowCall hcall rowReply hreply motion childGuard
    walk N classify θ b precision
  leaf := leaf base idle rowContext rowCall hcall rowReply hreply motion childGuard
    walk N classify θ b precision
  kind_space := kind_space base motion
  par_space := parameters_space base idle rowContext hcontext rowCall hcall rowReply hreply motion
    childGuard walk N classify θ b precision
  leaf_space := leaf_space base idle rowContext hcontext rowCall hcall rowReply hreply motion
    childGuard walk N classify θ b precision

local notation "sys" => system base idle rowContext hcontext rowCall hcall rowReply hreply motion
  childGuard walk N classify θ b precision

/-- Project the waiting frames and the child scopes into ordinary row requests.
The saved local procedure states supply no replay registers. -/
def baseWaiting (waiting : List (sys).Frame) : List base.Frame :=
  projectedWaiting (m := m) base rowCall hcall rowReply hreply motion childGuard
    walk N classify θ b precision waiting

/-- The guarded query's scope is inserted immediately above its older callers
while the child guard is suspended. The other callbacks keep the older replay. -/
theorem baseWaiting_callback (q : Query K) (tag : Callback)
    (guardState sourceState : Option (Σ k, ((sys).proc k).Z)) (older : List (sys).Frame) :
    let replay := baseWaiting base idle rowContext hcontext rowCall hcall rowReply hreply motion
      childGuard walk N classify θ b precision
    let origin := ((guardedSource q).map childOrdinalScope).getD []
    let requests := (TerminalFrame.scopeRequests capacity m origin).map
      fun r => (rowCall (.inr (.inr (.inl (.inl r)))), none)
    replay ((.inr (.inr tag), guardState) :: (.inr (.inl q), sourceState) :: older) =
      (match tag with | .guard => requests | _ => []) ++ replay older := by
  cases tag <;> rfl

/-- The scored motion bridge is an ordinary waiting request for base replay. -/
theorem baseWaiting_base (q : Q) (z : Option (Σ k, ((sys).proc k).Z))
    (older : List (sys).Frame) :
    let replay := baseWaiting base idle rowContext hcontext rowCall hcall rowReply hreply motion
      childGuard walk N classify θ b precision
    replay ((.inl q, z) :: older) = (q, none) :: replay older := by rfl

/-- The base evaluator sees its original parameters after projecting the waiting
requests. No local guarded-motion state is used by base replay. -/
theorem base_parameters (q : Q) (waiting : List (sys).Frame) (a : α) :
    ((sys).par ((.inl q, waiting), a)).1 =
      base.par ((q, baseWaiting base idle rowContext hcontext rowCall hcall rowReply hreply
        motion childGuard walk N classify θ b precision waiting), a) := by rfl

/-- A base leaf uses the projected waiting requests and the original shared state. -/
theorem base_leaf (q : Q) (waiting : List (sys).Frame) (a : α) (s : S) :
    (sys).leaf ((((.inl q, waiting), s), a)) =
      (base.leaf (((q, baseWaiting base idle rowContext hcontext rowCall hcall rowReply hreply
        motion childGuard walk N classify θ b precision waiting), s), a)).map Sum.inl id := by rfl

/-- A callback uses the immediate waiting source query. Motion and undo both obtain
their row from the base replay, just as the outer exposure test does. -/
theorem callback_parameters (q : Query K) (r : Callback)
    (z : Option (Σ k, ((sys).proc k).Z)) (waiting : List (sys).Frame) (a : α) :
    let root := rowContext (base.par ((idle, baseWaiting base idle rowContext hcontext rowCall
      hcall rowReply hreply motion childGuard walk N classify θ b precision waiting), a))
    (fun (_, _, callback) => callback)
      ((sys).par ((.inr (.inr r), (.inr (.inl q), z) :: waiting), a)) =
        (callbackQuery q r).map (root, ·) := by rfl

/-- The guarded query routes a local edge to the leaf and replays its exact
address. This includes undo, whose address is the reconstructed forward edge. -/
theorem routeCallback_local {q q' : Query K} {r : Request}
    (hr : motionQuery q r = some q') (hlocal : pairedAddress q' = none) :
    (routeCallback q r).isLocal = true ∧ callbackQuery q (routeCallback q r) = some q' := by
  have hp : (motionQuery q r).bind pairedAddress = none := by
    rw [hr]
    exact hlocal
  cases r with
  | guard => simp [motionQuery] at hr
  | move | undo =>
    simpa [routeCallback, chooseCallback, hp, callbackQuery, Callback.request, Callback.isLocal]
      using hr

/-- A local tag runs directly from the immediate waiting query. Its fuel has
no recursive child charge. -/
theorem localMotion_calls (q : Query K) (tag : Callback) (h : tag.isLocal = true)
    (z : Option (Σ k, ((sys).proc k).Z)) (waiting : List (sys).Frame)
    (a : α) (s : S) (W fuel : ℕ) :
    let entry : Call Q K := .inr (.inr tag)
    let stack := ((.inr (.inl q), z) : (sys).Frame) :: waiting
    let site := (fun (_, _, site) => site) ((sys).par ((entry, stack), a))
    ((sys).encFrame (entry, none)).length ≤ W → (es s).length ≤ W →
    Calls (sys).body (sys).encFrame es a W stack (((entry, none), none), s) fuel
      ((motion.localStep ((site, s), a)).map (Sum.inr ∘ Sum.inr) id) := by
  intro entry stack site hentry hs
  have hkind : (sys).kind entry = none := by
    cases tag <;> first | rfl | cases h
  have hleaf : (sys).leaf (((entry, stack), s), a) =
      (motion.localStep ((site, s), a)).map (Sum.inr ∘ Sum.inr) id := by
    cases tag <;> first | rfl | cases h
  rw [← hleaf]
  exact ProcSystem.calls_leaf hkind hentry hs

/-- The outer guard replays the original motion query rather than an undo query. -/
theorem exposure_parameters (q : Query K) (z : Option (Σ k, ((sys).proc k).Z))
    (waiting : List (sys).Frame) (a : α) :
    let root := rowContext (base.par ((idle, baseWaiting base idle rowContext hcontext rowCall
      hcall rowReply hreply motion childGuard walk N classify θ b precision waiting), a))
    (fun (_, _, callback) => callback)
      ((sys).par ((.inr (.inr .exposure), (.inr (.inl q), z) :: waiting), a)) = some (root, q) :=
  by rfl

/-- A tag entered without a waiting source query cannot recover a row or an address. -/
theorem unowned_parameters (r : Callback) (a : α) :
    (fun (_, _, callback) => callback) ((sys).par ((.inr (.inr r), []), a)) = none := by
  cases r <;> rfl

/-- The guarded entry's tag in the assembled evaluator. -/
def guardedKind : (sys).κ := by exact Sum.inr Kind.guarded

/-- The outer checker tag in the assembled evaluator. -/
def exposureKind : (sys).κ := by exact Sum.inr Kind.exposure

/-- The child-ordinal checker tag in the assembled evaluator. -/
def childGuardKind : (sys).κ := by exact Sum.inr Kind.childGuard

local notation "gkind" => guardedKind base idle rowContext hcontext rowCall hcall rowReply hreply
  motion childGuard walk N classify θ b precision
local notation "ekind" => exposureKind base idle rowContext hcontext rowCall hcall rowReply hreply
  motion childGuard walk N classify θ b precision

/-- The original query selects the guarded controller. -/
theorem guarded_kind (q : Query K) : (sys).kind (.inr (.inl q)) = some gkind := by rfl

/-- The outer exposure tag selects the exposure procedure. -/
theorem exposure_kind : (sys).kind (.inr (.inr .exposure)) = some ekind := by rfl

/-- The active guarded query is supplied directly to its controller. -/
theorem guarded_parameters (q : Query K) (waiting : List (sys).Frame) (a : α) :
    (fun (_, query, _) => query) ((sys).par ((.inr (.inl q), waiting), a)) = q := by rfl

/-- Interpret the added tags by the corresponding guarded-motion replies. -/
def guardedOracle (model : Request → S → (Bool ⊕ Answer K) × S) :
    Call Q K → S → (B ⊕ (Bool ⊕ Answer K)) × S
  | .inr (.inr r), s => (model (r.request) s).map .inr id
  | _, s => (.inr (.inr none), s)

private theorem routeCallback_request (q : Query K) (r : Request) :
    (routeCallback q r).request = r := by
  cases ho : ((guardedSource q).bind retainedAddress).isSome <;>
    cases hp : ((motionQuery q r).bind pairedAddress).isSome <;>
    cases r <;> simp [routeCallback, chooseCallback, Callback.request, ho, hp]

/-- The guarded entry follows the local motion controller with finite callback tags. -/
theorem guarded_runsTo (q : Query K) (waiting : List (sys).Frame) (a : α)
    (model : Request → S → (Bool ⊕ Answer K) × S) (s : S) (out : Answer K × S) :
    let p := rawProc K
    let params := (sys).par ((.inr (.inl q), waiting), a)
    let run := (sys).proc gkind
    p.RunsTo q model (p.start q, none) s out →
    run.RunsTo params (guardedOracle model) (run.start params, none) s (out.map
      (Sum.inr ∘ Sum.inr) id) := by
  intro p params run h
  have hq : params.2.1 = q := rfl
  have hread (r : Request) (s : S) :
      guardedOracle (Q := Q) (B := B) model (.inr (.inr (routeCallback params.2.1 r))) s =
        (model r s).map Sum.inr id := by
    rw [guardedOracle, routeCallback_request]
  let input := encPair (encQuery K) (encOption (encMotionSite m K))
  have hrun : p.RunsTo params.2.1 model (p.start params.2.1, none) s out := by
    rw [hq]
    exact h
  have hp := RawProc.RunsTo.comap (x' := params) ((snd ep input).fst') hrun
  let tagged : Request → S → (B ⊕ (Bool ⊕ Answer K)) × S :=
    fun r s => (model r s).map Sum.inr id
  have hencode := budget_sumInr (encB := eb) (budget_sumInr (encB := encBool)
    (budget_id (enc := encAnswer K) (.refl _)))
  let prepared : RawProc param (encFinite Request) (encReply K) (encAnswer K) :=
    p.comap (fun x => x.2.1) (snd ep input).fst'
  have rp := RawProc.RunsTo.mapAnswers (p := prepared) (oracle' := tagged)
    (decode := Sum.elim (fun _ => none) some) (encode := Sum.inr ∘ Sum.inr)
    (hdecode := taggedReply_space (eb := eb) (K := K)) (hencode := hencode)
    (c := (p.start params.2.1, none)) hp (by
      intro r live
      dsimp only [tagged]
      rcases model r live with ⟨_, _⟩
      exact ⟨rfl, rfl⟩)
  let address := (fst param (encFinite Request)).snd'.fst'
  let tag := snd param (encFinite Request)
  let route := budget_comp_linear (routeCallback_space K) (budget_prod address tag)
  apply RawProc.RunsTo.mapAsk (budget_sumInr (encB := eq)
    (budget_sumInr (encB := encQuery K) route))
  have horacle : (fun r => guardedOracle (Q := Q) (B := B) model
      (.inr (.inr (routeCallback params.2.1 r)))) = tagged := by
    funext r live
    exact hread r live
  rw [← horacle] at rp
  rcases out with ⟨v, t⟩
  exact rp

/-- The guarded entry suspends with its original query, finite phase and finite
callback tag. The encoded frame includes the common evaluator's framing bits. -/
theorem guarded_charge :
    let evaluator := sys
    let _ := evaluator.finite
    ∃ C : ℕ, ∀ {q : Query K} {waiting : List evaluator.Frame} {a : α}
      {z : (evaluator.proc gkind).Z} {req : Call Q K},
      (evaluator.proc gkind).Saves (evaluator.par ((.inr (.inl q), waiting), a)) z req →
        ∃ tag : Callback, req = .inr (.inr tag) ∧
          (evaluator.encFrame (.inr (.inl q), some ⟨gkind, z⟩)).length + 1 +
            2 * (er req).length ≤ 2 * (er (.inr (.inl q))).length + C := by
  intro evaluator inst
  obtain ⟨C, hC⟩ := rawProc_charge K
  refine ⟨C + 2 * Nat.card evaluator.κ + 2 * Nat.card Callback + 8, ?_⟩
  intro q waiting a z req hs
  let p := rawProc K
  let params := evaluator.par ((.inr (.inl q), waiting), a)
  change ∃ r, p.Saves params.2.1 z r ∧ req = .inr (.inr (routeCallback params.2.1 r)) at hs
  obtain ⟨r, _, rfl⟩ := hs
  let tag := routeCallback params.2.1 r
  refine ⟨tag, rfl, ?_⟩
  rw [evaluator.length_encFrame_some]
  have hz : (p.enc z).length ≤ C := by
    have hb : (p.enc z).length + (encFinite Request r).length + 1 ≤ C := hC z r
    omega
  have hk : (encFinite evaluator.κ gkind).length ≤ Nat.card evaluator.κ :=
    (length_encFinite_lt gkind).le
  have htag : (encFinite Callback tag).length ≤ Nat.card Callback :=
    (length_encFinite_lt tag).le
  change 2 * (er (.inr (.inl q))).length + 2 * (encFinite evaluator.κ gkind).length +
      (p.enc z).length + 3 + 1 + 2 * (er (.inr (.inr tag))).length ≤ _
  simp only [encCall, encSum_inr, List.length_cons]
  omega

/-- Execute the guarded query from restoring guard and motion callbacks on the same
stack. The invariant can relate the live cursor and catalytic state throughout motion. -/
theorem guarded_calls :
    let evaluator := sys
    ∃ C : ℕ, ∀ (q : Query K) (waiting : List evaluator.Frame) (a : α)
      (model : Request → S → (Bool ⊕ Answer K) × S) (s : S) (out : Answer K × S)
      (fuel W : ℕ) (Inv : S → Prop),
      let entry : Call Q K := .inr (.inl q)
      let allowance := 2 * (er entry).length + C + fuel
      let p := rawProc K
      (evaluator.encFrame (entry, none)).length ≤ W → allowance ≤ W →
      (∀ s, Inv s → (es s).length ≤ W) → Inv s →
      p.RunsTo q model (p.start q, none) s out →
      (∀ z tag live, (evaluator.proc gkind).Saves (evaluator.par ((entry, waiting), a)) z
          (.inr (.inr tag)) → Inv live →
        Inv ((model (tag.request) live).2) ∧
          Calls evaluator.body evaluator.encFrame es a W ((entry, some ⟨gkind, z⟩) :: waiting)
            (((.inr (.inr tag), none), none), live) fuel
              (guardedOracle (Q := Q) model (.inr (.inr tag)) live)) →
      Calls evaluator.body evaluator.encFrame es a W waiting (((entry, none), none), s)
        allowance (out.map (Sum.inr ∘ Sum.inr) id) := by
  intro evaluator
  obtain ⟨C, hC⟩ := guarded_charge base idle rowContext hcontext rowCall hcall rowReply hreply
    motion childGuard walk N classify θ b precision
  refine ⟨C, ?_⟩
  intro q waiting a model s out fuel W Inv entry allowance p hentry hW hS hs hrun hchild
  have native := guarded_runsTo base idle rowContext hcontext rowCall hcall rowReply hreply motion
    childGuard walk N classify θ b precision q waiting a model s out hrun
  apply evaluator.calls_raw (Inv := Inv) (oracle := guardedOracle model) (AnswerOk := fun _ => True)
    (guarded_kind base idle rowContext hcontext rowCall hcall rowReply hreply motion childGuard
      walk N classify θ b precision q) rfl native hentry ?_ hS ?_ hs trivial
  · intro z req hsave
    obtain ⟨_, _, hcost⟩ := hC hsave
    change (evaluator.encFrame (entry, some ⟨gkind, z⟩)).length + 1 + 2 * (er req).length ≤
      2 * (er entry).length + C at hcost
    change 2 * (er entry).length + C + fuel ≤ W at hW
    change (evaluator.encFrame (entry, some ⟨gkind, z⟩)).length ≤ W
    omega
  · intro z req live hsave hlive
    obtain ⟨tag, rfl, hcost⟩ := hC hsave
    obtain ⟨hinv, hrun⟩ := hchild z tag live hsave hlive
    refine ⟨?_, fuel, ?_, hrun⟩
    · exact hinv
    · change (evaluator.encFrame (entry, some ⟨gkind, z⟩)).length + 1 +
          2 * (er (.inr (.inr tag))).length ≤ 2 * (er entry).length + C at hcost
      change (evaluator.encFrame (entry, some ⟨gkind, z⟩)).length + 1 + fuel ≤
        2 * (er entry).length + C + fuel
      omega

/-- The scored motion adapter's kind on the guarded evaluator. -/
def baseMotionKind : (sys).κ := by exact Sum.inr Kind.baseMotion

local notation "bkind" => baseMotionKind base idle rowContext hcontext rowCall hcall rowReply hreply
  motion childGuard walk N classify θ b precision

/-- A decoded scored request selects the motion adapter instead of the base
dispatcher. Other score and row requests still use that dispatcher. -/
theorem baseMotion_kind {q : Q} {r : Query K} (h : motion.baseQuery q = some r) :
    (sys).kind (.inl q) = some bkind := by
  change (if (motion.baseQuery q).isSome then some bkind else (base.kind q).map .inl) = _
  rw [h]
  rfl

/-- The scored bridge saves the incoming request and the initial unit phase. -/
def baseMotionFrame (q : Q) (waiting : List (sys).Frame) (a : α) : (sys).Frame :=
  let entry : Call Q K := .inl q
  (entry, some ⟨bkind, ((sys).proc bkind).start ((sys).par ((entry, waiting), a))⟩)

local notation "bridgeFrame" q:arg l:arg a:arg =>
  baseMotionFrame base idle rowContext hcontext rowCall hcall rowReply hreply motion
    childGuard walk N classify θ b precision q l a

/-- The adapter saves no registers beyond the encoded request and its unit
phase. This bound includes the delimiter and the encoded guarded child. -/
theorem baseMotion_charge :
    let evaluator := sys
    let _ := evaluator.finite
    ∃ C : ℕ, ∀ {q : Q} {r : Query K} (waiting : List evaluator.Frame) (a : α),
      motion.baseQuery q = some r →
      (evaluator.encFrame (bridgeFrame q waiting a)).length + 1 +
        2 * (er (.inr (.inl r))).length ≤ C * ((er (.inl q)).length + 1) := by
  intro evaluator inst
  obtain ⟨D, hD⟩ := motion.baseQuery_space.length_le
  let overhead := 2 * Nat.card evaluator.κ + 8
  refine ⟨2 * D + 2 + overhead, ?_⟩
  intro q r waiting a h
  have hr := hD q
  change ((encOption (encQuery K)) (motion.baseQuery q)).length ≤ D * ((eq q).length + 1) at hr
  rw [h, encOption_some, List.length_cons] at hr
  have hk : (encFinite evaluator.κ bkind).length ≤ Nat.card evaluator.κ :=
    (length_encFinite_lt bkind).le
  let L := (er (.inl q)).length + 1
  have hbase : (eq q).length + 1 ≤ L := by
    simp only [L, encCall, encSum_inl, List.length_cons]
    omega
  have hr' := hr.trans (Nat.mul_le_mul_left D hbase)
  have hguard : (er (.inr (.inl r))).length ≤ D * L + 1 := by
    simp only [encCall, encSum_inr, encSum_inl, List.length_cons]
    omega
  have hoff : 2 * (encFinite evaluator.κ bkind).length + 6 ≤ overhead * L :=
    (show 2 * (encFinite evaluator.κ bkind).length + 6 ≤ overhead by
      dsimp only [overhead]
      omega).trans (Nat.le_mul_of_pos_right overhead (by dsimp only [L]; omega))
  have hL : (er (.inl q)).length ≤ L := by dsimp only [L]; omega
  rw [baseMotionFrame, evaluator.length_encFrame_some]
  change 2 * (er (.inl q)).length + 2 * (encFinite evaluator.κ bkind).length + 0 + 3 + 1 +
    2 * (er (.inr (.inl r))).length ≤ (2 * D + 2 + overhead) * L
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
  omega

/-- Run the scored adapter above a certified guarded child. The saved frame
contains the original score request and the child receives the same live state. -/
theorem baseMotion_calls {q : Q} {r : Query K} (h : motion.baseQuery q = some r)
    (waiting : List (sys).Frame) (a : α) (s t : S) (answer : Answer K) (W fuel : ℕ) :
    let evaluator := sys
    let entry : Call Q K := .inl q
    let request : Call Q K := .inr (.inl r)
    let suspended : evaluator.Frame := baseMotionFrame base idle rowContext hcontext
      rowCall hcall rowReply hreply motion childGuard walk N classify θ b precision q waiting a
    let allowance := (evaluator.encFrame suspended).length + 1 + fuel
    (evaluator.encFrame (entry, none)).length ≤ W → allowance ≤ W →
    (es s).length ≤ W → (es t).length ≤ W →
    Calls evaluator.body evaluator.encFrame es a W (suspended :: waiting)
      (((request, none), none), s) fuel (.inr (.inr answer), t) →
    Calls evaluator.body evaluator.encFrame es a W waiting (((entry, none), none), s)
      allowance (motion.baseReply answer, t) := by
  intro evaluator entry request suspended allowance hentry hW hs ht hchild
  have hk := baseMotion_kind base idle rowContext hcontext rowCall hcall rowReply hreply motion
    childGuard walk N classify θ b precision h
  have hp : (evaluator.par ((entry, waiting), a)).2.1 = r := by
    change (motion.baseQuery q).getD .nop = r
    rw [h]
    rfl
  have hstart : evaluator.body (((((entry, none), none), waiting), s), a) =
      (.inl (suspended, (request, none)), s) := by
    rw [evaluator.body_proc_of_kind hk]
    let par := evaluator.par ((entry, waiting), a)
    let child : Call Q K := .inr (.inl par.2.1)
    change (Sum.inl (suspended, (child, none)), s) = _
    have hreq : child = request := by
      change Sum.inr (Sum.inl par.2.1) = _
      rw [hp]
    rw [hreq]
  have hreturn : evaluator.body
      ((((suspended, some (.inr (.inr answer))), waiting), t), a) =
        (.inr (motion.baseReply answer), t) := by
    let par := evaluator.par ((entry, waiting), a)
    let z := (evaluator.proc bkind).start par
    change evaluator.body (((((entry, some ⟨bkind, z⟩), some (.inr (.inr answer))),
      waiting), t), a) = _
    rw [evaluator.body_proc_of_kind hk]
    simp only [RawProc.again_eq, Option.bind_some, untag_mk, Option.elim_some]
    rfl
  have hframe : (evaluator.encFrame suspended).length ≤ W := by
    dsimp only [allowance] at hW
    omega
  exact .call hstart hentry hs hchild (.ret hreturn hframe ht) (Nat.le_refl _) (Nat.zero_le _)

/-- Interpret base calls using the row evaluator's replies. -/
def exposureOracle (model : Q → S → B × S) :
    Call Q K → S → (B ⊕ (Bool ⊕ Answer K)) × S
  | .inl r, s => (model r s).map .inl id
  | .inr _, s => (.inr (.inl false), s)

private theorem optionalExposure_runsTo (site : Context m × Query K)
    (model : OrdinalStack.Request capacity → S → OrdinalStack.Reply capacity × S)
    (s : S) (pass : Bool) :
    let p := outerExposureProc m walk capacity N K classify θ b precision
    let lifted := optionalExposure m walk capacity N K classify θ b precision
    p.raw.RunsTo site model (p.start site, none) s (pass, s) →
    lifted.raw.RunsTo (some site) model (lifted.start (some site), none) s (pass, s) := by
  intro p lifted h
  exact RawProc.RunsTo.recOn (k := p.raw) (x := site) (oracle := model)
    (motive := fun frame start out _ => lifted.raw.RunsTo (some site) model frame start out)
    h (fun hv => .ret hv) (fun hv hsave _ ih => .ask hv hsave ih)

/-- The outer guard uses the reconstructed query and runs its arithmetic calls
through the base evaluator's request and reply tags. -/
theorem exposure_runsTo (waiting : List (sys).Frame) (a : α) (site : Context m × Query K)
    (model : OrdinalStack.Request capacity → S → OrdinalStack.Reply capacity × S)
    (baseModel : Q → S → B × S) (s : S) (pass : Bool)
    (hmodel : ∀ r live, rowReply (baseModel (rowCall r) live).1 = some (model r live).1 ∧
      (baseModel (rowCall r) live).2 = (model r live).2) :
    let params := (sys).par ((.inr (.inr .exposure), waiting), a)
    let body := (sys).proc ekind
    let p := outerExposureProc m walk capacity N K classify θ b precision
    (fun (_, _, callback) => callback) params = some site →
    p.raw.RunsTo site model (p.start site, none) s (pass, s) →
    body.RunsTo params (exposureOracle baseModel) (body.start params, none) s
      (.inr (.inl pass), s) := by
  intro params body p hsite hrun
  let source := optionalExposure m walk capacity N K classify θ b precision
  let input := encPair (encQuery K) (encOption (encMotionSite m K))
  have hinput : params.2.2 = some site := hsite
  have h₀ : source.raw.RunsTo params.2.2 model (source.start params.2.2, none) s (pass, s) := by
    rw [hinput]
    exact optionalExposure_runsTo (walk := walk) (N := N) (classify := classify) (θ := θ)
      (b := b) (precision := precision) site model s pass hrun
  have h₁ := RawProc.RunsTo.comap (x' := params) ((snd ep input).snd') h₀
  let tagged : OrdinalStack.Request capacity → S → (B ⊕ (Bool ⊕ Answer K)) × S :=
    fun r s => exposureOracle baseModel (.inl (rowCall r)) s
  have hdecode := sumElim (encB := encReply K) hreply (budget_const none)
  have hencode := budget_sumInr (encB := eb) (budget_sumInl (encC := encAnswer K)
    (budget_id (enc := encBool) (.refl _)))
  let prepared : RawProc param (OrdinalStack.encRequest capacity)
      (OrdinalStack.encReply capacity) encBool :=
    source.raw.comap (fun x => x.2.2) (snd ep input).snd'
  have h₂ := RawProc.RunsTo.mapAnswers (p := prepared) (oracle' := tagged)
    (decode := Sum.elim rowReply (fun _ => none)) (encode := Sum.inr ∘ Sum.inl)
    (hdecode := hdecode) (hencode := hencode) (c := (source.start params.2.2, none)) h₁
    (by intro r live; exact hmodel r live)
  let send := budget_comp_linear hcall (snd param (OrdinalStack.encRequest capacity))
  exact RawProc.RunsTo.mapAsk
    (budget_sumInl (encC := encSum (encQuery K) (encFinite Callback)) send) h₂

/-- The outer guard's suspended frame carries its callback tag. Its next row request
pays for the base encoding, while its local frame is the shared exposure frame. -/
theorem exposure_charge :
    let evaluator := sys
    let _ := evaluator.finite
    let p := outerExposureProc m walk capacity N K classify θ b precision
    ∃ C D : ℕ, ∀ {site : Context m × Query K} {waiting : List evaluator.Frame} {a : α}
      {z : (evaluator.proc ekind).Z} {req : Call Q K},
      let params := evaluator.par ((.inr (.inr .exposure), waiting), a)
      (fun (_, _, callback) => callback) params = some site →
        (evaluator.proc ekind).Saves params z req →
        ∃ r : OrdinalStack.Request capacity, ∃ frame : p.Z, req = .inl (rowCall r) ∧
          p.Saves site frame r ∧
          (evaluator.encFrame (.inr (.inr .exposure), some ⟨ekind, z⟩)).length + 1 +
            2 * (er req).length ≤
              C + D * ((p.enc frame).length + 2 * (OrdinalStack.encRequest capacity r).length +
                1) := by
  intro evaluator inst p
  obtain ⟨D, hD⟩ := hcall.length_le
  let allowance := 2 * (er (.inr (.inr .exposure))).length + 2 * Nat.card evaluator.κ + 6
  refine ⟨allowance, 2 * D + 1, ?_⟩
  intro site waiting a z req params hsite hs
  let localProc := optionalExposure m walk capacity N K classify θ b precision
  change ∃ r, localProc.Saves params.2.2 z r ∧ req = .inl (rowCall r) at hs
  obtain ⟨r, hr, rfl⟩ := hs
  have hinput : params.2.2 = some site := hsite
  rw [hinput] at hr
  have hsave : p.Saves site z r := hr
  refine ⟨r, z, rfl, hsave, ?_⟩
  rw [evaluator.length_encFrame_some]
  have hk : (encFinite evaluator.κ ekind).length ≤ Nat.card evaluator.κ :=
    (length_encFinite_lt ekind).le
  let bound := (p.enc z).length + 2 * (OrdinalStack.encRequest capacity r).length + 1
  have hrequest : (eq (rowCall r)).length ≤ D * bound :=
    (hD r).trans (Nat.mul_le_mul_left D (by dsimp only [bound]; omega))
  change 2 * (er (.inr (.inr .exposure))).length + 2 * (encFinite evaluator.κ ekind).length +
      (p.enc z).length + 3 + 1 + 2 * (er (.inl (rowCall r))).length ≤
        allowance + (2 * D + 1) * bound
  simp only [allowance, encCall, encSum_inl, List.length_cons, Nat.add_mul, Nat.one_mul,
    Nat.mul_assoc]
  have hw : (p.enc z).length ≤ bound := by dsimp only [bound]; omega
  omega

/-- Run the outer exposure request on the common stack. The caller budgets each
ordinal or arithmetic subcall against the translated local frame charge. -/
theorem exposure_calls :
    let evaluator := sys
    ∃ C D : ℕ, ∀ (waiting : List evaluator.Frame) (a : α) (site : Context m × Query K)
      (model : OrdinalStack.Request capacity → S → OrdinalStack.Reply capacity × S)
      (baseModel : Q → S → B × S) (s : S) (pass : Bool) (fuel W : ℕ)
      (need : OrdinalStack.Request capacity → ℕ),
      let entry : Call Q K := .inr (.inr .exposure)
      let params := evaluator.par ((entry, waiting), a)
      let p := outerExposureProc m walk capacity N K classify θ b precision
      (fun (_, _, callback) => callback) params = some site →
      (evaluator.encFrame (entry, none)).length ≤ W →
      C + fuel ≤ W → (es s).length ≤ W →
      (∀ r live, rowReply (baseModel (rowCall r) live).1 = some (model r live).1 ∧
        (baseModel (rowCall r) live).2 = (model r live).2) →
      p.raw.RunsTo site model (p.start site, none) s (pass, s) →
      (∀ frame r, p.Saves site frame r →
        D * ((p.enc frame).length + 2 * (OrdinalStack.encRequest capacity r).length + 1) +
          need r ≤ fuel) →
      (∀ z r, (evaluator.proc ekind).Saves params z (.inl (rowCall r)) →
        (baseModel (rowCall r) s).2 = s ∧
          Calls evaluator.body evaluator.encFrame es a W ((entry, some ⟨ekind, z⟩) :: waiting)
            (((.inl (rowCall r), none), none), s) (need r)
              (exposureOracle (K := K) baseModel (.inl (rowCall r)) s)) →
      Calls evaluator.body evaluator.encFrame es a W waiting (((entry, none), none), s)
        (C + fuel) (.inr (.inl pass), s) := by
  intro evaluator
  obtain ⟨C, D, hC⟩ := exposure_charge base idle rowContext hcontext rowCall hcall rowReply
    hreply motion childGuard walk N classify θ b precision
  refine ⟨C, D, ?_⟩
  intro waiting a site model baseModel s pass fuel W need entry params p hsite hentry hW hstate
    hmodel hrun hlocal hrow
  have native := exposure_runsTo base idle rowContext hcontext rowCall hcall rowReply hreply
    motion childGuard walk N classify θ b precision waiting a site model baseModel s pass
      hmodel hsite hrun
  have pay {z : (evaluator.proc ekind).Z} {req : Call Q K}
      (hsave : (evaluator.proc ekind).Saves params z req) :
      ∃ r : OrdinalStack.Request capacity, req = .inl (rowCall r) ∧
        (evaluator.encFrame (entry, some ⟨ekind, z⟩)).length + 1 + need r ≤ C + fuel := by
    obtain ⟨r, f, hr, hsave', hbound⟩ := hC hsite hsave
    refine ⟨r, hr, ?_⟩
    have hl := hlocal f r hsave'
    change (evaluator.encFrame (entry, some ⟨ekind, z⟩)).length + 1 + 2 * (er req).length ≤
      C + D * ((p.enc f).length + 2 * (OrdinalStack.encRequest capacity r).length + 1) at hbound
    omega
  apply evaluator.calls_raw (Inv := (· = s)) (oracle := exposureOracle baseModel)
    (AnswerOk := fun _ => True) (exposure_kind base idle rowContext hcontext rowCall hcall
      rowReply hreply motion childGuard walk N classify θ b precision) rfl native hentry ?_
    (fun _ h => h ▸ hstate) ?_ rfl trivial
  · intro z req hsave
    obtain ⟨_, _, hcost⟩ := pay hsave
    change (evaluator.encFrame (entry, some ⟨ekind, z⟩)).length ≤ W
    omega
  · intro z req live hsave hlive
    subst live
    obtain ⟨r, rfl, hcost⟩ := pay hsave
    obtain ⟨hrestore, hrun⟩ := hrow z r hsave
    exact ⟨hrestore, need r, hcost, hrun⟩

/-- The scored stack's native child guard retains the scope recovered by replay
and makes ordinal requests on the common stack. The actual saved frame, its
delimiter and the encoded child request fit in the selected group's slack. -/
theorem nativeChildGuard_stack_charge (p : EstimatorParams) (rounds N depth : ℕ) (hN : 0 < N)
    (hdepth : 20 + 8 * rounds ≤ depth) :
    let guard := nativeChildGuard rowCall hcall rowReply hreply p rounds N depth hN hdepth
    let evaluator := system base idle rowContext hcontext rowCall hcall rowReply hreply motion
      guard.raw p.walk N classify θ b precision
    let tag := childGuardKind base idle rowContext hcontext rowCall hcall rowReply hreply motion
      guard.raw p.walk N classify θ b precision
    let entry : Call Q K := .inr (.inr .guard)
    ∃ C : ℕ, ∀ {params : Par × (Query K × Option (Context m × Query K))}
      {z : (evaluator.proc tag).Z} {next : Call Q K},
      (evaluator.proc tag).Saves params z next →
      ∃ (r : Option TerminalFrame.OrdinalRequest) (f : TerminalFrame) (owner : Context m)
        (q : KeptVisitInput) (lag : ℕ),
        next = .inl (rowCall (.inr (.inl r))) ∧
        (let (_, _, callback) := params
         childOrdinalSite p rounds N depth callback = .inr (f, owner)) ∧
        owner.query = some q ∧ lag ≤ f.groupLag ∧
        (r = none ∨ ∃ c, r = some ⟨lag, c⟩ ∧
          ((⟨lag, c⟩ : TerminalFrame.OrdinalRequest).replay q).validCandidate
            m p.walk capacity N = true) ∧
        (evaluator.encFrame (entry, some ⟨tag, z⟩)).length + 1 + 2 * (er next).length ≤
          C * Cslib.RowCompression.dyadicSlack (groups q.budget) (q.producingGroup - lag) := by
  intro guard evaluator tag entry
  let _ := evaluator.finite
  obtain ⟨D, hD⟩ :=
    nativeChildGuard_charge rowCall hcall rowReply hreply p rounds N depth hN hdepth
  let allowance := 2 * (er entry).length + 2 * Nat.card evaluator.κ + 3
  refine ⟨D + allowance, ?_⟩
  intro params z next hsave
  change guard.Z at z
  have hs : guard.Saves params.2.2 z next := hsave
  obtain ⟨r, f, owner, q, lag, hr, hsite, hq, hl, hv, hcost⟩ := hD hs
  refine ⟨r, f, owner, q, lag, hr, ?_, hq, hl, hv, ?_⟩
  · rcases params with ⟨_, _, _⟩
    exact hsite
  · erw [evaluator.length_encFrame_some]
    let d := Cslib.RowCompression.dyadicSlack (groups q.budget) (q.producingGroup - lag)
    have ht : (encFinite evaluator.κ tag).length ≤ Nat.card evaluator.κ :=
      (length_encFinite_lt tag).le
    have hoff : 2 * (er entry).length + 2 * (encFinite evaluator.κ tag).length + 3 ≤
        allowance := by
      dsimp only [allowance]
      omega
    have ha : allowance ≤ allowance * d :=
      Nat.le_mul_of_pos_right _ (Cslib.RowCompression.dyadicSlack_pos _ _)
    change 2 * (er entry).length + 2 * (encFinite evaluator.κ tag).length +
      (guard.enc z).length + 3 + 1 + 2 * (er next).length ≤ (D + allowance) * d
    change (guard.enc z).length + 2 * (er next).length + 1 ≤ D * d at hcost
    rw [Nat.add_mul]
    omega

/-- The framed binary score word, followed by a framed binary cursor and
the catalytic register. -/
abbrev encMotionState {C : Type} (ec : C ↪ List Bool) : ℕ × ℕ × C ↪ List Bool :=
  encPair encNat (encPair encNat ec)

private def nativeLocalStep {C : Type} (F : PairedTimeLayerFamily ea) (p : EstimatorParams)
    (rounds N depth : ℕ) (x : (Option (Context m × Query K) × (ℕ × ℕ × C)) × α) :
    Answer K × (ℕ × ℕ × C) :=
  let (site, word, cursor, memory) := x.1
  match site with
  | none => (none, word, cursor, memory)
  | some (root, q) =>
    let (answer, cursor') := checkedLocalMotion F x.2 p rounds N depth root q cursor
    (answer, word, cursor', memory)

private theorem nativeLocalStep_space {C : Type} (ec : C ↪ List Bool)
    (F : PairedTimeLayerFamily ea) (p : EstimatorParams) (rounds N depth : ℕ)
    (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth) :
    let state := encMotionState ec
    let regs := encPair (encOption (encMotionSite m K)) state
    ComputableInSpace (nativeLocalStep F p rounds N depth) (encPair regs ea)
      (encPair (encAnswer K) state)
      fun x => (regs x.1).length + (ea x.2).length.log2 := by
  intro state regs
  let V (x : (Option (Context m × Query K) × (ℕ × ℕ × C)) × α) :=
    (regs x.1).length + (ea x.2).length.log2
  have cover : CoversContext regs ea V := .refl _
  have logBound : (fun x => (ea x.2).length.log2) ≼ V := .of_le fun _ => Nat.le_add_left _ _
  have h := budget_registers cover
  have site := budget_optionGetD (⟨2, 0, none⟩, .nop) h.fst'
  have move := budget_checkedLocalMotion F p rounds N depth site.fst' site.snd'
    h.snd'.snd'.fst' cover logBound hN hdepth
  let moved := budget_prod move.fst' (budget_prod h.snd'.fst'
    (budget_prod move.snd' h.snd'.snd'.snd'))
  let reject := budget_prod (budget_const (encB := encAnswer K) none) h.snd'
  refine (budget_ite (budget_optionIsSome h.fst') moved reject).of_enc_eq ?_
  rintro ⟨⟨_ | ⟨root, q⟩, word, cursor, memory⟩, a⟩
  · rfl
  · rcases checkedLocalMotion F a p rounds N depth root q cursor with ⟨_, _⟩
    rfl

/-- The native local leaf leaves the score word and catalytic memory in their
shared registers. Only the paired edge uses the recursive controller. -/
def nativeBackend {C : Type} (ec : C ↪ List Bool)
    (paired : MotionProc eq eb m K) (F : PairedTimeLayerFamily ea) (p : EstimatorParams)
    (rounds N depth : ℕ) (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth) :
    MotionBackend eq eb ea (encMotionState ec) m K where
  paired := paired
  localStep := nativeLocalStep F p rounds N depth
  local_space := nativeLocalStep_space ec F p rounds N depth hN hdepth
  baseQuery := fun _ => none
  baseQuery_space := budget_const none
  baseReply := fun _ => .inr (.inr none)
  baseReply_space := budget_const (encB := encStackReply eb K) (.inr (.inr none))

/-- On a well-formed row, the native reply and cursor agree with the source
graph's local edge. The score word and catalytic memory are restored. -/
theorem nativeBackend_localStep {C : Type} (ec : C ↪ List Bool)
    (paired : MotionProc eq eb m K) (F : PairedTimeLayerFamily ea) (p : EstimatorParams)
    (rounds N depth : ℕ) (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (root : Context m) (q : Query K) (a : α) (word cursor : ℕ) (memory : C)
    (left : RowCallData m → ℕ → Option (Fin K × ℕ))
    (back : RowCallData m → Fin K → ℕ → Option ℕ)
    (henv : root.ValidEnvironment) (hgroup : root.ValidGroup)
    (hkind : ∀ r ∈ root.row, r.task.kind.depth rounds ≤ depth)
    (hlocal : pairedAddress q = none) :
    (nativeBackend ec paired F p rounds N depth hN hdepth).localStep
        ((some (root, q), word, cursor, memory), a) =
      (SourceTour.oracle p rounds N root left back F a q cursor).map id (word, ·, memory) := by
  change (checkedLocalMotion F a p rounds N depth root q cursor).map id (word, ·, memory) = _
  rw [checkedLocalMotion_eq F a p rounds N depth root left back q cursor henv hgroup hkind
    hlocal]

private def scoreBaseQuery {e : NumExpr RowOutputInput}
    (q : ScoreStack.StackRequest e K capacity) : Option (Query K) :=
  match q with
  | .inl r => scoredMotionQuery (ScoreTerminalTour.RoutedTally.scoreRequest r)
  | .inr _ => none

private theorem scoreBaseQuery_space {e : NumExpr RowOutputInput} :
    ComputableInSpace (scoreBaseQuery (e := e) (K := K) (capacity := capacity))
      (ScoreStack.encRequest e K capacity) (encOption (encQuery K))
      fun q => (ScoreStack.encRequest e K capacity q).length :=
  (sumElim (budget_comp_linear (scoredMotionQuery_inSpace K)
    ScoreTerminalTour.RoutedTally.scoreRequest_inSpace) (budget_const none)).of_enc_eq
      fun q => by cases q <;> rfl

/-- Inject the adapted node into the ordinary scored tally reply. -/
def scoreBaseReply (answer : Answer K) :
    (ScoreTerminalTour.Answer (Node K) ⊕ (Bool ⊕ Dig)) ⊕
      OrdinalStack.Reply capacity :=
  .inl (.inl (scoredMotionAnswer answer))

private theorem scoreBaseReply_space :
    ComputableInSpace (scoreBaseReply (K := K) (capacity := capacity))
      (encAnswer K) (ScoreStack.encReply K capacity) fun a => (encAnswer K a).length :=
  budget_sumInl (budget_sumInl (scoredMotionAnswer_inSpace K))

/-- Use native local motion for the scored stack and redirect its motion
requests through the same guarded entry. -/
def scoredBackend {C : Type} (ec : C ↪ List Bool) {e : NumExpr RowOutputInput}
    (paired : MotionProc (ScoreStack.encRequest e K capacity) (ScoreStack.encReply K capacity) m K)
    (F : PairedTimeLayerFamily ea) (p : EstimatorParams) (rounds N depth : ℕ)
    (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth) :
    MotionBackend (ScoreStack.encRequest e K capacity) (ScoreStack.encReply K capacity)
      ea (encMotionState ec) m K :=
  { nativeBackend ec paired F p rounds N depth hN hdepth with
    baseQuery := scoreBaseQuery
    baseQuery_space := scoreBaseQuery_space
    baseReply := Sum.inl ∘ scoreBaseReply
    baseReply_space := budget_sumInl scoreBaseReply_space }

/-- A score query that decodes as motion is handed off with exactly the
unscored request. The score reader and attachment both stay in the tally. -/
theorem scoredBackend_motionQuery {C : Type} (ec : C ↪ List Bool) {e : NumExpr RowOutputInput}
    (paired : MotionProc (ScoreStack.encRequest e K capacity) (ScoreStack.encReply K capacity) m K)
    (F : PairedTimeLayerFamily ea) (p : EstimatorParams) (rounds N depth : ℕ)
    (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (q : ScoreTerminalTour.Request (Node K) (Candidate K)) {r : Query K}
    (h : scoredMotionQuery q = some r) :
    (scoredBackend ec paired F p rounds N depth hN hdepth).baseQuery
      (.inl (.inr (.inl q))) = some r := by
  change scoredMotionQuery q = some r
  exact h

/-- Use the score and row evaluator as the base of guarded source motion. The
child guard and outer exposure share its ordinal and arithmetic calls. -/
def withScoredEvaluator {C : Type} (ec : C ↪ List Bool) (e : NumExpr RowOutputInput)
    (F : PairedTimeLayerFamily ea)
    (base : ProcSystem ea ep (ScoreStack.encRequest e K capacity)
      (ScoreStack.encReply K capacity) (encMotionState ec))
    (rowContext : Par → Context m)
    (hcontext : ComputableInSpace rowContext ep encContext fun p => (ep p).length)
    (callbacks : ProductCallbacks (ScoreStack.encRequest e K capacity)
      (ScoreStack.encReply K capacity) K)
    (p : EstimatorParams) (rounds N depth : ℕ)
    (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (classify : RowAccessClass) (θ : ℝ) (b precision : ℕ) :
    ProcSystem ea (encParameters ep m K) (encCall (ScoreStack.encRequest e K capacity) K)
      (encStackReply (ScoreStack.encReply K capacity) K) (encMotionState ec) :=
  let rowCall : OrdinalStack.Request capacity → ScoreStack.StackRequest e K capacity :=
    fun q => .inr (.inr (.inl q))
  let hcall : ComputableInSpace rowCall (OrdinalStack.encRequest capacity)
      (ScoreStack.encRequest e K capacity) fun q => (OrdinalStack.encRequest capacity q).length :=
    budget_sumInr (budget_sumInr (budget_sumInl (budget_id (.refl _))))
  let rowReply := Sum.elim (fun _ => none) some
  let hreply : ComputableInSpace rowReply (ScoreStack.encReply K capacity)
      (encOption (OrdinalStack.encReply capacity))
      fun b => (ScoreStack.encReply K capacity b).length :=
    sumElim (budget_const none) (budget_optionSome (budget_id (.refl _)))
  let childGuard := nativeChildGuard rowCall hcall rowReply hreply p rounds N depth hN hdepth
  let paired := nativePairedMotion (m := m) callbacks p rounds N depth hN hdepth
  let motion := scoredBackend ec paired F p rounds N depth hN hdepth
  system base (rowCall (.inr (.inl none))) rowContext hcontext rowCall hcall rowReply hreply motion
    childGuard.raw p.walk N classify θ b precision

end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.SourceTour.GuardedMotion.Stack

end
