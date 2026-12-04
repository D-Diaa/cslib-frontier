/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RetainedScoreProc
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite

/-!
# Guarded source transitions

A forward query checks its source before moving. A reverse query recovers the source,
checks it at the live cursor, and replays the forward edge if the source is rejected.
The tour query determines the reverse source and the controller saves only a finite phase.
`GuardedMotion.runsTo_exposed` gives the restoring run with the motion and guard replies
for the exposed retained graph. The outer guard replays the source query into the
retained-ordinal and exposure controller.
-/

public section

noncomputable section

namespace Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.SourceTour

open Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

namespace GuardedMotion

/-- The guard checks the replayed source, the move executes the original query, and
undo returns from a rejected predecessor to the cursor from before the query. -/
inductive Request
  | guard | move | undo
  deriving Fintype

/-- A guard bit or a motion answer. -/
abbrev encReply (K : ℕ) := encSum encBool (encAnswer K)

/-- A forward guard bit followed by the optional source reconstructed for a reverse query. -/
abbrev encPlan (K : ℕ) := encPair encBool (encOption (encNode K))

private inductive Phase
  | start | guard | move | undo
  deriving Fintype

private inductive Action
  | ask (phase : Phase) (request : Request)
  | motion | recovered | reject
  deriving Fintype

private def action : Bool × Bool × Bool × Bool × Phase → Action
  | (before, _, _, _, .start) => if before then .ask .guard .guard else .ask .move .move
  | (_, after, moved, _, .move) =>
    if after then (if moved then .ask .guard .guard else .reject) else .motion
  | (before, _, _, accepts, .guard) =>
    if before then (if accepts then .ask .move .move else .reject)
    else (if accepts then .recovered else .ask .undo .undo)
  | (_, _, _, _, .undo) => .reject

private def moveReply {K : ℕ} : Option (Bool ⊕ Answer K) → Answer K
  | some (.inr answer) => answer
  | _ => none

private def guardReply {K : ℕ} : Option (Bool ⊕ Answer K) → Bool
  | some (.inl yes) => yes
  | _ => false

private def recovered {K : ℕ} (source : Option (Node K)) : Answer K := source.map Sum.inr

private def finish {K : ℕ} (cmd : Action)
    (x : (Bool × Option (Node K)) × Phase × Option (Bool ⊕ Answer K)) :
    (Phase × Request) ⊕ Answer K :=
  match cmd with
  | .ask phase r => .inl (phase, r)
  | .motion => .inr (moveReply x.2.2)
  | .recovered => .inr (recovered x.1.2)
  | .reject => .inr none

private def view {K : ℕ} (x : (Bool × Option (Node K)) × Phase × Option (Bool ⊕ Answer K)) :
    (Phase × Request) ⊕ Answer K :=
  finish (action (x.1.1, x.1.2.isSome, (Tour.answerNode (some (moveReply x.2.2))).isSome,
    guardReply x.2.2, x.2.1)) x

private theorem view_space (K : ℕ) :
    let input := encProcViewInput (encPlan K) (encFinite Phase) (encReply K)
    ComputableInSpace (view (K := K)) input
      (encProcViewOutput (encFinite Phase) (encFinite Request) (encAnswer K))
      fun x => (input x).length := by
  intro input
  let ep := encPlan K
  let ez := encFinite Phase
  let eq := encFinite Request
  let er := encAnswer K
  let ea := encReply K
  let en := encNode K
  let result := encProcViewOutput ez eq er
  let eo := encOption ea
  have p := fst ep (encPair ez eo)
  have z := (snd ep (encPair ez eo)).fst'
  have answer := (snd ep (encPair ez eo)).snd'
  have hmove : ComputableInSpace moveReply eo er fun r => (eo r).length :=
    (optionElim none (sumElim (budget_const (encIn := encBool) none)
      (budget_id (enc := er) (.refl _)))).of_enc_eq fun r => by
        rcases r with _ | (_ | _) <;> rfl
  have hguard : ComputableInSpace (guardReply (K := K)) eo encBool fun r => (eo r).length :=
    (optionElim false (sumElim (budget_id (enc := encBool) (.refl _))
      (budget_const (encIn := er) false))).of_enc_eq fun r => by
        rcases r with _ | (_ | _) <;> rfl
  have hm := budget_comp_linear hmove answer
  have hg := budget_comp_linear hguard answer
  have hx := budget_optionIsSome (budget_comp_linear (Tour.answerNode_inSpace en)
    (budget_optionSome hm))
  let args := encPair encBool (encPair encBool (encPair encBool (encPair encBool ez)))
  have ha := budget_prod p.fst' (budget_prod (budget_optionIsSome p.snd')
    (budget_prod hx (budget_prod hg z)))
  have doAction : ComputableInSpace action args (encFinite Action) fun r => (args r).length :=
    of_finite _
  have hr : ComputableInSpace (recovered (K := K)) (encOption en) er
      fun r => (encOption en r).length :=
    (optionElim none (budget_optionSome (budget_sumInr (encB := encNat)
      (budget_id (enc := en) (.refl _))))).of_enc_eq fun r => by cases r <;> rfl
  apply finite_cases (output := result) (branch := finish) (budget_comp_linear doAction ha)
  intro command
  cases command with
  | ask phase request => exact budget_const (encB := result) (.inl (phase, request))
  | motion => exact budget_sumInr hm
  | recovered => exact budget_sumInr (budget_comp_linear hr p.snd')
  | reject => exact budget_const (encB := result) (.inr none)

/-- The guarded query stores only the phase. In reverse it reconstructs the source
from the waiting query, keeping the cursor at the source while the guard runs. -/
noncomputable def controller (K : ℕ) :
    RawProc (encPlan K) (encFinite Request) (encReply K) (encAnswer K) where
  Z := Phase
  enc := encFinite Phase
  start _ := Phase.start
  view := view
  Saves plan z q := ∃ state, view (plan, state) = .inl (z, q)
  start_space := budget_const Phase.start
  view_space := view_space K

private theorem ask {K : ℕ} {S : Type} {plan : Bool × Option (Node K)}
    {o : Request → S → (Bool ⊕ Answer K) × S} {c : Phase × Option (Bool ⊕ Answer K)}
    {s : S} {z : Phase} {r : Request} {t : Answer K × S}
    (hv : view (plan, c) = .inl (z, r))
    (hr : (controller K).RunsTo plan o (z, some (o r s).1) (o r s).2 t) :
    (controller K).RunsTo plan o c s t :=
  .ask hv ⟨c, hv⟩ hr

/-- The forward guard runs before the move, leaving a rejected source untouched. -/
private theorem runsTo_forward {K : ℕ} {S : Type} (o : Request → S → (Bool ⊕ Answer K) × S)
    (s : S) (pass : Bool) (result : Answer K × S) (hg : o .guard s = (.inl pass, s))
    (hm : o .move s = (.inr result.1, result.2)) :
    (controller K).RunsTo (true, none) o
      ((controller K).start (true, none), none) s
      (if pass then result else (none, s)) := by
  apply ask (z := .guard) (r := .guard) rfl
  rw [hg]
  cases pass with
  | false => exact .ret rfl
  | true =>
    apply ask (z := .move) (r := .move) rfl
    rw [hm]
    rcases result with ⟨r, t⟩
    exact .ret rfl

/-- A query without a guard returns the ordinary transition reply. -/
private theorem runsTo_unguarded {K : ℕ} {S : Type}
    (o : Request → S → (Bool ⊕ Answer K) × S)
    (s : S) (result : Answer K × S) (hm : o .move s = (.inr result.1, result.2)) :
    (controller K).RunsTo (false, none) o
      ((controller K).start (false, none), none) s result := by
  apply ask (z := .move) (r := .move) rfl
  rw [hm]
  rcases result with ⟨r, t⟩
  exact .ret rfl

/-- A rejected inverse move returns at the target without running a guard. -/
private theorem runsTo_no_predecessor {K : ℕ} {S : Type}
    (o : Request → S → (Bool ⊕ Answer K) × S)
    (source : Node K) (s : S) (hm : o .move s = (.inr none, s)) :
    (controller K).RunsTo (false, some source) o
      ((controller K).start (false, some source), none) s (none, s) := by
  apply ask (z := .move) (r := .move) rfl
  rw [hm]
  exact .ret rfl

/-- Test the recovered source at the reverse cursor. A failing guard invokes the
original edge to restore the target; a passing guard returns the reconstructed node. -/
theorem runsTo_predecessor {K : ℕ} {S : Type} (o : Request → S → (Bool ⊕ Answer K) × S)
    (source : Node K) (s t : S) (pass : Bool)
    (hm : o .move s = (.inr (some (.inr source)), t)) (hg : o .guard t = (.inl pass, t))
    (hu : ((o .undo t).2) = s) :
    (controller K).RunsTo (false, some source) o
      ((controller K).start (false, some source), none) s
      (if pass then (some (.inr source), t) else (none, s)) := by
  apply ask (z := .move) (r := .move) rfl
  rw [hm]
  apply ask (z := .guard) (r := .guard) rfl
  rw [hg]
  cases pass with
  | false =>
    apply ask (z := .undo) (r := .undo) rfl
    rw [hu]
    exact .ret rfl
  | true => exact .ret rfl

/-- The guarded source query borrows its plan from the waiting motion request. A
suspended call does not keep a second copy of the prospective predecessor. -/
noncomputable def rawProc (K : ℕ) :
    RawProc (encQuery K) (encFinite Request) (encReply K) (encAnswer K) :=
  (controller K).comap guardedPlan (guardedPlan_inSpace K)

/-- At a no-op, the guarded controller cannot save a source-guard request. -/
theorem nop_saves {K : ℕ} {z : (rawProc K).Z} {r : Request}
    (saved : (rawProc K).Saves .nop z r) : r ≠ .guard := by
  rintro rfl
  obtain ⟨⟨phase, answer⟩, asked⟩ : ∃ state : Phase × Option (Bool ⊕ Answer K),
      view ((false, none), state) = .inl (z, .guard) := saved
  cases phase with
  | start | move | undo => cases asked
  | guard =>
    change finish (if guardReply answer then .recovered else .ask .undo .undo)
      ((false, none), .guard, answer) = .inl (z, .guard) at asked
    split at asked <;> cases asked

/-- The guarded no-op uses the local no-op reply and preserves the state. -/
theorem runsTo_nop {K : ℕ} {S : Type} (o : Request → S → (Bool ⊕ Answer K) × S)
    (s : S) (move : o .move s = (.inr none, s)) :
    (rawProc K).RunsTo .nop o ((rawProc K).start .nop, none) s (none, s) := by
  apply RawProc.RunsTo.comap (k := controller K) (guardedPlan_inSpace K)
  exact runsTo_unguarded o s (none, s) move

/-- A suspended guarded query contributes only a finite phase and a finite tag. -/
theorem rawProc_charge (K : ℕ) :
    ∃ C : ℕ, ∀ (z : (rawProc K).Z) (r : Request),
      ((rawProc K).enc z).length + (encFinite Request r).length + 1 ≤ C := by
  refine ⟨Nat.card Phase + Nat.card Request + 1, fun z r => ?_⟩
  change ((encFinite Phase z).length + (encFinite Request r).length + 1) ≤ _
  exact Nat.add_le_add_right (Nat.add_le_add (length_encFinite_lt (α := Phase) z).le
    (length_encFinite_lt r).le) 1

/-- Route a movement request using its waiting query. Undo is available only for a
reverse source query and replays its forward edge. -/
@[expose] def motionQuery {K : ℕ} (q : Query K) : Request → Option (Query K)
  | .guard => none
  | .move => some q
  | .undo => (guardedPlan q).2.map Query.step

/-- The motion and undo addresses are reconstructed in space linear in the query. -/
theorem motionQuery_inSpace (K : ℕ) :
    let input := encPair (encQuery K) (encFinite Request)
    ComputableInSpace (fun x => motionQuery x.1 x.2) input (encOption (encQuery K))
      fun x => (input x).length := by
  intro input
  let eq := encQuery K
  let er := encFinite Request
  have hstep : ComputableInSpace (fun k => some (.step k)) (encNode K) (encOption eq)
      fun k => (encNode K k).length :=
    (budget_optionSome (encQuery_step_inSpace K (budget_id (enc := encNode K) (.refl _)))).weaken
      ⟨3, fun _ => by dsimp only; omega⟩
  have undo := budget_comp_linear (optionElim none hstep)
    (budget_comp_linear (guardedPlan_inSpace K) (fst eq er)).snd'
  refine finite_cases (branch := fun r x => motionQuery x.1 r) (snd eq er) ?_
  intro r
  cases r with
  | guard => exact budget_const none
  | move => exact budget_optionSome (fst eq er)
  | undo =>
    refine undo.of_enc_eq ?_
    intro x
    change (encOption eq ((guardedPlan x.1).2.map Query.step)) = _
    cases (guardedPlan x.1).2 <;> rfl

/-- The guard uses the live cursor. Reversing a rejected predecessor reissues the
forward step at the reconstructed source. -/
noncomputable def oracle {K : ℕ}
    (g : Tour ℕ (Node K) (Candidate K) (Query K) (Answer K))
    (accept : ℕ × Node K → Bool) (q : Query K) (r : Request) (x : ℕ) :
    (Bool ⊕ Answer K) × ℕ :=
  match r with
  | .guard => (.inl ((guardedSource q).any fun k => accept (x, k)), x)
  | .move => (transitionReply g q x).map .inr id
  | .undo => ((motionQuery q .undo).elim (none, x) fun r =>
      transitionReply g r x).map .inr id

/-- The guard returns the selected source's test at the live cursor and keeps it in place. -/
theorem oracle_guard {K : ℕ}
    (g : Tour ℕ (Node K) (Candidate K) (Query K) (Answer K))
    (accept : ℕ × Node K → Bool) (q : Query K) (x : ℕ) :
    oracle g accept q .guard x = (.inl ((guardedSource q).any fun k => accept (x, k)), x) := by
  simp only [oracle]

/-- A move or rollback returns the transition of its addressed query at the
live cursor. An absent rollback address leaves the cursor in place. -/
theorem oracle_motion {K : ℕ}
    (g : Tour ℕ (Node K) (Candidate K) (Query K) (Answer K))
    (accept : ℕ × Node K → Bool) (q : Query K) (r : Request) (x : ℕ)
    (movement : r ≠ .guard) :
    oracle g accept q r x =
      ((motionQuery q r).elim (none, x) (fun request => transitionReply g request x)).map
        Sum.inr id := by
  cases r with
  | guard => exact (movement rfl).elim
  | move | undo => rfl

/-- The motion dispatcher realizes both directions of the exposed retained graph.
A reverse guard runs only for a recovered source, and rejection replays its forward
edge without preserving a copy of the caller's cursor. -/
theorem runsTo_exposed {α : Type} {enc : α ↪ List Bool} {m K : ℕ}
    (p : EstimatorParams) (rounds N : ℕ) (root : Context m) (M : PairedRowMotion m K)
    (F : PairedTimeLayerFamily enc) (a : α)
    (read : Context m → TerminalFrame → ℕ → Option ℕ) (exposed : ℕ × Node K → Bool)
    (q : Query K) (x : ℕ) :
    let g := graph p rounds N root M.left M.back F a
    let accept := exposedSourceGuard p rounds N root read exposed
    q.Normalized →
    (∀ k i, q = .pre k (.motion i) → Legal p rounds N F.dIn root k ∧
      Candidate.motion i ∈ g.cands k) →
    (rawProc K).RunsTo q (oracle g accept q) ((rawProc K).start q, none) x
      (transitionReply (g.guardSteps accept) q x) := by
  intro g accept normalized legalMotion
  apply RawProc.RunsTo.comap (k := controller K) (guardedPlan_inSpace K)
  change (controller K).RunsTo (guardedPlan q) (oracle g accept q)
    ((controller K).start (guardedPlan q), none) x _
  cases q with
  | nop =>
    simp only [guardedPlan, transitionReply_def]
    exact runsTo_unguarded (oracle g accept .nop) x (none, x)
      (by simp [oracle, transitionReply_def])
  | step k =>
    have he : transitionReply (g.guardSteps accept) (.step k) x =
        if accept (x, k) then transitionReply g (.step k) x else (none, x) := by
      simp only [transitionReply_def, Tour.guardSteps]
      split <;> rfl
    rw [he, guardedPlan]
    refine runsTo_forward (oracle g accept (.step k)) x (accept (x, k))
      (transitionReply g (.step k) x) (by simp [oracle, guardedSource]) ?_
    unfold oracle
    cases transitionReply g (.step k) x
    rfl
  | pre k i =>
    have hreply : transitionReply (g.guardSteps accept) (.pre k i) x =
        ((g.pre (x, k) i).filter accept).elim (none, x) (fun (t, l) => (some (.inr l), t)) := by
      rw [transitionReply_def]
      rfl
    rw [hreply]
    cases hp : g.pre (x, k) i with
    | none =>
      simp only [Option.filter_none, Option.elim_none]
      have hm : oracle g accept (.pre k i) .move x = (.inr none, x) := by
        simp [oracle, transitionReply_def, hp]
      cases hs : predecessorSource k i with
      | none =>
        simpa only [guardedPlan, hs] using
          (runsTo_unguarded (oracle g accept (.pre k i)) x (none, x) hm)
      | some source =>
        simpa only [guardedPlan, hs] using
          (runsTo_no_predecessor (oracle g accept (.pre k i)) source x hm)
    | some next =>
      obtain ⟨t, l⟩ := next
      have hm : oracle g accept (.pre k i) .move x = (.inr (some (.inr l)), t) := by
        simp [oracle, transitionReply_def, hp]
      have hs := predecessorSource_of_pre p rounds N root M.left M.back F a hp
      rcases hs with hs | ⟨hs, hns⟩
      · rw [guardedPlan, hs]
        have hg : oracle g accept (.pre k i) .guard t = (.inl (accept (t, l)), t) := by
          simp [oracle, guardedSource, hs]
        have hback : g.step (t, l) = some (x, k) := by
          cases i with
          | entry i =>
            exact step_of_entryPre p rounds N root M.left M.back F a M.left_eq_some_iff
              normalized hp
          | motion i =>
            have legal := legalMotion k i rfl
            have sound := graph_sound p rounds N root M.left M.back F a M.left_eq_some_iff
            exact (sound.step_eq legal.1 trivial legal.2 hp).1
        have hu : (oracle g accept (.pre k i) .undo t).2 = x := by
          simp [oracle, motionQuery, guardedPlan, hs, transitionReply_def, hback]
        have hresult : ((some (t, l)).filter accept).elim (none, x)
            (fun (t, l) => ((some (.inr l) : Answer K), t)) =
            (if accept (t, l) then ((some (.inr l) : Answer K), t) else (none, x)) := by
          cases h : accept (t, l) <;> simp [Option.filter_some, h]
        rw [hresult]
        exact runsTo_predecessor (oracle g accept (.pre k i)) l x t (accept (t, l)) hm hg hu
      · have ha : accept (t, l) = true :=
          exposedSourceGuard_of_no_source p rounds N root read exposed t hns
        simp only [Option.filter_some_pos (p := accept) ha, Option.elim_some, guardedPlan, hs]
        exact runsTo_unguarded _ x (some (.inr l), t) hm

private def exposureInput {m K : ℕ} (x : Context m × Query K) : KeptVisitInput × Node K :=
  x.1.query.elim (⟨0, 0, 0⟩, .motion (.complete [])) fun q =>
    (q, (guardedSource x.2).getD (.motion (.complete [])))

private theorem exposureInput_inSpace (m K : ℕ) :
    ComputableInSpace exposureInput (encMotionSite m K) (encRetainedSourceInput K)
      fun x => (encMotionSite m K x).length := by
  let ec := encContext (m := m)
  let eq := encQuery K
  let missing : Node K := .motion (.complete [])
  have hq := budget_query (fst ec eq)
  have hs := budget_comp_linear (guardedSource_inSpace K) (snd ec eq)
  refine (budget_ite (budget_optionIsSome hq)
    (budget_prod (budget_optionGetD ⟨0, 0, 0⟩ hq) (budget_optionGetD missing hs))
    (budget_const (⟨0, 0, 0⟩, missing))).of_enc_eq ?_
  intro x
  unfold exposureInput
  cases x.1.query <;> rfl

private theorem exposureInput_eq {m K : ℕ} {root : Context m} {q : Query K}
    {row : KeptVisitInput} {source : Node K} (hrow : root.query = some row)
    (hsource : guardedSource q = some source) : exposureInput (root, q) = (row, source) := by
  simp [exposureInput, hrow, hsource]

/-- The guarded motion's outer test runs the shared exposure checker at the source
selected by the waiting motion query. It passes only ordinal and row arithmetic requests. -/
noncomputable def outerExposureProc (m walk capacity N K : ℕ) (c : RowAccessClass) (θ : ℝ)
    (b precision : ℕ) :
    Proc (encMotionSite m K) (ContributionStack.OrdinalStack.encRequest capacity)
      (ContributionStack.OrdinalStack.encReply capacity) encBool :=
  (routedRetainedExposureProc m walk capacity N K c θ b precision).comap
    exposureInput (exposureInput_inSpace m K)

/-- The outer guard uses the same restoring exposure run in both directions. Its
selected row and source are reconstructed from the motion request. -/
theorem outerExposureProc_runsTo {S : Type} {m K : ℕ} (walk capacity N : ℕ)
    (c : RowAccessClass) (θ : ℝ) (b precision : ℕ)
    (root : Context m) (q : Query K) (row : KeptVisitInput) (source : Node K)
    (hrow : root.query = some row) (hsource : guardedSource q = some source)
    (read : ContributionStack.OrdinalStack.Request capacity → S →
      ContributionStack.OrdinalStack.Reply capacity × S) (s : S) (pass : Bool) :
    let p := routedRetainedExposureProc m walk capacity N K c θ b precision
    let check := outerExposureProc m walk capacity N K c θ b precision
    p.raw.RunsTo (row, source) read (p.start (row, source), none) s (pass, s) →
    check.raw.RunsTo (root, q) read (check.start (root, q), none) s (pass, s) := by
  intro p check h
  have hr : p.raw.RunsTo (exposureInput (root, q)) read
      (p.start (exposureInput (root, q)), none) s (pass, s) := by
    rw [exposureInput_eq hrow hsource]
    exact h
  exact RawProc.RunsTo.comap (exposureInput_inSpace m K) hr

/-- The replayed row and source remain parameters. Every suspended outer guard has
exactly the frame and request charge of the shared exposure checker. -/
theorem outerExposureProc_saves (m walk capacity N K : ℕ) (c : RowAccessClass) (θ : ℝ)
    (b precision : ℕ) :
    let check := outerExposureProc m walk capacity N K c θ b precision
    let enc := ContributionStack.OrdinalStack.encRequest capacity
    ∃ C : ℕ, ∀ {root : Context m} {q : Query K} {row : KeptVisitInput} {source : Node K}
      {z : check.Z} {req}, root.query = some row → guardedSource q = some source →
      check.Saves (root, q) z req →
      ∃ r : RetainedScoreRequest, req = exposureRequest (retainedScoreRoute r) ∧
        RetainedRequestBound m walk capacity N precision false row source C
          ((check.enc z).length + 2 * (enc req).length + 1) r := by
  intro check enc
  let p := routedRetainedExposureProc m walk capacity N K c θ b precision
  obtain ⟨C, hC⟩ := routedRetainedExposureProc_saves m walk capacity N K c θ b precision
  refine ⟨C, fun {root q row source z req} hrow hsource hs => ?_⟩
  change p.Saves (exposureInput (root, q)) z req at hs
  rw [exposureInput_eq hrow hsource] at hs
  exact hC hs

end GuardedMotion

end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.SourceTour

end
