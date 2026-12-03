/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ScoreStack
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ScoreStack
import all CslibFrontier.Computability.StreamArithmetic.ScoreTerminalTour
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp

/-!
# Run the inverse probe with a native retained-score callback

The original tally dispatcher supplies the probe and the restoring guard.
Its digit request enters the shared-stack score controller and keeps the
rest of its place budget. The row evaluator supplies the ordinary row calls.
-/

public section

noncomputable section

namespace Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.ContributionStack.ScoreStack

open Cslib.StreamArithmetic Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace
open ScoreTerminalTour (InverseProbeRequest inverseProbeCallback)
open ScoreTerminalTour.RoutedTally (encParams encOtherInput)

variable {α TPar RPar S φ β : Type} {encA : α ↪ List Bool} {encT : TPar ↪ List Bool}
  {encR : RPar ↪ List Bool} {encS : S ↪ List Bool} {e : NumExpr RowOutputInput}
  {m K capacity : ℕ}

local notation "ScoreQuery" k:arg =>
    ScoreTerminalTour.Request (SourceTour.Node k) (SourceTour.Candidate k)

variable (place : TPar → ℕ)
  (hplace : ComputableInSpace place encT encNat fun p => (encT p).length)
  (other : TPar × ScoreQuery K × (ℕ × S) →
    ScoreTerminalTour.Answer (SourceTour.Node K) × (ℕ × S))
  (hother : ComputableInSpace other
    (encOtherInput encT (SourceTour.encNode K) (SourceTour.encCandidate K) encS)
    (encPair (SourceTour.encScoredAnswer K) (encPair encNat encS))
    fun x => (encOtherInput encT (SourceTour.encNode K) (SourceTour.encCandidate K) encS
      x).length)
  (init : α → TPar) (hinit : ComputableInSpace init encA encT fun a => (encA a).length.log2)
  (tally : RawProc encT (SourceTour.encScoredQuery K)
    (SourceTour.encScoredAnswer K) (SourceTour.encScoredAnswer K))
  (row : ProcSystem encA encR (RowOutputStack.encRequest e capacity)
    (OrdinalStack.encReply capacity) encS)
  (walk N : ℕ) (classify : RowAccessClass) (θ : ℝ) (b precision : ℕ)
  (rowContext : RPar → Context m)
  (hcontext : ComputableInSpace rowContext encR encContext fun r => (encR r).length)

local notation "otherLeaf" => fun p q s => other (p, q, s)

include hother in
private theorem otherLeaf_space :
    ComputableInSpace (fun x => (otherLeaf) x.1 x.2.1 x.2.2)
      (encOtherInput encT (SourceTour.encNode K) (SourceTour.encCandidate K) encS)
      (encPair (SourceTour.encScoredAnswer K) (encPair encNat encS))
      fun x => (encOtherInput encT (SourceTour.encNode K) (SourceTour.encCandidate K) encS
        x).length :=
  hother

local notation "zeroRead" => fun _ _ _ _ => zeroDig

local notation "base" =>
  ScoreTerminalTour.RoutedTally.system (readAt := zeroRead)
    (other := otherLeaf) hplace (budget_const zeroDig) (otherLeaf_space other hother)
    init hinit tally

include hplace in
private theorem replayPlace_space :
    ComputableInSpace (fun x : TPar × ScoreQuery K => place x.1)
      (encParams encT (SourceTour.encNode K) (SourceTour.encCandidate K)) encNat
      fun x => (encParams encT (SourceTour.encNode K) (SourceTour.encCandidate K) x).length :=
  budget_comp_linear hplace (fst encT (SourceTour.encScoredQuery K))

local notation "joined" => system base row walk N classify θ b precision
  rowContext (fun x => place (Prod.fst x)) (hcontext) (replayPlace_space (K := K) place hplace)

include hplace hother init hinit tally row walk N classify θ b precision rowContext hcontext in
/-- The scored tally uses the usual tour dispatcher and runs its inverse digit
callback on the row evaluator's common stack. -/
def scoredSystem :
    ProcSystem encA
      (encParameters K (encParams encT (SourceTour.encNode K) (SourceTour.encCandidate K)) encR)
      (encRequest e K capacity) (encReply K capacity) (encPair encNat encS) := joined

local notation "assembled" =>
  scoredSystem place hplace other hother init hinit tally row walk N classify θ b precision
    rowContext hcontext

include hplace hother init hinit tally row walk N classify θ b precision rowContext hcontext in
/-- The encoded allowance of a suspended probe on the common stack. It includes
the carried request and the extra space for the common dispatcher tag. -/
def probeAllowance (q : ScoreQuery K) : ℕ :=
  2 * (encTourCall K (.inr (.inl q))).length + 7 + (2 * Nat.card (joined).κ + 2)

local notation "baseProbe" =>
  ScoreTerminalTour.RoutedTally.probeKind (readAt := zeroRead) (other := otherLeaf)
    hplace (budget_const zeroDig) (otherLeaf_space other hother) hinit tally

local notation "sharedProbe" =>
  tourKind base row walk N classify θ b precision rowContext (fun x => place (Prod.fst x))
    hcontext (replayPlace_space (K := K) place hplace) baseProbe

include hplace hother init hinit tally row walk N classify θ b precision rowContext hcontext in
private theorem probeParameters (q : ScoreQuery K) (waiting : List (joined).Frame) (a : α) :
    ((joined).par ((.inl (.inr (.inl q)), waiting), a)).1 = (init a, q) := by
  rw [system_tour_parameters, ScoreTerminalTour.RoutedTally.system_probe_parameters]

include hplace hother init hinit tally row walk N classify θ b precision rowContext hcontext in
private theorem probeSaved (q : ScoreQuery K) (waiting : List (joined).Frame) (a : α)
    (child : StackRequest e K capacity) :
    let query : TourCall K := .inr (.inl q)
    let params := (joined).par ((.inl query, waiting), a)
    let probe := (joined).proc sharedProbe
    ∀ {z : probe.Z}, probe.Saves params z child →
      ∃ sub : InverseProbeRequest, child = .inl (.inr (.inr sub)) ∧
        ((joined).encFrame (.inl query, some ⟨sharedProbe, z⟩)).length + 1 ≤
          probeAllowance place hplace other hother init hinit tally row walk N classify θ b
            precision rowContext hcontext q := by
  intro query params probe z hs
  obtain ⟨r, frame, rfl, hs', hframe⟩ := system_tour_saves base row walk N classify θ b
    precision rowContext (fun x => place (Prod.fst x)) hcontext
    (replayPlace_space (K := K) place hplace)
    waiting a query baseProbe child hs
  change ((base).proc baseProbe).Saves params.1 frame r at hs'
  rw [probeParameters place hplace other hother init hinit tally row walk N classify θ b precision
    rowContext hcontext q waiting a] at hs'
  obtain ⟨sub, rfl, hbaseLen⟩ := ScoreTerminalTour.RoutedTally.system_probe_saves
    (readAt := zeroRead) (other := otherLeaf) hplace (budget_const zeroDig)
    (otherLeaf_space other hother) hinit tally (init a) q hs'
  refine ⟨sub, rfl, ?_⟩
  rw [hframe]
  have hlen := tourFrame_length_le base row walk N classify θ b precision rowContext
    (fun x => place (Prod.fst x)) hcontext
    (replayPlace_space (K := K) place hplace) query baseProbe frame
  have hcarry : ((base).encFrame (query, some ⟨baseProbe, frame⟩)).length + 1 ≤
      2 * (encTourCall K query).length + 7 := hbaseLen
  let extra := 2 * Nat.card (joined).κ + 2
  calc
    _ ≤ ((base).encFrame (query, some ⟨baseProbe, frame⟩)).length + extra + 1 :=
      Nat.add_le_add_right hlen 1
    _ = ((base).encFrame (query, some ⟨baseProbe, frame⟩)).length + 1 + extra :=
      Nat.add_right_comm _ _ _
    _ ≤ 2 * (encTourCall K query).length + 7 + extra := Nat.add_le_add_right hcarry _
    _ = _ := rfl

include hplace hother init hinit tally row walk N classify θ b precision rowContext hcontext in
/-- The scored evaluator's probe guard checks the live word at the waiting request
and restores the shared registers. -/
theorem scoredSystem_guard_leaf (q : ScoreQuery K) (waiting : List (assembled).Frame)
    (saved : Option (Σ k, ((assembled).proc k).Z)) (a : α) (s : ℕ × S) :
    let guard : StackRequest e K capacity := .inl (.inr (.inr .guard))
    (assembled).kind guard = none ∧
      (assembled).leaf (((guard, (.inl (.inr (.inl q)), saved) :: waiting), s), a) =
        (.inl (.inr (.inl (ScoreTerminalTour.inverseProbeOffset
          (place (init a)) q s.1).isSome)), s) := by
  intro guard
  unfold scoredSystem at *
  have hguard := ScoreTerminalTour.RoutedTally.system_guard_leaf
    (readAt := zeroRead) (other := otherLeaf) hplace (budget_const zeroDig)
    (otherLeaf_space other hother) hinit tally q
    (tourWaiting base row walk N classify θ b precision rowContext
      (fun x => place (Prod.fst x)) hcontext (replayPlace_space (K := K) place hplace) waiting)
    none a s
  constructor
  · have hne : (Sum.inr (.inr .guard) : TourCall K) ≠ digitCall := by
      intro h
      unfold digitCall at h
      cases h
    change (joined).kind (.inl (.inr (.inr .guard))) = none
    rw [system_tour_kind _ _ _ _ _ _ _ _ _ _ _ _ _ hne, hguard.1]
    rfl
  · change (joined).leaf
      ((((.inl (.inr (.inr .guard)), (.inl (.inr (.inl q)), saved) :: waiting), s), a)) = _
    rw [system_tour_leaf, tourWaiting_cons, hguard.2]
    rfl

include hplace hother init hinit tally row walk N classify θ b precision rowContext hcontext in
/-- Execute one pending inverse-read probe on the common evaluator. The native
guard restores the state. Only an accepting guard needs a digit-call certificate.
The final reply is the scored traversal's inverse reply. -/
theorem scoredSystem_probe_calls
    (motion : Tour S (SourceTour.Node K) (SourceTour.Candidate K) φ β)
    (motionReply : φ → S → β × S) (read : SourceTour.Node K → S → ℕ → Dig)
    (origin : SourceTour.Node K) (i w : ℕ) (d : Dig) (a : α) (s : ℕ × S)
    (waiting : List (assembled).Frame) (digitFuel W : ℕ)
    (hstate : (encPair encNat encS s).length ≤ W)
    (hentryGuard : ((assembled).encFrame (.inl (.inr (.inr .guard)), none)).length ≤ W) :
    let q : ScoreQuery K := .pre (.score origin (.pending i w d)) (.score .read)
    let request : StackRequest e K capacity := .inl (.inr (.inl q))
    let t := place (init a)
    let result := ScoreTerminalTour.reply motion t read motionReply q s
    let allowance := probeAllowance place hplace other hother init hinit tally row walk N
      classify θ b precision rowContext hcontext q
    ((assembled).encFrame (request, none)).length ≤ W →
    allowance + digitFuel ≤ W →
    ((ScoreTerminalTour.inverseProbeOffset t q s.1).isSome →
      ∀ saved : Option (Σ k, ((assembled).proc k).Z),
      Calls (assembled).body (assembled).encFrame (encPair encNat encS) a W
        ((request, saved) :: waiting) ((((.inl digitCall), none), none), s)
        digitFuel (.inl (.inr (inverseProbeCallback t q read .digit s).1), s)) →
    Calls (assembled).body (assembled).encFrame (encPair encNat encS) a W waiting
      (((request, none), none), s) (allowance + digitFuel) (.inl (.inl result.1), result.2) := by
  intro q request t result allowance hentry hW hdigit
  unfold scoredSystem at *
  let originProc := ScoreTerminalTour.inverseProbe
    (encK := SourceTour.encNode K) (encI := SourceTour.encCandidate K)
  let query : TourCall K := .inr (.inl q)
  let evaluator := joined
  let callback := inverseProbeCallback t q read
  let baseOracle : TourCall K → ℕ × S →
      (ScoreTerminalTour.Answer (SourceTour.Node K) ⊕ (Bool ⊕ Dig)) × (ℕ × S) :=
    fun r live => match r with
      | .inr (.inr tag) => (callback tag live).map Sum.inr id
      | _ => (.inl none, live)
  let oracle : StackRequest e K capacity → ℕ × S →
      ((ScoreTerminalTour.Answer (SourceTour.Node K) ⊕ (Bool ⊕ Dig)) ⊕
        OrdinalStack.Reply capacity) × (ℕ × S) :=
    fun r live => match r with
      | .inl r => (baseOracle r live).map Sum.inl id
      | .inr _ => (.inr (.inl false), live)
  have hsemantic : originProc.raw.RunsTo q callback (originProc.start q, none) s result := by
    refine (ScoreTerminalTour.inverseProbe_runsTo motion t read motionReply callback
      origin i w d s rfl ?_).1
    intro k j hj
    change (Option.elim (ScoreTerminalTour.inverseProbeOffset t q s.1) (Sum.inl (β := Dig) false)
      (fun (u, n) => Sum.inr (α := Bool) (read u s.2 (t + 4 - n))), s) = _
    rw [hj]
    rfl
  let baseTag := baseProbe
  let tag := sharedProbe
  let params := evaluator.par ((request, waiting), a)
  have hparams : params.1 = (init a, q) :=
    probeParameters place hplace other hother init hinit tally row walk N classify θ b precision
      rowContext hcontext q waiting a
  have hbase := ScoreTerminalTour.RoutedTally.system_probe_runsTo
    (readAt := zeroRead) (other := otherLeaf) hplace (budget_const zeroDig)
    (otherLeaf_space other hother) hinit tally (init a) q s result callback baseOracle
    (fun _ _ => rfl) hsemantic
  have hrun := system_tour_runsTo base row walk N classify θ b precision rowContext
    (fun x => place (Prod.fst x)) hcontext (replayPlace_space (K := K) place hplace)
    waiting a query baseTag s (result.map Sum.inl id) baseOracle oracle (fun _ _ => rfl)
    (by rw [hparams]; exact hbase)
  have hkind : evaluator.kind request = some tag := by
    change (joined).kind (.inl query) = _
    have hne : query ≠ digitCall := by intro h; unfold query digitCall at h; cases h
    rw [system_tour_kind _ _ _ _ _ _ _ _ _ _ _ _ query hne]
    rw [ScoreTerminalTour.RoutedTally.system_probe_kind]
    rfl
  have hsaves (z : (evaluator.proc tag).Z) (child : StackRequest e K capacity)
      (hs : (evaluator.proc tag).Saves params z child) :
      ∃ sub : InverseProbeRequest, child = .inl (.inr (.inr sub)) ∧
        (evaluator.encFrame (request, some ⟨tag, z⟩)).length + 1 ≤ allowance := by
    exact probeSaved place hplace other hother init hinit tally row walk N classify θ b precision
      rowContext hcontext q waiting a child hs
  let Control := (evaluator.proc tag).Z ×
    Option ((ScoreTerminalTour.Answer (SourceTour.Node K) ⊕ (Bool ⊕ Dig)) ⊕
      OrdinalStack.Reply capacity)
  let initial : Control := ((evaluator.proc tag).start params, none)
  let guard : StackRequest e K capacity := .inl (.inr (.inr .guard))
  let rejected : Control := (initial.1, some (.inl (.inr (.inl false))))
  let enabled := (ScoreTerminalTour.inverseProbeOffset t q s.1).isSome
  have hstart : (evaluator.proc tag).view (params, initial) =
      .inl (initial.1, guard) := rfl
  have hreject : (evaluator.proc tag).view (params, rejected) = .inr (.inl (.inl none)) := rfl
  let Ready c live := live = s ∧ (enabled ∨ c = initial ∨ c = rejected)
  apply evaluator.calls_raw_of_control (Inv := Ready) (oracle := oracle)
    (AnswerOk := fun _ => True) hkind rfl hrun hentry ?_
    (fun _ _ h => h.1 ▸ hstate) ?_ ⟨rfl, Or.inr (Or.inl rfl)⟩ trivial
  · intro z child hs
    obtain ⟨_, _, hcost⟩ := hsaves z child hs
    omega
  · intro c z child live hv hs ⟨hrest, hphase⟩
    subst live
    obtain ⟨sub, rfl, hcost⟩ := hsaves z child hs
    have disabled : ¬ enabled → c = initial := by
      intro nh
      rcases hphase with he | hc | hc
      · exact (nh he).elim
      · exact hc
      · rw [hc, hreject] at hv
        cases hv
    cases sub with
    | guard =>
      obtain ⟨hk, hleaf⟩ := scoredSystem_guard_leaf place hplace other hother init hinit tally
        row walk N classify θ b precision rowContext hcontext q waiting (some ⟨tag, z⟩) a s
      refine ⟨⟨rfl, ?_⟩, 0, by omega, ?_⟩
      · by_cases he : enabled
        · exact Or.inl he
        · have hv' := hv
          rw [disabled he, hstart] at hv'
          obtain ⟨rfl, _⟩ := Prod.mk.inj (Sum.inl.inj hv')
          have hb : enabled = false := Bool.eq_false_iff.mpr he
          refine Or.inr (Or.inr ?_)
          change ((_, some (.inl (.inr (.inl enabled)))) : Control) = rejected
          rw [hb]
      change Calls evaluator.body evaluator.encFrame (encPair encNat encS) a W
        ((request, some ⟨tag, z⟩) :: waiting) (((guard, none), none), s) 0
        (.inl (.inr (.inl (ScoreTerminalTour.inverseProbeOffset t q s.1).isSome)), s)
      rw [← hleaf]
      exact evaluator.calls_leaf hk hentryGuard hstate
    | digit =>
      have he : enabled := by
        by_contra hn
        rw [disabled hn, hstart] at hv
        obtain ⟨_, heq⟩ := Prod.mk.inj (Sum.inl.inj hv)
        unfold guard at heq
        cases heq
      refine ⟨⟨rfl, Or.inl he⟩, digitFuel, by omega, ?_⟩
      change Calls (joined).body (joined).encFrame (encPair encNat encS) a W
        ((request, some ⟨tag, z⟩) :: waiting) (((.inl digitCall, none), none), s)
        digitFuel (.inl (.inr (inverseProbeCallback t q read .digit s).1), s)
      exact hdigit he (some ⟨tag, z⟩)

include hplace hother init hinit tally row walk N classify θ b precision rowContext hcontext in
/-- The scored tally's suspended frame on the common evaluator. -/
def scoredTallyFrame (z : tally.Z) : (assembled).Frame :=
  embedTourFrame base row walk N classify θ b precision rowContext (fun x => place x.1) hcontext
    (replayPlace_space (K := K) place hplace)
    (ScoreTerminalTour.RoutedTally.tallyFrame (readAt := zeroRead) (other := otherLeaf)
      hplace (budget_const zeroDig) (otherLeaf_space other hother) hinit tally z)

include hplace hother init hinit tally row walk N classify θ b precision rowContext hcontext in
/-- A suspended inverse probe on the common evaluator. -/
def scoredProbeFrame (q : ScoreQuery K) (phase : Bool) : (assembled).Frame :=
  embedTourFrame base row walk N classify θ b precision rowContext (fun x => place x.1) hcontext
    (replayPlace_space (K := K) place hplace)
    (ScoreTerminalTour.RoutedTally.probeFrame (readAt := zeroRead) (other := otherLeaf)
      hplace (budget_const zeroDig) (otherLeaf_space other hother) hinit tally q phase)

include hplace hother init hinit tally row walk N classify θ b precision rowContext hcontext in
/-- Run a tour query on the scored evaluator. Pending inverse reads use the
guarded probe and its digit callback. Other queries use the supplied tour leaf. -/
theorem scoredSystem_query_calls
    (motion : Tour S (SourceTour.Node K) (SourceTour.Candidate K) φ β)
    (motionReply : φ → S → β × S) (read : SourceTour.Node K → S → ℕ → Dig)
    (q : ScoreQuery K) (a : α) (s : ℕ × S) (waiting : List (assembled).Frame)
    (digitFuel W : ℕ) (hstate : (encPair encNat encS s).length ≤ W)
    (hentryGuard : ((assembled).encFrame (.inl (.inr (.inr .guard)), none)).length ≤ W) :
    let request : StackRequest e K capacity := .inl (.inr (.inl q))
    let t := place (init a)
    let result := ScoreTerminalTour.reply motion t read motionReply q s
    let allowance := probeAllowance place hplace other hother init hinit tally row walk N
      classify θ b precision rowContext hcontext q
    let fuel := if ScoreTerminalTour.isInverseRead q then allowance + digitFuel else 0
    ((assembled).encFrame (request, none)).length ≤ W →
    fuel ≤ W →
    (ScoreTerminalTour.isInverseRead q = false → other (init a, q, s) = result) →
    (ScoreTerminalTour.isInverseRead q →
      (ScoreTerminalTour.inverseProbeOffset t q s.1).isSome →
      ∀ saved : Option (Σ k, ((assembled).proc k).Z),
        Calls (assembled).body (assembled).encFrame (encPair encNat encS) a W
          ((request, saved) :: waiting) (((.inl digitCall, none), none), s)
          digitFuel (.inl (.inr (inverseProbeCallback t q read .digit s).1), s)) →
    Calls (assembled).body (assembled).encFrame (encPair encNat encS) a W waiting
      (((request, none), none), s) fuel (.inl (.inl result.1), result.2) := by
  intro request t result allowance fuel hentry hW hother_eq hdigit
  by_cases h : ScoreTerminalTour.isInverseRead q
  · have hf : fuel = allowance + digitFuel := ite_eq_left h
    rw [hf] at hW ⊢
    obtain ⟨origin, i, w, d, rfl⟩ := ScoreTerminalTour.isInverseRead_iff.mp h
    exact scoredSystem_probe_calls place hplace other hother init hinit tally row walk N
      classify θ b precision rowContext hcontext motion motionReply read origin i w d a s
      waiting digitFuel W hstate hentryGuard hentry hW (hdigit h)
  · have hn := Bool.eq_false_iff.mpr h
    have hf : fuel = 0 := ite_eq_right h
    rw [hf]
    unfold scoredSystem at *
    let evaluator := joined
    have hk : evaluator.kind request = none := by
      change (joined).kind (.inl (.inr (.inl q))) = none
      have hne : (Sum.inr (.inl q) : TourCall K) ≠ digitCall := by
        intro he
        unfold digitCall at he
        cases he
      rw [system_tour_kind _ _ _ _ _ _ _ _ _ _ _ _ _ hne]
      rw [ScoreTerminalTour.RoutedTally.system_query_kind, ite_eq_right h]
      rfl
    have hr : evaluator.leaf (((request, waiting), s), a) = (.inl (.inl result.1), result.2) := by
      change (joined).leaf ((((.inl (.inr (.inl q)), waiting), s), a)) = _
      rw [system_tour_leaf, ScoreTerminalTour.RoutedTally.system_query_leaf]
      change ((other (init a, q, s)).map Sum.inl id).map Sum.inl id = _
      rw [hother_eq hn]
      rfl
    rw [← hr]
    exact evaluator.calls_leaf hk hentry hstate

local notation "baseTally" =>
  ScoreTerminalTour.RoutedTally.tallyKind (readAt := zeroRead) (other := otherLeaf)
    hplace (budget_const zeroDig) (otherLeaf_space other hother) hinit tally

local notation "sharedTally" =>
  tourKind base row walk N classify θ b precision rowContext (fun x => place (Prod.fst x))
    hcontext (replayPlace_space (K := K) place hplace) baseTally

include hplace hother init hinit tally row walk N classify θ b precision rowContext hcontext in
private theorem tallyParameters (waiting : List (joined).Frame) (a : α) :
    ((joined).par ((.inl (.inl ()), waiting), a)).1 = (init a, .nop) := by
  rw [system_tour_parameters, ScoreTerminalTour.RoutedTally.system_tally_parameters]

include hplace hother init hinit tally row walk N classify θ b precision rowContext hcontext in
private theorem tallySaved (waiting : List (joined).Frame) (a : α)
    (req : StackRequest e K capacity) :
    let params := (joined).par ((.inl (.inl ()), waiting), a)
    let body := (joined).proc sharedTally
    ∀ {z : body.Z}, body.Saves params z req →
      ∃ source frame, req = .inl (.inr (.inl source)) ∧ tally.Saves (init a) frame source ∧
        ((.inl (.inl ()), some ⟨sharedTally, z⟩) : (joined).Frame) =
          scoredTallyFrame place hplace other hother init hinit tally row walk N classify θ b
            precision rowContext hcontext frame := by
  intro params body z hs
  obtain ⟨r, saved, hr, hsave, he⟩ := system_tour_saves base row walk N classify θ b precision
    rowContext (fun x => place (Prod.fst x)) hcontext (replayPlace_space (K := K) place hplace)
    waiting a (.inl ()) baseTally req hs
  rw [tallyParameters place hplace other hother init hinit tally row walk N classify θ b precision
    rowContext hcontext waiting a] at hsave
  obtain ⟨source, frame, rfl, hsrc, hbaseFrame⟩ :=
    ScoreTerminalTour.RoutedTally.system_tally_saves (readAt := zeroRead) (other := otherLeaf)
      hplace (budget_const zeroDig) (otherLeaf_space other hother) hinit tally (init a) hsave
  refine ⟨source, frame, hr, hsrc, he.trans ?_⟩
  unfold scoredTallyFrame tourFrame
  rw [hbaseFrame]

include hplace hother init hinit tally row walk N classify θ b precision rowContext hcontext in
/-- Run a full scored traversal on the common evaluator from its raw tally run.
Every suspended tally frame and child is charged to the supplied traversal budget.
The inverse reads use the native probe with their own digit budgets. -/
theorem scoredSystem_tally_calls
    (motion : Tour S (SourceTour.Node K) (SourceTour.Candidate K) φ β)
    (motionReply : φ → S → β × S) (read : SourceTour.Node K → S → ℕ → Dig)
    (a : α) (s : ℕ × S) (out : ScoreTerminalTour.Answer (SourceTour.Node K) × (ℕ × S))
    (waiting : List (assembled).Frame) (n W : ℕ) (Inv : ℕ × S → Prop)
    (digitFuel : ScoreQuery K → ℕ × S → ℕ)
    (hs : Inv s) (hW : n ≤ W)
    (hstate : ∀ live, Inv live → (encPair encNat encS live).length ≤ W)
    (hentry : ((assembled).encFrame (.inl (.inl ()), none)).length ≤ W)
    (hentryGuard : ((assembled).encFrame (.inl (.inr (.inr .guard)), none)).length ≤ W) :
    let t := place (init a)
    let semantic := ScoreTerminalTour.reply motion t read motionReply
    let suspend := scoredTallyFrame place hplace other hother init hinit tally row walk N
      classify θ b precision rowContext hcontext
    let allowance := probeAllowance place hplace other hother init hinit tally row walk N
      classify θ b precision rowContext hcontext
    let childFuel := fun q live =>
      if ScoreTerminalTour.isInverseRead q then allowance q + digitFuel q live else 0
    tally.RunsTo (init a) semantic (tally.start (init a), none) s out →
    (∀ z q live, tally.Saves (init a) z q → Inv live → Inv (semantic q live).2) →
    (∀ z q live, tally.Saves (init a) z q → ScoreTerminalTour.isInverseRead q = false →
      Inv live → other (init a, q, live) = semantic q live) →
    (∀ z q, tally.Saves (init a) z q →
      ((assembled).encFrame (.inl (.inr (.inl q)), none)).length ≤ W) →
    (∀ z q live, tally.Saves (init a) z q → Inv live →
      ((assembled).encFrame (suspend z)).length + 1 + childFuel q live ≤ n) →
    (∀ z q live, tally.Saves (init a) z q → Inv live → ScoreTerminalTour.isInverseRead q →
      (ScoreTerminalTour.inverseProbeOffset t q live.1).isSome →
      ∀ saved : Option (Σ k, ((assembled).proc k).Z),
        Calls (assembled).body (assembled).encFrame (encPair encNat encS) a W
          ((.inl (.inr (.inl q)), saved) :: suspend z :: waiting)
          (((.inl digitCall, none), none), live) (digitFuel q live)
          (.inl (.inr (inverseProbeCallback t q read .digit live).1), live)) →
    Calls (assembled).body (assembled).encFrame (encPair encNat encS) a W waiting
      (((.inl (.inl ()), none), none), s) n (.inl (.inl out.1), out.2) := by
  intro t semantic suspend allowance childFuel hraw hinv hleaf hqueries hbudget hdigit
  unfold scoredSystem at *
  let evaluator := joined
  let request : StackRequest e K capacity := .inl (.inl ())
  let params := evaluator.par ((request, waiting), a)
  let tag := sharedTally
  let routed : TourCall K → ℕ × S →
      (ScoreTerminalTour.Answer (SourceTour.Node K) ⊕ (Bool ⊕ Dig)) × (ℕ × S) :=
    fun r live => (semantic (ScoreTerminalTour.RoutedTally.scoreRequest r) live).map Sum.inl id
  let oracle : StackRequest e K capacity → ℕ × S →
      ((ScoreTerminalTour.Answer (SourceTour.Node K) ⊕ (Bool ⊕ Dig)) ⊕
        OrdinalStack.Reply capacity) × (ℕ × S) :=
    fun r live => match r with
      | .inl r => (routed r live).map Sum.inl id
      | .inr _ => (.inr (.inl false), live)
  have hbase := ScoreTerminalTour.RoutedTally.system_tally_runsTo
    (readAt := zeroRead) (other := otherLeaf) hplace (budget_const zeroDig)
    (otherLeaf_space other hother) hinit tally (init a) s out semantic routed
    (fun _ _ => rfl) hraw
  have hrun := system_tour_runsTo base row walk N classify θ b precision rowContext
    (fun x => place (Prod.fst x)) hcontext (replayPlace_space (K := K) place hplace)
    waiting a (.inl ()) baseTally s (out.map Sum.inl id) routed oracle (fun _ _ => rfl)
    (by
      rw [tallyParameters place hplace other hother init hinit tally row walk N classify θ b
        precision rowContext hcontext waiting a]
      exact hbase)
  have hkind : evaluator.kind request = some tag := by
    change (joined).kind (.inl (.inl ())) = _
    have hne : (Sum.inl () : TourCall K) ≠ digitCall := by
      intro he
      unfold digitCall at he
      cases he
    rw [system_tour_kind _ _ _ _ _ _ _ _ _ _ _ _ _ hne]
    rw [ScoreTerminalTour.RoutedTally.system_tally_kind]
    rfl
  have hsaved (z : (evaluator.proc tag).Z) (child : StackRequest e K capacity)
      (hz : (evaluator.proc tag).Saves params z child) :
      ∃ q frame, child = .inl (.inr (.inl q)) ∧ tally.Saves (init a) frame q ∧
        ((request, some ⟨tag, z⟩) : evaluator.Frame) = suspend frame :=
    tallySaved place hplace other hother init hinit tally row walk N classify θ b precision
      rowContext hcontext waiting a child hz
  apply evaluator.calls_raw (Inv := Inv) (oracle := oracle) (AnswerOk := fun _ => True)
    hkind rfl hrun hentry ?_ hstate ?_ hs trivial
  · intro z child hz
    obtain ⟨q, frame, _, hsrc, he⟩ := hsaved z child hz
    rw [he]
    have hb := hbudget frame q s hsrc hs
    change (evaluator.encFrame (suspend frame)).length + 1 + childFuel q s ≤ n at hb
    omega
  · intro z child live hz hlive
    obtain ⟨q, frame, rfl, hsrc, he⟩ := hsaved z child hz
    have hb := hbudget frame q live hsrc hlive
    refine ⟨hinv frame q live hsrc hlive, childFuel q live, ?_, ?_⟩
    · rw [he]
      exact hb
    · have hq := scoredSystem_query_calls place hplace other hother init hinit tally row walk N
        classify θ b precision rowContext hcontext motion motionReply read q a live
        (suspend frame :: waiting) (digitFuel q live) W (hstate live hlive) hentryGuard
        (hqueries frame q hsrc)
        (by change childFuel q live ≤ W; omega)
        (fun hn => hleaf frame q live hsrc hn hlive)
        (hdigit frame q live hsrc hlive)
      change Calls evaluator.body evaluator.encFrame (encPair encNat encS) a W
        ((request, some ⟨tag, z⟩) :: waiting)
        (((.inl (.inr (.inl q)), none), none), live) (childFuel q live)
        (.inl (.inl (semantic q live).1), (semantic q live).2)
      rw [he]
      exact hq

include hplace hother init hinit tally row walk N classify θ b precision rowContext hcontext in
/-- The selected digit replays the immediate probe request, using the same row
context as the stack before the probe was suspended. -/
theorem scoredSystem_digit_input (waiting : List (assembled).Frame) (a : α)
    (q : ScoreQuery K) (saved : Option (Σ k, ((assembled).proc k).Z)) :
    let evaluator := assembled
    let rowPar := (fun (_, rp, _) => rp) (evaluator.par ((.inl digitCall, waiting), a))
    let parent : evaluator.Frame := (.inl (.inr (.inl q)), saved)
    let (_, _, input) := evaluator.par ((.inl digitCall, parent :: waiting), a)
    input = RowOutputStack.inverseScoreInput (rowContext rowPar) (place (init a)) q := by
  rfl

include hplace hother init hinit tally row walk N classify θ b precision rowContext hcontext in
/-- The row requests visible below the scored tally and digit controllers. -/
def scoredRowWaiting (waiting : List (assembled).Frame) : List row.Frame :=
  rowWaiting base row walk N classify θ b precision rowContext
    (fun x => place x.1) hcontext (replayPlace_space (K := K) place hplace) waiting

include hplace hother init hinit tally row walk N classify θ b precision rowContext hcontext in
/-- An accepted inverse probe invokes the retained-score reader at its decoded
source and digit place. Certificates on the original row evaluator discharge its
saved row requests. The encoded budget includes the translation of their waiting
frames and the live tally word. -/
theorem scoredSystem_selected_digit_calls
    (waiting : List (assembled).Frame) (a : α) (s : ℕ × S)
    (q : ScoreQuery K) (saved : Option (Σ k, ((assembled).proc k).Z))
    (query : KeptVisitInput) (origin : SourceTour.Node K) (i : ℕ)
    (read : SourceTour.Node K → S → ℕ → Dig)
    (fuel W rowBound : ℕ) (need : RowOutputStack.Request e capacity → ℕ)
    (rowReply : RowOutputStack.Request e capacity → S → OrdinalStack.Reply capacity × S)
    (hpar : ∀ r l, row.par ((r, l.map fun f => (f.1, none)), a) = row.par ((r, l), a))
    (hleaf : ∀ r l live, row.leaf (((r, l.map fun f => (f.1, none)), live), a) =
      row.leaf (((r, l), live), a))
    (hoff : ScoreTerminalTour.inverseProbeOffset (place (init a)) q s.1 = some (origin, i))
    (hstate : (encPair encNat encS s).length ≤ W)
    (hentry : ((assembled).encFrame (.inl digitCall, none)).length ≤ W)
    (hguard : ((assembled).encFrame (.inr (.inl ()), none)).length ≤ W)
    (hguardFuel : 3 ≤ fuel) :
    let evaluator := assembled
    let rowPar := (fun (_, rp, _) => rp) (evaluator.par ((.inl digitCall, waiting), a))
    let parent : evaluator.Frame := (.inl (.inr (.inl q)), saved)
    let digitWaiting := parent :: waiting
    let rowStack := scoredRowWaiting place hplace other hother init hinit tally row walk N
      classify θ b precision rowContext hcontext waiting
    let rowFactor := 2 * Nat.card evaluator.κ + 5
    let credit := 2 * (encRequest e K capacity (.inl digitCall)).length +
      2 * Nat.card evaluator.κ + 5
    let j := place (init a) + 4 - i
    let score := RowOutputStack.scoreProc e m walk capacity N K classify θ b precision
    (rowContext rowPar).query = some query →
    credit + fuel ≤ W →
    rowFactor * (rowBound + 1) + 2 * (encNat s.1).length + 1 ≤ W →
    let readRow := fun r live => (rowReply r live.2).map id (live.1, ·)
    score.raw.RunsTo ((query, origin), j) readRow
      (score.start ((query, origin), j), none) s (read origin s.2 j, s) →
    (∀ frame r, score.Saves ((query, origin), j) frame r →
      (score.enc frame).length + 2 * (RowOutputStack.encRequest e capacity r).length + 4 +
        rowFactor * need r ≤ fuel) →
    (∀ frame r, score.Saves ((query, origin), j) frame r →
      (rowReply r s.2).2 = s.2 ∧
        Calls row.body row.encFrame encS a rowBound rowStack (((r, none), none), s.2)
          (need r) (rowReply r s.2)) →
    Calls evaluator.body evaluator.encFrame (encPair encNat encS) a W digitWaiting
      (((.inl digitCall, none), none), s) (credit + fuel)
      (.inl (.inr (inverseProbeCallback (place (init a)) q read .digit s).1), s) := by
  intro evaluator rowPar parent digitWaiting rowStack rowFactor credit j score
    hquery hW hrowBound readRow hscore hcost hrow
  have hw : s.1 = 0 := by
    by_contra hn
    rw [ScoreTerminalTour.inverseProbeOffset_ne_zero _ _ hn] at hoff
    cases hoff
  let input := (fun (_, _, input) => input) (evaluator.par ((.inl digitCall, digitWaiting), a))
  have hinput : input = some ((query, origin), j) :=
    (scoredSystem_digit_input place hplace other hother init hinit tally row walk N classify θ b
      precision rowContext hcontext waiting a q saved).trans
      (RowOutputStack.inverseScoreInput_of_offset hquery hoff)
  let model : Unit ⊕ RowOutputStack.Request e capacity → ℕ × S →
      (Bool ⊕ OrdinalStack.Reply capacity) × (ℕ × S) :=
    fun r live => r.elim (fun _ => (.inl (decide (live.1 = 0)), live))
      (fun r => (readRow r live).map Sum.inr id)
  have hrun := RowOutputStack.inverseScoreProc_runsTo e m walk capacity N K classify θ b
    precision input s model (fun _ => rfl) (fun p => read p.1.2 s.2 p.2)
    (fun p he _ => by
      obtain rfl : p = ((query, origin), j) := Option.some.inj (he.symm.trans hinput)
      exact hscore)
  rw [hinput, ite_eq_left hw] at hrun
  let digit := RowOutputStack.inverseScoreProc e m walk capacity N K classify θ b precision
  have hrun' : digit.raw.RunsTo input model (digit.start input, none) s
      (.inr (read origin s.2 j), s) := by
    rw [hinput]
    exact hrun
  have hreply : (inverseProbeCallback (place (init a)) q read .digit s).1 =
      .inr (read origin s.2 j) := by
    unfold inverseProbeCallback
    rw [hoff]
    rfl
  rw [hreply]
  unfold scoredSystem at *
  apply system_digit_calls base row walk N classify θ b precision rowContext
    (fun x => place x.1) hcontext (replayPlace_space (K := K) place hplace) digitWaiting a s
    (.inr (read origin s.2 j)) fuel W (fun r => rowFactor * need r)
    model rfl hstate hentry hguard hW hrun'
  · intro frame source hs
    obtain ⟨p, hp, hsave | ⟨r, z, hr, hsave, he⟩⟩ :=
      RowOutputStack.inverseScoreProc_saves e m walk capacity N K classify θ b precision hs
    · obtain ⟨rfl, hlen⟩ := hsave
      rw [hlen]
      exact hguardFuel
    · obtain rfl : p = ((query, origin), j) := Option.some.inj (hp.symm.trans hinput)
      obtain rfl := hr
      rw [he]
      exact hcost z r hsave
  · intro z r hs
    obtain ⟨source, frame, hr, hsave, _⟩ := system_digit_charge base row walk N classify θ b
      precision rowContext (fun x => place x.1) hcontext (replayPlace_space (K := K) place hplace)
      digitWaiting a (.inr (.inr r)) hs
    obtain rfl : source = .inr r := (Sum.inr.inj hr).symm
    obtain ⟨p, hp, hsave | ⟨r', frame', hr', hsave, _⟩⟩ :=
      RowOutputStack.inverseScoreProc_saves e m walk capacity N K classify θ b precision hsave
    · obtain ⟨hn, _⟩ := hsave
      cases hn
    have he : r' = r := (Sum.inr.inj hr').symm
    subst r'
    obtain rfl : p = ((query, origin), j) := Option.some.inj (hp.symm.trans hinput)
    obtain ⟨hrestore, hcall⟩ := hrow frame' r hsave
    refine ⟨?_, ?_⟩
    · change (s.1, (rowReply r s.2).2) = s
      rw [hrestore]
    · apply system_row_calls base row walk N classify θ b precision rowContext
        (fun x => place x.1) hcontext (replayPlace_space (K := K) place hplace)
        a hpar hleaf r _ _ s.1 hrowBound hcall
      change rowStack = rowStack.map (fun f => (f.1, none))
      exact (rowWaiting_erase base row walk N classify θ b precision rowContext
        (fun x => place x.1) hcontext (replayPlace_space (K := K) place hplace) waiting).symm

section InverseCharge

variable
  (motionFamily : TPar → Tour S (SourceTour.Node K) (SourceTour.Candidate K) φ β)
  (score : TPar → SourceTour.Node K → S → ℕ → Dig)
  (cap : TPar → ℕ) (valid : TPar → SourceTour.Node K → Prop)
  (target : TPar → SourceTour.Node K)
  (hcap : ComputableInSpace cap encT encNat fun p => (encT p).length)
  (htarget : ComputableInSpace target encT (SourceTour.encNode K) fun p => (encT p).length)

local notation "scoreFrame" k:arg =>
  ScoreTerminalTour.encFrame (SourceTour.encNode k) (SourceTour.encCandidate k)

local notation "scoreViewInput" et:arg k:arg =>
  Tour.encViewInput et (scoreFrame k) (SourceTour.encScoredAnswer k)

local notation "nativeTally" hv:arg =>
  ScoreTerminalTour.tallyProc motionFamily score place cap valid target hcap htarget hv

local notation "nativeBase" hv:arg =>
  ScoreTerminalTour.RoutedTally.system (readAt := zeroRead) (other := otherLeaf)
    hplace (budget_const zeroDig) (otherLeaf_space other hother) init hinit (nativeTally hv)

local notation "nativeStack" hv:arg =>
  scoredSystem place hplace other hother init hinit (nativeTally hv) row walk N classify θ b
    precision rowContext hcontext

include hplace hother init hinit row walk N classify θ b precision rowContext hcontext
  hcap htarget in
/-- Both suspended frames on the common stack are paid for by the relative
offset and the carried probe request. The digit procedure keeps the full
absolute-place budget and any additional structural allowance. -/
theorem scoredSystem_inverse_read_charges
    (hview : ComputableInSpace
      (fun (p, f, o) =>
        (ScoreTerminalTour.tour (motionFamily p) (place p) (score p)).act (cap p) f o)
      (scoreViewInput encT K)
      (Tour.encViewOutput (scoreFrame K)
        (SourceTour.encScoredQuery K) (SourceTour.encScoredAnswer K))
      fun x => ((scoreViewInput encT K) x).length)
    (extra : ℕ)
    {p : TPar} {origin : SourceTour.Node K} {word i D : ℕ}
    {q : ScoreQuery K}
    {f : Tour.Frame (ScoreTerminalTour.Node (SourceTour.Node K))
      (ScoreTerminalTour.Candidate (SourceTour.Candidate K))}
    (hs : (ScoreTerminalTour.tour (motionFamily p) (place p) (score p)).toControl.Saves
      (ScoreTerminalTour.Legal (motionFamily p) (place p) (valid p)) (cap p) f q)
    (hd : ScoreTerminalTour.inverseProbeOffset (place p) q word = some (origin, i))
    (hD : 660 ≤ D) :
    let z := ScoreTerminalTour.tallyState motionFamily score place cap valid target
      hcap htarget hview f
    let tf := scoredTallyFrame place hplace other hother init hinit (nativeTally hview)
      row walk N classify θ b precision rowContext hcontext z
    let pf := scoredProbeFrame place hplace other hother init hinit (nativeTally hview)
      row walk N classify θ b precision rowContext hcontext q true
    let j := place p + 4 - i
    let probeFuel := probeAllowance place hplace other hother init hinit (nativeTally hview)
      row walk N classify θ b precision rowContext hcontext q
    let overhead := 2 * Nat.card (nativeStack hview).κ + 2
    word = 0 ∧
      ((nativeStack hview).encFrame tf).length + 1 + (probeFuel + (D * j + extra)) ≤
        D * (place p + 4) + (678 + 48 * (SourceTour.encNode K origin).length +
          36 * Nat.card Dig + 8 * (encNat (cap p + 1)).length) + 2 * overhead + extra ∧
      ((nativeStack hview).encFrame pf).length + 1 + (D * j + extra) ≤
        probeFuel + (D * j + extra) := by
  intro z tf pf j probeFuel overhead
  let carry := 2 * (encTourCall K (.inr (.inl q))).length + 7
  have hc : probeFuel = carry + overhead := rfl
  obtain ⟨hw, ht, hp⟩ := ScoreTerminalTour.RoutedTally.inverse_read_charges
    (motion := motionFamily) (readAt := zeroRead) (other := otherLeaf)
    hplace (budget_const zeroDig) (otherLeaf_space other hother) (init := init) hinit
    cap valid score target hcap htarget hview hs hd hD
  let baseTf := ScoreTerminalTour.RoutedTally.tallyFrame (readAt := zeroRead) (other := otherLeaf)
    hplace (budget_const zeroDig) (otherLeaf_space other hother) hinit (nativeTally hview) z
  let basePf := ScoreTerminalTour.RoutedTally.probeFrame (readAt := zeroRead) (other := otherLeaf)
    hplace (budget_const zeroDig) (otherLeaf_space other hother) hinit (nativeTally hview) q true
  have ht' : ((nativeStack hview).encFrame tf).length ≤
      ((nativeBase hview).encFrame baseTf).length + overhead :=
    embedTourFrame_length_le (nativeBase hview) row walk N classify θ b precision rowContext
      (fun x => place (Prod.fst x)) hcontext (replayPlace_space (K := K) place hplace) baseTf
  have hp' : ((nativeStack hview).encFrame pf).length ≤
      ((nativeBase hview).encFrame basePf).length + overhead :=
    embedTourFrame_length_le (nativeBase hview) row walk N classify θ b precision rowContext
      (fun x => place (Prod.fst x)) hcontext (replayPlace_space (K := K) place hplace) basePf
  change ((nativeBase hview).encFrame baseTf).length + 1 + (D * j + carry) ≤
    D * (place p + 4) + (678 + 48 * (SourceTour.encNode K origin).length + 36 * Nat.card Dig +
      8 * (encNat (cap p + 1)).length) at ht
  change ((nativeBase hview).encFrame basePf).length + 1 + D * j ≤ D * j + carry at hp
  refine ⟨hw, ?_, ?_⟩ <;> omega

end InverseCharge

end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.ContributionStack.ScoreStack

end
