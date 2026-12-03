/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ForwardTerminal
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RowAccess
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcAnswer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcGuard
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# Exposure and digit reads at recovered sources

A score reader first resolves the source address to a bounded retained ordinal. It checks
exposure in that row before asking for the score digit. The digit request carries the ordinal.
The surrounding score request supplies the digit place. Restoring callbacks give a restoring run.
-/

public section

noncomputable section

namespace Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.SourceTour

open Cslib.LogSpaceEstimation Cslib.RowCompression Cslib.SignedDigitStream Cslib.StreamArithmetic
open Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace
open TerminalFrame NormalizedMoments

/-- Requests made when reading one score digit at a fully recovered source. -/
inductive RetainedScoreRequest
  /-- An administrative transition between procedures. -/
  | idle
  /-- A group-local ordinal scan. -/
  | retention (request : Option OrdinalRequest)
  /-- A first-signal or padded-rank digit for the exposure check. -/
  | exposure (ordinal : ℕ) (operand : Option (Bool × ℕ))
  /-- Read the requested score digit at this ordinal. The caller retains its place. -/
  | digit (ordinal : ℕ)

/-- Tag the request and frame the binary ordinal before the exposure operand when present. -/
enc_inductive encRetainedScoreRequest : RetainedScoreRequest where
  | idle
  | retention : (encOption encOrdinalRequest)
  | exposure : encNat, encNumReq
  | digit : encNat

/-- Tag an optional binary retained ordinal or a signed digit. -/
abbrev encRetainedScoreReply := encSum (encOption encNat) encDig

private def ordinalReply : Option ℕ ⊕ Dig → Option ℕ :=
  Sum.elim id fun _ => none

private theorem ordinalReply_space :
    ComputableInSpace ordinalReply encRetainedScoreReply (encOption encNat)
      fun x => (encRetainedScoreReply x).length :=
  sumElim (budget_id (.refl _)) (budget_const none)

private def scoreReply : Option ℕ ⊕ Dig → Dig :=
  Sum.elim (fun _ => zeroDig) id

private theorem scoreReply_space :
    ComputableInSpace scoreReply encRetainedScoreReply encDig
      fun x => (encRetainedScoreReply x).length :=
  sumElim (budget_const zeroDig) (budget_id (.refl _))

private def boundedOrdinal (cap : ℕ) (o : Option ℕ) : Option ℕ :=
  if o.getD cap < cap then o else none

private theorem boundedOrdinal_space (cap : ℕ) :
    ComputableInSpace (boundedOrdinal cap) (encOption encNat) (encOption encNat)
      fun x => (encOption encNat x).length :=
  let hr := budget_id (enc := encOption encNat) (.refl _)
  budget_iteProp (budget_natLt (budget_optionGetD cap hr) (budget_const cap)) hr
    (budget_const none)

private def scan (m walk capacity N K : ℕ) :
    Proc (encRetainedSourceInput K) encRetainedScoreRequest encRetainedScoreReply
      (encOption encNat) :=
  let proc := (retainedSourceProc m walk capacity N K).mapAsk
    (fun q => .retention q.2)
    (encRetainedScoreRequest_retention_inSpace (snd (encRetainedSourceInput K)
      (encOption encOrdinalRequest)))
  (proc.mapAns ordinalReply ordinalReply_space).map
    (fun q => boundedOrdinal (compatibleCapacity capacity 1 0) q.2)
    (budget_comp_linear (boundedOrdinal_space _) (snd (encRetainedSourceInput K)
      (encOption encNat)))

private noncomputable def exposure (c : RowAccessClass) (θ : ℝ) (b precision : ℕ) :
    Proc (encOption encNat) encRetainedScoreRequest encRetainedScoreReply encBool :=
  let p := (c.exposureProc θ b precision).comap
    (encP' := encOption encNat) (fun _ => ()) (budget_const ())
  let arg := encPair (encOption encNat) encNumReq
  let route := encRetainedScoreRequest_exposure_inSpace
    (budget_optionGetD 0 (fst (encOption encNat) encNumReq))
    (snd (encOption encNat) encNumReq)
  (p.mapAsk (fun (ordinal, r) => .exposure (ordinal.getD 0) r)
    (route.weaken ((BigOLe.refl (fun x => (arg x).length)).add (.refl _)))).mapAns
    scoreReply scoreReply_space

private def digit :
    Proc (encPair (encOption encNat) encBool) encRetainedScoreRequest encRetainedScoreReply
      encDig :=
  (Proc.ask (fun (ordinal, _) => .digit (ordinal.getD 0)) (fun q => scoreReply q.2)
    (encRetainedScoreRequest_digit_inSpace (budget_optionGetD 0 (fst (encOption encNat) encBool)))
    (budget_comp_linear scoreReply_space (snd (encPair (encOption encNat) encBool)
      encRetainedScoreReply))).guard zeroDig (snd (encOption encNat) encBool)

private noncomputable def exposedDigit (c : RowAccessClass) (θ : ℝ) (b precision : ℕ) :
    Proc (encOption encNat) encRetainedScoreRequest encRetainedScoreReply encDig :=
  ((exposure c θ b precision).seq digit .idle).guard zeroDig
    (budget_optionIsSome (budget_id (.refl _)))

/-- Resolve and bound the retained ordinal, then read the digit only after exposure succeeds.
A missing ordinal or a failed exposure yields the zero digit. -/
noncomputable def retainedScoreProc (m walk capacity N K : ℕ) (c : RowAccessClass) (θ : ℝ)
    (b precision : ℕ) :
    Proc (encRetainedSourceInput K) encRetainedScoreRequest encRetainedScoreReply encDig :=
  (scan m walk capacity N K).seq
    ((exposedDigit c θ b precision).comap
      (fun q => q.2) (snd (encRetainedSourceInput K) (encOption encNat))) .idle

/-- Interpret the requests using the caller's retention, exposure-operand, and score reads. -/
def retainedScoreOracle {S : Type} (m walk capacity N : ℕ) (q : KeptVisitInput)
    (retention : OrdinalRequest → Option ℕ → S → Bool × S)
    (operand : ℕ → Option (Bool × ℕ) → S → Dig × S)
    (value : ℕ → S → Dig × S) (req : RetainedScoreRequest) (s : S) :
    (Option ℕ ⊕ Dig) × S :=
  match req with
  | .idle => (.inr zeroDig, s)
  | .retention r => (ordinalRetentionReply m walk capacity N q retention r s).map .inl id
  | .exposure i r => (operand i r s).map .inr id
  | .digit i => (value i s).map .inr id

private theorem run_scan {S : Type} {K : ℕ} (m walk capacity N : ℕ)
    (q : KeptVisitInput) (k : Node K) (s : S) (keep : ℕ → ℕ → Bool)
    (retention : OrdinalRequest → Option ℕ → S → Bool × S)
    (operand : ℕ → Option (Bool × ℕ) → S → Dig × S) (value : ℕ → S → Dig × S)
    (hn : ∀ r, (retention r none s).2 = s)
    (hk : ∀ r i, i < descriptorCandidateCount m walk capacity N (groups q.budget)
      (q.producingGroup - r.lag) →
      retention r (some i) s = (keep (q.producingGroup - r.lag) i, s)) :
    ((scan m walk capacity N K).script (q, k)).run
        (retainedScoreOracle m walk capacity N q retention operand value) s =
      (boundedOrdinal (compatibleCapacity capacity 1 0)
        (retainedOrdinal m walk capacity N q k keep), s) := by
  let read (r : RetainedScoreRequest) (u : S) :=
    let result := retainedScoreOracle m walk capacity N q retention operand value r u
    (ordinalReply result.1, result.2)
  rw [scan, Proc.script_map, Script.run_bind, Proc.run_mapAns _ _ (oracle := read) (fun _ _ => rfl)]
  change (let result := (((retainedSourceProc m walk capacity N K).script (q, k)).mapAsk
      RetainedScoreRequest.retention).run read s
    (boundedOrdinal (compatibleCapacity capacity 1 0) result.1, result.2)) = _
  rw [Proc.run_mapAsk RetainedScoreRequest.retention _
    (oracle := ordinalRetentionReply m walk capacity N q retention) (fun _ _ => rfl),
    run_retainedSourceProc m walk capacity N q k s keep retention hn hk]

open Classical in
private theorem run_exposure {S : Type} (m walk capacity N : ℕ) (q : KeptVisitInput)
    (c : RowAccessClass) {θ : ℝ} (hθ : 0 ≤ θ) (b precision i : ℕ)
    (retention : OrdinalRequest → Option ℕ → S → Bool × S)
    (operand : ℕ → Option (Bool × ℕ) → S → Dig × S) (value : ℕ → S → Dig × S)
    (read : Bool → ℕ → Dig) (s : S)
    (hr : ∀ k j, j ≤ precision → operand i (some (k, j)) s = (read k j, s))
    (hn : (operand i none s).2 = s) :
    ((exposure c θ b precision).script (some i)).run
        (retainedScoreOracle m walk capacity N q retention operand value) s =
      (decide (c.Admits θ
        ((2 : ℝ) ^ (b + 3) * streamPrefix (fun j => (read false j).val) precision)
        ((2 : ℝ) ^ (b + 3) * streamPrefix (fun j => (read true j).val) precision)), s) := by
  let decode (r : RetainedScoreRequest) (u : S) :=
    let result := retainedScoreOracle m walk capacity N q retention operand value r u
    (scoreReply result.1, result.2)
  rw [exposure, Proc.run_mapAns _ _ (oracle := decode) (fun _ _ => rfl)]
  change (((c.exposureProc θ b precision).script ()).mapAsk
    (RetainedScoreRequest.exposure i)).run decode s = _
  rw [Proc.run_mapAsk (RetainedScoreRequest.exposure i) _ (oracle := operand i) (fun _ _ => rfl)]
  exact c.run_exposureProc hθ b precision read (operand i) s hr hn

open Classical in
/-- The scan and exposure operands restore the state. Exactly the supplied digit is returned
at a retained, exposed source, and the zero digit is returned elsewhere. -/
theorem run_retainedScoreProc {S : Type} {K : ℕ} (m walk capacity N : ℕ)
    (q : KeptVisitInput) (k : Node K) (c : RowAccessClass) {θ : ℝ} (hθ : 0 ≤ θ)
    (b precision : ℕ) (s : S) (keep : ℕ → ℕ → Bool)
    (retention : OrdinalRequest → Option ℕ → S → Bool × S)
    (operand : ℕ → Option (Bool × ℕ) → S → Dig × S) (value : ℕ → S → Dig × S)
    (readOperand : ℕ → Bool → ℕ → Dig) (readValue : ℕ → Dig)
    (hn : ∀ r, (retention r none s).2 = s)
    (hk : ∀ r i, i < descriptorCandidateCount m walk capacity N (groups q.budget)
      (q.producingGroup - r.lag) →
      retention r (some i) s = (keep (q.producingGroup - r.lag) i, s))
    (ho : ∀ i, (operand i none s).2 = s)
    (hd : ∀ i k j, j ≤ precision → operand i (some (k, j)) s = (readOperand i k j, s))
    (hv : ∀ i, value i s = (readValue i, s)) :
    let cap := compatibleCapacity capacity 1 0
    let resolved := retainedOrdinal m walk capacity N q k keep
    let ordinal := if resolved.getD cap < cap then resolved else none
    ((retainedScoreProc m walk capacity N K c θ b precision).script (q, k)).run
        (retainedScoreOracle m walk capacity N q retention operand value) s =
      (ordinal.elim zeroDig (fun i => if c.Admits θ
        ((2 : ℝ) ^ (b + 3) * streamPrefix (fun j => (readOperand i false j).val) precision)
        ((2 : ℝ) ^ (b + 3) * streamPrefix (fun j => (readOperand i true j).val) precision)
        then readValue i else zeroDig), s) := by
  intro cap resolved ordinal
  let oracle := retainedScoreOracle m walk capacity N q retention operand value
  have hidle : (oracle .idle s).2 = s := rfl
  rw [retainedScoreProc, Proc.script_seq, Proc.run_seqScript _ _
    (run_scan m walk capacity N q k s keep retention operand value hn hk) hidle, Proc.script_comap]
  change ((exposedDigit c θ b precision).script ordinal).run oracle s = _
  rw [exposedDigit, Proc.run_guard]
  cases h : ordinal with
  | none => rfl
  | some i =>
    simp only [Option.isSome_some, ↓reduceIte, Option.elim_some]
    rw [Proc.script_seq, Proc.run_seqScript _ _
      (run_exposure m walk capacity N q c hθ b precision i retention operand value
        (readOperand i) s (hd i) (ho i)) hidle, digit, Proc.run_guard]
    simp only [decide_eq_true_eq]
    split
    · simp [Proc.run_ask, retainedScoreOracle, scoreReply, *]
    · simp [*]

private theorem scan_result {m walk capacity N K : ℕ} {a : KeptVisitInput × Node K}
    {o : Option ℕ} (h : (scan m walk capacity N K).Res a o) :
    let cap := compatibleCapacity capacity 1 0
    (encOption encNat o).length ≤ (encNat cap).length + 1 ∧ ∀ i, o = some i → i < cap := by
  intro cap
  obtain ⟨r, _, rfl⟩ := h
  change (encOption encNat (boundedOrdinal cap r)).length ≤ (encNat cap).length + 1 ∧
    ∀ i, boundedOrdinal cap r = some i → i < cap
  cases r with
  | none => simp [boundedOrdinal]
  | some i =>
    by_cases hi : i < cap
    · simp only [boundedOrdinal, Option.getD_some, hi, ↓reduceIte, encOption_some,
        List.length_cons]
      refine ⟨Nat.succ_le_succ (Turing.MultiTapeTM.length_encNat_mono hi.le), ?_⟩
      intro j hj
      exact (Option.some.inj hj) ▸ hi
    · simp [boundedOrdinal, hi]

private theorem requestLength (r : RetainedScoreRequest) :
    (encRetainedScoreRequest r).length ≤
      match r with
      | .idle => 3
      | .retention q => 2 * (encOption encOrdinalRequest q).length + 5
      | .exposure i q => 2 * (encNat i).length + 2 * (encNumReq q).length + 7
      | .digit i => 2 * (encNat i).length + 5 := by
  have hempty : (encUnit ()).length = 0 := rfl
  cases r <;> simp only [encRetainedScoreRequest_apply, encRetainedScoreRequestPayload,
    encRetainedScoreRequest_toSum, length_encSum, Sum.elim_inl, Sum.elim_inr, length_encPair,
    hempty] <;> omega

private theorem exposure_saves {c : RowAccessClass} {θ : ℝ} {b precision i : ℕ}
    {z : (exposure c θ b precision).Z} {req : RetainedScoreRequest}
    (h : (exposure c θ b precision).Saves (some i) z req) :
    ∃ r : Option (Bool × ℕ), req = .exposure i r ∧
      (r = none ∨ ∃ k j, j ≤ precision ∧ r = some (k, j)) ∧
      ((exposure c θ b precision).enc z).length + (encNumReq r).length ≤ 7 * precision + 50 := by
  obtain ⟨r, hr, rfl⟩ := h
  obtain ⟨hq, hf⟩ := c.exposureProc_saves hr
  exact ⟨r, rfl, hq, hf⟩

private theorem digit_saves {i : ℕ} {approved : Bool} {z : digit.Z}
    {req : RetainedScoreRequest} (h : digit.Saves (some i, approved) z req) :
    approved = true ∧ req = .digit i ∧ (digit.enc z).length = 0 := by
  cases approved
  · exact h.elim
  · exact ⟨rfl, h, rfl⟩

/-- The scan phase pays for its saved frame and request from the addressed group's slack.
All later calls use a bounded ordinal and fixed exposure precision. The final digit
request does not store a copy of the source node or of the requested digit place. -/
theorem retainedScoreProc_saves (m walk capacity N K : ℕ) (c : RowAccessClass) (θ : ℝ)
    (b precision : ℕ) :
    let p := retainedScoreProc m walk capacity N K c θ b precision
    let cap := compatibleCapacity capacity 1 0
    ∃ C : ℕ, ∀ {q : KeptVisitInput} {k : Node K} {z : p.Z} {req : RetainedScoreRequest},
      p.Saves (q, k) z req →
      let charge := (p.enc z).length + (encRetainedScoreRequest req).length + 1
      match req with
      | .retention r =>
        ∃ f, retainedAddress k = some f ∧ ∃ lag ≤ f.groupLag,
          (r = none ∨ ∃ i, r = some ⟨lag, i⟩ ∧
            ((⟨lag, i⟩ : OrdinalRequest).replay q).validCandidate m walk capacity N = true) ∧
          charge ≤ C * dyadicSlack (groups q.budget) (q.producingGroup - lag)
      | .idle => charge ≤ C
      | .exposure i r =>
        i < cap ∧ (r = none ∨ ∃ k j, j ≤ precision ∧ r = some (k, j)) ∧ charge ≤ C
      | .digit i => i < cap ∧ charge ≤ C := by
  intro p cap
  obtain ⟨C, hC⟩ := retainedSourceProc_saves m walk capacity N K
  let base := (encNat cap).length
  refine ⟨2 * C + 4 * base + 14 * precision + 130, fun {q k z req} h => ?_⟩
  have hreq := requestLength req
  dsimp only [p, retainedScoreProc] at h
  rcases Proc.saves_seq h with ⟨z', hz', hlen⟩ | ⟨o, ho, hor⟩
  · obtain ⟨r, hr, rfl⟩ := hz'
    obtain ⟨f, hf, lag, hlag, hv, hb⟩ := hC hr
    let frame := ((retainedSourceProc m walk capacity N K).enc z').length
    let slack := dyadicSlack (groups q.budget) (q.producingGroup - lag)
    change (p.enc z).length = frame + 1 at hlen
    change frame + (encOption encOrdinalRequest r).length + 1 ≤ C * slack at hb
    change (encRetainedScoreRequest (.retention r)).length ≤
      2 * (encOption encOrdinalRequest r).length + 5 at hreq
    refine ⟨f, hf, lag, hlag, hv, ?_⟩
    have hpos : 1 ≤ slack := dyadicSlack_pos _ _
    have hconst := Nat.mul_le_mul_left (4 * base + 14 * precision + 130) hpos
    simp only [Nat.mul_one] at hconst
    have hsplit : (2 * C + 4 * base + 14 * precision + 130) * slack =
        2 * (C * slack) + (4 * base + 14 * precision + 130) * slack := by
      simp only [Nat.add_mul, Nat.mul_assoc]
      omega
    change (p.enc z).length + (encRetainedScoreRequest (.retention r)).length + 1 ≤
      (2 * C + 4 * base + 14 * precision + 130) * slack
    rw [hlen, hsplit]
    omega
  · obtain ⟨hoLen, hoBound⟩ := scan_result ho
    change (encOption encNat o).length ≤ base + 1 at hoLen
    rcases hor with ⟨rfl, hlen⟩ | ⟨z', hz', hlen⟩
    · change (p.enc z).length = 2 * (encOption encNat o).length + 2 at hlen
      change (p.enc z).length + (encRetainedScoreRequest .idle).length + 1 ≤ _
      change (encRetainedScoreRequest .idle).length ≤ 3 at hreq
      omega
    · have hstage : (exposedDigit c θ b precision).Saves o z' req := hz'
      change (p.enc z).length = 2 * (encOption encNat o).length +
        ((exposedDigit c θ b precision).enc z').length + 3 at hlen
      cases o with
      | none => exact hstage.elim
      | some i =>
        have hi := hoBound i rfl
        have hiLen : (encNat i).length ≤ base := Turing.MultiTapeTM.length_encNat_mono hi.le
        have hh : ((exposure c θ b precision).seq digit .idle).Saves (some i) z' req := hstage
        rcases Proc.saves_seq hh with ⟨z'', hz'', hlength⟩ | ⟨approved, _, hdigit⟩
        · obtain ⟨r, rfl, hvalid, hframe⟩ := exposure_saves hz''
          change ((exposedDigit c θ b precision).enc z').length =
            ((exposure c θ b precision).enc z'').length + 1 at hlength
          refine ⟨hi, hvalid, ?_⟩
          dsimp only at hreq ⊢
          omega
        · have hb : (encBool approved).length = 1 := by cases approved <;> rfl
          rcases hdigit with ⟨rfl, hlength⟩ | ⟨z'', hz'', hlength⟩
          · change ((exposedDigit c θ b precision).enc z').length =
              2 * (encBool approved).length + 2 at hlength
            change (p.enc z).length + (encRetainedScoreRequest .idle).length + 1 ≤ _
            change (encRetainedScoreRequest .idle).length ≤ 3 at hreq
            omega
          · obtain ⟨_, rfl, hzero⟩ := digit_saves hz''
            change ((exposedDigit c θ b precision).enc z').length =
              2 * (encBool approved).length + (digit.enc z'').length + 3 at hlength
            refine ⟨hi, ?_⟩
            dsimp only at hreq ⊢
            omega

/-- Use the ordinal evaluator's shared routes for retention and exposure. The outer
right tag carries the retained ordinal for the subsequent score digit read. -/
abbrev RoutedScoreRequest (capacity : ℕ) :=
  ContributionStack.OrdinalStack.Request capacity ⊕ ℕ

/-- Tag a shared evaluator request separately from a binary score ordinal. -/
noncomputable abbrev encRoutedScoreRequest (capacity : ℕ) :
    RoutedScoreRequest capacity ↪ List Bool :=
  encSum (ContributionStack.OrdinalStack.encRequest capacity) encNat

/-- Evaluate exposure in the recovered source's selected row. Rank requests read the
padded maximum of that row, which is independent of the retained entry ordinal. -/
def exposureRoute {capacity : ℕ} (ordinal : ℕ) (operand : Option (Bool × ℕ)) :
    ContributionStack.Route capacity :=
  operand.elim (.inl (.inr none)) fun (rank, place) =>
    if rank then ContributionStack.finalRankRoute false place
    else ContributionStack.clampedReadRoute (some ordinal) ⟨0, place⟩ true

private theorem exposureRoute_space (capacity : ℕ) :
    ComputableInSpace (fun x : ℕ × Option (Bool × ℕ) => exposureRoute x.1 x.2)
      (encPair encNat encNumReq) (ContributionStack.encRoute capacity)
      fun x => (encPair encNat encNumReq x).length := by
  let e := encPair encBool encNat
  have j := (snd encNat e).snd'
  have rank := ContributionStack.budget_finalRankRoute (K := capacity) false j
  have entry := ContributionStack.budget_clampedReadRoute (K := capacity)
    (budget_optionSome (fst encNat e))
    (ContributionStack.encRowSignalRead_mk_budget (budget_const 0) j)
    (currentGroup := true)
  exact optionElimSnd (budget_const (.inl (.inr none)))
    (budget_ite (snd encNat e).fst' rank entry)

/-- Install score-reader subcalls on the shared ordinal evaluator. The score digit
itself is requested only after both finite exposure tests have passed. -/
@[expose]
def retainedScoreRoute {capacity : ℕ} : RetainedScoreRequest → RoutedScoreRequest capacity
  | .idle => .inl (.inr (.inr (.inl (.inr none))))
  | .retention r => .inl (.inr (.inl r))
  | .exposure i r => .inl (.inr (.inr (exposureRoute i r)))
  | .digit i => .inr i

private theorem retainedScoreRoute_space (capacity : ℕ) :
    ComputableInSpace (retainedScoreRoute (capacity := capacity)) encRetainedScoreRequest
      (encRoutedScoreRequest capacity) fun q => (encRetainedScoreRequest q).length := by
  let e := encRoutedScoreRequest capacity
  let route := ContributionStack.encRoute capacity
  let retention := budget_sumInl (encC := encNat) (budget_sumInr (encB := encUnit)
    (budget_sumInl (encC := route) (budget_id (enc := encOption encOrdinalRequest) (.refl _))))
  let exposure := budget_sumInl (encC := encNat) (budget_sumInr (encB := encUnit)
    (budget_sumInr (encB := encOption encOrdinalRequest) (exposureRoute_space capacity)))
  let digit := budget_sumInr (encB := ContributionStack.OrdinalStack.encRequest capacity)
    (budget_id (enc := encNat) (.refl _))
  let idle := budget_const (encIn := encUnit) (encB := e) (Bs := fun u => (encUnit u).length)
    (.inl (.inr (.inr (.inl (.inr none)))))
  have h := sumElim idle
    (sumElim retention (sumElim exposure digit))
  refine (h.of_encIn_eq encRetainedScoreRequest_toSum (fun _ => rfl)).of_enc_eq ?_
  intro q
  cases q <;> rfl

private def routedScoreAnswer {capacity : ℕ} :
    ContributionStack.OrdinalStack.Reply capacity → Option ℕ ⊕ Dig
  | .inr (.inl ordinal) => .inl ordinal
  | .inr (.inr (.inr digit)) => .inr digit
  | _ => .inr zeroDig

private theorem routedScoreAnswer_space (capacity : ℕ) :
    ComputableInSpace (routedScoreAnswer (capacity := capacity))
      (ContributionStack.OrdinalStack.encReply capacity) encRetainedScoreReply
      fun x => (ContributionStack.OrdinalStack.encReply capacity x).length :=
  (sumElim (budget_const (encIn := encBool) (.inr zeroDig))
    (sumElim (budget_sumInl (budget_id (enc := encOption encNat) (.refl _)))
      (sumElim
        (budget_const (encIn := encFinite (DescriptorTerminal.Reply capacity)) (.inr zeroDig))
        (budget_sumInr (budget_id (enc := encDig) (.refl _)))))).of_enc_eq
    fun x => by rcases x with b | i | r | d <;> rfl

/-- Resolve and expose a retained source with the existing arithmetic procedures on
its selected row. The path's port alphabet and the row's capacity can differ. -/
noncomputable def routedRetainedScoreProc (m walk capacity N K : ℕ) (c : RowAccessClass)
    (θ : ℝ) (b precision : ℕ) :
    Proc (encRetainedSourceInput K) (encRoutedScoreRequest capacity)
      (ContributionStack.OrdinalStack.encReply capacity) encDig :=
  let p := retainedScoreProc m walk capacity N K c θ b precision
  let ask := budget_comp_linear (retainedScoreRoute_space capacity)
    (snd (encRetainedSourceInput K) encRetainedScoreRequest)
  ((p.mapAsk (retainedScoreRoute ∘ Prod.snd) ask).mapAns routedScoreAnswer
    (routedScoreAnswer_space capacity))

open Classical in
/-- The routed score reader uses the clamped first coordinate and the padded row rank
at a recovered source. The ordinal and row calls return their prescribed replies and
restore the registers; the score read is skipped when the finite margin test fails. -/
theorem routedRetainedScoreProc_runsTo {S ι : Type} {K : ℕ} (m walk capacity N : ℕ)
    (q : KeptVisitInput) (k : Node K) (c : RowAccessClass) {θ : ℝ} (hθ : 0 ≤ θ)
    (b precision : ℕ) (s : S) (keep : ℕ → ℕ → Bool) (x : RetentionInputDigits ι)
    (pos : ℕ → Option ι) (value : ℕ → Dig)
    (oracle :
      RoutedScoreRequest capacity → S → ContributionStack.OrdinalStack.Reply capacity × S)
    (hgroup : ∀ r, oracle (.inl (.inr (.inl r))) s =
      (ordinalRetentionReply m walk capacity N q
        (fun req i live => (i.elim false (keep (q.producingGroup - req.lag)), live)) r s).map
          (fun answer => .inr (.inl answer)) id)
    (hidle : oracle (.inl (.inr (.inr (.inl (.inr none))))) s = (.inr (.inr (.inr zeroDig)), s))
    (hentry : ∀ i < compatibleCapacity capacity 1 0, ∀ j ≤ precision,
      oracle (.inl (.inr (.inr (ContributionStack.clampedReadRoute (some i) ⟨0, j⟩ true)))) s =
        (.inr (.inr (.inr (x.firstRankOperand pos i j))), s))
    (hrank : ∀ j ≤ precision,
      oracle (.inl (.inr (.inr (ContributionStack.finalRankRoute false j)))) s =
        let digit := x.finalRankDigits pos capacity (compatibleCapacity capacity 1 0) j
        (.inr (.inr (.inr digit)), s))
    (hvalue : ∀ i < compatibleCapacity capacity 1 0,
      oracle (.inr i) s = (.inr (.inr (.inr (value i))), s)) :
    let p := routedRetainedScoreProc m walk capacity N K c θ b precision
    let cap := compatibleCapacity capacity 1 0
    let resolved := retainedOrdinal m walk capacity N q k keep
    let ordinal := if resolved.getD cap < cap then resolved else none
    let U : ℝ := 2 ^ (b + 3)
    p.raw.RunsTo (q, k) oracle (p.start (q, k), none) s
      (ordinal.elim zeroDig (fun i => if c.Admits θ
        (U * streamPrefix (fun j => (x.firstRankOperand pos i j).val) precision)
        (U * streamPrefix (fun j => (x.finalRankDigits pos capacity cap j).val) precision)
        then value i else zeroDig), s) := by
  intro p cap resolved ordinal U
  let base := retainedScoreProc m walk capacity N K c θ b precision
  let digits (i : ℕ) (rank : Bool) (j : ℕ) :=
    if rank then x.finalRankDigits pos capacity cap j else x.firstRankOperand pos i j
  let retention (req : OrdinalRequest) (i : Option ℕ) (live : S) :=
    (i.elim false (keep (q.producingGroup - req.lag)), live)
  let operand (i : ℕ) (req : Option (Bool × ℕ)) (live : S) :=
    (req.elim zeroDig (fun (rank, j) => digits i rank j), live)
  let read (r : RoutedScoreRequest capacity) (live : S) := (oracle r live).map routedScoreAnswer id
  let original (r : RetainedScoreRequest) := read (retainedScoreRoute r)
  let model := retainedScoreOracle m walk capacity N q retention operand
    (fun i live => (value i, live))
  let target := (ordinal.elim zeroDig (fun i => if c.Admits θ
    (U * streamPrefix (fun j => (x.firstRankOperand pos i j).val) precision)
    (U * streamPrefix (fun j => (x.finalRankDigits pos capacity cap j).val) precision)
    then value i else zeroDig), s)
  have he : (base.script (q, k)).run model s = target := by
    simpa only [digits, Bool.false_eq_true, ↓reduceIte] using
      run_retainedScoreProc m walk capacity N q k c hθ b precision s keep retention operand
        (fun i live => (value i, live)) digits value (fun _ => rfl) (fun _ _ _ => rfl)
        (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ => rfl)
  have run := base.runsTo_raw (q, k) model s
  rw [he] at run
  obtain ⟨_, hsave⟩ := retainedScoreProc_saves m walk capacity N K c θ b precision
  have run' := (run.congr (Inv := (· = s)) (oracle' := original) ?_ rfl).1
  · have hs : (base.script (q, k)).run original s = target :=
      (base.runsTo_raw (q, k) original s).unique run'
    have hp : (p.script (q, k)).run oracle s = target := by
      simp only [p, routedRetainedScoreProc]
      rw [Proc.run_mapAns _ _ (oracle := read) (fun _ _ => rfl)]
      change (((base.script (q, k)).mapAsk retainedScoreRoute).run read s) = _
      rw [Proc.run_mapAsk retainedScoreRoute _ (oracle := original) (fun _ _ => rfl), hs]
    change p.raw.RunsTo (q, k) oracle (p.start (q, k), none) s target
    rw [← hp]
    exact p.runsTo_raw (q, k) oracle s
  · intro z req live hf hs
    subst live
    have hb := hsave hf
    refine ⟨?_, ?_⟩
    · cases req with
      | idle => simp [original, read, model, retainedScoreRoute, retainedScoreOracle, hidle,
          routedScoreAnswer]
      | retention r =>
        simp only [original, read, model, retainedScoreRoute, retainedScoreOracle, hgroup r,
          retention]
        generalize ordinalRetentionReply m walk capacity N q _ r s = answer
        cases answer
        rfl
      | exposure i r =>
        obtain ⟨hi, hrequest, _⟩ := hb
        rcases hrequest with rfl | ⟨rank, j, hj, rfl⟩
        · simp [original, read, model, retainedScoreRoute, retainedScoreOracle, exposureRoute,
            operand, hidle, routedScoreAnswer]
        · cases rank
          · simp [original, read, model, retainedScoreRoute, retainedScoreOracle, exposureRoute,
              operand, digits, hentry i hi j hj, routedScoreAnswer]
          · simp [original, read, model, retainedScoreRoute, retainedScoreOracle, exposureRoute,
              operand, digits, hrank j hj, routedScoreAnswer, cap]
      | digit i =>
        obtain ⟨hi, _⟩ := hb
        simp [original, read, model, retainedScoreRoute, retainedScoreOracle, hvalue i hi,
          routedScoreAnswer]
    · cases req with
      | retention r =>
        change (ordinalRetentionReply m walk capacity N q retention r s).2 = s
        unfold ordinalRetentionReply
        cases r with
        | none => rfl
        | some req =>
          change (((descriptorKeptOrdinalProc m walk capacity N).script (req.replay q)).run
            (retention req) s).2 = s
          rw [run_descriptorKeptOrdinalProc m walk capacity N (req.replay q) (retention req) s
            (keep (q.producingGroup - req.lag)) rfl (fun _ _ => rfl)]
      | idle | exposure | digit => rfl

/-- Translating the exposure and ordinal requests preserves their local space bounds.
A group scan uses the slack of its replayed group. An exposure or score read uses a
fixed frame allowance determined by the row capacity and exposure precision. -/
theorem routedRetainedScoreProc_saves (m walk capacity N K : ℕ) (c : RowAccessClass) (θ : ℝ)
    (b precision : ℕ) :
    let p := routedRetainedScoreProc m walk capacity N K c θ b precision
    ∃ C : ℕ, ∀ {q : KeptVisitInput} {k : Node K} {z : p.Z}
      {req : RoutedScoreRequest capacity},
      p.Saves (q, k) z req →
      ∃ source : RetainedScoreRequest, req = retainedScoreRoute source ∧
        let charge := (p.enc z).length + 2 * (encRoutedScoreRequest capacity req).length + 1
        match source with
        | .retention r =>
          ∃ f, retainedAddress k = some f ∧ ∃ lag ≤ f.groupLag,
            (r = none ∨ ∃ i, r = some ⟨lag, i⟩ ∧
              ((⟨lag, i⟩ : OrdinalRequest).replay q).validCandidate
                m walk capacity N = true) ∧
            charge ≤ C * dyadicSlack (groups q.budget) (q.producingGroup - lag)
        | .idle => charge ≤ C
        | .exposure i r =>
          i < compatibleCapacity capacity 1 0 ∧
            (r = none ∨ ∃ k j, j ≤ precision ∧ r = some (k, j)) ∧ charge ≤ C
        | .digit i => i < compatibleCapacity capacity 1 0 ∧ charge ≤ C := by
  intro p
  let base := retainedScoreProc m walk capacity N K c θ b precision
  obtain ⟨B, hB⟩ := retainedScoreProc_saves m walk capacity N K c θ b precision
  obtain ⟨D, hD⟩ := (retainedScoreRoute_space capacity).length_le
  let C := (2 * D + 1) * B
  refine ⟨C, fun {q k z req} hs => ?_⟩
  change ∃ r, base.Saves (q, k) z r ∧ req = retainedScoreRoute r at hs
  obtain ⟨r, hr, rfl⟩ := hs
  refine ⟨r, rfl, ?_⟩
  have hbase := hB hr
  let charge := (p.enc z).length +
    2 * (encRoutedScoreRequest capacity (retainedScoreRoute r)).length + 1
  have htrans (d : ℕ)
      (h : (base.enc z).length + (encRetainedScoreRequest r).length + 1 ≤ B * d) :
      charge ≤ C * d := by
    have hb : (encRetainedScoreRequest r).length + 1 ≤ B * d := by omega
    have hd : (encRoutedScoreRequest capacity (retainedScoreRoute r)).length ≤ D * (B * d) :=
      (hD r).trans (Nat.mul_le_mul_left D hb)
    change (base.enc z).length +
      2 * (encRoutedScoreRequest capacity (retainedScoreRoute r)).length + 1 ≤ C * d
    simp only [C, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    omega
  cases r with
  | idle => simpa only [Nat.mul_one] using htrans 1 (by simpa only [Nat.mul_one] using hbase)
  | retention r =>
    obtain ⟨f, hf, lag, hlag, hv, hl⟩ := hbase
    exact ⟨f, hf, lag, hlag, hv, htrans _ hl⟩
  | exposure i r =>
    obtain ⟨hi, hrequest, hl⟩ := hbase
    exact ⟨hi, hrequest, by simpa only [Nat.mul_one] using htrans 1 (by
      simpa only [Nat.mul_one] using hl)⟩
  | digit i =>
    obtain ⟨hi, hl⟩ := hbase
    exact ⟨hi, by simpa only [Nat.mul_one] using htrans 1 (by
      simpa only [Nat.mul_one] using hl)⟩

end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.SourceTour

end
