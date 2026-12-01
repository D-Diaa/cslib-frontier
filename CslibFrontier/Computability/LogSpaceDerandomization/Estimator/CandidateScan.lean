/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorRow
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorDigits
public import CslibFrontier.Computability.LogSpaceDerandomization.RowCompression.CandidateLookup
public import CslibFrontier.Computability.Catalytic.VertexEqualityProc
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcGuard
import Mathlib.Tactic.DeriveFintype

/-!
# Scanning the retained ordinals of an estimator row

The bounded scan answers one bit of the candidate at a requested ordinal. It reconstructs the
count from the table budget and the group that produces the list. It sends retention requests
to the current group, keeping the candidate index local.

## Main definitions

* `RowOrdinalQuery`: the reconstructed parameters of an ordinal bit request.
* `descriptorKeptBitProc`: the candidate scan with the descriptor count as its bound.
* `descriptorCandidateTest`: the validity test for an old ordinal or a new descriptor.
* `candidateEqProc`: the guarded catalytic equality test for two candidates.

## Main results

* `run_descriptorKeptBitProc`: agreement with the kept candidates of the descriptor row.
* `length_descriptorKeptBitProc_le`: the saved frame and child request fit in the group's slack.
* `descriptorCandidateTest_spec`: the validity test agrees with the position of a candidate.
* `run_candidateEqProc`: the comparison restores the catalytic memory and checks equality.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib.Complexity Cslib.Probability Cslib.RowCompression NormalizedMoments
  Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace
open Matrix.FourthRootHierarchyParams
open Cslib.Catalytic

/-- Test the old ordinal below the preceding list capacity, or decode and visit the new
descriptor above that capacity. The previous-list reader is used only in the first case. -/
noncomputable def descriptorCandidateTest {α S : Type} {enc : α ↪ List Bool} {K : ℕ}
    (F : PairedTimeLayerFamily enc) (a : α) (p : EstimatorParams)
    (τ : RowTaskData concreteParams.m) (N M P capacity group index : ℕ) (σ : EnvData 3)
    (o : DescriptorVisitOracle concreteParams.m K S) (previous : ℕ → S → Bool × S)
    (s : S) : Bool × S :=
  let bound := CandidateRow.oldLen (compatibleCapacity capacity (groups M)) group
  if index < bound then previous index s
  else
    let d := dyadicSlack (groups M) group
    let descriptor := Desc.ofNat concreteParams.m N d (index - bound)
    descriptor.runEndpointTest F a p τ N M d P σ o s

open Classical in
/-- The native candidate test reports whether the candidate has a mathematical position and
restores its caller's cursor. Old candidates use the previous group's ordinal test. -/
theorem descriptorCandidateTest_spec {α S : Type} {enc : α ↪ List Bool} {K P N : ℕ}
    [Fact P.Prime] [NeZero N] {F : PairedTimeLayerFamily enc} {a : α}
    {E : ℕ → Estimates P concreteParams}
    (Q : PortSystem (F.hierarchyBase concreteParams a) E N)
    (hP : (F.hierarchyBase concreteParams a).size 0 ≤ P)
    (hbase : ∀ x q, Q.base x q = F.basePort a P x q.val)
    (p : EstimatorParams) (τ : RowTask P concreteParams) (M capacity group index : ℕ)
    (hcover : ∀ {m}, m < M → Q.CoversRowsAt m)
    (σ : Environment P 3) (x : ZMod P) (keep : ℕ → ℕ → Bool)
    (o : DescriptorVisitOracle concreteParams.m K S) (previous : ℕ → S → Bool × S) (s : S)
    (hcur : o.cursor s = x.val)
    (lookup : RowCallData concreteParams.m → ℕ → Option ℕ) (ho : o.Agrees lookup)
    (hlookup : Q.PositionReadAgrees M (dyadicSlack (groups M) group) lookup) :
    let n := compatibleCapacity capacity (groups M)
    let X := descriptorCandidateRow Q p τ M hcover σ x keep
    (index < CandidateRow.oldLen n group →
      (previous index s).1 = (X.pos n group index).isSome ∧
        o.cursor (previous index s).2 = o.cursor s) →
    let result := descriptorCandidateTest F a p (.ofTask τ) N M P capacity group index
      (ofEnv σ) o previous s
    result.1 = (X.cand n group index).isSome ∧ o.cursor result.2 = o.cursor s := by
  let n := compatibleCapacity capacity (groups M)
  let X := descriptorCandidateRow Q p τ M hcover σ x keep
  let bound := CandidateRow.oldLen n group
  let d := dyadicSlack (groups M) group
  let D := Desc.ofNat concreteParams.m N d (index - bound)
  change (index < bound → (previous index s).1 = (X.pos n group index).isSome ∧
    o.cursor (previous index s).2 = o.cursor s) → _
  intro hprev
  by_cases hi : index < CandidateRow.oldLen (compatibleCapacity capacity (groups M)) group
  · simpa only [descriptorCandidateTest, CandidateRow.cand, candPos, hi, ↓reduceIte]
      using hprev hi
  · have hb : o.cursor s < P := hcur ▸ x.val_lt
    have hv := D.runEndpointTest_spec F a p (.ofTask τ) N M d P (ofEnv σ) o lookup ho s hb
    obtain ⟨hok, hr⟩ := hv
    have he := D.encodedEndpoint_eq_pos Q hP hbase p τ σ x lookup hlookup
    rw [hcur, he, Option.isSome_map] at hok
    simp only [descriptorCandidateTest, CandidateRow.cand, candPos, hi, ↓reduceIte,
      descriptorCandidateRow, descPos]
    exact ⟨hok, hr⟩

/-- The two validity checks and the catalytic visits of a candidate comparison. -/
inductive CandidateEqRequest
  /-- Check that the selected candidate has an endpoint. -/
  | valid (right : Bool)
  /-- Run the catalytic phase at its selected candidate. -/
  | visit (phase : EqReq)
  /-- Resume the sequence without changing the state. -/
  | noop
  deriving Fintype

/-- The validity bit and the catalytic bit. Each reply uses the field for its request. -/
noncomputable abbrev encCandidateEqAnswer := encPair encBool (encFinite (ZMod 2))

private noncomputable def candidateEqValid : Proc encUnit (encFinite CandidateEqRequest)
    encCandidateEqAnswer encBool :=
  let first : Proc encUnit (encFinite CandidateEqRequest) encCandidateEqAnswer encBool :=
    Proc.ask (fun _ => .valid false) (fun (_, a) => a.1)
      (budget_const _) (snd encUnit encCandidateEqAnswer).fst'
  let enc := encPair encUnit encBool
  let second : Proc enc (encFinite CandidateEqRequest) encCandidateEqAnswer encBool :=
    Proc.ask (fun _ => .valid true) (fun (_, a) => a.1)
      (budget_const _) (snd enc encCandidateEqAnswer).fst'
  first.seq (second.guard false (snd encUnit encBool)) .noop

private noncomputable abbrev encPhaseRequest := encOption (encFinite EqReq)

private theorem phaseRequest_space : ComputableInSpace (some : EqReq → Option EqReq)
    (encFinite EqReq) encPhaseRequest fun q => (encFinite EqReq q).length :=
  budget_optionSome (budget_id (.refl _))

private theorem eqAnswerBit_space :
    ComputableInSpace (Prod.snd : Bool × ZMod 2 → ZMod 2) encCandidateEqAnswer
      (encFinite (ZMod 2)) fun a => (encCandidateEqAnswer a).length :=
  snd encBool (encFinite (ZMod 2))

private def phaseRequest (q : Option EqReq) : CandidateEqRequest := q.elim .noop .visit

private noncomputable def candidateEqPhases : Proc (encPair encUnit encBool)
    (encFinite CandidateEqRequest) encCandidateEqAnswer encBool :=
  let raw := eqProc (encP := encPair encUnit encBool) phaseRequest_space Prod.snd eqAnswerBit_space
  (raw.mapAsk (fun p => phaseRequest p.2)
    (budget_finite phaseRequest (snd (encPair encUnit encBool) encPhaseRequest))).guard
    false (snd encUnit encBool)

/-- Compare two candidates by running the catalytic phases only when both validity tests pass. -/
noncomputable def candidateEqProc :
    Proc encUnit (encFinite CandidateEqRequest) encCandidateEqAnswer encBool :=
  candidateEqValid.seq candidateEqPhases .noop

private theorem run_candidateEqValid {S : Type} (o : CandidateEqRequest → S →
    (Bool × ZMod 2) × S) (s : S) (left right : Bool)
    (hl : (o (.valid false) s).1.1 = left ∧ (o (.valid false) s).2 = s)
    (hr : (o (.valid true) s).1.1 = right ∧ (o (.valid true) s).2 = s)
    (hn : (o .noop s).2 = s) :
    (candidateEqValid.script ()).run o s = (left && right, s) := by
  unfold candidateEqValid
  rw [Proc.script_seq, Proc.run_seqScript (r := left) (s' := s)]
  · rw [Proc.run_guard, Proc.run_ask]
    cases left <;> simp [hr.1, hr.2]
  · simp [Proc.run_ask, hl.1, hl.2]
  · exact hn

/-- The comparison rejects missing endpoints, otherwise tests equality, and restores both
the cursor and catalytic memory. The phase callback acts at its selected endpoint. -/
theorem run_candidateEqProc {κ : Type} {B n : ℕ} (x y : Option ℕ)
    (o : CandidateEqRequest → κ × VertexCatState B n → (Bool × ZMod 2) × κ × VertexCatState B n)
    (k : κ) (cat : VertexCatState B n)
    (hvalid : ∀ b,
      let ((accepted, _), state) := o (.valid b) (k, cat)
      accepted = (bif b then y else x).isSome ∧ state = (k, cat))
    (hn : ∀ s, (o .noop s).2 = s)
    (hx : ∀ u, x = some u → u < 2 ^ n) (hy : ∀ v, y = some v → v < 2 ^ n)
    (hvisit : ∀ u v, x = some u → y = some v → ∀ (p : Fin 64) (l : ZMod 2) cat',
      let r := (vertexEqProc B n).step p (bif (vertexEqProc B n).side p then v else u) (cat', l)
      let ((_, bit), state) := o (.visit (p, l)) (k, cat')
      bit = r.2 ∧ state = (k, r.1)) :
    (candidateEqProc.script ()).run o (k, cat) =
      (decide (x ≠ none ∧ x = y), (k, cat)) := by
  have hv := run_candidateEqValid o (k, cat) x.isSome y.isSome (hvalid false)
    (hvalid true) (hn _)
  rw [candidateEqProc, Proc.script_seq, Proc.run_seqScript _ _ hv (hn _),
    candidateEqPhases, Proc.run_guard]
  cases he : x with
  | none => simp
  | some u =>
    cases hf : y with
    | none => simp
    | some v =>
      simp only [Option.isSome_some, Bool.and_self, ↓reduceIte]
      let phaseOracle q s := o (phaseRequest q) s
      let included := eqProc (encP := encPair encUnit encBool) phaseRequest_space
        Prod.snd eqAnswerBit_space
      change ((included.script ((), true)).mapAsk phaseRequest).run o (k, cat) = _
      rw [Proc.run_mapAsk (oracle := phaseOracle) phaseRequest _ (fun _ _ => rfl)]
      have h := run_eqProc (encP := encPair encUnit encBool) phaseRequest_space Prod.snd
        eqAnswerBit_space (oracle := phaseOracle) (hx u he) (hy v hf) (hvisit u v he hf)
        (fun s => hn s) ((), true) cat
      simpa [included] using h

private theorem length_candidateEqValid (z : candidateEqValid.Z) :
    (candidateEqValid.enc z).length ≤ 5 := by
  change (encSum encUnit (encPair encBool (encOption encUnit)) z).length ≤ 5
  rcases z with u | ⟨b, o⟩
  · cases u; decide
  · cases o with
    | none => cases b <;> decide
    | some u => cases u; cases b <;> decide

/-- A suspended comparison stores only finite control, regardless of the endpoints' bit width. -/
theorem length_candidateEqProc_le {z : candidateEqProc.Z} {q : CandidateEqRequest}
    (h : candidateEqProc.Saves () z q) : (candidateEqProc.enc z).length ≤ 305 := by
  rcases Proc.saves_seq h with ⟨w, -, hz⟩ | ⟨b, -, ⟨-, hz⟩ | ⟨w, hsub, hz⟩⟩
  · exact hz.le.trans (Nat.add_le_add_right (length_candidateEqValid w) 1) |>.trans (by decide)
  · have hb : (encBool b).length = 1 := rfl
    change (candidateEqProc.enc z).length = 2 * (encBool b).length + 2 at hz
    rw [hz, hb]
    decide
  · cases b
    · exact False.elim hsub
    · let core := eqProc (encP := encPair encUnit encBool) phaseRequest_space
        Prod.snd eqAnswerBit_space
      obtain ⟨req, hreq, -⟩ : ∃ req, core.Saves ((), true) w req ∧ q = phaseRequest req := hsub
      have hlen := length_eqProc_le phaseRequest_space Prod.snd eqAnswerBit_space hreq
      change (candidateEqPhases.enc w).length ≤ 300 at hlen
      have hb : (encBool true).length = 1 := rfl
      change (candidateEqProc.enc z).length =
        2 * (encBool true).length + (candidateEqPhases.enc w).length + 3 at hz
      omega

/-- Parameters for a bit lookup in the list produced by a group of an estimator row. -/
structure RowOrdinalQuery where
  /-- The table budget. -/
  budget : ℕ
  /-- The group producing the list. -/
  group : ℕ
  /-- The zero-based ordinal among the kept candidates. -/
  ordinal : ℕ
  /-- The position of the requested bit in the binary candidate index. -/
  bit : ℕ

/-- Frame the unary table budget, binary group and binary ordinal, then the binary bit index.
The unary budget is reconstructed into temporary parameters for the scan. -/
enc_structure encRowOrdinalQuery : RowOrdinalQuery where
  budget : encUnary, group : encNat, ordinal : encNat, bit : encNat

private def ordinalParams (m l K N : ℕ) (q : RowOrdinalQuery) : (ℕ × ℕ) × ℕ :=
  ((descriptorCandidateCount m l K N (groups q.budget) q.group, q.ordinal), q.bit)

private theorem ordinalParams_space (m l K N : ℕ) :
    ComputableInSpace (ordinalParams m l K N) encRowOrdinalQuery CandidateRow.encKeptBit
      fun q => (encRowOrdinalQuery q).length := by
  let base := budget_id (enc := encRowOrdinalQuery) (BigOLe.refl _)
  have hu := encRowOrdinalQuery_budget_budget base
  have hc := budget_unaryToNat hu
  have hg : ComputableInSpace (fun q : RowOrdinalQuery => groups q.budget)
      encRowOrdinalQuery encNat fun q => (encRowOrdinalQuery q).length :=
    budget_natSucc (budget_comp_linear natLogTwo hc)
  have hd : (fun q : RowOrdinalQuery => dyadicSlack (groups q.budget) q.group) ≼
      fun q => (encRowOrdinalQuery q).length := by
    obtain ⟨C, hC⟩ := hu.length_le
    refine ⟨C + 1, fun q => (dyadicSlack_groups_le _ _).trans ?_⟩
    have hlen : q.budget ≤ C * ((encRowOrdinalQuery q).length + 1) := by
      simpa only [encUnary_apply, List.length_replicate] using hC q
    change q.budget + 1 ≤ (C + 1) * ((encRowOrdinalQuery q).length + 1)
    rw [Nat.add_mul, one_mul]
    omega
  exact budget_prod
    (budget_prod (budget_descriptorCandidateCount m l K N hg
      (encRowOrdinalQuery_group_budget base) hd) (encRowOrdinalQuery_ordinal_budget base))
    (encRowOrdinalQuery_bit_budget base)

variable {Q S : Type} {encQ : Q ↪ List Bool} (noop : Q) {keep : ℕ → Q}
  (hkeep : ComputableInSpace keep encNat encQ fun i => (encNat i).length)

/-- Scan the retained ordinals of the group using its descriptor count and the preceding
list capacity. An absent ordinal gives `none`. -/
noncomputable def descriptorKeptBitProc (m l K N : ℕ) :
    Proc encRowOrdinalQuery encQ encBool (encOption encBool) :=
  (CandidateRow.keptBitProc noop hkeep).comap (ordinalParams m l K N)
    (ordinalParams_space m l K N)

open Classical in
/-- Given the retention answers, the scan returns the bit of the matching candidate, if any,
and preserves the shared state. -/
theorem run_descriptorKeptBitProc
    {HP : FourthRootHierarchyParams 16 1 16 32 8} {P N : ℕ} [Fact P.Prime] [NeZero N]
    {B : HierarchyBase HP} {E : ℕ → Estimates P HP} (ports : PortSystem B E N)
    (p : EstimatorParams) (τ : RowTask P HP) (σ : Environment P 3) (x : ZMod P)
    (retained : ℕ → ℕ → Bool) (K : ℕ) (q : RowOrdinalQuery)
    (hcover : ∀ {m}, m < q.budget → ports.CoversRowsAt m)
    (oracle : Q → S → Bool × S) (s : S) (hnoop : (oracle noop s).2 = s)
    (hr : ∀ i < descriptorCandidateCount HP.m p.walk K N (groups q.budget) q.group,
      oracle (keep i) s = (retained q.group i, s)) :
    ((descriptorKeptBitProc noop hkeep HP.m p.walk K N).script q).run oracle s =
      ((nthCand (descriptorCandidateRow ports p τ q.budget hcover σ x retained
          |>.count (compatibleCapacity K (groups q.budget)) q.group)
          (fun i => retained q.group i = true) q.ordinal).map (·.testBit q.bit), s) := by
  rw [descriptorKeptBitProc, Proc.script_comap]
  have hcount := descriptorCandidateRow_count ports p τ q.budget hcover σ x retained K q.group
  simp only [ordinalParams, ← hcount] at *
  exact CandidateRow.run_keptBitProc
    (X := descriptorCandidateRow ports p τ q.budget hcover σ x retained)
    noop hkeep q.ordinal q.bit hnoop hr

/-- A waiting scan asks only for the retention of a candidate strictly below its count, or
for a no-op between procedure stages. -/
theorem descriptorKeptBitProc_saves {m l K N : ℕ} {q : RowOrdinalQuery}
    {z : (descriptorKeptBitProc noop hkeep m l K N).Z} {r : Q}
    (h : (descriptorKeptBitProc noop hkeep m l K N).Saves q z r) :
    r = noop ∨ ∃ i < descriptorCandidateCount m l K N (groups q.budget) q.group, r = keep i :=
  (CandidateRow.saves_keptBitProc noop hkeep h).1

/-- Each saved scan frame and its subordinate request have total encoded length bounded by a
constant times the producing group's slack, including one delimiter bit. -/
theorem length_descriptorKeptBitProc_le (m l K N : ℕ) :
    ∃ C : ℕ, ∀ {q : RowOrdinalQuery} {z : (descriptorKeptBitProc noop hkeep m l K N).Z}
      {r : Q}, q.group < groups q.budget → (descriptorKeptBitProc noop hkeep m l K N).Saves q z r →
      ((descriptorKeptBitProc noop hkeep m l K N).enc z).length + (encQ r).length + 1 ≤
        C * dyadicSlack (groups q.budget) q.group := by
  obtain ⟨C, hC⟩ := length_encNat_le_of_le_descriptorCandidateCount m l K N
  obtain ⟨A, hA⟩ := CandidateRow.length_keptBitProc_request_le noop hkeep
  refine ⟨14 * C + 21 + A * (C + 1), fun {q z r} hq h => ?_⟩
  let d := dyadicSlack (groups q.budget) q.group
  have hd : 0 < d := dyadicSlack_pos _ _
  have hlen : (encNat (descriptorCandidateCount m l K N (groups q.budget) q.group)).length ≤
      C * d := hC hq le_rfl
  have hframe : ((descriptorKeptBitProc noop hkeep m l K N).enc z).length ≤ 14 * (C * d) + 20 :=
    (CandidateRow.saves_keptBitProc noop hkeep h).2.trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ hlen) _)
  have hq' : (encQ r).length ≤ A * (C + 1) * d := by
    rw [Nat.mul_assoc, Nat.add_mul, one_mul]
    exact (hA h).trans (Nat.mul_le_mul_left _ (by omega))
  change ((descriptorKeptBitProc noop hkeep m l K N).enc z).length + (encQ r).length + 1 ≤
    (14 * C + 21 + A * (C + 1)) * d
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc 14 C d]
  omega

end Matrix.HierarchyParams.H4RankEnvironment
