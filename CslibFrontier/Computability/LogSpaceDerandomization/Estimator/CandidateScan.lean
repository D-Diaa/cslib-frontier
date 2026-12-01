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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize

/-!
# Scanning the retained ordinals of an estimator row

The bounded scan answers one bit of the candidate at a requested ordinal. It reconstructs the
count from the table budget and the group that produces the list. It sends retention requests
to the current group, keeping the candidate index local.

## Main definitions

* `RowOrdinalQuery`: the reconstructed parameters of an ordinal bit request.
* `descriptorKeptBitProc`: the candidate scan with the descriptor count as its bound.
* `descriptorCandidateTest`: the validity test for an old ordinal or a new descriptor.

## Main results

* `run_descriptorKeptBitProc`: agreement with the kept candidates of the descriptor row.
* `length_descriptorKeptBitProc_le`: the saved frame and child request fit in the group's slack.
* `descriptorCandidateTest_spec`: the validity test agrees with the position of a candidate.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib.Complexity Cslib.Probability Cslib.RowCompression NormalizedMoments
  Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace
open Matrix.FourthRootHierarchyParams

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
