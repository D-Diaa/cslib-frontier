/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.RowCompression.CandidateRow
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcSearch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Bit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite

/-!
# Candidate lookup in one group of a compressed row

A representative test scans the earlier candidates for an endpoint match and tests whether the
candidate has an endpoint. An ordinal lookup scans the retention bits in candidate order. The
lookup can hand the candidate number to a local continuation, or return an optional bit whose
presence answers the existence query. The procedures assume requests for one fixed group and
use Boolean answers that restore the caller's state.

* `repProc` implements `IsRep` for the endpoints of `CandidateRow.cand`.
* `keptProc` supplies the local continuation with the result of `nthCand`.
* `keptBitProc` gives a finite answer for a caller outside the current frame.
* `oldEndpointOrdinal` identifies the preceding list entry at a candidate's endpoint.
-/

public section

namespace Cslib.RowCompression.CandidateRow

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

variable {Q σ ι : Type} {encQ : Q ↪ List Bool} (noop : Q)
  {oracle : Q → σ → Bool × σ} {state : σ}
  {s : Finset ι} {Δ : ℕ → ι → Fin 2 → ℝ} {X : CandidateRow s Δ} {n : ℕ → ℕ} {j : ℕ}

open Classical in
/-- The first ordinal of the preceding list at candidate `c`'s endpoint, if it is listed. -/
@[expose] noncomputable def oldEndpointOrdinal (X : CandidateRow s Δ) (n : ℕ → ℕ) (j c : ℕ) :
    Option ℕ :=
  (List.range (oldLen n j)).find? fun i =>
    decide (X.cand n j c ≠ none ∧ X.cand n j c = X.pos n j i)

open Classical in
/-- A successful lookup gives the least in-range preceding-list position at the same endpoint. -/
theorem oldEndpointOrdinal_eq_some {c i : ℕ} :
    X.oldEndpointOrdinal n j c = some i ↔
      X.cand n j c ≠ none ∧ X.cand n j c = X.pos n j i ∧ i < oldLen n j ∧
        ∀ k < i, X.cand n j c ≠ X.pos n j k := by
  simp only [oldEndpointOrdinal, List.find?_range_eq_some, List.mem_range, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, not_and, and_assoc]
  constructor
  · rintro ⟨hc, hm, hi, hlt⟩
    exact ⟨hc, hm, hi, fun k hk => hlt k hk hc⟩
  · rintro ⟨hc, hm, hi, hlt⟩
    exact ⟨hc, hm, hi, fun k hk _ => hlt k hk⟩

open Classical in
/-- At an unlisted endpoint the preceding clamped row has its default entry. The list
invariant can be supplied by `posList` using the retention tests of strictly earlier groups. -/
theorem state_row_of_oldEndpointOrdinal_none {K : ℕ → ℕ} {ρ R : ℕ → ℝ} {c : ℕ} {y : ι}
    (hlist : PosList s (CandidateRow.state s n K ρ R Δ j).defaultValue
      (CandidateRow.state s n K ρ R Δ j).row (oldLen n j) (X.pos n j))
    (hc : X.cand n j c = some y) (h : X.oldEndpointOrdinal n j c = none) :
    (CandidateRow.state s n K ρ R Δ j).row y =
      defaultEntry (CandidateRow.state s n K ρ R Δ j).defaultValue := by
  rw [oldEndpointOrdinal, List.find?_eq_none] at h
  refine hlist.cover y fun i hi he => h i (List.mem_range.mpr hi) (decide_eq_true ?_)
  rw [hc, he]
  exact ⟨Option.some_ne_none _, rfl⟩

private theorem some_space :
    ComputableInSpace (fun i : ℕ => some i) encNat (encOption encNat) fun i => (encNat i).length :=
  budget_optionSome (budget_id (.refl _))

private theorem bool_space :
    ComputableInSpace (id : Bool → Bool) encBool encBool fun b => (encBool b).length :=
  budget_id (.refl _)

section Representative

variable {valid : ℕ → Q} {equal : ℕ × ℕ → Q}
  (hvalid : ComputableInSpace valid encNat encQ fun c => (encNat c).length)
  (hequal : ComputableInSpace equal Proc.encBoundPos encQ fun p => (Proc.encBoundPos p).length)

private noncomputable def earlierProc : Proc encNat encQ encBool encBool :=
  (Proc.anyProc some_space id bool_space).mapAsk
    (fun p => p.2.elim noop (fun i => equal (p.1, i))) (optionElimSnd (budget_const noop) hequal)

private noncomputable def validProc : Proc (encPair encNat encBool) encQ encBool encBool :=
  Proc.ask (fun p => valid p.1) (fun (p, b) => b && !p.2)
    (budget_comp_linear hvalid (fst encNat encBool))
    (budget_boolAnd (snd _ _) (budget_boolNot (fst (encPair encNat encBool) encBool).snd'))

/-- Test that a candidate has a position and no earlier candidate has the same position. An
`equal (c, i)` request tests for a shared endpoint, and `valid c` tests for an endpoint. -/
noncomputable def repProc : Proc encNat encQ encBool encBool :=
  (earlierProc noop hequal).seq (validProc hvalid) noop

open Classical in
/-- With lower requests for validity and shared endpoints, the procedure recognizes the first
candidate at each position. -/
theorem run_repProc (positions : ℕ → Option ι) {c : ℕ} (hnoop : (oracle noop state).2 = state)
    (hv : oracle (valid c) state = ((positions c).isSome, state))
    (he : ∀ i < c, oracle (equal (c, i)) state =
      (decide (positions i ≠ none ∧ positions i = positions c), state)) :
    ((repProc noop hvalid hequal).script c).run oracle state =
      (decide (IsRep positions c), state) := by
  classical
  have hearlier : ((earlierProc noop hequal).script c).run oracle state =
      (decide (∃ i < c, positions i ≠ none ∧ positions i = positions c), state) := by
    change ((Proc.anyProc some_space id bool_space).script c |>.mapAsk
      (fun q => q.elim noop (fun i => equal (c, i)))).run oracle state = _
    rw [Proc.run_mapAsk _ _
      (oracle := fun q : Option ℕ => oracle (q.elim noop fun i => equal (c, i)))
      (fun _ _ => rfl), Proc.run_anyProc some_space id bool_space he hnoop]
    simp
  rw [repProc, Proc.script_seq, Proc.run_seqScript _ _ hearlier hnoop]
  change ((validProc hvalid).script (c, _)).run oracle state = _
  rw [validProc, Proc.run_ask, hv]
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, Bool.and_eq_true, Option.isSome_iff_ne_none, Bool.not_eq_true',
    decide_eq_false_iff_not, IsRep]
  constructor
  · rintro ⟨hc, h⟩
    exact ⟨hc, fun i hi e => h ⟨i, hi, e ▸ hc, e⟩⟩
  · rintro ⟨hc, h⟩
    exact ⟨hc, fun ⟨i, hi, _, e⟩ => h i hi e⟩

/-- A saved frame of a representative test takes linear space in the binary candidate number.
Every comparison request is with a strictly earlier candidate. -/
theorem saves_repProc {c : ℕ} {z : (repProc noop hvalid hequal).Z} {q : Q}
    (h : (repProc noop hvalid hequal).Saves c z q) :
    (q = noop ∨ q = valid c ∨ ∃ i < c, q = equal (c, i)) ∧
      ((repProc noop hvalid hequal).enc z).length ≤ 2 * (encNat c).length + 10 := by
  rcases Proc.saves_seq h with ⟨z', hz, hlen⟩ | ⟨b, -, hb⟩
  · obtain ⟨req, hreq, rfl⟩ := hz
    obtain ⟨hreq, hsize⟩ := Proc.length_anyProc_le some_space id bool_space hreq
    change ((earlierProc noop hequal).enc z').length ≤ _ at hsize
    refine ⟨?_, hlen.le.trans (by omega)⟩
    rcases hreq with rfl | ⟨i, hi, rfl⟩
    · exact .inl rfl
    · exact .inr (.inr ⟨i, hi, rfl⟩)
  · have hbit : (encBool b).length = 1 := by cases b <;> rfl
    rcases hb with ⟨rfl, hlen⟩ | ⟨z', hq, hlen⟩
    · exact ⟨.inl rfl, hlen.le.trans (by omega)⟩
    · have hzero : ((validProc hvalid).enc z').length = 0 := rfl
      exact ⟨.inr (.inl hq), hlen.le.trans (by omega)⟩

/-- The encoded lower requests in a representative test have linear length in the candidate. -/
theorem length_repProc_request_le :
    ∃ C : ℕ, ∀ {c z q}, (repProc noop hvalid hequal).Saves c z q →
      (encQ q).length ≤ C * ((encNat c).length + 1) := by
  obtain ⟨V, hV⟩ := hvalid.length_le
  obtain ⟨E, hE⟩ := hequal.length_le
  refine ⟨(encQ noop).length + V + E * 3, ?_⟩
  intro c z q h
  rcases (saves_repProc noop hvalid hequal h).1 with rfl | rfl | ⟨i, hi, rfl⟩
  · exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.mul_le_mul_right _ (by omega))
  · exact (hV c).trans (Nat.mul_le_mul_right _ (by omega))
  · have hb : (Proc.encBoundPos (c, i)).length + 1 ≤ 3 * ((encNat c).length + 1) := by
      have hi' := length_encNat_mono hi.le
      rw [length_encPair]
      dsimp only
      omega
    exact (hE (c, i)).trans ((Nat.mul_le_mul_left E hb).trans (by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)))

end Representative

section Kept

variable {keep : ℕ → Q}
  (hkeep : ComputableInSpace keep encNat encQ fun c => (encNat c).length)

/-- Search the candidates below a binary bound for a zero-based kept ordinal. The result is a
candidate number for use inside the calling frame, for example to continue with a visit. -/
noncomputable def keptProc : Proc Proc.encBoundPos encQ encBool (encOption encNat) :=
  (Proc.nthProc some_space id bool_space).mapAsk (fun p => p.2.elim noop keep)
    (budget_comp_linear (optionElim noop hkeep) (snd Proc.encBoundPos (encOption encNat)))

open Classical in
/-- The local result is the candidate at the requested ordinal among the retained indices. -/
theorem run_keptProc (bound o : ℕ) (retained : ℕ → Bool)
    (hnoop : (oracle noop state).2 = state)
    (hk : ∀ c < bound, oracle (keep c) state = (retained c, state)) :
    ((keptProc noop hkeep).script (bound, o)).run oracle state =
      (nthCand bound (fun c => retained c = true) o, state) := by
  change ((Proc.nthProc some_space id bool_space).script (bound, o) |>.mapAsk
    (fun q => q.elim noop keep)).run oracle state = _
  rw [Proc.run_mapAsk _ _ (oracle := fun q : Option ℕ => oracle (q.elim noop keep))
    (fun _ _ => rfl),
    Proc.run_nthProc some_space id bool_space hk hnoop]
  simp [Proc.nthTrue, nthCand]

/-- Saved counters and candidates of the ordinal scan take space linear in the binary bound.
The only nontrivial requests are retention tests for candidates below the bound. -/
theorem saves_keptProc {N o : ℕ} {z : (keptProc noop hkeep).Z} {q : Q}
    (h : (keptProc noop hkeep).Saves (N, o) z q) :
    (q = noop ∨ ∃ c < N, q = keep c) ∧
      ((keptProc noop hkeep).enc z).length ≤ 14 * (encNat N).length + 20 := by
  obtain ⟨req, hreq, rfl⟩ := h
  obtain ⟨hreq, hlen⟩ := Proc.length_nthProc_le some_space id bool_space hreq
  refine ⟨?_, hlen⟩
  rcases hreq with rfl | ⟨c, hc, rfl⟩
  · exact .inl rfl
  · exact .inr ⟨c, hc, rfl⟩

/-- With any lower answers, a candidate passed to the continuation lies below the bound. -/
theorem lt_of_res_keptProc {N o c : ℕ} (h : (keptProc noop hkeep).Res (N, o) (some c)) :
    c < N :=
  Proc.lt_of_res_nthProc some_space id bool_space h

/-- The framed binary bound and ordinal, followed by the binary index of the requested bit. -/
abbrev encKeptBit : (ℕ × ℕ) × ℕ ↪ List Bool := encPair Proc.encBoundPos encNat

private theorem keptBit_space :
    ComputableInSpace (fun ((_, bit), candidate) => candidate.map (fun c => c.testBit bit))
      (encPair encKeptBit (encOption encNat)) (encOption encBool)
      fun p => (encPair encKeptBit (encOption encNat) p).length := by
  have hbit := budget_comp_lin natTestBit (linear_mul 32)
    (budget_prod (snd encKeptBit encNat) (fst encKeptBit encNat).snd')
  refine (optionElimSnd (encE := encOption encBool) (budget_const none)
    (budget_optionSome hbit)).of_enc_eq ?_
  rintro ⟨_, _ | _⟩ <;> rfl

/-- Return a bit of the selected candidate, or `none` if the ordinal is absent. The candidate
number stays local to the procedure and the answer type is finite. -/
noncomputable def keptBitProc : Proc encKeptBit encQ encBool (encOption encBool) :=
  ((keptProc noop hkeep).comap Prod.fst (fst Proc.encBoundPos encNat)).map
    (fun ((_, bit), candidate) => candidate.map (fun c => c.testBit bit)) keptBit_space

/-- The finite answer supplies both a bit and, by its presence, existence of the ordinal. -/
theorem run_keptBitProc (o bit : ℕ) (hnoop : (oracle noop state).2 = state)
    (hk : ∀ c < X.count n j, oracle (keep c) state = (X.keep j c, state)) :
    ((keptBitProc noop hkeep).script ((X.count n j, o), bit)).run oracle state =
      ((nthCand (X.count n j) (fun c => X.keep j c = true) o).map (·.testBit bit), state) := by
  rw [keptBitProc, Proc.script_map, Proc.script_comap, Script.run_bind]
  exact congrArg (fun r => (r.1.map (fun c => c.testBit bit), r.2))
    (run_keptProc noop hkeep (X.count n j) o (X.keep j) hnoop hk)

/-- If every kept candidate is a representative, the finite answer is present exactly when the
ordinal has a position in the next list. -/
theorem isSome_run_keptBitProc (o bit : ℕ) (hnoop : (oracle noop state).2 = state)
    (hk : ∀ c < X.count n j, oracle (keep c) state = (X.keep j c, state))
    (hrep : ∀ c < X.count n j, X.keep j c = true → IsRep (X.cand n j) c) :
    (((keptBitProc noop hkeep).script ((X.count n j, o), bit)).run oracle state).1.isSome =
      (X.pos n (j + 1) o).isSome := by
  rw [run_keptBitProc noop hkeep o bit hnoop hk, pos_succ]
  cases hc : nthCand (X.count n j) (fun c => X.keep j c = true) o with
  | none => rfl
  | some c =>
    obtain ⟨hbound, hkept⟩ := nthCand_spec hc
    have hr := hrep c hbound hkept
    change true = (X.repPos n j c).isSome
    rw [repPos, ite_eq_left hr]
    exact (Option.isSome_iff_ne_none.mpr hr.1).symm

/-- The finite-answer variant saves the same frame and requests as the local search. -/
theorem saves_keptBitProc {N o bit : ℕ} {z : (keptBitProc noop hkeep).Z} {q : Q}
    (h : (keptBitProc noop hkeep).Saves ((N, o), bit) z q) :
    (q = noop ∨ ∃ c < N, q = keep c) ∧
      ((keptBitProc noop hkeep).enc z).length ≤ 14 * (encNat N).length + 20 :=
  saves_keptProc noop hkeep h

/-- The encoded retention requests have linear length in the binary search bound. -/
theorem length_keptBitProc_request_le :
    ∃ C : ℕ, ∀ {N o bit z q}, (keptBitProc noop hkeep).Saves ((N, o), bit) z q →
      (encQ q).length ≤ C * ((encNat N).length + 1) := by
  obtain ⟨K, hK⟩ := hkeep.length_le
  refine ⟨max (encQ noop).length K, ?_⟩
  intro N o bit z q h
  rcases (saves_keptBitProc noop hkeep h).1 with rfl | ⟨c, hc, rfl⟩
  · exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
      (Nat.mul_le_mul_right _ (le_max_left ..))
  · exact (hK c).trans (Nat.mul_le_mul (le_max_right ..)
      (Nat.succ_le_succ (length_encNat_mono hc.le)))

end Kept

end Cslib.RowCompression.CandidateRow
