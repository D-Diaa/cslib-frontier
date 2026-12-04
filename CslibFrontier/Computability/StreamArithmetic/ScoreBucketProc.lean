/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.StreamArithmetic.ScoreRank
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.RawProc
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import Mathlib.Tactic.DeriveFintype

/-!
# A score-bucket scan with a shared word

At precision `t` the scan starts with the word `2 ^ t` and counts the sources at each
positive word in descending order. The score word travels through the shared state
while a count is in progress. The count must return to the same word and restore the
rest of the shared state. The waiting frame contains a residual rank bounded by the
fixed cap. The scan consumes the word and returns the selected rank modulo 16.

## References

* [OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*][OpenAI2026LogSpace],
  Section 11.3, Lemma 11.7 (23 September 2026, revision `7ef5c0cc`, not peer reviewed).
-/

public section

namespace Cslib.StreamArithmetic.ScoreBucketProc

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

/-- Local word operations and the count at the current word. -/
inductive Request where
  /-- Initialize the word at the requested precision. -/
  | seed
  /-- Count the sources at the current word and return to it. -/
  | count
  /-- Decrement the word and test whether it is still positive. -/
  | lower
  /-- Return the word's low four bits and clear it. -/
  | take
  deriving Fintype

/-- Each count is saturated at the rank cap. Other answers describe local word operations. -/
inductive Answer (k : ℕ) where
  /-- A count of at most `k` sources. -/
  | count (found : Fin (k + 1))
  /-- Whether the next word is positive. -/
  | positive (value : Bool)
  /-- The selected word modulo 16. -/
  | residue (value : Fin 16)
  deriving Fintype

private inductive Phase (k : ℕ) where
  | start
  | ready
  | counted (need : Fin (k + 1))
  | lowered (need : Fin (k + 1))
  | finishing
  deriving Fintype

private def remaining {k : ℕ} (need found : Fin (k + 1)) : Fin (k + 1) :=
  ⟨need.val - found.val, (Nat.sub_le _ _).trans_lt need.isLt⟩

private def view (k : ℕ) : Phase k × Option (Answer k) → (Phase k × Request) ⊕ Fin 16
  | (.start, _) => .inl (.ready, .seed)
  | (.ready, _) => .inl (.counted ⟨k, Nat.lt_succ_self _⟩, .count)
  | (.counted need, some (.count found)) =>
    if need.val ≤ found.val then .inl (.finishing, .take)
    else .inl (.lowered (remaining need found), .lower)
  | (.lowered need, some (.positive true)) => .inl (.counted need, .count)
  | (.finishing, some (.residue value)) => .inr value
  | _ => .inr 0

/-- Run the descending scan with a constant-size waiting frame. -/
noncomputable def proc (k : ℕ) :
    RawProc encUnit (encFinite Request) (encFinite (Answer k)) (encFinite (Fin 16)) where
  Z := Phase k
  enc := encFinite _
  start _ := .start
  view x := view k x.2
  Saves _ z q := ∃ x, view k x = .inl (z, q)
  start_space := budget_const _
  view_space := of_finite _

/-- The saved frame, request and answer have a common bound independent of precision. -/
theorem proc_lengths (k : ℕ) :
    ∃ C : ℕ, ∀ z : (proc k).Z, ∀ q : Request, ∀ b : Answer k,
      ((proc k).enc z).length + (encFinite Request q).length +
        (encFinite (Answer k) b).length + 1 ≤ C := by
  refine ⟨Nat.card (Phase k) + Nat.card Request + Nat.card (Answer k) + 1, fun z q b => ?_⟩
  exact Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add (length_encFinite_lt (α := Phase k) z).le
      (length_encFinite_lt q).le) (length_encFinite_lt b).le) 1

/-- The local operations use the current word. The count request is passed to the tour. -/
@[expose] def wordStep (k t : ℕ) : Request → ℕ → Option (Answer k × ℕ)
  | .seed, _ => some (.positive true, 2 ^ t)
  | .count, _ => none
  | .lower, q => some (.positive (decide (1 < q)), q - 1)
  | .take, q => some (.residue (Fin.ofNat 16 q), 0)

/-- The local operations fit the common register budget covering the precision and word. -/
theorem budget_wordStep (k : ℕ) {α : Type} {enc : α ↪ List Bool} {S t q : α → ℕ}
    {request : α → Request} (ht : ComputableInSpace t enc encNat S) (hplace : t ≼ S)
    (hr : ComputableInSpace request enc (encFinite Request) S)
    (hq : ComputableInSpace q enc encNat S) :
    ComputableInSpace (fun x => wordStep k (t x) (request x) (q x)) enc
      (encOption (encPair (encFinite (Answer k)) encNat)) S := by
  apply finite_cases (branch := fun r x => wordStep k (t x) r (q x)) hr
  intro r
  cases r
  · exact budget_optionSome
      (budget_prod (budget_const _) (budget_natPow_constBase 2 ht hplace))
  · exact budget_const none
  · exact budget_optionSome
      (budget_prod (budget_finite (Answer.positive (k := k)) (budget_natLt (budget_const 1) hq))
        (budget_natSub hq (budget_const 1)))
  · exact budget_optionSome
      (budget_prod (budget_finite (Answer.residue (k := k)) (budget_finMod (by decide) hq))
        (budget_const 0))

/-- Interpret the scan's requests on a shared word and state. A count receives and returns the
shared registers. The other operations leave the other registers alone. -/
@[expose] def oracle {k : ℕ} {S : Type} (t : ℕ) (count : ℕ × S → Fin (k + 1) × ℕ × S) :
    Request → ℕ × S → Answer k × ℕ × S
  | .count, s =>
    let (found, next) := count s
    (.count found, next)
  | r, (q, s) =>
    let (answer, next) := (wordStep k t r q).getD (.positive false, q)
    (answer, next, s)

private theorem counted_runs {k : ℕ} {S : Type} (t : ℕ)
    (count : ℕ × S → Fin (k + 1) × ℕ × S) (bucket : ℕ → Fin (k + 1)) (s : S)
    (hcount : ∀ q, 0 < q → q ≤ 2 ^ t → count (q, s) = (bucket q, q, s))
    (q : ℕ) (hq : q + 1 ≤ 2 ^ t) (need : Fin (k + 1)) :
    (proc k).RunsTo () (oracle t count)
      (.counted need, some (.count (bucket (q + 1)))) (q + 1, s)
      (Fin.ofNat 16 (scoreBucketScan (fun w => (bucket w).val) (q + 1) need.val), 0, s) := by
  induction q using Nat.strong_induction_on generalizing need with
  | ind q ih =>
    rw [scoreBucketScan]
    by_cases h : need.val ≤ (bucket (q + 1)).val
    · rw [ite_eq_left h]
      have hv : view k (.counted need, some (.count (bucket (q + 1)))) =
          .inl (.finishing, .take) := by simp [view, h]
      exact .ask hv ⟨_, hv⟩ (.ret rfl)
    · rw [ite_eq_right h]
      let next := remaining need (bucket (q + 1))
      have hv : view k (.counted need, some (.count (bucket (q + 1)))) =
          .inl (.lowered next, .lower) := by simp [view, h, next]
      refine .ask hv ⟨_, hv⟩ ?_
      cases q with
      | zero => exact .ret rfl
      | succ q =>
        have hnext : q + 1 ≤ 2 ^ t := by omega
        have hp : decide (1 < q + 1 + 1) = true := by simp
        simp only [oracle, wordStep, Option.getD_some, hp, Nat.add_sub_cancel]
        have hv' : view k (.lowered next, some (.positive true)) =
            .inl (.counted next, .count) := rfl
        refine .ask hv' ⟨_, hv'⟩ ?_
        simp only [oracle, hcount (q + 1) (Nat.succ_pos _) hnext]
        exact ih q (Nat.lt_succ_self _) hnext next

private theorem ready_runs {k : ℕ} {S : Type} (t : ℕ)
    (count : ℕ × S → Fin (k + 1) × ℕ × S) (bucket : ℕ → Fin (k + 1)) (s : S)
    (hcount : ∀ w, 0 < w → w ≤ 2 ^ t → count (w, s) = (bucket w, w, s)) :
    (proc k).RunsTo () (oracle t count) (.ready, some (.positive true)) (2 ^ t, s)
      (Fin.ofNat 16 (scoreBucketScan (fun w => (bucket w).val) (2 ^ t) k), 0, s) := by
  let need : Fin (k + 1) := ⟨k, Nat.lt_succ_self _⟩
  have hv : view k (.ready, some (.positive true)) = .inl (.counted need, .count) := rfl
  refine .ask hv ⟨_, hv⟩ ?_
  simp only [oracle, hcount _ (Nat.two_pow_pos _) le_rfl]
  obtain ⟨w, hw⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.two_pow_pos t).ne'
  change 2 ^ t = w + 1 at hw
  have h := counted_runs t count bucket s hcount w (by omega) need
  rw [← hw] at h
  exact h

/-- Starting at a precision and using restoring saturated counts, the scan returns the low four
bits of the selected word, clears the shared word and preserves the other registers. -/
theorem runsTo {k : ℕ} {S : Type} (t : ℕ)
    (count : ℕ × S → Fin (k + 1) × ℕ × S) (bucket : ℕ → Fin (k + 1)) (q : ℕ) (s : S)
    (hcount : ∀ w, 0 < w → w ≤ 2 ^ t → count (w, s) = (bucket w, w, s)) :
    (proc k).RunsTo () (oracle t count) ((proc k).start (), none) (q, s)
      (Fin.ofNat 16 (scoreBucketScan (fun w => (bucket w).val) (2 ^ t) k), 0, s) := by
  have hv : view k (.start, none) = .inl (.ready, .seed) := rfl
  exact .ask hv ⟨_, hv⟩ (ready_runs t count bucket s hcount)

section RankDigit

open Cslib.SignedDigitStream

/-- A word command at the output precision, or at its predecessor when `previous` is true. -/
structure RankRequest where
  /-- Read the preceding precision. -/
  previous : Bool
  /-- A local word operation or a tally at the shared word. -/
  command : Request
  deriving Fintype

private abbrev RankFrame (k : ℕ) := Option (Fin 16) × Phase k

private def rankView (k : ℕ) (atZero : Bool) :
    RankFrame k × Option (Answer k) → (RankFrame k × RankRequest) ⊕ Dig
  | ((saved, phase), answer) =>
    match view k (phase, answer) with
    | .inl (next, command) => .inl ((saved, next), ⟨saved.isSome, command⟩)
    | .inr residue =>
      match saved with
      | some first => .inr (toDig (decodeDiffResidue 4 first.val residue.val 1))
      | none =>
        if atZero then .inr (toDig (decodeDiffResidue 4 residue.val 0 0))
        else .inl ((some residue, .ready), ⟨true, .seed⟩)

/-- Decode the signed rank digit on a single stack. Both passes run the same descending
scan. The frame stores the first pass's residue while the second pass uses the shared word. -/
noncomputable def rankProc (k : ℕ) :
    RawProc encBool (encFinite RankRequest) (encFinite (Answer k)) (encFinite Dig) where
  Z := RankFrame k
  enc := encFinite _
  start _ := (none, .start)
  view x := rankView k x.1 x.2
  Saves atZero z q := ∃ x, rankView k atZero x = .inl (z, q)
  start_space := budget_const _
  view_space := of_finite _

/-- The scan phase, first residue and request have a common bound independent of precision. -/
theorem rankProc_lengths (k : ℕ) :
    ∃ C : ℕ, ∀ z : (rankProc k).Z, ∀ q : RankRequest, ∀ b : Answer k,
      ((rankProc k).enc z).length + (encFinite RankRequest q).length +
        (encFinite (Answer k) b).length + 1 ≤ C := by
  refine ⟨Nat.card (RankFrame k) + Nat.card RankRequest + Nat.card (Answer k) + 1,
    fun z q b => ?_⟩
  exact Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add (length_encFinite_lt (α := RankFrame k) z).le
      (length_encFinite_lt q).le) (length_encFinite_lt b).le) 1

/-- Use the requested pass's precision for the word operations and the same pass tag for
the restoring tally. The output precision need not be stored in a saved frame. -/
@[expose] def rankOracle {k : ℕ} {S : Type} (t : ℕ)
    (count : Bool → ℕ × S → Fin (k + 1) × ℕ × S) :
    RankRequest → ℕ × S → Answer k × ℕ × S :=
  fun q => oracle (if q.previous then t - 1 else t) (count q.previous) q.command

private theorem rankProc_liftScan {k : ℕ} {S : Type} (atZero : Bool) (saved : Option (Fin 16))
    (ask : RankRequest → ℕ × S → Answer k × ℕ × S)
    {c : (proc k).Z × Option (Answer k)} {s : ℕ × S}
    {out : Fin 16 × ℕ × S} {result : Dig × ℕ × S}
    (run : (proc k).RunsTo () (fun r => ask ⟨saved.isSome, r⟩) c s out)
    (finish : ∀ z b, view k (z, b) = .inr out.1 →
      (rankProc k).RunsTo atZero ask ((saved, z), b) out.2 result) :
    (rankProc k).RunsTo atZero ask ((saved, c.1), c.2) s result := by
  induction run with
  | ret h => exact finish _ _ h
  | @ask c s z r out h _ _ ih =>
    have step : rankView k atZero ((saved, c.1), c.2) =
        .inl ((saved, z), ⟨saved.isSome, r⟩) := by
      have hv : view k (c.1, c.2) = .inl (z, r) := h
      simp only [rankView, hv]
    exact .ask step ⟨_, step⟩ (ih finish)

/-- Restoring tally replies give the signed rank digit. The two scans share one word
register, which is clear on return, and restore the cursor and all other state. -/
theorem rankProc_runsTo {k : ℕ} {S : Type} (bucket : ℕ → ℕ → Fin (k + 1)) (t : ℕ)
    (count : Bool → ℕ × S → Fin (k + 1) × ℕ × S) (word : ℕ) (s : S)
    (hcount : ∀ (previous : Bool) q, let u := if previous then t - 1 else t
      0 < q → q ≤ 2 ^ u → count previous (q, s) = (bucket u q, q, s)) :
    (rankProc k).RunsTo (decide (t = 0)) (rankOracle t count)
      ((rankProc k).start (decide (t = 0)), none) (word, s)
      (scoreBucketRankDigit (fun u q => (bucket u q).val) k t, 0, s) := by
  refine rankProc_liftScan (decide (t = 0)) none (rankOracle t count)
    (runsTo t (count false) (bucket t) word s (hcount false)) ?_
  intro z b returned
  cases t with
  | zero =>
    apply RawProc.RunsTo.ret
    simp [rankProc, rankView, returned, scoreBucketRankDigit, decodeDiffResidue, Fin.ofNat]
  | succ t =>
    let first := Fin.ofNat 16 (scoreBucketScan (fun q => (bucket (t + 1) q).val)
      (2 ^ (t + 1)) k)
    have step : rankView k (decide (t + 1 = 0)) ((none, z), b) =
        .inl ((some first, .ready), ⟨true, .seed⟩) := by
      simp [rankView, returned, first]
    refine .ask step ⟨_, step⟩ ?_
    have previous := ready_runs t (count true) (bucket t) s (hcount true)
    refine rankProc_liftScan (decide (t + 1 = 0)) (some first) (rankOracle (t + 1) count)
      previous ?_
    intro z b h
    apply RawProc.RunsTo.ret
    simp [rankProc, rankView, h, first, scoreBucketRankDigit, decodeDiffResidue, Fin.ofNat]

end RankDigit

end Cslib.StreamArithmetic.ScoreBucketProc
