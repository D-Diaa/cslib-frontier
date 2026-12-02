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
def oracle {k : ℕ} {S : Type} (t : ℕ) (count : ℕ × S → Fin (k + 1) × ℕ × S) :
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

/-- Starting at a precision and using restoring saturated counts, the scan returns the low four
bits of the selected word, clears the shared word and preserves the other registers. -/
theorem runsTo {k : ℕ} {S : Type} (t : ℕ)
    (count : ℕ × S → Fin (k + 1) × ℕ × S) (bucket : ℕ → Fin (k + 1)) (q : ℕ) (s : S)
    (hcount : ∀ w, 0 < w → w ≤ 2 ^ t → count (w, s) = (bucket w, w, s)) :
    (proc k).RunsTo () (oracle t count) ((proc k).start (), none) (q, s)
      (Fin.ofNat 16 (scoreBucketScan (fun w => (bucket w).val) (2 ^ t) k), 0, s) := by
  have hv : view k (.start, none) = .inl (.ready, .seed) := rfl
  refine .ask hv ⟨_, hv⟩ ?_
  let need : Fin (k + 1) := ⟨k, Nat.lt_succ_self _⟩
  have hv' : view k (.ready, some (.positive true)) = .inl (.counted need, .count) := rfl
  refine .ask hv' ⟨_, hv'⟩ ?_
  simp only [oracle, wordStep, Option.getD_some, hcount _ (Nat.two_pow_pos _) le_rfl]
  obtain ⟨w, hw⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.two_pow_pos t).ne'
  change 2 ^ t = w + 1 at hw
  have h := counted_runs t count bucket s hcount w (by omega) need
  rw [← hw] at h
  exact h

section RankDigit

open Cslib.SignedDigitStream

private inductive RankPhase where
  | start
  | current
  | previous (currentResidue : Fin 16)
  deriving Fintype

private def rankView (atZero : Bool) :
    RankPhase × Option (Fin 16) → (RankPhase × Bool) ⊕ Dig
  | (.start, _) => .inl (.current, false)
  | (.current, some r) =>
    if atZero then .inr (toDig (decodeDiffResidue 4 r.val 0 0))
    else .inl (.previous r, true)
  | (.previous r, some s) => .inr (toDig (decodeDiffResidue 4 r.val s.val 1))
  | _ => .inr (toDig 0)

/-- Decode one rank digit from two restoring bucket scans. The Boolean parameter tests whether
the precision is zero. A false request scans the current precision, and a true request scans
the preceding precision. Only the current residue is saved for the second scan. -/
noncomputable def rankProc : RawProc encBool encBool (encFinite (Fin 16)) (encFinite Dig) where
  Z := RankPhase
  enc := encFinite _
  start _ := .start
  view x := rankView x.1 x.2
  Saves atZero z q := ∃ x, rankView atZero x = .inl (z, q)
  start_space := budget_const _
  view_space := of_finite _

/-- The rank digit procedure has constant saved-frame, request, and answer lengths. -/
theorem rankProc_lengths :
    ∃ C : ℕ, ∀ z : rankProc.Z, ∀ q : Bool, ∀ b : Fin 16,
      (rankProc.enc z).length + (encBool q).length + (encFinite (Fin 16) b).length + 1 ≤ C := by
  refine ⟨Nat.card RankPhase + 18, fun z q b => ?_⟩
  have hz := length_encFinite_lt (α := RankPhase) z
  have hb := length_encFinite_lt b
  simp only [encBool_apply, List.length_cons, List.length_nil]
  change (encFinite RankPhase z).length + 1 + (encFinite (Fin 16) b).length + 1 ≤ _
  simp only [Nat.card_fin] at hb
  omega

/-- When the child scans return their stated residues and restore the cursor with the word
cleared, the two passes return the signed rank digit with the same shared state. -/
theorem rankProc_runsTo {S : Type} (count : ℕ → ℕ → ℕ) (k t : ℕ)
    (scan : Bool → ℕ × S → Fin 16 × ℕ × S) (word : ℕ) (s : S)
    (hscan : ∀ previous w,
      let u := if previous then t - 1 else t
      scan previous (w, s) =
        (Fin.ofNat 16 (scoreBucketScan (count u) (2 ^ u) k), 0, s)) :
    rankProc.RunsTo (decide (t = 0)) scan (rankProc.start (decide (t = 0)), none) (word, s)
      (scoreBucketRankDigit count k t, 0, s) := by
  have hv : rankView (decide (t = 0)) (.start, none) = .inl (.current, false) := rfl
  refine .ask hv ⟨_, hv⟩ ?_
  rw [hscan false word]
  cases t with
  | zero =>
    refine .ret ?_
    simp [rankProc, rankView, scoreBucketRankDigit, decodeDiffResidue, Fin.ofNat]
  | succ t =>
    let r := Fin.ofNat 16 (scoreBucketScan (count (t + 1)) (2 ^ (t + 1)) k)
    have hv' : rankView false (.current, some r) = .inl (.previous r, true) := rfl
    refine .ask hv' ⟨_, hv'⟩ ?_
    rw [hscan true 0]
    refine .ret ?_
    simp [rankProc, rankView, scoreBucketRankDigit, decodeDiffResidue, Fin.ofNat, r]

end RankDigit

end Cslib.StreamArithmetic.ScoreBucketProc
