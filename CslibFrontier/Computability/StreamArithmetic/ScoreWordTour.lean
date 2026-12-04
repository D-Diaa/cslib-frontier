/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.StreamArithmetic.ScoreWordProc
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.PredecessorTourSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize

/-!
# Predecessors of score assembly

The score assembly splits each digit round into a read and a pure addition. An intermediate
node records the digit, so its predecessor index depends on that node alone. At a rounded halt,
the shared register contains the rounded word. A predecessor of the halt clears that register
and recovers a candidate full suffix by its unrounded sum.

This is the score assembly portion of the incoming-rank traversal in Lemma 11.7 of
[OpenAI, *Exact Derandomization of Logarithmic Space*][OpenAI2026LogSpace]. The traversal of
estimator row moves and the space of the composed evaluator are separate obligations (#9624).
-/

public section

namespace Cslib.StreamArithmetic.ScoreWordTour

open Cslib.SignedDigitStream Finset Turing.MultiTapeTM

/-- Assembly nodes. The offset is measured from the least significant digit. -/
inductive Node where
  /-- Ready to read the next digit, or to round if the offset is at the end. -/
  | suffix (offset sum : ℕ)
  /-- The next digit has been read but has yet to be added to the sum. -/
  | pending (offset sum : ℕ) (digit : Dig)
  /-- The rounded word has been transferred to the shared register. -/
  | done
  deriving DecidableEq

/-- An incoming edge either reverses a read, subtracts a digit, or unclips the final sum. -/
inductive Candidate where
  /-- Reverse a restoring read. -/
  | read
  /-- Reverse the addition with this digit. -/
  | digit (digit : Dig)
  /-- Recover this unrounded shifted sum at the rounded halt. -/
  | sum (word : ℕ)
  deriving DecidableEq

/-- Requests for the local graph's steps. -/
inductive Request where
  /-- Leave the shared registers alone. -/
  | nop
  /-- Advance the assembly at this node. -/
  | step (node : Node)
  /-- Check the indexed predecessor of this node. -/
  | pre (node : Node) (index : Candidate)

noncomputable section

/-- The node tag followed by the binary offset, binary sum, and pending digit where present. -/
enc_inductive encNode : Node where
  | suffix : encNat, encNat
  | pending : encNat, encNat, (encFinite Dig)
  | done

/-- The candidate tag followed by a signed digit or binary sum where present. -/
enc_inductive encCandidate : Candidate where
  | read
  | digit : (encFinite Dig)
  | sum : encNat

/-- The request tag followed by the assembly node and, for reversal, its candidate index. -/
enc_inductive encRequest : Request where
  | nop
  | step : encNode
  | pre : encNode, encCandidate

attribute [nolint defsWithUnderscore] encNode_toSum encNode_elim
  encCandidate_toSum encCandidate_elim encRequest_toSum encRequest_elim

end

/-- The number of possible shifted sums after reading `i` digits, including zero. -/
@[expose] def sumCount (i : ℕ) : ℕ := 12 * (2 ^ i - 1) + 1

private def suffixAt (offset sum : ℕ) : ScoreSuffix := ⟨2 ^ offset, sum⟩

private theorem valid_iff {i w : ℕ} : (suffixAt i w).Valid i ↔ w < sumCount i := by
  have hp := Nat.two_pow_pos i
  simp only [ScoreSuffix.Valid, suffixAt, true_and, sumCount, Nat.mul_sub, mul_one]
  omega

/-- Legal nodes bound the shifted sum by the number of digits already read. -/
@[expose] def Legal (t : ℕ) : Node → Prop
  | .suffix i w => i ≤ t + 5 ∧ w < sumCount i
  | .pending i w _ => i < t + 5 ∧ w < sumCount i
  | .done => True

instance (t : ℕ) (k : Node) : Decidable (Legal t k) := by
  cases k <;> simp only [Legal] <;> infer_instance

private def index (t : ℕ) : Node → Candidate
  | .suffix i w => if i = t + 5 then .sum w else .read
  | .pending _ _ d => .digit d
  | .done => .read

private def digitFor (i : ℕ) : Dig := toDig ((i : ℤ) - 6)

private theorem digitFor_digNat (d : Dig) : digitFor (digNat d) = d := by
  apply Subtype.ext
  change (toDig ((digNat d : ℤ) - 6)).val = d.val
  rw [digNat_cast, add_sub_cancel_right]
  exact toDig_val (abs_le.mpr d.property)

private theorem digNat_digitFor {i : ℕ} (hi : i < 13) : digNat (digitFor i) = i := by
  have he : (digitFor i).val = (i : ℤ) - 6 := toDig_val (abs_le.mpr ⟨by omega, by omega⟩)
  have hc := digNat_cast (digitFor i)
  rw [he] at hc
  omega

private def digitAt (i : ℕ) : Candidate := .digit (digitFor i)

private theorem digitAt_inj {i j : ℕ} (hi : i < 13) (hj : j < 13) (he : digitAt i = digitAt j) :
    i = j := by
  have hd := Candidate.digit.inj he
  rw [← digNat_digitFor hi, ← digNat_digitFor hj, hd]

private def candidates (finishCount : ℕ) : Node → List Candidate
  | .suffix 0 _ => []
  | .suffix (_ + 1) _ => (List.range 13).map digitAt
  | .pending .. => [.read]
  | .done => (List.range finishCount).map .sum

private theorem mem_digitCandidates (d : Dig) : .digit d ∈ (List.range 13).map digitAt := by
  exact List.mem_map.mpr ⟨digNat d, List.mem_range.mpr (by have := digNat_le d; omega),
    congrArg Candidate.digit (digitFor_digNat d)⟩

private def move (t : ℕ) (read : ℕ → Dig) : ℕ × Node → Option (ℕ × Node)
  | (0, .suffix i w) =>
    if i < t + 5 then some (0, .pending i w (read (t + 4 - i)))
    else if i = t + 5 then some ((suffixAt i w).finish, .done) else none
  | (0, .pending i w d) => some (0, .suffix (i + 1) ((suffixAt i w).step d).word)
  | _ => none

private def advance (t : ℕ) (read : ℕ → Dig) (u : ℕ × Node) : Option (ℕ × Node) :=
  if Legal t u.2 then move t read u else none

private def recover (t : ℕ) : ℕ × Node → Candidate → Option (ℕ × Node)
  | (0, .pending i w _), .read => some (0, .suffix i w)
  | (0, .suffix (i + 1) w), .digit d =>
    ((suffixAt (i + 1) w).unstep d).map fun r => (0, .pending i r.word d)
  | (_, .done), .sum w => some (0, .suffix (t + 5) w)
  | _, _ => none

private def back (t : ℕ) (read : ℕ → Dig) (v : ℕ × Node) (c : Candidate) : Option (ℕ × Node) :=
  (recover t v c).filter fun u => decide (index t u.2 = c ∧ advance t read u = some v)

private theorem legal_of_advance {t : ℕ} {read : ℕ → Dig} {u v : ℕ × Node}
    (h : advance t read u = some v) : Legal t u.2 := by
  unfold advance at h
  split at h
  · assumption
  · cases h

private theorem advance_word_bounds {t : ℕ} {read : ℕ → Dig} {u v : ℕ × Node}
    (h : advance t read u = some v) : u.1 = 0 ∧ v.1 ≤ 2 ^ t := by
  have moveEq : move t read u = some v := by
    simpa only [advance, ite_eq_left (legal_of_advance h)] using h
  rcases u with ⟨_ | n, k⟩
  · cases k with
    | suffix i w =>
      simp only [move] at moveEq
      split at moveEq
      · cases moveEq
        exact ⟨rfl, Nat.zero_le _⟩
      · split at moveEq
        · rename_i last
          cases moveEq
          subst i
          refine ⟨rfl, (Nat.min_le_left ..).trans ?_⟩
          simp [suffixAt, pow_add]
        · cases moveEq
    | pending i w d =>
      cases moveEq
      exact ⟨rfl, Nat.zero_le _⟩
    | done => cases moveEq
  · cases k <;> cases moveEq

private theorem suffixAt_step (i w : ℕ) (d : Dig) :
    suffixAt (i + 1) ((suffixAt i w).step d).word = (suffixAt i w).step d := by
  have hw := ScoreSuffix.step_weight (suffixAt i w) d
  cases hs : (suffixAt i w).step d with
  | mk weight value =>
    rw [hs] at hw
    simp only [suffixAt, ScoreSuffix.mk.injEq, and_true]
    exact (pow_succ' 2 i).trans hw.symm

private theorem unstep_step (i w : ℕ) (d : Dig) :
    (suffixAt (i + 1) ((suffixAt i w).step d).word).unstep d = some (suffixAt i w) :=
  ScoreSuffix.unstep_eq_some d |>.mpr (suffixAt_step i w d).symm

private def phase (t : ℕ) : Node → ℕ
  | .suffix i _ => 2 * i
  | .pending i _ _ => 2 * i + 1
  | .done => 2 * (t + 5) + 1

private theorem move_spec {t : ℕ} {read : ℕ → Dig} {u v : ℕ × Node}
    (hl : Legal t u.2) (h : move t read u = some v) :
    Legal t v.2 ∧ index t u.2 ∈ candidates (sumCount (t + 5)) v.2 ∧
      recover t v (index t u.2) = some u ∧ phase t u.2 < phase t v.2 := by
  classical
  rcases u with ⟨q, k⟩
  rcases q with _ | q
  · cases k with
    | suffix i w =>
      simp only [move] at h
      split at h
      · obtain rfl := Option.some.inj h
        have hi : i < t + 5 := by assumption
        exact ⟨⟨hi, hl.2⟩, by simp [index, candidates, hi.ne],
          by simp [recover, index, hi.ne], by simp [phase]⟩
      · split at h
        · obtain rfl := Option.some.inj h
          have hi : i = t + 5 := by assumption
          subst i
          refine ⟨trivial, ?_, by simp [recover, index], by simp [phase]⟩
          simpa [index, candidates] using hl.2
        · cases h
    | pending i w d =>
      simp only [move] at h
      obtain rfl := Option.some.inj h
      refine ⟨⟨hl.1, ?_⟩, mem_digitCandidates d, ?_, by simp [phase]; omega⟩
      · apply valid_iff.mp
        rw [suffixAt_step]
        exact ScoreSuffix.valid_step (valid_iff.mpr hl.2) d
      · change ((suffixAt (i + 1) ((suffixAt i w).step d).word).unstep d).map
          (fun r => (0, Node.pending i r.word d)) = some (0, Node.pending i w d)
        rw [unstep_step]
        rfl
    | done => cases h
  · cases k <;> cases h

private theorem advance_spec {t : ℕ} {read : ℕ → Dig} {u v : ℕ × Node}
    (h : advance t read u = some v) :
    Legal t v.2 ∧ index t u.2 ∈ candidates (sumCount (t + 5)) v.2 ∧
      recover t v (index t u.2) = some u ∧ phase t u.2 < phase t v.2 := by
  have hl := legal_of_advance h
  exact move_spec hl (by simpa only [advance, ite_eq_left hl] using h)

private theorem back_eq_some {t : ℕ} {read : ℕ → Dig} {u v : ℕ × Node} {c : Candidate} :
    back t read v c = some u ↔ advance t read u = some v ∧ index t u.2 = c := by
  simp only [back, Option.filter_eq_some_iff, decide_eq_true_eq]
  exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h =>
    ⟨by rw [← h.2]; exact (advance_spec h.1).2.2.1, h.2, h.1⟩⟩

private def marked : Node → Bool
  | .suffix 0 _ => true
  | _ => false

private def terminal : Node → Bool
  | .done => true
  | _ => false

/-- A rejected move, a count, or the next score-assembly node. -/
abbrev Answer := Option (ℕ ⊕ Node)

/-- Score-assembly control with separately supplied precision and clipping candidate count. -/
def control (t finishCount : ℕ) : Tour.Control Node Candidate Request Answer where
  cands := candidates finishCount
  idx := index t
  mark := marked
  final := terminal
  out := id
  nop := .nop
  ask := .pre
  got _ _ := Tour.answerNode
  askUp := .step
  gotUp _ := Tour.answerNode

/-- Changing the precision or enumeration bound leaves the start test unchanged. -/
theorem control_mark_eq (t finishCount : ℕ) :
    (control t finishCount).mark = (control 0 0).mark := by rw [control, control]

/-- The score assembly graph at precision `t`. A shared word is live only at the terminal;
the other shared register is the cursor at which to read the digits. -/
def tour {S : Type} (t : ℕ) (read : S → ℕ → Dig) :
    Tour (ℕ × S) Node Candidate Request Answer where
  toControl := control t (sumCount (t + 5))
  step := fun ((word, cursor), k) =>
    (advance t (read cursor) (word, k)).map fun (w, k') => ((w, cursor), k')
  pre := fun ((word, cursor), k) c =>
    (back t (read cursor) (word, k) c).map fun (w, k') => ((w, cursor), k')

/-- At fixed precision the traversal control does not depend on the stream oracle. -/
theorem tour_toControl {S : Type} (t : ℕ) (read : S → ℕ → Dig) :
    (tour t read).toControl = control t (sumCount (t + 5)) := by rw [tour]

private def firstAt (n : ℕ) (f : ℕ → Candidate) (forward : Bool) : Tour.Sub Candidate :=
  Tour.atOrExit n f (if forward then 0 else n - 1)

private def nextAt (n : ℕ) (f : ℕ → Candidate) (forward : Bool) (i : ℕ) : Tour.Sub Candidate :=
  if i < n then
    if forward then Tour.atOrExit n f (i + 1)
    else if 0 < i then .ask (f (i - 1)) else .exit
  else .exit

/-- Select the first candidate in either orientation using only its index. -/
def firstCandidate (finishCount : ℕ) (forward : Bool) : Node → Tour.Sub Candidate
  | .suffix 0 _ => .exit
  | .suffix (_ + 1) _ => firstAt 13 digitAt forward
  | .pending .. => .ask .read
  | .done => firstAt finishCount Candidate.sum forward

/-- Advance one numbered candidate without materializing the list of shifted sums. -/
def nextCandidate (finishCount : ℕ) (forward : Bool) : Node → Candidate → Tour.Sub Candidate
  | .suffix (_ + 1) _, .digit d => nextAt 13 digitAt forward (digNat d)
  | .done, .sum w => nextAt finishCount Candidate.sum forward w
  | _, _ => .exit

private theorem firstAt_eq (n : ℕ) (f : ℕ → Candidate) (forward : Bool) :
    firstAt n f forward = Tour.go (if forward then (List.range n).map f
      else ((List.range n).map f).reverse) := by
  cases forward
  · exact (Tour.go_reverse_map_range f n).symm
  · exact (Tour.go_map_range f n).symm

private theorem nextAt_eq (n : ℕ) (f : ℕ → Candidate)
    (hinj : ∀ i < n, ∀ j < n, f i = f j → i = j) (forward : Bool) {i : ℕ} (hi : i < n) :
    nextAt n f forward i = Tour.go (Tour.after (f i) (if forward then (List.range n).map f
      else ((List.range n).map f).reverse)) := by
  rw [Tour.go_after_map_range f hinj hi]
  simp [nextAt, hi]

/-- The first indexed candidate agrees with the control list in either direction. -/
theorem firstCandidate_eq (t finishCount : ℕ) (forward : Bool) (k : Node) :
    firstCandidate finishCount forward k = Tour.go ((control t finishCount).order forward k) := by
  cases k with
  | suffix i w =>
    cases i with
    | zero => cases forward <;> rfl
    | succ i => exact firstAt_eq 13 digitAt forward
  | pending => cases forward <;> rfl
  | done => exact firstAt_eq finishCount Candidate.sum forward

/-- The next indexed candidate agrees with the control list, including absent candidates. -/
theorem nextCandidate_eq (t finishCount : ℕ) (b : Bool) (k : Node) (c : Candidate) :
    nextCandidate finishCount b k c =
      Tour.go (Tour.after c ((control t finishCount).order b k)) := by
  have not_mem (h : c ∉ candidates finishCount k) :
      Tour.go (Tour.after c ((control t finishCount).order b k)) = .exit := by
    rw [Tour.after_of_not_mem]
    · rfl
    · cases b <;> simpa [control, Tour.Control.order] using h
  cases k with
  | suffix i w =>
    cases i with
    | zero => exact (not_mem (by simp [candidates])).symm
    | succ i =>
      cases c with
      | digit d =>
        have hi : digNat d < 13 := by have := digNat_le d; omega
        have h := nextAt_eq 13 digitAt (fun _ ha _ hb => digitAt_inj ha hb) b hi
        have he : digitAt (digNat d) = .digit d := congrArg Candidate.digit (digitFor_digNat d)
        rw [he] at h
        exact h
      | read | sum => exact (not_mem (by simp [candidates, digitAt])).symm
  | pending => cases b <;> cases c <;> rfl
  | done =>
    cases c with
    | read | digit => exact (not_mem (by simp [candidates])).symm
    | sum w =>
      by_cases hw : w < finishCount
      · exact nextAt_eq _ _ (fun _ _ _ _ => Candidate.sum.inj) b hw
      · have he := not_mem (by simpa [candidates] using hw)
        rw [he]
        simp [nextCandidate, nextAt, hw]

private theorem actIndexed_eq (t finishCount K : ℕ) (f : Tour.Frame Node Candidate)
    (o : Option Answer) :
    (control t finishCount).actWithCandidates
      (firstCandidate finishCount) (nextCandidate finishCount) K f o =
      (control t finishCount).act K f o := by
  unfold Tour.Control.act
  congr 1
  · funext b k
    exact firstCandidate_eq t finishCount b k
  · funext b k c
    exact nextCandidate_eq t finishCount b k c

/-- The precision, the number of unrounded sums, and the saturation bound of a score tour.
The unrounded-sum bound is reconstructed as a view parameter. -/
structure ControlParams where
  /-- The requested digit precision. -/
  place : ℕ
  /-- The candidate count at the rounded halt. -/
  finishCount : ℕ
  /-- The highest count the tour returns. -/
  bound : ℕ

/-- Frame the binary precision and candidate count before the binary saturation bound. -/
enc_structure encControlParams : ControlParams where
  place : encNat, finishCount : encNat, bound : encNat

/-- The encoded phase, counters, score node, and candidate control. -/
noncomputable abbrev encFrame := Tour.encFrame encNode encCandidate

/-- An optional count or node, with a tag for the choice and a binary count. -/
noncomputable abbrev encAnswer := encOption (encSum encNat encNode)

/-- The precision and saturation bound determine an invocation's candidate count. -/
@[expose] def ControlParams.ofPlace (t K : ℕ) : ControlParams :=
  ⟨t, sumCount (t + 5), K⟩

section Native

open Turing.MultiTapeTM.ComputableInSpace

private def positiveSuffix : Node → Bool
  | .suffix i _ => decide (0 < i)
  | _ => false

private theorem positiveSuffix_inSpace :
    ComputableInSpace positiveSuffix encNode encBool fun x => (encNode x).length :=
  (budget_comp_linear (optionElim false (budget_natLt (budget_const 0) (budget_id (.refl _))))
    encNode_suffix_field0?_inSpace).of_enc_eq fun k => by cases k <;> rfl

/-- Recognize a score start in space linear in the encoded node. -/
theorem marked_inSpace :
    ComputableInSpace (control 0 0).mark encNode encBool fun x => (encNode x).length :=
  (budget_comp_linear (optionElim false (budget_natIsZero (budget_id (.refl _))))
    encNode_suffix_field0?_inSpace).of_enc_eq fun k => by
      cases k with
      | suffix i w => cases i <;> rfl
      | pending | done => rfl

private theorem terminal_inSpace :
    ComputableInSpace terminal encNode encBool fun x => (encNode x).length :=
  encNode_done_matches_inSpace.of_enc_eq fun k => by cases k <;> rfl

private theorem budget_sumAsk {X : Type} {encX : X ↪ List Bool} {S : X → ℕ} {w : X → ℕ}
    (hw : ComputableInSpace w encX encNat S) :
    ComputableInSpace (fun x => Tour.Sub.ask (Candidate.sum (w x)))
      encX (Tour.encSub encCandidate) S :=
  Tour.budget_subCandidate (budget_const false) (encCandidate_sum_inSpace hw)

private theorem budget_sumOrExit {X : Type} {encX : X ↪ List Bool} {S : X → ℕ}
    {n w : X → ℕ} (hn : ComputableInSpace n encX encNat S)
    (hw : ComputableInSpace w encX encNat S) :
    ComputableInSpace (fun x => Tour.atOrExit (n x) Candidate.sum (w x))
      encX (Tour.encSub encCandidate) S :=
  budget_iteProp (budget_natLt hw hn) (budget_sumAsk hw)
    (budget_const (Tour.Sub.exit : Tour.Sub Candidate))

/-- Select the first score candidate in workspace linear in the encoded control input. -/
theorem firstCandidate_inSpace :
    ComputableInSpace (fun (p, b, k) => firstCandidate p.finishCount b k)
      (Tour.encFirstInput encControlParams encNode) (Tour.encSub encCandidate)
      fun x => (Tour.encFirstInput encControlParams encNode x).length := by
  let er := encPair encBool encNode
  have hn := encControlParams_finishCount_budget (fst encControlParams er)
  have hr := snd encControlParams er
  have hd := budget_comp_linear terminal_inSpace hr.snd'
  have hs := budget_comp_linear positiveSuffix_inSpace hr.snd'
  have hcount := budget_sumOrExit hn
    (budget_ite hr.fst' (budget_const 0) (budget_natSub hn (budget_const 1)))
  have hp := budget_comp_linear encNode_pending_matches_inSpace hr.snd'
  have hsmall := budget_finite (encC := Tour.encSub encCandidate) (firstAt 13 digitAt) hr.fst'
  refine (budget_ite hd hcount (budget_ite hp (budget_const (.ask .read))
    (budget_ite hs hsmall (budget_const (Tour.Sub.exit : Tour.Sub Candidate))))).of_enc_eq ?_
  rintro ⟨p, b, k⟩
  cases k with
  | suffix i w => cases i <;> rfl
  | pending | done => rfl

private abbrev encNextCtx := encPair encControlParams encBool

private theorem nextSum_inSpace :
    ComputableInSpace (fun ((p, b), w) => nextAt p.finishCount Candidate.sum b w)
      (encPair encNextCtx encNat) (Tour.encSub encCandidate)
      fun x => (encPair encNextCtx encNat x).length := by
  have hp := fst encNextCtx encNat
  have hw := snd encNextCtx encNat
  have hn := encControlParams_finishCount_budget hp.fst'
  have hnext := budget_sumOrExit hn (budget_natSucc hw)
  have hprev := budget_iteProp (budget_natLt (budget_const 0) hw)
    (budget_sumAsk (budget_natSub hw (budget_const 1)))
    (budget_const (Tour.Sub.exit : Tour.Sub Candidate))
  exact budget_iteProp (budget_natLt hw hn) (budget_ite hp.snd' hnext hprev)
    (budget_const (Tour.Sub.exit : Tour.Sub Candidate))

private theorem nextDigit_inSpace :
    ComputableInSpace (fun (b, d) => nextAt 13 digitAt b (digNat d))
      (encPair encBool (encFinite Dig)) (Tour.encSub encCandidate)
      fun x => (encPair encBool (encFinite Dig) x).length :=
  of_finite _

/-- Resuming the score enumeration takes space linear in the encoded control input. -/
theorem nextCandidate_inSpace :
    ComputableInSpace (fun (p, b, k, c) => nextCandidate p.finishCount b k c)
      (Tour.encNextInput encControlParams encNode encCandidate) (Tour.encSub encCandidate)
      fun x => (Tour.encNextInput encControlParams encNode encCandidate x).length := by
  let er := encPair encBool (encPair encNode encCandidate)
  have hp := fst encControlParams er
  have hr := snd encControlParams er
  have hk := hr.snd'.fst'
  have hc := hr.snd'.snd'
  have hd := budget_comp_linear terminal_inSpace hk
  have hs := budget_comp_linear positiveSuffix_inSpace hk
  have hsum := budget_comp_linear encCandidate_sum_field0?_inSpace hc
  have hdigit := budget_comp_linear encCandidate_digit_field0?_inSpace hc
  have hbig := budget_comp_linear (optionElimSnd
    (budget_const (Tour.Sub.exit : Tour.Sub Candidate)) nextSum_inSpace)
    (budget_prod (budget_prod hp hr.fst') hsum)
  have hsmall := budget_comp_linear (optionElimSnd
    (budget_const (Tour.Sub.exit : Tour.Sub Candidate)) nextDigit_inSpace)
    (budget_prod hr.fst' hdigit)
  refine (budget_ite hd hbig (budget_ite hs hsmall
    (budget_const (Tour.Sub.exit : Tour.Sub Candidate)))).of_enc_eq ?_
  rintro ⟨p, b, k, c⟩
  cases k with
  | suffix i w => cases i <;> cases c <;> rfl
  | pending | done => cases c <;> rfl

private abbrev encSuffixFields := encPair encNat encNat

private theorem indexSuffix_inSpace :
    ComputableInSpace (fun (p, i, w) => index p.place (.suffix i w))
      (encPair encControlParams encSuffixFields) encCandidate
      fun x => (encPair encControlParams encSuffixFields x).length := by
  have hp := encControlParams_place_budget (fst encControlParams encSuffixFields)
  have hs := snd encControlParams encSuffixFields
  exact budget_iteProp (budget_natEq hs.fst' (budget_natAdd hp (budget_const 5)))
    (encCandidate_sum_inSpace hs.snd') (budget_const Candidate.read)

/-- Compute the designated predecessor index using only the view parameters and local node. -/
theorem index_inSpace :
    let encIn := encPair encControlParams encNode
    ComputableInSpace (fun (p, k) => (control p.place p.finishCount).idx k)
      encIn encCandidate fun x => (encIn x).length := by
  let encIn := encPair encControlParams encNode
  change ComputableInSpace (fun (p, k) => index p.place k) encIn encCandidate
    (fun x => (encIn x).length)
  have hp := fst encControlParams encNode
  have hk := snd encControlParams encNode
  have hpd := budget_comp_linear encNode_pending_field2?_inSpace hk
  have hnon := budget_comp_linear (optionElim Candidate.read
    (encCandidate_digit_inSpace (budget_id (.refl _)))) hpd
  have hsf := budget_comp_linear encNode_suffix_payload?_inSpace hk
  have hyes := budget_comp_linear (optionElimSnd (budget_const Candidate.read) indexSuffix_inSpace)
    (budget_prod hp hsf)
  have hmatch := budget_comp_linear encNode_suffix_matches_inSpace hk
  exact (budget_ite hmatch hyes hnon).of_enc_eq fun ⟨p, k⟩ => by cases k <;> rfl

/-- A score-tour control step with scratch parameters. The encoded frame contains no copy of
the precision or total candidate count. -/
def act (p : ControlParams) (f : Tour.Frame Node Candidate) (o : Option Answer) :
    (Tour.Frame Node Candidate × Request) ⊕ Answer :=
  (control p.place p.finishCount).actWithCandidates
    (firstCandidate p.finishCount) (nextCandidate p.finishCount) p.bound f o

/-- Each indexed score-tour control step uses space linear in the encoded scratch parameters,
frame, and optional answer. It enumerates clipping candidates without an allocated list. -/
theorem act_inSpace :
    ComputableInSpace (fun (p, f, o) => act p f o)
      (Tour.encViewInput encControlParams encFrame encAnswer)
      (Tour.encViewOutput encFrame encRequest encAnswer)
      fun x => (Tour.encViewInput encControlParams encFrame encAnswer x).length := by
  let er := encOption encAnswer
  have hreturned := Tour.answerNode_inSpace encNode
  have hgot := budget_comp_linear hreturned (snd encNode (encPair encCandidate er)).snd'
  have hup := budget_comp_linear hreturned (snd encNode er)
  have hask : ComputableInSpace (fun (k, c) => Request.pre k c)
      (encPair encNode encCandidate) encRequest fun x => (encPair encNode encCandidate x).length :=
    (encRequest_pre_inSpace (fst encNode encCandidate) (snd encNode encCandidate)).weaken
      ((BigOLe.refl _).add (BigOLe.refl _))
  have hstep := encRequest_step_inSpace (budget_id (enc := encNode) (.refl _))
  have h := Tour.actWithCandidates_inSpace (control 0 0) ControlParams.bound
    (fun p => firstCandidate p.finishCount) (fun p => nextCandidate p.finishCount)
    (fun p => index p.place) (encControlParams_bound_budget (budget_id (.refl _)))
    firstCandidate_inSpace nextCandidate_inSpace marked_inSpace terminal_inSpace
    (budget_id (.refl _)) index_inSpace hask hgot hstep hup
  refine h.of_enc_eq ?_
  rintro ⟨p, ⟨ph, ctr, tok, k, sub⟩, o⟩
  cases sub with
  | enter | ask | got => rfl
  | up | exit => cases ph <;> rfl

/-- The view parameters are computable in the common workspace as long as that workspace
bounds the precision itself. The unrounded-sum count is stored in binary. -/
theorem budget_controlParams {X : Type} {encX : X ↪ List Bool} {S t K : X → ℕ}
    (ht : ComputableInSpace t encX encNat S) (htS : t ≼ S)
    (hK : ComputableInSpace K encX encNat S) :
    ComputableInSpace (fun x => ControlParams.ofPlace (t x) (K x)) encX encControlParams S := by
  have hexp := budget_natPow_constBase 2 (budget_natAdd ht (budget_const 5))
    (htS.add (.const 5 _))
  exact encControlParams_mk_budget ht (budget_natAdd
    (budget_natMul (budget_const 12) (budget_natSub hexp (budget_const 1))) (budget_const 1)) hK

/-- A tally starts at the rounded halt with an empty candidate and zero mark position. -/
def start (p : ControlParams) : Tour.Frame Node Candidate :=
  ⟨.tally, p.bound + 1, 0, .done, .enter⟩

private theorem start_inSpace :
    ComputableInSpace start encControlParams encFrame fun p => (encControlParams p).length :=
  Tour.encFrame_mk_budget encNode encCandidate (budget_const Tour.Phase.tally)
    (budget_natSucc (encControlParams_bound_budget (budget_id (.refl _))))
    (budget_const 0) (budget_const Node.done) (budget_const (Tour.Sub.enter : Tour.Sub Candidate))

private theorem view_inSpace :
    ComputableInSpace (fun (p, f, o) => (control p.place p.finishCount).act p.bound f o)
      (Tour.encViewInput encControlParams encFrame encAnswer)
      (Tour.encViewOutput encFrame encRequest encAnswer)
      fun x => (Tour.encViewInput encControlParams encFrame encAnswer x).length :=
  act_inSpace.of_enc_eq fun ⟨p, f, o⟩ =>
    congrArg (Tour.encViewOutput encFrame encRequest encAnswer)
      (actIndexed_eq p.place p.finishCount p.bound f o).symm

/-- The score assembly tally uses the indexed native view and the tour's saved-frame rule.
The leaf requests are supplied by the containing evaluator. -/
noncomputable def rawProc : RawProc encControlParams encRequest encAnswer encAnswer :=
  Tour.Control.rawProc (fun p => control p.place p.finishCount) (fun p => Legal p.place)
    ControlParams.bound start start_inSpace view_inSpace

end Native

private theorem map_eq_some_iff {S : Type} {cursor cursor' : S} {k : Node} {w : ℕ}
    {o : Option (ℕ × Node)} :
    o.map (fun (n, v) => ((n, cursor), v)) = some ((w, cursor'), k) ↔
      o = some (w, k) ∧ cursor = cursor' := by
  rcases o with _ | ⟨n, v⟩
  · simp
  · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
    tauto

/-- A successful assembly step preserves its cursor. -/
theorem step_cursor_eq {S : Type} {t : ℕ} {read : S → ℕ → Dig}
    {u v : (ℕ × S) × Node} (h : (tour t read).step u = some v) :
    (let ((_, source), _) := u
     let ((_, target), _) := v
     source = target) := by
  rcases u with ⟨⟨w, s⟩, k⟩
  rcases v with ⟨⟨w', s'⟩, k'⟩
  exact (map_eq_some_iff.mp h).2

/-- Every legal step can be reversed at its designated candidate index and legal predecessors
advance back to the same node. The same index works for a read at every cursor. -/
theorem sound {S : Type} (t : ℕ) (read : S → ℕ → Dig) :
    (tour t read).Sound (Legal t) (fun _ => True) where
  step_eq := by
    rintro ⟨⟨w, s⟩, k⟩ ⟨⟨w', s'⟩, k'⟩ c _ _ _ h
    change (back t (read s) (w, k) c).map _ = _ at h
    obtain ⟨hsome, hcursor⟩ := map_eq_some_iff.mp h
    subst s'
    obtain ⟨he, hi⟩ := back_eq_some.mp hsome
    exact ⟨map_eq_some_iff.mpr ⟨he, rfl⟩, hi⟩
  pre_eq := by
    rintro ⟨⟨w, s⟩, k⟩ ⟨⟨w', s'⟩, k'⟩ _ _ h
    change (advance t (read s') (w', k')).map _ = _ at h
    obtain ⟨hsome, hcursor⟩ := map_eq_some_iff.mp h
    subst s
    exact ⟨(advance_spec hsome).2.1,
      map_eq_some_iff.mpr ⟨back_eq_some.mpr ⟨hsome, rfl⟩, rfl⟩⟩
  pre_legal := by
    rintro ⟨⟨w, s⟩, k⟩ ⟨⟨w', s'⟩, k'⟩ c _ _ _ h
    change (back t (read s) (w, k) c).map _ = _ at h
    have he := (back_eq_some.mp (map_eq_some_iff.mp h).1).1
    exact ⟨legal_of_advance he, trivial⟩
  step_legal := by
    rintro ⟨⟨w, s⟩, k⟩ ⟨⟨w', s'⟩, k'⟩ _ _ h
    change (advance t (read s') (w', k')).map _ = _ at h
    exact ⟨(advance_spec (map_eq_some_iff.mp h).1).1, trivial⟩
  nodup := by
    intro k
    cases k with
    | suffix i w =>
      cases i with
      | zero => exact List.nodup_nil
      | succ i =>
        exact List.nodup_range.map_on fun _ ha _ hb he =>
          digitAt_inj (List.mem_range.mp ha) (List.mem_range.mp hb) he
    | pending => exact List.nodup_singleton _
    | done => exact List.nodup_range.map fun _ _ h => Candidate.sum.inj h
  mark_cands := by
    intro k h
    cases k with
    | suffix i w => cases i <;> simp_all [tour, control, marked, candidates]
    | pending | done => simp [tour, control, marked] at h

private theorem pre_decreases {S : Type} {t : ℕ} {read : S → ℕ → Dig}
    {u v : (ℕ × S) × Node} {c : Candidate} (h : (tour t read).pre v c = some u) :
    Legal t u.2 ∧ phase t u.2 < phase t v.2 := by
  rcases u with ⟨⟨w, s⟩, k⟩
  rcases v with ⟨⟨w', s'⟩, k'⟩
  change (back t (read s') (w', k') c).map _ = _ at h
  have he := (back_eq_some.mp (map_eq_some_iff.mp h).1).1
  exact ⟨legal_of_advance he, (advance_spec he).2.2.2⟩

/-- All legal predecessor trees are bounded by the number of assembly phases. The bound also
applies at artificial nodes and at rounded halts that have no canonical start. -/
theorem below {S : Type} (t : ℕ) (read : S → ℕ → Dig) (u : (ℕ × S) × Node)
    (hu : Legal t u.2) : (tour t read).Below (2 * (t + 5) + 2) u := by
  have go (n : ℕ) : ∀ v : (ℕ × S) × Node, phase t v.2 < n → (tour t read).Below n v := by
    induction n with
    | zero => intro v hv; omega
    | succ n ih =>
      intro v hv
      refine Or.inr fun c _ u h => ih u ?_
      have hl := (pre_decreases h).2
      omega
  apply go
  rcases u with ⟨_, k⟩
  cases k with
  | suffix i w =>
    have hi := hu.1
    change 2 * i < _
    omega
  | pending i w d =>
    have hi := hu.1
    change 2 * i + 1 < _
    omega
  | done =>
    change 2 * (t + 5) + 1 < _
    omega

private def prefixSum (read : ℕ → Dig) (t i : ℕ) : ℕ :=
  ∑ j ∈ range i, 2 ^ j * digNat (read (t + 4 - j))

private theorem prefixSum_succ (read : ℕ → Dig) (t i : ℕ) :
    ((suffixAt i (prefixSum read t i)).step (read (t + 4 - i))).word =
      prefixSum read t (i + 1) := by
  simp only [prefixSum, ScoreSuffix.step_word, suffixAt, sum_range_succ]

private theorem prefixSum_legal (read : ℕ → Dig) (t i : ℕ) :
    prefixSum read t i < sumCount i := by
  induction i with
  | zero => simp [prefixSum, sumCount]
  | succ i ih =>
    apply valid_iff.mp
    rw [← prefixSum_succ, suffixAt_step]
    exact ScoreSuffix.valid_step (valid_iff.mpr ih) _

private theorem reach_suffix {S : Type} (t : ℕ) (read : S → ℕ → Dig) (s : S) (i : ℕ)
    (hi : i ≤ t + 5) : (tour t read).Reach ((0, s), .suffix 0 0)
      ((0, s), .suffix i (prefixSum (read s) t i)) := by
  induction i with
  | zero => exact .refl
  | succ i ih =>
    let w := prefixSum (read s) t i
    let d := read s (t + 4 - i)
    have hlt : i < t + 5 := by omega
    have hw : w < sumCount i := prefixSum_legal (read s) t i
    have hs : Legal t (.suffix i w) := ⟨hlt.le, hw⟩
    have hp : Legal t (.pending i w d) := ⟨hlt, hw⟩
    have hread : (tour t read).step ((0, s), .suffix i w) = some ((0, s), .pending i w d) := by
      simp [tour, advance, hs, move, hlt, d]
    have hstep : (tour t read).step ((0, s), .pending i w d) =
        some ((0, s), .suffix (i + 1) (prefixSum (read s) t (i + 1))) := by
      simp [tour, advance, hp, move, w, d, prefixSum_succ]
    exact ((ih hlt.le).tail hread).tail hstep

/-- At each cursor, the empty suffix reaches the rounded word of that cursor's digit stream. -/
theorem reach_scoreWord {S : Type} (t : ℕ) (read : S → ℕ → Dig) (s : S) :
    (tour t read).Reach ((0, s), .suffix 0 0) ((scoreWord (read s) t, s), .done) := by
  have h := reach_suffix t read s (t + 5) le_rfl
  apply h.tail
  have hw : Legal t (.suffix (t + 5) (prefixSum (read s) t (t + 5))) :=
    ⟨le_rfl, prefixSum_legal (read s) t (t + 5)⟩
  have he : (suffixAt (t + 5) (prefixSum (read s) t (t + 5))).finish =
      scoreWord (read s) t :=
    ScoreSuffix.finish_eq_scoreWord (read s) t
  simp [tour, advance, hw, move, he]

/-- A rounded assembly halt has no outgoing score step. -/
theorem done_step {S : Type} (t : ℕ) (read : S → ℕ → Dig) (q : ℕ) (s : S) :
    (tour t read).step ((q, s), .done) = none := by
  cases q <;> simp [tour, advance, Legal, move]

/-- The empty suffix is the marked legal node of the score assembly. -/
theorem mark_empty {S : Type} (t : ℕ) (read : S → ℕ → Dig) :
    (tour t read).mark (.suffix 0 0) = true ∧ Legal t (.suffix 0 0) := by
  simp [tour, control, marked, Legal, sumCount]

/-- Any marked assembly state reaching a rounded halt is its canonical empty start. -/
theorem start_of_marked_reach_done {S : Type} {t : ℕ} {read : S → ℕ → Dig}
    {u : (ℕ × S) × Node} {q : ℕ} {s : S}
    (hm : (tour t read).mark u.2 = true) (hu : Legal t u.2)
    (hr : (tour t read).Reach u ((q, s), .done)) :
    u = ((0, s), .suffix 0 0) ∧ scoreWord (read s) t = q := by
  rcases u with ⟨⟨word, cursor⟩, node⟩
  obtain ⟨w, rfl⟩ : ∃ w, node = .suffix 0 w := by
    cases node with
    | suffix i w =>
      cases i with
      | zero => exact ⟨w, rfl⟩
      | succ i => simp [tour, control, marked] at hm
    | pending | done => simp [tour, control, marked] at hm
  have hw : w < sumCount 0 := hu.2
  have hzero : w = 0 := by simpa [sumCount, Nat.lt_one_iff] using hw
  subst w
  have hword : word = 0 := by
    cases word with
    | zero => rfl
    | succ word =>
      rcases hr.cases_head with h | ⟨_, h, _⟩
      · cases h
      · simp [tour, advance, move] at h
  subst word
  have he := (reach_scoreWord t read cursor).unique hr
    (done_step t read _ _) (done_step t read _ _)
  have he' := Prod.mk.inj (congrArg Prod.fst he)
  obtain ⟨hvalue, rfl⟩ := he'
  exact ⟨rfl, hvalue⟩

/-- A rounded assembly halt has exactly the canonical empty start at its cursor if the
cursor's score rounds to that word. This holds in either tour orientation. -/
theorem mem_marks_done {S : Type} (t : ℕ) (read : S → ℕ → Dig) (q : ℕ) (s : S)
    (forward : Bool) (u : (ℕ × S) × Node) :
    u ∈ (tour t read).marks forward (2 * (t + 5) + 2) ((q, s), .done) ↔
      u = ((0, s), .suffix 0 0) ∧ scoreWord (read s) t = q := by
  have hs := sound t read
  constructor
  · intro hm
    obtain ⟨hm, hl, _, hr⟩ := hs.mem_marks (y := ((q, s), .done)) trivial trivial hm
    exact start_of_marked_reach_done hm hl hr
  · rintro ⟨rfl, rfl⟩
    exact hs.mem_marks_of_reach (by simp [Legal, sumCount]) trivial
      (by simp [tour, control, marked]) (reach_scoreWord t read s) (below t read _ trivial)

private def moveReply {S : Type} (s : ℕ × S) : Option (ℕ × Node) → Answer × (ℕ × S)
  | none => (none, s)
  | some (w, k) => (some (.inr k), (w, s.2))

/-- The assembly edge interpreter. A rejected edge leaves the shared registers alone. -/
def reply {S : Type} (t : ℕ) (read : S → ℕ → Dig) (q : Request) (s : ℕ × S) :
    Option (ℕ ⊕ Node) × (ℕ × S) :=
  match q with
  | .nop => (none, s)
  | .step k => moveReply s (advance t (read s.2) (s.1, k))
  | .pre k c => moveReply s (back t (read s.2) (s.1, k) c)

/-- The arithmetic reply preserves any additional state carried alongside the digit cursor. -/
theorem reply_mapState {S U : Type} (f : S → U) (t : ℕ) (read : U → ℕ → Dig)
    (q : Request) (word : ℕ) (s : S) :
    reply t read q (word, f s) =
      (reply t (read ∘ f) q (word, s)).map id (fun (word, s) => (word, f s)) := by
  cases q with
  | nop => rfl
  | step k =>
    unfold reply
    dsimp only [Function.comp_apply]
    cases advance t (read (f s)) (word, k) <;> rfl
  | pre k c =>
    unfold reply
    dsimp only [Function.comp_apply]
    cases back t (read (f s)) (word, k) c <;> rfl

/-- The shared score word stays within the clip at the requested precision.
A successful reverse read clears it, and rejection keeps the existing word. -/
theorem reply_word_le {S : Type} (t : ℕ) (read : S → ℕ → Dig) (q : Request)
    (s : ℕ × S) {limit : ℕ} (hword : s.1 ≤ limit) (hclip : 2 ^ t ≤ limit) :
    let (_, word, _) := reply t read q s
    word ≤ limit := by
  change (reply t read q s).2.1 ≤ limit
  cases q with
  | nop => exact hword
  | step k =>
    change (moveReply s (advance t (read s.2) (s.1, k))).2.1 ≤ limit
    cases h : advance t (read s.2) (s.1, k) with
    | none => exact hword
    | some v =>
      rcases v with ⟨_, _⟩
      exact (advance_word_bounds h).2.trans hclip
  | pre k c =>
    change (moveReply s (back t (read s.2) (s.1, k) c)).2.1 ≤ limit
    cases h : back t (read s.2) (s.1, k) c with
    | none => exact hword
    | some v =>
      rcases v with ⟨w, v⟩
      have clear := (advance_word_bounds (back_eq_some.mp h).1).1
      change w = 0 at clear
      change w ≤ limit
      rw [clear]
      exact Nat.zero_le _

private def checkOffset (t : ℕ) (i w : ℕ) : Option ℕ :=
  if i < t + 5 ∧ w < sumCount i then some i else none

private def offsetAtInput (t : ℕ) : ℕ × Node → Option ℕ
  | (0, .suffix i w) => checkOffset t i w
  | _ => none

/-- The only digit needed by a step or predecessor request. An inverse read tests the digit
stored in the pending node at the same offset as its forward read. -/
def digitOffset (t : ℕ) (q : Request) (word : ℕ) : Option ℕ :=
  match q with
  | .nop => none
  | .step k => offsetAtInput t (word, k)
  | .pre k c => (recover t (word, k) c).bind (offsetAtInput t)

private theorem advance_eq_of_digit {t : ℕ} {u : ℕ × Node} {read read' : ℕ → Dig}
    (h : ∀ i, offsetAtInput t u = some i → read (t + 4 - i) = read' (t + 4 - i)) :
    advance t read u = advance t read' u := by
  rcases u with ⟨_ | n, k⟩
  · cases k with
    | suffix i w =>
      unfold advance
      split
      · rename_i hl
        simp only [move]
        split
        · rename_i hi
          rw [h i (by simp [offsetAtInput, checkOffset, hi, hl.2])]
        · rfl
      · rfl
    | pending | done => simp [advance, move]
  · cases k <;> simp [advance, move]

/-- A request depends on its digit reader only at the offset returned by `digitOffset`.
This permits a single restoring lower call for a read or a reverse-read check. -/
theorem reply_eq_of_digit {S : Type} {t : ℕ} {q : Request} {s : ℕ × S}
    {read read' : S → ℕ → Dig}
    (h : ∀ i, digitOffset t q s.1 = some i → read s.2 (t + 4 - i) = read' s.2 (t + 4 - i)) :
    reply t read q s = reply t read' q s := by
  cases q with
  | nop => rfl
  | step k =>
    simp only [reply]
    rw [advance_eq_of_digit (fun i hi => h i hi)]
  | pre k c =>
    simp only [reply, back]
    cases he : recover t (s.1, k) c with
    | none => rfl
    | some u =>
      simp only [Option.filter_some]
      have h' : advance t (read s.2) u = advance t (read' s.2) u :=
        advance_eq_of_digit fun i hi => h i (by simp [digitOffset, he, hi])
      rw [h']

private theorem offsetAtInput_eq_some {t i : ℕ} {u : ℕ × Node}
    (h : offsetAtInput t u = some i) :
    ∃ w, u = (0, .suffix i w) ∧ i < t + 5 ∧ w < sumCount i := by
  rcases u with ⟨_ | n, k⟩
  · cases k with
    | suffix j v =>
      simp only [offsetAtInput, checkOffset] at h
      split at h
      · obtain rfl := Option.some.inj h
        exact ⟨v, rfl, by assumption⟩
      · cases h
    | pending | done => cases h
  · cases k <;> cases h

private theorem recover_of_read {t word i w : ℕ} {k : Node} {c : Candidate}
    (h : recover t (word, k) c = some (0, .suffix i w)) (hi : i < t + 5) :
    ∃ d, word = 0 ∧ k = .pending i w d ∧ c = .read := by
  cases k with
  | suffix j v =>
    cases word <;> cases j <;> cases c <;> simp [recover] at h
  | pending j v d =>
    cases word <;> cases c <;> cases h
    exact ⟨d, rfl, rfl, rfl⟩
  | done =>
    cases c <;> simp [recover] at h
    omega

/-- A digit request has a clear shared word, and the saved request contains only the bounded
suffix at the requested offset and, on reversal, one proposed digit. -/
theorem digitOffset_spec {t word i : ℕ} {q : Request}
    (h : digitOffset t q word = some i) :
    word = 0 ∧ i < t + 5 ∧ ∃ w < sumCount i,
      q = .step (.suffix i w) ∨ ∃ d, q = .pre (.pending i w d) .read := by
  cases q with
  | nop => cases h
  | step k =>
    obtain ⟨w, hw, hi, hsum⟩ := offsetAtInput_eq_some h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
    exact ⟨rfl, hi, w, hsum, Or.inl rfl⟩
  | pre k c =>
    change Option.bind (recover t (word, k) c) (offsetAtInput t) = some i at h
    obtain ⟨u, hrecover, hinput⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w, rfl, hi, hsum⟩ := offsetAtInput_eq_some hinput
    obtain ⟨d, rfl, rfl, rfl⟩ := recover_of_read hrecover hi
    exact ⟨rfl, hi, w, hsum, Or.inr ⟨d, rfl⟩⟩

private def offsetFields : Request → Option (ℕ × ℕ)
  | .step (.suffix i w) | .pre (.pending i w _) .read => some (i, w)
  | _ => none

private theorem offsetFields_eq_some {r : Request} {i w : ℕ} :
    offsetFields r = some (i, w) ↔
      r = .step (.suffix i w) ∨ ∃ d, r = .pre (.pending i w d) .read := by
  cases r with
  | nop => simp [offsetFields]
  | step k => cases k <;> simp [offsetFields]
  | pre k c => cases k <;> cases c <;> simp [offsetFields]

private theorem digitOffset_eq (t : ℕ) (q : Request) (word : ℕ) :
    digitOffset t q word = if word = 0 then (offsetFields q).bind (fun (i, w) =>
      checkOffset t i w) else none := by
  apply Option.ext
  intro i
  constructor
  · intro h
    obtain ⟨rfl, hi, w, hw, hq⟩ := digitOffset_spec h
    have hf := offsetFields_eq_some.mpr hq
    simp [hf, checkOffset, hi, hw]
  · intro h
    split at h
    · subst word
      obtain ⟨⟨j, w⟩, hf, he⟩ := Option.bind_eq_some_iff.mp h
      rcases offsetFields_eq_some.mp hf with rfl | ⟨d, rfl⟩
      · exact he
      · exact he
    · cases h

section OffsetSpace

open Turing.MultiTapeTM.ComputableInSpace

private abbrev encOffsetFields := encPair encNat encNat
private noncomputable abbrev encPendingFields := encPair encNat (encPair encNat (encFinite Dig))

private theorem offsetFields_inSpace :
    ComputableInSpace offsetFields encRequest (encOption encOffsetFields)
      fun q => (encRequest q).length := by
  have hp := fst encNode encCandidate
  have hc := snd encNode encCandidate
  have hid := budget_id (enc := encPendingFields) (.refl _)
  have hfields := budget_optionSome (budget_prod hid.fst' hid.snd'.fst')
  have hpending := budget_comp_linear (optionElim none hfields) encNode_pending_payload?_inSpace
  have hrev := budget_ite (budget_comp_linear encCandidate_read_matches_inSpace hc)
    (budget_comp_linear hpending hp) (budget_const none)
  have hstep := budget_comp_linear (optionElim none encNode_suffix_payload?_inSpace)
    encRequest_step_field0?_inSpace
  have hpre := budget_comp_linear (optionElim none hrev) encRequest_pre_payload?_inSpace
  refine (budget_ite encRequest_step_matches_inSpace hstep hpre).of_enc_eq ?_
  intro r
  cases r with
  | nop => rfl
  | step k => cases k <;> rfl
  | pre k c => cases k <;> cases c <;> rfl

private theorem lt_sumCount_min (i w : ℕ) :
    w < sumCount (min i w.size) ↔ w < sumCount i := by
  have hsum (n : ℕ) : 2 ^ n ≤ sumCount n := by
    have hpos := Nat.two_pow_pos n
    simp only [sumCount, Nat.mul_sub, mul_one]
    omega
  by_cases h : i ≤ w.size
  · rw [min_eq_left h]
  · have hwi : w.size ≤ i := by omega
    rw [min_eq_right hwi]
    exact iff_of_true ((Nat.lt_size_self w).trans_le (hsum _))
      ((Nat.size_le.mp hwi).trans_le (hsum _))

private theorem checkOffset_inSpace :
    ComputableInSpace (fun (t, i, w) => checkOffset t i w)
      (encPair encNat encOffsetFields) (encOption encNat)
      fun x => (encPair encNat encOffsetFields x).length := by
  let ein := encPair encNat encOffsetFields
  have ht := fst encNat encOffsetFields
  have hfields := snd encNat encOffsetFields
  have hi := hfields.fst'
  have hw := hfields.snd'
  have hn := budget_natMin hi (budget_comp_linear natSize hw)
  have hb : (fun x : ℕ × ℕ × ℕ => min x.2.1 x.2.2.size) ≼ fun x => (ein x).length := by
    refine .of_le fun ⟨t, i, w⟩ => ?_
    have h := min_le_right i w.size
    simp only [ein, encOffsetFields, length_encPair, length_encNat_eq_size]
    omega
  have hpow := budget_twoPow hn hb
  have hcount := budget_natAdd (budget_natMul (budget_const 12)
    (budget_natSub hpow (budget_const 1))) (budget_const 1)
  have hok := budget_boolAnd (budget_natLt hi (budget_natAdd ht (budget_const 5)))
    (budget_natLt hw hcount)
  refine (budget_ite hok (budget_optionSome hi) (budget_const none)).of_enc_eq ?_
  rintro ⟨t, i, w⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, checkOffset]
  change (encOption encNat) (if i < t + 5 ∧ w < sumCount i then some i else none) =
    (encOption encNat) (if i < t + 5 ∧ w < sumCount (min i w.size) then some i else none)
  simp only [lt_sumCount_min]

/-- Identify the one lower digit query in space linear in the encoded precision, request and
shared word. The workspace bound also holds for a request with an out-of-range offset. -/
theorem digitOffset_inSpace :
    let encIn := encPair encNat (encPair encRequest encNat)
    ComputableInSpace (fun (t, q, word) => digitOffset t q word) encIn (encOption encNat)
      fun x => (encIn x).length := by
  let er := encPair encRequest encNat
  have hp := fst encNat er
  have hr := snd encNat er
  have hf := budget_comp_linear offsetFields_inSpace hr.fst'
  have hs := budget_comp_linear (optionElimSnd (budget_const none) checkOffset_inSpace)
    (budget_prod hp hf)
  refine (budget_ite (budget_natIsZero hr.snd') hs (budget_const none)).of_enc_eq ?_
  rintro ⟨t, q, word⟩
  simp only [decide_eq_true_eq, digitOffset_eq]
  by_cases hw : word = 0
  · rw [ite_eq_left hw, ite_eq_left hw]
    cases offsetFields q <;> rfl
  · rw [ite_eq_right hw, ite_eq_right hw]

end OffsetSpace

section EdgeSpace

open Turing.MultiTapeTM.ComputableInSpace

private noncomputable abbrev encAdvance := encOption (encPair encNat encNode)

variable {X : Type} {encX : X ↪ List Bool} {B : X → ℕ} {t i w : X → ℕ} {d : X → Dig}

-- Exponents from an artificial node are clipped before constructing the binary weight.
private theorem budget_edgeWeight (ht : ComputableInSpace t encX encNat B)
    (hi : ComputableInSpace i encX encNat B) (htB : t ≼ B) :
    ComputableInSpace (fun x => 2 ^ min (i x) (t x + 5)) encX encNat B :=
  budget_twoPow (budget_natMin hi (budget_natAdd ht (budget_const 5)))
    ((BigOLe.of_le fun _ => min_le_right _ _).trans (htB.add (.const 5 _)))

private theorem budget_edgeSumCount (ht : ComputableInSpace t encX encNat B)
    (hi : ComputableInSpace i encX encNat B) (htB : t ≼ B) :
    ComputableInSpace (fun x => sumCount (min (i x) (t x + 5))) encX encNat B :=
  budget_natAdd (budget_natMul (budget_const 12)
    (budget_natSub (budget_edgeWeight ht hi htB) (budget_const 1))) (budget_const 1)

private theorem budget_advance_suffix (ht : ComputableInSpace t encX encNat B)
    (hi : ComputableInSpace i encX encNat B) (hw : ComputableInSpace w encX encNat B)
    (hd : ComputableInSpace d encX (encFinite Dig) B) (htB : t ≼ B) :
    ComputableInSpace (fun x => advance (t x) (fun _ => d x) (0, .suffix (i x) (w x)))
      encX encAdvance B := by
  have ht' := budget_natAdd ht (budget_const 5)
  have hc := budget_edgeSumCount ht hi htB
  have hlegal := budget_boolAnd (budget_natLe hi ht') (budget_natLt hw hc)
  have hp := (encNode_pending_inSpace hi hw hd).weaken
    ((BigOLe.refl B).add ((BigOLe.refl B).add (BigOLe.refl B)))
  have hread := budget_optionSome (budget_prod (budget_const (encB := encNat) 0) hp)
  have hround := ScoreSuffix.budget_finish
    (encScoreSuffix_mk_budget (budget_edgeWeight ht hi htB) hw)
  have hfin := budget_optionSome (budget_prod hround (budget_const (encB := encNode) Node.done))
  refine (budget_ite hlegal (budget_ite (budget_natLt hi ht') hread hfin)
    (budget_const none)).of_enc_eq ?_
  intro x
  by_cases hb : i x ≤ t x + 5
  · rcases hb.lt_or_eq with hl | he
    · simp [advance, Legal, move, hb, hl, sumCount]
    · simp [advance, Legal, move, he, suffixAt, sumCount]
  · simp [advance, Legal, hb]

private theorem budget_advance_pending (ht : ComputableInSpace t encX encNat B)
    (hi : ComputableInSpace i encX encNat B) (hw : ComputableInSpace w encX encNat B)
    (hd : ComputableInSpace d encX (encFinite Dig) B) (htB : t ≼ B) :
    ComputableInSpace (fun x => advance (t x) (fun _ => d x) (0, .pending (i x) (w x) (d x)))
      encX encAdvance B := by
  have hc := budget_edgeSumCount ht hi htB
  have hlegal := budget_boolAnd (budget_natLt hi (budget_natAdd ht (budget_const 5)))
    (budget_natLt hw hc)
  have hstep := ScoreSuffix.budget_step
    (encScoreSuffix_mk_budget (budget_edgeWeight ht hi htB) hw) hd
  have hp := (encNode_suffix_inSpace (budget_natSucc hi) (encScoreSuffix_word_budget hstep)).weaken
    ((BigOLe.refl B).add (.refl B))
  refine (budget_ite hlegal (budget_optionSome (budget_prod (budget_const (encB := encNat) 0) hp))
    (budget_const none)).of_enc_eq ?_
  intro x
  by_cases hb : i x < t x + 5
  · simp [advance, Legal, move, hb, min_eq_left hb.le, suffixAt, sumCount]
  · simp [advance, Legal, hb]

private noncomputable abbrev encEdgeCtx := encPair encNat (encFinite Dig)

private theorem advanceCore_inSpace :
    let encIn := encPair encEdgeCtx encNode
    ComputableInSpace (fun ((t, d), k) => advance t (fun _ => d) (0, k))
      encIn encAdvance fun x => x.1.1 + (encIn x).length := by
  let es := encPair encEdgeCtx encOffsetFields
  let ep := encPair encEdgeCtx encPendingFields
  let encIn := encPair encEdgeCtx encNode
  let Bs (x : (ℕ × Dig) × ℕ × ℕ) := x.1.1 + (es x).length
  let Bp (x : (ℕ × Dig) × ℕ × ℕ × Dig) := x.1.1 + (ep x).length
  have hBs : (fun x => (es x).length) ≼ Bs := .of_le fun _ => Nat.le_add_left _ _
  have hBp : (fun x => (ep x).length) ≼ Bp := .of_le fun _ => Nat.le_add_left _ _
  have hsc := ((fst encEdgeCtx encOffsetFields).weaken hBs)
  have hsf := ((snd encEdgeCtx encOffsetFields).weaken hBs)
  have hpc := ((fst encEdgeCtx encPendingFields).weaken hBp)
  have hpf := ((snd encEdgeCtx encPendingFields).weaken hBp)
  have hs := budget_advance_suffix hsc.fst' hsf.fst' hsf.snd' hsc.snd'
    (.of_le fun _ => Nat.le_add_right _ _)
  have hp := budget_advance_pending hpc.fst' hpf.fst' hpf.snd'.fst' hpf.snd'.snd'
    (.of_le fun _ => Nat.le_add_right _ _)
  have h := encNode_elim_inSpace hs hp (budget_const (encB := encAdvance)
    (encIn := encPair encEdgeCtx encUnit) (Bs := fun _ => 0) none)
  refine (h.of_enc_eq ?_).weaken ?_
  · rintro ⟨⟨t, d⟩, k⟩
    cases k <;> rfl
  · refine ⟨5, ?_⟩
    rintro ⟨⟨t, d⟩, k⟩
    cases k <;> simp only [encNode_elim, encNode_toSum, encNode_apply, Sum.elim_inl,
      Sum.elim_inr, encSum_inl, encSum_inr, length_encPair, List.length_cons,
      es, ep, Bs, Bp] <;> omega

private theorem budget_advance {word : X → ℕ} {k : X → Node}
    (ht : ComputableInSpace t encX encNat B) (hd : ComputableInSpace d encX (encFinite Dig) B)
    (hw : ComputableInSpace word encX encNat B) (hk : ComputableInSpace k encX encNode B)
    (htB : t ≼ B) :
    ComputableInSpace (fun x => advance (t x) (fun _ => d x) (word x, k x))
      encX encAdvance B := by
  have hinput := budget_prod (budget_prod ht hd) hk
  have hc := budget_comp advanceCore_inSpace hinput (htB.add hinput.length_le)
  refine (budget_ite (budget_natIsZero hw) hc (budget_const none)).of_enc_eq ?_
  intro x
  cases word x <;> simp [advance, move]

private theorem budget_moveReply {word : X → ℕ} {edge : X → Option (ℕ × Node)}
    (hw : ComputableInSpace word encX encNat B) (he : ComputableInSpace edge encX encAdvance B) :
    ComputableInSpace (fun x =>
      let (reply, newWord, _) := moveReply (word x, ()) (edge x)
      (reply, newWord)) encX (encPair encAnswer encNat) B := by
  let er := encPair encNat encNode
  let eo := encPair encAnswer encNat
  have hnone : ComputableInSpace (fun x : ℕ => (none, x)) encNat eo
      (fun x => (encNat x).length) :=
    budget_prod (budget_const none) (budget_id (.refl _))
  have hs := snd encNat er
  have hnode := budget_optionSome (budget_sumInr (encB := encNat) hs.snd')
  have hsome : ComputableInSpace (fun (_, w, k) => (some (.inr k), w)) (encPair encNat er) eo
      (fun x => (encPair encNat er x).length) :=
    budget_prod hnode hs.fst'
  have h := budget_comp_linear (optionElimSnd hnone hsome) (budget_prod hw he)
  refine h.of_enc_eq ?_
  intro x
  cases edge x with
  | none => rfl
  | some a => rcases a with ⟨w, node⟩; rfl

/-- With its digit supplied, a forward assembly request returns the next reply and shared word
within the common workspace. The precision itself must fit that workspace. -/
private theorem budget_reply_step {word : X → ℕ} {k : X → Node}
    (ht : ComputableInSpace t encX encNat B) (hd : ComputableInSpace d encX (encFinite Dig) B)
    (hw : ComputableInSpace word encX encNat B) (hk : ComputableInSpace k encX encNode B)
    (htB : t ≼ B) :
    ComputableInSpace (fun x =>
      let (reply, newWord, _) := reply (t x) (fun (_ : Unit) _ => d x) (.step (k x)) (word x, ())
      (reply, newWord)) encX (encPair encAnswer encNat) B := by
  exact budget_moveReply hw (budget_advance ht hd hw hk htB)

-- Oversized inverse additions cannot be predecessors of a legal forward step.
private def recoverWithin (t : ℕ) (word : ℕ) (k : Node) (c : Candidate) : Option (ℕ × Node) :=
  if (match k with
    | .suffix i _ => decide (i ≤ t + 5)
    | _ => true) then recover t (word, k) c else none

private theorem back_eq_within (t : ℕ) (read : ℕ → Dig) (word : ℕ) (k : Node) (c : Candidate) :
    back t read (word, k) c = (recoverWithin t word k c).filter
      fun u => decide (index t u.2 = c ∧ advance t read u = some (word, k)) := by
  cases k with
  | pending | done => rfl
  | suffix i w =>
    by_cases h : i ≤ t + 5
    · simp [recoverWithin, h, back]
    · have hnone : back t read (word, .suffix i w) c = none := by
        cases hv : back t read (word, .suffix i w) c with
        | none => rfl
        | some u => exact (h (advance_spec (back_eq_some.mp hv).1).1.1).elim
      simp [recoverWithin, h, hnone]

private theorem budget_inverseWeight (ht : ComputableInSpace t encX encNat B)
    (hi : ComputableInSpace i encX encNat B) (hw : ComputableInSpace w encX encNat B)
    (hd : ComputableInSpace d encX (encFinite Dig) B) (htB : t ≼ B) :
    ComputableInSpace (fun x =>
      if 0 < i x ∧ i x ≤ t x + 5 then
        ((suffixAt (i x) (w x)).unstep (d x)).map fun r =>
          (0, Node.pending (i x - 1) r.word (d x))
      else none) encX encAdvance B := by
  let ep := encPair encNat (encFinite Dig)
  have hc := fst ep encScoreSuffix
  have hr := snd ep encScoreSuffix
  let sz := fun x => (encPair ep encScoreSuffix x).length
  have hn := (encNode_pending_inSpace hc.fst'
    (encScoreSuffix_word_budget hr) hc.snd').weaken
    ((BigOLe.refl sz).add ((BigOLe.refl sz).add (BigOLe.refl sz)))
  have hsome := budget_optionSome (budget_prod (budget_const (encB := encNat) 0) hn)
  have hrecover := ScoreSuffix.budget_unstep
    (encScoreSuffix_mk_budget (budget_edgeWeight ht hi htB) hw) hd
  have hin := budget_prod (budget_prod (budget_natSub hi (budget_const 1)) hd) hrecover
  have hmap := budget_comp_linear (optionElimSnd (budget_const (encB := encAdvance) none) hsome) hin
  have hok := budget_boolAnd (budget_natLt (budget_const 0) hi)
    (budget_natLe hi (budget_natAdd ht (budget_const 5)))
  refine (budget_ite hok hmap (budget_const none)).of_enc_eq ?_
  intro x
  by_cases h : 0 < i x ∧ i x ≤ t x + 5
  · simp only [h, decide_eq_true_eq, Bool.and_eq_true, suffixAt, min_eq_left h.2]
    cases (ScoreSuffix.mk (2 ^ i x) (w x)).unstep (d x) <;> rfl
  · simp [h]

private noncomputable abbrev encReverseCtx := encPair encNat (encPair encNat encCandidate)

private theorem recoverWithin_inSpace :
    let encIn := encPair encReverseCtx encNode
    ComputableInSpace (fun ((t, word, c), k) => recoverWithin t word k c)
      encIn encAdvance fun x => x.1.1 + (encIn x).length := by
  let es := encPair encReverseCtx encOffsetFields
  let encIn := encPair encReverseCtx encNode
  let Bs (x : (ℕ × ℕ × Candidate) × ℕ × ℕ) := x.1.1 + (es x).length
  have hBs : (fun x => (es x).length) ≼ Bs := .of_le fun _ => Nat.le_add_left _ _
  have hsc := (fst encReverseCtx encOffsetFields).weaken hBs
  have hsf := (snd encReverseCtx encOffsetFields).weaken hBs
  have hdigit := budget_comp_linear encCandidate_digit_field0?_inSpace hsc.snd'.snd'
  have hword := budget_natIsZero hsc.snd'.fst'
  have hd := budget_optionGetD (toDig 0) hdigit
  have hs := budget_inverseWeight hsc.fst' hsf.fst' hsf.snd' hd
    (.of_le fun _ => Nat.le_add_right _ _)
  have hs := budget_ite (budget_boolAnd hword (budget_optionIsSome hdigit)) hs
    (budget_const none)
  have hpc := fst encReverseCtx encPendingFields
  have hpf := snd encReverseCtx encPendingFields
  have hp := (encNode_suffix_inSpace hpf.fst' hpf.snd'.fst').weaken
    ((BigOLe.refl _).add (BigOLe.refl _))
  have hp := budget_ite (budget_boolAnd (budget_natIsZero hpc.snd'.fst')
    (budget_comp_linear encCandidate_read_matches_inSpace hpc.snd'.snd'))
    (budget_optionSome (budget_prod (budget_const (encB := encNat) 0) hp))
    (budget_const none)
  have hdc := fst encReverseCtx encUnit
  have hsum := budget_comp_linear encCandidate_sum_field0?_inSpace hdc.snd'.snd'
  have hoff := budget_natAdd hdc.fst' (budget_const 5)
  have hdst := (encNode_suffix_inSpace hoff (budget_optionGetD 0 hsum)).weaken
    ((BigOLe.refl _).add (BigOLe.refl _))
  have hf := budget_ite (budget_optionIsSome hsum)
    (budget_optionSome (budget_prod (budget_const (encB := encNat) 0) hdst))
    (budget_const none)
  have h := encNode_elim_inSpace hs hp hf
  refine (h.of_enc_eq ?_).weaken ?_
  · rintro ⟨⟨t, word, c⟩, k⟩
    cases k with
    | suffix i w =>
      cases word <;> cases i <;> cases c <;>
        simp [recoverWithin, recover, encNode_elim, encNode_toSum,
          encCandidate_digit_field0?]
    | pending i w d =>
      cases word <;> cases c <;> rfl
    | done =>
      cases c <;> simp [recoverWithin, recover, encNode_elim, encNode_toSum,
        encCandidate_sum_field0?]
  · refine ⟨5, ?_⟩
    rintro ⟨⟨t, word, c⟩, k⟩
    cases k <;> simp only [encNode_elim, encNode_toSum, encNode_apply, Sum.elim_inl,
      Sum.elim_inr, encSum_inl, encSum_inr, length_encPair, List.length_cons,
      es, encOffsetFields, encPendingFields, Bs] <;> omega

private noncomputable abbrev encBackCtx :=
  encPair encEdgeCtx (encPair (encPair encNat encNode) encCandidate)

private theorem filterRecovered_inSpace :
    let encIn := encPair encBackCtx (encPair encNat encNode)
    ComputableInSpace (fun (((t, d), v, c), u) =>
      if index t u.2 = c ∧ advance t (fun _ => d) u = some v then some u else none)
      encIn encAdvance fun x => x.1.1.1 + (encIn x).length := by
  let ev := encPair encNat encNode
  let encIn := encPair encBackCtx ev
  let size := fun x => x.1.1.1 + (encIn x).length
  have hb : (fun x => (encIn x).length) ≼ size := .of_le fun _ => Nat.le_add_left _ _
  have hx := (fst encBackCtx ev).weaken hb
  have hu := (snd encBackCtx ev).weaken hb
  have ht := hx.fst'.fst'
  have hd := hx.fst'.snd'
  have hidx := budget_comp_linear index_inSpace (budget_prod
    (encControlParams_mk_budget ht (budget_const 0) (budget_const 0)) hu.snd')
  have hc := budget_decideEq hidx hx.snd'.snd'
  have ha := budget_advance ht hd hu.fst' hu.snd' (.of_le fun _ => Nat.le_add_right _ _)
  have he := budget_decideEq ha (budget_optionSome hx.snd'.fst')
  refine (budget_ite (budget_boolAnd hc he) (budget_optionSome hu)
    (budget_const none)).of_enc_eq ?_
  rintro ⟨⟨⟨t, d⟩, v, c⟩, u⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, control, Prod.eta]
  by_cases he : index t u.2 = c <;> simp [he, encAdvance, ev]

private theorem filterRecovery_inSpace :
    let encIn := encPair encBackCtx encAdvance
    ComputableInSpace (fun (((t, d), v, c), recovered) =>
      recovered.filter fun u => decide (index t u.2 = c ∧ advance t (fun _ => d) u = some v))
      encIn encAdvance fun x => x.1.1.1 + (encIn x).length := by
  let encIn := encPair encBackCtx encAdvance
  obtain ⟨_, hnone⟩ := (budget_const (encIn := encBackCtx) (encB := encAdvance)
    (Bs := fun _ => 0) none).exists_inO
  obtain ⟨_, hsome⟩ := filterRecovered_inSpace.exists_inO
  have h := of_inO (ComputableInO.optionElimSnd hnone hsome)
  refine (h.of_enc_eq ?_).weaken ?_
  · rintro ⟨⟨⟨t, d⟩, v, c⟩, _ | u⟩
    · rfl
    · simp [Option.filter]
  · refine ⟨2, ?_⟩
    rintro ⟨⟨⟨t, d⟩, v, c⟩, _ | u⟩ <;>
      simp only [encAdvance, Option.elim_none, Option.elim_some, length_encPair,
        encOption_some, List.length_cons] <;> omega

private theorem budget_back {word : X → ℕ} {k : X → Node} {c : X → Candidate}
    (ht : ComputableInSpace t encX encNat B) (hd : ComputableInSpace d encX (encFinite Dig) B)
    (hw : ComputableInSpace word encX encNat B) (hk : ComputableInSpace k encX encNode B)
    (hc : ComputableInSpace c encX encCandidate B) (htB : t ≼ B) :
    ComputableInSpace (fun x => back (t x) (fun _ => d x) (word x, k x) (c x))
      encX encAdvance B := by
  have hin := budget_prod (budget_prod ht (budget_prod hw hc)) hk
  have hr := budget_comp recoverWithin_inSpace hin (htB.add hin.length_le)
  have hctx := budget_prod (budget_prod ht hd) (budget_prod (budget_prod hw hk) hc)
  have ha := budget_prod hctx hr
  refine (budget_comp filterRecovery_inSpace ha (htB.add ha.length_le)).of_enc_eq ?_
  intro x
  exact congrArg encAdvance (back_eq_within (t x) (fun _ => d x) (word x) (k x) (c x))

/-- With its digit supplied, a reverse assembly request checks its candidate and restores the
word on rejection within the common workspace. The precision itself must fit that workspace. -/
private theorem budget_reply_pre {word : X → ℕ} {k : X → Node} {c : X → Candidate}
    (ht : ComputableInSpace t encX encNat B) (hd : ComputableInSpace d encX (encFinite Dig) B)
    (hw : ComputableInSpace word encX encNat B) (hk : ComputableInSpace k encX encNode B)
    (hc : ComputableInSpace c encX encCandidate B) (htB : t ≼ B) :
    ComputableInSpace (fun x =>
      let (reply, newWord, _) :=
        reply (t x) (fun (_ : Unit) _ => d x) (.pre (k x) (c x)) (word x, ())
      (reply, newWord)) encX (encPair encAnswer encNat) B := by
  exact budget_moveReply hw (budget_back ht hd hw hk hc htB)

private noncomputable abbrev encReplyCtx := encPair encEdgeCtx encNat

private theorem replyCore_inSpace :
    let encIn := encPair encReplyCtx encRequest
    ComputableInSpace (fun (((t, d), w), q) =>
      let (reply, newWord, _) := reply t (fun (_ : Unit) _ => d) q (w, ())
      (reply, newWord)) encIn (encPair encAnswer encNat)
      fun x => x.1.1.1 + (encIn x).length := by
  let es := encPair encReplyCtx encNode
  let ep := encPair encReplyCtx (encPair encNode encCandidate)
  let eo := encPair encAnswer encNat
  let Bs (x : ((ℕ × Dig) × ℕ) × Node) := x.1.1.1 + (es x).length
  let Bp (x : ((ℕ × Dig) × ℕ) × Node × Candidate) := x.1.1.1 + (ep x).length
  have hBs : (fun x => (es x).length) ≼ Bs := .of_le fun _ => Nat.le_add_left _ _
  have hBp : (fun x => (ep x).length) ≼ Bp := .of_le fun _ => Nat.le_add_left _ _
  have hsc := (fst encReplyCtx encNode).weaken hBs
  have hs := budget_reply_step hsc.fst'.fst' hsc.fst'.snd' hsc.snd'
    ((snd encReplyCtx encNode).weaken hBs) (.of_le fun _ => Nat.le_add_right _ _)
  have hc := fst encReplyCtx encUnit
  have hnone : ComputableInSpace (fun (((_, _), w), _) => (none, w))
      (encPair encReplyCtx encUnit) eo (fun x => (encPair encReplyCtx encUnit x).length) :=
    budget_prod (budget_const none) hc.snd'
  have hpc := (fst encReplyCtx (encPair encNode encCandidate)).weaken hBp
  have hpn := (snd encReplyCtx (encPair encNode encCandidate)).weaken hBp
  have hp := budget_reply_pre hpc.fst'.fst' hpc.fst'.snd' hpc.snd' hpn.fst' hpn.snd'
    (.of_le fun _ => Nat.le_add_right _ _)
  have h := encRequest_elim_inSpace hnone hs hp
  refine (h.of_enc_eq ?_).weaken ?_
  · rintro ⟨⟨⟨t, d⟩, w⟩, q⟩
    cases q <;> rfl
  · refine ⟨5, ?_⟩
    rintro ⟨⟨⟨t, d⟩, w⟩, q⟩
    cases q <;> simp only [encRequest_elim, encRequest_toSum, encRequest_apply, Sum.elim_inl,
      Sum.elim_inr, encSum_inl, encSum_inr, length_encPair, List.length_cons,
      es, ep, Bs, Bp] <;> omega

/-- A supplied digit suffices to interpret any assembly request, including an inverse check.
The local workspace covers the precision and all inputs. Rejected edges return the original word. -/
theorem budget_reply {word : X → ℕ} {q : X → Request}
    (ht : ComputableInSpace t encX encNat B) (hd : ComputableInSpace d encX (encFinite Dig) B)
    (hw : ComputableInSpace word encX encNat B) (hq : ComputableInSpace q encX encRequest B)
    (htB : t ≼ B) :
    ComputableInSpace (fun x =>
      let (reply, newWord, _) := reply (t x) (fun (_ : Unit) _ => d x) (q x) (word x, ())
      (reply, newWord)) encX (encPair encAnswer encNat) B := by
  have hin := budget_prod (budget_prod (budget_prod ht hd) hw) hq
  exact budget_comp replyCore_inSpace hin (htB.add hin.length_le)

end EdgeSpace

private theorem length_encNat_sum {i w : ℕ} (hw : w < sumCount i) :
    (encNat w).length ≤ i + 4 := by
  refine length_encNat_eq_size _ ▸ Nat.size_le.mpr ?_
  rw [pow_add]
  simp only [sumCount, Nat.mul_sub, mul_one] at hw
  have hp := Nat.two_pow_pos i
  omega

private theorem length_encNode_suffix {i w : ℕ} (hw : w < sumCount i) :
    (encNode (.suffix i w)).length ≤ 20 * (i + 1) + Nat.card Dig := by
  have hi := length_encNat_le_self i
  have hs := length_encNat_sum hw
  simp only [encNode_apply, encNode_toSum, encSum_inl, List.length_cons, length_encPair]
  omega

private theorem length_encNode_pending {i w : ℕ} (hw : w < sumCount i) (d : Dig) :
    (encNode (.pending i w d)).length ≤ 20 * (i + 1) + Nat.card Dig := by
  have hi := length_encNat_le_self i
  have hs := length_encNat_sum hw
  have hd := length_encFinite_lt (α := Dig) d
  simp only [encNode_apply, encNode_toSum, encSum_inl, encSum_inr, List.length_cons, length_encPair]
  omega

private theorem length_encCandidate_suffix {finishCount i w : ℕ} {c : Candidate}
    (hc : c ∈ candidates finishCount (.suffix i w)) :
    (encCandidate c).length ≤ 2 + Nat.card Dig := by
  cases i with
  | zero => cases hc
  | succ i =>
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
    have hd := length_encFinite_lt (α := Dig) (digitFor j)
    change (encCandidate (.digit (digitFor j))).length ≤ _
    simp only [encCandidate_apply, encCandidate_toSum, encSum_inl, encSum_inr, List.length_cons]
    omega

private theorem length_encCandidate_read : (encCandidate .read).length = 1 := by
  simp [encCandidate_apply, encCandidate_toSum, encUnit]

/-- The scored node and the current predecessor index fit a bound linear in precision.
At the clipped end the predecessor index can carry one complete shifted sum. -/
theorem register_lengths {S : Type} (t : ℕ) (read : S → ℕ → Dig) {k : Node}
    (hk : Legal t k) :
    (encNode k).length ≤ 20 * (t + 6) + Nat.card Dig ∧
      ∀ c ∈ (tour t read).cands k, (encCandidate c).length ≤ t + 11 + Nat.card Dig := by
  constructor
  · cases k with
    | suffix i w =>
      have h := length_encNode_suffix hk.2
      have hi := hk.1
      omega
    | pending i w d =>
      have h := length_encNode_pending hk.2 d
      have hi := hk.1
      omega
    | done =>
      change 2 ≤ _
      omega
  · intro c hc
    cases k with
    | suffix i w =>
      have h := length_encCandidate_suffix hc
      omega
    | pending i w d =>
      change c ∈ [Candidate.read] at hc
      obtain rfl := List.mem_singleton.mp hc
      rw [length_encCandidate_read]
      omega
    | done =>
      change c ∈ (List.range (sumCount (t + 5))).map Candidate.sum at hc
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hc
      have h := length_encNat_sum (List.mem_range.mp hw)
      simp only [encCandidate_apply, encCandidate_toSum, encSum_inr, List.length_cons]
      omega

/-- The encoded lookup request is short even during reverse traversal. Its length is linear in
the relative offset, and the shared rounded word has already been cleared. -/
theorem digitOffset_request_length {t word i : ℕ} {q : Request}
    (h : digitOffset t q word = some i) :
    word = 0 ∧ (encRequest q).length ≤ 50 * (i + 1) + 2 * Nat.card Dig := by
  obtain ⟨rfl, _, w, hw, hq⟩ := digitOffset_spec h
  refine ⟨rfl, ?_⟩
  rcases hq with rfl | ⟨d, rfl⟩
  · have hn := length_encNode_suffix hw
    simp only [encRequest_apply, encRequest_toSum, encSum_inl, encSum_inr, List.length_cons]
    omega
  · have hn := length_encNode_pending hw d
    simp only [encRequest_apply, encRequest_toSum, encSum_inr, List.length_cons,
      length_encPair, length_encCandidate_read]
    omega

/-- A digit request bounds both the encoded score node and every legal candidate at it.
These bounds also apply when the score is part of a larger tour. -/
theorem digitOffset_sizes {S : Type} {t word i : ℕ} {read : S → ℕ → Dig}
    {k : Node} {q : Request}
    (hq : q = .step k ∨ ∃ c, q = .pre k c) (hd : digitOffset t q word = some i) :
    (encNode k).length ≤ 20 * (i + 1) + Nat.card Dig ∧
      ∀ c ∈ (tour t read).cands k, (encCandidate c).length ≤ 2 + Nat.card Dig := by
  obtain ⟨_, _, w, hw, hform⟩ := digitOffset_spec hd
  have hshape : k = .suffix i w ∨ ∃ d, k = .pending i w d := by
    rcases hq with he | ⟨c, he⟩
    · rcases hform with hstep | ⟨d, hpre⟩
      · exact Or.inl (Request.step.inj (he.symm.trans hstep))
      · cases he.symm.trans hpre
    · rcases hform with hstep | ⟨d, hpre⟩
      · cases he.symm.trans hstep
      · exact Or.inr ⟨d, (Request.pre.inj (he.symm.trans hpre)).1⟩
  have hnode : (encNode k).length ≤ 20 * (i + 1) + Nat.card Dig := by
    rcases hshape with he | ⟨d, he⟩
    · rw [he]
      exact length_encNode_suffix hw
    · rw [he]
      exact length_encNode_pending hw d
  have hcand (c) (hc : c ∈ (tour t read).cands k) :
      (encCandidate c).length ≤ 2 + Nat.card Dig := by
    change c ∈ candidates (sumCount (t + 5)) k at hc
    rcases hshape with he | ⟨d, he⟩
    · rw [he] at hc
      exact length_encCandidate_suffix hc
    · rw [he] at hc
      obtain rfl : c = .read := List.mem_singleton.mp hc
      rw [length_encCandidate_read]
      omega
  exact ⟨hnode, hcand⟩

/-- At a digit boundary the saved tour frame and encoded request are both charged to the
relative offset. This includes the reversed read, whose only candidate token is a tag. -/
theorem digitOffset_saves {S : Type} {t K word i : ℕ} {read : S → ℕ → Dig}
    {f : Tour.Frame Node Candidate} {q : Request}
    (hs : (tour t read).toControl.Saves (Legal t) K f q)
    (hd : digitOffset t q word = some i) :
    word = 0 ∧ (Tour.encFrame encNode encCandidate f).length + (encRequest q).length + 1 ≤
      120 * (i + 1) + 5 * Nat.card Dig + 4 * (encNat (K + 1)).length := by
  have ⟨hzero, hreq⟩ := digitOffset_request_length hd
  have hq : q = .step f.node ∨ ∃ c, q = .pre f.node c := by
    rcases hs.2 with he | ⟨c, _, he⟩ | ⟨_, he⟩
    · change q = .nop at he
      simp [he, digitOffset] at hd
    · exact Or.inr ⟨c, he⟩
    · exact Or.inl he
  obtain ⟨hnode, hcand⟩ := digitOffset_sizes (read := read) hq hd
  have hframe := hs.1.length_encFrame_le encNode encCandidate _ _ hnode hcand
  exact ⟨hzero, by omega⟩

/-- The raw tally's saved frame and request satisfy the relative digit charge. Its reconstructed
view parameters do not occur in these encodings. -/
theorem rawProc_digit_saves {t K word i : ℕ} {f : rawProc.Z} {q : Request}
    (hs : rawProc.Saves (ControlParams.ofPlace t K) f q)
    (hd : digitOffset t q word = some i) :
    word = 0 ∧ (rawProc.enc f).length + (encRequest q).length + 1 ≤
      120 * (i + 1) + 5 * Nat.card Dig + 4 * (encNat (K + 1)).length :=
  digitOffset_saves (read := fun (_ : Unit) _ => toDig 0) hs hd

/-- Reverse a pending read only when the digit at the cursor matches the recorded digit. -/
theorem reply_reverse_read {S : Type} (t : ℕ) (read : S → ℕ → Dig) (s : S)
    {i w : ℕ} {d : Dig} (h : Legal t (.pending i w d)) :
    reply t read (.pre (.pending i w d) .read) (0, s) =
      if read s (t + 4 - i) = d then (some (.inr (.suffix i w)), (0, s)) else (none, (0, s)) := by
  have hl : Legal t (.suffix i w) := ⟨h.1.le, h.2⟩
  by_cases hd : read s (t + 4 - i) = d <;>
    simp [reply, back, recover, Option.filter_some, index, advance, hl, move, h.1, h.1.ne,
      moveReply, hd]

/-- At the rounded halt, inverse clipping accepts exactly the candidate sums that were allowed
at the end of assembly and give its rounded word. A successful move clears the shared word. -/
theorem reply_reverse_finish {S : Type} (t : ℕ) (read : S → ℕ → Dig) (s : S) (q w : ℕ) :
    reply t read (.pre .done (.sum w)) (q, s) =
      if w < sumCount (t + 5) ∧ (⟨2 ^ (t + 5), w⟩ : ScoreSuffix).finish = q
      then (some (.inr (.suffix (t + 5) w)), (0, s)) else (none, (q, s)) := by
  by_cases hw : w < sumCount (t + 5)
  · have hl : Legal t (.suffix (t + 5) w) := ⟨le_rfl, hw⟩
    by_cases he : (⟨2 ^ (t + 5), w⟩ : ScoreSuffix).finish = q <;>
      simp [reply, back, recover, Option.filter_some, index, advance, hl, move, suffixAt, hw,
        moveReply, he]
  · have hl : ¬ Legal t (.suffix (t + 5) w) := fun h => hw h.2
    simp [reply, back, recover, Option.filter_some, index, advance, hl, hw, moveReply]

private theorem moveReply_eq {S : Type} (s : ℕ × S) (o : Option (ℕ × Node)) :
    let r := moveReply s o
    (Tour.answerNode (some r.1)).map (r.2, ·) = o.map (fun (w, k) => ((w, s.2), k)) ∧
      (o = none → r.2 = s) := by
  rcases o with _ | ⟨w, k⟩ <;> simp [moveReply, Tour.answerNode]

/-- A score step's answer describes its successor. A failed step preserves the shared state. -/
theorem reply_step_spec {S : Type} (t : ℕ) (read : S → ℕ → Dig) (k : Node) (s : ℕ × S) :
    let r := reply t read (.step k) s
    (Tour.answerNode (some r.1)).map (r.2, ·) = (tour t read).step (s, k) ∧
      ((tour t read).step (s, k) = none → r.2 = s) := by
  have h := moveReply_eq s (advance t (read s.2) (s.1, k))
  exact ⟨h.1, fun he => h.2 (Option.map_eq_none_iff.mp he)⟩

/-- A score predecessor's answer describes that predecessor. A failed step preserves the
shared state. -/
theorem reply_pre_spec {S : Type} (t : ℕ) (read : S → ℕ → Dig) (k : Node)
    (c : Candidate) (s : ℕ × S) :
    let r := reply t read (.pre k c) s
    (Tour.answerNode (some r.1)).map (r.2, ·) = (tour t read).pre (s, k) c ∧
      ((tour t read).pre (s, k) c = none → r.2 = s) := by
  have h := moveReply_eq s (back t (read s.2) (s.1, k) c)
  exact ⟨h.1, fun he => h.2 (Option.map_eq_none_iff.mp he)⟩

/-- The edge interpreter realizes the assembly graph for the predecessor tour. -/
theorem oracle {S : Type} (t : ℕ) (read : S → ℕ → Dig) :
    (tour t read).Oracle (Legal t) (fun _ => True) (reply t read) where
  nop := by intro s _; rfl
  ask {_ _ _} _ _ _ := reply_pre_spec t read _ _ _
  askUp {_ _} _ _ := reply_step_spec t read _ _

private theorem exists_frame_bound {S : Type} (t K : ℕ) (read : S → ℕ → Dig) :
    ∃ W, ∀ f, (tour t read).toControl.Legal (Legal t) K f → (encFrame f).length ≤ W := by
  let B := 20 * (t + 6) + Nat.card Dig
  let I := t + 11 + Nat.card Dig
  refine ⟨22 + 4 * (encNat (K + 1)).length + 2 * B + I, fun f hf =>
    hf.length_encFrame_le encNode encCandidate B I ?_ ?_⟩
  · have hl := hf.node
    cases he : f.node with
    | suffix i w =>
      rw [he] at hl
      have hi := hl.1
      have hs := length_encNode_suffix hl.2
      dsimp only [B]
      omega
    | pending i w d =>
      rw [he] at hl
      have hi := hl.1
      have hs := length_encNode_pending hl.2 d
      dsimp only [B]
      omega
    | done =>
      simp only [encNode_apply, encNode_toSum, encSum_inr, encUnit,
        Encoding.encSubsingleton_apply, List.length_cons, List.length_nil]
      dsimp only [B]
      omega
  · intro c hc
    change c ∈ candidates (sumCount (t + 5)) f.node at hc
    cases he : f.node with
    | suffix i w =>
      rw [he] at hc
      have hs := length_encCandidate_suffix hc
      dsimp only [I]
      omega
    | pending i w d =>
      rw [he] at hc
      obtain rfl : c = .read := List.mem_singleton.mp hc
      rw [length_encCandidate_read]
      dsimp only [I]
      omega
    | done =>
      rw [he] at hc
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hc
      have hs := length_encNat_sum (List.mem_range.mp hw)
      simp only [encCandidate_apply, encCandidate_toSum, encSum_inr, List.length_cons]
      dsimp only [I]
      omega

private theorem marks_count {S : Type} (t : ℕ) (read : S → ℕ → Dig) (q : ℕ) (s : S) :
    ((tour t read).marks true (2 * (t + 5) + 2) ((q, s), .done)).length =
      if scoreWord (read s) t = q then 1 else 0 := by
  let L := (tour t read).marks true (2 * (t + 5) + 2) ((q, s), .done)
  let u := ((0, s), Node.suffix 0 0)
  have hmem x : x ∈ L ↔ x = u ∧ scoreWord (read s) t = q :=
    mem_marks_done t read q s true x
  by_cases h : scoreWord (read s) t = q
  · have hn : L.Nodup := (sound t read).nodup_marks (y := ((q, s), .done))
      trivial trivial (below t read _ trivial)
    have he : (L : Multiset _) = {u} :=
      (Multiset.Nodup.ext (Multiset.coe_nodup.2 hn) (by simp)).mpr fun x => by
        simpa [h] using hmem x
    rw [ite_eq_left h]
    simpa [L] using congrArg Multiset.card he
  · have he : L = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx => h ((hmem x).mp hx).2
    rw [ite_eq_right h]
    exact congrArg List.length he

/-- The native score-assembly tally returns a single mark when the cursor has the requested
rounded word, and zero otherwise. The cap applies to both cases and the word and cursor are
restored after the tally. The reader supplies the scores at the cursor. -/
theorem rawProc_runsTo_tally {S : Type} (t K : ℕ) (read : S → ℕ → Dig) (q : ℕ) (s : S) :
    let p := ControlParams.ofPlace t K
    rawProc.RunsTo p (reply t read) (rawProc.start p, none) (q, s)
      (some (.inl (min K (if scoreWord (read s) t = q then 1 else 0))), (q, s)) := by
  let p := ControlParams.ofPlace t K
  let graph (x : ControlParams) :=
    { tour x.place read with toControl := control x.place x.finishCount }
  obtain ⟨W, hW⟩ := exists_frame_bound t K read
  have hframe (f) (hf : (graph p).toControl.Legal (Legal p.place) p.bound f) :=
    hW f hf
  have hr := Tour.Oracle.runsTo_tally (tour := graph) (P := fun p => Legal p.place)
    (K := ControlParams.bound) (p := p) (start := start) (hstart := start_inSpace)
    (hview := view_inSpace) (z := ((q, s), .done)) (oracle t read) hframe (sound t read)
    trivial trivial (below t read _ trivial) (done_step t read q s) none
  change rawProc.RunsTo p (reply t read) (rawProc.start p, none) (q, s)
    (some (.inl (min K ((tour t read).marks true (2 * (t + 5) + 2) ((q, s), .done)).length)),
      (q, s)) at hr
  rwa [marks_count] at hr

end Cslib.StreamArithmetic.ScoreWordTour
