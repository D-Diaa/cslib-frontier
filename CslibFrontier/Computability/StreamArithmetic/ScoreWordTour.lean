/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.StreamArithmetic.ScoreWordProc
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.PredecessorTour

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

private def candidates (t : ℕ) : Node → List Candidate
  | .suffix 0 _ => []
  | .suffix (_ + 1) _ => (List.range 13).map digitAt
  | .pending .. => [.read]
  | .done => (List.range (sumCount (t + 5))).map .sum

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
    Legal t v.2 ∧ index t u.2 ∈ candidates t v.2 ∧ recover t v (index t u.2) = some u ∧
      phase t u.2 < phase t v.2 := by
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
    Legal t v.2 ∧ index t u.2 ∈ candidates t v.2 ∧ recover t v (index t u.2) = some u ∧
      phase t u.2 < phase t v.2 := by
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

private def returned (r : Option Answer) : Option Node :=
  r.join.bind fun x => x.elim (fun _ => none) some

/-- The score assembly graph at precision `t`. A shared word is live only at the terminal;
the other shared register is the cursor at which to read the digits. -/
noncomputable def tour {S : Type} (t : ℕ) (read : S → ℕ → Dig) :
    Tour (ℕ × S) Node Candidate Request (Option (ℕ ⊕ Node)) where
  cands := candidates t
  idx := index t
  mark := marked
  final := terminal
  out := id
  nop := .nop
  ask := .pre
  got _ _ := returned
  askUp := .step
  gotUp _ := returned
  step := fun ((word, cursor), k) =>
    (advance t (read cursor) (word, k)).map fun (w, k') => ((w, cursor), k')
  pre := fun ((word, cursor), k) c =>
    (back t (read cursor) (word, k) c).map fun (w, k') => ((w, cursor), k')

private def firstAt (n : ℕ) (f : ℕ → Candidate) (forward : Bool) : Tour.Sub Candidate :=
  Tour.atOrExit n f (if forward then 0 else n - 1)

private def nextAt (n : ℕ) (f : ℕ → Candidate) (forward : Bool) (i : ℕ) : Tour.Sub Candidate :=
  if i < n then
    if forward then Tour.atOrExit n f (i + 1)
    else if 0 < i then .ask (f (i - 1)) else .exit
  else .exit

/-- Select the first candidate in either orientation using only its index. -/
def firstCandidate (t : ℕ) (forward : Bool) : Node → Tour.Sub Candidate
  | .suffix 0 _ => .exit
  | .suffix (_ + 1) _ => firstAt 13 digitAt forward
  | .pending .. => .ask .read
  | .done => firstAt (sumCount (t + 5)) Candidate.sum forward

/-- Advance one numbered candidate without materializing the list of shifted sums. -/
def nextCandidate (t : ℕ) (forward : Bool) : Node → Candidate → Tour.Sub Candidate
  | .suffix (_ + 1) _, .digit d => nextAt 13 digitAt forward (digNat d)
  | .done, .sum w => nextAt (sumCount (t + 5)) Candidate.sum forward w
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

private theorem firstCandidate_eq {S : Type} (t : ℕ) (read : S → ℕ → Dig)
    (forward : Bool) (k : Node) :
    firstCandidate t forward k = Tour.go ((tour t read).order forward k) := by
  cases k with
  | suffix i w =>
    cases i with
    | zero => cases forward <;> rfl
    | succ i => exact firstAt_eq 13 digitAt forward
  | pending => cases forward <;> rfl
  | done => exact firstAt_eq (sumCount (t + 5)) Candidate.sum forward

private theorem nextCandidate_eq {S : Type} (t : ℕ) (read : S → ℕ → Dig)
    (b : Bool) (k : Node) (c : Candidate) :
    nextCandidate t b k c = Tour.go (Tour.after c ((tour t read).order b k)) := by
  have not_mem (h : c ∉ candidates t k) : Tour.go (Tour.after c ((tour t read).order b k)) =
      .exit := by
    rw [Tour.after_of_not_mem]
    · rfl
    · cases b <;> simpa [tour, Tour.Control.order] using h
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
      by_cases hw : w < sumCount (t + 5)
      · exact nextAt_eq _ _ (fun _ _ _ _ => Candidate.sum.inj) b hw
      · have he := not_mem (by simpa [candidates] using hw)
        rw [he]
        simp [nextCandidate, nextAt, hw]

/-- The bounded candidate enumeration realizes the original list-based tour step. -/
theorem actIndexed_eq {S : Type} (t : ℕ) (read : S → ℕ → Dig) (K : ℕ)
    (f : Tour.Frame Node Candidate) (o : Option Answer) :
    (tour t read).actWithCandidates (firstCandidate t) (nextCandidate t) K f o =
      (tour t read).act K f o := by
  unfold Tour.Control.act
  congr 1
  · funext b k
    exact firstCandidate_eq t read b k
  · funext b k c
    exact nextCandidate_eq t read b k c

private theorem map_eq_some_iff {S : Type} {cursor cursor' : S} {k : Node} {w : ℕ}
    {o : Option (ℕ × Node)} :
    o.map (fun (n, v) => ((n, cursor), v)) = some ((w, cursor'), k) ↔
      o = some (w, k) ∧ cursor = cursor' := by
  rcases o with _ | ⟨n, v⟩
  · simp
  · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
    tauto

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
    | suffix i w => cases i <;> simp_all [tour, marked, candidates]
    | pending | done => simp [tour, marked] at h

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

private theorem done_step {S : Type} (t : ℕ) (read : S → ℕ → Dig) (q : ℕ) (s : S) :
    (tour t read).step ((q, s), .done) = none := by
  cases q <;> simp [tour, advance, Legal, move]

private theorem start_of_marked_reach_done {S : Type} {t : ℕ} {read : S → ℕ → Dig}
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
      | succ i => simp [tour, marked] at hm
    | pending | done => simp [tour, marked] at hm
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
    exact hs.mem_marks_of_reach (by simp [Legal, sumCount]) trivial (by simp [tour, marked])
      (reach_scoreWord t read s) (below t read _ trivial)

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

private def offsetAtInput (t : ℕ) : ℕ × Node → Option ℕ
  | (0, .suffix i w) => if i < t + 5 ∧ w < sumCount i then some i else none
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
          rw [h i (by simp [offsetAtInput, hi, hl.2])]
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
      simp only [offsetAtInput] at h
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

private theorem length_encCandidate_suffix {t i w : ℕ} {c : Candidate}
    (hc : c ∈ candidates t (.suffix i w)) : (encCandidate c).length ≤ 2 + Nat.card Dig := by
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

/-- At a digit boundary the saved tour frame and encoded request are both charged to the
relative offset. This includes the reversed read, whose only candidate token is a tag. -/
theorem digitOffset_saves {S : Type} {t K word i : ℕ} {read : S → ℕ → Dig}
    {f : Tour.Frame Node Candidate} {q : Request}
    (hs : (tour t read).toControl.Saves (Legal t) K f q)
    (hd : digitOffset t q word = some i) :
    word = 0 ∧ (Tour.encFrame encNode encCandidate f).length + (encRequest q).length + 1 ≤
      120 * (i + 1) + 5 * Nat.card Dig + 4 * (encNat (K + 1)).length := by
  have ⟨hzero, hreq⟩ := digitOffset_request_length hd
  obtain ⟨_, _, w, hw, hform⟩ := digitOffset_spec hd
  have hshape : f.node = .suffix i w ∨ ∃ d, f.node = .pending i w d := by
    rcases hs.2 with he | ⟨c, _, he⟩ | ⟨_, he⟩
    · change q = .nop at he
      simp [he, digitOffset] at hd
    · change q = .pre f.node c at he
      rcases hform with hstep | ⟨d, hpre⟩
      · cases he.symm.trans hstep
      · exact Or.inr ⟨d, (Request.pre.inj (he.symm.trans hpre)).1⟩
    · change q = .step f.node at he
      rcases hform with hstep | ⟨d, hpre⟩
      · exact Or.inl (Request.step.inj (he.symm.trans hstep))
      · cases he.symm.trans hpre
  have hnode : (encNode f.node).length ≤ 20 * (i + 1) + Nat.card Dig := by
    rcases hshape with he | ⟨d, he⟩
    · rw [he]
      exact length_encNode_suffix hw
    · rw [he]
      exact length_encNode_pending hw d
  have hcand (c) (hc : c ∈ (tour t read).cands f.node) :
      (encCandidate c).length ≤ 2 + Nat.card Dig := by
    change c ∈ candidates t f.node at hc
    rcases hshape with he | ⟨d, he⟩
    · rw [he] at hc
      exact length_encCandidate_suffix hc
    · rw [he] at hc
      obtain rfl : c = .read := List.mem_singleton.mp hc
      rw [length_encCandidate_read]
      omega
  have hframe := hs.1.length_encFrame_le encNode encCandidate _ _ hnode hcand
  exact ⟨hzero, by omega⟩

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
    (returned (some r.1)).map (r.2, ·) = o.map (fun (w, k) => ((w, s.2), k)) ∧
      (o = none → r.2 = s) := by
  rcases o with _ | ⟨w, k⟩ <;> simp [moveReply, returned]

/-- The edge interpreter realizes the assembly graph for the predecessor tour. -/
theorem oracle {S : Type} (t : ℕ) (read : S → ℕ → Dig) :
    (tour t read).Oracle (Legal t) (fun _ => True) (reply t read) where
  nop := by intro s _; rfl
  ask := by
    intro k c s _ _ _
    have h := moveReply_eq s (back t (read s.2) (s.1, k) c)
    exact ⟨h.1, fun he => h.2 (Option.map_eq_none_iff.mp he)⟩
  askUp := by
    intro k s _ _
    have h := moveReply_eq s (advance t (read s.2) (s.1, k))
    exact ⟨h.1, fun he => h.2 (Option.map_eq_none_iff.mp he)⟩

end Cslib.StreamArithmetic.ScoreWordTour
