/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.StreamArithmetic.ScoreWordTour

/-!
# Score assembly followed by terminal motion

Each marked start of a terminal program is preceded by a score assembly at its source.
The transition into the terminal program preserves the rounded word in the shared register.
Reversing that transition enters the score assembly at its rounded halt, so reverse clipping
can consume the word before any digit query. The terminal program can have several marked
starts at a target, including starts at distinct sources with the same score.

This is the graph composition for the incoming rank in Lemma 11.7 of
[OpenAI, *Exact Derandomization of Logarithmic Space*][OpenAI2026LogSpace].
-/

public section

namespace Cslib.StreamArithmetic.ScoreTerminalTour

open Turing.MultiTapeTM

/-- A score is assembled for a marked start of the motion graph, then the motion runs. -/
inductive Node (κ : Type) where
  /-- Score assembly for the given motion start. -/
  | score (origin : κ) (node : ScoreWordTour.Node)
  /-- A node of the terminal motion. -/
  | motion (node : κ)

/-- A predecessor in either graph, or the boundary between the two graphs. -/
inductive Candidate (ι : Type) where
  /-- Invert a score-assembly step. -/
  | score (index : ScoreWordTour.Candidate)
  /-- Invert the handoff from score assembly to motion. -/
  | attach
  /-- Invert a terminal-motion step. -/
  | motion (index : ι)

/-- Requests for the composed predecessor search. -/
inductive Request (κ ι : Type) where
  /-- Leave the shared registers alone. -/
  | nop
  /-- Advance the score or terminal-motion node. -/
  | step (node : Node κ)
  /-- Check the indicated predecessor. -/
  | pre (node : Node κ) (index : Candidate ι)

/-- A rejected move, a count, or the next node. -/
abbrev Answer (κ : Type) := Option (ℕ ⊕ Node κ)

variable {S κ ι φ β : Type} (m : Tour S κ ι φ β) (t : ℕ) (read : κ → S → ℕ → Dig)

/-- Assembly runs at a marked legal motion start. Motion otherwise keeps its own legality. -/
def Legal (P : κ → Prop) : Node κ → Prop
  | .score a k => P a ∧ m.mark a = true ∧ ScoreWordTour.Legal t k
  | .motion k => P k

private def cands : Node κ → List (Candidate ι)
  | .score a k => ((ScoreWordTour.tour t (read a)).cands k).map .score
  | .motion k => if m.mark k then [.attach] else (m.cands k).map .motion

private def index : Node κ → Candidate ι
  | .score _ .done => .attach
  | .score a k => .score ((ScoreWordTour.tour t (read a)).idx k)
  | .motion k => .motion (m.idx k)

private def step : (ℕ × S) × Node κ → Option ((ℕ × S) × Node κ)
  | (s, .score a .done) => some (s, .motion a)
  | (s, .score a k) => ((ScoreWordTour.tour t (read a)).step (s, k)).map
      fun (z, l) => (z, .score a l)
  | ((word, s), .motion k) => (m.step (s, k)).map fun (z, l) => ((word, z), .motion l)

private def pre : (ℕ × S) × Node κ → Candidate ι → Option ((ℕ × S) × Node κ)
  | (s, .score a k), .score i => ((ScoreWordTour.tour t (read a)).pre (s, k) i).map
      fun (z, l) => (z, .score a l)
  | (s, .motion k), .attach => if m.mark k then some (s, .score k .done) else none
  | ((word, s), .motion k), .motion i =>
    if m.mark k then none else (m.pre (s, k) i).map fun (z, l) => ((word, z), .motion l)
  | _, _ => none

private def returned (r : Option (Answer κ)) : Option (Node κ) :=
  r.join.bind fun x => x.elim (fun _ => none) some

/-- Prepend an assembly to each marked motion start, keeping the rounded word while the motion
runs. Only the empty assembly nodes are counted as starts of the composed tour. -/
def tour : Tour (ℕ × S) (Node κ) (Candidate ι) (Request κ ι) (Answer κ) where
  cands := cands m t read
  idx := index m t read
  mark
    | .score a k => (ScoreWordTour.tour t (read a)).mark k
    | .motion _ => false
  final
    | .score _ _ => false
    | .motion k => m.final k
  out := id
  nop := .nop
  ask := .pre
  got _ _ := returned
  askUp := .step
  gotUp _ := returned
  step := step m t read
  pre := pre m t read

private theorem score_src_ne_done {a : κ} {s z : ℕ × S} {k l : ScoreWordTour.Node}
    (h : (ScoreWordTour.tour t (read a)).step (s, k) = some (z, l)) : k ≠ .done := by
  rintro rfl
  rcases s with ⟨q, x⟩
  rw [ScoreWordTour.done_step] at h
  cases h

private theorem score_step {a : κ} {s z : ℕ × S} {k l : ScoreWordTour.Node}
    (h : (ScoreWordTour.tour t (read a)).step (s, k) = some (z, l)) :
    (tour m t read).step (s, .score a k) = some (z, .score a l) := by
  have hn := score_src_ne_done t read h
  cases k <;> simp_all [tour, step]

private theorem marked_false_of_motion_step {P : κ → Prop} {Q : S → Prop}
    (hm : m.Sound P Q) {x y : S × κ} (hx : P x.2) (hq : Q x.1)
    (h : m.step x = some y) : m.mark y.2 = false := by
  cases he : m.mark y.2
  · rfl
  · have hc := (hm.pre_eq hx hq h).1
    rw [hm.mark_cands he] at hc
    cases hc

private theorem pre_spec {P : κ → Prop} {Q : S → Prop} (ht : m.Sound P Q)
    {v u : (ℕ × S) × Node κ} {c : Candidate ι}
    (hv : Legal m t P v.2) (hq : Q v.1.2) (hc : c ∈ cands m t read v.2)
    (he : pre m t read v c = some u) :
    (Legal m t P u.2 ∧ Q u.1.2) ∧ step m t read u = some v ∧ index m t read u.2 = c := by
  rcases v with ⟨⟨word, y⟩, a⟩
  cases a with
  | score a k =>
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
    obtain ⟨⟨z, l⟩, hp, rfl⟩ := Option.map_eq_some_iff.mp he
    have hs := ScoreWordTour.sound t (read a)
    obtain ⟨hl, _⟩ := hs.pre_legal hv.2.2 trivial hi hp
    obtain ⟨hf, hi⟩ := hs.step_eq hv.2.2 trivial hi hp
    have hn := score_src_ne_done t read hf
    have hq' := ScoreWordTour.step_cursor_eq hf
    refine ⟨⟨⟨hv.1, hv.2.1, hl⟩, hq' ▸ hq⟩, score_step m t read hf, ?_⟩
    cases l <;> simp_all [index]
  | motion a =>
    change P a at hv
    by_cases hmark : m.mark a = true
    · have hca : c = .attach := by simpa [cands, hmark] using hc
      subst c
      have hu : ((word, y), Node.score a .done) = u := by simpa [pre, hmark] using he
      subst u
      exact ⟨⟨⟨hv, hmark, trivial⟩, hq⟩, rfl, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (by simpa [cands, hmark] using hc)
      have hep : (m.pre (y, a) i).map (fun (z, l) => ((word, z), Node.motion l)) =
          some u := by simpa [pre, hmark] using he
      obtain ⟨⟨z, l⟩, hp, rfl⟩ := Option.map_eq_some_iff.mp hep
      obtain ⟨hs, hidx⟩ := ht.step_eq hv hq hi hp
      exact ⟨ht.pre_legal hv hq hi hp, by simp [step, hs], congrArg Candidate.motion hidx⟩

private theorem step_spec {P : κ → Prop} {Q : S → Prop} (ht : m.Sound P Q)
    {u v : (ℕ × S) × Node κ} (hu : Legal m t P u.2) (hq : Q u.1.2)
    (he : step m t read u = some v) :
    (Legal m t P v.2 ∧ Q v.1.2) ∧
      index m t read u.2 ∈ cands m t read v.2 ∧ pre m t read v (index m t read u.2) = some u := by
  rcases u with ⟨⟨word, x⟩, a⟩
  cases a with
  | score a k =>
    by_cases hk : k = .done
    · subst k
      obtain rfl := Option.some.inj he
      exact ⟨⟨hu.1, hq⟩, by simp [index, cands, pre, hu.2.1]⟩
    · have hh : ((ScoreWordTour.tour t (read a)).step ((word, x), k)).map
          (fun (z, l) => (z, Node.score a l)) = some v := by
        cases k <;> simp_all [step]
      obtain ⟨⟨z, l⟩, hs, rfl⟩ := Option.map_eq_some_iff.mp hh
      have hsound := ScoreWordTour.sound t (read a)
      obtain ⟨hi, hp⟩ := hsound.pre_eq hu.2.2 trivial hs
      have hl := (hsound.step_legal hu.2.2 trivial hs).1
      have hz := ScoreWordTour.step_cursor_eq hs
      have hj : index m t read (.score a k) = .score ((ScoreWordTour.tour t (read a)).idx k) := by
        cases k <;> simp_all [index]
      refine ⟨⟨⟨hu.1, hu.2.1, hl⟩, hz ▸ hq⟩, ?_, by simp [hj, pre, hp]⟩
      rw [hj]
      exact List.mem_map.mpr ⟨_, hi, rfl⟩
  | motion a =>
    change P a at hu
    obtain ⟨⟨z, l⟩, hs, rfl⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨hi, hp⟩ := ht.pre_eq hu hq hs
    have hn := marked_false_of_motion_step m ht hu hq hs
    refine ⟨ht.step_legal hu hq hs, ?_, by simp [index, pre, hn, hp]⟩
    simp only [index, cands, hn, Bool.false_eq_true, ↓reduceIte]
    exact List.mem_map.mpr ⟨m.idx a, hi, rfl⟩

/-- A sound terminal motion gives a sound score tour. Assembly steps preserve the motion cursor,
motion steps preserve the rounded word, and the handoff has a unique inverse at a motion start. -/
theorem sound {P : κ → Prop} {Q : S → Prop} (ht : m.Sound P Q) :
    (tour m t read).Sound (Legal m t P) (fun z => Q z.2) where
  step_eq hv hq hc he := (pre_spec m t read ht hv hq hc he).2
  pre_eq hu hq he := (step_spec m t read ht hu hq he).2
  pre_legal hv hq hc he := (pre_spec m t read ht hv hq hc he).1
  step_legal hu hq he := (step_spec m t read ht hu hq he).1
  nodup := by
    intro k
    cases k with
    | score a k =>
      exact ((ScoreWordTour.sound t (read a)).nodup k).map
        (fun _ _ h => Candidate.score.inj h)
    | motion k =>
      change (cands m t read (.motion k)).Nodup
      rw [cands]
      split
      · exact List.nodup_singleton _
      · exact (ht.nodup k).map (fun _ _ h => Candidate.motion.inj h)
  mark_cands := by
    intro k h
    cases k with
    | score a k =>
      change (((ScoreWordTour.tour t (read a)).cands k).map Candidate.score) = []
      rw [(ScoreWordTour.sound t (read a)).mark_cands h]
      rfl
    | motion _ => cases h

private theorem below_score {a : κ} {u : (ℕ × S) × ScoreWordTour.Node} {h : ℕ}
    (hu : (ScoreWordTour.tour t (read a)).Below h u) :
    (tour m t read).Below h (u.1, .score a u.2) := by
  induction h generalizing u with
  | zero => exact hu.elim
  | succ h ih =>
    rcases hu with hm | hp
    · exact Or.inl hm
    · refine Or.inr fun c hc v hv => ?_
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
      rcases u with ⟨z, k⟩
      change ((ScoreWordTour.tour t (read a)).pre (z, k) i).map
        (fun (s, l) => (s, Node.score a l)) = some v at hv
      obtain ⟨⟨s, l⟩, hs, rfl⟩ := Option.map_eq_some_iff.mp hv
      exact ih (hp i hi (s, l) hs)

/-- Adding score assembly increases the predecessor height by at most the number of assembly
phases. The bound also covers artificial motion nodes and isolated stops. -/
theorem below_motion {h q : ℕ} {u : S × κ} (hu : m.Below h u) :
    (tour m t read).Below (h + (2 * (t + 5) + 2)) ((q, u.1), .motion u.2) := by
  induction h generalizing u with
  | zero => exact hu.elim
  | succ h ih =>
    rcases u with ⟨s, k⟩
    rw [Nat.succ_add]
    refine Or.inr fun c hc v hv => ?_
    by_cases hm : m.mark k = true
    · have hca : c = .attach := by simpa [tour, cands, hm] using hc
      subst c
      have hv' : ((q, s), Node.score k .done) = v := by
        simpa [tour, pre, hm] using hv
      subst v
      exact Tour.Below.mono (tour m t read) (below_score m t read
        (ScoreWordTour.below t (read k) ((q, s), .done) trivial)) (by omega)
    · have hc' : c ∈ (m.cands k).map Candidate.motion := by simpa [tour, cands, hm] using hc
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc'
      have hep : (m.pre (s, k) i).map (fun (z, l) => ((q, z), Node.motion l)) =
          some v := by simpa [tour, pre, hm] using hv
      obtain ⟨⟨z, l⟩, hp, rfl⟩ := Option.map_eq_some_iff.mp hep
      exact ih ((hu.resolve_left hm) i hi (z, l) hp)

private theorem reach_score {a : κ} {u v : (ℕ × S) × ScoreWordTour.Node}
    (h : (ScoreWordTour.tour t (read a)).Reach u v) :
    (tour m t read).Reach (u.1, .score a u.2) (v.1, .score a v.2) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (score_step m t read hs)

private theorem reach_motion {q : ℕ} {u v : S × κ} (h : m.Reach u v) :
    (tour m t read).Reach ((q, u.1), .motion u.2) ((q, v.1), .motion v.2) := by
  induction h with
  | refl => exact .refl
  | @tail u v _ hs ih =>
    rcases u with ⟨x, i⟩
    rcases v with ⟨y, j⟩
    exact ih.tail (by simp [tour, step, hs])

/-- The canonical score start follows the terminal program and reaches its endpoint with the
rounded score in the shared word register. -/
theorem reach_score_motion {x y : S} {a k : κ} (hm : m.Reach (x, a) (y, k)) :
    (tour m t read).Reach ((0, x), .score a (.suffix 0 0))
      ((scoreWord (read a x) t, y), .motion k) := by
  have h := reach_score m t read (ScoreWordTour.reach_scoreWord t (read a) x)
  exact (h.tail (show (tour m t read).step
    ((scoreWord (read a x) t, x), .score a .done) =
      some ((scoreWord (read a x) t, x), .motion a) from rfl)).trans (reach_motion m t read hm)

private def ReachFromScore (a : κ) (u : (ℕ × S) × ScoreWordTour.Node) :
    (ℕ × S) × Node κ → Prop
  | (s, .score b k) => b = a ∧ (ScoreWordTour.tour t (read a)).Reach u (s, k)
  | ((q, y), .motion k) => ∃ x,
    (ScoreWordTour.tour t (read a)).Reach u ((q, x), .done) ∧ m.Reach (x, a) (y, k)

private theorem reach_from_score {a : κ} {u : (ℕ × S) × ScoreWordTour.Node}
    {v : (ℕ × S) × Node κ} (hr : (tour m t read).Reach (u.1, .score a u.2) v) :
    ReachFromScore m t read a u v := by
  induction hr with
  | refl => exact ⟨rfl, .refl⟩
  | @tail w v _ hs ih =>
    rcases w with ⟨⟨q, y⟩, k⟩
    cases k with
    | motion k =>
      obtain ⟨x, hscore, hr⟩ := ih
      obtain ⟨⟨z, l⟩, hstep, rfl⟩ := Option.map_eq_some_iff.mp hs
      exact ⟨x, hscore, hr.tail hstep⟩
    | score b k =>
      obtain ⟨hb, hp⟩ := ih
      subst b
      by_cases hk : k = .done
      · subst k
        obtain rfl := Option.some.inj hs
        exact ⟨y, hp, .refl⟩
      · have hs' : ((ScoreWordTour.tour t (read a)).step ((q, y), k)).map
            (fun (z, l) => (z, Node.score a l)) = some v := by
          cases k <;> simp_all [tour, step]
        obtain ⟨⟨z, l⟩, hstep, rfl⟩ := Option.map_eq_some_iff.mp hs'
        exact ⟨rfl, hp.tail hstep⟩

/-- At a motion node, the marks are exactly the legal motion starts that reach that node and
whose prescribed source stream rounds to the shared word. Both orientations have these marks. -/
theorem mem_marks_motion {P : κ → Prop} {Q : S → Prop} (ht : m.Sound P Q)
    {h q : ℕ} {y : S} {k : κ} (hk : P k) (hy : Q y) (hb : m.Below h (y, k))
    (forward : Bool) (u : (ℕ × S) × Node κ) :
    u ∈ (tour m t read).marks forward (h + (2 * (t + 5) + 2)) ((q, y), .motion k) ↔
      ∃ (x : S) (a : κ), u = ((0, x), .score a (.suffix 0 0)) ∧
        P a ∧ Q x ∧ m.mark a = true ∧ scoreWord (read a x) t = q ∧ m.Reach (x, a) (y, k) := by
  have hs := sound m t read ht
  constructor
  · intro hm
    obtain ⟨hmark, hlegal, hq, hr⟩ := hs.mem_marks (x := u) (y := ((q, y), .motion k)) hk hy hm
    rcases u with ⟨z, l⟩
    cases l with
    | motion a => cases hmark
    | score a l =>
      obtain ⟨x, hscore, hmove⟩ := reach_from_score m t read (u := (z, l)) hr
      obtain ⟨he, hword⟩ := ScoreWordTour.start_of_marked_reach_done
        (t := t) (read := read a) (u := (z, l)) hmark hlegal.2.2 hscore
      cases he
      exact ⟨x, a, rfl, hlegal.1, hq, hlegal.2.1, hword, hmove⟩
  · rintro ⟨x, a, rfl, hpa, hqx, hma, hword, hmove⟩
    have hm := ScoreWordTour.mark_empty t (read a)
    refine hs.mem_marks_of_reach ⟨hpa, hma, hm.2⟩ hqx hm.1 ?_
      (below_motion m t read (q := q) hb)
    rw [← hword]
    exact reach_score_motion m t read hmove

open Classical in
/-- A finite set of source ports reaching a motion target gives its exact rounded bucket
cardinality. Different source ports with equal rounded words each contribute one mark. -/
theorem marks_motion_length {P : κ → Prop} {Q : S → Prop} (ht : m.Sound P Q)
    {h q : ℕ} {y : S} {k : κ} (hk : P k) (hy : Q y) (hb : m.Below h (y, k))
    (ports : Finset (S × κ))
    (hports : ∀ x a, (x, a) ∈ ports ↔ P a ∧ Q x ∧ m.mark a = true ∧ m.Reach (x, a) (y, k))
    (forward : Bool) :
    ((tour m t read).marks forward (h + (2 * (t + 5) + 2)) ((q, y), .motion k)).length =
      (ports.filter fun (x, a) => scoreWord (read a x) t = q).card := by
  let L := (tour m t read).marks forward (h + (2 * (t + 5) + 2)) ((q, y), .motion k)
  let toMark : S × κ ↪ (ℕ × S) × Node κ := ⟨fun (x, a) => ((0, x), .score a (.suffix 0 0)), by
    rintro ⟨x, a⟩ ⟨x', a'⟩ he
    have hx := congrArg (fun z : (ℕ × S) × Node κ => z.1.2) he
    have ha := (Node.score.inj (congrArg Prod.snd he)).1
    exact Prod.ext hx ha⟩
  have hn : L.Nodup := (sound m t read ht).nodup_marks (y := ((q, y), .motion k))
    hk hy (below_motion m t read hb)
  have he : L.toFinset = (ports.filter fun (x, a) => scoreWord (read a x) t = q).map toMark := by
    ext z
    rw [List.mem_toFinset, Finset.mem_map, mem_marks_motion m t read ht hk hy hb forward]
    constructor
    · rintro ⟨x, a, rfl, hpa, hqx, hma, hword, hreach⟩
      exact ⟨(x, a), Finset.mem_filter.mpr ⟨(hports x a).mpr ⟨hpa, hqx, hma, hreach⟩, hword⟩,
        rfl⟩
    · rintro ⟨⟨x, a⟩, ha, rfl⟩
      obtain ⟨hm, hword⟩ := Finset.mem_filter.mp ha
      obtain ⟨hpa, hqx, hma, hreach⟩ := (hports x a).mp hm
      exact ⟨x, a, rfl, hpa, hqx, hma, hword, hreach⟩
  change L.length = _
  rw [← List.toFinset_card_of_nodup hn, he, Finset.card_map]

end Cslib.StreamArithmetic.ScoreTerminalTour
