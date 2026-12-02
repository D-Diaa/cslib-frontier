/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.StreamArithmetic.ScoreWordTour
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases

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
  deriving DecidableEq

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
  got _ _ := Tour.answerNode
  askUp := .step
  gotUp _ := Tour.answerNode
  step := step m t read
  pre := pre m t read

/-- The operation performed for a request of the composed tour. -/
inductive Leaf (κ ι : Type) where
  /-- Return immediately, leaving the shared state alone. -/
  | immediate (next : Option (Node κ))
  /-- Interpret a score operation at this motion start. -/
  | score (origin : κ) (query : ScoreWordTour.Request)
  /-- Advance the terminal motion. -/
  | motionStep (node : κ)
  /-- Check the indicated predecessor of the terminal motion. -/
  | motionPre (node : κ) (index : ι)

/-- Scores use the source's reader. Motion and handoff requests have their own branches. -/
def route (mark : κ → Bool) : Request κ ι → Leaf κ ι
  | .step (.score a .done) => .immediate (some (.motion a))
  | .step (.score a k) => .score a (.step k)
  | .step (.motion k) => .motionStep k
  | .pre (.score a k) (.score i) => .score a (.pre k i)
  | .pre (.motion k) .attach => .immediate (if mark k then some (.score k .done) else none)
  | .pre (.motion k) (.motion i) => if mark k then .immediate none else .motionPre k i
  | _ => .immediate none

noncomputable section

/-- A score or motion tag, followed by the motion label and any assembly node. -/
enc_inductive encNode (κ : Type) (encK : κ ↪ List Bool) : Node κ where
  | score : encK, ScoreWordTour.encNode
  | motion : encK

/-- The edge tag followed by the candidate of its originating graph, if any. -/
enc_inductive encCandidate (ι : Type) (encI : ι ↪ List Bool) : Candidate ι where
  | score : ScoreWordTour.encCandidate
  | attach
  | motion : encI

/-- A no-op tag or the encoded node, with a candidate for a predecessor request. -/
enc_inductive encRequest (κ : Type) (ι : Type) (encK : κ ↪ List Bool) (encI : ι ↪ List Bool) :
    Request κ ι where
  | nop
  | step : (encNode κ encK)
  | pre : (encNode κ encK), (encCandidate ι encI)

/-- A routing tag followed by the immediate answer or the parameters of the leaf call. -/
enc_inductive encLeaf (κ : Type) (ι : Type) (encK : κ ↪ List Bool) (encI : ι ↪ List Bool) :
    Leaf κ ι where
  | immediate : (encOption (encNode κ encK))
  | score : encK, ScoreWordTour.encRequest
  | motionStep : encK
  | motionPre : encK, encI

end

section RoutingSpace

open Turing.MultiTapeTM.ComputableInSpace

variable {encK : κ ↪ List Bool} {encI : ι ↪ List Bool}

private noncomputable abbrev encScorePayload (encK : κ ↪ List Bool) :=
  encPair encK ScoreWordTour.encNode

private noncomputable abbrev encPre (encK : κ ↪ List Bool) (encI : ι ↪ List Bool) :=
  encPair (encNode κ encK) (encCandidate ι encI)

private theorem budget_option_pair {X A B : Type} {encX : X ↪ List Bool}
    {encA : A ↪ List Bool} {encB : B ↪ List Bool} {S : X → ℕ}
    {a : X → Option A} {b : X → Option B}
    (ha : ComputableInSpace a encX (encOption encA) S)
    (hb : ComputableInSpace b encX (encOption encB) S) :
    ComputableInSpace (fun x => do
      let v ← a x
      let w ← b x
      pure (v, w)) encX (encOption (encPair encA encB)) S := by
  let eb := encOption encB
  let out := encOption (encPair encA encB)
  have hs := budget_optionSome (budget_prod (fst encA encB) (snd encA encB))
  have hm := optionElimSnd (budget_const (encB := out) none) hs
  have hn := budget_comp_linear hm (budget_prod (snd eb encA) (fst eb encA))
  refine (budget_comp_linear (optionElimSnd (budget_const (encB := out) none) hn)
    (budget_prod hb ha)).of_enc_eq ?_
  intro x
  cases a x <;> cases b x <;> rfl

private theorem scoreStep_inSpace (mark : κ → Bool) :
    ComputableInSpace (fun (a, k) => route mark (.step (.score a k)))
      (encScorePayload encK) (encLeaf κ ι encK encI) fun x => (encScorePayload encK x).length := by
  have ha := fst encK ScoreWordTour.encNode
  have hk := snd encK ScoreWordTour.encNode
  have hd := budget_comp_linear ScoreWordTour.encNode_done_matches_inSpace hk
  let ep := encScorePayload encK
  let el := encLeaf κ ι encK encI
  have hn : ComputableInSpace (fun x => Leaf.immediate (some (.motion x.1))) ep el
      (fun x => (ep x).length) :=
    (encLeaf_immediate_inSpace κ ι encK encI (budget_optionSome
      (encNode_motion_inSpace κ encK ha))).weaken ⟨6, fun _ => by dsimp [ep]; omega⟩
  have hs : ComputableInSpace (fun x => Leaf.score x.1 (.step x.2)) ep el
      (fun x => (ep x).length) :=
    (encLeaf_score_inSpace κ ι encK encI ha (ScoreWordTour.encRequest_step_inSpace hk)).weaken
      ⟨6, fun _ => by dsimp [ep]; omega⟩
  refine (budget_ite hd hn hs).of_enc_eq ?_
  rintro ⟨a, k⟩
  cases k <;> rfl

private theorem routeStep_inSpace (mark : κ → Bool) :
    ComputableInSpace (fun k => route mark (.step k)) (encNode κ encK) (encLeaf κ ι encK encI)
      fun k => (encNode κ encK k).length := by
  have hp := budget_option_pair (encNode_score_field0?_inSpace κ encK)
    (encNode_score_field1?_inSpace κ encK)
  have hs := budget_comp_linear (optionElim (Leaf.immediate none)
    (scoreStep_inSpace (encI := encI) mark)) hp
  have hm' : ComputableInSpace (Leaf.motionStep : κ → Leaf κ ι) encK
      (encLeaf κ ι encK encI) (fun k => (encK k).length) :=
    (encLeaf_motionStep_inSpace κ ι encK encI (budget_id (enc := encK) (.refl _))).weaken
      ⟨3, fun _ => by dsimp; omega⟩
  have hm := budget_comp_linear (optionElim (Leaf.immediate none) hm')
    (encNode_motion_field0?_inSpace κ encK)
  exact (budget_ite (encNode_score_matches_inSpace κ encK) hs hm).of_enc_eq fun k => by
    cases k <;> rfl

private theorem scorePre_inSpace (mark : κ → Bool) :
    ComputableInSpace (fun ((a, k), c) => route mark (.pre (.score a k) c))
      (encPair (encScorePayload encK) (encCandidate ι encI)) (encLeaf κ ι encK encI)
      fun x => (encPair (encScorePayload encK) (encCandidate ι encI) x).length := by
  let ep := encScorePayload encK
  let ei := ScoreWordTour.encCandidate
  have hp := fst ep ei
  have hi := snd ep ei
  have hr := ScoreWordTour.encRequest_pre_inSpace hp.snd' hi
  have h : ComputableInSpace (fun ((a, k), c) => Leaf.score a (.pre k c))
      (encPair ep ei) (encLeaf κ ι encK encI) (fun x => (encPair ep ei x).length) :=
    (encLeaf_score_inSpace κ ι encK encI hp.fst' hr).weaken ⟨5, fun _ => by dsimp; omega⟩
  have hc := budget_comp_linear (encCandidate_score_field0?_inSpace ι encI)
    (snd ep (encCandidate ι encI))
  exact (budget_comp_linear (optionElimSnd (budget_const (Leaf.immediate none)) h)
    (budget_prod (fst ep (encCandidate ι encI)) hc)).of_enc_eq fun ((a, k), c) => by
      cases c <;> rfl

private theorem motionPre_inSpace {mark : κ → Bool}
    (hm : ComputableInSpace mark encK encBool fun x => (encK x).length) :
    ComputableInSpace (fun (k, c) => route mark (.pre (.motion k) c))
      (encPair encK (encCandidate ι encI)) (encLeaf κ ι encK encI)
      fun x => (encPair encK (encCandidate ι encI) x).length := by
  let ec := encCandidate ι encI
  have hk := fst encK ec
  have hc := snd encK ec
  have ha := budget_comp_linear (encCandidate_attach_matches_inSpace ι encI) hc
  have ht := encNode_score_inSpace κ encK hk
    (budget_const (Bs := fun _ => 0) ScoreWordTour.Node.done)
  have hb : ComputableInSpace (fun x => Leaf.immediate (some (.score x.1 .done)))
      (encPair encK ec) (encLeaf κ ι encK encI) (fun x => (encPair encK ec x).length) :=
    (encLeaf_immediate_inSpace κ ι encK encI (budget_optionSome ht)).weaken
      ⟨5, fun _ => by dsimp; omega⟩
  let en := encPair encK encI
  have hstep : ComputableInSpace (fun (k, i) => Leaf.motionPre k i) en (encLeaf κ ι encK encI)
      (fun x => (en x).length) :=
    (encLeaf_motionPre_inSpace κ ι encK encI (fst encK encI) (snd encK encI)).weaken
      ⟨4, fun _ => by dsimp [en]; omega⟩
  have hi := budget_comp_linear (encCandidate_motion_field0?_inSpace ι encI) hc
  have hm' := budget_comp_linear (optionElimSnd (budget_const (Leaf.immediate none)) hstep)
    (budget_prod hk hi)
  have h := budget_ite (budget_comp_linear hm hk)
    (budget_ite ha hb (budget_const (Leaf.immediate none))) hm'
  refine h.of_enc_eq ?_
  rintro ⟨k, c⟩
  cases hm : mark k <;> cases c <;>
    simp [route, hm, encCandidate_attach_matches, encCandidate_motion_field0?]

private theorem routePre_inSpace {mark : κ → Bool}
    (hm : ComputableInSpace mark encK encBool fun x => (encK x).length) :
    ComputableInSpace (fun (k, c) => route mark (.pre k c)) (encPre encK encI)
      (encLeaf κ ι encK encI) fun x => (encPre encK encI x).length := by
  let ek := encNode κ encK
  let ei := encCandidate ι encI
  have hk := fst ek ei
  have hc := snd ek ei
  have hp := budget_comp_linear (budget_option_pair (encNode_score_field0?_inSpace κ encK)
    (encNode_score_field1?_inSpace κ encK)) hk
  have hx := budget_comp_linear (encNode_motion_field0?_inSpace κ encK) hk
  have hs := budget_comp_linear (optionElimSnd (budget_const (Leaf.immediate none))
    (budget_comp_linear (scorePre_inSpace mark)
      (budget_prod (snd ei (encScorePayload encK)) (fst ei (encScorePayload encK)))))
    (budget_prod hc hp)
  have hm' := budget_comp_linear (optionElimSnd (budget_const (Leaf.immediate none))
    (budget_comp_linear (motionPre_inSpace hm) (budget_prod (snd ei encK) (fst ei encK))))
    (budget_prod hc hx)
  have htest := budget_comp_linear (encNode_score_matches_inSpace κ encK) hk
  exact (budget_ite htest hs hm').of_enc_eq fun (k, c) => by cases k <;> rfl

/-- Dispatch to a local answer, score leaf, or motion leaf in space linear in the encoded
request. The terminal program supplies a linear-space test for its marked nodes. -/
theorem route_inSpace {mark : κ → Bool}
    (hm : ComputableInSpace mark encK encBool fun x => (encK x).length) :
    ComputableInSpace (route (ι := ι) mark) (encRequest κ ι encK encI) (encLeaf κ ι encK encI)
      fun q => (encRequest κ ι encK encI q).length := by
  have hs := budget_comp_linear (optionElim (Leaf.immediate none)
    (routeStep_inSpace (encI := encI) mark)) (encRequest_step_field0?_inSpace κ ι encK encI)
  have hf := budget_option_pair (encRequest_pre_field0?_inSpace κ ι encK encI)
    (encRequest_pre_field1?_inSpace κ ι encK encI)
  have hp := budget_comp_linear (optionElim (Leaf.immediate none) (routePre_inSpace hm)) hf
  exact (budget_ite (encRequest_step_matches_inSpace κ ι encK encI) hs hp).of_enc_eq
    fun q => by cases q <;> rfl

end RoutingSpace

/-- The relative digit request includes the originating motion port. -/
def digitOffset (m : Tour S κ ι φ β) (t : ℕ) (q : Request κ ι) (word : ℕ) :
    Option (κ × ℕ) :=
  match route m.mark q with
  | .score a r => (ScoreWordTour.digitOffset t r word).map (a, ·)
  | _ => none

/-- A composed leaf invokes a digit only after the shared rounded word has been cleared. -/
theorem digitOffset_zero {m : Tour S κ ι φ β} {t word i : ℕ} {a : κ} {q : Request κ ι}
    (h : digitOffset m t q word = some (a, i)) : word = 0 := by
  unfold digitOffset at h
  split at h
  · obtain ⟨j, hj, he⟩ := Option.map_eq_some_iff.mp h
    exact (ScoreWordTour.digitOffset_spec hj).1
  · cases h

private def nodeReply {ν : Type} (tag : ν → Node κ) (o : Option ν) (s : ℕ × S) :
    Answer κ × (ℕ × S) := (o.map (fun k => .inr (tag k)), s)

/-- Interpret one leaf by routing it to the score interpreter or the terminal oracle.
A terminal move keeps the rounded word in the shared register. -/
def reply (motionReply : φ → S → β × S) (q : Request κ ι) (s : ℕ × S) :
    Answer κ × (ℕ × S) :=
  match route m.mark q with
  | .immediate next => nodeReply id next s
  | .score a r =>
    let ans := ScoreWordTour.reply t (read a) r s
    nodeReply (.score a) (Tour.answerNode (some ans.1)) ans.2
  | .motionStep k =>
    let ans := motionReply (m.askUp k) s.2
    nodeReply .motion (m.gotUp k (some ans.1)) (s.1, ans.2)
  | .motionPre k i =>
    let ans := motionReply (m.ask k i) s.2
    nodeReply .motion (m.got k i (some ans.1)) (s.1, ans.2)

/-- The forward motion reply changes the cursor according to the terminal oracle and keeps the
rounded word. -/
theorem reply_motion_step (motionReply : φ → S → β × S) (word : ℕ) (s : S) (k : κ) :
    let a := motionReply (m.askUp k) s
    reply m t read motionReply (.step (.motion k)) (word, s) =
      ((m.gotUp k (some a.1)).map (fun n => .inr (.motion n)), (word, a.2)) := by
  simp [reply, route, nodeReply]

/-- At an internal motion node, the predecessor reply also keeps the rounded word. -/
theorem reply_motion_pre (motionReply : φ → S → β × S) (word : ℕ) (s : S) (k : κ) (i : ι)
    (hk : m.mark k = false) :
    let a := motionReply (m.ask k i) s
    reply m t read motionReply (.pre (.motion k) (.motion i)) (word, s) =
      ((m.got k i (some a.1)).map (fun n => .inr (.motion n)), (word, a.2)) := by
  simp [reply, route, nodeReply, hk]

/-- The routed reply depends on the score reader only at the selected source and digit.
This allows one restoring digit call in a score leaf and no digit call during motion. -/
theorem reply_eq_of_digit {read read' : κ → S → ℕ → Dig}
    (motionReply : φ → S → β × S) (q : Request κ ι) (s : ℕ × S)
    (h : ∀ a i, digitOffset m t q s.1 = some (a, i) →
      read a s.2 (t + 4 - i) = read' a s.2 (t + 4 - i)) :
    reply m t read motionReply q s = reply m t read' motionReply q s := by
  cases he : route m.mark q with
  | immediate | motionStep | motionPre => simp [reply, he]
  | score a r =>
    have hr : ScoreWordTour.reply t (read a) r s = ScoreWordTour.reply t (read' a) r s :=
      ScoreWordTour.reply_eq_of_digit fun i hi => h a i (by simp [digitOffset, he, hi])
    simp [reply, he, hr]

private theorem nodeReply_spec {σ ν : Type} (keep : σ → ℕ × S) (tag : ν → Node κ)
    (s z : σ) (o : Option ν) {next : Option (σ × ν)}
    (hn : o.map (z, ·) = next ∧ (next = none → z = s)) :
    let r := nodeReply tag o (keep z)
    let target := next.map (fun (u, k) => (keep u, tag k))
    (Tour.answerNode (some r.1)).map (r.2, ·) = target ∧
      (target = none → r.2 = keep s) := by
  obtain ⟨he, hrest⟩ := hn
  refine ⟨?_, fun h => congrArg keep (hrest (Option.map_eq_none_iff.mp h))⟩
  subst next
  cases o <;> rfl

private theorem scoreReply_pre (a : κ) (k : ScoreWordTour.Node) (i : ScoreWordTour.Candidate)
    (s : ℕ × S) (motionReply : φ → S → β × S) :
    let r := reply m t read motionReply (.pre (.score a k) (.score i)) s
    (Tour.answerNode (some r.1)).map (r.2, ·) = pre m t read (s, .score a k) (.score i) ∧
      (pre m t read (s, .score a k) (.score i) = none → r.2 = s) := by
  let ans := ScoreWordTour.reply t (read a) (.pre k i) s
  exact nodeReply_spec id (.score a) s ans.2 (Tour.answerNode (some ans.1))
    (ScoreWordTour.reply_pre_spec t (read a) k i s)

private theorem scoreReply_step (a : κ) (k : ScoreWordTour.Node) (s : ℕ × S)
    (motionReply : φ → S → β × S) :
    let r := reply m t read motionReply (.step (.score a k)) s
    (Tour.answerNode (some r.1)).map (r.2, ·) = step m t read (s, .score a k) ∧
      (step m t read (s, .score a k) = none → r.2 = s) := by
  let ans := ScoreWordTour.reply t (read a) (.step k) s
  have h := nodeReply_spec id (.score a) s ans.2 (Tour.answerNode (some ans.1))
    (ScoreWordTour.reply_step_spec t (read a) k s)
  cases k with
  | suffix | pending => exact h
  | done => exact ⟨rfl, fun _ => rfl⟩

/-- Routing realizes the composed graph if the lower motion oracle realizes its motion.
The interpretation uses the score leaf at its original cursor and restores the shared state
on a rejected move. -/
theorem oracle {P : κ → Prop} {Q : S → Prop} {motionReply : φ → S → β × S}
    (ho : m.Oracle P Q motionReply) :
    (tour m t read).Oracle (Legal m t P) (fun s => Q s.2) (reply m t read motionReply) where
  nop := by intro s _; rfl
  ask := by
    intro k c s hk hc hs
    cases k with
    | score a k =>
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
      exact scoreReply_pre m t read a k i s motionReply
    | motion k =>
      rcases s with ⟨q, s⟩
      change P k at hk
      by_cases hm : m.mark k = true
      · have he : c = .attach := by simpa [tour, cands, hm] using hc
        subst c
        simp [tour, reply, route, hm, nodeReply, Tour.answerNode, pre]
      · have hc' : c ∈ (m.cands k).map Candidate.motion := by simpa [tour, cands, hm] using hc
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc'
        let ans := motionReply (m.ask k i) s
        have h := nodeReply_spec (q, ·) Node.motion s ans.2 (m.got k i (some ans.1))
          (ho.ask hk hi hs)
        simpa [tour, reply, route, hm, pre, ans] using h
  askUp := by
    intro k s hk hs
    cases k with
    | score a k => exact scoreReply_step m t read a k s motionReply
    | motion k =>
      rcases s with ⟨q, s⟩
      change P k at hk
      let ans := motionReply (m.askUp k) s
      exact nodeReply_spec (q, ·) Node.motion s ans.2 (m.gotUp k (some ans.1))
        (ho.askUp hk hs)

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
