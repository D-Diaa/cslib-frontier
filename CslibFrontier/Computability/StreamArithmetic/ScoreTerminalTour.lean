/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.StreamArithmetic.ScoreWordTour
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Score assembly followed by terminal motion

Each marked start of a terminal program is preceded by a score assembly at its source.
The transition into the terminal program preserves the rounded word in the shared register.
Reversing that transition enters the score assembly at its rounded halt, so reverse clipping
can consume the word before any digit query. The terminal program can have several marked
starts at a target, including starts at distinct sources with the same score.
The indexed control delegates local candidate selection to the score and motion controls.
Its machine step takes space linear in the encoded scratch parameters, frame and reply.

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

private def index (scoreIdx : κ → ScoreWordTour.Node → ScoreWordTour.Candidate)
    (motionIdx : κ → ι) : Node κ → Candidate ι
  | .score _ .done => .attach
  | .score a k => .score (scoreIdx a k)
  | .motion k => .motion (motionIdx k)

private def control (motion : Tour.Control κ ι φ β)
    (score : κ → Tour.Control ScoreWordTour.Node ScoreWordTour.Candidate
      ScoreWordTour.Request ScoreWordTour.Answer) :
    Tour.Control (Node κ) (Candidate ι) (Request κ ι) (Answer κ) where
  cands
    | .score a k => ((score a).cands k).map .score
    | .motion k => if motion.mark k then [.attach] else (motion.cands k).map .motion
  idx := index (fun a => (score a).idx) motion.idx
  mark
    | .score a k => (score a).mark k
    | .motion _ => false
  final
    | .score _ _ => false
    | .motion k => motion.final k
  out := id
  nop := .nop
  ask := .pre
  got _ _ := Tour.answerNode
  askUp := .step
  gotUp _ := Tour.answerNode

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
  toControl := control m.toControl (fun a => (ScoreWordTour.tour t (read a)).toControl)
  step := step m t read
  pre := pre m t read

private def mapSub {I J : Type} (f : I → J) : Tour.Sub I → Tour.Sub J
  | .enter => .enter
  | .ask i => .ask (f i)
  | .got i => .got (f i)
  | .exit => .exit
  | .up => .up

private theorem go_map {I J : Type} (f : I → J) (l : List I) :
    Tour.go (l.map f) = mapSub f (Tour.go l) := by
  cases l <;> rfl

private theorem after_map {I J : Type} [DecidableEq I] [DecidableEq J] {f : I → J}
    (hf : Function.Injective f) (i : I) (l : List I) :
    Tour.after (f i) (l.map f) = (Tour.after i l).map f := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have he : f j = f i ↔ j = i := hf.eq_iff
    by_cases h : j = i <;> simp [Tour.after, he, ih, h]

/-- Begin enumeration in the local graph. A marked motion node has only its handoff edge. -/
private def firstCandidate (mark : κ → Bool) (first : Bool → κ → Tour.Sub ι)
    (finishCount : ℕ) (forward : Bool) : Node κ → Tour.Sub (Candidate ι)
  | .score _ k => mapSub .score (ScoreWordTour.firstCandidate finishCount forward k)
  | .motion k => if mark k then .ask .attach else mapSub .motion (first forward k)

/-- Resume enumeration using the index in the appropriate component. -/
private def nextCandidate (mark : κ → Bool) (next : Bool → κ → ι → Tour.Sub ι)
    (finishCount : ℕ) (forward : Bool) : Node κ → Candidate ι → Tour.Sub (Candidate ι)
  | .score _ k, .score i => mapSub .score (ScoreWordTour.nextCandidate finishCount forward k i)
  | .motion k, .motion i => if mark k then .exit else mapSub .motion (next forward k i)
  | _, _ => .exit

/-- Run one control step using only indexed candidate enumeration in each component. -/
def act (motion : Tour.Control κ ι φ β) (p : ScoreWordTour.ControlParams)
    (first : Bool → κ → Tour.Sub ι) (next : Bool → κ → ι → Tour.Sub ι)
    (f : Tour.Frame (Node κ) (Candidate ι)) (o : Option (Answer κ)) :
    (Tour.Frame (Node κ) (Candidate ι) × Request κ ι) ⊕ Answer κ :=
  (control motion (fun _ => ScoreWordTour.control p.place p.finishCount)).actWithCandidates
    (firstCandidate motion.mark first p.finishCount) (nextCandidate motion.mark next p.finishCount)
    p.bound f o

private theorem act_congr (u v : Tour.Control κ ι φ β) (p : ScoreWordTour.ControlParams)
    (first : Bool → κ → Tour.Sub ι) (next : Bool → κ → ι → Tour.Sub ι)
    (hm : u.mark = v.mark) (hf : u.final = v.final) (hi : u.idx = v.idx)
    (f : Tour.Frame (Node κ) (Candidate ι)) (o : Option (Answer κ)) :
    act u p first next f o = act v p first next f o := by
  let c₁ := control u (fun _ => ScoreWordTour.control p.place p.finishCount)
  let c₂ := control v (fun _ => ScoreWordTour.control p.place p.finishCount)
  have he : { c₁ with cands := c₂.cands } = c₂ := by
    simp only [c₁, c₂, control, hm, hf, hi]
  simp only [act, hm]
  change c₁.actWithCandidates _ _ p.bound f o = c₂.actWithCandidates _ _ p.bound f o
  rw [← he]
  cases f with
  | mk ph ctr tok node sub => cases sub <;> cases ph <;> rfl

private theorem order_score (motion : Tour.Control κ ι φ β) (t n : ℕ) (b : Bool)
    (a : κ) (k : ScoreWordTour.Node) :
    (control motion (fun _ => ScoreWordTour.control t n)).order b (.score a k) =
      ((ScoreWordTour.control t n).order b k).map Candidate.score := by
  cases b <;> simp [Tour.Control.order, control, List.map_reverse]

private theorem order_motion (motion : Tour.Control κ ι φ β) (t n : ℕ) (b : Bool) (k : κ) :
    (control motion (fun _ => ScoreWordTour.control t n)).order b (.motion k) =
      if motion.mark k then [.attach] else (motion.order b k).map Candidate.motion := by
  cases b <;> by_cases h : motion.mark k <;>
    simp [Tour.Control.order, control, h, List.map_reverse]

/-- If motion enumerates its own candidates by index, the composed control also agrees with
its predecessor list in both directions. The functions supplied to it only select one index. -/
theorem act_eq [DecidableEq ι] (cap : ℕ)
    (first : Bool → κ → Tour.Sub ι) (next : Bool → κ → ι → Tour.Sub ι)
    (hfirst : ∀ b k, first b k = Tour.go (m.toControl.order b k))
    (hnext : ∀ b k i, next b k i = Tour.go (Tour.after i (m.toControl.order b k)))
    (f : Tour.Frame (Node κ) (Candidate ι)) (o : Option (Answer κ)) :
    act m.toControl (.ofPlace t cap) first next f o = (tour m t read).toControl.act cap f o := by
  have hc : (tour m t read).toControl =
      control m.toControl (fun _ => ScoreWordTour.control t (ScoreWordTour.sumCount (t + 5))) := by
    change control m.toControl (fun a => (ScoreWordTour.tour t (read a)).toControl) = _
    simp only [ScoreWordTour.tour_toControl]
  rw [hc, act, ScoreWordTour.ControlParams.ofPlace, Tour.Control.act]
  congr 1
  · funext b k
    cases k with
    | score a k =>
      rw [firstCandidate, order_score, go_map, ScoreWordTour.firstCandidate_eq t]
    | motion k =>
      rw [firstCandidate, order_motion, hfirst]
      by_cases h : m.mark k
      · simp [h, Tour.go]
      · simp [h, go_map]
  · funext b k i
    cases k with
    | score a k =>
      rw [order_score]
      cases i with
      | score i =>
        rw [nextCandidate, after_map (fun _ _ h => Candidate.score.inj h), go_map,
          ScoreWordTour.nextCandidate_eq t]
      | attach | motion =>
        rw [Tour.after_of_not_mem (by simp)]
        rfl
    | motion k =>
      rw [order_motion]
      by_cases h : m.mark k
      · cases i <;> simp [nextCandidate, h, Tour.after, Tour.go]
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        cases i with
        | attach | score =>
          rw [Tour.after_of_not_mem (by simp)]
          rfl
        | motion i =>
          rw [nextCandidate, after_map (fun _ _ h => Candidate.motion.inj h), go_map, hnext]
          simp [h]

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

/-- Optional result, tagged as a binary count or a composed node when present. -/
abbrev encAnswer (encK : κ ↪ List Bool) := encOption (encSum encNat (encNode κ encK))

/-- Frame the phase, counters, composed node and candidate control point. -/
abbrev encFrame (encK : κ ↪ List Bool) (encI : ι ↪ List Bool) :=
  Tour.encFrame (encNode κ encK) (encCandidate ι encI)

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

private theorem mapSub_inSpace {I J : Type} {encI : I ↪ List Bool} {encJ : J ↪ List Bool}
    {f : I → J} (hf : ComputableInSpace f encI encJ fun i => (encI i).length) :
    ComputableInSpace (mapSub f) (Tour.encSub encI) (Tour.encSub encJ)
      fun s => (Tour.encSub encI s).length := by
  have hi := budget_comp_linear hf (snd encUnit encI)
  have hask := Tour.budget_subCandidate (budget_const false) hi
  have hgot := Tour.budget_subCandidate (budget_const true) hi
  have h := Tour.subCases_inSpace (encA := encUnit) (encB := Tour.encSub encJ)
    (budget_const Tour.Sub.enter) (budget_const Tour.Sub.exit) (budget_const Tour.Sub.up) hask hgot
  refine (budget_comp_linear h (budget_prod (budget_const ()) (budget_id (.refl _)))).of_enc_eq ?_
  intro s
  cases s <;> rfl

private theorem mapScoreSub_inSpace :
    ComputableInSpace (mapSub (Candidate.score : _ → Candidate ι))
      (Tour.encSub ScoreWordTour.encCandidate) (Tour.encSub (encCandidate ι encI))
      fun x => (Tour.encSub ScoreWordTour.encCandidate x).length :=
  mapSub_inSpace ((encCandidate_score_inSpace ι encI (budget_id (.refl _))).weaken
    ⟨3, fun _ => by dsimp; omega⟩)

private theorem mapMotionSub_inSpace :
    ComputableInSpace (mapSub (Candidate.motion : ι → Candidate ι))
      (Tour.encSub encI) (Tour.encSub (encCandidate ι encI))
      fun x => (Tour.encSub encI x).length :=
  mapSub_inSpace ((encCandidate_motion_inSpace ι encI (budget_id (.refl _))).weaken
    ⟨3, fun _ => by dsimp; omega⟩)

section Candidates

variable {Par : Type} {encP : Par ↪ List Bool}
  {score : Par → ScoreWordTour.ControlParams} {mark : κ → Bool}

/-- The first index is computed in the selected component. Only that component's
local node is passed to the candidate selector. -/
private theorem firstCandidate_inSpace {first : Par → Bool → κ → Tour.Sub ι}
    (hscore : ComputableInSpace score encP ScoreWordTour.encControlParams
      fun x => (encP x).length)
    (hmark : ComputableInSpace mark encK encBool fun x => (encK x).length)
    (hfirst : ComputableInSpace (fun (p, b, k) => first p b k)
      (Tour.encFirstInput encP encK) (Tour.encSub encI)
      fun x => (Tour.encFirstInput encP encK x).length) :
    ComputableInSpace (fun (p, b, k) => firstCandidate mark (first p) (score p).finishCount b k)
      (Tour.encFirstInput encP (encNode κ encK)) (Tour.encSub (encCandidate ι encI))
      fun x => (Tour.encFirstInput encP (encNode κ encK) x).length := by
  let en := encNode κ encK
  let ei := encCandidate ι encI
  let es := ScoreWordTour.encNode
  let ep := encPair encP encBool
  let out := Tour.encSub ei
  have hp := fst encP (encPair encBool en)
  have hr := snd encP (encPair encBool en)
  have hctx := budget_prod hp hr.fst'
  have hn := hr.snd'
  have hs' := budget_comp_linear (encNode_score_field1?_inSpace κ encK) hn
  have hm' := budget_comp_linear (encNode_motion_field0?_inSpace κ encK) hn
  have hparse := fst ep es
  have hsin := budget_prod (budget_comp_linear hscore hparse.fst')
    (budget_prod hparse.snd' (snd ep es))
  have hs := budget_comp_linear ScoreWordTour.firstCandidate_inSpace hsin
  have hscoreBranch := budget_comp_linear (optionElimSnd
    (budget_const (encB := out) Tour.Sub.exit) (budget_comp_linear mapScoreSub_inSpace hs))
    (budget_prod hctx hs')
  have hc := fst ep encK
  have hk := snd ep encK
  have hmin := budget_prod hc.fst' (budget_prod hc.snd' hk)
  have hm := budget_comp_linear hfirst hmin
  have hatt : ComputableInSpace (fun _ : (Par × Bool) × κ => Tour.Sub.ask Candidate.attach)
      (encPair ep encK) out (fun x => (encPair ep encK x).length) := budget_const _
  have hmotionBranch := budget_comp_linear (optionElimSnd (budget_const Tour.Sub.exit)
    (budget_ite (budget_comp_linear hmark hk) hatt (budget_comp_linear mapMotionSub_inSpace hm)))
    (budget_prod hctx hm')
  refine (budget_ite (budget_comp_linear (encNode_score_matches_inSpace κ encK) hn)
    hscoreBranch hmotionBranch).of_enc_eq ?_
  rintro ⟨p, b, k⟩
  cases k <;> rfl

/-- Advancing an index keeps only the component's node and candidate. Mismatched tags
exit without invoking a component selector. -/
private theorem nextCandidate_inSpace {next : Par → Bool → κ → ι → Tour.Sub ι}
    (hscore : ComputableInSpace score encP ScoreWordTour.encControlParams
      fun x => (encP x).length)
    (hmark : ComputableInSpace mark encK encBool fun x => (encK x).length)
    (hnext : ComputableInSpace (fun (p, b, k, i) => next p b k i)
      (Tour.encNextInput encP encK encI) (Tour.encSub encI)
      fun x => (Tour.encNextInput encP encK encI x).length) :
    ComputableInSpace (fun (p, b, k, i) => nextCandidate mark (next p) (score p).finishCount b k i)
      (Tour.encNextInput encP (encNode κ encK) (encCandidate ι encI))
      (Tour.encSub (encCandidate ι encI))
      fun x => (Tour.encNextInput encP (encNode κ encK) (encCandidate ι encI) x).length := by
  let en := encNode κ encK
  let ei := encCandidate ι encI
  let es := encPair ScoreWordTour.encNode ScoreWordTour.encCandidate
  let em := encPair encK encI
  let ep := encPair encP encBool
  let er := encPair encBool (encPair en ei)
  let out := Tour.encSub ei
  have hp := fst encP er
  have hr := snd encP er
  have hctx := budget_prod hp hr.fst'
  have hn := hr.snd'.fst'
  have hi := hr.snd'.snd'
  have hs' := budget_option_pair
    (budget_comp_linear (encNode_score_field1?_inSpace κ encK) hn)
    (budget_comp_linear (encCandidate_score_field0?_inSpace ι encI) hi)
  have hm' := budget_option_pair
    (budget_comp_linear (encNode_motion_field0?_inSpace κ encK) hn)
    (budget_comp_linear (encCandidate_motion_field0?_inSpace ι encI) hi)
  have hparse := fst ep es
  have hsin := budget_prod (budget_comp_linear hscore hparse.fst')
    (budget_prod hparse.snd' (snd ep es))
  have hs := budget_comp_linear ScoreWordTour.nextCandidate_inSpace hsin
  have hscoreBranch := budget_comp_linear (optionElimSnd
    (budget_const (encB := out) Tour.Sub.exit) (budget_comp_linear mapScoreSub_inSpace hs))
    (budget_prod hctx hs')
  have hc := fst ep em
  have hk := snd ep em
  have hmin := budget_prod hc.fst' (budget_prod hc.snd' hk)
  have hm := budget_comp_linear hnext hmin
  have hmotionBranch := budget_comp_linear (optionElimSnd (budget_const Tour.Sub.exit)
    (budget_ite (budget_comp_linear hmark hk.fst') (budget_const Tour.Sub.exit)
      (budget_comp_linear mapMotionSub_inSpace hm))) (budget_prod hctx hm')
  refine (budget_ite (budget_comp_linear (encNode_score_matches_inSpace κ encK) hn)
    hscoreBranch hmotionBranch).of_enc_eq ?_
  rintro ⟨p, b, k, i⟩
  cases k <;> cases i <;> rfl

private theorem index_inSpace {motionIdx : κ → ι}
    (hscore : ComputableInSpace score encP ScoreWordTour.encControlParams
      fun x => (encP x).length)
    (hmotion : ComputableInSpace motionIdx encK encI fun x => (encK x).length) :
    let en := encNode κ encK
    ComputableInSpace
      (fun (p, k) => index
        (fun _ => (ScoreWordTour.control (score p).place (score p).finishCount).idx) motionIdx k)
      (encPair encP en) (encCandidate ι encI) fun x => (encPair encP en x).length := by
  let en := encNode κ encK
  let out := encCandidate ι encI
  let es := ScoreWordTour.encNode
  have hp := fst encP en
  have hn := snd encP en
  have hs := budget_comp_linear (encNode_score_field1?_inSpace κ encK) hn
  have hm := budget_comp_linear (encNode_motion_field0?_inSpace κ encK) hn
  have hpa := fst encP es
  have hk := snd encP es
  have hi := budget_comp_linear ScoreWordTour.index_inSpace
    (budget_prod (budget_comp_linear hscore hpa) hk)
  have hc : ComputableInSpace
      (fun (p, k) => Candidate.score ((ScoreWordTour.control (score p).place
        (score p).finishCount).idx k))
      (encPair encP es) out (fun x => (encPair encP es x).length) :=
    (encCandidate_score_inSpace ι encI hi).weaken ⟨3, fun _ => by dsimp; omega⟩
  have hdone := budget_comp_linear ScoreWordTour.encNode_done_matches_inSpace hk
  have hsc := budget_comp_linear (optionElimSnd
    (budget_const (encB := out) Candidate.attach)
    (budget_ite hdone (budget_const Candidate.attach) hc)) (budget_prod hp hs)
  have hmo := budget_comp_linear (optionElim Candidate.attach
    ((encCandidate_motion_inSpace ι encI hmotion).weaken ⟨3, fun _ => by dsimp; omega⟩)) hm
  have h := budget_ite (budget_comp_linear (encNode_score_matches_inSpace κ encK) hn) hsc hmo
  refine h.of_enc_eq ?_
  rintro ⟨p, k⟩
  cases k with
  | score a k => cases k <;> rfl
  | motion k => rfl

/-- The composed traversal's indexed control takes space linear in the encoded scratch
parameters, frame and optional reply. Edge requests are returned to the caller. -/
theorem act_inSpace (motion : Tour.Control κ ι φ β)
    {first : Par → Bool → κ → Tour.Sub ι} {next : Par → Bool → κ → ι → Tour.Sub ι}
    (hscore : ComputableInSpace score encP ScoreWordTour.encControlParams
      fun x => (encP x).length)
    (hmark : ComputableInSpace motion.mark encK encBool fun x => (encK x).length)
    (hfinal : ComputableInSpace motion.final encK encBool fun x => (encK x).length)
    (hidx : ComputableInSpace motion.idx encK encI fun x => (encK x).length)
    (hfirst : ComputableInSpace (fun (p, b, k) => first p b k)
      (Tour.encFirstInput encP encK) (Tour.encSub encI)
      fun x => (Tour.encFirstInput encP encK x).length)
    (hnext : ComputableInSpace (fun (p, b, k, i) => next p b k i)
      (Tour.encNextInput encP encK encI) (Tour.encSub encI)
      fun x => (Tour.encNextInput encP encK encI x).length) :
    let ef := encFrame encK encI
    let eq := encRequest κ ι encK encI
    let eb := encAnswer encK
    ComputableInSpace (fun (p, f, o) => act motion (score p) (first p) (next p) f o)
      (Tour.encViewInput encP ef eb) (Tour.encViewOutput ef eq eb)
      fun x => (Tour.encViewInput encP ef eb x).length := by
  let en := encNode κ encK
  let ei := encCandidate ι encI
  let eb := encAnswer encK
  let er := encOption eb
  let seed := control motion (fun _ => ScoreWordTour.control 0 0)
  have hm := budget_comp_linear (optionElim false ScoreWordTour.marked_inSpace)
    (encNode_score_field1?_inSpace κ encK)
  have hm := hm.of_enc_eq (g := seed.mark) fun k => by cases k <;> rfl
  have hf := budget_comp_linear (optionElim false hfinal) (encNode_motion_field0?_inSpace κ encK)
  have hf := hf.of_enc_eq (g := seed.final) fun k => by cases k <;> rfl
  have hk := ScoreWordTour.encControlParams_bound_budget hscore
  have hfi := firstCandidate_inSpace hscore hmark hfirst
  have hne := nextCandidate_inSpace hscore hmark hnext
  have hix := index_inSpace hscore hidx
  have hreq : ComputableInSpace (fun (k, i) => Request.pre k i) (encPair en ei)
      (encRequest κ ι encK encI) (fun x => (encPair en ei x).length) :=
    (encRequest_pre_inSpace κ ι encK encI (fst en ei) (snd en ei)).weaken
      ⟨6, fun _ => by dsimp [en, ei]; omega⟩
  have hstep : ComputableInSpace Request.step en (encRequest κ ι encK encI)
      (fun x => (en x).length) :=
    (encRequest_step_inSpace κ ι encK encI (budget_id (.refl _))).weaken
      ⟨3, fun _ => by dsimp [en]; omega⟩
  have hret := Tour.answerNode_inSpace en
  have hgot := budget_comp_linear hret (snd en (encPair ei er)).snd'
  have hup := budget_comp_linear hret (snd en er)
  have h := Tour.actWithCandidates_inSpace seed (fun p => (score p).bound)
    (fun p => firstCandidate motion.mark (first p) (score p).finishCount)
    (fun p => nextCandidate motion.mark (next p) (score p).finishCount)
    (fun p => index (fun _ => (ScoreWordTour.control (score p).place (score p).finishCount).idx)
      motion.idx)
    hk hfi hne hm hf (budget_id (enc := eb) (.refl _)) hix hreq hgot hstep hup
  refine h.of_enc_eq ?_
  rintro ⟨p, ⟨ph, ctr, tok, k, sub⟩, o⟩
  cases sub with
  | enter =>
    cases k with
    | score a k =>
      simp only [act, seed, control, Tour.Control.actWithCandidates, ScoreWordTour.control_mark_eq]
      rfl
    | motion k => rfl
  | ask | got => rfl
  | up | exit => cases ph <;> rfl

/-- Realize the list-based traversal by the indexed machine. Invocation geometry may change
the candidate list, while all invocations share the local mark, final and reverse-index tests. -/
theorem view_inSpace (motion : Par → Tour S κ ι φ β)
    (read : Par → κ → S → ℕ → Dig) (place cap : Par → ℕ) (seed : Tour.Control κ ι φ β)
    {first : Par → Bool → κ → Tour.Sub ι} {next : Par → Bool → κ → ι → Tour.Sub ι}
    [DecidableEq ι]
    (hscore : ComputableInSpace (fun p => ScoreWordTour.ControlParams.ofPlace (place p) (cap p))
      encP ScoreWordTour.encControlParams fun x => (encP x).length)
    (hmark : ComputableInSpace seed.mark encK encBool fun x => (encK x).length)
    (hfinal : ComputableInSpace seed.final encK encBool fun x => (encK x).length)
    (hidx : ComputableInSpace seed.idx encK encI fun x => (encK x).length)
    (hm : ∀ p, seed.mark = (motion p).mark) (hf : ∀ p, seed.final = (motion p).final)
    (hi : ∀ p, seed.idx = (motion p).idx)
    (hfirst : ComputableInSpace (fun (p, b, k) => first p b k)
      (Tour.encFirstInput encP encK) (Tour.encSub encI)
      fun x => (Tour.encFirstInput encP encK x).length)
    (hnext : ComputableInSpace (fun (p, b, k, i) => next p b k i)
      (Tour.encNextInput encP encK encI) (Tour.encSub encI)
      fun x => (Tour.encNextInput encP encK encI x).length)
    (hfirst_eq : ∀ p b k, first p b k = Tour.go ((motion p).order b k))
    (hnext_eq : ∀ p b k i, next p b k i = Tour.go (Tour.after i ((motion p).order b k))) :
    let ef := encFrame encK encI
    let eq := encRequest κ ι encK encI
    let eb := encAnswer encK
    ComputableInSpace (fun (p, f, o) => (tour (motion p) (place p) (read p)).act (cap p) f o)
      (Tour.encViewInput encP ef eb) (Tour.encViewOutput ef eq eb)
      fun x => (Tour.encViewInput encP ef eb x).length := by
  refine (act_inSpace seed hscore hmark hfinal hidx hfirst hnext).of_enc_eq ?_
  rintro ⟨p, f, o⟩
  have he := act_congr seed (motion p).toControl
    (.ofPlace (place p) (cap p)) (first p) (next p) (hm p) (hf p) (hi p) f o
  have ha := act_eq (motion p) (place p) (read p) (cap p) (first p) (next p)
    (hfirst_eq p) (hnext_eq p) f o
  exact congrArg _ (he.trans ha).symm

end Candidates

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

open Turing.MultiTapeTM.ComputableInSpace in
/-- Route a restoring digit call using space linear in the encoded precision, request and word.
The result keeps the originating motion label with the relative digit index. -/
theorem digitOffset_inSpace (motion : Tour S κ ι φ β)
    {encK : κ ↪ List Bool} {encI : ι ↪ List Bool}
    (hm : ComputableInSpace motion.mark encK encBool fun x => (encK x).length) :
    let encIn := encPair encNat (encPair (encRequest κ ι encK encI) encNat)
    ComputableInSpace (fun (t, q, w) => digitOffset motion t q w)
      encIn (encOption (encPair encK encNat)) fun x => (encIn x).length := by
  let en := encPair encNat encNat
  let eq := encRequest κ ι encK encI
  let el := encLeaf κ ι encK encI
  let es := encPair encK ScoreWordTour.encRequest
  let eo := encOption (encPair encK encNat)
  have hp := fst encNat (encPair eq encNat)
  have hq := snd encNat (encPair eq encNat)
  have hleaf := budget_comp_linear (route_inSpace hm) hq.fst'
  have hscore := budget_option_pair
    (budget_comp_linear (encLeaf_score_field0?_inSpace κ ι encK encI) hleaf)
    (budget_comp_linear (encLeaf_score_field1?_inSpace κ ι encK encI) hleaf)
  have hn := fst en es
  have hs := snd en es
  have ho := budget_comp_linear ScoreWordTour.digitOffset_inSpace
    (budget_prod hn.fst' (budget_prod hs.snd' hn.snd'))
  have hask := budget_option_pair (budget_optionSome hs.fst') ho
  have h := budget_comp_linear (optionElimSnd (budget_const (encB := eo) none) hask)
    (budget_prod (budget_prod hp hq.snd') hscore)
  refine h.of_enc_eq ?_
  rintro ⟨t, q, w⟩
  dsimp only [digitOffset, Prod.fst, Prod.snd]
  cases route motion.mark q with
  | immediate | motionStep | motionPre => rfl
  | score a r =>
    change eo ((ScoreWordTour.digitOffset t r w).map (a, ·)) =
      eo (do
        let i ← ScoreWordTour.digitOffset t r w
        pure (a, i))
    cases ScoreWordTour.digitOffset t r w <;> rfl

/-- A composed leaf invokes a digit only after the shared rounded word has been cleared. -/
theorem digitOffset_zero {m : Tour S κ ι φ β} {t word i : ℕ} {a : κ} {q : Request κ ι}
    (h : digitOffset m t q word = some (a, i)) : word = 0 := by
  unfold digitOffset at h
  split at h
  · obtain ⟨j, hj, he⟩ := Option.map_eq_some_iff.mp h
    exact (ScoreWordTour.digitOffset_spec hj).1
  · cases h

private theorem route_eq_score {mark : κ → Bool} {q : Request κ ι} {a : κ}
    {r : ScoreWordTour.Request} (h : route mark q = .score a r) :
    ∃ k, q = .step (.score a k) ∧ r = .step k ∨
      ∃ c, q = .pre (.score a k) (.score c) ∧ r = .pre k c := by
  cases q with
  | nop => cases h
  | step k =>
    cases k with
    | score b l =>
      cases l <;> cases h <;> exact ⟨_, .inl ⟨rfl, rfl⟩⟩
    | motion k => cases h
  | pre k c =>
    cases k with
    | score b l =>
      cases c <;> cases h
      exact ⟨_, .inr ⟨_, rfl, rfl⟩⟩
    | motion k =>
      cases c <;> by_cases hm : mark k <;> simp [route, hm] at h

private theorem length_encNode_score (encK : κ ↪ List Bool) (a : κ) (k : ScoreWordTour.Node) :
    (encNode κ encK (.score a k)).length =
      5 + 4 * (encK a).length + 2 * (ScoreWordTour.encNode k).length := by
  simp only [encNode_apply, encNode_tokens, encNodeTokenEncoding, length_encList, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, encSum_inl, List.length_cons, length_encPair]
  omega

private theorem length_encCandidate_score (encI : ι ↪ List Bool) (c : ScoreWordTour.Candidate) :
    (encCandidate ι encI (.score c)).length = 3 + 2 * (ScoreWordTour.encCandidate c).length := by
  simp only [encCandidate_apply, encCandidate_tokens, encCandidateTokenEncoding, length_encList,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, encSum_inl, List.length_cons]
  omega

private theorem length_encRequest_step (encK : κ ↪ List Bool) (encI : ι ↪ List Bool)
    (k : Node κ) :
    (encRequest κ ι encK encI (.step k)).length =
      5 + 2 * (encNode κ encK k).length := by
  simp only [encRequest_apply, encRequest_tokens, encRequestTokenEncoding, length_encList,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, encSum_inr, encSum_inl,
    List.length_cons]
  omega

private theorem length_encRequest_pre (encK : κ ↪ List Bool) (encI : ι ↪ List Bool)
    (k : Node κ) (c : Candidate ι) :
    (encRequest κ ι encK encI (.pre k c)).length =
      7 + 4 * (encNode κ encK k).length + 2 * (encCandidate ι encI c).length := by
  simp only [encRequest_apply, encRequest_tokens, encRequestTokenEncoding, length_encList,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, encSum_inr, List.length_cons,
    length_encPair]
  omega

/-- At a digit call the composed tour saves only the relative score suffix, its bounded
candidate, the originating motion label, and the tour counters. The rounded word is clear. -/
theorem digitOffset_saves {P : κ → Prop} {K word i : ℕ} {a : κ}
    {f : Tour.Frame (Node κ) (Candidate ι)} {q : Request κ ι}
    (encK : κ ↪ List Bool) (encI : ι ↪ List Bool)
    (hs : (tour m t read).toControl.Saves (Legal m t P) K f q)
    (hd : digitOffset m t q word = some (a, i)) :
    word = 0 ∧
      (encFrame encK encI f).length +
        (encRequest κ ι encK encI q).length + 1 ≤
        330 * (i + 1) + 24 * (encK a).length + 18 * Nat.card Dig +
          4 * (encNat (K + 1)).length := by
  have hw := digitOffset_zero hd
  unfold digitOffset at hd
  split at hd
  next b r hr =>
    obtain ⟨j, hj, he⟩ := Option.map_eq_some_iff.mp hd
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    obtain ⟨k, hform⟩ := route_eq_score hr
    have hlocal : r = .step k ∨ ∃ c, r = .pre k c := by
      rcases hform with h | ⟨c, _, h⟩
      · exact .inl h.2
      · exact .inr ⟨c, h⟩
    have hq := hs.2
    change q = .nop ∨ (∃ c, f.sub = .got c ∧ q = .pre f.node c) ∨
      (f.sub = .up ∧ q = .step f.node) at hq
    have hnode : f.node = .score b k := by
      rcases hform with ⟨hq', _⟩ | ⟨c, hq', _⟩
      · rcases hq with h | ⟨_, _, h⟩ | ⟨_, h⟩
        · cases h.symm.trans hq'
        · cases h.symm.trans hq'
        · exact Request.step.inj (h.symm.trans hq')
      · rcases hq with h | ⟨_, _, h⟩ | ⟨_, h⟩
        · cases h.symm.trans hq'
        · exact (Request.pre.inj (h.symm.trans hq')).1
        · cases h.symm.trans hq'
    obtain ⟨hn, hc⟩ := ScoreWordTour.digitOffset_sizes (read := read b) hlocal hj
    let B := 5 + 4 * (encK b).length + 2 * (20 * (j + 1) + Nat.card Dig)
    let I := 3 + 2 * (2 + Nat.card Dig)
    have hlen : (encNode κ encK f.node).length ≤ B := by
      rw [hnode, length_encNode_score]
      dsimp only [B]
      omega
    have hcan (c) (hm : c ∈ (tour m t read).cands f.node) :
        (encCandidate ι encI c).length ≤ I := by
      rw [hnode] at hm
      obtain ⟨d, hl, rfl⟩ := List.mem_map.mp hm
      rw [length_encCandidate_score]
      have := hc d hl
      dsimp only [I]
      omega
    have hframe := hs.1.length_encFrame_le (encNode κ encK) (encCandidate ι encI) B I hlen hcan
    have hreq : (encRequest κ ι encK encI q).length ≤ 7 + 4 * B + 2 * I := by
      rcases hq with h | ⟨c, hg, h⟩ | ⟨_, h⟩
      · simp [h, route] at hr
      · rw [h, length_encRequest_pre]
        have := hcan c (hs.1.sub c (.inr hg))
        omega
      · rw [h, length_encRequest_step]
        omega
    refine ⟨hw, ?_⟩
    dsimp only [B, I] at hframe hreq
    dsimp only [encFrame]
    omega
  next => cases hd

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
      · have he : c = .attach := by simpa [tour, control, hm] using hc
        subst c
        simp [tour, control, reply, route, hm, nodeReply, Tour.answerNode, pre]
      · have hc' : c ∈ (m.cands k).map Candidate.motion := by simpa [tour, control, hm] using hc
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc'
        let ans := motionReply (m.ask k i) s
        have h := nodeReply_spec (q, ·) Node.motion s ans.2 (m.got k i (some ans.1))
          (ho.ask hk hi hs)
        simpa [tour, control, reply, route, hm, pre, ans] using h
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
    (hv : Legal m t P v.2) (hq : Q v.1.2) (hc : c ∈ (tour m t read).cands v.2)
    (he : pre m t read v c = some u) :
    (Legal m t P u.2 ∧ Q u.1.2) ∧ step m t read u = some v ∧ (tour m t read).idx u.2 = c := by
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
    cases l <;> simp_all [tour, control, index]
  | motion a =>
    change P a at hv
    by_cases hmark : m.mark a = true
    · have hca : c = .attach := by simpa [tour, control, hmark] using hc
      subst c
      have hu : ((word, y), Node.score a .done) = u := by simpa [pre, hmark] using he
      subst u
      exact ⟨⟨⟨hv, hmark, trivial⟩, hq⟩, rfl, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (by simpa [tour, control, hmark] using hc)
      have hep : (m.pre (y, a) i).map (fun (z, l) => ((word, z), Node.motion l)) =
          some u := by simpa [pre, hmark] using he
      obtain ⟨⟨z, l⟩, hp, rfl⟩ := Option.map_eq_some_iff.mp hep
      obtain ⟨hs, hidx⟩ := ht.step_eq hv hq hi hp
      exact ⟨ht.pre_legal hv hq hi hp, by simp [step, hs], congrArg Candidate.motion hidx⟩

private theorem step_spec {P : κ → Prop} {Q : S → Prop} (ht : m.Sound P Q)
    {u v : (ℕ × S) × Node κ} (hu : Legal m t P u.2) (hq : Q u.1.2)
    (he : step m t read u = some v) :
    (Legal m t P v.2 ∧ Q v.1.2) ∧
      (tour m t read).idx u.2 ∈ (tour m t read).cands v.2 ∧
      pre m t read v ((tour m t read).idx u.2) = some u := by
  rcases u with ⟨⟨word, x⟩, a⟩
  cases a with
  | score a k =>
    by_cases hk : k = .done
    · subst k
      obtain rfl := Option.some.inj he
      exact ⟨⟨hu.1, hq⟩, by simp [tour, control, index, pre, hu.2.1]⟩
    · have hh : ((ScoreWordTour.tour t (read a)).step ((word, x), k)).map
          (fun (z, l) => (z, Node.score a l)) = some v := by
        cases k <;> simp_all [step]
      obtain ⟨⟨z, l⟩, hs, rfl⟩ := Option.map_eq_some_iff.mp hh
      have hsound := ScoreWordTour.sound t (read a)
      obtain ⟨hi, hp⟩ := hsound.pre_eq hu.2.2 trivial hs
      have hl := (hsound.step_legal hu.2.2 trivial hs).1
      have hz := ScoreWordTour.step_cursor_eq hs
      have hj : (tour m t read).idx (.score a k) =
          .score ((ScoreWordTour.tour t (read a)).idx k) := by
        cases k <;> simp_all [tour, control, index]
      refine ⟨⟨⟨hu.1, hu.2.1, hl⟩, hz ▸ hq⟩, ?_, by simp [hj, pre, hp]⟩
      rw [hj]
      exact List.mem_map.mpr ⟨_, hi, rfl⟩
  | motion a =>
    change P a at hu
    obtain ⟨⟨z, l⟩, hs, rfl⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨hi, hp⟩ := ht.pre_eq hu hq hs
    have hn := marked_false_of_motion_step m ht hu hq hs
    refine ⟨ht.step_legal hu hq hs, ?_, by simp [tour, control, index, pre, hn, hp]⟩
    simp only [tour, control, index, hn, Bool.false_eq_true, ↓reduceIte]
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
      change (if m.mark k then [.attach] else (m.cands k).map Candidate.motion).Nodup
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
    · have hca : c = .attach := by simpa [tour, control, hm] using hc
      subst c
      have hv' : ((q, s), Node.score k .done) = v := by
        simpa [tour, pre, hm] using hv
      subst v
      exact Tour.Below.mono (tour m t read) (below_score m t read
        (ScoreWordTour.below t (read k) ((q, s), .done) trivial)) (by omega)
    · have hc' : c ∈ (m.cands k).map Candidate.motion := by simpa [tour, control, hm] using hc
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc'
      have hep : (m.pre (s, k) i).map (fun (z, l) => ((q, z), Node.motion l)) =
          some v := by simpa [tour, pre, hm] using hv
      obtain ⟨⟨z, l⟩, hp, rfl⟩ := Option.map_eq_some_iff.mp hep
      exact ih ((hu.resolve_left hm) i hi (z, l) hp)

section Tally

open Turing.MultiTapeTM.ComputableInSpace

variable {Par : Type} {encP : Par ↪ List Bool} {encK : κ ↪ List Bool} {encI : ι ↪ List Bool}

private def tallyStart (cap : Par → ℕ) (target : Par → κ) (p : Par) :
    Tour.Frame (Node κ) (Candidate ι) :=
  ⟨.tally, cap p + 1, 0, .motion (target p), .enter⟩

private theorem tallyStart_inSpace {cap : Par → ℕ} {target : Par → κ}
    (hcap : ComputableInSpace cap encP encNat fun p => (encP p).length)
    (htarget : ComputableInSpace target encP encK fun p => (encP p).length) :
    ComputableInSpace (tallyStart (ι := ι) cap target) encP (encFrame encK encI)
      fun p => (encP p).length := by
  have hn : ComputableInSpace (fun p => Node.motion (target p))
      encP (encNode κ encK) (fun p => (encP p).length) :=
    (encNode_motion_inSpace κ encK htarget).weaken ⟨3, fun _ => by dsimp; omega⟩
  exact Tour.encFrame_mk_budget (encNode κ encK) (encCandidate ι encI)
    (budget_const Tour.Phase.tally) (budget_natSucc hcap) (budget_const 0) hn
    (budget_const Tour.Sub.enter)

variable [DecidableEq ι] (motion : Par → Tour S κ ι φ β) (readAt : Par → κ → S → ℕ → Dig)
    (place cap : Par → ℕ) (P : Par → κ → Prop) (target : Par → κ)
    (hcap : ComputableInSpace cap encP encNat fun p => (encP p).length)
    (htarget : ComputableInSpace target encP encK fun p => (encP p).length)
    (hview : ComputableInSpace
      (fun (p, f, o) => (tour (motion p) (place p) (readAt p)).act (cap p) f o)
      (Tour.encViewInput encP (encFrame encK encI) (encAnswer encK))
      (Tour.encViewOutput (encFrame encK encI) (encRequest κ ι encK encI) (encAnswer encK))
      fun x => (Tour.encViewInput encP (encFrame encK encI) (encAnswer encK) x).length)

/-- Start the composed tally at the motion target with no saved candidate or reply. The
indexed machine supplies the view certificate, and a containing evaluator handles requests. -/
noncomputable def tallyProc :
    RawProc encP (encRequest κ ι encK encI) (encAnswer encK) (encAnswer encK) :=
  Tour.Control.rawProc (fun p => (tour (motion p) (place p) (readAt p)).toControl)
    (fun p => Legal (motion p) (place p) (P p)) cap (tallyStart cap target)
    (tallyStart_inSpace (encI := encI) hcap htarget) hview

/-- The composed tally saturates at the cap and restores the rounded word and target
cursor. The termination certificate applies to the actual motion sink. -/
theorem tallyProc_runsTo {p : Par} {Q : S → Prop} {motionReply : φ → S → β × S}
    {h W word : ℕ} {y : S}
    (hs : (motion p).Sound (P p) Q) (ho : (motion p).Oracle (P p) Q motionReply)
    (hp : P p (target p)) (hy : Q y) (hb : (motion p).Below h (y, target p))
    (hz : (motion p).step (y, target p) = none)
    (hframe : ∀ f, (tour (motion p) (place p) (readAt p)).toControl.Legal
      (Legal (motion p) (place p) (P p)) (cap p) f → (encFrame encK encI f).length ≤ W) :
    let proc := tallyProc motion readAt place cap P target hcap htarget hview
    let scored := tour (motion p) (place p) (readAt p)
    proc.RunsTo p (reply (motion p) (place p) (readAt p) motionReply)
      (proc.start p, none) (word, y)
      (some (.inl (min (cap p) (scored.marks true (h + (2 * (place p + 5) + 2))
        ((word, y), .motion (target p))).length)), (word, y)) := by
  have hh := below_motion (motion p) (place p) (readAt p) (q := word) hb
  have hstop : (tour (motion p) (place p) (readAt p)).step
      ((word, y), .motion (target p)) = none := by simp [tour, step, hz]
  have hrun := Tour.Oracle.runsTo_tally
    (tour := fun u => tour (motion u) (place u) (readAt u))
    (P := fun u => Legal (motion u) (place u) (P u)) (Q := fun s : ℕ × S => Q s.2)
    (hstart := tallyStart_inSpace (encI := encI) hcap htarget) (hview := hview)
    (oracle (motion p) (place p) (readAt p) ho) hframe
    (sound (motion p) (place p) (readAt p) hs) (show Legal (motion p) (place p) (P p)
      (.motion (target p)) from hp) (show Q ((word, y) : ℕ × S).2 from hy) hh hstop none
  exact hrun

end Tally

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

open Classical Finset in
/-- Count a rounded bucket by projecting marked terminal starts to their sources. Each
source in the bucket has one accepted start, and the word is read from the same
signed-digit stream at the start and at its source. -/
theorem marks_sourceBucket_length {S κ ι φ β X I : Type} [Finite I]
    (m : Tour S κ ι φ β) (t : ℕ) (read : κ → S → ℕ → Dig)
    {P : κ → Prop} {Q : S → Prop} (ht : m.Sound P Q)
    {h q : ℕ} {y : S} {k : κ} (hk : P k) (hy : Q y) (hb : m.Below h (y, k))
    (sources : Finset X) (accepts : X → I → Prop) (cursor : X ↪ S) (start : I ↪ κ)
    (digits : X → ℕ → Dig)
    (hreach : ∀ s a, P a ∧ Q s ∧ m.mark a = true ∧ m.Reach (s, a) (y, k) ↔
      ∃ x ∈ sources, ∃ i, s = cursor x ∧ a = start i ∧ accepts x i)
    (hread : ∀ x i, x ∈ sources → accepts x i → read (start i) (cursor x) = digits x)
    (hunique : ∀ x ∈ sources, scoreWord (digits x) t = q → ∃! i, accepts x i)
    (forward : Bool) :
    ((tour m t read).marks forward (h + (2 * (t + 5) + 2)) ((q, y), .motion k)).length =
      (sources.filter fun x => scoreWord (digits x) t = q).card := by
  let _ : Fintype I := Fintype.ofFinite I
  let ports := (sources ×ˢ (univ : Finset I)).filter fun z => accepts z.1 z.2
  let embed := cursor.prodMap start
  have hm (s : S) (a : κ) : (s, a) ∈ ports.map embed ↔
      P a ∧ Q s ∧ m.mark a = true ∧ m.Reach (s, a) (y, k) := by
    rw [hreach, mem_map]
    constructor
    · rintro ⟨⟨x, i⟩, hz, he⟩
      change (cursor x, start i) = (s, a) at he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      obtain ⟨hsrc, hp⟩ := mem_filter.mp hz
      exact ⟨x, (mem_product.mp hsrc).1, i, rfl, rfl, hp⟩
    · rintro ⟨x, hx, i, rfl, rfl, hi⟩
      exact ⟨(x, i), mem_filter.mpr ⟨mem_product.mpr ⟨hx, mem_univ i⟩, hi⟩, rfl⟩
  rw [marks_motion_length m t read ht hk hy hb _ hm, filter_map, card_map]
  have he : (ports.filter fun z => scoreWord (read (start z.2) (cursor z.1)) t = q) =
      ports.filter (fun z => scoreWord (digits z.1) t = q) := by
    refine filter_congr fun z hz => ?_
    obtain ⟨hs, hp⟩ := mem_filter.mp hz
    rw [hread z.1 z.2 (mem_product.mp hs).1 hp]
  change (ports.filter fun z => scoreWord (read (start z.2) (cursor z.1)) t = q).card = _
  rw [he]
  refine card_bij (fun z _ => z.1) ?_ ?_ ?_
  · intro z hz
    obtain ⟨hport, hword⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp hport).1).1, hword⟩
  · rintro ⟨x, i⟩ hi ⟨x', i'⟩ hi' hxx
    change x = x' at hxx
    subst x'
    obtain ⟨hp, hw⟩ := mem_filter.mp hi
    obtain ⟨hs, ha⟩ := mem_filter.mp hp
    obtain ⟨_, _, huni⟩ := hunique x (mem_product.mp hs).1 hw
    exact congrArg (Prod.mk x) ((huni i ha).trans
      (huni i' (mem_filter.mp (mem_filter.mp hi').1).2).symm)
  · intro x hx
    obtain ⟨hm, hw⟩ := mem_filter.mp hx
    obtain ⟨i, hi, -⟩ := hunique x hm hw
    exact ⟨(x, i), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hm, mem_univ i⟩, hi⟩, hw⟩,
      rfl⟩

end Cslib.StreamArithmetic.ScoreTerminalTour
