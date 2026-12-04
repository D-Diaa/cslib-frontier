/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FrameRecursion
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.RawProc
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Inductive
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Foundations.Data.List.Fold
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Flatten

/-!
# Tours of the predecessors of a state

A deterministic program on states of which some are *starts*. The states from which the program
reaches a state `y` form a tree, which a search traverses with one state and one candidate index,
since a state determines its successor and its index among the predecessors. A start is identified
by the position, among the starts of the tree of its last state, at which the search meets it. So a
run of the program is undone without a copy of the start. Searching a tree in this way is from
[Cook and McKenzie][CookMcKenzie1987].

Here a step of the program and the test of a candidate are calls of a recursion
(`Turing.MultiTapeTM.Runs`) that act on a state which is not saved. Both directions of the move
from a start to the last state are runs of that recursion, with one small frame. A frame holds the
part of the state that is not shared, a candidate, two counters and a phase.

## Main definitions

* `Turing.MultiTapeTM.Tour.marks`: the starts in the tree of a state, in search order.
* `Turing.MultiTapeTM.Tour.Control.act`: one step of the search.
* `Turing.MultiTapeTM.Tour.Control.actWithCandidates`: control with supplied candidate operations.
* `Turing.MultiTapeTM.Tour.subCases_inSpace`: bounded dispatch on a frame’s control point.
* `Turing.MultiTapeTM.Tour.Control.rawProc`: the search as a raw procedure.
* `Turing.MultiTapeTM.Tour.Oracle`: how the answers realize the tour's graph.

## Main results

* `Turing.MultiTapeTM.Tour.Realized.runs_up` and `Turing.MultiTapeTM.Tour.Realized.runs_down`:
  the searches as recursive runs.
* `Turing.MultiTapeTM.Tour.Control.Legal.length_encFrame_le`: the size of an encoded frame.
* `Turing.MultiTapeTM.Tour.Oracle.runsTo_up`, `Turing.MultiTapeTM.Tour.Oracle.runsTo_down`
  and `Turing.MultiTapeTM.Tour.Oracle.runsTo_down_none`: the searches with oracle answers.
* `Turing.MultiTapeTM.Tour.Oracle.runsTo_tally`: a saturated count restores the last state.
* `Turing.MultiTapeTM.Tour.Sound.marks_chain`: the later marks split along the forward path.

## References

* [S. A. Cook, P. McKenzie, *Problems complete for deterministic logarithmic
  space*][CookMcKenzie1987]
-/

public section

namespace Turing.MultiTapeTM

open CallStack

/-! ### Segments of a search -/

section Seg

variable {X C : Type} (R : C → C → Prop) (N : ℕ) (ex : ℕ → X → C)

/-- A search from the control `a` to the control `b` meets the list. Control carries the number of
elements that remain to be met, at most `N`, and the search stops at the last of them, in
control `ex 0`. -/
inductive Seg : (ℕ → C) → List X → (ℕ → C) → Prop
  /-- Nothing is met. -/
  | nil {a b : ℕ → C} : (∀ r, 0 < r → r ≤ N → R (a r) (b r)) → Seg a [] b
  /-- The first element is met. -/
  | cons {a b : ℕ → C} {x : X} {L : List X} : (∀ r < N, R (a (r + 1)) (ex r x)) →
    Seg (fun r => ex r x) L b → Seg a (x :: L) b

variable {R N ex}

theorem Seg.append (htrans : ∀ x y z, R x y → R y z → R x z) {a b c : ℕ → C} {L L' : List X}
    (h : Seg R N ex a L b) (h' : Seg R N ex b L' c) : Seg R N ex a (L ++ L') c := by
  induction h with
  | nil hab =>
    cases h' with
    | nil hbc => exact .nil fun r hr hN => htrans _ _ _ (hab r hr hN) (hbc r hr hN)
    | cons hbx hx => exact .cons (fun r hN => htrans _ _ _ (hab _ (by omega) hN) (hbx r hN)) hx
  | cons hax _ ih => exact .cons hax (ih h')

theorem Seg.finish (htrans : ∀ x y z, R x y → R y z → R x z) {a b : ℕ → C} {L : List X}
    (h : Seg R N ex a L b) {r : ℕ} (hr : L.length < r) (hN : r ≤ N) :
    R (a r) (b (r - L.length)) := by
  induction h generalizing r with
  | nil hab => exact hab r (by simpa using hr) hN
  | cons hax _ ih =>
    rw [List.length_cons] at hr ⊢
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ r by omega)
    rw [Nat.add_sub_add_right]
    exact htrans _ _ _ (hax r (by omega)) (ih (by omega) (by omega))

theorem Seg.split (htrans : ∀ x y z, R x y → R y z → R x z) {a b : ℕ → C} {u v : List X} {x : X}
    (h : Seg R N ex a (u ++ x :: v) b) :
    (∀ r, u.length + 1 + r ≤ N → R (a (u.length + 1 + r)) (ex r x)) ∧
      Seg R N ex (fun r => ex r x) v b := by
  induction u generalizing a with
  | nil =>
    cases h with
    | cons hax hx => exact ⟨fun r hN => by
        rw [List.length_nil] at hN ⊢
        simpa [Nat.add_comm] using hax r (by omega), hx⟩
  | cons w u ih =>
    cases h with
    | cons hax hx =>
      obtain ⟨h₁, h₂⟩ := ih hx
      refine ⟨fun r hN => ?_, h₂⟩
      rw [List.length_cons] at hN ⊢
      refine htrans _ _ _ ?_ (h₁ r (by omega))
      rw [show u.length + 1 + 1 + r = u.length + 1 + r + 1 by omega]
      exact hax _ (by omega)

end Seg

/-- The control data read by a predecessor tour. Edges are queried through requests and answers. -/
structure Tour.Control (κ ι φ β : Type) where
  /-- The candidate indices at a node. -/
  cands : κ → List ι
  /-- The index of a state among the predecessors of the next one. -/
  idx : κ → ι
  /-- The starts. -/
  mark : κ → Bool
  /-- The nodes at which a run may end. -/
  final : κ → Bool
  /-- The search reports a failure, the position of a start, or a start. -/
  out : Option (ℕ ⊕ κ) → β
  /-- A call that does nothing. -/
  nop : φ
  /-- The call for a candidate. -/
  ask : κ → ι → φ
  /-- The predecessor by the answer. -/
  got : κ → ι → Option β → Option κ
  /-- The call for a step. -/
  askUp : κ → φ
  /-- The next node by the answer. -/
  gotUp : κ → Option β → Option κ

/-- Extract a returned node, allowing an absent answer, a rejected move, or a count. -/
@[expose] def Tour.answerNode {κ : Type} (r : Option (Option (ℕ ⊕ κ))) : Option κ :=
  r.join.bind fun x => x.elim (fun _ => none) some

/-- A deterministic program on a shared state and a node, paired with the control for traversing
its predecessors. -/
structure Tour (σ κ ι φ β : Type) extends Tour.Control κ ι φ β where
  /-- The next state. -/
  step : σ × κ → Option (σ × κ)
  /-- The predecessor with a given index. -/
  pre : σ × κ → ι → Option (σ × κ)

namespace Tour

/-- The phases of a search: to the end and, if too many starts are met, back; counting the starts
and, if there are too many, back; and back to a start. The flag marks the move to a start. -/
inductive Phase
  /-- From a start to the last state. -/
  | out
  /-- Back to the start. -/
  | outBack
  /-- Count the starts. -/
  | chk (b : Bool)
  /-- Back to the last state. -/
  | chkBack (b : Bool)
  /-- From the last state to a start. -/
  | back (b : Bool)
  /-- Count the starts and return to the last state. -/
  | tally
  /-- Return to the last state after the tally exceeded the cap. -/
  | tallyBack

/-- Sum tags for the phases in declaration order, followed by the flag when present. -/
enc_inductive encPhase : Phase where
  | out
  | outBack
  | chk : encBool
  | chkBack : encBool
  | back : encBool
  | tally
  | tallyBack

attribute [nolint defsWithUnderscore] encPhase_toSum encPhase_elim

private theorem length_encPhase_le (p : Phase) : (encPhase p).length ≤ 7 := by
  cases p <;> simp [encPhase_apply, encPhase_toSum, encBool_apply, encUnit]

/-- The direction of the search in a phase. -/
@[expose] def Phase.fwd : Phase → Bool
  | out => true
  | outBack => false
  | chk _ => false
  | chkBack _ => true
  | back _ => false
  | tally => false
  | tallyBack => true

/-- The point of the search at a node. -/
inductive Sub (ι : Type)
  /-- The node is entered. -/
  | enter
  /-- A candidate is called. -/
  | ask (i : ι)
  /-- A candidate has been called. -/
  | got (i : ι)
  /-- The subtree of the node has been searched. -/
  | exit
  /-- The step from the node has been called. -/
  | up

/-- Three control points have no payload. The other two carry a candidate. -/
private def Sub.control {ι : Type} : Sub ι ≃ Option Bool ⊕ (Bool × ι) where
  toFun
    | .enter => .inl none
    | .exit => .inl (some false)
    | .up => .inl (some true)
    | .ask i => .inr (false, i)
    | .got i => .inr (true, i)
  invFun
    | .inl none => .enter
    | .inl (some false) => .exit
    | .inl (some true) => .up
    | .inr (false, i) => .ask i
    | .inr (true, i) => .got i
  left_inv := by rintro (_ | _ | _ | _ | _) <;> rfl
  right_inv := by
    rintro ((_ | (_ | _)) | ⟨_ | _, i⟩) <;> rfl

/-- A sum tag, then either an optional Boolean for enter, exit and up, or a framed Boolean
for ask and got followed by the candidate word. -/
def encSub {ι : Type} (encI : ι ↪ List Bool) : Sub ι ↪ List Bool :=
  Sub.control.toEmbedding.trans (encSum (encOption encBool) (encPair encBool encI))

open ComputableInSpace in
/-- Encode a candidate with its ask or resume flag in the caller's workspace. -/
theorem budget_subCandidate {α ι : Type} {encA : α ↪ List Bool} {encI : ι ↪ List Bool}
    {f : α → ι} {b : α → Bool} {S : α → ℕ} (hb : ComputableInSpace b encA encBool S)
    (hi : ComputableInSpace f encA encI S) :
    ComputableInSpace (fun x => if b x then Sub.got (f x) else Sub.ask (f x))
      encA (encSub encI) S :=
  (budget_sumInr (encB := encOption encBool) (budget_prod hb hi)).of_enc_eq fun x => by
    cases b x <;> rfl

open ComputableInSpace in
/-- Dispatch on the control tag, passing the candidate only to the ask and resume cases. -/
theorem subCases_inSpace {α ι β : Type} {encA : α ↪ List Bool} {encI : ι ↪ List Bool}
    {encB : β ↪ List Bool} {enter exit up : α → β} {ask got : α × ι → β}
    (henter : ComputableInSpace enter encA encB fun a => (encA a).length)
    (hexit : ComputableInSpace exit encA encB fun a => (encA a).length)
    (hup : ComputableInSpace up encA encB fun a => (encA a).length)
    (hask : ComputableInSpace ask (encPair encA encI) encB fun a => (encPair encA encI a).length)
    (hgot : ComputableInSpace got (encPair encA encI) encB fun a => (encPair encA encI a).length) :
    ComputableInSpace (fun (a, s) => match s with
      | Sub.enter => enter a
      | .exit => exit a
      | .up => up a
      | .ask i => ask (a, i)
      | .got i => got (a, i))
      (encPair encA (encSub encI)) encB fun a => (encPair encA (encSub encI) a).length := by
  have hp := fst encA encBool
  have hplain := optionElimSnd henter (budget_ite (snd encA encBool) (budget_comp_linear hup hp)
    (budget_comp_linear hexit hp))
  have hargs := fst encA (encPair encBool encI)
  have hc := snd encA (encPair encBool encI)
  have hinput := budget_prod hargs hc.snd'
  have hquery := budget_ite hc.fst' (budget_comp_linear hgot hinput)
    (budget_comp_linear hask hinput)
  exact ((sumElimSnd hplain hquery).of_encIn_eq
    (fun x : α × Sub ι => (x.1, Sub.control x.2)) (fun _ => rfl)).of_enc_eq
      fun (a, s) => by cases s <;> rfl

private theorem length_encSub_le {ι : Type} (encI : ι ↪ List Bool) (s : Sub ι) (I : ℕ)
    (hi : ∀ i, s = .ask i ∨ s = .got i → (encI i).length ≤ I) :
    (encSub encI s).length ≤ 4 + I := by
  cases s with
  | enter | exit | up => simp [encSub, Sub.control, encBool_apply]; omega
  | ask i =>
    have := hi i (.inl rfl)
    simp [encSub, Sub.control, encBool_apply]
    omega
  | got i =>
    have := hi i (.inr rfl)
    simp [encSub, Sub.control, encBool_apply]
    omega

/-- A frame of the search. -/
structure Frame (κ ι : Type) where
  /-- The phase. -/
  ph : Phase
  /-- The number of starts that remain to be met. -/
  ctr : ℕ
  /-- The position of the start. -/
  tok : ℕ
  /-- The node. -/
  node : κ
  /-- The point of the search. -/
  sub : Sub ι

section
variable {κ ι : Type}

/-- Frame the phase, binary counter, binary position and node; end with the control point. -/
enc_structure encFrame (encK : κ ↪ List Bool) (encI : ι ↪ List Bool) : Frame κ ι where
  ph : encPhase, ctr : encNat, tok : encNat, node : encK, sub : (encSub encI)

end

section Control

variable {κ ι φ β : Type} (t : Control κ ι φ β)

/-- The candidates in the order of the search. -/
@[expose] def Control.order (b : Bool) (k : κ) : List ι :=
  if b then t.cands k else (t.cands k).reverse

/-- The point of the search with the candidates `l` left. -/
@[expose] def go : List ι → Sub ι
  | [] => .exit
  | i :: _ => .ask i

/-- The candidates after `i`. -/
@[expose] def after [DecidableEq ι] (i : ι) : List ι → List ι
  | [] => []
  | j :: l => if j = i then l else after i l

theorem after_append [DecidableEq ι] {i : ι} {u v : List ι} (h : i ∉ u) :
    after i (u ++ i :: v) = v := by
  induction u with
  | nil => simp [after]
  | cons j u ih =>
    rw [List.mem_cons, not_or] at h
    simp [after, Ne.symm h.1, ih h.2]

/-- Change the type of the current candidate, preserving the phase. -/
@[expose] def mapSub {I J : Type} (f : I → J) : Tour.Sub I → Tour.Sub J
  | .enter => .enter
  | .ask i => .ask (f i)
  | .got i => .got (f i)
  | .exit => .exit
  | .up => .up

/-- Mapping the next candidate commutes with selecting it. -/
theorem go_map {I J : Type} (f : I → J) (l : List I) :
    Tour.go (l.map f) = mapSub f (Tour.go l) := by
  cases l <;> rfl

/-- An injective change of candidate names preserves the ordered suffix. -/
theorem after_map {I J : Type} [DecidableEq I] [DecidableEq J] {f : I → J}
    (hf : Function.Injective f) (i : I) (l : List I) :
    Tour.after (f i) (l.map f) = (Tour.after i l).map f := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have he : f j = f i ↔ j = i := hf.eq_iff
    by_cases h : j = i <;> simp [Tour.after, he, ih, h]

/-- Searching an appended list uses the first part that contains the sought candidate. -/
theorem after_append_eq [DecidableEq ι] (i : ι) (l r : List ι) :
    after i (l ++ r) = if i ∈ l then after i l ++ r else after i r := by
  induction l with
  | nil => simp
  | cons j l ih =>
    by_cases h : j = i
    · subst j
      simp [after]
    · simp [after, h, Ne.symm h, ih]

/-- Resume within a block and then visit the remaining blocks. The projected
candidate uniquely identifies the block in which to resume. -/
theorem after_flatMap_block {I J : Type} [DecidableEq I] [DecidableEq J]
    {f : I → List J} {l : List I} {i : I} {j : J}
    (hi : i ∈ l) (hj : j ∈ f i) (block : ∀ k, j ∈ f k → k = i) :
    after j (l.flatMap f) = after j (f i) ++ (after i l).flatMap f := by
  induction l with
  | nil => cases hi
  | cons k l ih =>
    rw [List.flatMap_cons, after_append_eq]
    by_cases h : k = i
    · subst k
      simp [hj, after]
    · have hskip : j ∉ f k := fun hmem => h (block k hmem)
      have htail : i ∈ l := (List.mem_cons.mp hi).resolve_left (Ne.symm h)
      simpa only [hskip, h, ↓reduceIte, after] using ih htail

/-- Select the candidate at a bounded index, or finish enumerating the candidates. -/
@[expose] def atOrExit {ι : Type} (count : ℕ) (f : ℕ → ι) (i : ℕ) : Tour.Sub ι :=
  if i < count then .ask (f i) else .exit

/-- Start a forward traversal of a numbered candidate list. -/
theorem go_map_range {ι : Type} (f : ℕ → ι) (n : ℕ) :
    Tour.go ((List.range n).map f) = atOrExit n f 0 := by
  cases n with
  | zero => rfl
  | succ n => simp [List.range_succ_eq_map, Tour.go, atOrExit]

/-- Start a backward traversal at the last numbered candidate. -/
theorem go_reverse_map_range {ι : Type} (f : ℕ → ι) (n : ℕ) :
    Tour.go (((List.range n).map f).reverse) = atOrExit n f (n - 1) := by
  cases n with
  | zero => rfl
  | succ n => simp [List.range_succ, Tour.go, atOrExit]

/-- Advance by one index in the chosen direction when numbered candidates are distinct. -/
theorem go_after_map_range {ι : Type} [DecidableEq ι] (f : ℕ → ι)
    {i n : ℕ} (hf : ∀ a < n, ∀ b < n, f a = f b → a = b)
    (hi : i < n) (forward : Bool) :
    Tour.go (Tour.after (f i) (if forward then (List.range n).map f
        else ((List.range n).map f).reverse)) =
      if forward then atOrExit n f (i + 1)
      else if 0 < i then .ask (f (i - 1)) else .exit := by
  let rest := n - (i + 1)
  let leading := (List.range i).map f
  let suffix := (List.range rest).map (fun j => f (i + 1 + j))
  have hn : n = i + 1 + rest := by omega
  have hs : (List.range n).map f = leading ++ f i :: suffix := by
    rw [hn, List.range_add, List.map_append, List.range_succ, List.map_append, List.map_map]
    simp [leading, suffix]
  cases forward
  · have hnot : f i ∉ suffix.reverse := by
      rw [List.mem_reverse]
      rintro h
      obtain ⟨j, hj, he⟩ := List.mem_map.mp h
      have hj' := List.mem_range.mp hj
      have := hf _ (by omega) i hi he
      omega
    have hr : ((List.range n).map f).reverse = suffix.reverse ++ f i :: leading.reverse := by
      rw [hs, List.reverse_append, List.reverse_cons, List.append_assoc]
      rfl
    simp only [Bool.false_eq_true, ↓reduceIte, hr, Tour.after_append hnot, leading]
    rw [go_reverse_map_range]
    cases i <;> simp [atOrExit]
  · have hnot : f i ∉ leading := by
      rintro h
      obtain ⟨j, hj, he⟩ := List.mem_map.mp h
      have hj' := List.mem_range.mp hj
      exact hj'.ne (hf j (hj'.trans hi) i hi he)
    simp only [↓reduceIte, hs, Tour.after_append hnot, suffix]
    rw [go_map_range]
    by_cases h : i + 1 < n
    · have hrest : 0 < rest := by omega
      simp [atOrExit, h, hrest]
    · have hrest : rest = 0 := by omega
      simp [atOrExit, h, hrest]

/-- There are no later candidates when the requested index is absent. -/
theorem after_of_not_mem {ι : Type} [DecidableEq ι] {i : ι} {l : List ι}
    (h : i ∉ l) : Tour.after i l = [] := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.mem_cons, not_or] at h
    simpa [Tour.after, Ne.symm h.1] using ih h.2

/-- The end of a walk at a start: resume in a new frame, or return. -/
@[expose] def Control.stop (K : ℕ) (f : Frame κ ι) : Frame κ ι ⊕ β :=
  match f.ph with
  | .out => .inl { f with ph := .outBack, ctr := K + 1 }
  | .chk b => .inl { f with ph := .chkBack b, ctr := K + 1 }
  | .tally => .inl { f with ph := .tallyBack, ctr := K + 1 }
  | .back true => .inr (t.out (some (.inr f.node)))
  | _ => .inr (t.out none)

/-- The end of a walk at a last state: resume in a new frame, or return. -/
@[expose] def Control.finish (K : ℕ) (f : Frame κ ι) : Frame κ ι ⊕ β :=
  match f.ph with
  | .out => .inl { f with ph := .chk false, ctr := K + 1, tok := K + 1 - f.ctr, sub := .enter }
  | .chk false =>
    if t.final f.node then .inr (t.out (some (.inl f.tok)))
    else .inl { f with ph := .back false, ctr := f.tok + 1, sub := .enter }
  | .chk true =>
    if f.tok + f.ctr < K + 1 then .inl { f with ph := .back true, ctr := f.tok + 1, sub := .enter }
    else .inr (t.out none)
  | .chkBack false => .inl { f with ph := .back false, ctr := f.tok + 1, sub := .enter }
  | .tally => .inr (t.out (some (.inl (K + 1 - f.ctr))))
  | .tallyBack => .inr (t.out (some (.inl K)))
  | _ => .inr (t.out none)

/-- A search step with caller-supplied operations for the first and next candidate in
each direction. These operations can compute an index without constructing the candidate list. -/
@[expose] def Control.actWithCandidates (first : Bool → κ → Sub ι) (next : Bool → κ → ι → Sub ι)
    (K : ℕ) (f : Frame κ ι) (o : Option β) : (Frame κ ι × φ) ⊕ β :=
  match f.sub with
  | .enter =>
    if t.mark f.node then .inl ({ f with ctr := f.ctr - 1, sub := .exit }, t.nop)
    else .inl ({ f with sub := first f.ph.fwd f.node }, t.nop)
  | .ask i => .inl ({ f with sub := .got i }, t.ask f.node i)
  | .got i =>
    match t.got f.node i o with
    | some k => .inl ({ f with node := k, sub := .enter }, t.nop)
    | none => .inl ({ f with sub := next f.ph.fwd f.node i }, t.nop)
  | .exit =>
    if f.ctr = 0 then (t.stop K f).map (·, t.nop) id
    else .inl ({ f with sub := .up }, t.askUp f.node)
  | .up =>
    match t.gotUp f.node o with
    | some k =>
      .inl ({ f with node := k, sub := next f.ph.fwd k (t.idx f.node) }, t.nop)
    | none => (t.finish K f).map (·, t.nop) id

/-- The search as the body of a recursion: a call and the frame that resumes, or a value. -/
@[expose] def Control.act [DecidableEq ι] (K : ℕ) (f : Frame κ ι) (o : Option β) :
    (Frame κ ι × φ) ⊕ β :=
  t.actWithCandidates (fun b k => go (t.order b k))
    (fun b k i => go (after i (t.order b k))) K f o

end Control

variable {σ κ ι φ β : Type} (t : Tour σ κ ι φ β)

/-! ### The starts in the tree of a state -/

/-- The starts in the tree of a state of height below `h`, in the order of the search. -/
@[expose] def marks (b : Bool) : ℕ → σ × κ → List (σ × κ)
  | 0, _ => []
  | h + 1, y => if t.mark y.2 then [y] else
      (t.toControl.order b y.2).flatMap fun i => (t.pre y i).elim [] (marks b h)

/-- The tree of a state has height below `h`. -/
@[expose] def Below : ℕ → σ × κ → Prop
  | 0, _ => False
  | h + 1, y => t.mark y.2 = true ∨ ∀ i ∈ t.cands y.2, ∀ x, t.pre y i = some x → Below h x

/-- A predecessor height certificate is valid at any larger height. -/
theorem Below.mono {l h : ℕ} {u : σ × κ} (hl : t.Below l u) (hh : l ≤ h) :
    t.Below h u := by
  induction l generalizing h u with
  | zero => exact hl.elim
  | succ l ih =>
    cases h with
    | zero => omega
    | succ h =>
      rcases hl with hm | hp
      · exact Or.inl hm
      · exact Or.inr fun i hi v hv => ih (hp i hi v hv) (by omega)

theorem marks_false (h : ℕ) (y : σ × κ) : t.marks false h y = (t.marks true h y).reverse := by
  induction h generalizing y with
  | zero => rfl
  | succ h ih =>
    by_cases hm : t.mark y.2
    · simp [marks, hm]
    · simp only [marks, hm, Bool.false_eq_true, ↓reduceIte, Control.order, List.reverse_flatMap]
      congr 1
      funext i
      rcases hx : t.pre y i with _ | x <;> simp [hx, ih]

/-- The program is deterministic, with the candidates as indices of the predecessors, on the states
with a legal node and a legal shared state. -/
structure Sound (P : κ → Prop) (Q : σ → Prop) : Prop where
  /-- A legal predecessor is undone by a step. -/
  step_eq {y x : σ × κ} {i : ι} : P y.2 → Q y.1 → i ∈ t.cands y.2 → t.pre y i = some x →
    t.step x = some y ∧ t.idx x.2 = i
  /-- A legal step is undone by a candidate. -/
  pre_eq {y x : σ × κ} : P x.2 → Q x.1 → t.step x = some y →
    t.idx x.2 ∈ t.cands y.2 ∧ t.pre y (t.idx x.2) = some x
  /-- Predecessors are legal. -/
  pre_legal {y x : σ × κ} {i : ι} : P y.2 → Q y.1 → i ∈ t.cands y.2 → t.pre y i = some x →
    P x.2 ∧ Q x.1
  /-- Steps are legal. -/
  step_legal {y x : σ × κ} : P x.2 → Q x.1 → t.step x = some y → P y.2 ∧ Q y.1
  /-- Candidates are distinct. -/
  nodup (k : κ) : (t.cands k).Nodup
  /-- Starts have no predecessors. -/
  mark_cands {k : κ} : t.mark k = true → t.cands k = []

/-- Keep the edge out of a state only when that state passes the guard. The inverse
tests the recovered predecessor, so both directions keep the same edges. -/
@[expose] def guardSteps (accept : σ × κ → Bool) : Tour σ κ ι φ β where
  toControl := t.toControl
  step x := if accept x then t.step x else none
  pre y i := (t.pre y i).filter accept

/-- An unrestricted guard leaves the tour intact. -/
@[simp] theorem guardSteps_true : t.guardSteps (fun _ => true) = t := by
  cases t with
  | mk control step pre =>
    have hp : (fun y i => (pre y i).filter (fun _ => true)) = pre := by
      funext y i
      cases pre y i <;> rfl
    simp [guardSteps, hp]

/-- Consecutive guards check both predicates on the same predecessor. -/
theorem guardSteps_guardSteps (accept keep : σ × κ → Bool) :
    (t.guardSteps accept).guardSteps keep = t.guardSteps (fun x => accept x && keep x) := by
  cases t
  simp only [guardSteps, mk.injEq, true_and, Option.filter_filter]
  exact ⟨funext (fun x => by cases accept x <;> cases keep x <;> rfl), trivial⟩

/-- Apply an exposure test only at marked starts. The predecessor index and the other
edges are shared with the underlying tour. -/
@[expose] def guardMarks (exposed : σ × κ → Bool) : Tour σ κ ι φ β :=
  t.guardSteps fun x => !t.mark x.2 || exposed x

/-- At an enclosed root the guarded traversal visits the exposed starts in their original
order. A rejected predecessor is itself a marked start, so removing its edge drops
exactly that start. -/
theorem marks_guardMarks (exposed : σ × κ → Bool) (b : Bool) (h : ℕ) (y : σ × κ)
    (hy : (!t.mark y.2 || exposed y) = true) :
    (t.guardMarks exposed).marks b h y = (t.marks b h y).filter exposed := by
  induction h generalizing y with
  | zero => rfl
  | succ h ih =>
    cases hm : t.mark y.2 with
    | true =>
      have he : exposed y = true := by simpa [hm] using hy
      simp [guardMarks, guardSteps, marks, hm, he]
    | false =>
      simp only [marks, guardMarks, guardSteps, hm, Bool.false_eq_true, ↓reduceIte,
        List.filter_flatMap]
      congr 1
      funext i
      cases hp : t.pre y i with
      | none => rfl
      | some x =>
        by_cases hx : (!t.mark x.2 || exposed x) = true
        · change ((some x).filter (fun z => !t.mark z.2 || exposed z)).elim []
            ((t.guardMarks exposed).marks b h) = _
          rw [Option.filter_some_pos (p := fun z => !t.mark z.2 || exposed z) hx]
          exact ih x hx
        · have hm' : t.mark x.2 = true := by
            cases ht : t.mark x.2 <;> simp_all
          have he : exposed x = false := by simpa [hm'] using hx
          cases h <;> simp [Option.filter, hm', he, marks]

/-- A guard on the predecessor preserves the original control's inverse laws. -/
theorem Sound.guardSteps {P : κ → Prop} {Q : σ → Prop} (ht : t.Sound P Q)
    (accept : σ × κ → Bool) : (t.guardSteps accept).Sound P Q where
  step_eq hy hq hi hp := by
    obtain ⟨hp, ha⟩ := Option.filter_eq_some_iff.mp hp
    obtain ⟨hs, he⟩ := ht.step_eq hy hq hi hp
    refine ⟨?_, he⟩
    change (if accept _ then t.step _ else none) = some _
    rw [ite_eq_left ha, hs]
  pre_eq hx hq hs := by
    change (if accept _ then t.step _ else none) = some _ at hs
    split at hs
    next ha =>
      obtain ⟨hi, hp⟩ := ht.pre_eq hx hq hs
      exact ⟨hi, Option.filter_eq_some_iff.mpr ⟨hp, ha⟩⟩
    next => contradiction
  pre_legal hy hq hi hp := ht.pre_legal hy hq hi (Option.filter_eq_some_iff.mp hp).1
  step_legal hx hq hs := by
    change (if accept _ then t.step _ else none) = some _ at hs
    split at hs
    · exact ht.step_legal hx hq hs
    · contradiction
  nodup := ht.nodup
  mark_cands := ht.mark_cands

/-- Every path in the guarded predecessor tree stays within the original height bound. -/
theorem Below.guardSteps (accept : σ × κ → Bool) {h : ℕ} {u : σ × κ}
    (hu : t.Below h u) : (t.guardSteps accept).Below h u := by
  induction h generalizing u with
  | zero => exact hu
  | succ h ih =>
    rcases hu with hm | hp
    · exact Or.inl hm
    · exact Or.inr fun i hi v hv => ih (hp i hi v (Option.filter_eq_some_iff.mp hv).1)

variable {t} {P : κ → Prop} {Q : σ → Prop}

theorem Control.mem_order {c : Control κ ι φ β} {b : Bool} {k : κ} {i : ι} :
    i ∈ c.order b k ↔ i ∈ c.cands k := by
  cases b <;> simp [Control.order]

theorem Sound.nodup_order (ht : t.Sound P Q) (b : Bool) (k : κ) :
    (t.toControl.order b k).Nodup := by
  cases b <;> simp [Control.order, ht.nodup k]

/-- The search of the tree of a state, from its elementary moves. -/
theorem Sound.seg {C : Type} {R : C → C → Prop} {N : ℕ} (hrefl : ∀ x, R x x)
    (htrans : ∀ x y z, R x y → R y z → R x z) (ht : t.Sound P Q) (b : Bool)
    (cf : ℕ → Sub ι → σ × κ → C)
    (hmark : ∀ y, ∀ r < N, P y.2 → Q y.1 → t.mark y.2 = true →
      R (cf (r + 1) .enter y) (cf r .exit y))
    (henter : ∀ y r, P y.2 → Q y.1 → 0 < r → r ≤ N → t.mark y.2 = false →
      R (cf r .enter y) (cf r (go (t.toControl.order b y.2)) y))
    (hnone : ∀ y r u i v, P y.2 → Q y.1 → 0 < r → r ≤ N → t.toControl.order b y.2 = u ++ i :: v →
      t.pre y i = none → R (cf r (.ask i) y) (cf r (go v) y))
    (hsome : ∀ y r i x, P y.2 → Q y.1 → 0 < r → r ≤ N → i ∈ t.cands y.2 → t.pre y i = some x →
      R (cf r (.ask i) y) (cf r .enter x))
    (hexit : ∀ y r u i v x, P y.2 → Q y.1 → 0 < r → r ≤ N → t.toControl.order b y.2 = u ++ i :: v →
      t.pre y i = some x → R (cf r .exit x) (cf r (go v) y))
    {h : ℕ} {y : σ × κ} (hP : P y.2) (hQ : Q y.1) (hb : t.Below h y) :
    Seg R N (fun r => cf r .exit) (fun r => cf r .enter y) (t.marks b h y)
      (fun r => cf r .exit y) := by
  induction h generalizing y with
  | zero => exact hb.elim
  | succ h ih =>
    by_cases hm : t.mark y.2 = true
    · simp only [marks, hm, ↓reduceIte]
      exact .cons (fun r hN => hmark y r hN hP hQ hm) (.nil fun _ _ _ => hrefl _)
    · have hpre : ∀ i ∈ t.cands y.2, ∀ x, t.pre y i = some x → t.Below h x := hb.resolve_left hm
      rw [Bool.not_eq_true] at hm
      simp only [marks, hm, Bool.false_eq_true, ↓reduceIte]
      have key : ∀ v u, t.toControl.order b y.2 = u ++ v → Seg R N (fun r => cf r .exit)
          (fun r => cf r (go v) y) (v.flatMap fun i => (t.pre y i).elim [] (t.marks b h))
          (fun r => cf r .exit y) := by
        intro v
        induction v with
        | nil => exact fun _ _ => .nil fun _ _ _ => hrefl _
        | cons i v ihv =>
          intro u hu
          have hrest := ihv (u ++ [i]) (by simp [hu])
          have hi : i ∈ t.cands y.2 := (Control.mem_order (b := b)).1 (by simp [hu])
          rw [List.flatMap_cons]
          refine Seg.append htrans (b := fun r => cf r (go v) y) ?_ hrest
          rcases hx : t.pre y i with _ | x
          · exact .nil fun r hr hN => hnone y r u i v hP hQ hr hN hu hx
          · obtain ⟨hP', hQ'⟩ := ht.pre_legal hP hQ hi hx
            have h₁ : Seg R N (fun r => cf r .exit) (fun r => cf r (go (i :: v)) y) []
                (fun r => cf r .enter x) := .nil fun r hr hN =>
              hsome y r i x hP hQ hr hN hi hx
            have h₂ : Seg R N (fun r => cf r .exit) (fun r => cf r .exit x) []
                (fun r => cf r (go v) y) := .nil fun r hr hN =>
              hexit y r u i v x hP hQ hr hN hu hx
            have := (h₁.append htrans (ih hP' hQ' (hpre i hi x hx))).append htrans h₂
            simpa using this
      have h₀ : Seg R N (fun r => cf r .exit) (fun r => cf r .enter y) []
        (fun r => cf r (go (t.toControl.order b y.2)) y) :=
      .nil fun r hr hN => henter y r hP hQ hr hN hm
      simpa using h₀.append htrans (key _ [] rfl)

/-- Once a height covers the predecessor tree, extra height leaves its ordered marks unchanged. -/
theorem Below.marks_eq {h H : ℕ} {y : σ × κ} (hb : t.Below h y) (hle : h ≤ H) (b : Bool) :
    t.marks b H y = t.marks b h y := by
  induction h generalizing H y with
  | zero => exact hb.elim
  | succ h ih =>
    cases H with
    | zero => omega
    | succ H =>
      by_cases marked : t.mark y.2 = true
      · simp only [marks, marked, ↓reduceIte]
      · simp only [marks, marked]
        apply List.flatMap_congr
        intro i hi
        cases hp : t.pre y i with
        | none => rfl
        | some x =>
          exact ih (hb.resolve_left marked i (Control.mem_order.mp hi) x hp) (by omega)

/-- A run of the program. -/
@[expose] def Reach (t : Tour σ κ ι φ β) : σ × κ → σ × κ → Prop :=
  Relation.ReflTransGen fun x y => t.step x = some y

theorem Sound.reach_legal (ht : t.Sound P Q) {x y : σ × κ} (h : t.Reach x y) (hP : P x.2)
    (hQ : Q x.1) : P y.2 ∧ Q y.1 := by
  induction h with
  | refl => exact ⟨hP, hQ⟩
  | tail _ hs ih => exact ht.step_legal ih.1 ih.2 hs

theorem Reach.total {x y z : σ × κ} (h : t.Reach x y) (h' : t.Reach x z) :
    t.Reach y z ∨ t.Reach z y :=
  Relation.ReflTransGen.total_of_right_unique
    (fun _ _ _ h₁ h₂ => Option.some.inj (h₁.symm.trans h₂)) h h'

/-- A run ends in at most one state. -/
theorem Reach.unique {x y z : σ × κ} (h : t.Reach x y) (h' : t.Reach x z) (hy : t.step y = none)
    (hz : t.step z = none) : y = z := by
  rcases h.total h' with h | h
  · rcases h.cases_head with h | ⟨w, hw, -⟩
    · exact h
    · simp [hy] at hw
  · rcases h.cases_head with h | ⟨w, hw, -⟩
    · exact h.symm
    · simp [hz] at hw

section LaterMarks

variable [DecidableEq ι]

/-- The ordered marks of predecessor branches after the edge from `x` to `y`. -/
@[expose] def laterMarks (t : Tour σ κ ι φ β) (h : ℕ) (x y : σ × κ) : List (σ × κ) :=
  (after (t.idx x.2) (t.order true y.2)).flatMap fun i => (t.pre y i).elim [] (t.marks true h)

omit [DecidableEq ι] in
private theorem Sound.below_of_step (ht : t.Sound P Q) {h : ℕ} {x y : σ × κ}
    (hP : P x.2) (hQ : Q x.1) (hs : t.step x = some y) (hb : t.Below h y) :
    t.Below h x := by
  cases h with
  | zero => exact hb.elim
  | succ h =>
    obtain ⟨hi, hp⟩ := ht.pre_eq hP hQ hs
    have hm : ¬ t.mark y.2 = true := fun hm => by simp [ht.mark_cands hm] at hi
    exact Tour.Below.mono t (hb.resolve_left hm _ hi _ hp) (Nat.le_succ h)

omit [DecidableEq ι] in
private theorem Sound.below_of_reach (ht : t.Sound P Q) {h : ℕ} {x y : σ × κ}
    (hP : P x.2) (hQ : Q x.1) (hr : t.Reach x y) (hb : t.Below h y) :
    t.Below h x := by
  induction hr with
  | refl => exact hb
  | @tail w z hw hs ih =>
    obtain ⟨hPw, hQw⟩ := ht.reach_legal hw hP hQ
    exact ih (ht.below_of_step hPw hQw hs hb)

/-- The marks visiting the predecessor `x` form one block, followed by the later branches. -/
theorem Sound.marks_step (ht : t.Sound P Q) {h : ℕ} {x y : σ × κ}
    (hP : P x.2) (hQ : Q x.1) (hs : t.step x = some y) (hb : t.Below h y) :
    ∃ before, t.marks true h y = before ++ t.marks true h x ++ t.laterMarks h x y := by
  obtain ⟨hi, hp⟩ := ht.pre_eq hP hQ hs
  have hm : ¬ t.mark y.2 = true := fun hm => by simp [ht.mark_cands hm] at hi
  obtain ⟨before, after, order⟩ := List.mem_iff_append.mp ((Control.mem_order (b := true)).mpr hi)
  have disjoint := ht.nodup_order true y.2
  rw [order, List.nodup_append] at disjoint
  have absent : t.idx x.2 ∉ before := fun hi =>
    disjoint.2.2 _ hi _ (List.mem_cons_self ..) rfl
  refine ⟨before.flatMap fun i => (t.pre y i).elim [] (t.marks true h), ?_⟩
  rw [← hb.marks_eq (Nat.le_succ h) true, marks, ite_eq_right hm, order, List.flatMap_append,
    List.flatMap_cons, hp, Option.elim_some, laterMarks, order, after_append absent,
    List.append_assoc]

/-- At the end of a path from a marked start, its reverse position is the size of the
later branches, concatenated in forward path order. -/
theorem Sound.marks_chain (ht : t.Sound P Q) {h : ℕ} {x : σ × κ} {path : List (σ × κ)}
    (hP : P x.2) (hQ : Q x.1) (marked : t.mark x.2 = true)
    (hc : (x :: path).IsChain fun u v => t.step u = some v)
    (hb : t.Below h (path.getLastD x)) :
    ∃ before, t.marks true h (path.getLastD x) =
      before ++ x :: ((x :: path).zipWith (t.laterMarks h) path).flatten := by
  have block : ∀ (path : List (σ × κ)) (u : σ × κ),
      P u.2 → Q u.1 → ((u :: path).IsChain fun v w => t.step v = some w) →
      t.Below h (path.getLastD u) →
      ∃ before, t.marks true h (path.getLastD u) =
        before ++ t.marks true h u ++ ((u :: path).zipWith (t.laterMarks h) path).flatten := by
    intro path
    induction path with
    | nil =>
      intro u _ _ _ _
      exact ⟨[], by simp⟩
    | cons v path ih =>
      intro u hPu hQu chain below
      obtain ⟨step, rest⟩ := List.isChain_cons_cons.mp chain
      have last : (v :: path).getLastD u = path.getLastD v := by rw [List.getLastD_cons]
      rw [last] at below ⊢
      have reach : t.Reach v (path.getLastD v) :=
        List.relationReflTransGen_of_exists_isChain_cons path rest (List.getLast_eq_getLastD _)
      obtain ⟨hPv, hQv⟩ := ht.step_legal hPu hQu step
      have bv := ht.below_of_reach hPv hQv reach below
      obtain ⟨head, hv⟩ := ht.marks_step hPu hQu step bv
      obtain ⟨tail, ht⟩ := ih v hPv hQv rest below
      refine ⟨tail ++ head, ?_⟩
      rw [ht, hv, List.zipWith_cons_cons, List.flatten_cons]
      simp only [List.append_assoc]
  have reach : t.Reach x (path.getLastD x) :=
    List.relationReflTransGen_of_exists_isChain_cons path hc (List.getLast_eq_getLastD _)
  have hx : t.marks true h x = [x] := by
    have bx := ht.below_of_reach hP hQ reach hb
    cases h with
    | zero => exact bx.elim
    | succ h => simp only [marks, marked, ↓reduceIte]
  obtain ⟨before, he⟩ := block path x hP hQ hc hb
  exact ⟨before, by simpa only [hx, List.append_assoc, List.singleton_append] using he⟩

/-- Capping each sibling count and each addition gives the capped reverse
position. A caller can accumulate the tally without retaining the individual counts. -/
theorem Sound.marks_chain_tally (ht : t.Sound P Q) (cap : ℕ) {h : ℕ}
    {x : σ × κ} {path : List (σ × κ)} (hP : P x.2) (hQ : Q x.1) (marked : t.mark x.2 = true)
    (hc : (x :: path).IsChain fun u v => t.step u = some v)
    (hb : t.Below h (path.getLastD x)) :
    let blocks := (x :: path).zipWith (t.laterMarks h) path
    let tally := (blocks.map (fun b => min cap b.length)).foldl (fun a n => min cap (a + n)) 0
    ∃ before after, t.marks true h (path.getLastD x) = before ++ x :: after ∧
      tally = min cap after.length := by
  intro blocks tally
  obtain ⟨before, marks⟩ := ht.marks_chain hP hQ marked hc hb
  refine ⟨before, blocks.flatten, marks, ?_⟩
  have capAdd (a : ℕ) (b : List (σ × κ)) :
      min cap (a + min cap b.length) = min cap (a + b.length) := by omega
  change (blocks.map (fun b => min cap b.length)).foldl (fun a n => min cap (a + n)) 0 = _
  rw [List.foldl_map]
  simp only [capAdd, List.foldl_min_add_eq cap List.length (Nat.zero_le _), List.length_flatten,
    Nat.zero_add]

end LaterMarks

theorem Sound.mem_marks (ht : t.Sound P Q) {b : Bool} {h : ℕ} {x y : σ × κ} (hP : P y.2)
    (hQ : Q y.1) (hx : x ∈ t.marks b h y) :
    t.mark x.2 = true ∧ P x.2 ∧ Q x.1 ∧ t.Reach x y := by
  induction h generalizing y with
  | zero => simp [marks] at hx
  | succ h ih =>
    by_cases hm : t.mark y.2 = true
    · simp only [marks, hm, ↓reduceIte, List.mem_singleton] at hx
      subst hx
      exact ⟨hm, hP, hQ, .refl⟩
    · simp only [marks, hm, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap] at hx
      obtain ⟨i, hi, hx⟩ := hx
      rcases hw : t.pre y i with _ | w
      · simp [hw] at hx
      · rw [hw, Option.elim_some] at hx
        have hi' := Control.mem_order.1 hi
        obtain ⟨hP', hQ'⟩ := ht.pre_legal hP hQ hi' hw
        obtain ⟨h₁, h₂, h₃, h₄⟩ := ih hP' hQ' hx
        exact ⟨h₁, h₂, h₃, h₄.tail (ht.step_eq hP hQ hi' hw).1⟩

theorem Sound.mem_marks_of_reach (ht : t.Sound P Q) {b : Bool} {h : ℕ} {x y : σ × κ} (hP : P x.2)
    (hQ : Q x.1) (hm : t.mark x.2 = true) (hr : t.Reach x y) (hb : t.Below h y) :
    x ∈ t.marks b h y := by
  induction hr generalizing h with
  | refl =>
    cases h with
    | zero => exact hb.elim
    | succ h => simp [marks, hm]
  | @tail w y hw hs ih =>
    obtain ⟨hPw, hQw⟩ := ht.reach_legal hw hP hQ
    obtain ⟨hi, hp⟩ := ht.pre_eq hPw hQw hs
    cases h with
    | zero => exact hb.elim
    | succ h =>
      have hmy : ¬ t.mark y.2 = true := fun hmy => by simp [ht.mark_cands hmy] at hi
      simp only [marks, hmy, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
      exact ⟨_, Control.mem_order.2 hi, by
        rw [hp]
        exact ih (hb.resolve_left hmy _ hi _ hp)⟩

theorem Sound.not_transGen (ht : t.Sound P Q) {h : ℕ} {y : σ × κ} (hP : P y.2) (hQ : Q y.1)
    (hb : t.Below h y) : ¬ Relation.TransGen (fun x y => t.step x = some y) y y := by
  induction h generalizing y with
  | zero => exact hb.elim
  | succ h ih =>
    intro hc
    obtain ⟨w, hw, hs⟩ := Relation.TransGen.tail'_iff.1 hc
    obtain ⟨hPw, hQw⟩ := ht.reach_legal hw hP hQ
    obtain ⟨hi, hp⟩ := ht.pre_eq hPw hQw hs
    have hmy : ¬ t.mark y.2 = true := fun hmy => by simp [ht.mark_cands hmy] at hi
    exact ih hPw hQw (hb.resolve_left hmy _ hi _ hp) (.head' hs hw)

theorem Sound.nodup_marks (ht : t.Sound P Q) {b : Bool} {h : ℕ} {y : σ × κ} (hP : P y.2)
    (hQ : Q y.1) (hb : t.Below h y) : (t.marks b h y).Nodup := by
  induction h generalizing y with
  | zero => exact hb.elim
  | succ h ih =>
    by_cases hm : t.mark y.2 = true
    · simp [marks, hm]
    · simp only [marks, hm, Bool.false_eq_true, ↓reduceIte, List.nodup_flatMap]
      have hpre := hb.resolve_left hm
      refine ⟨fun i hi => ?_, (ht.nodup_order b y.2).imp_of_mem fun {i j} hi hj hij => ?_⟩
      · have hi' := Control.mem_order.1 hi
        rcases hw : t.pre y i with _ | w
        · simp
        · obtain ⟨hP', hQ'⟩ := ht.pre_legal hP hQ hi' hw
          exact ih hP' hQ' (hpre i hi' w hw)
      · have hi' := Control.mem_order.1 hi
        have hj' := Control.mem_order.1 hj
        rcases hw : t.pre y i with _ | w
        · simp [Function.onFun, hw]
        rcases hv : t.pre y j with _ | v
        · simp [Function.onFun, hv]
        simp only [Function.onFun, hw, hv, Option.elim_some]
        intro x hxw hxv
        obtain ⟨hPw, hQw⟩ := ht.pre_legal hP hQ hi' hw
        obtain ⟨hPv, hQv⟩ := ht.pre_legal hP hQ hj' hv
        obtain ⟨hsw, hiw⟩ := ht.step_eq hP hQ hi' hw
        obtain ⟨hsv, hiv⟩ := ht.step_eq hP hQ hj' hv
        have hne : w ≠ v := fun e => hij (by rw [← hiw, ← hiv, e])
        have key : ∀ {w v : σ × κ}, t.step w = some y → t.step v = some y → w ≠ v →
            t.Reach w v → Relation.TransGen (fun x y => t.step x = some y) y y := by
          intro w v hw hv hne hr
          rcases hr.cases_head with e | ⟨u, hu, hr⟩
          · exact (hne e).elim
          · obtain rfl : y = u := Option.some.inj (hw.symm.trans hu)
            exact .tail' hr hv
        rcases (ht.mem_marks hPw hQw hxw).2.2.2.total (ht.mem_marks hPv hQv hxv).2.2.2 with hr | hr
        · exact ht.not_transGen hP hQ hb (key hsw hsv hne hr)
        · exact ht.not_transGen hP hQ hb (key hsv hsw hne.symm hr)

/-! ### The search as a recursion -/

section Runs

variable [DecidableEq ι] {α ψ : Type}
  (body : (((ψ × Option β) × List ψ) × σ) × α → ((ψ × ψ) ⊕ β) × σ)
  (T : (((ψ × Option β) × List ψ) × σ) × α → ℕ) (encF : ψ ↪ List Bool) (a : α)
  (l : List ψ) (n K : ℕ) (wrap : Frame κ ι → ψ) (request : φ → ψ)
  (Ok : Option β → Prop)

/-- The frames that occur. -/
structure Control.Legal (t : Control κ ι φ β) (P : κ → Prop) (K : ℕ) (f : Frame κ ι) : Prop where
  /-- The node is legal. -/
  node : P f.node
  /-- The counter is small. -/
  ctr : f.ctr ≤ K + 1
  /-- The position is small. -/
  tok : f.tok ≤ K
  /-- The candidate is one of the node. -/
  sub : ∀ i, f.sub = .ask i ∨ f.sub = .got i → i ∈ t.cands f.node

omit [DecidableEq ι] in
variable {K} in
/-- A legal frame uses two bounded binary counters and at most one node and one candidate. -/
theorem Control.Legal.length_encFrame_le {c : Control κ ι φ β} {P : κ → Prop} {f : Frame κ ι}
    (h : c.Legal P K f)
    (encK : κ ↪ List Bool) (encI : ι ↪ List Bool) (B I : ℕ)
    (hnode : (encK f.node).length ≤ B)
    (hcand : ∀ i ∈ c.cands f.node, (encI i).length ≤ I) :
    (encFrame encK encI f).length ≤ 22 + 4 * (encNat (K + 1)).length + 2 * B + I := by
  have hp := length_encPhase_le f.ph
  have hc := length_encNat_mono h.ctr
  have ht : (encNat f.tok).length ≤ (encNat (K + 1)).length :=
    length_encNat_mono (Nat.le_succ_of_le h.tok)
  have hs := length_encSub_le encI f.sub I fun i hi => hcand i (h.sub i hi)
  simp only [encFrame_apply, encFrameFields, length_encPair]
  omega

/-- A call of `q` from the frame `f` that returns the value `v` fits in the space. -/
@[expose] def CallRuns (f : Frame κ ι) (q : φ) (s : σ) (v : β) (s' : σ) : Prop :=
  Ok (some v) ∧ ∃ m, (encF (wrap f)).length + 1 + m ≤ n ∧
    Runs body T encF a (wrap f :: l) ((request q, none), s) m (v, s')

/-- The body searches, above the waiting frames `l` and within the space `n`. The two
maps `wrap` and `request` place tour frames and requests in the body's frame type. -/
structure Realized (t : Tour σ κ ι φ β) (P : κ → Prop) (Q : σ → Prop) : Prop where
  /-- The first frame comes without a value. -/
  ok_none : Ok none
  /-- The body searches. -/
  body_eq {f : Frame κ ι} {o : Option β} {s : σ} : t.toControl.Legal P K f → Q s → Ok o →
    body ((((wrap f, o), l), s), a) =
      ((t.toControl.act K f o).map (fun c => (wrap c.1, request c.2)) id, s)
  /-- A step fits. -/
  fits {f : Frame κ ι} {o : Option β} {s : σ} : t.toControl.Legal P K f → Q s → Ok o →
    T ((((wrap f, o), l), s), a) ≤ n + cost encF l
  /-- A call that does nothing. -/
  nop {f : Frame κ ι} {s : σ} : t.toControl.Legal P K f → Q s →
    ∃ v, CallRuns body T encF a l n wrap request Ok f t.nop s v s
  /-- A candidate. -/
  ask {f : Frame κ ι} {i : ι} {s : σ} : t.toControl.Legal P K f → f.sub = .got i → Q s →
    ∃ v s', CallRuns body T encF a l n wrap request Ok f (t.ask f.node i) s v s' ∧
      (t.got f.node i (some v)).map (s', ·) = t.pre (s, f.node) i ∧
      (t.pre (s, f.node) i = none → s' = s)
  /-- A step. -/
  askUp {f : Frame κ ι} {s : σ} : t.toControl.Legal P K f → f.sub = .up → Q s →
    ∃ v s', CallRuns body T encF a l n wrap request Ok f (t.askUp f.node) s v s' ∧
      (t.gotUp f.node (some v)).map (s', ·) = t.step (s, f.node) ∧
      (t.step (s, f.node) = none → s' = s)

variable {body T encF a l n K wrap request Ok}

variable (body T encF a l n wrap Ok) in
/-- A run from the first control follows from a run from the second one. -/
private def Leads (c c' : Frame κ ι × σ) : Prop :=
  ∀ o, Ok o → ∃ o', Ok o' ∧ ∀ r, Runs body T encF a l ((wrap c'.1, o'), c'.2) n r →
    Runs body T encF a l ((wrap c.1, o), c.2) n r

omit [DecidableEq ι] in
private theorem Leads.refl (c : Frame κ ι × σ) :
    Leads body T encF a l n wrap Ok c c :=
  fun o ho => ⟨o, ho, fun _ h => h⟩

omit [DecidableEq ι] in
private theorem Leads.trans (c₁ c₂ c₃ : Frame κ ι × σ)
    (h₁ : Leads body T encF a l n wrap Ok c₁ c₂)
    (h₂ : Leads body T encF a l n wrap Ok c₂ c₃) :
    Leads body T encF a l n wrap Ok c₁ c₃ := by
  intro o ho
  obtain ⟨o₁, ho₁, hr₁⟩ := h₁ o ho
  obtain ⟨o₂, ho₂, hr₂⟩ := h₂ o₁ ho₁
  exact ⟨o₂, ho₂, fun r h => hr₁ r (hr₂ r h)⟩

/-- A call step. -/
private theorem Realized.call (hr : Realized body T encF a l n K wrap request Ok t P Q)
    {f g : Frame κ ι} {o : Option β} {s s' : σ} {q : φ} {v : β} {r : β × σ}
    (hf : t.toControl.Legal P K f)
    (hs : Q s) (ho : Ok o) (hact : t.toControl.act K f o = .inl (g, q))
    (hc : CallRuns body T encF a l n wrap request Ok g q s v s')
    (h : Runs body T encF a l ((wrap g, some v), s') n r) :
    Runs body T encF a l ((wrap f, o), s) n r := by
  obtain ⟨-, m, hm, hc⟩ := hc
  exact .call (s' := s) (by rw [hr.body_eq hf hs ho, hact]; rfl) (hr.fits hf hs ho) hc h hm le_rfl

/-- A step with a call that does nothing. -/
private theorem Realized.leads (hr : Realized body T encF a l n K wrap request Ok t P Q)
    {f g : Frame κ ι} {s : σ} (hf : t.toControl.Legal P K f) (hg : t.toControl.Legal P K g)
    (hs : Q s)
    (hact : ∀ o, t.toControl.act K f o = .inl (g, t.nop)) :
    Leads body T encF a l n wrap Ok (f, s) (g, s) := by
  intro o ho
  obtain ⟨v, hv⟩ := hr.nop hg hs
  exact ⟨some v, hv.1, fun r h => hr.call hf hs ho (hact o) hv h⟩

/-- A step with a call, and a step with its answer. -/
private theorem Realized.leads_two (hr : Realized body T encF a l n K wrap request Ok t P Q)
    {f g k : Frame κ ι} {s s' : σ} {q : φ} {v : β}
    (hf : t.toControl.Legal P K f) (hg : t.toControl.Legal P K g)
    (hk : t.toControl.Legal P K k) (hs : Q s) (hs' : Q s')
    (hact : ∀ o, t.toControl.act K f o = .inl (g, q))
    (hc : CallRuns body T encF a l n wrap request Ok g q s v s')
    (hact' : t.toControl.act K g (some v) = .inl (k, t.nop)) :
    Leads body T encF a l n wrap Ok (f, s) (k, s') := by
  intro o ho
  obtain ⟨w, hw⟩ := hr.nop hk hs'
  exact ⟨some w, hw.1, fun r h => hr.call hf hs ho (hact o) hc
    (hr.call hg hs' hc.1 hact' hw h)⟩

omit [DecidableEq ι] in
private theorem legal_go {f : Frame κ ι} (hf : t.toControl.Legal P K f) {b : Bool} {u v : List ι}
    (h : t.toControl.order b f.node = u ++ v) : t.toControl.Legal P K { f with sub := go v } where
  node := hf.node
  ctr := hf.ctr
  tok := hf.tok
  sub i hi := by
    rcases v with _ | ⟨j, v⟩
    · simp [go] at hi
    · obtain rfl : j = i := by simpa [go] using hi
      exact (Control.mem_order (b := b)).1 (by simp [h])

omit [DecidableEq ι] in
private theorem legal_sub {f : Frame κ ι} (hf : t.toControl.Legal P K f) {m : Sub ι}
    (h : ∀ i, m ≠ .ask i ∧ m ≠ .got i) : t.toControl.Legal P K { f with sub := m } where
  node := hf.node
  ctr := hf.ctr
  tok := hf.tok
  sub i hi := by have := h i; simp_all

/-- The walk of a phase through the tree of a state. -/
private theorem Realized.seg (hr' : Realized body T encF a l n K wrap request Ok t P Q)
    (ht : t.Sound P Q) (ph : Phase) {tok : ℕ} (htok : tok ≤ K) {h : ℕ} {y : σ × κ} (hP : P y.2)
    (hQ : Q y.1) (hb : t.Below h y) :
    Seg (Leads body T encF a l n wrap Ok) (K + 1)
      (fun r x => (⟨ph, r, tok, x.2, .exit⟩, x.1))
      (fun r => (⟨ph, r, tok, y.2, .enter⟩, y.1)) (t.marks ph.fwd h y)
      (fun r => (⟨ph, r, tok, y.2, .exit⟩, y.1)) := by
  have hL : ∀ {y : σ × κ} {r : ℕ} {m : Sub ι}, P y.2 → r ≤ K + 1 →
      (∀ i, m = .ask i ∨ m = .got i → i ∈ t.cands y.2) →
      t.toControl.Legal P K ⟨ph, r, tok, y.2, m⟩ := fun hP hr hm => ⟨hP, hr, htok, hm⟩
  have hgo : ∀ {y : σ × κ} {r : ℕ} {u v : List ι}, P y.2 → r ≤ K + 1 →
      t.toControl.order ph.fwd y.2 = u ++ v → t.toControl.Legal P K ⟨ph, r, tok, y.2, go v⟩ :=
    fun hP hr h =>
    legal_go (f := ⟨ph, _, tok, _, .exit⟩) (hL hP hr (by simp)) h
  refine ht.seg (N := K + 1) (fun c => Leads.refl c) (fun c₁ c₂ c₃ => Leads.trans c₁ c₂ c₃) ph.fwd
    (fun r m x => (⟨ph, r, tok, x.2, m⟩, x.1)) ?_ ?_ ?_ ?_ ?_ hP hQ hb
  · intro y r hr hP hQ hm
    exact hr'.leads (hL hP (by omega) (by simp)) (hL hP (by omega) (by simp)) hQ fun o => by
      simp [Control.act, Control.actWithCandidates, hm]
  · intro y r hP hQ h0 hr hm
    exact hr'.leads (hL hP hr (by simp)) (hgo (u := []) hP hr rfl) hQ fun o => by
      simp [Control.act, Control.actWithCandidates, hm]
  · intro y r u i v hP hQ h0 hr hu hn
    have hi : i ∈ t.cands y.2 := (Control.mem_order (b := ph.fwd)).1 (by simp [hu])
    have hg : t.toControl.Legal P K ⟨ph, r, tok, y.2, .got i⟩ := hL hP hr (by simp [hi])
    obtain ⟨v', s', hc, hv, hs⟩ := hr'.ask hg rfl hQ
    obtain rfl := hs hn
    rw [show (y.1, (⟨ph, r, tok, y.2, Sub.got i⟩ : Frame κ ι).node) = y from rfl, hn,
      Option.map_eq_none_iff] at hv
    have hnd := ht.nodup_order ph.fwd y.2
    rw [hu, List.nodup_append] at hnd
    refine hr'.leads_two (hL hP hr (by simp [hi])) hg (hgo (u := u ++ [i]) hP hr (by simp [hu])) hQ
      hQ (fun o => by simp [Control.act, Control.actWithCandidates]) hc ?_
    simp only [Control.act, Control.actWithCandidates, hv]
    rw [hu, after_append fun h => by simpa using hnd.2.2 i h i (by simp)]
  · intro y r i x hP hQ h0 hr hi hx
    have hg : t.toControl.Legal P K ⟨ph, r, tok, y.2, .got i⟩ := hL hP hr (by simp [hi])
    obtain ⟨v', s', hc, hv, -⟩ := hr'.ask hg rfl hQ
    obtain ⟨hP', hQ'⟩ := ht.pre_legal hP hQ hi hx
    rw [show (y.1, (⟨ph, r, tok, y.2, Sub.got i⟩ : Frame κ ι).node) = y from rfl, hx,
      Option.map_eq_some_iff] at hv
    obtain ⟨k, hk, rfl⟩ := hv
    exact hr'.leads_two (hL hP hr (by simp [hi])) hg
      (hL (y := (s', k)) hP' hr (by simp)) hQ hQ'
      (fun o => by simp [Control.act, Control.actWithCandidates]) hc
      (by simp [Control.act, Control.actWithCandidates, hk])
  · intro y r u i v x hP hQ h0 hr hu hx
    have hi : i ∈ t.cands y.2 := (Control.mem_order (b := ph.fwd)).1 (by simp [hu])
    obtain ⟨hP', hQ'⟩ := ht.pre_legal hP hQ hi hx
    obtain ⟨hst, hidx⟩ := ht.step_eq hP hQ hi hx
    have hg : t.toControl.Legal P K ⟨ph, r, tok, x.2, .up⟩ := hL hP' hr (by simp)
    obtain ⟨v', s', hc, hv, -⟩ := hr'.askUp hg rfl hQ'
    rw [show (x.1, (⟨ph, r, tok, x.2, Sub.up⟩ : Frame κ ι).node) = x from rfl, hst,
      Option.map_eq_some_iff] at hv
    obtain ⟨k, hk, rfl⟩ := hv
    have hnd := ht.nodup_order ph.fwd k
    rw [hu, List.nodup_append] at hnd
    refine hr'.leads_two (hL hP' hr (by simp)) hg
      (hgo (y := (s', k)) (u := u ++ [i]) hP hr (by simp [hu])) hQ' hQ
      (fun o => by simp [Control.act, Control.actWithCandidates, h0.ne']) hc ?_
    simp only [Control.act, Control.actWithCandidates, hk, hidx]
    rw [hu, after_append fun h => by simpa using hnd.2.2 i h i (by simp)]

variable (body T encF a l n wrap Ok) in
/-- Control with the frame and the state, and any admissible value, runs with the result `r`. -/
@[expose] def Ends (c : Frame κ ι × σ) (r : β × σ) : Prop :=
  ∀ o, Ok o → Runs body T encF a l ((wrap c.1, o), c.2) n r

omit [DecidableEq ι] in
private theorem Leads.ends {c c' : Frame κ ι × σ} {r : β × σ}
    (h : Leads body T encF a l n wrap Ok c c')
    (h' : Ends body T encF a l n wrap Ok c' r) :
    Ends body T encF a l n wrap Ok c r := by
  intro o ho
  obtain ⟨o', ho', hr⟩ := h o ho
  exact hr r (h' o' ho')

private theorem exists_split {X : Type} {L : List X} {k : ℕ} (h : k < L.length) :
    ∃ u x v, L = u ++ x :: v ∧ u.length = k :=
  ⟨L.take k, L[k], L.drop (k + 1), by
    rw [← List.drop_eq_getElem_cons h, List.take_append_drop], by
    rw [List.length_take]; omega⟩

section Walks

variable (hr : Realized body T encF a l n K wrap request Ok t P Q) (ht : t.Sound P Q)
include hr

private theorem Realized.ret {f : Frame κ ι} {s : σ} {o : Option β} {v : β}
    (hf : t.toControl.Legal P K f)
    (hs : Q s) (ho : Ok o) (hact : t.toControl.act K f o = .inr v) :
    Runs body T encF a l ((wrap f, o), s) n (v, s) := by
  exact .ret (by rw [hr.body_eq hf hs ho, hact]; rfl) (hr.fits hf hs ho)

private theorem Realized.leads_stop {ph : Phase} {tok : ℕ} {x : σ × κ} {g : Frame κ ι}
    (htok : tok ≤ K) (hP : P x.2) (hQ : Q x.1) (hg : t.toControl.Legal P K g)
    (h : t.toControl.stop K ⟨ph, 0, tok, x.2, .exit⟩ = .inl g) :
    Leads body T encF a l n wrap Ok (⟨ph, 0, tok, x.2, .exit⟩, x.1) (g, x.1) :=
  hr.leads ⟨hP, by simp, htok, by simp⟩ hg hQ fun o => by
    simp [Control.act, Control.actWithCandidates, h]

private theorem Realized.ends_stop {ph : Phase} {tok : ℕ} {x : σ × κ} {v : β}
    (htok : tok ≤ K) (hP : P x.2) (hQ : Q x.1)
    (h : t.toControl.stop K ⟨ph, 0, tok, x.2, .exit⟩ = .inr v) :
    Ends body T encF a l n wrap Ok (⟨ph, 0, tok, x.2, .exit⟩, x.1) (v, x.1) :=
  fun o ho => hr.ret ⟨hP, by simp, htok, by simp⟩ hQ ho
    (by simp [Control.act, Control.actWithCandidates, h])

private theorem Realized.leads_finish {ph : Phase} {r tok : ℕ} {z : σ × κ} {g : Frame κ ι}
    (htok : tok ≤ K) (h0 : 0 < r) (hrK : r ≤ K + 1) (hP : P z.2) (hQ : Q z.1)
    (hz : t.step z = none) (hg : t.toControl.Legal P K g)
    (h : t.toControl.finish K ⟨ph, r, tok, z.2, .up⟩ = .inl g) :
    Leads body T encF a l n wrap Ok (⟨ph, r, tok, z.2, .exit⟩, z.1) (g, z.1) := by
  have hL (m : Sub ι) (hm : ∀ i, m ≠ .ask i ∧ m ≠ .got i) :
      t.toControl.Legal P K ⟨ph, r, tok, z.2, m⟩ :=
    ⟨hP, hrK, htok, fun i hi => by have := hm i; simp_all⟩
  obtain ⟨v, s', hc, hv, hs⟩ := hr.askUp (hL .up (by simp)) rfl hQ
  obtain rfl := hs hz
  rw [show (z.1, (⟨ph, r, tok, z.2, Sub.up⟩ : Frame κ ι).node) = z from rfl, hz,
    Option.map_eq_none_iff] at hv
  exact hr.leads_two (hL .exit (by simp)) (hL .up (by simp)) hg hQ hQ
    (fun o => by simp [Control.act, Control.actWithCandidates, h0.ne']) hc
    (by simp [Control.act, Control.actWithCandidates, hv, h])

private theorem Realized.ends_finish {ph : Phase} {r tok : ℕ} {z : σ × κ} {w : β}
    (htok : tok ≤ K) (h0 : 0 < r) (hrK : r ≤ K + 1) (hP : P z.2) (hQ : Q z.1)
    (hz : t.step z = none) (h : t.toControl.finish K ⟨ph, r, tok, z.2, .up⟩ = .inr w) :
    Ends body T encF a l n wrap Ok (⟨ph, r, tok, z.2, .exit⟩, z.1) (w, z.1) := by
  have hL (m : Sub ι) (hm : ∀ i, m ≠ .ask i ∧ m ≠ .got i) :
      t.toControl.Legal P K ⟨ph, r, tok, z.2, m⟩ :=
    ⟨hP, hrK, htok, fun i hi => by have := hm i; simp_all⟩
  obtain ⟨v, s', hc, hv, hs⟩ := hr.askUp (hL .up (by simp)) rfl hQ
  obtain rfl := hs hz
  rw [show (z.1, (⟨ph, r, tok, z.2, Sub.up⟩ : Frame κ ι).node) = z from rfl, hz,
    Option.map_eq_none_iff] at hv
  exact fun o ho => hr.call (hL .exit (by simp)) hQ ho
    (by simp [Control.act, Control.actWithCandidates, h0.ne']) hc
    (hr.ret (hL .up (by simp)) hQ hc.1 (by simp [Control.act, Control.actWithCandidates, hv, h]))

include ht

variable {h : ℕ} {z : σ × κ} (hP : P z.2) (hQ : Q z.1) (hb : t.Below h z) (hz : t.step z = none)
include hP hQ hb

/-- Back to a start. -/
private theorem Realized.ends_back {b : Bool} {x : σ × κ} {u v : List (σ × κ)}
    (hL : t.marks true h z = u ++ x :: v) (hv : v.length ≤ K) :
    Ends body T encF a l n wrap Ok
      (⟨.back b, v.length + 1, v.length, z.2, .enter⟩, z.1)
      (t.out (if b then some (.inr x.2) else none), x.1) := by
  have hseg := hr.seg ht (.back b) hv hP hQ hb
  rw [show (Phase.back b).fwd = false from rfl, marks_false, hL, List.reverse_append,
    List.reverse_cons, List.append_assoc, List.singleton_append] at hseg
  have hw := (hseg.split fun c₁ c₂ c₃ => Leads.trans c₁ c₂ c₃).1 0 (by simpa using hv)
  simp only [List.length_reverse, Nat.add_zero] at hw
  obtain ⟨-, hPx, hQx, -⟩ := ht.mem_marks (b := true) (h := h) hP hQ (x := x) (by simp [hL])
  exact hw.ends (hr.ends_stop hv hPx hQx (by cases b <;> rfl))

/-- Count a small number of starts. -/
private theorem Realized.leads_count (ph : Phase) (hdir : ph.fwd = false)
    {tok : ℕ} (htok : tok ≤ K)
    (hK : (t.marks true h z).length ≤ K) :
    Leads body T encF a l n wrap Ok (⟨ph, K + 1, tok, z.2, .enter⟩, z.1)
      (⟨ph, K + 1 - (t.marks true h z).length, tok, z.2, .exit⟩, z.1) := by
  have hseg := hr.seg ht ph htok hP hQ hb
  rw [hdir, marks_false] at hseg
  have := hseg.finish (fun c₁ c₂ c₃ => Leads.trans c₁ c₂ c₃) (r := K + 1)
    (by rw [List.length_reverse]; omega) le_rfl
  rwa [List.length_reverse] at this

/-- Too many starts are met. -/
private theorem Realized.leads_countBack (ph ph' : Phase)
    (hdir : ph.fwd = false) (hdir' : ph'.fwd = true) {tok : ℕ} (htok : tok ≤ K)
    (hstop : ∀ node, t.toControl.stop K ⟨ph, 0, tok, node, .exit⟩ =
      .inl ⟨ph', K + 1, tok, node, .exit⟩)
    (hK : K < (t.marks true h z).length) :
    Leads body T encF a l n wrap Ok (⟨ph, K + 1, tok, z.2, .enter⟩, z.1)
      (⟨ph', 1, tok, z.2, .exit⟩, z.1) := by
  have hK' : K < (t.marks true h z).reverse.length := by simpa using hK
  obtain ⟨u, x, v, hL, hu⟩ : ∃ u x v, (t.marks true h z).reverse = u ++ x :: v ∧ u.length = K :=
    exists_split hK'
  have hseg := hr.seg ht ph htok hP hQ hb
  rw [hdir, marks_false, hL] at hseg
  have h₁ := (hseg.split fun c₁ c₂ c₃ => Leads.trans c₁ c₂ c₃).1 0 (by omega)
  simp only [hu, Nat.add_zero] at h₁
  obtain ⟨-, hPx, hQx, -⟩ := ht.mem_marks (b := true) (h := h) hP hQ (x := x)
    (List.mem_reverse.1 (by simp [hL]))
  have h₂ := hr.leads_stop htok hPx hQx ⟨hPx, le_rfl, htok, by simp⟩ (hstop x.2)
  have hseg' := hr.seg ht ph' htok hP hQ hb
  have hL' : t.marks true h z = v.reverse ++ x :: u.reverse := by
    rw [← List.reverse_reverse (t.marks true h z), hL]; simp
  rw [hdir', hL'] at hseg'
  have h₃ := (hseg'.split fun c₁ c₂ c₃ => Leads.trans c₁ c₂ c₃).2.finish
    (fun c₁ c₂ c₃ => Leads.trans c₁ c₂ c₃) (r := K + 1)
    (by rw [List.length_reverse]; omega) le_rfl
  rw [List.length_reverse, hu, show K + 1 - K = 1 by omega] at h₃
  exact (h₁.trans _ _ _ h₂).trans _ _ _ h₃

include hz

/-- **From a start to the last state.** If the search of the last state `z` meets `v` after the
start `x`, the result is `z` with the position `v.length`; it is a failure, and the state is that
of `x`, if `z` is not final or has more than `K` starts. -/
theorem Realized.runs_up {x : σ × κ} {u v : List (σ × κ)} (hL : t.marks true h z = u ++ x :: v) :
    Ends body T encF a l n wrap Ok (⟨.out, K + 1, 0, x.2, .exit⟩, x.1)
      (if (t.marks true h z).length ≤ K ∧ t.final z.2 = true then
        (t.out (some (.inl v.length)), z.1) else (t.out none, x.1)) := by
  obtain ⟨-, hPx, hQx, -⟩ := ht.mem_marks (b := true) (h := h) hP hQ (x := x) (by simp [hL])
  have hlen : (t.marks true h z).length = u.length + 1 + v.length := by rw [hL]; simp; omega
  have hseg := hr.seg ht .out (Nat.zero_le K) hP hQ hb
  rw [show Phase.out.fwd = true from rfl, hL] at hseg
  have hseg := (hseg.split fun c₁ c₂ c₃ => Leads.trans c₁ c₂ c₃).2
  rcases Nat.lt_or_ge K v.length with hv | hv
  · rw [ite_eq_right (by omega)]
    obtain ⟨v₁, y, v₂, hv', hv₁⟩ : ∃ v₁ y v₂, v = v₁ ++ y :: v₂ ∧ v₁.length = K :=
      exists_split hv
    rw [hv'] at hseg
    have h₁ := (hseg.split fun c₁ c₂ c₃ => Leads.trans c₁ c₂ c₃).1 0 (by omega)
    simp only [hv₁, Nat.add_zero] at h₁
    obtain ⟨-, hPy, hQy, -⟩ := ht.mem_marks (b := true) (h := h) hP hQ (x := y)
      (by simp [hL, hv'])
    have h₂ := hr.leads_stop (g := ⟨.outBack, K + 1, 0, y.2, .exit⟩) (ph := .out) (Nat.zero_le K)
      hPy hQy ⟨hPy, le_rfl, Nat.zero_le K, by simp⟩ rfl
    have hseg' := hr.seg ht .outBack (Nat.zero_le K) hP hQ hb
    rw [show Phase.outBack.fwd = false from rfl, marks_false, hL, hv',
      show (u ++ x :: (v₁ ++ y :: v₂)).reverse =
        v₂.reverse ++ y :: (v₁.reverse ++ x :: u.reverse) by simp] at hseg'
    have h₃ := ((hseg'.split fun c₁ c₂ c₃ => Leads.trans c₁ c₂ c₃).2.split
      fun c₁ c₂ c₃ => Leads.trans c₁ c₂ c₃).1 0 (by simp [hv₁])
    simp only [List.length_reverse, hv₁, Nat.add_zero] at h₃
    exact ((h₁.trans _ _ _ h₂).trans _ _ _ h₃).ends
      (hr.ends_stop (Nat.zero_le K) hPx hQx rfl)
  · have h₁ := hseg.finish (fun c₁ c₂ c₃ => Leads.trans c₁ c₂ c₃) (r := K + 1) (by omega) le_rfl
    have hs : K + 1 - (K + 1 - v.length) = v.length := by omega
    have h₂ := hr.leads_finish (ph := .out) (g := ⟨.chk false, K + 1, v.length, z.2, .enter⟩)
      (r := K + 1 - v.length) (Nat.zero_le K) (by omega) (by omega) hP hQ hz
      ⟨hP, le_rfl, hv, by simp⟩ (by simp [Control.finish, hs])
    have hg : t.toControl.Legal P K ⟨.back false, v.length + 1, v.length, z.2, .enter⟩ :=
      ⟨hP, by simpa using hv, hv, by simp⟩
    have hback := hr.ends_back ht hP hQ hb (b := false) hL hv
    refine (h₁.trans _ _ _ h₂).ends ?_
    rcases Nat.lt_or_ge K (t.marks true h z).length with hK | hK
    · rw [ite_eq_right (by omega)]
      exact ((hr.leads_countBack ht hP hQ hb (.chk false) (.chkBack false) rfl rfl hv
        (fun _ => rfl) hK).trans _ _ _ (hr.leads_finish hv (by omega)
          (by omega) hP hQ hz hg rfl)).ends hback
    · have h₃ := hr.leads_count ht hP hQ hb (.chk false) rfl hv hK
      by_cases hfin : t.final z.2 = true
      · rw [ite_eq_left ⟨hK, hfin⟩]
        exact h₃.ends (hr.ends_finish hv (by omega) (by omega) hP hQ hz
          (by simp [Control.finish, hfin]))
      · rw [ite_eq_right (by simp [hfin])]
        exact (h₃.trans _ _ _ (hr.leads_finish hv (by omega) (by omega) hP hQ hz hg
          (by simp [Control.finish, hfin]))).ends hback

/-- **From the last state to a start.** If the search of `z` meets at most `K` starts, and `v`
after `x`, the position `v.length` leads to `x`. -/
theorem Realized.runs_down {x : σ × κ} {u v : List (σ × κ)} (hL : t.marks true h z = u ++ x :: v)
    (hK : (t.marks true h z).length ≤ K) :
    Ends body T encF a l n wrap Ok (⟨.chk true, K + 1, v.length, z.2, .enter⟩, z.1)
      (t.out (some (.inr x.2)), x.1) := by
  have hlen : (t.marks true h z).length = u.length + 1 + v.length := by rw [hL]; simp; omega
  have hv : v.length ≤ K := by omega
  exact ((hr.leads_count ht hP hQ hb (.chk true) rfl hv hK).trans _ _ _ (hr.leads_finish
    (g := ⟨.back true, v.length + 1, v.length, z.2, .enter⟩) hv (by omega) (by omega) hP hQ hz
    ⟨hP, by simpa using hv, hv, by simp⟩
    (by simp only [Control.finish]; rw [ite_eq_left (by omega)]))).ends
    (hr.ends_back ht hP hQ hb (b := true) hL hv)

/-- A position that leads to no start leaves the last state. -/
theorem Realized.runs_down_none {tok : ℕ} (htok : tok ≤ K)
    (hL : K < (t.marks true h z).length ∨ (t.marks true h z).length ≤ tok) :
    Ends body T encF a l n wrap Ok (⟨.chk true, K + 1, tok, z.2, .enter⟩, z.1)
      (t.out none, z.1) := by
  rcases Nat.lt_or_ge K (t.marks true h z).length with hK | hK
  · exact (hr.leads_countBack ht hP hQ hb (.chk true) (.chkBack true) rfl rfl htok
      (fun _ => rfl) hK).ends (hr.ends_finish htok (by omega) (by omega)
      hP hQ hz rfl)
  · exact (hr.leads_count ht hP hQ hb (.chk true) rfl htok hK).ends
      (hr.ends_finish htok (by omega) (by omega)
      hP hQ hz (by simp only [Control.finish]; rw [ite_eq_right (by omega)]))

/-- The tally returns the number of starts saturated at the cap and restores the last state. -/
theorem Realized.runs_tally :
    Ends body T encF a l n wrap Ok (⟨.tally, K + 1, 0, z.2, .enter⟩, z.1)
      (t.out (some (.inl (min K (t.marks true h z).length))), z.1) := by
  have htok : 0 ≤ K := Nat.zero_le _
  rcases Nat.lt_or_ge K (t.marks true h z).length with hK | hK
  · rw [min_eq_left hK.le]
    exact (hr.leads_countBack ht hP hQ hb .tally .tallyBack rfl rfl htok (fun _ => rfl) hK).ends
      (hr.ends_finish htok (by omega) (by omega) hP hQ hz rfl)
  · rw [min_eq_right hK]
    have hctr : K + 1 - (K + 1 - (t.marks true h z).length) = (t.marks true h z).length := by omega
    exact (hr.leads_count ht hP hQ hb .tally rfl htok hK).ends
      (hr.ends_finish htok (by omega) (by omega) hP hQ hz (by simp only [Control.finish, hctr]))

end Walks

end Runs

/-! ### The search with oracle answers -/

section Oracle

variable [DecidableEq ι] {Par : Type}
  {encP : Par ↪ List Bool} {encF : Frame κ ι ↪ List Bool}
  {encQ : φ ↪ List Bool} {encB : β ↪ List Bool}

/-- The requests admitted at a saved frame. A candidate resumes at `got`, a step at `up`,
and a no-op resumes at a legal frame. -/
@[expose] def Control.Saves (c : Control κ ι φ β) (P : κ → Prop) (K : ℕ)
    (f : Frame κ ι) (q : φ) : Prop :=
  c.Legal P K f ∧ (q = c.nop ∨ (∃ i, f.sub = .got i ∧ q = c.ask f.node i) ∨
    (f.sub = .up ∧ q = c.askUp f.node))

/-- The delimited parameter and frame followed by the tagged optional answer. -/
abbrev encViewInput (encP : Par ↪ List Bool) (encF : Frame κ ι ↪ List Bool) (encB : β ↪ List Bool) :
    (Par × (Frame κ ι × Option β)) ↪ List Bool :=
  encPair encP (encPair encF (encOption encB))

/-- A sum tag followed by either the delimited saved frame and request, or the result. -/
abbrev encViewOutput (encF : Frame κ ι ↪ List Bool) (encQ : φ ↪ List Bool) (encB : β ↪ List Bool) :
    ((Frame κ ι × φ) ⊕ β) ↪ List Bool :=
  encSum (encPair encF encQ) encB

open ComputableInSpace in
/-- Use the tour step as the view of a raw procedure. The space certificates concern only
initialization and one step. The caller budgets each saved frame and child request using
`Tour.Control.Saves`. -/
@[expose] def Control.rawProc (control : Par → Control κ ι φ β) (P : Par → κ → Prop)
    (K : Par → ℕ) (start : Par → Frame κ ι)
    (hstart : ComputableInSpace start encP encF fun p => (encP p).length)
    (hview : ComputableInSpace
      (fun (p, frame, answer) => (control p).act (K p) frame answer)
      (encViewInput encP encF encB) (encViewOutput encF encQ encB)
      fun p => (encViewInput encP encF encB p).length) :
    RawProc encP encQ encB encB where
  Z := Frame κ ι
  enc := encF
  start := start
  view := fun (p, frame, answer) => (control p).act (K p) frame answer
  Saves p := (control p).Saves (P p) (K p)
  start_space := hstart
  view_space := hview

variable (tour : Par → Tour σ κ ι φ β) (P : Par → κ → Prop) (K : Par → ℕ)
  (start : Par → Frame κ ι)

/-- The oracle realizes the candidate and step operations of the tour. Failed moves preserve
the shared state, as does the no-op. -/
structure Oracle (P : κ → Prop) (Q : σ → Prop) (oracle : φ → σ → β × σ) : Prop where
  /-- A no-op preserves the shared state. -/
  nop {s : σ} : Q s → (oracle t.nop s).2 = s
  /-- A candidate returns the specified predecessor, or preserves the state on failure. -/
  ask {k : κ} {i : ι} {s : σ} : P k → i ∈ t.cands k → Q s →
    let r := oracle (t.ask k i) s
    (t.got k i (some r.1)).map (r.2, ·) = t.pre (s, k) i ∧
      (t.pre (s, k) i = none → r.2 = s)
  /-- A step returns the specified successor, or preserves the state on failure. -/
  askUp {k : κ} {s : σ} : P k → Q s →
    let r := oracle (t.askUp k) s
    (t.gotUp k (some r.1)).map (r.2, ·) = t.step (s, k) ∧
      (t.step (s, k) = none → r.2 = s)

variable {k : RawProc encP encQ encB encB} {p : Par} {oracle : φ → σ → β × σ}

-- Interpret the procedure view at a frame and return the oracle answer at a request.
private def oracleBody (k : RawProc encP encQ encB encB) (p : Par) (oracle : φ → σ → β × σ) :
    ((((k.Z ⊕ φ) × Option β) × List (k.Z ⊕ φ)) × σ) × Unit →
      (((k.Z ⊕ φ) × (k.Z ⊕ φ)) ⊕ β) × σ
  | ((((.inl z, o), _), s), _) =>
    ((k.view (p, z, o)).map (fun r => (.inl r.1, .inr r.2)) id, s)
  | ((((.inr q, _), _), s), _) => (.inr (oracle q s).1, (oracle q s).2)

-- A leaf fits only if its immediate waiting frame admits the request. This is a proof budget
-- for the synthetic body, independent of the actual evaluator's workspace.
open Classical in
private noncomputable def oracleCost (k : RawProc encP encQ encB encB) (p : Par) (n : ℕ)
    (c : ((((k.Z ⊕ φ) × Option β) × List (k.Z ⊕ φ)) × σ) × Unit) : ℕ :=
  cost (encSum k.enc encQ) c.1.1.2 + match c.1.1.1.1 with
    | .inl _ => 0
    | .inr q => match c.1.1.2 with
      | .inl z :: _ => if k.Saves p z q then 0 else n + 1
      | _ => n + 1

private theorem runsTo_of_runs {n m : ℕ} {l : List (k.Z ⊕ φ)} {c : ((k.Z ⊕ φ) × Option β) × σ}
    {r : β × σ}
    (h : Runs (oracleBody k p oracle) (oracleCost k (σ := σ) p n) (encSum k.enc encQ)
      () l c m r) :
    ∀ z, c.1.1 = .inl z → m ≤ n → k.RunsTo p oracle (z, c.1.2) c.2 r := by
  induction h with
  | @ret l c s s' v m hb _ =>
    rcases c with ⟨z | q, o⟩
    · intro z' hz _
      obtain rfl : z = z' := Sum.inl.inj hz
      cases hv : k.view (p, z, o) with
      | inl _ => simp [oracleBody, hv] at hb
      | inr _ =>
        simp only [oracleBody, hv, Sum.map_inr, id_eq, Prod.mk.injEq, Sum.inr.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact .ret hv
    · simp
  | @call l c s s' saved child m m₁ m₂ r₁ r₂ hb _ h₁ _ hm₁ hm₂ _ ih =>
    rcases c with ⟨z | q, o⟩
    · intro z' hz hm
      obtain rfl : z = z' := Sum.inl.inj hz
      rcases hv : k.view (p, z, o) with ⟨f, q⟩ | b
      · simp only [oracleBody, hv, Sum.map_inl, Prod.mk.injEq, Sum.inl.injEq] at hb
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hb
        cases h₁ with
        | ret he hc =>
          have hsave : k.Saves p f q := by
            by_contra hn
            unfold oracleCost at hc
            dsimp only at hc
            rw [ite_eq_right hn] at hc
            omega
          simp only [oracleBody, Prod.mk.injEq, Sum.inr.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact .ask hv hsave (ih f rfl (hm₂.trans hm))
        | call he => simp [oracleBody] at he
      · simp [oracleBody, hv] at hb
    · simp

section Correctness

open ComputableInSpace

variable {tour P K start} {p : Par} {Q : σ → Prop} {oracle : φ → σ → β × σ}
  {hstart : ComputableInSpace start encP encF fun p => (encP p).length}
  {hview : ComputableInSpace
    (fun (p, frame, answer) => (tour p).toControl.act (K p) frame answer)
    (encViewInput encP encF encB) (encViewOutput encF encQ encB)
    fun p => (encViewInput encP encF encB p).length}

local notation "tourProc" =>
  Control.rawProc (fun par => Tour.toControl (tour par)) P K start hstart hview

variable (ho : (tour p).Oracle (P p) Q oracle) {W : ℕ}
  (hframe : ∀ f, (tour p).toControl.Legal (P p) (K p) f → (encF f).length ≤ W)

include ho hframe in
private theorem Oracle.realized :
    Realized (oracleBody tourProc p oracle) (oracleCost tourProc p (W + 2))
      (encSum encF encQ) () [] (W + 2) (K p) Sum.inl Sum.inr (fun _ => True) (tour p) (P p) Q := by
  have hcall {f : Frame κ ι} {q : φ} {s : σ} (hf : (tourProc).Saves p f q) :
      CallRuns (oracleBody tourProc p oracle) (oracleCost tourProc p (W + 2)) (encSum encF encQ)
        () [] (W + 2) Sum.inl Sum.inr (fun _ => True) f q s (oracle q s).1 (oracle q s).2 := by
    refine ⟨trivial, 0, ?_, .ret rfl ?_⟩
    · have hlen := hframe f hf.1
      have hbound : (encSum encF encQ (.inl f)).length + 1 + 0 ≤ W + 2 := by
        rw [length_encSum]
        exact Nat.add_le_add_right hlen 2
      exact hbound
    · unfold oracleCost
      dsimp only
      rw [ite_eq_left hf, Nat.add_zero, Nat.zero_add]
      exact le_rfl
  refine ⟨trivial, fun _ _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro f o s _ _ _
    simp [oracleCost]
  · intro f s hf hs
    have hc := hcall (s := s) (q := (tour p).nop) ⟨hf, .inl rfl⟩
    exact ⟨_, ho.nop hs ▸ hc⟩
  · intro f i s hf hi hs
    have hc := hcall (s := s) (q := (tour p).ask f.node i) ⟨hf, .inr (.inl ⟨i, hi, rfl⟩)⟩
    exact ⟨_, _, hc, ho.ask hf.node (hf.sub i (.inr hi)) hs⟩
  · intro f s hf hu hs
    have hc := hcall (s := s) (q := (tour p).askUp f.node) ⟨hf, .inr (.inr ⟨hu, rfl⟩)⟩
    exact ⟨_, _, hc, ho.askUp hf.node hs⟩

variable (ht : (tour p).Sound (P p) Q) {h : ℕ} {z : σ × κ}
  (hP : P p z.2) (hQ : Q z.1) (hb : (tour p).Below h z) (hz : (tour p).step z = none)

include ho hframe ht hP hQ hb hz

/-- The forward tour reports the position of the start and leaves the state at the final node
when the tree fits the cap. On failure it returns to the start's state. -/
theorem Oracle.runsTo_up {x : σ × κ} {u v : List (σ × κ)}
    (hL : (tour p).marks true h z = u ++ x :: v) (o : Option β) :
    (tourProc).RunsTo p oracle (⟨.out, K p + 1, 0, x.2, .exit⟩, o) x.1
      (if ((tour p).marks true h z).length ≤ K p ∧ (tour p).final z.2 = true then
        ((tour p).out (some (.inl v.length)), z.1) else ((tour p).out none, x.1)) :=
  runsTo_of_runs ((ho.realized hframe).runs_up ht hP hQ hb hz hL o trivial) _ rfl le_rfl

/-- For a tree within the cap, the backward tour returns to the start at the supplied position. -/
theorem Oracle.runsTo_down {x : σ × κ} {u v : List (σ × κ)}
    (hL : (tour p).marks true h z = u ++ x :: v) (hK : ((tour p).marks true h z).length ≤ K p)
    (o : Option β) :
    (tourProc).RunsTo p oracle (⟨.chk true, K p + 1, v.length, z.2, .enter⟩, o) z.1
      ((tour p).out (some (.inr x.2)), x.1) :=
  runsTo_of_runs ((ho.realized hframe).runs_down ht hP hQ hb hz hL hK o trivial) _ rfl le_rfl

/-- The backward tour reports failure and restores the shared state at an out-of-range position
or when the tree exceeds the cap. -/
theorem Oracle.runsTo_down_none {tok : ℕ} (htok : tok ≤ K p)
    (hL : K p < ((tour p).marks true h z).length ∨ ((tour p).marks true h z).length ≤ tok)
    (o : Option β) :
    (tourProc).RunsTo p oracle (⟨.chk true, K p + 1, tok, z.2, .enter⟩, o) z.1
      ((tour p).out none, z.1) :=
  runsTo_of_runs ((ho.realized hframe).runs_down_none ht hP hQ hb hz htok hL o trivial) _ rfl le_rfl

/-- At a halted sink, inverse traversal reads the reverse position in the marked
starts. An overflowing tree or an absent position returns to the sink. -/
theorem Oracle.runsTo_down_at {tok : ℕ} (htok : tok ≤ K p) (o : Option β) :
    let starts := (tour p).marks true h z
    (tourProc).RunsTo p oracle (⟨.chk true, K p + 1, tok, z.2, .enter⟩, o) z.1
      (if starts.length ≤ K p then
        starts.reverse[tok]?.elim ((tour p).out none, z.1)
          (fun x => ((tour p).out (some (.inr x.2)), x.1))
      else ((tour p).out none, z.1)) := by
  intro starts
  by_cases hk : starts.length ≤ K p ∧ tok < starts.length
  · let j := starts.length - (tok + 1)
    have hj : j < starts.length := by
      have := hk.2
      dsimp only [j]
      omega
    let x := starts[j]
    let u := starts.take j
    let v := starts.drop (j + 1)
    have hL : starts = u ++ x :: v := by
      change starts = starts.take j ++ starts[j] :: starts.drop (j + 1)
      rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
    have hv : v.length = tok := by
      change (starts.drop (j + 1)).length = tok
      rw [List.length_drop]
      have := hk.2
      dsimp only [j]
      omega
    have hpos : starts.reverse[tok]? = some x := by
      rw [List.getElem?_reverse hk.2]
      change starts[starts.length - 1 - tok]? = some starts[j]
      have he : starts.length - 1 - tok = j := by
        dsimp only [j]
        omega
      rw [he]
      exact List.getElem?_eq_getElem hj
    have run := ho.runsTo_down (hstart := hstart) (hview := hview)
      hframe ht hP hQ hb hz hL hk.1 o
    rw [hv] at run
    rwa [ite_eq_left hk.1, hpos]
  · have hfail : K p < starts.length ∨ starts.length ≤ tok := by omega
    have run := ho.runsTo_down_none (hstart := hstart) (hview := hview)
      hframe ht hP hQ hb hz htok hfail o
    split
    · have hnone : starts.reverse[tok]? = none := List.getElem?_eq_none (by
        rw [List.length_reverse]
        exact hfail.resolve_left (by omega))
      rwa [hnone]
    · exact run

/-- The tally reports up to the cap and returns to the last state's shared registers. -/
theorem Oracle.runsTo_tally (o : Option β) :
    (tourProc).RunsTo p oracle (⟨.tally, K p + 1, 0, z.2, .enter⟩, o) z.1
      ((tour p).out (some (.inl (min (K p) ((tour p).marks true h z).length))), z.1) :=
  runsTo_of_runs ((ho.realized hframe).runs_tally ht hP hQ hb hz o trivial) _ rfl le_rfl

end Correctness

end Oracle

end Tour

end Turing.MultiTapeTM
