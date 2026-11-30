/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module

import all CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.LayerScan
import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.MinIsolation
import all CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.NativeReplay
import all CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.NativeLayerSweep
import all CslibFrontier.Computability.Machines.AuxPDA.Sequential
import all CslibFrontier.Computability.Machines.AuxPDA.StackTransfer

/-!
# Tests for min-isolation of proof trees in layered semi-unbounded circuits

Checked witnesses exercising:
1. A concrete two-AND-level normal-form circuit with multiple distinct proof trees per true gate,
   a false gate with no proof trees, an explicit isolating seed, and the Justesen-family
   existence and weight bounds.
2. A fan-in-two AND gate with duplicate inputs (`binary c c`), verifying that min-isolation
   still isolates the gate when `c` is isolated.
3. The `x₁ ∨ x₂` counterexample showing that dropping the AND-first-layer normal-form condition
   leaves two distinct weight-0 proof trees under every code and every seed, whereas inserting an
   AND layer above the leaves restores min-isolation.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.SemiUnboundedMinIsolation

open Cslib.Circuits.Boolean
open Cslib.BitString
open Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit

/-! ## 1. A two-AND-level normal-form circuit with multiple proof trees and a false gate

Gates on `Fin 9`:
* Layer 0 (leaves): `0 = true`, `1 = true`, `2 = false`.
* Layer 1 (AND-level 0):
  - `3 = AND(0, 1)` (true)
  - `4 = AND(0)` (true, unary)
  - `5 = AND(0, 2)` (false)
* Layer 2 (OR-level 0):
  - `6 = OR(3, 4, 5)` (true, two distinct proof trees via `3` and `4`)
* Layer 3 (AND-level 1):
  - `7 = AND(6, 6)` (true, duplicate-child binary AND gate: 4 distinct proof trees!)
* Layer 4 (OR-level 1):
  - `8 = OR(7)` (true, 4 distinct proof trees)
-/

private def exLayer : Fin 9 → ℕ
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => 0
  | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => 1
  | ⟨6, _⟩ => 2
  | ⟨7, _⟩ => 3
  | ⟨8, _⟩ => 4

private def exKind : Fin 9 → GateKind (Fin 9)
  | ⟨0, _⟩ => .leaf true
  | ⟨1, _⟩ => .leaf true
  | ⟨2, _⟩ => .leaf false
  | ⟨3, _⟩ => .and (.binary 0 1)
  | ⟨4, _⟩ => .and (.unary 0)
  | ⟨5, _⟩ => .and (.binary 0 2)
  | ⟨6, _⟩ => .or
  | ⟨7, _⟩ => .and (.binary 6 6)
  | ⟨8, _⟩ => .or

private def exOrChild : Fin 9 → Fin 9 → Prop
  | ⟨6, _⟩, c => c = 3 ∨ c = 4 ∨ c = 5
  | ⟨8, _⟩, c => c = 7
  | _, _ => False

private def exCircuit : LayeredSemiUnboundedCircuit (Fin 9) where
  layer := exLayer
  kind := exKind
  orChild := exOrChild
  layer_andUnary := by
    intro g c h
    fin_cases g <;> cases h
    decide
  layer_andBinary := by
    intro g l r h
    fin_cases g <;> cases h <;> decide
  layer_orChild := by
    intro g c hg hc
    fin_cases g <;> cases hg
    · rcases hc with rfl | rfl | rfl <;> decide
    · cases hc; decide

private theorem exCircuit_inNormalForm : exCircuit.InNormalForm where
  leaf_of_layer_zero := by
    intro g h
    fin_cases g <;>
      first
      | exact ⟨_, rfl⟩
      | (simp [exCircuit, exLayer] at h)
  and_of_odd := by
    intro g h
    fin_cases g <;>
      first
      | exact ⟨_, rfl⟩
      | (exfalso; rcases h with ⟨k, hk⟩; simp only [exCircuit, exLayer] at hk; omega)
  or_of_pos_even := by
    intro g hpos heven
    fin_cases g <;>
      first
      | rfl
      | (exfalso; rcases heven with ⟨k, hk⟩; simp only [exCircuit, exLayer] at hpos hk; omega)

-- Two distinct proof trees for OR gate 6 (via AND gates 3 and 4).
private def pt3 : exCircuit.ProofTree 3 :=
  .andBinary rfl (.leaf rfl) (.leaf rfl)

private def pt4 : exCircuit.ProofTree 4 :=
  .andUnary rfl (.leaf rfl)

private def pt6Via3 : exCircuit.ProofTree 6 :=
  .orChoice rfl (Or.inl rfl) pt3

private def pt6Via4 : exCircuit.ProofTree 6 :=
  .orChoice rfl (Or.inr (Or.inl rfl)) pt4

-- Two distinct proof trees for duplicate-input AND gate 7 (different subtrees on each side).
private def pt7Left : exCircuit.ProofTree 7 :=
  .andBinary rfl pt6Via3 pt6Via3

private def pt7Mixed : exCircuit.ProofTree 7 :=
  .andBinary rfl pt6Via3 pt6Via4

-- The repeated child of this AND gate contributes one OR choice per occurrence.
open Classical in
example :
    exCircuit.replayProofTree (fun _ => 1) (2 ^ (exCircuit.layer 7 + 1) - 1) [7] [3, 3] =
      some (pt7Left.weight (fun _ => 1)) :=
  pt7Left.replay_choices_of_layer (fun _ => 1)

open Classical in
example : exCircuit.replayProofTree (fun _ => 1) 1 [6] [] = none := by
  simp only [replayProofTree]
  rfl

example : pt6Via3 ≠ pt6Via4 := by
  intro h
  cases h

example : pt7Left ≠ pt7Mixed := by
  intro h
  cases h

-- Gate 8 evaluates to `true`, while gate 5 evaluates to `false` and has no proof trees.
example : exCircuit.Eval 8 :=
  (exCircuit.eval_iff_nonempty_proofTree 8).mpr ⟨.orChoice rfl rfl pt7Left⟩

example : ¬exCircuit.Eval 5 ∧ IsEmpty (exCircuit.ProofTree 5) := by
  have h5 : ¬exCircuit.Eval 5 := by
    rw [exCircuit.eval_andBinary (rfl : exCircuit.kind 5 = .and (.binary 0 2))]
    rintro ⟨_, h2⟩
    rw [exCircuit.eval_leaf (rfl : exCircuit.kind 2 = .leaf false)] at h2
    cases h2
  refine ⟨h5, ⟨fun t => h5 ((exCircuit.eval_iff_nonempty_proofTree 5).mpr ⟨t⟩)⟩⟩

-- A concrete 1-bit code and seed isolate `exCircuit`, separating `pt6Via3` (weight 0) from
-- `pt6Via4` (weight 1) and giving `pt7Left` strictly smaller weight than `pt7Mixed`.
private def exCode : Fin 9 → Fin 1 → Bool
  | ⟨4, _⟩, _ => true
  | _, _ => false

private def exSeed : Fin 1 → Bool := fun _ => true

example :
    pt6Via3.weight (exCircuit.seededGateWeight exCode exSeed) = 0 ∧
    pt6Via4.weight (exCircuit.seededGateWeight exCode exSeed) = 1 ∧
    pt7Left.weight (exCircuit.seededGateWeight exCode exSeed) = 0 ∧
    pt7Mixed.weight (exCircuit.seededGateWeight exCode exSeed) = 1 := by
  decide

private theorem exCircuit_isMinIsolating :
    exCircuit.IsMinIsolating (exCircuit.seededGateWeight exCode exSeed) := by
  apply exCircuit.isMinIsolating_of_separated
  intro g hgor u v hcu hcv hne tu tv _ _
  fin_cases g <;> cases hgor
  · have hno5 : ∀ t : exCircuit.ProofTree 5, False := fun t => by
      have h5 : exCircuit.Eval 5 := (exCircuit.eval_iff_nonempty_proofTree 5).mpr ⟨t⟩
      rw [exCircuit.eval_andBinary (rfl : exCircuit.kind 5 = .and (.binary 0 2))] at h5
      rw [exCircuit.eval_leaf (rfl : exCircuit.kind 2 = .leaf false)] at h5
      exact Bool.false_ne_true h5.2
    have huniq3 (t : exCircuit.ProofTree 3) : t = pt3 := by
      cases t with
      | leaf h => cases h
      | andUnary h _ => cases h
      | orChoice h _ _ => cases h
      | andBinary h tl tr =>
        cases h
        cases tl with
        | leaf _ =>
          cases tr with
          | leaf _ => rfl
          | andUnary h _ => cases h
          | andBinary h _ _ => cases h
          | orChoice h _ _ => cases h
        | andUnary h _ => cases h
        | andBinary h _ _ => cases h
        | orChoice h _ _ => cases h
    have huniq4 (t : exCircuit.ProofTree 4) : t = pt4 := by
      cases t with
      | leaf h => cases h
      | andBinary h _ _ => cases h
      | orChoice h _ _ => cases h
      | andUnary h ts =>
        cases h
        cases ts with
        | leaf _ => rfl
        | andUnary h _ => cases h
        | andBinary h _ _ => cases h
        | orChoice h _ _ => cases h
    rcases hcu with rfl | rfl | rfl <;> rcases hcv with rfl | rfl | rfl
    · exact (hne rfl).elim
    · rw [huniq3 tu, huniq4 tv]; decide
    · exact (hno5 tv).elim
    · rw [huniq4 tu, huniq3 tv]; decide
    · exact (hne rfl).elim
    · exact (hno5 tv).elim
    · exact (hno5 tu).elim
    · exact (hno5 tu).elim
    · exact (hno5 tu).elim
  · rcases hcu with rfl; rcases hcv with rfl
    exact (hne rfl).elim

-- Layer 2 contains the OR gate with alternative proof trees. The isolating weight makes the
-- exact tally select a single transcript even though the gate admits multiple valid trees.
open Classical in
example :
    let w := exCircuit.seededGateWeight exCode exSeed
    let trueGates := Finset.univ.filter
      (fun g : {g // exCircuit.layer g = 2} => exCircuit.Eval g.val)
    ∃! t : LayerTranscript exCircuit 2, t.selected.card = trueGates.card ∧
      (∑ g ∈ t.selected, t.weightAt w g) =
        ∑ g ∈ trueGates, (LayerTranscript.minimum exCircuit 2 w).weightAt w g := by
  simpa only [LayerTranscript.selected_minimum] using
    exCircuit.existsUnique_layerTranscript_of_min_isolation 2 _
      (fun g => exCircuit_isMinIsolating g.val)

example :
    let w := exCircuit.seededGateWeight exCode exSeed
    (LayerTranscript.minimum exCircuit 2 w).weightAt w ⟨6, rfl⟩ = 0 := by
  intro w
  have htrue := (exCircuit.eval_iff_nonempty_proofTree 6).mpr ⟨pt6Via3⟩
  obtain ⟨p, hp, heq⟩ := LayerTranscript.weightAt_minimum (k := 2) (w := w) ⟨6, rfl⟩ htrue
  rw [heq]
  exact Nat.eq_zero_of_le_zero (isMinOn_univ_iff.mp hp pt6Via3)

-- This layer contains an OR gate with two valid choice sequences.
open Classical in
example :
    ∃! b : LayerChoices exCircuit 2,
      b.Passes (exCircuit.seededGateWeight exCode exSeed)
        (LayerTranscript.minimum exCircuit 2
          (exCircuit.seededGateWeight exCode exSeed)).selected.card
        (∑ g ∈ (LayerTranscript.minimum exCircuit 2
           (exCircuit.seededGateWeight exCode exSeed)).selected,
          (LayerTranscript.minimum exCircuit 2
            (exCircuit.seededGateWeight exCode exSeed)).weightAt
              (exCircuit.seededGateWeight exCode exSeed) g) :=
  existsUnique_layerChoices_of_min_isolation _ (fun g => exCircuit_isMinIsolating g.val)

open Classical in
example :
    LayerChoices.scan (C := exCircuit) (k := 2) (fun _ => 1) (fun _ => some [3])
      ⟨6, rfl⟩ [⟨6, rfl⟩] ⟨0, 0, none⟩ = some ⟨1, 4, some 4⟩ := by
  have h : replayAtLayerGate (C := exCircuit) (k := 2) (fun _ => 1) ⟨6, rfl⟩ [3] = some 4 :=
    pt6Via3.replay_choices_of_layer (fun _ => 1)
  simp only [LayerChoices.scan, scanWeights, h, Option.map_some]
  rfl

-- A skipped target has no recorded weight.
open Classical in
example :
    LayerChoices.scan (C := exCircuit) (k := 2) (fun _ => 1) (fun _ => none)
      ⟨6, rfl⟩ [⟨6, rfl⟩] ⟨0, 0, none⟩ = some ⟨0, 0, none⟩ := rfl

-- A selected gate whose certificate is missing fails the scan.
open Classical in
example :
    LayerChoices.scan (C := exCircuit) (k := 2) (fun _ => 0) (fun _ => some [])
      ⟨6, rfl⟩ [⟨6, rfl⟩] ⟨0, 0, none⟩ = none := by
  simp only [LayerChoices.scan]
  rfl

private instance : DecidableRel exCircuit.orChild := fun
  | ⟨6, _⟩, c => inferInstanceAs (Decidable (c = 3 ∨ c = 4 ∨ c = 5))
  | ⟨8, _⟩, c => inferInstanceAs (Decidable (c = 7))
  | ⟨0, _⟩, _ | ⟨1, _⟩, _ | ⟨2, _⟩, _ | ⟨3, _⟩, _ | ⟨4, _⟩, _ | ⟨5, _⟩, _ |
    ⟨7, _⟩, _ => inferInstanceAs (Decidable False)

-- A later smaller child clears an earlier tie. Nonchildren are never queried.
example :
    exCircuit.runNextLayerController (m := List) 1 (fun _ => 1)
      (fun g => if g = 3 ∨ g = 4 then [some 4] else if g = 5 then [some 0] else []) =
      [some ⟨1, 1, none⟩] := rfl

-- A completed tie check returns one negative verdict; a failed query has no outcome.
example :
    exCircuit.runNextLayerController (m := List) 1 (fun _ => 1)
      (fun g => if g = 3 ∨ g = 4 then [some 4] else if g = 5 then [none] else []) =
      [none] := rfl

example :
    exCircuit.runNextLayerController (m := List) 1 (fun _ => 1)
      (fun g => if g = 3 ∨ g = 4 then [some 4] else []) = [] := rfl

-- The two occurrences of the repeated AND child each retain callback multiplicity.
example :
    exCircuit.runNextLayerController (m := List) 2 (fun _ => 1)
      (fun g => if g = 6 then [some 3, some 3] else []) =
      List.replicate 4 (some ⟨1, 7, none⟩) := rfl

-- A repeated input is requested again after the first reply, with its weight retained.
example :
    let initial : NextLayerState (Fin 9) := ⟨7, some ⟨0, 0, none⟩, .inspect⟩
    let after := initial.continueQuery (.andFirst 6 1) (some 3)
    exCircuit.nextLayerAction 2 (fun _ => 1) initial = .query 6 (.andFirst 6 1) ∧
      exCircuit.nextLayerAction 2 (fun _ => 1) after = .query 6 (.record 4) := by
  exact ⟨rfl, rfl⟩

-- The numeric OR cursor skips a nonchild, requests a child, and finishes at the bound.
example :
    let tally : Option LayerScanTally := some ⟨1, 7, none⟩
    let request (cursor : ℕ) : LayerActionRequest :=
      ⟨⟨6, tally, .orChildren cursor 0 none⟩, 1, []⟩
    (request 0).forCircuit exCircuit (by decide) =
        .advance ⟨6, tally, .orChildren 1 0 none⟩ ∧
      (request 3).forCircuit exCircuit (by decide) = .query 3 (.orChild 3 0 none) ∧
      (request 9).forCircuit exCircuit (by decide) = .advance ⟨7, tally, .inspect⟩ := by
  exact ⟨rfl, rfl, rfl⟩

-- A rejected sweep and an accepted false child have distinct controller results.
open Turing Turing.MultiTapeTM in
example :
    let state : NextLayerState (Fin 9) := ⟨7, some ⟨2, 10, none⟩, .inspect⟩
    let resume : NextLayerResume (Fin 9) := .andFirst 6 1
    let ctx : LayerReplyContext := ⟨state.parent, state.tally, resume.mapIndex Fin.val⟩
    let word := encLayerReplyInput (ctx, some (some 3))
    let next := (state.continueQuery resume (some 3)).mapIndex Fin.val
    applyLayerReply (ctx, none) = none ∧
      applyLayerReply (ctx, some none) = some ⟨8, state.tally, .inspect⟩ ∧
      ∃ (k : ℕ) (Q : Type) (tm : MultiTapeTM (k + 1) Bool Q) (clock space : ℕ),
        ReplayBufferedQuery tm (encBits [true]) word
          (encOption encNextLayerState (some next)) clock space := by
  intro state resume ctx word next
  refine ⟨rfl, rfl, ?_⟩
  obtain ⟨k, Q, _, tm, B, D, W, h⟩ := exists_layerReplyQuery encBits word.length
  let n := (encBits [true]).length
  have hwidth : word.length ≤ word.length * (n.log2 + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  refine ⟨k, Q, tm, B * (n + 1) ^ D, W * (n.log2 + 1), ?_⟩
  dsimp only [next]
  rw [← applyLayerReply_of_indexed state resume (some 3)]
  exact @h (ctx, some (some 3)) [true] hwidth

-- One stored state prepares the child request and the continuation for its reply.
open Cslib.Code.JustesenFamily in
example (seed : Fin (codeLength 9 0) → Bool) :
    let sweep : LayerSweepRequest := ⟨9, 2, 0, List.ofFn seed, 17, 253⟩
    let tally : Option LayerScanTally := some ⟨2, 10, none⟩
    let state : NextLayerState (Fin 9) := ⟨7, tally, .andRight 6 4⟩
    let call : LayerChildCommand := ⟨⟨7, tally, .record 4⟩, ⟨9, 2, 6, List.ofFn seed, 17, 253⟩⟩
    sweep.command exCircuit (by decide) (some (state.mapIndex Fin.val)) = some (.child call) ∧
      applyLayerReply (call.resume, some (some 3)) = some ⟨8, some ⟨3, 17, none⟩, .inspect⟩ ∧
      sweep.command exCircuit (by decide) none = none ∧
      sweep.command exCircuit (by decide) (some ⟨9, none, .inspect⟩) = some (.done none) := by
  intro sweep tally state call
  refine ⟨?_, rfl, rfl, rfl⟩
  rw [sweep.command_of_indexed exCircuit (by decide) seed rfl state]
  rfl

-- The prepared loop drops the rejected trace while retaining both equal successful traces
-- and the accepted trace that reports a false child.
example (seed : List Bool) :
    let r : LayerSweepRequest := ⟨9, 2, 0, seed, 17, 253⟩
    let state : NextLayerState ℕ := ⟨7, some ⟨2, 10, none⟩, .andRight 6 4⟩
    let call (q : LayerSweepRequest) : List (Option (Option ℕ)) :=
      if q.target = 6 then [none, some (some 3), some none, some (some 3)] else []
    r.runPreparedFrom exCircuit (by decide) call 3 (some state) =
      [some ⟨3, 17, none⟩, some ⟨2, 10, none⟩, some ⟨3, 17, none⟩] := rfl

-- A tied minimum has both completion routing flags and a one-bit result tag.
open Turing Turing.MultiTapeTM in
example :
    let rejected := encOption encLayerControllerCommand none
    let tied := encOption encLayerControllerCommand (some (.done none))
    let read (high : Bool) (word : List Bool) :=
      (layerRouteFlagT high).run (layerRouteFlagT high).q₀ word
    read true rejected = [false] ∧ read false rejected = [false] ∧
      read true tied = [true] ∧ read false tied = [true] ∧
      (layerCommandValueT false).run (layerCommandValueT false).q₀ tied = [true] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

-- Selecting a longer child ID retains the seed and the nonzero count and weight sum.
open Turing Turing.MultiTapeTM in
example :
    let context : LayerSweepRequest := ⟨130, 4, 0, [true, false, true], 17, 253⟩
    let expected : LayerSweepRequest := ⟨130, 4, 129, [true, false, true], 17, 253⟩
    let word := encLayerSweepRetarget (129, context)
    (encLayerSweepRequest expected).length ≤ word.length ∧
      ∃ (k : ℕ) (Q : Type) (tm : MultiTapeTM (k + 1) Bool Q) (clock space : ℕ),
        ReplayBufferedQuery tm (encBits [true]) word (encLayerSweepRequest expected)
          clock space := by
  intro context expected word
  refine ⟨context.retarget_length_le 129, ?_⟩
  obtain ⟨k, Q, _, tm, B, D, W, h⟩ := exists_layerSweepRetargetQuery encBits word.length
  have hwidth : word.length ≤ word.length * (((encBits [true]).length).log2 + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  let n := (encBits [true]).length
  have hSelected : context.retarget 129 = expected := rfl
  refine ⟨k, Q, tm, B * (n + 1) ^ D, W * (n.log2 + 1), ?_⟩
  rw [← hSelected]
  exact @h context 129 [true] hwidth

-- The appended layout has concrete disjoint space for the retained controller word.
example :
    let bank := LayerSweepRequestWriterTapes.appended 3 1 (1 : Fin 3)
    bank.copy 0 = 1 ∧ bank.copy 1 = 4 ∧ bank.framing 0 = 5 ∧
      bank.framing 1 = 6 ∧ bank.copy 2 = 7 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

-- Replacing a longer request with a shorter one clears the old suffix and preserves the
-- source word and the separate marker tape.
open Turing Turing.MultiTapeTM in
example :
    let copy : Fin 3 ↪ Fin 4 := Fin.castAddEmb 1
    let before := wordsCfgAt [false] 0 (none : Option Unit)
      ![[true, true, true], [false], [], [true, false]] [true]
    let tm := replaceWorkWord copy true
    let after := tm.runFrom (before.withState (some tm.q₀)) 28
    after.Halted ∧ after.inputPos = 0 ∧ after.output = [true] ∧
      after.workTapes (copy 0) = tapeOfList [false] ∧
      after.workTapes (copy 0) 1 = none ∧
      after.workTapes (copy 1) = tapeOfList [false] ∧
      after.workTapes (copy 2) = tapeOfList [] ∧
      after.workTapes 3 = tapeOfList [true, false] := by
  intro copy before tm after
  have hw (i : Fin 3) :
      before.workTapes (copy i) = tapeOfList (![[true, true, true], [false], []] i) := by
    fin_cases i <;> rfl
  have hp (i : Fin 3) : before.workTapePos (copy i) = 0 := rfl
  have hr := (runsBetween_replaceWorkWord copy true before [true, true, true] [false] hw hp).1
  change after = _ at hr
  rw [hr]
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Cfg.withState, Function.update_self]
  · change Function.update before.workTapes (copy 0) (tapeOfList [false]) (copy 0) 1 = none
    rw [Function.update_self]
    rfl
  · have h : copy 1 ≠ copy 0 := copy.injective.ne (by decide)
    simp only [Cfg.withState, Function.update_of_ne h]
    exact hw 1
  · have h : copy 2 ≠ copy 0 := copy.injective.ne (by decide)
    simp only [Cfg.withState, Function.update_of_ne h]
    exact hw 2
  · have h : (3 : Fin 4) ≠ copy 0 := by decide
    simp only [Cfg.withState, Function.update_of_ne h]
    rfl

-- The stored OR query validates both IDs and returns the child's reversed push word.
example :
    exCircuit.replayOrWords (finWord (N := 9) 6, finWord (N := 9) 3) =
      some (finWord (3 : Fin 9)).reverse ∧
    exCircuit.replayOrWords (finWord (N := 9) 6, finWord (N := 9) 2) = none ∧
    exCircuit.replayOrWords ([], finWord (N := 9) 3) = none ∧
    exCircuit.replayOrWords (finWord (N := 9) 6, [true, true, true, true]) = none := by decide

-- The online replay chooses one OR child and visits the remaining gates deterministically.
example :
    exCircuit.replayOnlineFrom (fun _ => 1) 7 [6] [some 3, none, none, none] 0 =
      some 4 := rfl

example :
    exCircuit.replayOnlineFrom (fun _ => 1) 7 [6] [some 3, some 0, none, none] 0 =
      none := rfl

-- Fixed-width branch words distinguish a valid index from an unused value and a short word.
example : decodeFinWord (N := 5) [true, false, false] = some 4 := rfl
example : decodeFinWord (N := 5) [true, false, true] = none := rfl
example : decodeFinWord (N := 5) [false, false] = none := rfl

-- A valid OR edge reverses the whole word, including the padding of the child ID.
example : exCircuit.replayOrFrame 6 [false, false, true, true] =
    some [true, true, false, false] := rfl
example : exCircuit.replayOrFrame 6 [false, false, false, true] = none := rfl
example : exCircuit.replayOrFrame 6 [true, false, false, true] = none := rfl

-- A binary AND pushes right then left, so the left child is the top frame.
example :
    exCircuit.replayStackVisit none (pendingGateBits (N := 9) [3, 4]) =
      some (pendingGateBits (N := 9) [0, 1, 4]) := rfl

-- With unit gate weights, the shorter child tree uniquely minimizes the next layer.
example :
    exCircuit.checkNextLayer (k := 1) (fun _ => 1)
      (fun c => if c = 3 then some 3 else if c = 4 then some 2 else none)
      (List.finRange 9) [⟨6, rfl⟩] = some ⟨1, 3, none⟩ := rfl

-- With zero gate weights, both true children minimize the OR tree and the scan rejects.
example :
    exCircuit.checkNextLayer (k := 1) (fun _ => 0)
      (fun c => if c = 3 ∨ c = 4 then some 0 else none)
      (List.finRange 9) [⟨6, rfl⟩] = none := rfl

-- The Justesen family isolates `exCircuit` with explicit seed-length and magnitude bounds.
example :
    ∃ seed : Fin (Cslib.Code.JustesenFamily.codeLength 9 0) → Bool,
      exCircuit.IsMinIsolating (exCircuit.generatedGateWeight seed) ∧
      ∀ g : Fin 9,
        exCircuit.generatedGateWeight seed g <
          6 ^ (1 + Cslib.Code.JustesenFamily.codeLength 9 0) := by
  obtain ⟨seed, hseed⟩ := exCircuit.exists_generatedGateWeight_isMinIsolating exCircuit_inNormalForm
  refine ⟨seed, hseed, fun g => ?_⟩
  have h1 : exCircuit.andLevel g ≤ 1 ∨ g = 8 := by fin_cases g <;> decide
  rcases h1 with hle1 | rfl
  · exact (exCircuit.generatedGateWeight_lt_pow seed g).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  · change 0 < _
    positivity

-- The collision bound on the two satisfied AND-level-0 children `3` and `4` of OR gate `6`.
example :
    have h3 : exCircuit.Eval 3 := (exCircuit.eval_iff_nonempty_proofTree 3).mpr ⟨pt3⟩
    have h4 : exCircuit.Eval 4 := (exCircuit.eval_iff_nonempty_proofTree 4).mpr ⟨pt4⟩
    (Finset.univ.filter fun seed =>
      exCircuit.minProofTreeWeight exCode seed h3 =
        exCircuit.minProofTreeWeight exCode seed h4).card ≤ 1 := by
  intro h3 h4
  have h := exCircuit.card_tyingSeeds_le exCircuit_inNormalForm exCode
    (u := 3) (v := 4) rfl rfl rfl h3 h4
  simpa [show hammingDist (exCode 3) (exCode 4) = 1 by decide] using h

-- Uniform polynomial magnitude bound for logarithmic AND-depth circuits (checked at `c = 1`).
example :
    ∃ D : ℕ, ∀ (seed : Fin (Cslib.Code.JustesenFamily.codeLength 9 0) → Bool) (g : Fin 9),
      exCircuit.generatedGateWeight seed g < (2 * (9 + 1)) ^ D := by
  obtain ⟨D, hD⟩ := generatedGateWeight_polynomial_of_log_depth 1
  refine ⟨D, fun seed g => hD 9 exCircuit seed g ?_⟩
  fin_cases g <;> decide

/-! ## 2. Negative test of normal form: `x₁ ∨ x₂` without an AND first layer

Gates on `Fin 3`:
* Layer 0 (leaves): `0 = true` (`x₁`), `1 = true` (`x₂`).
* Layer 1 (OR gate directly above leaves): `2 = OR(0, 1)`.

This violates `InNormalForm` (layer 1 is odd, yet gate `2` is `.or`). Both proof trees of gate `2`
contain no AND gates and therefore have weight `0` under every code and every seed, so no seed
min-isolates `x₁ ∨ x₂`.
-/

private def x1OrX2 : LayeredSemiUnboundedCircuit (Fin 3) where
  layer
    | ⟨0, _⟩ | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => 1
  kind
    | ⟨0, _⟩ => .leaf true
    | ⟨1, _⟩ => .leaf true
    | ⟨2, _⟩ => .or
  orChild
    | ⟨2, _⟩, c => c = 0 ∨ c = 1
    | _, _ => False
  layer_andUnary := by
    intro g c h
    fin_cases g <;> cases h
  layer_andBinary := by
    intro g l r h
    fin_cases g <;> cases h
  layer_orChild := by
    intro g c hg hc
    fin_cases g <;> cases hg
    rcases hc with rfl | rfl <;> decide

example : ¬x1OrX2.InNormalForm := by
  intro h
  obtain ⟨inp, hinp⟩ := h.and_of_odd (g := 2) (by decide : Odd (x1OrX2.layer 2))
  cases hinp

example : x1OrX2.Eval 2 :=
  (x1OrX2.eval_or rfl).mpr ⟨0, Or.inl rfl, (x1OrX2.eval_leaf rfl).mpr rfl⟩

example (ℓ : ℕ) (code : Fin 3 → Fin ℓ → Bool) (seed : Fin ℓ → Bool) :
    ¬x1OrX2.IsMinIsolating (x1OrX2.seededGateWeight code seed) := by
  intro hiso
  have heval : x1OrX2.Eval 2 :=
    (x1OrX2.eval_or rfl).mpr ⟨0, Or.inl rfl, (x1OrX2.eval_leaf rfl).mpr rfl⟩
  let w := x1OrX2.seededGateWeight code seed
  let t₀ : x1OrX2.ProofTree 0 := .leaf rfl
  let t₁ : x1OrX2.ProofTree 1 := .leaf rfl
  have hle (u : Fin 3) (_ : x1OrX2.orChild 2 u) (p : x1OrX2.ProofTree u) :
      t₀.weight w ≤ p.weight w := Nat.zero_le _
  have huniq (p : x1OrX2.ProofTree 0) (_ : IsMinOn (ProofTree.weight w) Set.univ p) :
      p = t₀ := by
    cases p <;> first | rfl | contradiction
  have hstrict := (x1OrX2.existsUnique_isMinOn_orChoice_iff w (g := 2) rfl
    (Or.inl rfl) t₀ hle huniq).mp (hiso 2 heval)
  exact (Nat.lt_irrefl 0) (hstrict 1 (Or.inr rfl) (by decide) t₁)

-- Inserting a layer of unary AND gates above `x₁, x₂` restores normal form and min-isolation.
private def x1OrX2NormalForm : LayeredSemiUnboundedCircuit (Fin 5) where
  layer
    | ⟨0, _⟩ | ⟨1, _⟩ => 0
    | ⟨2, _⟩ | ⟨3, _⟩ => 1
    | ⟨4, _⟩ => 2
  kind
    | ⟨0, _⟩ => .leaf true
    | ⟨1, _⟩ => .leaf true
    | ⟨2, _⟩ => .and (.unary 0)
    | ⟨3, _⟩ => .and (.unary 1)
    | ⟨4, _⟩ => .or
  orChild
    | ⟨4, _⟩, c => c = 2 ∨ c = 3
    | _, _ => False
  layer_andUnary := by
    intro g c h
    fin_cases g <;> cases h <;> decide
  layer_andBinary := by
    intro g l r h
    fin_cases g <;> cases h
  layer_orChild := by
    intro g c hg hc
    fin_cases g <;> cases hg
    rcases hc with rfl | rfl <;> decide

private theorem x1OrX2NormalForm_inNormalForm : x1OrX2NormalForm.InNormalForm where
  leaf_of_layer_zero := by
    intro g h
    fin_cases g <;>
      first
      | exact ⟨_, rfl⟩
      | (simp [x1OrX2NormalForm] at h)
  and_of_odd := by
    intro g h
    fin_cases g <;>
      first
      | exact ⟨_, rfl⟩
      | (exfalso; rcases h with ⟨k, hk⟩; simp only [x1OrX2NormalForm] at hk; omega)
  or_of_pos_even := by
    intro g hp he
    fin_cases g <;>
      first
      | rfl
      | (exfalso; rcases he with ⟨k, hk⟩; simp only [x1OrX2NormalForm] at hp hk; omega)

example :
    ∃ seed, x1OrX2NormalForm.IsMinIsolating (x1OrX2NormalForm.generatedGateWeight seed) :=
  x1OrX2NormalForm.exists_generatedGateWeight_isMinIsolating x1OrX2NormalForm_inNormalForm

-- Two occurrences of the same child both contribute to a binary AND proof tree.
example : andMinimumWeight 1 (fun (_ : Unit) => some 3) (.binary () ()) = some 7 := rfl

example :
    andMinimumWeight 1 (fun b : Bool => if b then some 3 else none) (.binary true false) =
      none := rfl

-- False children never count, including when the least finite weight is zero.
example : ([none, none] : List (Option ℕ)).foldl OrMinimum.step none = none := rfl

example :
    [some 4, some 4, none, some 0].foldl OrMinimum.step none = some ⟨0, false⟩ := rfl

example :
    [some 0, none, some 2, some 0].foldl OrMinimum.step none = some ⟨0, true⟩ := rfl

open Turing Turing.CountingAuxPDA in
private def markedFrameCfg : AuxPDA.Cfg 1 Bool Bool Unit [] where
  tapes := { Turing.Cfg.init () [] with
    workTapes := fun _ i => if 0 ≤ i ∧ i < 3 then some false else none }
  stack := [false]

-- The frame reader observes the bits actually written by the native guessing phase.
open Turing.CountingAuxPDA in
example :
    (((guessWorkWord (0 : Fin 1)).runBranch markedFrameCfg [1, 0, 0, 0]).bind
      (fun out => decodeFinWord (N := 5) (readGateFrame 5 (out.tapes.workTapes 0) 0))) =
      some 4 := rfl

open Turing.CountingAuxPDA in
example :
    ∃! indices : List ℕ,
      indices ∈ (guessWorkWord (0 : Fin 1)).branches 4 markedFrameCfg ∧
      ∃ out, (guessWorkWord (0 : Fin 1)).runBranch markedFrameCfg indices = some out ∧
        decodeFinWord (N := 5) (readGateFrame 5 (out.tapes.workTapes 0) 0) = some 4 := by
  apply existsUnique_guessGateFrame 0 markedFrameCfg (4 : Fin 5) rfl
  · intro j hj
    change j < 3 at hj
    simp [markedFrameCfg, Turing.Cfg.init, show (j : ℤ) < 3 by omega]
  · rfl

open Turing Turing.CountingAuxPDA in
private def preparedVisitTapes : GateVisitTapes 8 where
  frame := 0
  left := 1
  right := 2
  guess := 3
  status := 4
  tagBits := ![5, 6, 7]

open Turing Turing.CountingAuxPDA in
private def preparedVisitCfg : AuxPDA.Cfg 8 Bool Bool Unit [] where
  tapes := { Turing.Cfg.init () [] with
    workTapes := fun i p =>
      if i = 0 then Turing.tapeOfList [false, false] p
      else if i = 1 then if 0 ≤ p then (Cslib.BitString.lowBits (3 : ℕ).size 1)[p.toNat]? else none
      else if i = 2 then if 0 ≤ p then (Cslib.BitString.lowBits (3 : ℕ).size 2)[p.toNat]? else none
      else if p = 0 then some (i = 4 || i = 5 || i = 7) else none }
  stack := pendingGateBits (N := 3) [2, 0]

open Turing Turing.CountingAuxPDA in
private def preparedVisitNoop : CountingAuxPDA 8 Bool Bool Unit where
  q₀ := ()
  tr _ _ _ _ := [⟨⟨0, fun _ => (none, 0), none, none⟩, .stay⟩]

-- The fixture has the binary-AND tag and the two prepared reversed child frames.
-- The full controller pops and rewinds the parent, then pushes right/left.
open Turing Turing.CountingAuxPDA in
example :
    let tail := preparedVisitNoop.seq
      (dispatch (gateVisitCase preparedVisitTapes preparedVisitNoop)
        (gateVisitKind preparedVisitTapes))
    let frameTape := preparedVisitTapes.frame
    let start := Sequential.left tail
      (Sequential.left (rewindAuxWorkWord frameTape) preparedVisitCfg)
    let machine := gateVisit preparedVisitTapes preparedVisitNoop preparedVisitNoop
    ∃ trace out, machine.HaltsWithin trace.length start ∧
      machine.branches trace.length start = {trace} ∧ machine.runBranch start trace = some out ∧
      out.stack = pendingGateBits (N := 3) [1, 2, 0] ∧
      out.tapes.workTapePos frameTape = 0 ∧
      out.tapes.workTapes frameTape = tapeOfList (finWord (2 : Fin 3)) ∧
      ∀ choices result, machine.runBranch start choices = some result →
        ∀ i, |result.tapes.workTapePos i| ≤ (7 : ℤ) := by
  dsimp only
  let tail := preparedVisitNoop.seq
    (dispatch (gateVisitCase preparedVisitTapes preparedVisitNoop)
      (gateVisitKind preparedVisitTapes))
  let frameTape := preparedVisitTapes.frame
  obtain ⟨hpopClock, popTrace, hpop, _⟩ := popGateRegister_runBranch frameTape preparedVisitCfg
    (2 : Fin 3) [0] [false, false] rfl rfl rfl rfl rfl
  let mid : AuxPDA.Cfg 8 Bool Bool (Unit ⊕ MultiTapeTM.RewindWorkState) [] :=
    ⟨{ preparedVisitCfg.tapes.withState none with
      workTapes := Function.update preparedVisitCfg.tapes.workTapes frameTape
        (tapeOfList (finWord (2 : Fin 3))) }, pendingGateBits (N := 3) [0]⟩
  let afterPop := Sequential.start tail mid
  have htail : ∃ out, tail.runBranch afterPop (List.replicate 8 0) = some out ∧
      out.stack = pendingGateBits (N := 3) [1, 2, 0] ∧ out.tapes.workTapePos frameTape = 0 ∧
      out.tapes.workTapes frameTape = tapeOfList (finWord (2 : Fin 3)) := by
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  obtain ⟨out, hout, hs, hh, hw⟩ := htail
  let inspected : AuxPDA.Cfg 8 Bool Bool Unit [] := ⟨mid.tapes.withState none, mid.stack⟩
  have hinspect : preparedVisitNoop.runBranch (Sequential.start preparedVisitNoop mid) [0] =
      some inspected := rfl
  have hdet (c : AuxPDA.Cfg 8 Bool Bool Unit []) :
      (preparedVisitNoop.actions c).length ≤ 1 := by
    cases h : c.tapes.state <;> simp [actions, h, preparedVisitNoop]
  let cases := gateVisitCase preparedVisitTapes preparedVisitNoop
  let kind : GateKind Unit := .and (.binary () ())
  let checked := Dispatch.start cases kind inspected
  let caseTrace := List.replicate 6 0
  have hcase : ∃ final, (cases kind).runBranch checked caseTrace = some final ∧
      final.Halted := ⟨_, rfl, rfl⟩
  obtain ⟨final, hcaseRun, hhalt⟩ := hcase
  have hcaseDet (c : AuxPDA.Cfg 8 Bool Bool _ []) : ((cases kind).actions c).length ≤ 1 :=
    seq_actions_length_le_one _ _ (pushWorkWord_actions_length_le_one preparedVisitTapes.right)
      (pushWorkWord_actions_length_le_one preparedVisitTapes.left) c
  have hcaseBranches := branches_eq_singleton_of_actions_length_le_one (cases kind)
    hcaseDet hcaseRun hhalt (le_refl caseTrace.length)
  have hcaseClock := haltsWithin_of_runBranch_of_actions_length_le_one (cases kind)
    hcaseDet hcaseRun hhalt
  have hkind : gateVisitKind preparedVisitTapes inspected.tapes.inputSymbol
      inspected.tapes.workTapeSymbols inspected.topSym = kind := rfl
  obtain ⟨hbranches, hclock, hworkspace⟩ := gateVisit_branches preparedVisitTapes preparedVisitNoop
    preparedVisitNoop hdet hpop rfl hinspect rfl hkind caseTrace.length
  change _ = Finset.image _ ((cases kind).branches caseTrace.length checked) at hbranches
  rw [hcaseBranches, Finset.image_singleton] at hbranches
  refine ⟨popTrace ++ List.replicate 8 0, Sequential.right out, ?_, ?_,
    Sequential.runBranch_append (popGateRegister frameTape) tail hpop rfl hout, hs, hh, hw, ?_⟩
  · rw [List.length_append]
    exact hclock hcaseClock
  · rw [List.length_append]
    have htrace : [0] ++ 0 :: caseTrace = List.replicate 8 0 := by decide
    rw [List.append_assoc, htrace] at hbranches
    exact hbranches
  · intro choices result hr i
    have hzero : |(0 : ℤ)| ≤ 0 := by decide
    have hi (js dst) (h : preparedVisitNoop.runBranch
        (Sequential.start preparedVisitNoop mid) js = some dst) :
        ∀ j, |dst.tapes.workTapePos j| ≤ (6 : ℤ) := by
      have hc := haltsWithin_of_runBranch_of_actions_length_le_one _ hdet hinspect rfl
      exact abs_workTapePos_le_of_length_le (r := 0) h (fun _ => hzero)
        ((hc.length_le h).trans (by decide : ([0] : List ℕ).length ≤ 6))
    have hc (js dst) (h : (cases kind).runBranch checked js = some dst) :
        ∀ j, |dst.tapes.workTapePos j| ≤ (6 : ℤ) :=
      abs_workTapePos_le_of_length_le (r := 0) h (fun _ => hzero) (hcaseClock.length_le h)
    have hb := hworkspace (r := 0) (q := 6) (fun _ => hzero) hi hc choices result hr i
    have hn : popTrace.length ≤ 7 := hpopClock.length_le hpop
    exact hb.trans (Int.ofNat_le.mpr (max_le (by simpa only [Nat.zero_add] using hn) (by decide)))

private abbrev resetScratch : List (Fin 8) := [1, 2]

private abbrev resetParent : List Bool := [true, false]

private abbrev resetGuess : List Bool := [false, true]

private abbrev resetWords : Fin 8 → List Bool :=
  ![[false, false], [true, false, true], [], Turing.MultiTapeTM.frame resetParent ++ resetGuess,
    [true], [], [], []]

private abbrev resetOrigins : Fin 8 → ℤ :=
  ![0, 0, 1, -(Turing.MultiTapeTM.frame resetParent).length, 0, 0, 0, 0]

private abbrev resetOffsets : Fin 8 → ℕ := ![0, 3, 0, 0, 0, 0, 0, 0]

open Turing Turing.MultiTapeTM Turing.CountingAuxPDA in
private def packedVisitExit : AuxPDA.Cfg 8 Bool Bool Unit [false, true] :=
  ⟨FreezeInput.atPos 2 (tapesCfg [] resetWords resetOrigins
    (fun i => (resetOffsets i : ℤ) + resetOrigins i) [true]),
    pendingGateBits (N := 3) [2]⟩

-- The OR reset removes the negative-origin prefix, clears a consumed buffer at its
-- frontier and keeps a blank prefix buffer at cell one. The next visit can pop its gate.
open Turing Turing.MultiTapeTM Turing.CountingAuxPDA in
example :
    let reset := restoreGateScratch preparedVisitTapes resetScratch true
    let pop := popGateRegister preparedVisitTapes.frame
    let start := Sequential.start reset packedVisitExit
    ∃ before after clean final, reset.runBranch start before = some clean ∧ clean.Halted ∧
      (reset.seq pop).runBranch (Sequential.left pop start) (before ++ after) = some final ∧
      clean.tapes.workTapes preparedVisitTapes.guess = tapeOfList resetGuess ∧
      clean.tapes.workTapePos preparedVisitTapes.guess = 0 ∧
      clean.tapes.workTapes 1 = (fun _ => none) ∧ clean.tapes.workTapePos 1 = 0 ∧
      clean.tapes.workTapes 2 = (fun _ => none) ∧ clean.tapes.workTapePos 2 = 1 ∧
      final.stack = [] ∧ final.tapes.workTapeSymbols preparedVisitTapes.status = some true ∧
      final.tapes.inputPos = 2 ∧ final.tapes.output = [true] := by
  let reset := restoreGateScratch preparedVisitTapes resetScratch true
  let pop := popGateRegister preparedVisitTapes.frame
  have hpacked (word : List Bool) (hw : some resetParent = some word) :
      packedVisitExit.tapes.workTapes preparedVisitTapes.guess =
        (fun z => tapeOfList (frame word ++ resetGuess) (z + (frame word).length)) ∧
      packedVisitExit.tapes.workTapePos preparedVisitTapes.guess = -(frame word).length := by
    cases hw
    refine ⟨funext fun z => ?_, rfl⟩
    change tapeOfList (frame resetParent ++ resetGuess) (z - -(frame resetParent).length) = _
    rw [sub_neg_eq_add]
  have ht (i : Fin 8) (_ : i ∈ resetScratch) :
      packedVisitExit.tapes.workTapes i = fun z => tapeOfList (resetWords i) (z - resetOrigins i) :=
    rfl
  have hh (i : Fin 8) (_ : i ∈ resetScratch) :
      packedVisitExit.tapes.workTapePos i = (resetOffsets i : ℤ) + resetOrigins i := rfl
  have hb (i : Fin 8) (hi : i ∈ resetScratch) : resetOffsets i ≤ (resetWords i).length := by
    rcases show i = 1 ∨ i = 2 from by simpa using hi with rfl | rfl <;> decide
  obtain ⟨_, before, hreset, _⟩ := restoreGateScratch_runBranch preparedVisitTapes resetScratch
    (by decide) (by decide) packedVisitExit (some resetParent) resetGuess
    resetWords resetOrigins resetOffsets hpacked ht hh hb
  let clean : AuxPDA.Cfg 8 Bool Bool (EraseFrameState ⊕ ClearWorkTapesState resetScratch)
      [false, true] :=
    ⟨(restoredGateScratch preparedVisitTapes resetScratch resetOrigins true resetGuess
      packedVisitExit.tapes).withState none, packedVisitExit.stack⟩
  have hbefore : reset.runBranch (Sequential.start reset packedVisitExit) before = some clean :=
    hreset
  let ready : AuxPDA.Cfg 8 Bool Bool Unit [false, true] :=
    ⟨clean.tapes.withState (some ()), clean.stack⟩
  have hmarks : ready.tapes.workTapes preparedVisitTapes.frame = tapeOfList [false, false] := by
    funext z
    change tapeOfList [false, false] (z - 0) = _
    rw [sub_zero]
  obtain ⟨_, after, hpop, _⟩ := popGateRegister_runBranch preparedVisitTapes.frame ready
    (2 : Fin 3) [] [false, false] rfl rfl rfl hmarks rfl
  have hentry : Sequential.start pop clean =
      Sequential.left (rewindAuxWorkWord preparedVisitTapes.frame) ready := rfl
  have h := Sequential.runBranch_append reset pop hbefore (show clean.Halted from rfl)
    (hentry.symm ▸ hpop)
  exact ⟨before, after, clean, _, hbefore, rfl, h, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl⟩

private def replayResetLayout : ReplayVisitLayout 9 where
  gate := ⟨0, 1, 2, 3, 4, ![5, 6, 7]⟩
  weight := 8
  scratch := [1, 2, 5, 6, 7]
  origin := ![0, 0, 1, 0, 0, 0, 0, 0, 0]
  scratch_nodup := by decide
  registers_nodup := by decide
  scratch_separate := by decide

private def replayResetWeight : ReplayWeightState := ⟨[true, false], 9⟩

open Turing.MultiTapeTM in
private def replayResetWords : Fin 9 → List Bool :=
  ![[false, false], [true, false, true], [], frame resetParent ++ resetGuess,
    [true], [true], [true], [], encReplayWeightState replayResetWeight]

private def replayResetOffsets : Fin 9 → ℕ := ![0, 3, 0, 0, 0, 0, 0, 0, 0]

open Turing Turing.MultiTapeTM Turing.CountingAuxPDA in
private def replayResetCfg : AuxPDA.Cfg 9 Bool Bool Unit [false, true] :=
  let origins := Function.update replayResetLayout.origin 3 (-(frame resetParent).length : ℤ)
  ⟨FreezeInput.atPos 0
    (tapesCfg [] replayResetWords origins (fun i => (replayResetOffsets i : ℤ) + origins i) []),
    pendingGateBits (N := 3) [2]⟩

-- The retained OR tag selects unpacking before the sweep clears the tag tapes. The resulting
-- configuration satisfies the invariant for another pop and physically retains the seed/total.
open Turing Turing.MultiTapeTM Turing.CountingAuxPDA in
example :
    let layout := replayResetLayout
    let reset := replayVisitReset layout
    let pop := popGateRegister layout.gate.frame
    let entry := Sequential.start reset replayResetCfg
    ∃ before after clean final, reset.runBranch entry before = some clean ∧ clean.Halted ∧
      ReplayVisitReady layout clean (N := 3) [2] replayResetWeight ∧
      (∀ i, |clean.tapes.workTapePos i| ≤ (1 : ℤ)) ∧
      (reset.seq pop).runBranch (Sequential.left pop entry) (before ++ after) = some final ∧
      final.stack = [] ∧ final.tapes.workTapes layout.weight =
        tapeOfList (encReplayWeightState replayResetWeight) := by
  let layout := replayResetLayout
  let reset := replayVisitReset layout
  let pop := popGateRegister layout.gate.frame
  have hcores : ReplayLiveRegisters layout replayResetCfg (N := 3) [2] replayResetWeight := by
    refine ⟨rfl, rfl, rfl, rfl, ⟨[false, false], rfl, ?_⟩, rfl, ?_, rfl, rfl⟩
    · funext z
      change tapeOfList [false, false] (z - 0) = _
      rw [sub_zero]
    · funext z
      change tapeOfList (encReplayWeightState replayResetWeight) (z - 0) = _
      rw [sub_zero]
  have hmode : Dispatch.selected (replayVisitWasOr layout) replayResetCfg = true := rfl
  have hp : replayResetCfg.tapes.workTapes layout.gate.guess =
      (fun z => tapeOfList (frame resetParent ++ resetGuess) (z + (frame resetParent).length)) := by
    funext z
    change tapeOfList (frame resetParent ++ resetGuess) (z - -(frame resetParent).length) = _
    rw [sub_neg_eq_add]
  have hs (i : Fin 9) (hi : i ∈ layout.scratch) : i ≠ 3 := by
    rintro rfl
    exact (by decide : (3 : Fin 9) ∉ replayResetLayout.scratch) hi
  have hsTape (i : Fin 9) (hi : i ∈ layout.scratch) :
      replayResetCfg.tapes.workTapes i =
        fun z => tapeOfList (replayResetWords i) (z - layout.origin i) := by
    funext z
    change tapeOfList (replayResetWords i)
      (z - Function.update layout.origin 3 (-(frame resetParent).length : ℤ) i) = _
    rw [Function.update_of_ne (hs i hi)]
  have hsHead (i : Fin 9) (hi : i ∈ layout.scratch) :
      replayResetCfg.tapes.workTapePos i = (replayResetOffsets i : ℤ) + layout.origin i := by
    change (replayResetOffsets i : ℤ) +
      Function.update layout.origin 3 (-(frame resetParent).length : ℤ) i = _
    rw [Function.update_of_ne (hs i hi)]
  have hlen (i : Fin 9) (_hi : i ∈ layout.scratch) :
      replayResetOffsets i ≤ (replayResetWords i).length := by
    fin_cases i <;> decide
  obtain ⟨_, before, clean, hreset, hhalt, hready⟩ :=
    replayVisitReset_ready layout replayResetCfg (N := 3) [2] replayResetWeight hcores
      (some resetParent) hmode resetGuess rfl hp rfl replayResetWords replayResetOffsets
      hsTape hsHead hlen
  let ready : AuxPDA.Cfg 9 Bool Bool Unit [false, true] :=
    ⟨clean.tapes.withState (some ()), clean.stack⟩
  obtain ⟨marks, hwidth, hmarks⟩ := hready.frame_word
  obtain ⟨_, after, hpop, _⟩ := popGateRegister_runBranch layout.gate.frame ready
    (2 : Fin 3) [] marks hwidth rfl hready.stack_eq hmarks hready.frame_pos
  have hentry : Sequential.start pop clean =
      Sequential.left (rewindAuxWorkWord layout.gate.frame) ready := rfl
  have h := Sequential.runBranch_append reset pop hreset hhalt (hentry.symm ▸ hpop)
  have hheads := hready.abs_workTapePos_le 1 (by decide) (by decide)
  refine ⟨before, after, clean, _, hreset, hhalt, hready, hheads, h, rfl, ?_⟩
  change Function.update clean.tapes.workTapes layout.gate.frame (tapeOfList (finWord (2 : Fin 3)))
    layout.weight = _
  rw [Function.update_of_ne (show layout.weight ≠ layout.gate.frame by decide)]
  exact hready.weight_word

-- A non-palindromic root is pushed in the correct order, then popped into its canonical word.
open Turing Turing.MultiTapeTM Turing.CountingAuxPDA in
example :
    let layout := replayResetLayout
    let words : Fin 9 → List Bool :=
      ![[true, false], [], [], [false, false], [true], [], [], [],
        encReplayWeightState replayResetWeight]
    let cfg : AuxPDA.Cfg 9 Bool Bool Unit [false, true] :=
      ⟨⟨some (), 0, fun i => tapeOfList (words i), layout.origin, []⟩, []⟩
    let boot := startReplayStack layout.gate.frame
    let pop := popGateRegister layout.gate.frame
    let machine := boot.seq pop
    ∃ trace out, machine.runBranch (Sequential.start machine cfg) trace = some out ∧
      out.Halted ∧ out.stack = [] ∧
      out.tapes.workTapes layout.gate.frame = tapeOfList [false, true] ∧
      out.tapes.workTapes layout.weight = tapeOfList (encReplayWeightState replayResetWeight) := by
  let layout := replayResetLayout
  let words : Fin 9 → List Bool :=
    ![[true, false], [], [], [false, false], [true], [], [], [],
      encReplayWeightState replayResetWeight]
  let cfg : AuxPDA.Cfg 9 Bool Bool Unit [false, true] :=
    ⟨⟨some (), 0, fun i => tapeOfList (words i), layout.origin, []⟩, []⟩
  let boot := startReplayStack layout.gate.frame
  let pop := popGateRegister layout.gate.frame
  let root : Fin 3 := 1
  have hblank : ∀ i ∈ layout.scratch, words i = [] := by decide
  have hready : ReplayVisitReady layout cfg ([] : List (Fin 3)) replayResetWeight := by
    refine ⟨⟨rfl, rfl, rfl, rfl, ⟨[true, false], rfl, rfl⟩, rfl, rfl, rfl, rfl⟩,
      ⟨[false, false], rfl, rfl⟩, rfl, ?_, fun _ _ => rfl⟩
    intro i hi
    change tapeOfList (words i) = _
    rw [hblank i hi, tapeOfList_nil]
  have hframe : (finWord root).reverse = [true, false] := by decide +kernel
  obtain ⟨_, ⟨first, hfirst, _⟩, _⟩ :=
    startReplayStack_runBranch layout cfg root replayResetWeight hready rfl
      (congrArg tapeOfList hframe.symm)
  let next := { cfg with stack := pendingGateBits [root] }
  obtain ⟨_, ⟨second, hsecond, _⟩⟩ :=
    popGateRegister_runBranch layout.gate.frame next root [] [true, false]
      rfl rfl rfl rfl rfl
  have h := Sequential.runBranch_append boot pop hfirst rfl hsecond
  refine ⟨first ++ second, _, h, rfl, rfl, ?_, rfl⟩
  change Function.update cfg.tapes.workTapes layout.gate.frame (tapeOfList (finWord root))
    layout.gate.frame = _
  rw [Function.update_self, show finWord root = [false, true] by decide +kernel]

-- A true verdict transfers the prepared frame from the left buffer.
open Turing.CountingAuxPDA in
example :
    ((orTransfer preparedVisitTapes).runBranch
      (Dispatch.entry (fun _ : Bool => Unit) preparedVisitCfg) [0, 0, 0, 0]).map
      (fun out => out.stack) = some (pendingGateBits (N := 3) [1, 2, 0]) := rfl

-- A failed verdict preserves the stack even with valid-looking bits in the transfer buffer.
open Turing.CountingAuxPDA in
example :
    let cfg := { preparedVisitCfg with
      tapes := {preparedVisitCfg.tapes with
        workTapes := Function.update preparedVisitCfg.tapes.workTapes 4 fun _ => some false} }
    ((orTransfer preparedVisitTapes).runBranch
      (Dispatch.entry (fun _ : Bool => Unit) cfg) [0, 0]).map
      (fun out => out.stack) = some (pendingGateBits (N := 3) [2, 0]) := rfl

private def bufferedOrCfg (word : List Bool) : Turing.AuxPDA.Cfg 8 Bool Bool Unit [] :=
  { preparedVisitCfg with
    tapes := { preparedVisitCfg.tapes with
      workTapes := Function.update preparedVisitCfg.tapes.workTapes preparedVisitTapes.left
        (Turing.tapeOfList word) } }

-- The true option tag is consumed before pushing the frame for gate 1.
open Turing.CountingAuxPDA in
example :
    ((transferOrAnswer preparedVisitTapes).runBranch
      (Sequential.left (orTransfer preparedVisitTapes) (bufferedOrCfg [true, true, false]))
      [0, 0, 0, 0, 0]).map (fun out => out.stack) =
      some (pendingGateBits (N := 3) [1, 2, 0]) := rfl

-- An absent answer replaces the previous true verdict and leaves the pending stack intact.
open Turing.CountingAuxPDA in
example :
    ((transferOrAnswer preparedVisitTapes).runBranch
      (Sequential.left (orTransfer preparedVisitTapes) (bufferedOrCfg [])) [0, 0, 0]).map
      (fun out => (out.stack, out.tapes.workTapeSymbols preparedVisitTapes.status)) =
      some (pendingGateBits (N := 3) [2, 0], some false) := rfl

open Turing Turing.MultiTapeTM in
private def answerTapes : GateVisitTapes 8 where
  frame := 5
  left := 3
  right := 4
  guess := 6
  status := 6
  tagBits := Fin.castAdd 5

-- Decode two distinct binary payloads and dispatch their ordered pushes.
open Turing Turing.MultiTapeTM Turing.CountingAuxPDA in
example :
    let kind := GateKind.and (.binary [true, false] [false, true])
    let ws := Function.update (fun _ => []) (5 : Fin 7) (encGateKind encBits kind)
    let e : Fin 7 ↪ Fin 8 := Fin.castSuccEmb
    let machine := decodeGateAnswerAux e
    let start := embed e (wordsCfgAt [true] 0 (some machine.q₀) ws [])
      (fun _ _ => some true) (fun _ => 3)
    ∃ trace out, machine.runBranch ⟨start, [true, false]⟩ trace = some out ∧
      out.Halted ∧ out.stack = [true, false] ∧ out.tapes.inputPos = 0 ∧
      gateVisitKind answerTapes out.tapes.inputSymbol out.tapes.workTapeSymbols
        out.stack.head? = .and (.binary () ()) ∧
      out.tapes.workTapePos answerTapes.left = 0 ∧
      out.tapes.workTapePos answerTapes.right = 0 ∧
      out.tapes.workTapes answerTapes.left = tapeOfList [true, false] ∧
      out.tapes.workTapes answerTapes.right = tapeOfList [false, true] ∧
      out.tapes.workTapePos (Fin.last 7) = 3 ∧
      out.tapes.workTapeSymbols (Fin.last 7) = some true ∧
      let selection := dispatch (gateVisitCase answerTapes preparedVisitNoop)
        (gateVisitKind answerTapes)
      let entry := Sequential.left selection ⟨start, [true, false]⟩
      let visit := machine.seq selection
      ∃ choices final, visit.HaltsWithin choices.length entry ∧
        visit.branches choices.length entry = {choices} ∧
        visit.runBranch entry choices = some final ∧ final.Halted ∧
        final.stack = pendingGateBits (N := 3) [1, 2, 2] ∧
        final.tapes.workTapePos answerTapes.left = 2 ∧
        final.tapes.workTapePos answerTapes.right = 2 ∧
        final.tapes.workTapePos (Fin.last 7) = 3 ∧
        final.tapes.inputPos = 0 ∧ final.tapes.output = [] := by
  let kind := GateKind.and (.binary [true, false] [false, true])
  let ws := Function.update (fun _ => []) (5 : Fin 7) (encGateKind encBits kind)
  let e : Fin 7 ↪ Fin 8 := Fin.castSuccEmb
  have hblank (i : Fin 5) : ws (i.castAdd 2) = [] := by
    refine Function.update_of_ne (fun hi => ?_) _ _
    have hv := congrArg Fin.val hi
    change i.val = 5 at hv
    omega
  obtain ⟨_, _, ⟨indices, ⟨_, hrun⟩, _⟩, htag, hleft, hright⟩ :=
    decodeGateAnswerAux_runBranch (input := [true]) answerTapes e (fun i => Fin.ext rfl)
      rfl rfl kind 0 ws (fun _ _ => some true) (fun _ => 3) [true, false] []
      (Function.update_self ..) rfl hblank
  have hout : Fin.last 7 ∉ Set.range e := by
    rintro ⟨i, hi⟩
    exact (Nat.ne_of_lt i.isLt) (congrArg Fin.val hi)
  let ready := embed e (wordsCfgAt [true] 0 (none : Option GateAnswerDecoderState)
    (decodedGateAnswerWords (Function.Embedding.refl (Fin 7)) kind ws) [])
    (fun _ _ => some true) (fun _ => 3)
  have hleftPos : ready.workTapePos answerTapes.left = 0 := by
    rw [show answerTapes.left = e 3 from rfl, embed_workTapePos_embed]
    rfl
  have hrightPos : ready.workTapePos answerTapes.right = 0 := by
    rw [show answerTapes.right = e 4 from rfl, embed_workTapePos_embed]
    rfl
  refine ⟨indices, _, hrun, rfl, rfl, rfl, htag, hleftPos, hrightPos, hleft, hright, ?_, ?_, ?_⟩
  · rw [embed_workTapePos_of_notMem_range _ _ _ _ hout]
  · rw [Cfg.workTapeSymbols, embed_workTapes_of_notMem_range _ _ _ _ hout]
  · have hl (j : ℕ) (_ : j ≤ (3 : ℕ).size) :
        ready.workTapes answerTapes.left (ready.workTapePos answerTapes.left + (j : ℤ)) =
          (finWord (1 : Fin 3)).reverse[j]? := by
      rw [show ready.workTapes answerTapes.left = tapeOfList [true, false] from hleft,
        hleftPos, zero_add, tapeOfList_ofNat]
      rfl
    have hr (j : ℕ) (_ : j ≤ (3 : ℕ).size) :
        ready.workTapes answerTapes.right (ready.workTapePos answerTapes.right + (j : ℤ)) =
          (finWord (2 : Fin 3)).reverse[j]? := by
      rw [show ready.workTapes answerTapes.right = tapeOfList [false, true] from hright,
        hrightPos, zero_add, tapeOfList_ofNat]
      rfl
    obtain ⟨hclock, hbranches, final, hvisit, hhalt, hstack, _, hheads, hinput, houtput⟩ :=
      decodeGateAnswer_dispatch_binary_runBranch answerTapes e preparedVisitNoop hrun rfl
        (1 : Fin 3) (2 : Fin 3) [2] htag rfl (by decide) hl hr
    refine ⟨_, final, hclock, hbranches, hvisit, hhalt, hstack, ?_, ?_, ?_, hinput, houtput⟩
    · rw [hheads, Function.update_self, hleftPos]
      rfl
    · rw [hheads, Function.update_of_ne (by decide : answerTapes.right ≠ answerTapes.left),
        Function.update_self, hrightPos]
      rfl
    · rw [hheads, Function.update_of_ne (by decide : Fin.last 7 ≠ answerTapes.left),
        Function.update_of_ne (by decide : Fin.last 7 ≠ answerTapes.right),
        embed_workTapePos_of_notMem_range _ _ _ _ hout]

open Turing Turing.CountingAuxPDA Turing.MultiTapeTM in
-- Two true leaves consume two native frames. The rewind after the first pop leaves the
-- marked frame ready for the second pop, and the closing guard keeps the success flag.
example :
    let body := popGateRegister preparedVisitTapes.frame
    let start : AuxPDA.Cfg 8 Bool Bool _ [] :=
      ⟨preparedVisitCfg.tapes.withState (some body.q₀), preparedVisitCfg.stack⟩
    let loop := body.repeatWhile (replayLoopGuard preparedVisitTapes)
    loop.HaltsWithin 17 (Loop.check start) ∧
      (∀ p : loop.toAuxPDA.RunPath [], p.head = Loop.check start → p.space ≤ 120) ∧
      (∃ indices out, loop.runBranch (Loop.check start) indices = some out ∧ out.Halted ∧
        out.stack = [] ∧ out.tapes.workTapeSymbols preparedVisitTapes.status = some true) ∧
      let single := { start with stack := pendingGateBits (N := 3) [2] }
      ∃! indices, ∃ out, loop.runBranch (Loop.check single) indices = some out ∧ out.Halted ∧
        out.tapes.workTapeSymbols preparedVisitTapes.status = some true := by
  let circuit : LayeredSemiUnboundedCircuit (Fin 3) :=
    { layer := fun _ => 0
      kind := fun _ => .leaf true
      orChild := fun _ _ => False
      layer_andUnary := fun h => by cases h
      layer_andBinary := fun h => by cases h
      layer_orChild := fun h => by cases h }
  let _ : DecidableRel circuit.orChild := fun _ _ => instDecidableFalse
  let tape := preparedVisitTapes.frame
  let body := popGateRegister tape
  let start : AuxPDA.Cfg 8 Bool Bool _ [] :=
    ⟨preparedVisitCfg.tapes.withState (some body.q₀), preparedVisitCfg.stack⟩
  let ready (cfg : AuxPDA.Cfg 8 Bool Bool (Unit ⊕ RewindWorkState) [])
      (pending : List (Fin 3)) : Prop :=
    cfg.stack = pendingGateBits pending ∧
      cfg.tapes.workTapeSymbols preparedVisitTapes.status = some true ∧
      cfg.tapes.workTapePos = (fun _ => 0) ∧
      ∃ marks : List Bool, marks.length = (3 : ℕ).size ∧ cfg.tapes.workTapes tape = tapeOfList marks
  have hstart : ready start [2, 0] := ⟨rfl, rfl, rfl, [false, false], rfl, rfl⟩
  have hready (cfg pending) (h : ready cfg pending) :
      cfg.stack = pendingGateBits pending ∧
        cfg.tapes.workTapeSymbols preparedVisitTapes.status = some true :=
    ⟨h.1, h.2.1⟩
  have hround (cfg) (g : Fin 3) (pending : List (Fin 3)) (h : ready cfg (g :: pending)) :
      body.HaltsWithin (2 * (3 : ℕ).size + 3) (Loop.enter body cfg) ∧
        ∃ indices out, body.runBranch (Loop.enter body cfg) indices = some out ∧
          out.Halted ∧ ready out pending := by
    obtain ⟨hs, hf, hp, marks, hm, htapes⟩ := h
    let raw : AuxPDA.Cfg 8 Bool Bool Unit [] := ⟨cfg.tapes.withState (some ()), cfg.stack⟩
    obtain ⟨hc, indices, hr, _⟩ := popGateRegister_runBranch tape raw g pending marks hm
      rfl hs htapes (congrFun hp tape)
    have he : Sequential.left (rewindAuxWorkWord tape) raw = Loop.enter body cfg := by
      simp only [Loop.enter, body, popGateRegister, seq_q₀, Sequential.left, raw, Cfg.withState,
        Cfg.mapState, Option.elim_some, popWorkWord]
    rw [he] at hc hr
    let word := finWord g
    refine ⟨hc, indices, _, hr, rfl, rfl, ?_, hp, ?_⟩
    · have hd : preparedVisitTapes.status ≠ tape := by decide
      change Function.update cfg.tapes.workTapes tape (tapeOfList word)
        preparedVisitTapes.status (cfg.tapes.workTapePos preparedVisitTapes.status) = some true
      rwa [Function.update_of_ne hd]
    · refine ⟨word, Cslib.BitString.length_binaryWord (g.isLt.trans (Nat.lt_size_self 3)), ?_⟩
      change Function.update cfg.tapes.workTapes tape (tapeOfList word) tape = tapeOfList word
      exact Function.update_self _ _ _
  have hroundSound (cfg g pending) (h : ready cfg (g :: pending)) (indices out)
      (hr : body.runBranch (Loop.enter body cfg) indices = some out) (hh : out.Halted) :
      ready out pending := by
    obtain ⟨_, known, final, hrun, hhalt, hnext⟩ := hround cfg g pending h
    have he := runBranch_unique_of_actions_length_le_one body
      (popGateRegister_actions_length_le_one tape) hr hrun hh hhalt
    rw [he, hrun, Option.some.injEq] at hr
    exact hr ▸ hnext
  have hclock := replayLoop_haltsWithin body preparedVisitTapes circuit ready hready
    (2 * (3 : ℕ).size + 3) (fun cfg g pending h => (hround cfg g pending h).1)
    (fun cfg g pending h indices out hr hh =>
      Or.inr ⟨none, pending, rfl, hroundSound cfg g pending h indices out hr hh⟩)
    start [2, 0] hstart
  have hspace (p : (body.repeatWhile (replayLoopGuard preparedVisitTapes)).toAuxPDA.RunPath [])
      (hp : p.head = Loop.check start) : p.space ≤ 120 := by
    have hzero : |(0 : ℤ)| ≤ 7 := by decide
    exact replayLoop_space_le body preparedVisitTapes ready 7 hready
      (fun cfg _ h i => by
        rw [show cfg.tapes.workTapePos i = 0 from congrFun h.2.2.1 i]
        exact hzero)
      (fun cfg g pending h indices out hr =>
        abs_workTapePos_le_of_length_le (r := 0) hr
          (fun i => by
            rw [show (Loop.enter body cfg).tapes.workTapePos i = 0 from congrFun h.2.2.1 i]
            exact (by decide : |(0 : ℤ)| ≤ 0))
          ((hround cfg g pending h).1.length_le hr))
      (fun cfg g pending h indices out hr hh =>
        Or.inr ⟨pending, hroundSound cfg g pending h indices out hr hh⟩)
      start [2, 0] hstart p hp
  let weighted (c : AuxPDA.Cfg 8 Bool Bool (Unit ⊕ RewindWorkState) [])
      (pending : List (Fin 3)) (count : ℕ) := ready c pending ∧ count = 0
  have hvisit (cfg g pending count choice next) (h : weighted cfg (g :: pending) count)
      (hc : replayGate (circuit.kind g) (fun v => decide (circuit.orChild g v))
        choice pending = some next) :
      ∃ indices out, body.runBranch (Loop.enter body cfg) indices = some out ∧ out.Halted ∧
        weighted out next (count + (fun _ : Fin 3 => 0) g) := by
    cases choice with
    | none =>
      have he : pending = next := Option.some.inj hc
      subst next
      obtain ⟨_, indices, out, hr, hh, hn⟩ := hround cfg g pending h.1
      exact ⟨indices, out, hr, hh, hn, h.2⟩
    | some _ => cases hc
  have ht : circuit.replayOnlineFrom (fun _ => 0) 2 [2, 0] [none, none] 0 = some 0 := rfl
  obtain ⟨indices, final, hr, hfinal, _⟩ := replayLoop_runBranch_of_online body
    preparedVisitTapes circuit (fun _ => 0) weighted
    (fun cfg pending _ h => hready cfg pending h.1) hvisit ⟨hstart, rfl⟩ ht
  refine ⟨hclock, hspace, ⟨indices, Loop.finish final, hr, rfl, hfinal.1, hfinal.2.1⟩, ?_⟩
  let single := { start with stack := pendingGateBits (N := 3) [2] }
  have hsingle : weighted single [2] 0 := ⟨⟨rfl, hstart.2⟩, rfl⟩
  let tree : ProofTree circuit (2 : Fin 3) := .leaf rfl
  have hmin : IsMinOn (ProofTree.weight (fun _ => 0)) Set.univ tree :=
    isMinOn_univ_iff.mpr (fun _ => Nat.zero_le _)
  have huniqueTree (q : ProofTree circuit (2 : Fin 3))
      (_ : IsMinOn (ProofTree.weight (fun _ => 0)) Set.univ q) : q = tree := by
    cases q with
    | leaf _ => rfl
    | andUnary h _ => cases h
    | andBinary h _ _ => cases h
    | orChoice h _ _ => cases h
  have h := replayLoop_existsUnique_at_weight body preparedVisitTapes circuit (fun _ => 0)
    weighted (fun _ => 0) (fun cfg pending _ hc => hready cfg pending hc.1)
    (fun _ _ hc => hc.2.symm) hvisit
    (fun cfg g pending count hc steps out hr hh _ =>
      ⟨none, pending, rfl, hroundSound cfg g pending hc.1 steps out hr hh, hc.2⟩)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ hr hh _ hr' hh' _ =>
      runBranch_unique_of_actions_length_le_one body (popGateRegister_actions_length_le_one tape)
        hr' hr hh' hh)
    hsingle (tree.existsUnique_online_min (fun _ => 0) hmin huniqueTree)
  simpa only [tree, ProofTree.weight, forall_const, and_true] using h

-- A completed command leaves its tally in place and clears the state to stop the loop.
open Turing Turing.MultiTapeTM in
example :
    let layout : LayerControllerResetTapes 5 :=
      ⟨Fin.castLEEmb (by decide), [3], by decide, by decide⟩
    let ws : Fin 5 → List Bool := ![[true, false], [], [], [false], [true, true]]
    let start : Turing.AuxPDA.Cfg 5 Bool Bool Unit [] :=
      ⟨{ wordsCfgAt [] 0 none ws [] with workTapePos := ![0, 0, 0, 1, 0] }, [true]⟩
    let machine := Turing.CountingAuxPDA.ofMultiTapeCTM (StackSym := Bool)
      (Turing.MultiTapeCTM.ofDeterministic (resetLayerController layout))
    ∃ trace out, machine.runBranch (Turing.CountingAuxPDA.Sequential.start machine start)
        trace = some out ∧ out.Halted ∧
      out.tapes.workTapes 0 = tapeOfList [] ∧ out.tapes.workTapes 3 = tapeOfList [] ∧
      out.tapes.workTapePos 3 = 0 ∧ out.tapes.workTapes 4 = tapeOfList [true, true] ∧
      out.stack = [true] := by
  intro layout ws start machine
  let offsets : Fin 5 → ℕ := ![0, 0, 0, 1, 0]
  have hReady : LayerControllerResetReady layout (start.tapes.withState none)
      [true, false] [] ws offsets := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> rfl
    · intro i
      fin_cases i <;> rfl
    · intro i hi
      have he : i = 3 := List.mem_singleton.mp hi
      subst i
      rfl
    · intro i hi
      have he : i = 3 := List.mem_singleton.mp hi
      subst i
      rfl
    · intro i hi
      have he : i = 3 := List.mem_singleton.mp hi
      subst i
      exact Nat.le_refl 1
  obtain ⟨_, ⟨trace, hTrace, _⟩, _⟩ :=
    resetLayerController_fromCfg layout start [true, false] [] ws offsets hReady
  refine ⟨trace, _, hTrace, rfl, rfl, ?_, rfl, rfl, rfl⟩
  exact tapeOfList_nil.symm

-- A tied minimum stops the controller and still writes a completion tag.
open Turing Turing.MultiTapeTM Turing.CountingAuxPDA in
example :
    let tapes := Function.Embedding.refl (Fin 6)
    let value : LayerCommandValue := .inr none
    let cfg : AuxPDA.Cfg 6 Bool Bool Unit [] :=
      ⟨wordsCfgAt [] 0 none (layerValueEntryWords value) [], [false]⟩
    let project := ofMultiTapeCTM (StackSym := Bool) (MultiTapeCTM.ofDeterministic
      (projectLiveLayerCommandValue false (layerValueProjection tapes)))
    let reset := ofMultiTapeCTM (StackSym := Bool) (MultiTapeCTM.ofDeterministic
      (resetLayerController (layerValueResetTapes tapes false)))
    let machine := project.seq reset
    ∃ trace out, machine.runBranch (Sequential.start machine cfg) trace = some out ∧
      out.Halted ∧ out.tapes.workTapes 2 = tapeOfList [] ∧
      out.tapes.workTapes 4 = tapeOfList [true] ∧ out.stack = [false] := by
  intro tapes value cfg project reset machine
  have hWords (i : Fin 6) : cfg.tapes.workTapes (tapes i) =
      tapeOfList (layerValueEntryWords value i) := rfl
  obtain ⟨_, _, trace, hr, _⟩ := layerValueCommand_fromCfg tapes value cfg hWords (fun _ => rfl)
  have hExit := layerValueExit_selected tapes value (cfg.tapes.withState none) hWords
  exact ⟨trace, _, hr, rfl, hExit 2, hExit 4, rfl⟩

-- Rejection ignores a marked, displaced reply and leaves the candidate tape blank.
open Turing Turing.MultiTapeTM Turing.CountingAuxPDA in
example :
    let copy : Fin 3 ↪ Fin 4 := Fin.castLEEmb (by decide)
    let cfg : AuxPDA.Cfg 4 Bool Bool Unit [] :=
      ⟨{ wordsCfgAt [] 0 none ![[], [true, true], [], [false]] [] with
        workTapePos := ![0, 1, 0, 0] }, [true]⟩
    let publish := publishLayerChildState copy 3
    ∃ trace out, publish.runBranch (Sequential.start publish cfg) trace = some out ∧
      out.Halted ∧ out.tapes.workTapes 0 = tapeOfList [] ∧
        out.tapes.workTapes 1 = tapeOfList [true, true] ∧
        out.tapes.workTapePos 1 = 1 ∧ out.stack = [true] := by
  intro copy cfg publish
  have hReady : LayerChildPublicationReady copy 3 cfg none := by
    refine ⟨rfl, rfl, ?_, ?_⟩ <;> intro hf <;> cases hf
  obtain ⟨_, ⟨trace, hr, _⟩, _⟩ :=
    publishLayerChildState_fromCfg copy 3 cfg none 0 (Nat.zero_le _) hReady
  exact ⟨trace, _, hr, rfl, rfl, rfl, rfl, rfl⟩

-- A successful false-child reply moves its successor and clears the nested reply tape.
open Turing Turing.MultiTapeTM Turing.CountingAuxPDA in
example :
    let copy : Fin 3 ↪ Fin 4 := Fin.castLEEmb (by decide)
    let context : LayerReplyContext := ⟨3, some ⟨2, 5, none⟩, .record 4⟩
    let next := applyLayerReply (context, some none)
    let word := encOption encNextLayerState next
    let cfg : AuxPDA.Cfg 4 Bool Bool Unit [] :=
      ⟨wordsCfgAt [] 0 none ![[], word, [], [true]] [], [false]⟩
    let publish := publishLayerChildState copy 3
    ∃ trace out, publish.runBranch (Sequential.start publish cfg) trace = some out ∧
      out.Halted ∧ out.tapes.workTapes 0 = tapeOfList word ∧
        out.tapes.workTapes 1 = tapeOfList [] ∧ out.tapes.workTapePos 1 = 0 ∧
        out.tapes.workTapes 3 = tapeOfList [true] ∧ out.stack = [false] := by
  intro copy context next word cfg publish
  have hReady : LayerChildPublicationReady copy 3 cfg next := by
    refine ⟨rfl, rfl, ?_, fun _ _ => rfl⟩
    intro _ i
    fin_cases i <;> rfl
  obtain ⟨_, ⟨trace, hr, _⟩, _⟩ :=
    publishLayerChildState_fromCfg copy 3 cfg next word.length le_rfl hReady
  exact ⟨trace, _, hr, rfl, rfl, tapeOfList_nil.symm, rfl, rfl, rfl⟩

end CslibFrontierTests.SemiUnboundedMinIsolation
