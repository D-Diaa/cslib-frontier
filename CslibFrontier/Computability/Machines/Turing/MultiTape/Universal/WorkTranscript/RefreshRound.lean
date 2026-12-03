/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkTranscript.ResetWords
import Mathlib.Tactic.FinCases

/-!
# Refreshing registers after a successful timed round

The tagged state and the next output prefix are already on local tapes. Copy them
into the next round's input registers, then erase the bounded scratch words. The append-only
transcript, unary fuel and clock flags need no sweep.
-/

namespace Turing.MultiTapeTM.Universal.WorkTranscriptRow

open Cslib.Encoding

variable {K g s f r a m o : ℕ} {input : List Bool}
variable {layout : TranscriptRoundTapes K g s f r a m o}

/-- The two copy operations and the scratch to erase. The copy operations use
fresh markers, and all their ports are separate from the moving tag head. -/
public structure RoundRefreshTapes (timed : TimedRoundTapes layout) where
  /-- Destination, optional-state source and marker for the next-state copy. -/
  state : Fin 3 ↪ Fin K
  /-- Destination, output-prefix source and marker for the next-prefix copy. -/
  output : Fin 3 ↪ Fin K
  /-- Scratch that is cleared after the control data has been copied. -/
  scratch : List (Fin K)
  /-- Each scratch word is cleared once. -/
  nodup : scratch.Nodup
  /-- The state copy writes the state field of the next lookup key. -/
  stateTarget : state 0 = layout.read.append.key 1
  /-- The state copy reads the tagged next state. -/
  stateSource : state 1 = timed.clock 1
  /-- The prefix copy writes the old prefix register. -/
  outputTarget : output 0 = layout.advance.pack 0
  /-- The prefix copy reads the output of the current advance phase. -/
  outputSource : output 1 = layout.advance.outputRegs ((Fin.last o).castAdd 2)
  /-- The two copies do not interfere. -/
  copyFrame : state 0 ∉ Set.range output
  /-- The new state word stays in place. -/
  keepState : state 0 ∉ scratch
  /-- The new prefix word stays in place. -/
  keepOutput : output 0 ∉ scratch
  /-- The state marker is untouched before refresh. -/
  stateMarker : layout.Preserves (state 2)
  /-- The output marker is untouched before refresh. -/
  outputMarker : layout.Preserves (output 2)
  /-- Copy ports are parked, separate from the tagged row word and its moving head. -/
  tagFrame : layout.read.append.writer 0 ∉ Set.range state ∪ Set.range output
  /-- Long-lived roles neither take part in the copies nor get cleared. -/
  protects : ∀ i ∈ Set.range state ∪ Set.range output ∪ {j | j ∈ scratch},
    i ≠ layout.read.guess 1 ∧ i ≠ layout.read.append.writer 1 ∧
      i ≠ timed.clock 2 ∧ i ≠ timed.clock 3 ∧ i ≠ timed.clock 4

/-- All tapes needed to certify the local copies and scratch clear. -/
@[expose] public def RoundRefreshTapes.localRegisters {timed : TimedRoundTapes layout}
    (reset : RoundRefreshTapes timed) : Set (Fin K) :=
  Set.range reset.state ∪ Set.range reset.output ∪ {i | i ∈ reset.scratch}

private theorem stateReg {timed : TimedRoundTapes layout} (reset : RoundRefreshTapes timed)
    (i : Fin 3) : reset.state i ∈ reset.localRegisters :=
  Or.inl (Or.inl ⟨i, rfl⟩)

private theorem outputReg {timed : TimedRoundTapes layout} (reset : RoundRefreshTapes timed)
    (i : Fin 3) : reset.output i ∈ reset.localRegisters :=
  Or.inl (Or.inr ⟨i, rfl⟩)

/-- The timed result on any register that both the controller and clock preserve. -/
private theorem timedRound_workTape_of_preserves (timed : TimedRoundTapes layout)
    (c : Cfg K Bool Unit input) (d : Desc) (q : ℕ) (reads : Fin d.tapes → Option Bool)
    (start : ℤ) (rows : List (WorkTranscriptRow d.tapes)) (prior : List ℕ)
    (tape : Fin K) (hframe : layout.Preserves tape)
    (hgo : tape ≠ timed.clock 3) (hdone : tape ≠ timed.clock 4) :
    let bits := tagCells (List.ofFn reads)
    let work := fun i => (reads i).map eBit
    let response :=
      lookupAction (d, ⟨q, (inputSymbolAt input c.inputPos).map eBit, List.ofFn work⟩)
    let decoder := decodedReadCfg layout.read.guess layout.read.decoded c (2 * d.tapes) bits
    let append := lookupAppendCfg layout.read.append decoder d q work start rows
    let advanced :=
      (advanceControlCfg layout.advance append response prior).withState (none : Option Unit)
    (finishRoundClockOn timed.clock advanced).workTapes tape = c.workTapes tape := by
  intro bits work response decoder append advanced
  calc
    _ = advanced.workTapes tape := finishRoundClockOn_workTape timed.clock advanced tape hgo hdone
    _ = append.workTapes tape :=
      (advanceControlCfg_frame layout.advance append response prior tape hframe.2).1
    _ = decoder.workTapes tape :=
      (lookupAppendCfg_frame layout.read.append decoder d q work start rows tape hframe.1.2.2).1
    _ = c.workTapes tape :=
      (decodedReadCfg_frame layout.read.guess layout.read.decoded c (2 * d.tapes) bits tape
        hframe.1.1 hframe.1.2.1).1

/-- Once a real row has been appended, refresh the exact timed endpoint in time bounded
by the description. This carries the state and output prefix forward and clears every
selected scratch tape without traversing the transcript or the remaining unary fuel. -/
public theorem runsBetween_refreshSuccessfulTimedRound (timed : TimedRoundTapes layout)
    (reset : RoundRefreshTapes timed)
    (c : Cfg K Bool Unit input) (d : Desc) (q : ℕ) (reads : Fin d.tapes → Option Bool)
    (start : ℤ) (rows : List (WorkTranscriptRow d.tapes)) (prior : List ℕ)
    (hq : q ≤ descLen d) (hlen : prior.length ≤ 2) (hprior : ∀ x ∈ prior, x ≤ descLen d)
    (h : BoundedWorkWords reset.localRegisters (roundWordLimit d) c.workTapes)
    (hpark : ∀ i ∈ reset.localRegisters, c.workTapePos i = 0)
    (hmarkState : c.workTapes (reset.state 2) = tapeOfList [])
    (hmarkOut : c.workTapes (reset.output 2) = tapeOfList []) :
    let bits := tagCells (List.ofFn reads)
    let work := fun i => (reads i).map eBit
    let key : Key := ⟨q, (inputSymbolAt input c.inputPos).map eBit, List.ofFn work⟩
    let response := lookupAction (d, key)
    let decoder := decodedReadCfg layout.read.guess layout.read.decoded c (2 * d.tapes) bits
    let append := lookupAppendCfg layout.read.append decoder d q work start rows
    let advanced :=
      (advanceControlCfg layout.advance append response prior).withState (none : Option Unit)
    let endpoint := finishRoundClockOn timed.clock advanced
    let nextState := response.elim none Act.state
    let nextOutput := encList encUnary ((prior ++ (response.elim none Act.output).toList).take 2)
    let limit := 4 * roundWordLimit d
    let carry := Function.update (Function.update endpoint.workTapes (layout.read.append.key 1)
      (tapeOfList (encUnary (nextState.getD 0)))) (layout.advance.pack 0) (tapeOfList nextOutput)
    let clearTime := reset.scratch.length * (4 * limit + 5) + 1
    (rowFromResponse work response).isSome →
    RunsBetween (refreshAndClearControl reset.state reset.output reset.scratch) endpoint
      { endpoint with
        workTapes := fun i => if i ∈ reset.scratch then fun _ => none else carry i
        workTapePos := fun i => if i ∈ reset.scratch then 0 else endpoint.workTapePos i }
      (5 * limit + 36 + clearTime)
      (K * (3 * limit + 26) + 4 * limit + 18 + K * (clearTime + 1)) := by
  intro bits work key response decoder append advanced endpoint nextState nextOutput limit carry
    clearTime hvalid
  have off (i) (hi : i ∈ reset.localRegisters) := reset.protects i hi
  have hmarker : layout.read.guess 1 ∉ reset.localRegisters :=
    fun hh => (off _ hh).1 rfl
  have hlog : layout.read.append.writer 1 ∉ reset.localRegisters :=
    fun hh => (off _ hh).2.1 rfl
  have hfuel : timed.clock 2 ∉ reset.localRegisters := fun hh => (off _ hh).2.2.1 rfl
  have hgo : timed.clock 3 ∉ reset.localRegisters := fun hh => (off _ hh).2.2.2.1 rfl
  have hdone : timed.clock 4 ∉ reset.localRegisters := fun hh => (off _ hh).2.2.2.2 rfl
  obtain ⟨clearable, parked⟩ :=
    timedRound_clearableWorkWords layout timed c d q reads start rows prior hq hlen hprior
      hmarker hlog hfuel hgo hdone h hpark hvalid
  obtain ⟨oldState, _, hs, _, _, hsl⟩ := clearable (reset.state 0) (stateReg reset 0)
  obtain ⟨oldOutput, _, ho, _, _, hol⟩ := clearable (reset.output 0) (outputReg reset 0)
  have cut (i) (hi : i ∈ reset.localRegisters) :
      endpoint.workTapes i = advanced.workTapes i :=
    finishRoundClockOn_workTape timed.clock advanced i
      (fun he => hgo (he ▸ hi)) (fun he => hdone (he ▸ hi))
  have hsNext : endpoint.workTapes (reset.state 1) = tapeOfList (eSym nextState) := by
    rw [cut _ (stateReg reset 1), reset.stateSource, timed.next]
    exact advanceControlCfg_state_word _ _ _ _
  have hoNext : endpoint.workTapes (reset.output 1) = tapeOfList nextOutput := by
    rw [cut _ (outputReg reset 1), reset.outputSource]
    exact advanceControlCfg_output_word _ _ _ _
  have marker (i) (hi : i ∈ reset.localRegisters) (hkeep : layout.Preserves i) :
      endpoint.workTapes i = c.workTapes i :=
    timedRound_workTape_of_preserves timed c d q reads start rows prior i hkeep
      (fun he => hgo (he ▸ hi)) (fun he => hdone (he ▸ hi))
  have hsWords (i) :
      endpoint.workTapes (reset.state i) = tapeOfList (![oldState, eSym nextState, []] i) := by
    fin_cases i
    · exact hs
    · exact hsNext
    · exact (marker _ (stateReg reset 2) reset.stateMarker).trans hmarkState
  have hoWords (i) :
      endpoint.workTapes (reset.output i) = tapeOfList (![oldOutput, nextOutput, []] i) := by
    fin_cases i
    · exact ho
    · exact hoNext
    · exact (marker _ (outputReg reset 2) reset.outputMarker).trans hmarkOut
  have hsHead (i) : endpoint.workTapePos (reset.state i) = 0 :=
    parked _ (stateReg reset i) (fun he => reset.tagFrame (Or.inl ⟨i, he⟩))
  have hoHead (i) : endpoint.workTapePos (reset.output i) = 0 :=
    parked _ (outputReg reset i) (fun he => reset.tagFrame (Or.inr ⟨i, he⟩))
  have hscratch : ClearableWorkWords {i | i ∈ reset.scratch} limit endpoint := by
    intro i hi
    obtain ⟨word, offset, hw, hp, hoff, hb⟩ := clearable i (Or.inr hi)
    exact ⟨word, offset, hw, hp, hoff, hb.trans (by dsimp only [limit]; omega)⟩
  obtain ⟨_, hnextState, _, hnextOutput⟩ := responseLengths_le d key prior hlen hprior
  have hb : 12 * (descLen d + 1) ≤ roundWordLimit d := by
    simp only [roundWordLimit, pow_two]
    have := Nat.zero_le (descLen d)
    nlinarith
  have hsLen : (eSym nextState).length ≤ roundWordLimit d := hnextState.trans hb
  have hoLen : nextOutput.length ≤ roundWordLimit d := hnextOutput.trans hb
  have hsize : oldState.length + oldOutput.length + (eSym nextState).length +
      nextOutput.length ≤ limit := by
    dsimp only [limit]
    omega
  have hr := runsBetween_refreshAndClearControl reset.state reset.output reset.scratch
    reset.nodup reset.keepState reset.keepOutput reset.copyFrame endpoint oldState oldOutput
    nextOutput nextState hsWords hsHead hoWords hoHead limit hsize hscratch
  simpa only [carry, reset.stateTarget, reset.outputTarget] using hr

end Turing.MultiTapeTM.Universal.WorkTranscriptRow
