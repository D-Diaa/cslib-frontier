/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkTranscript.RefreshRound
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Loop
import Mathlib.Tactic.Linarith

/-!
# Repeating native work-transcript rounds

The counted controller consumes one cell of unary fuel per round. Each continuing branch restores
the same physical layout with the updated state, output prefix and transcript frontier.
-/

namespace Turing.MultiTapeTM.Universal.WorkTranscriptRow

open Cslib Cslib.Encoding MultiTapeCTM MultiTapeMachine MultiTapeMachine.RepeatUntilBlank

variable {K g s f r a m o : ℕ} {input : List Bool}
variable {layout : TranscriptRoundTapes K g s f r a m o}
variable {timed : TimedRoundTapes layout}

/-- The registers needed by the repeated controller and its refresh. -/
@[expose] public def RoundRefreshTapes.roundRegisters (reset : RoundRefreshTapes timed) :
    Set (Fin K) :=
  layout.read.registers ∪ layout.advance.registers ∪ reset.localRegisters

/-- All temporary data is blank at the start of a round. -/
@[expose] public def RoundRefreshTapes.BlankScratch (reset : RoundRefreshTapes timed)
    (c : Cfg K Bool Unit input) : Prop :=
  ∀ i ∈ reset.roundRegisters, i ∉ RoundRefreshTapes.retained timed →
    c.workTapes i = tapeOfList [] ∧ c.workTapePos i = 0

/-- The physical append frontier and the semantic symbol bounds needed for replay. -/
public structure StoredRows (writer : Fin K) (d : Desc) (start : ℤ)
    (rows : List (WorkTranscriptRow d.tapes)) (c : Cfg K Bool Unit input) : Prop where
  /-- All accumulated rows are stored at the current transcript origin. -/
  transcript : RowsAt (descLen d + 2) (c.workTapes writer) start rows
  /-- The writer is parked immediately after the accumulated rows. -/
  frontier : c.workTapePos writer = entryPos (descLen d + 2) 0 (rows.length * d.tapes) start
  /-- The transcript preserves a blank prefix for the replay rewind. -/
  logBefore : ∀ z < start, c.workTapes writer z = none
  /-- Every stored read fits the reserved symbol field. -/
  readFits : ∀ i, ∀ row ∈ rows, (eSym (row.read i)).length ≤ descLen d + 2
  /-- Every stored write fits the reserved symbol field. -/
  writeFits : ∀ i, ∀ row ∈ rows, ∀ v, (row.action i).1 = some v →
    (eSym v).length ≤ descLen d + 2

/-- The buffered words needed to start a round, together with the fuel cursor and frontier. -/
public structure RoundRefreshTapes.Ready (reset : RoundRefreshTapes timed)
    (d : Desc) (q : ℕ) (saved : List Bool) (start : ℤ)
    (rows : List (WorkTranscriptRow d.tapes)) (prior : List ℕ) (consumed fuel : ℕ)
    (c : Cfg K Bool Unit input) : Prop where
  /-- All temporary words for the next round are blank and parked. -/
  blank : reset.BlankScratch c
  /-- The lookup's key, width and saved observation are available. -/
  lookup : LookupAppendReady layout.read.append d q saved c
  /-- The read decoder starts with no residual data. -/
  decoder : HoldsRegisterWords layout.read.decoder c (fun _ => [])
  /-- Its split read fields also start blank. -/
  fields : HoldsRegisterWords layout.read.decoded c (fun _ => [])
  /-- The continuation's prefix and scratch satisfy its preconditions. -/
  advance : ResponseControlReady layout.advance d none prior c
  /-- The upstream scanner sees its initial words and parked heads. -/
  scanner : embed layout.read.guess
    (guessReadCfg c.inputPos (2 * d.tapes) c.state 0 []) c.workTapes c.workTapePos = c
  /-- The transcript is ready for either another append or the replay pass. -/
  stored : StoredRows (layout.read.append.writer 1) d start rows c
  /-- Fixed unary fuel, read by moving the head without erasing any of the word. -/
  fuelWord : c.workTapes (timed.clock 2) = tapeOfList (encUnary fuel)
  /-- Exactly one cell has been passed for each round already run. -/
  fuelHead : c.workTapePos (timed.clock 2) = (consumed : ℤ)

private theorem localReady {reset : RoundRefreshTapes timed}
    {d : Desc} {q : ℕ} {saved : List Bool} {start : ℤ} {rows : List (WorkTranscriptRow d.tapes)}
    {prior : List ℕ} {consumed fuel : ℕ} {c : Cfg K Bool Unit input}
    (h : reset.Ready d q saved start rows prior consumed fuel c) :
    BoundedWorkWords reset.localRegisters (roundWordLimit d) c.workTapes ∧
      (∀ i ∈ reset.localRegisters, c.workTapePos i = 0) ∧
      c.workTapes (reset.state 2) = tapeOfList [] ∧
        c.workTapes (reset.output 2) = tapeOfList [] := by
  have limit : 4 * descLen d + 3 ≤ roundWordLimit d := by
    simp only [roundWordLimit, pow_two]
    nlinarith [Nat.zero_le (descLen d)]
  have keyLength : (encUnary q).length ≤ roundWordLimit d := by
    simpa only [encUnary_apply, List.length_replicate] using h.lookup.stateBound.trans
      (show descLen d ≤ roundWordLimit d by omega)
  have prefixLength : (encList encUnary prior).length ≤ roundWordLimit d := by
    have hh := length_encList_le encUnary prior (b := descLen d) fun j hj => by
      simpa only [encUnary_apply, List.length_replicate] using h.advance.prefixBound j hj
    have hh' := Nat.mul_le_mul_right (2 * descLen d + 1) h.advance.prefixLength
    exact hh.trans (by omega)
  have ready (i) (hi : i ∈ reset.localRegisters) :
      (∃ word : List Bool, c.workTapes i = tapeOfList word ∧ word.length ≤ roundWordLimit d) ∧
        c.workTapePos i = 0 := by
    classical
    by_cases hr : i ∈ RoundRefreshTapes.retained timed
    · rcases reset.localCarry i hi hr with hs | ho
      · rw [hs, reset.stateTarget]
        exact ⟨⟨_, h.lookup.key 1 (by decide), keyLength⟩, h.lookup.keyHeads 1⟩
      · rw [ho, reset.outputTarget]
        exact ⟨⟨_, h.advance.packWords 0, prefixLength⟩, h.advance.packHeads 0⟩
    · obtain ⟨hw, hp⟩ := h.blank i (Or.inr hi) hr
      exact ⟨⟨[], hw, Nat.zero_le _⟩, hp⟩
  have hs := h.blank (reset.state 2) (Or.inr (Or.inl (Or.inl ⟨2, rfl⟩))) reset.markerTemp.1
  have ho := h.blank (reset.output 2) (Or.inr (Or.inl (Or.inr ⟨2, rfl⟩))) reset.markerTemp.2
  exact ⟨fun i hi => (ready i hi).1, fun i hi => (ready i hi).2, hs.1, ho.1⟩

private theorem storedAppend {d : Desc} {q : ℕ} {start : ℤ}
    {rows : List (WorkTranscriptRow d.tapes)} {c after : Cfg K Bool Unit input}
    (h : StoredRows (layout.read.append.writer 1) d start rows c)
    (reads : Fin d.tapes → Option Bool) :
    let k : Key :=
      ⟨q, (inputSymbolAt input c.inputPos).map eBit, List.ofFn fun i => (reads i).map eBit⟩
    let response := lookupAction (d, k)
    let nextRows := rows ++ (rowFromResponse (fun i => (reads i).map eBit) response).toList
    RowsAt (descLen d + 2) (after.workTapes (layout.read.append.writer 1)) start nextRows →
    after.workTapePos (layout.read.append.writer 1) =
      entryPos (descLen d + 2) 0 (nextRows.length * d.tapes) start →
    (∀ z < start, after.workTapes (layout.read.append.writer 1) z =
      c.workTapes (layout.read.append.writer 1) z) →
    StoredRows (layout.read.append.writer 1) d start nextRows after := by
  intro k response nextRows hrows hlog hbefore
  refine ⟨hrows, hlog, fun z hz => (hbefore z hz).trans (h.logBefore z hz), ?_, ?_⟩
  · intro i row hr
    rcases List.mem_append.mp hr with hr | hr
    · exact h.readFits i row hr
    · obtain ⟨_, _, hread, _⟩ := rowFromResponse_some (Option.mem_toList.mp hr)
      rw [hread]
      exact length_eSym_le ((getD_map_eBit_le (reads i)).trans (Nat.le_add_left _ _))
  · intro i row hr v hv
    rcases List.mem_append.mp hr with hr | hr
    · exact h.writeFits i row hr v hv
    · exact rowFromLookup_write_fits d k _ row (Option.mem_toList.mp hr) i v hv

private theorem nextReady {reset : RoundRefreshTapes timed}
    (hscratch : ∀ i, i ∈ reset.scratch ↔
      ¬ layout.Preserves i ∧ i ∉ RoundRefreshTapes.retained timed)
    {d : Desc} {q : ℕ} {saved : List Bool} {start : ℤ} {rows : List (WorkTranscriptRow d.tapes)}
    {prior : List ℕ} {consumed fuel : ℕ} {c : Cfg K Bool Unit input}
    (h : reset.Ready d q saved start rows prior consumed fuel c)
    (reads : Fin d.tapes → Option Bool) :
    let k : Key :=
      ⟨q, (inputSymbolAt input c.inputPos).map eBit, List.ofFn fun i => (reads i).map eBit⟩
    let response := lookupAction (d, k)
    let nextState := response.elim none Act.state
    let nextPrior := (prior ++ (response.elim none Act.output).toList).take 2
    let nextRows := rows ++ (rowFromResponse (fun i => (reads i).map eBit) response).toList
    let after := reset.continuingCfg timed c d q reads start rows prior
    RowsAt (descLen d + 2) (after.workTapes (layout.read.append.writer 1)) start nextRows →
    after.workTapePos (layout.read.append.writer 1) =
      entryPos (descLen d + 2) 0 (nextRows.length * d.tapes) start →
    (∀ z < start, after.workTapes (layout.read.append.writer 1) z =
      c.workTapes (layout.read.append.writer 1) z) →
    after.workTapePos (timed.clock 2) = ((consumed + 1 : ℕ) : ℤ) →
    reset.Ready d (nextState.getD 0) (peekWord (inputSymbolAt input c.inputPos))
      start nextRows nextPrior (consumed + 1) fuel after := by
  intro k response nextState nextPrior nextRows after hrows hlog hbefore hfuel
  have blank : reset.BlankScratch after := by
    intro i hi hn
    obtain ⟨hw, hh⟩ := h.blank i hi hn
    exact reset.refreshedCfg_blank timed hscratch c d q reads start rows prior i hn hw hh
  have look := reset.continuingCfg_lookupReady timed hscratch c d q reads start rows prior saved
    h.lookup fun i hi hn =>
      h.blank i (Or.inl (Or.inl (Or.inr
        (layout.read.append.blankRegisters_subset_registers hi)))) hn
  have ha := reset.continuingCfg_advanceReady timed hscratch c d q reads start rows prior
    h.advance.prefixBound (h.advance.packHeads 0)
    (fun i hi hn => h.blank i (Or.inl (Or.inr hi)) hn)
  obtain ⟨hd, hf⟩ := reset.continuingCfg_decoderReady timed hscratch c d q reads start rows prior
    (fun i hi hn => h.blank i (Or.inl (Or.inl hi)) hn)
  exact ⟨blank, look, hd, hf, ha,
    reset.refreshedCfg_guessReady timed hscratch c d q reads start rows prior,
    storedAppend (layout := layout) (q := q) h.stored reads hrows hlog hbefore,
    (reset.continuingCfg_fuelWord timed c d q reads start rows prior).trans h.fuelWord, hfuel⟩

/-- The guarded native loop runs at most one round per remaining fuel cell.
Its clock is linear in that fuel, with a description-polynomial coefficient. -/
public theorem exists_repeatingTranscript :
    ∃ (g s f r a m o : ℕ), ∀ {K : ℕ} (layout : TranscriptRoundTapes K g s f r a m o)
      (timed : TimedRoundTapes layout) (reset : RoundRefreshTapes timed)
      (_hscratch : ∀ i, i ∈ reset.scratch ↔
        ¬ layout.Preserves i ∧ i ∉ RoundRefreshTapes.retained timed),
      ∃ (State : Type) (_ : Finite State) (body : MultiTapeCTM K Bool State)
        (clock : Desc → ℕ) (bound : ℕ → ℕ), body.Nonblocking ∧ PolynomiallyBounded bound ∧
        (∀ d, clock d ≤ bound (descLen d)) ∧ reset.Executes body clock ∧
        ∀ {input : List Bool} (c : Cfg K Bool Unit input) (d : Desc) (q : ℕ)
          (saved : List Bool) (start : ℤ) (rows : List (WorkTranscriptRow d.tapes))
          (prior : List ℕ) (consumed fuel : ℕ),
          reset.Ready d q saved start rows prior consumed fuel c → consumed < fuel →
          c.workTapeSymbols (timed.clock 4) = none →
          let flag := timed.clock 3
          let tm := startAtCheck flag body
          let cap := (fuel - consumed) * (clock d + 1) + 1
          HaltsWithin tm cap (c.withState (some tm.initial)) ∧
            runList tm cap (c.withState (some tm.initial)) =
              (runRounds flag body (clock d) (fuel - consumed) c).map
                (fun c' => c'.withState none) ∧
            ∀ out ∈ runList tm cap (c.withState (some tm.initial)),
              out.workTapeSymbols flag = none ∧
              (∀ tape, layout.Preserves tape → tape ∉ reset.localRegisters →
                tape ∉ Set.range timed.clock →
                out.workTapes tape = c.workTapes tape ∧ out.workTapePos tape = c.workTapePos tape) ∧
              (out.workTapeSymbols (timed.clock 4) ≠ none →
                ∃ (log : List (WorkTranscriptRow d.tapes)) (outputPrefix : List ℕ),
                  log.length ≤ rows.length + (fuel - consumed) ∧ outputPrefix.length ≤ 2 ∧
                  StoredRows (layout.read.append.writer 1) d start log
                    (out.withState (none : Option Unit)) ∧
                  out.workTapes (reset.output 1) = tapeOfList (encList encUnary outputPrefix) ∧
                  out.workTapePos (reset.output 1) = 0) := by
  obtain ⟨g, s, f, r, a, m, o, hbody⟩ := exists_refreshingTimedTranscriptRound
  refine ⟨g, s, f, r, a, m, o, fun {K} layout timed reset hscratch => ?_⟩
  obtain ⟨Q, hQ, body, T, B, hnon, hB, hT, hbody⟩ := hbody layout timed reset
  refine ⟨Q, hQ, body, T, B, hnon, hB, hT, hbody, ?_⟩
  intro input c d q saved start rows prior consumed fuel hready haveFuel doneBlank flag tm cap
  let Frame (p : Cfg K Bool Unit input) :=
    ∀ tape, layout.Preserves tape → tape ∉ reset.localRegisters → tape ∉ Set.range timed.clock →
      p.workTapes tape = c.workTapes tape ∧ p.workTapePos tape = c.workTapePos tape
  let Completed (p : Cfg K Bool Unit input) :=
    p.workTapeSymbols (timed.clock 4) ≠ none →
      ∃ (log : List (WorkTranscriptRow d.tapes)) (outputPrefix : List ℕ),
        log.length ≤ rows.length + (fuel - consumed) ∧ outputPrefix.length ≤ 2 ∧
        StoredRows (layout.read.append.writer 1) d start log p ∧
        p.workTapes (reset.output 1) = tapeOfList (encList encUnary outputPrefix) ∧
        p.workTapePos (reset.output 1) = 0
  let I (remaining : ℕ) (p : Cfg K Bool Unit input) :=
    Frame p ∧
      (p.workTapeSymbols flag = none ∧ Completed p ∨
        ∃ st obs log priorOut done, consumed ≤ done ∧ done < fuel ∧ done + remaining = fuel ∧
          log.length ≤ rows.length + (done - consumed) ∧ p.workTapeSymbols (timed.clock 4) = none ∧
          reset.Ready d st obs start log priorOut done fuel p)
  have zero (p : Cfg K Bool Unit input) (h : I 0 p) : p.workTapeSymbols flag = none := by
    rcases h.2 with stopped | ⟨_, _, _, _, done, _, hdone, he, _⟩
    · exact stopped.1
    · omega
  have step (n) (p : Cfg K Bool Unit input) (h : I (n + 1) p)
      (live : p.workTapeSymbols flag ≠ none) :
      body.HaltsWithin (T d) (p.withState (some body.initial)) ∧
        ∀ next ∈ body.runList (T d) (p.withState (some body.initial)),
          I n (next.withState none) := by
    obtain ⟨frame, running⟩ := h
    rcases running with stopped | ⟨st, obs, log, priorOut, done, hcons, hdone, he, hlog, _, ready⟩
    · exact (live stopped.1).elim
    obtain ⟨hb, hp, hs, ho⟩ := localReady ready
    obtain ⟨staged, finish, hhalt, hperm, hfuel, hframe, hbad, hgood⟩ :=
      hbody p d st obs start log priorOut done fuel ready.lookup ready.decoder ready.fields
        ready.stored.transcript ready.stored.frontier ready.advance ready.fuelWord ready.fuelHead
        hb hp hs ho
    let before := embed layout.read.guess
      (guessReadCfg p.inputPos (2 * d.tapes) (some ()) 0 []) p.workTapes p.workTapePos
    have eqStart : before.withState (some body.initial) = p.withState (some body.initial) := by
      have hh := congrArg (fun cfg : Cfg K Bool Unit input => cfg.withState (some body.initial))
        ready.scanner
      simpa only [before, Cfg.withState, embed, guessReadCfg] using hh
    change body.HaltsWithin (T d) (before.withState (some body.initial)) at hhalt
    change (body.runList (T d) (before.withState (some body.initial))).Perm _ at hperm
    rw [eqStart] at hhalt hperm
    refine ⟨hhalt, ?_⟩
    intro next hn
    obtain ⟨bits, hbits, rfl⟩ := List.mem_map.mp (hperm.mem_iff.mp hn)
    refine ⟨?_, ?_⟩
    · intro tape hpreserve hlocal hclock
      obtain ⟨hw, hh⟩ := hframe bits hbits tape hpreserve hlocal hclock
      obtain ⟨hw', hh'⟩ := frame tape hpreserve hlocal hclock
      exact ⟨hw.trans hw', hh.trans hh'⟩
    by_cases htag : (encodeReadWord bits).getLast? = some true
    · obtain ⟨reads, rfl⟩ :=
        (encodeReadWord_valid_iff_vector (BitString.length_of_mem_enumList hbits)).mp htag
      obtain ⟨hstaged, hrows, hfront, hbefore, hgo, hcompleted, hfinish, houtput⟩ := hgood reads
      let bits := tagCells (List.ofFn reads)
      let work := fun i : Fin d.tapes => (reads i).map eBit
      let response := lookupAction (d, ⟨st, (inputSymbolAt input p.inputPos).map eBit,
        List.ofFn work⟩)
      let row := rowFromResponse work response
      let nextState := response.elim none Act.state
      let nextPrior := (priorOut ++ (response.elim none Act.output).toList).take 2
      let go : Prop := row.isSome ∧ nextState.isSome ∧ done + 1 < fuel
      change (finish bits).workTapeSymbols flag ≠ none ↔ go at hgo
      have hlen : (log ++ row.toList).length ≤ rows.length + (done + 1 - consumed) := by
        have hrow : row.toList.length ≤ 1 := by cases row <;> simp
        rw [List.length_append]
        omega
      by_cases cont : go
      · change (staged bits = if row.isSome then _ else _) at hstaged
        rw [ite_eq_left cont.1] at hstaged
        change finish bits = if go then _ else _ at hfinish
        rw [ite_eq_left cont] at hfinish
        change finish bits = reset.refreshedCfg
          (finishRoundClockOn timed.clock ((staged bits).withState (none : Option Unit)))
          nextState (encList encUnary nextPrior) at hfinish
        rw [hstaged] at hfinish
        have hfinal : finish bits = reset.continuingCfg timed p d st reads start log priorOut :=
          hfinish
        have hstate : (reset.continuingCfg timed p d st reads start log priorOut).state = none :=
          finishRoundClockOn_state _ _
        have hresult : ((finish bits).withState (none : Option Q)).withState
            (none : Option Unit) = reset.continuingCfg timed p d st reads start log priorOut := by
          rw [hfinal]
          exact Cfg.ext hstate.symm rfl rfl rfl rfl
        have hdblank : (finish bits).workTapeSymbols (timed.clock 4) = none :=
          not_not.mp fun hd => ((hcompleted.mp hd).2 cont.2.1)
        rw [hresult]
        rw [hfinal] at hrows hfront hbefore hdblank
        have hfp := hfuel bits hbits
        rw [hfinal] at hfp
        exact Or.inr ⟨nextState.getD 0, peekWord (inputSymbolAt input p.inputPos),
          log ++ row.toList, nextPrior, done + 1, by omega, cont.2.2, by omega, hlen, hdblank,
          nextReady hscratch ready reads hrows hfront hbefore hfp⟩
      · refine Or.inl ⟨not_not.mp (fun h => cont (hgo.mp h)), fun hd => ?_⟩
        obtain ⟨hrow, hhalt⟩ := hcompleted.mp hd
        refine ⟨log ++ row.toList, nextPrior, hlen.trans ?_, List.length_take_le _ _, ?_,
          houtput hrow hhalt⟩
        · omega
        · exact storedAppend (layout := layout) (q := st) ready.stored reads hrows hfront hbefore
    · obtain ⟨_, _, hg, hd⟩ := hbad bits hbits htag
      exact Or.inl ⟨hg, fun hn => (hn hd).elim⟩
  have hi : I (fuel - consumed) c :=
    ⟨fun _ _ _ _ => ⟨rfl, rfl⟩,
      Or.inr ⟨q, saved, rows, prior, consumed, le_rfl, haveFuel, by omega,
        by simp, doneBlank, hready⟩⟩
  obtain ⟨halt, exactRuns⟩ :=
    haltsWithin_runList_repeatUntilBlank flag body hnon (T d) I zero step _ c hi
  refine ⟨halt, exactRuns, ?_⟩
  intro out hout
  rw [exactRuns] at hout
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hout
  obtain ⟨⟨remaining, frame, found⟩, blank⟩ :=
    runRounds_terminal flag body (T d) I zero (fun n p h hl => (step n p h hl).2) hi hp
  refine ⟨blank, frame, ?_⟩
  intro hd
  rcases found with stopped | ⟨_, _, _, _, _, _, _, _, _, hblank, _⟩
  · obtain ⟨log, output, hlen, hprefix, hstored, hword, hpos⟩ := stopped.2 hd
    exact ⟨log, output, hlen, hprefix,
      ⟨hstored.transcript, hstored.frontier, hstored.logBefore, hstored.readFits,
        hstored.writeFits⟩, hword, hpos⟩
  · exact (hd hblank).elim

end Turing.MultiTapeTM.Universal.WorkTranscriptRow
