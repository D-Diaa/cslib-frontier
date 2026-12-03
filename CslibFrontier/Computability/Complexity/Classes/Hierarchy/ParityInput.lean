/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.ParityPrelude
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.AppendOutput
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.MarkWork
import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.ExtendTapes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Cursor
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.ExtendCursor
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapesView
import Mathlib.Tactic.FinCases

/-!
# Generating a certificate on the parity diagonal's work tapes

Place the unary scanner's left marker, run the shared counted bit scanner and rewind
the three heads. Its native run list has one occurrence per certificate of the
requested length. Append the guessed certificate to the framed input and mark both virtual
scanners. The original input cursor and unselected work tapes are preserved.
-/

namespace Cslib.Complexity.Diagonal

open Turing Turing.MultiTapeTM Turing.MultiTapeCTM Turing.MultiTapeMachine
open Turing.MultiTapeTM.Universal.WorkTranscriptRow
open Encoding (delimit)

variable {input : List Bool}

private noncomputable abbrev markAt {K : ℕ} (i : Fin K) :=
  (MultiTapeTM.markWork Bool (some true)).extendTapes (tapeEmb i)

private theorem runFrom_markAt {K : ℕ} {S : Type} (i : Fin K) (c : Cfg K Bool S input) :
    (markAt i).runFrom (c.withState (some (markAt i).q₀)) 2 =
      { c.withState (none : Option MarkWorkState) with
        workTapes := Function.update c.workTapes i
          (Function.update (c.workTapes i) (c.workTapePos i - 1) (some true)) } := by
  simp only [markAt, runFrom_tapeEmb, oneTapeCfg, Cfg.withState, extendTapes_q₀,
    MultiTapeTM.runFrom_markWork, embed_tapeEmb]
  simp

/-- The state of the certificate scanner, including its initial left marker write. -/
public abbrev ParityCertificateState := MarkWorkState ⊕ (Unit ⊕ Bool)

private noncomputable def certificateScanner : MultiTapeCTM 3 Bool ParityCertificateState :=
  (ofDeterministic (markAt 1)).seq guessReadWords

private theorem certificateScanner_nonblocking : certificateScanner.Nonblocking :=
  (nonblocking_ofDeterministic _).seq guessReadWords_nonblocking

private theorem certificateScanner_runs (p : Fin (input.length + 2)) (n : ℕ) :
    let c := wordsCfgAt input p (some certificateScanner.initial) ![encUnary n, [], []] []
    certificateScanner.HaltsWithin (2 * n + 5) c ∧
      (certificateScanner.runList (2 * n + 5) c).Perm
        ((BitString.enumList n).map fun bits => (guessReadReady p n bits).withState none) := by
  intro c
  let source := markAt (1 : Fin 3)
  let first := ofDeterministic source
  let cfg := wordsCfgAt input p (some source.q₀) ![encUnary n, [], []] []
  let start := Config.emptyOracleEquiv.symm cfg
  let mid := (guessReadCfg p n none 0 []).withState (none : Option MarkWorkState)
  have hfirst : source.runFrom cfg 2 = mid := by
    rw [show cfg = cfg.withState (some source.q₀) from rfl, runFrom_markAt]
    refine Cfg.ext rfl rfl (funext fun j => ?_) (funext fun j => ?_) rfl
    · fin_cases j <;> simp [cfg, mid, wordsCfgAt, guessReadCfg, Cfg.withState]
    · fin_cases j <;> rfl
  have hh : first.HaltsWithin 2 start.tapes := by
    rw [haltsWithin_ofDeterministic_iff]
    change (source.runFrom cfg 2).Halted
    rw [hfirst]
    rfl
  have hr : first.runList 2 start.tapes = [mid] := by
    rw [runList_ofDeterministic]
    change [source.runFrom cfg 2] = _
    rw [hfirst]
  have hm := haltsWithin_runList_guessReadWords p n
  have hs : ∀ a ∈ first.runList 2 start.tapes,
      guessReadWords.HaltsWithin (2 * n + 3) (a.withState (some guessReadWords.initial)) := by
    rw [hr]
    rintro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact hm.1
  have ht : 2 + (2 * n + 3) = 2 * n + 5 := by omega
  rw [← ht]
  refine ⟨hh.seq (nonblocking_ofDeterministic _) guessReadWords_nonblocking start 2 _ hs, ?_⟩
  change (runList (first.seq guessReadWords) _ (Sequential.left guessReadWords start).tapes).Perm _
  rw [runList_seq first guessReadWords start 2 _ hh hs, hr]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact hm.2.map (fun v => v.mapState (Option.map Sum.inr)) |>.trans (by rw [List.map_map])

/-- Place the left marker and generate one occurrence of every word of the unary length on
three selected work tapes. The selected words are length, initially blank marker, and guess. -/
public noncomputable def parityCertificateScanner {K : ℕ} (e : Fin 3 ↪ Fin K) :
    MultiTapeCTM K Bool ParityCertificateState := certificateScanner.extendTapes e

/-- The buffered certificate scanner has a transition at every live configuration. -/
public theorem parityCertificateScanner_nonblocking {K : ℕ} (e : Fin 3 ↪ Fin K) :
    (parityCertificateScanner e).Nonblocking := certificateScanner_nonblocking.extendTapes e

/-- Reindexing the scanner onto the diagonal's work tapes preserves its all-branches clock
and the exact certificate multiplicities. -/
public theorem parityCertificateScanner_runs {K : ℕ} (e : Fin 3 ↪ Fin K)
    (c : Cfg K Bool Unit input) (n : ℕ)
    (hword : ∀ j : Fin 3, c.workTapes (e j) = tapeOfList (![encUnary n, [], []] j))
    (hhead : ∀ j, c.workTapePos (e j) = 0) (hout : c.output = []) :
    let tm := parityCertificateScanner e
    let init := c.withState (some tm.initial)
    tm.HaltsWithin (2 * n + 5) init ∧
      (tm.runList (2 * n + 5) init).Perm ((BitString.enumList n).map fun bits =>
        embed e ((guessReadReady c.inputPos n bits).withState none) c.workTapes c.workTapePos) := by
  intro tm init
  let small := wordsCfgAt input c.inputPos (some certificateScanner.initial)
    ![encUnary n, [], []] []
  let cfg := Config.emptyOracleEquiv.symm small
  have he : viewCfg e init = small :=
    Cfg.ext rfl rfl (funext hword) (funext hhead) hout
  have hi : (cfg.embed e c.workTapes c.workTapePos).tapes = init := by
    change embed e small c.workTapes c.workTapePos = init
    rw [← he]
    exact embed_viewCfg e init
  have hs := certificateScanner_runs c.inputPos n
  refine ⟨?_, ?_⟩
  · rw [← hi]
    exact hs.1.embed certificateScanner_nonblocking e cfg _ _ _
  · rw [← hi, show tm = certificateScanner.extendTapes e from rfl, runList_embed]
    exact (hs.2.map (fun z => embed e z c.workTapes c.workTapePos)).trans (by
      rw [List.map_map]
      rfl)

/-- The configuration after appending the certificate and placing the virtual input
and controller markers to the left of their parked heads. -/
@[expose] public def parityAttachedCfg {K : ℕ} (ports : Fin 3 ↪ Fin K) (readMarker : Fin K)
    (c : Cfg K Bool Unit input) (v : List Bool) : Cfg K Bool Unit input :=
  let packed := Function.update c.workTapes (ports 2) (tapeOfList (delimit input ++ v))
  let virtualMarked := Function.update packed (ports 1)
    (Function.update (packed (ports 1)) (c.workTapePos (ports 1) - 1) (some true))
  { c with
    workTapes := Function.update virtualMarked readMarker
      (Function.update (virtualMarked readMarker) (c.workTapePos readMarker - 1) (some true)) }

/-- Append the guessed certificate to the framed input. The embedding selects the guess,
marker scratch and framed input in that order. After the append, the scratch tape becomes
the virtual input marker, and the controller's read scanner receives its own marker. -/
public noncomputable def parityAttachCertificate {K : ℕ} (ports : Fin 3 ↪ Fin K)
    (readMarker : Fin K) :=
  (((appendWorkField false (Function.Embedding.refl (Fin 3))).extendTapes ports).seq
    (markAt (ports 1))).seq (markAt readMarker)

/-- Attaching a certificate keeps all other cells and heads. Its native clock is linear in
the lengths of the original input and the certificate. -/
public theorem parityAttachCertificate_run {K : ℕ} (ports : Fin 3 ↪ Fin K)
    (readMarker : Fin K) (c : Cfg K Bool Unit input) (v : List Bool)
    (hword : ∀ j : Fin 3, c.workTapes (ports j) = tapeOfList (![v, [], delimit input] j))
    (hhead : ∀ j, c.workTapePos (ports j) = 0) :
    let tm := parityAttachCertificate ports readMarker
    tm.runFrom (c.withState (some tm.q₀)) (5 * v.length + 2 * (delimit input).length + 19) =
      (parityAttachedCfg ports readMarker c v).withState none := by
  intro tm
  let built := appendWorkField false (Function.Embedding.refl (Fin 3))
  let ws : Fin 3 → List Bool := ![v, [], delimit input]
  have happend : TransformsWordsAt built input c.inputPos.val c.inputPos.val ws
      (Function.update ws 2 (delimit input ++ v)) []
      (5 * v.length + 2 * (delimit input).length + 15)
      (4 * v.length + 3 * (delimit input).length + 3 + 19) := by
    have h := appendWorkField_run false (Function.Embedding.refl (Fin 3))
      input c.inputPos.val ws rfl
    dsimp only [Function.Embedding.refl_apply, Bool.false_eq_true, ite_false] at h
    change TransformsWordsAt built input c.inputPos.val c.inputPos.val ws
      (Function.update ws 2 (delimit input ++ v)) []
      (4 * v.length + 2 * (delimit input).length + v.length + 15)
      (2 * v.length + 3 * (delimit input).length + 2 * v.length + 3 + 19) at h
    exact h.mono (by omega) (by omega)
  let packed : Cfg K Bool Unit input :=
    { c with workTapes := Function.update c.workTapes (ports 2) (tapeOfList (delimit input ++ v)) }
  let marked : Cfg K Bool Unit input :=
    { packed with
      workTapes := Function.update packed.workTapes (ports 1)
        (Function.update (packed.workTapes (ports 1)) (packed.workTapePos (ports 1) - 1)
          (some true)) }
  have ha := happend.runsBetween_update ports c hword hhead
  have hm : RunsBetween (markAt (ports 1)) packed marked 2 (K * (2 + 1)) :=
    RunsBetween.of_runFrom (runFrom_markAt (ports 1) packed)
  have hr : RunsBetween (markAt readMarker) marked (parityAttachedCfg ports readMarker c v)
      2 (K * (2 + 1)) := RunsBetween.of_runFrom (runFrom_markAt readMarker marked)
  have h := ((ha.seq hm).seq hr).1
  have ht : 5 * v.length + 2 * (delimit input).length + 15 + 2 + 2 =
      5 * v.length + 2 * (delimit input).length + 19 := by omega
  rw [← ht]
  exact h

end Cslib.Complexity.Diagonal
