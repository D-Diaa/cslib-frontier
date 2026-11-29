/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.ProofTreeReplay
public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.CompilerParametersSpace
public import CslibFrontier.Computability.Machines.AuxPDA.StackTransfer
public import CslibFrontier.Computability.Machines.AuxPDA.Sequential
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.InputPrefix
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Bit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitList
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.HaltingTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Reverse
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelNormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.OutputToTape
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Size

/-!
# Native gate frames for proof-tree replay

The Boolean stack operations and the child-guess phase act on the fixed-width gate frames of
the online proof-tree checker. A valid gate ID has exactly one native guessing trace.
-/

@[expose] public section

namespace Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit

open _root_.Turing _root_.Turing.CountingAuxPDA

variable {N k : ℕ} {input : List Bool}

open MultiTapeTM in
/-- Run a deterministic gate query on selected work tapes. The last selected tape supplies
the framed registers, followed by the physical input. The query itself writes its answer. -/
noncomputable def replayQuery {Q : Type} {m : ℕ} (tm : MultiTapeTM k Bool Q)
    (layout : Fin (k + 1) ↪ Fin m) : CountingAuxPDA m Bool Bool (InputPrefix.Control Q) :=
  ofMultiTapeCTM (MultiTapeCTM.ofDeterministic ((InputPrefix.machine tm).extendTapes layout))

open MultiTapeTM in
/-- Every branch of the query halts within the doubled clock. Its unique complete trace
retains the pending stack and the unselected work tapes. -/
theorem runReplayQuery {Q : Type} {m : ℕ} (tm : MultiTapeTM k Bool Q)
    (pre : List Bool) (cfg : Cfg k Bool Q (pre ++ input))
    (layout : Fin (k + 1) ↪ Fin m) (tapes : Fin m → ℤ → Option Bool) (heads : Fin m → ℤ)
    (stack : List Bool)
    {t : ℕ} (ht : (tm.runFrom cfg t).Halted) :
    let start := embed layout (InputPrefix.config pre cfg) tapes heads
    let final := embed layout (InputPrefix.config pre (tm.runFrom cfg t)) tapes heads
    (replayQuery tm layout).HaltsWithin (2 * t) ⟨start, stack⟩ ∧
      ∃! indices : List ℕ, indices.length ≤ 2 * t ∧
        (replayQuery tm layout).runBranch ⟨start, stack⟩ indices = some ⟨final, stack⟩ := by
  let body := InputPrefix.machine tm
  let start := InputPrefix.config pre cfg
  let final := InputPrefix.config pre (tm.runFrom cfg t)
  let embedded := body.extendTapes layout
  have hr : embedded.runFrom (embed layout start tapes heads) (2 * t) =
      embed layout final tapes heads := by
    dsimp only [embedded]
    rw [← embedHom_apply body, runFrom_map, embedHom_apply,
      show body.runFrom start (2 * t) = final from InputPrefix.runFrom_config tm pre cfg t]
  have hhalt : (embedded.runFrom (embed layout start tapes heads) (2 * t)).Halted := by
    rw [hr]
    exact (InputPrefix.config_halted_iff pre _).mpr ht
  refine ⟨?_, ?_⟩
  · exact (ofMultiTapeCTM_haltsWithin_iff (MultiTapeCTM.ofDeterministic embedded)
      (2 * t) (embed layout start tapes heads) stack).mpr
      ((MultiTapeCTM.haltsWithin_ofDeterministic_iff embedded _ _).mpr hhalt)
  · simpa only [hr, replayQuery, embedded, body, start, final] using
      (CountingAuxPDA.existsUnique_runBranch_ofDeterministic embedded
        (⟨embed layout start tapes heads, stack⟩ : AuxPDA.Cfg m Bool Bool _ input) _ hhalt)

open MultiTapeTM MultiTapeTM.ComputableInSpace in
/-- A workspace certificate for a query on registers and read-only input gives a reusable
native replay routine on the live register values. The selected machine clears its scratch
tapes and returns both input heads to their entry positions, leaving only the buffered answer.
The clock is polynomial in the physical input length and the visited work cells are logarithmic. -/
theorem exists_replayQuery_of_inSpace {ρ α β : Type}
    {encR : ρ ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : ρ × α → β} {S : ρ × α → ℕ} (live : ρ × α → Prop) (s : ℕ)
    (h : ComputableInSpace f (encPair encR encA) encB S)
    (hctx : CoversContext encR encA S)
    (hbudget : ∀ p, live p → S p ≤ s * (Nat.log2 (encA p.2).length + 1)) :
    ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (tm : MultiTapeTM (k + 1) Bool Q) (C d W : ℕ),
      ∀ p, live p →
        let input := encA p.2
        let pre := frame (encR p.1)
        let cfg := InputPrefix.config pre (tm.initCfg (pre ++ input))
        let done := InputPrefix.config pre
          (wordsCfg (pre ++ input) none
            (Function.update (fun _ => []) (Fin.last k) (encB (f p))) [] : Cfg (k + 1) Bool Q _)
        ∃ t, 2 * t ≤ C * (input.length + 1) ^ d ∧
          ∀ {m : ℕ} (layout : Fin (k + 1 + 1) ↪ Fin m)
              (tapes : Fin m → ℤ → Option Bool) (heads : Fin m → ℤ),
            (MultiTapeNTM.RunPath.ofDeterministic
              ((InputPrefix.machine tm).extendTapes layout)
              (embed layout cfg tapes heads) (2 * t)).space ≤
                W * (Nat.log2 input.length + 1) + (m - (k + 1 + 1)) ∧
            ∀ stack : List Bool,
              (replayQuery tm layout).HaltsWithin (2 * t) ⟨embed layout cfg tapes heads, stack⟩ ∧
                ∃! indices : List ℕ, indices.length ≤ 2 * t ∧
                  (replayQuery tm layout).runBranch ⟨embed layout cfg tapes heads, stack⟩ indices =
                    some ⟨embed layout done tapes heads, stack⟩ := by
  obtain ⟨time, c, ⟨j, Q, hQ, raw, hr⟩, hresult⟩ := h
  let _ : Finite Q := hQ
  obtain ⟨b, hb⟩ := hctx
  let B := b * (s + 1)
  let V := c * (s + 1)
  let A := 2 * B + 2
  obtain ⟨d, hd⟩ := raw.toMultiTapeNTM.exists_runsInTime_polynomial_of_runsInSpace_log V
  let tm := (tidy false true raw).outputToWord
  let D := (2 * (A + 1)) ^ d
  let W := 4 * V + 2 * j * (3 * V + 2 * j + 3) + 2 * j + 2 * B + 7
  refine ⟨j + j, _, inferInstance, tm, 2 * (4 * D + 4 * V + 2 * j + 6), d + 1, W,
    ?_⟩
  intro p hp
  let w := encA p.2
  let pre := frame (encR p.1)
  let L := Nat.log2 w.length + 1
  let v := c * (S p + 1)
  let m := (pre ++ w).length
  have hS : S p + 1 ≤ (s + 1) * L := by
    rw [Nat.add_mul, Nat.one_mul]
    have := hbudget p hp
    dsimp only [L, w] at *
    omega
  have hv : v ≤ V * L := by
    simpa only [v, V, Nat.mul_assoc] using Nat.mul_le_mul_left c hS
  have hR : (encR p.1).length ≤ B * L := by
    have hp' := hb p
    change (encR p.1).length + Nat.log2 w.length ≤ b * (S p + 1) at hp'
    exact (Nat.le_add_right _ _).trans (hp'.trans (by
      simpa only [B, Nat.mul_assoc] using Nat.mul_le_mul_left b hS))
  have hpre : pre.length ≤ 2 * (B * L) + 1 := by
    rw [length_frame]
    omega
  have hL : L ≤ w.length + 1 := Nat.succ_le_succ (Nat.log2_le_self _)
  have hpacked : m + 1 ≤ (A + 1) * (w.length + 1) := by
    have hprefix := Nat.mul_le_mul_left (2 * B) hL
    simp only [m, List.length_append, A, Nat.add_mul, Nat.mul_assoc, Nat.one_mul] at *
    omega
  have hlarge : w.length ≤ m := by simp [m]
  have hlog : L ≤ Nat.log2 m + 1 := by
    dsimp only [L]
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
    exact Nat.succ_le_succ (Nat.log_mono_right hlarge)
  have hrun : raw.ComputesInTimeAndSpace (pre ++ w) (encB (f p)) (time p) v := by
    simpa only [encPair_apply] using hr p
  have hclock : raw.RunsInTime (pre ++ w) (polyClock d m) :=
    hd (hrun.2.2.mono (hv.trans (Nat.mul_le_mul_left _ hlog))) hrun.2.1
  have hclean := (ComputesInTimeAndSpace.computesTidily_tidy (by decide : false ≠ true)
    (⟨hrun.1, hclock, hrun.2.2⟩ :
      raw.ComputesInTimeAndSpace (pre ++ w) (encB (f p)) (polyClock d m) v)).outputToWord
  obtain ⟨_, _, ⟨rfl, rfl⟩, path, hhead, hlast, htime, hspace⟩ :=
    (transformsTapes_iff_nil_output.mp hclean) (pre ++ w) (fun _ => []) ⟨rfl, rfl⟩
  let t := path.time
  let start := tm.initCfg (pre ++ w)
  have hstart : path.head = start := hhead.trans (initCfg_eq_wordsCfg (tm := tm) _).symm
  have hend : tm.runFrom start t = wordsCfg (pre ++ w) none
      (Function.update (fun _ => []) (Fin.last (j + j)) (encB (f p))) [] := by
    rw [← hstart]
    exact (runPath_last_eq_runFrom path).symm.trans hlast
  have hcells : (MultiTapeNTM.RunPath.ofDeterministic tm start t).space ≤
      2 * v + 2 * j * (3 * v + 2 * j + 3) + 2 * (encB (f p)).length + (j + j) + 4 := by
    rw [← hstart]
    change (MultiTapeNTM.RunPath.ofDeterministic
      (tidy false true raw).outputToWord path.head path.time).space ≤ _
    rw [← path.eq_ofDeterministic]
    exact hspace
  refine ⟨t, ?_, ?_⟩
  · have hc : polyClock d m ≤ 2 * (D * (w.length + 1) ^ d) := by
      dsimp only [polyClock, D]
      rw [← Nat.mul_pow, Nat.mul_assoc 2]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hpacked) _)
    let E := (w.length + 1) ^ (d + 1)
    have hpow : (w.length + 1) ^ d ≤ E := by
      dsimp only [E]
      rw [pow_succ]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have hlin : w.length + 1 ≤ E := by
      dsimp only [E]
      rw [pow_succ]
      exact Nat.le_mul_of_pos_left _ (pow_pos (Nat.succ_pos _) _)
    have hC := hc.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left D hpow))
    have hV := hv.trans (Nat.mul_le_mul_left V (hL.trans hlin))
    have hout := (hresult p).trans hV
    have hJ : 2 * j + 6 ≤ (2 * j + 6) * E :=
      Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _)
    change 2 * t ≤ 2 * (4 * D + 4 * V + 2 * j + 6) * E
    calc
      2 * t ≤ 2 * (4 * (D * E) + 4 * (V * E) + (2 * j + 6) * E) := by
        change t ≤ 2 * polyClock d m + 3 * v + 2 * j + 4 + (encB (f p)).length + 2 at htime
        omega
      _ = _ := by ring
  · intro mt layout tapes heads
    refine ⟨?_, ?_⟩
    · let body := InputPrefix.machine tm
      let simPath := MultiTapeNTM.RunPath.ofDeterministic body
        (InputPrefix.config pre start) (2 * t)
      have hembed := space_map_embedHom_le body layout tapes heads simPath
      rw [MultiTapeNTM.RunPath.map_ofDeterministic, embedHom_apply] at hembed
      refine hembed.trans (Nat.add_le_add_right ?_ (mt - (j + j + 1 + 1)))
      have htotal : simPath.space ≤
          (MultiTapeNTM.RunPath.ofDeterministic tm start t).space + (pre.length + 2) :=
        InputPrefix.space_runPath_le tm pre start t
      have hout := (hresult p).trans hv
      have hV := Nat.mul_le_mul_left 3 hv
      have hJ : 2 * j + 3 ≤ (2 * j + 3) * L :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      have hB := Nat.mul_le_mul_left (2 * j)
        (show 3 * v + (2 * j + 3) ≤ (3 * V + (2 * j + 3)) * L by
          rw [Nat.add_mul, Nat.mul_assoc]
          exact Nat.add_le_add hV hJ)
      have hc : 2 * j + 7 ≤ (2 * j + 7) * L := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      change simPath.space ≤ W * L
      calc
        _ ≤ 4 * (V * L) + 2 * j * ((3 * V + 2 * j + 3) * L) +
            2 * (B * L) + (2 * j + 7) * L := by
          have hB' : 2 * j * (3 * v + 2 * j + 3) ≤ 2 * j * ((3 * V + 2 * j + 3) * L) := by
            simpa only [Nat.add_assoc] using hB
          omega
        _ = _ := by dsimp only [W]; ring
    · intro stack
      have hhalt : (tm.runFrom start t).Halted := by rw [hend]; rfl
      simpa only [hend, start] using
        runReplayQuery tm pre start layout tapes heads stack hhalt

/-- Read the marked interval holding a gate frame. The native guess and pop write every cell
of the interval. The default bit only makes this word reader total on arbitrary tapes. -/
def readGateFrame (N : ℕ) (work : ℤ → Option Bool) (start : ℤ) : List Bool :=
  List.ofFn fun j : Fin N.size => (work (start + (j.val : ℤ))).getD false

private theorem readGateFrame_writeBlock (work : ℤ → Option Bool) (start : ℤ)
    (word : List Bool) (hwidth : word.length = N.size) :
    readGateFrame N (MultiTapeTM.CopyBlock.writeBlock work start
      (fun j => word[j.toNat]?) word.length) start = word := by
  apply List.ext_getElem (by simp [readGateFrame, hwidth])
  intro i hi hw
  simp only [readGateFrame, List.getElem_ofFn]
  rw [MultiTapeTM.CopyBlock.writeBlock_apply _ _ _ hw]
  simp [List.getElem?_eq_getElem hw]

open MultiTapeCTM.GuessMachine in
/-- Each valid gate ID has exactly one halting branch of the native guess whose written
work-tape frame decodes to that ID. -/
theorem existsUnique_guessGateFrame (tape : Fin k) (cfg : AuxPDA.Cfg k Bool Bool Unit input)
    (g : Fin N) (hstate : cfg.tapes.state = some ())
    (hmarks : ∀ j < N.size,
      (cfg.tapes.workTapes tape (cfg.tapes.workTapePos tape + (j : ℤ))).isSome)
    (hblank : cfg.tapes.workTapes tape (cfg.tapes.workTapePos tape + (N.size : ℤ)) = none) :
    ∃! indices : List ℕ, indices ∈ (guessWorkWord tape).branches (N.size + 1) cfg ∧
      ∃ out, (guessWorkWord tape).runBranch cfg indices = some out ∧
        decodeReplayChoice N (readGateFrame N (out.tapes.workTapes tape)
          (cfg.tapes.workTapePos tape)) = some g := by
  have hrun (word : List Bool) (hw : word.length = N.size) :
      ∃ out, (guessWorkWord tape).runBranch cfg (trace word) = some out ∧
        readGateFrame N (out.tapes.workTapes tape) (cfg.tapes.workTapePos tape) = word := by
    have h := guessWorkWord_runBranch tape cfg word hstate
      (by simpa only [hw] using hmarks) (by simpa only [hw] using hblank)
    refine ⟨_, h, ?_⟩
    simpa only [Function.update_self] using
      readGateFrame_writeBlock (cfg.tapes.workTapes tape) (cfg.tapes.workTapePos tape) word hw
  let canonical := Cslib.BitString.binaryWord N.size g.val
  have hwidth : canonical.length = N.size :=
    Cslib.BitString.length_binaryWord (g.isLt.trans (Nat.lt_size_self N))
  have hbranches := guessWorkWord_mem_branches tape cfg N.size hstate hmarks hblank
  obtain ⟨out, hout, hword⟩ := hrun canonical hwidth
  refine ⟨trace canonical, ⟨(hbranches _).mpr ⟨canonical, hwidth, rfl⟩,
    out, hout, ?_⟩, ?_⟩
  · rw [hword]
    exact (decodeReplayChoice_eq_some_iff _ _).mpr rfl
  · rintro indices ⟨hi, out', hresult, hdecoded⟩
    obtain ⟨word, hw, rfl⟩ := (hbranches _).mp hi
    obtain ⟨out'', hout', hactual⟩ := hrun word hw
    rw [hout', Option.some.injEq] at hresult
    rw [← hresult, hactual] at hdecoded
    rw [(decodeReplayChoice_eq_some_iff _ _).mp hdecoded]

/-- A prepared reversed gate frame is pushed by the native machine in one pass. The original
stack is retained below the new gate. -/
theorem pushGateFrame_runBranch (tape : Fin k) (cfg : AuxPDA.Cfg k Bool Bool Unit input)
    (g : Fin N) (pending : List (Fin N)) (hstate : cfg.tapes.state = some ())
    (hstack : cfg.stack = pendingGateBits pending)
    (hword : ∀ j ≤ N.size,
      cfg.tapes.workTapes tape (cfg.tapes.workTapePos tape + (j : ℤ)) =
        (Cslib.BitString.binaryWord N.size g.val).reverse[j]?) :
    ∃ out, (pushWorkWord tape).runBranch cfg (List.replicate (N.size + 1) 0) = some out ∧
      out.Halted ∧ out.stack = pendingGateBits (g :: pending) ∧
        out.tapes.workTapes = cfg.tapes.workTapes ∧
          ∀ i, i ≠ tape → out.tapes.workTapePos i = cfg.tapes.workTapePos i := by
  let frame := Cslib.BitString.binaryWord N.size g.val
  have hlen : frame.reverse.length = N.size := by
    rw [List.length_reverse]
    exact Cslib.BitString.length_binaryWord (g.isLt.trans (Nat.lt_size_self N))
  have h := pushWorkWord_runBranch tape cfg frame.reverse hstate
    (by simpa only [hlen] using hword)
  rw [hlen] at h
  exact ⟨_, h, rfl, by simp [pendingGateBits, hstack, frame], rfl,
    fun _ hi => Function.update_of_ne hi _ _⟩

/-- The native pop removes exactly one gate frame and writes its ID in the prepared interval.
All later pending frames are preserved. -/
theorem popGateFrame_runBranch (tape : Fin k) (cfg : AuxPDA.Cfg k Bool Bool Unit input)
    (g : Fin N) (pending : List (Fin N)) (hstate : cfg.tapes.state = some ())
    (hstack : cfg.stack = pendingGateBits (g :: pending))
    (hmarks : ∀ j < N.size,
      (cfg.tapes.workTapes tape (cfg.tapes.workTapePos tape + (j : ℤ))).isSome)
    (hblank : cfg.tapes.workTapes tape (cfg.tapes.workTapePos tape + (N.size : ℤ)) = none) :
    ∃ out, (popWorkWord tape).runBranch cfg (List.replicate (N.size + 1) 0) = some out ∧
      out.Halted ∧ out.stack = pendingGateBits pending ∧
        decodeReplayChoice N (readGateFrame N (out.tapes.workTapes tape)
          (cfg.tapes.workTapePos tape)) = some g := by
  let frame := Cslib.BitString.binaryWord N.size g.val
  have hlen : frame.length = N.size :=
    Cslib.BitString.length_binaryWord (g.isLt.trans (Nat.lt_size_self N))
  have h := popWorkWord_runBranch tape cfg frame (pendingGateBits pending) hstate hstack
    (by simpa only [hlen] using hmarks) (by simpa only [hlen] using hblank)
  have hread := readGateFrame_writeBlock (cfg.tapes.workTapes tape)
    (cfg.tapes.workTapePos tape) frame hlen
  refine ⟨_, (congrArg (fun n => (popWorkWord tape).runBranch cfg (List.replicate (n + 1) 0))
    hlen).symm.trans h, rfl, rfl, ?_⟩
  simp only [Function.update_self, hread]
  exact (decodeReplayChoice_eq_some_iff _ _).mpr rfl

open MultiTapeTM MultiTapeTM.ComputableInSpace in
/-- Prepare the reversed frame that the native push reads. The binary gate count already
accounts for the full padded width in the workspace bound. -/
theorem reversedGateFrame_inSpace {α : Type} {enc : α ↪ List Bool} {budget count : α → ℕ}
    {gate : ∀ x, Fin (count x)} (hcount : ComputableInSpace count enc encNat budget)
    (hgate : ComputableInSpace (fun x => (gate x).val) enc encNat budget) :
    ComputableInSpace (fun x => (Cslib.BitString.binaryWord (count x).size (gate x).val).reverse)
      enc encBits budget := by
  have hwidth : (fun x => (count x).size) ≼ budget := by
    simpa only [length_encNat_eq_size] using hcount.length_le
  refine (budget_comp_linear listToBits
    (budget_lowBits (budget_comp_linear natSize hcount) hgate hwidth)).of_enc_eq fun x => ?_
  rw [Cslib.BitString.binaryWord_reverse_eq_lowBits
    ((gate x).isLt.trans (Nat.lt_size_self (count x)))]

open MultiTapeTM MultiTapeTM.ComputableInSpace in
private theorem reverseBits_inSpace :
    ComputableInSpace List.reverse encBits encBits List.length := by
  refine ⟨fun w => 2 * (encBits w).length + 2, 1, ?_, ?_⟩
  · exact (computableInTimeAndSpace_reverse (encIn := encBits) (encOut := encBits)
      (f := List.reverse) fun _ => rfl).mono (fun _ => le_rfl) (fun _ => Nat.zero_le _)
  · intro w
    simp

open MultiTapeTM MultiTapeTM.ComputableInSpace in
/-- Decode a guessed replay word within the workspace for its bits and gate count.
Malformed widths and unused values yield an absent result. Successful results are binary IDs
that can be passed directly to the indexed edge query. -/
theorem decodeReplayChoice_inSpace {α : Type} {enc : α ↪ List Bool} {budget count : α → ℕ}
    {bits : α → List Bool} (hcount : ComputableInSpace count enc encNat budget)
    (hbits : ComputableInSpace bits enc encBits budget) :
    ComputableInSpace (fun x => (decodeReplayChoice (count x) (bits x)).map Fin.val)
      enc (encOption encNat) budget := by
  have hvalue : ComputableInSpace (fun x => Cslib.BitString.binaryValue (bits x))
      enc encNat budget :=
    (budget_ofBits (budget_comp_linear reverseBits_inSpace hbits)).of_enc_eq fun x =>
      congrArg encNat (by simp only [ofBits, Cslib.BitString.binaryValue, List.foldr_reverse,
        Nat.bit_val])
  have hlength := (inputLength encBits).mono_le fun w => Nat.log2_le_self (encBits w).length
  have hwidth := budget_natEq (budget_comp_linear hlength hbits)
    (budget_comp_linear natSize hcount)
  refine (budget_ite hwidth (budget_ite (budget_natLt hvalue hcount)
    (budget_optionSome hvalue) (budget_const none)) (budget_const none)).of_enc_eq fun x =>
      congrArg (encOption encNat) ?_
  by_cases hw : (bits x).length = (count x).size
  · by_cases hv : Cslib.BitString.binaryValue (bits x) < count x <;>
      simp [decodeReplayChoice, hw, hv]
  · simp [decodeReplayChoice, hw]

/-- Validate an OR choice and reverse its fixed-width word for the stack push. -/
def replayOrFrame (C : LayeredSemiUnboundedCircuit (Fin N)) [DecidableRel C.orChild]
    (parent : Fin N) (bits : List Bool) : Option (List Bool) := do
  let child ← decodeReplayChoice N bits
  if C.orChild parent child then some bits.reverse else none

/-- A successful query identifies the chosen edge and returns the canonical frame of its child. -/
theorem replayOrFrame_eq_some_iff (C : LayeredSemiUnboundedCircuit (Fin N))
    [DecidableRel C.orChild] (parent : Fin N) (bits frame : List Bool) :
    C.replayOrFrame parent bits = some frame ↔ ∃ child,
      decodeReplayChoice N bits = some child ∧ C.orChild parent child ∧
        frame = (Cslib.BitString.binaryWord N.size child.val).reverse := by
  cases h : decodeReplayChoice N bits with
  | none => simp [replayOrFrame, h]
  | some child =>
    have hword := (decodeReplayChoice_eq_some_iff bits child).mp h
    by_cases he : C.orChild parent child
    · simp [replayOrFrame, h, he, congrArg List.reverse hword, eq_comm]
    · simp [replayOrFrame, h, he]

open AuxPDA AuxPDACompiler MultiTapeTM MultiTapeTM.ComputableInSpace in
/-- Check a guessed OR-child word against the compiled circuit and prepare its reversed
push frame within the common register budget. Invalid words and non-edges yield no frame. -/
theorem compileAuxPDA_replayOrFrame_inSpace {α ρ : Type} {encA : α ↪ List Bool}
    {encR : ρ ↪ List Bool} {s t budget : ρ × α → ℕ}
    {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State)
    (eStack : StackSym ≃ Fin mStack) (eState : State ≃ Fin mState)
    {parent : ∀ p : ρ × α,
      Fin (compiledGateCount mStack mState k (encA p.2).length (s p) (t p))}
    {bits : ρ × α → List Bool}
    (hContext : CoversContext encR encA budget)
    (hs : ComputableInSpace s (encPair encR encA) encNat budget) (hRadius : s ≼ budget)
    (ht : ComputableInSpace t (encPair encR encA) encNat budget)
    (hg : ComputableInSpace (fun p => (parent p).val) (encPair encR encA) encNat budget)
    (hb : ComputableInSpace bits (encPair encR encA) encBits budget) :
    ComputableInSpace (fun p =>
      let count := compiledGateCount mStack mState k (encA p.2).length (s p) (t p)
      let C : LayeredSemiUnboundedCircuit (Fin count) :=
        compileAuxPDA M eStack eState (encA p.2) (s p) (t p)
      @replayOrFrame count C (fun g c => Classical.propDecidable (C.orChild g c))
        (parent p) (bits p))
      (encPair encR encA) (encOption encBits) budget := by
  let count (p : ρ × α) := compiledGateCount mStack mState k (encA p.2).length (s p) (t p)
  let checked (p : ρ × α) := decodeReplayChoice (count p) (bits p)
  let fallback (p : ρ × α) : Fin (count p) := ⟨0, Nat.zero_lt_succ _⟩
  let child (p : ρ × α) : Fin (count p) := (checked p).getD (fallback p)
  have hcount : ComputableInSpace count (encPair encR encA) encNat budget :=
    compiledGateCount_inSpace mStack mState k (budget_inputLength hContext) hs hRadius ht
  have hdecode := decodeReplayChoice_inSpace hcount hb
  have hchild : ComputableInSpace (fun p => (child p).val) (encPair encR encA) encNat budget :=
    (budget_optionGetD 0 hdecode).of_enc_eq fun p => congrArg encNat (by
      cases h : checked p <;> simp [child, checked, h, fallback])
  have hedge := compileAuxPDA_orChild_inSpace M eStack eState hContext hs hRadius ht hg hchild
  have hframe := budget_comp_linear reverseBits_inSpace hb
  refine (budget_ite ((budget_optionIsSome hdecode).of_enc_eq
    (g := fun p => (checked p).isSome) fun p => by simp [checked])
    (budget_ite hedge (budget_optionSome hframe) (budget_const none))
    (budget_const none)).of_enc_eq fun p => congrArg (encOption encBits) ?_
  cases h : checked p with
  | none => simp [replayOrFrame, checked, h, count]
  | some g =>
    have hc : child p = g := by simp [child, h]
    simp only [checked, count] at h
    simp only [replayOrFrame, h, Option.isSome_some, ite_true]
    rw [hc]
    by_cases he : (compileAuxPDA M eStack eState (encA p.2) (s p) (t p)).orChild (parent p) g <;>
      simp [he]

open MultiTapeTM MultiTapeTM.ComputableInSpace in
private theorem mapGateKind_inSpace {ρ G H : Type} {encR : ρ ↪ List Bool}
    {encG : G ↪ List Bool} {encH : H ↪ List Bool} {f : ρ × G → H}
    (hf : ComputableInSpace f (encPair encR encG) encH
      (fun p => (encPair encR encG p).length)) :
    ComputableInSpace (fun p : ρ × GateKind G => p.2.map (fun g => f (p.1, g)))
      (encPair encR (encGateKind encG)) (encGateKind encH)
      (fun p => (encPair encR (encGateKind encG) p).length) := by
  have hleaf : ComputableInSpace (fun p : ρ × Bool => GateKind.leaf p.2)
      (encPair encR encBool) (encGateKind encH)
      (fun p => (encPair encR encBool p).length) :=
    (budget_sumInl (encC := encSum (encSum encH (encPair encH encH)) encUnit)
      (snd encR encBool)).of_enc_eq fun _ => rfl
  have hunary : ComputableInSpace (fun p : ρ × G => GateKind.and (.unary (f p)))
      (encPair encR encG) (encGateKind encH) (fun p => (encPair encR encG p).length) :=
    (budget_sumInr (encB := encBool) (budget_sumInl (encC := encUnit)
      (budget_sumInl (encC := encPair encH encH) hf))).of_enc_eq fun _ => rfl
  let encChildren := encPair encG encG
  have hleft := budget_comp_linear hf
    (budget_prod (fst encR encChildren) (budget_comp_linear (fst encG encG) (snd encR encChildren)))
  have hright := budget_comp_linear hf
    (budget_prod (fst encR encChildren) (budget_comp_linear (snd encG encG) (snd encR encChildren)))
  have hbinary : ComputableInSpace (fun p : ρ × (G × G) =>
      GateKind.and (.binary (f (p.1, p.2.1)) (f (p.1, p.2.2))))
      (encPair encR encChildren) (encGateKind encH)
      (fun p => (encPair encR encChildren p).length) :=
    (budget_sumInr (encB := encBool) (budget_sumInl (encC := encUnit)
      (budget_sumInr (encB := encH) (budget_prod hleft hright)))).of_enc_eq fun _ => rfl
  have hor : ComputableInSpace (fun _ : ρ × Unit => GateKind.or)
      (encPair encR encUnit) (encGateKind encH)
      (fun p => (encPair encR encUnit p).length) := budget_const (GateKind.or : GateKind H)
  refine ((sumElimSnd hleaf (sumElimSnd (sumElimSnd hunary hbinary) hor)).of_encIn_eq
    (fun p : ρ × GateKind G => (p.1, GateKind.equivSum G p.2)) (fun _ => rfl)).of_enc_eq ?_
  rintro ⟨_, kind⟩
  cases kind with
  | leaf b => rfl
  | or => rfl
  | and inputs => cases inputs <;> rfl

open AuxPDA AuxPDACompiler MultiTapeTM MultiTapeTM.ComputableInSpace in
/-- Inspect a compiled gate and prepare the ordered reversed frames for its AND children.
The tag of the gate kind is retained for native dispatch. -/
theorem compileAuxPDA_replayKind_inSpace {α : Type} {enc : α ↪ List Bool}
    {s t budget : α → ℕ} {word : α → List Bool} {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State)
    (eStack : StackSym ≃ Fin mStack) (eState : State ≃ Fin mState)
    {gate : ∀ x : α, Fin (compiledGateCount mStack mState k (word x).length (s x) (t x))}
    (hn : ComputableInSpace (fun x => (word x).length) enc encNat budget)
    (hs : ComputableInSpace s enc encNat budget) (hRadius : s ≼ budget)
    (ht : ComputableInSpace t enc encNat budget)
    (hg : ComputableInSpace (fun x => (gate x).val) enc encNat budget) :
    ComputableInSpace (fun x =>
      (((compileAuxPDA M eStack eState (word x) (s x) (t x)).kind (gate x)).map fun g =>
        (Cslib.BitString.binaryWord (compiledGateCount mStack mState k
          (word x).length (s x) (t x)).size g.val).reverse))
      enc (encGateKind encBits) budget := by
  let count (x : α) := compiledGateCount mStack mState k (word x).length (s x) (t x)
  have hcount : ComputableInSpace count enc encNat budget :=
    compiledGateCount_inSpace mStack mState k hn hs hRadius ht
  have hkind := compileAuxPDA_kind_inSpace M eStack eState hn hs hRadius ht hg
  have hwidth (p : ℕ × ℕ) : p.1.size ≤ (encPair encNat encNat p).length := by
    rw [← length_encNat_eq_size, length_encPair]
    omega
  have hbits := budget_comp_linear listToBits
    (budget_lowBits (budget_comp_linear natSize (fst encNat encNat))
      (snd encNat encNat) (.of_le hwidth))
  refine (budget_comp_linear (mapGateKind_inSpace hbits) (budget_prod hcount hkind)).of_enc_eq
    fun x => congrArg (encGateKind encBits) ?_
  have hframe (g : Fin (count x)) : (Cslib.BitString.binaryWord (count x).size g.val).reverse =
      Cslib.BitString.lowBits (count x).size g.val :=
    Cslib.BitString.binaryWord_reverse_eq_lowBits (g.isLt.trans (Nat.lt_size_self (count x)))
  cases (compileAuxPDA M eStack eState (word x) (s x) (t x)).kind (gate x) with
  | leaf b => rfl
  | or => rfl
  | and inputs => cases inputs <;> simp [GateKind.map, AndInputs.map, hframe, count]

/-! ## Gate visit controller -/

/-- Work tapes shared by the native gate visit and its query phases.
A caller prepares the popped-frame interval before entering the visit. -/
structure GateVisitTapes (k : ℕ) where
  /-- The marked interval into which the popped gate is read. -/
  frame : Fin k
  /-- The reversed frame of the left or sole AND child. -/
  left : Fin k
  /-- The reversed frame of the right AND child. -/
  right : Fin k
  /-- The marked interval in which an OR child word is guessed. -/
  guess : Fin k
  /-- A flag whose false value tells the surrounding replay loop to reject. -/
  status : Fin k
  /-- The first three gate-kind bits at three work heads, in code order. -/
  tagBits : Fin 3 → Fin k

/-- Read the gate-kind prefix using the tags of `encGateKind`, with payloads omitted.
A missing prefix bit required by the tag selects rejection. -/
def gateVisitKind (tapes : GateVisitTapes k) (_ : Option Bool) (work : Fin k → Option Bool)
    (_ : Option Bool) : GateKind Unit :=
  match work (tapes.tagBits 0), work (tapes.tagBits 1), work (tapes.tagBits 2) with
  | some false, some b, _ => .leaf b
  | some true, some true, _ => .or
  | some true, some false, some false => .and (.unary ())
  | some true, some false, some true => .and (.binary () ())
  | _, _, _ => .leaf false

/-- The dispatcher's local view agrees with the existing gate encoding. The three cells
supply the first three code bits, with blank cells if the code ends earlier. -/
theorem gateVisitKind_of_encoding {G : Type} (tapes : GateVisitTapes k)
    (child : G ↪ List Bool) (kind : GateKind G) (work : Fin k → Option Bool)
    (h : ∀ i : Fin 3, work (tapes.tagBits i) = (encGateKind child kind)[i.val]?)
    (inp top : Option Bool) :
    gateVisitKind tapes inp work top = kind.map (fun _ => ()) := by
  rw [gateVisitKind, h 0, h 1, h 2]
  cases kind with
  | leaf b => rfl
  | and inputs => cases inputs <;> rfl
  | or => rfl

/-- Finish a leaf case, leaving the stack in place and setting the rejection flag if false. -/
def finishGateLeaf (tapes : GateVisitTapes k) (truth : Bool) : CountingAuxPDA k Bool Bool Unit where
  q₀ := ()
  tr _ _ _ _ :=
    [⟨⟨0, fun i => (if truth = false ∧ i = tapes.status then some (some false) else none, 0),
      none, none⟩, .stay⟩]

/-- Push the prepared child frame only on a true verdict. A blank verdict also rejects. -/
def orTransfer (tapes : GateVisitTapes k) :
    CountingAuxPDA k Bool Bool (Option (Σ _ : Bool, Unit)) :=
  dispatch (fun valid => if valid then pushWorkWord tapes.left else finishGateLeaf tapes false)
    (fun _ work _ => (work tapes.status).getD false)

/-- A rejected OR child leaves the pending stack untouched and records a false status. -/
theorem orTransfer_rejected {State : Type} (tapes : GateVisitTapes k)
    (cfg : AuxPDA.Cfg k Bool Bool State input)
    (h : (cfg.tapes.workTapeSymbols tapes.status).getD false = false) :
    ∃ out, (orTransfer tapes).runBranch (Dispatch.entry (fun _ : Bool => Unit) cfg)
        [0, 0] = some out ∧ out.Halted ∧ out.stack = cfg.stack ∧
          out.tapes.workTapeSymbols tapes.status = some false := by
  unfold orTransfer
  rw [Dispatch.runBranch_entry]
  simp only [Dispatch.selected, h, ite_true, Bool.false_eq_true, ite_false]
  let halted : AuxPDA.Cfg k Bool Bool Unit input :=
    ⟨{cfg.tapes with
      state := none
      workTapes := Function.update cfg.tapes.workTapes tapes.status
        (Function.update (cfg.tapes.workTapes tapes.status)
          (cfg.tapes.workTapePos tapes.status) (some false))}, cfg.stack⟩
  have he :
      (finishGateLeaf tapes false).runBranch
        ⟨cfg.tapes.withState (some ()), cfg.stack⟩ [0] = some halted := by
    simp only [runBranch_cons, step?, actions, finishGateLeaf, Cfg.withState,
      true_and, List.getElem?_cons_zero, Option.bind_some, AuxPDA.Action.apply?,
      AuxPDA.StackOp.apply?_stay, Option.map_some, runBranch_nil,
      Turing.Action.apply, moveInputPos_zero, Option.toList_none, List.append_nil, halted]
    congr 3
    · funext i
      by_cases hi : i = tapes.status <;> simp [hi, Function.update]
    · funext i
      by_cases hi : i = tapes.status <;> simp [hi]
  refine ⟨Dispatch.embed (State := fun _ : Bool => Unit) false halted, ?_, rfl, rfl, ?_⟩
  · change ((finishGateLeaf tapes false).runBranch
      ⟨cfg.tapes.withState (some ()), cfg.stack⟩ [0]).map
        (Dispatch.embed (State := fun _ : Bool => Unit) false) = _
    rw [he]
    rfl
  · simp [Dispatch.embed, Cfg.mapState, Cfg.workTapeSymbols, halted]

/-- A true OR verdict and a prepared child buffer push exactly the corresponding gate
frame above the old pending frames. -/
theorem orTransfer_accepted {State : Type} (tapes : GateVisitTapes k)
    (cfg : AuxPDA.Cfg k Bool Bool State input) (g : Fin N) (pending : List (Fin N))
    (hdisjoint : tapes.left ≠ tapes.status)
    (h : cfg.tapes.workTapeSymbols tapes.status = some true)
    (hstack : cfg.stack = pendingGateBits pending)
    (hword : ∀ j ≤ N.size,
      cfg.tapes.workTapes tapes.left (cfg.tapes.workTapePos tapes.left + (j : ℤ)) =
        (Cslib.BitString.binaryWord N.size g.val).reverse[j]?) :
    ∃ out, (orTransfer tapes).runBranch (Dispatch.entry (fun _ : Bool => Unit) cfg)
        (0 :: List.replicate (N.size + 1) 0) = some out ∧
        out.Halted ∧ out.stack = pendingGateBits (g :: pending) ∧
          out.tapes.workTapeSymbols tapes.status = some true := by
  let start : AuxPDA.Cfg k Bool Bool Unit input :=
    ⟨cfg.tapes.withState (some ()), cfg.stack⟩
  obtain ⟨out, hr, hh, hs, hwork, hheads⟩ :=
    pushGateFrame_runBranch tapes.left start g pending rfl hstack hword
  let tagged := Dispatch.embed (State := fun _ : Bool => Unit) true out
  refine ⟨tagged, ?_, ?_, hs, ?_⟩
  · unfold orTransfer
    rw [Dispatch.runBranch_entry]
    simp only [Dispatch.selected, h, Option.getD_some, ite_true]
    change ((pushWorkWord tapes.left).runBranch start (List.replicate (N.size + 1) 0)).map
      (Dispatch.embed (State := fun _ : Bool => Unit) true) = _
    rw [hr]
    rfl
  · have he : out.tapes.state = none := hh
    change (Dispatch.embed (State := fun _ : Bool => Unit) true out).tapes.state = none
    simp [Dispatch.embed, Cfg.mapState, he]
  · change out.tapes.workTapes tapes.status (out.tapes.workTapePos tapes.status) = some true
    rw [hwork, hheads _ hdisjoint.symm]
    exact h

/-- Read the optional OR answer on the left child tape. Record its verdict and advance past
the presence tag on success, leaving the head at the reversed child frame. -/
def prepareOrAnswer (tapes : GateVisitTapes k) : CountingAuxPDA k Bool Bool Unit where
  q₀ := ()
  tr _ _ work _ :=
    let valid := work tapes.left == some true
    [⟨⟨0, fun i => (if i = tapes.status then some (some valid) else none,
      if valid && i == tapes.left then 1 else 0), none, none⟩, .stay⟩]

/-- A buffered OR answer becomes the local verdict and child interval expected by
`orTransfer`. The preparation step leaves the pending stack unchanged. -/
theorem prepareOrAnswer_runBranch (tapes : GateVisitTapes k)
    (cfg : AuxPDA.Cfg k Bool Bool Unit input) (answer : Option (List Bool))
    (hstate : cfg.tapes.state = some ()) (hdisjoint : tapes.left ≠ tapes.status)
    (hword : ∀ j : ℕ,
      cfg.tapes.workTapes tapes.left (cfg.tapes.workTapePos tapes.left + (j : ℤ)) =
        (MultiTapeTM.encOption MultiTapeTM.encBits answer)[j]?) :
    ∃ out, (prepareOrAnswer tapes).runBranch cfg [0] = some out ∧
      out.Halted ∧ out.stack = cfg.stack ∧
        out.tapes.workTapeSymbols tapes.status = some answer.isSome ∧
        ∀ word, answer = some word → ∀ j : ℕ,
          out.tapes.workTapes tapes.left (out.tapes.workTapePos tapes.left + (j : ℤ)) =
            word[j]? := by
  let valid := (cfg.tapes.workTapeSymbols tapes.left == some true)
  have hv : valid = answer.isSome := by
    have h := hword 0
    cases answer <;> simpa [valid, Cfg.workTapeSymbols, MultiTapeTM.encBits_apply] using
      congrArg (· == some true) h
  let act : Turing.Action k Bool Unit :=
    ⟨0, fun i => (if i = tapes.status then some (some valid) else none,
      if valid && i == tapes.left then 1 else 0), none, none⟩
  let out : AuxPDA.Cfg k Bool Bool Unit input := ⟨act.apply cfg.tapes, cfg.stack⟩
  refine ⟨out, ?_, rfl, rfl, ?_, ?_⟩
  · simp only [runBranch_cons, step?, actions, hstate, prepareOrAnswer, List.getElem?_cons_zero,
      Option.bind_some, AuxPDA.Action.apply?, AuxPDA.StackOp.apply?_stay, Option.map_some,
      runBranch_nil, valid, act, out]
  · simp [out, act, Turing.Action.apply, Cfg.workTapeSymbols, hdisjoint.symm, hv]
  · rintro word rfl j
    have hn : ((j + 1 : ℕ) : ℤ) = 1 + j := by push_cast; omega
    simpa only [out, act, Turing.Action.apply, hdisjoint, ite_false, hv, Option.isSome_some,
      beq_self_eq_true, Bool.and_self, ite_true, hn, SignType.coe_one, Int.add_assoc,
      MultiTapeTM.encOption_some, MultiTapeTM.encBits_apply, List.getElem?_cons_succ] using
      hword (j + 1)

/-- Interpret a buffered optional frame at its first cell, then either push it or reject. -/
def transferOrAnswer (tapes : GateVisitTapes k) :
    CountingAuxPDA k Bool Bool (Unit ⊕ Option (Σ _ : Bool, Unit)) :=
  (prepareOrAnswer tapes).seq (orTransfer tapes)

private theorem transferOrAnswer_actions_length_le_one (tapes : GateVisitTapes k)
    (cfg : AuxPDA.Cfg k Bool Bool (Unit ⊕ Option (Σ _ : Bool, Unit)) input) :
    ((transferOrAnswer tapes).actions cfg).length ≤ 1 := by
  apply seq_actions_length_le_one
  · intro c
    cases hc : c.tapes.state <;> simp [actions, hc, prepareOrAnswer]
  · intro c
    rcases hc : c.tapes.state with _ | (_ | ⟨valid, q⟩)
    · simp [actions, hc]
    · simp [actions, hc, orTransfer, dispatch]
    · cases valid <;> cases hw : c.tapes.workTapeSymbols tapes.left <;>
        simp [actions, hc, orTransfer, dispatch, pushWorkWord, finishGateLeaf, hw]

/-- The tagged result of a query selects a stack transfer. A present child is pushed above the
old stack. An absent result leaves the pending stack intact. -/
theorem transferOrAnswer_runBranch (tapes : GateVisitTapes k)
    (cfg : AuxPDA.Cfg k Bool Bool Unit input) (child : Option (Fin N)) (pending : List (Fin N))
    (hstate : cfg.tapes.state = some ()) (hdisjoint : tapes.left ≠ tapes.status)
    (hstack : cfg.stack = pendingGateBits pending)
    (hword : ∀ j : ℕ,
      cfg.tapes.workTapes tapes.left (cfg.tapes.workTapePos tapes.left + (j : ℤ)) =
        (MultiTapeTM.encOption MultiTapeTM.encBits
          (child.map fun g => (Cslib.BitString.binaryWord N.size g.val).reverse))[j]?) :
    ∃ out, (transferOrAnswer tapes).runBranch (Sequential.left (orTransfer tapes) cfg)
        (0 :: if child.isSome then 0 :: List.replicate (N.size + 1) 0 else [0, 0]) = some out ∧
      out.Halted ∧ out.stack = pendingGateBits (child.toList ++ pending) ∧
        out.tapes.workTapeSymbols tapes.status = some child.isSome := by
  obtain ⟨mid, hmid, hmhalt, hmstack, hflag, hframe⟩ :=
    prepareOrAnswer_runBranch tapes cfg _ hstate hdisjoint hword
  cases child with
  | none =>
    have hfalse : (mid.tapes.workTapeSymbols tapes.status).getD false = false := by
      simp [hflag]
    obtain ⟨out, hrun, hh, hstack', hstatus⟩ := orTransfer_rejected tapes mid hfalse
    have hr := Sequential.runBranch_append (prepareOrAnswer tapes) (orTransfer tapes)
      hmid hmhalt hrun
    refine ⟨Sequential.right out, ?_, ?_, ?_, hstatus⟩
    · exact hr
    · exact Option.map_eq_none_iff.mpr hh
    · exact hstack'.trans (hmstack.trans hstack)
  | some g =>
    obtain ⟨out, hrun, hh, hstack', hstatus⟩ := orTransfer_accepted tapes mid g pending hdisjoint
      (by simpa only [Option.map_some, Option.isSome_some] using hflag)
      (hmstack.trans hstack) (fun j _ => hframe _ rfl j)
    have hr := Sequential.runBranch_append (prepareOrAnswer tapes) (orTransfer tapes)
      hmid hmhalt hrun
    refine ⟨Sequential.right out, ?_, ?_, hstack', hstatus⟩
    · exact hr
    · exact Option.map_eq_none_iff.mpr hh

open MultiTapeTM in
/-- Consume the rewound output of a deterministic OR-child query without an intervening copy.
The two phases have a single complete trace. It preserves the older stack frames and pushes
exactly the returned child, if present. -/
theorem replayQuery_transferOrAnswer_runBranch {Q : Type}
    (tm : MultiTapeTM (k + 1) Bool Q) (layout : Fin (k + 1 + 1) ↪ Fin N)
    (tapes : GateVisitTapes N) (pre : List Bool) {gateCount : ℕ}
    (child : Option (Fin gateCount)) (pending : List (Fin gateCount))
    (otherTapes : Fin N → ℤ → Option Bool) (otherHeads : Fin N → ℤ)
    (hleft : layout (Fin.last k).castSucc = tapes.left) (hstatus : tapes.left ≠ tapes.status)
    {start : AuxPDA.Cfg N Bool Bool (InputPrefix.Control Q) input} {indices : List ℕ}
    (hrun : (replayQuery tm layout).runBranch start indices = some
      ⟨embed layout (InputPrefix.config pre (wordsCfg (pre ++ input) (none : Option Q)
        (Function.update (fun _ => []) (Fin.last k) (encOption encBits
          (child.map fun g => (Cslib.BitString.binaryWord gateCount.size g.val).reverse))) []))
        otherTapes otherHeads, pendingGateBits pending⟩) :
    let machine := (replayQuery tm layout).seq (transferOrAnswer tapes)
    let entry := Sequential.left (transferOrAnswer tapes) start
    let trace := indices ++ (0 :: if child.isSome then 0 :: List.replicate (gateCount.size + 1) 0
      else [0, 0])
    machine.HaltsWithin trace.length entry ∧ ∃ out, machine.runBranch entry trace = some out ∧
      out.Halted ∧ out.stack = pendingGateBits (child.toList ++ pending) ∧
        out.tapes.workTapeSymbols tapes.status = some child.isSome ∧
          ∀ js target, machine.runBranch entry js = some target → target.Halted → js = trace := by
  let word := encOption encBits
    (child.map fun g => (Cslib.BitString.binaryWord gateCount.size g.val).reverse)
  let done : AuxPDA.Cfg N Bool Bool (InputPrefix.Control Q) input :=
    ⟨embed layout (InputPrefix.config pre (wordsCfg (pre ++ input) (none : Option Q)
      (Function.update (fun _ => []) (Fin.last k) word) [])) otherTapes otherHeads,
      pendingGateBits pending⟩
  let next : AuxPDA.Cfg N Bool Bool Unit input := ⟨done.tapes.withState (some ()), done.stack⟩
  have hword (j : ℕ) : next.tapes.workTapes tapes.left
      (next.tapes.workTapePos tapes.left + (j : ℤ)) = word[j]? := by
    dsimp only [next, done, Cfg.withState]
    rw [← hleft, embed_workTapes_embed, embed_workTapePos_embed,
      InputPrefix.config_workTapes, InputPrefix.config_workTapePos]
    simp only [wordsCfg, zero_add, Function.update_self, tapeOfList_ofNat]
  obtain ⟨out, hrun', hhalt, hstack, hflag⟩ :=
    transferOrAnswer_runBranch tapes next child pending rfl hstatus rfl hword
  have hdone : done.Halted := (InputPrefix.config_halted_iff pre _).mpr rfl
  dsimp only
  have htransfer : (transferOrAnswer tapes).runBranch
      (Sequential.start (transferOrAnswer tapes) done)
      (0 :: if child.isSome then 0 :: List.replicate (gateCount.size + 1) 0 else [0, 0]) =
        some out := by
    simpa only [Sequential.left, Sequential.start, next, Cfg.mapState, Cfg.withState,
      transferOrAnswer, seq_q₀, prepareOrAnswer, Option.elim_some] using hrun'
  have hfull := Sequential.runBranch_append (replayQuery tm layout) (transferOrAnswer tapes)
    hrun hdone htransfer
  have hh : (Sequential.right (First := InputPrefix.Control Q) out).Halted :=
    Option.map_eq_none_iff.mpr hhalt
  have hdet (c : AuxPDA.Cfg N Bool Bool _ input) :
      (((replayQuery tm layout).seq (transferOrAnswer tapes)).actions c).length ≤ 1 := by
    apply seq_actions_length_le_one _ _ ?_ (transferOrAnswer_actions_length_le_one tapes)
    rintro ⟨cfg, stack⟩
    rw [replayQuery, ofMultiTapeCTM_actions, List.length_map]
    cases hc : cfg.state with
    | none => simp [MultiTapeCTM.actions, hc]
    | some q => simp [MultiTapeCTM.actions_ofDeterministic _ cfg q hc]
  refine ⟨haltsWithin_of_runBranch_of_actions_length_le_one _ hdet hfull hh,
    _, hfull, hh, hstack, hflag, ?_⟩
  exact fun _ _ hr ht => runBranch_unique_of_actions_length_le_one _ hdet hr hfull ht hh

/-- The internal states of each gate case. The OR case guesses, checks, and then dispatches
to a transfer or a rejecting halt. -/
abbrev GateCaseState (Check : Type) : GateKind Unit → Type
  | .leaf _ | .and (.unary _) => Unit
  | .and (.binary _ _) => Unit ⊕ Unit
  | .or => Unit ⊕ (Check ⊕ (Unit ⊕ Option (Σ _ : Bool, Unit)))

/-- Handle a gate kind after inspection. The AND cases push their prepared child frames with
the left child on top. The OR case guesses a marked word, checks it, and interprets the buffered
optional child frame. -/
def gateVisitCase (tapes : GateVisitTapes k) {Check : Type}
    (orCheck : CountingAuxPDA k Bool Bool Check) :
    (kind : GateKind Unit) → CountingAuxPDA k Bool Bool (GateCaseState Check kind)
  | .leaf b => finishGateLeaf tapes b
  | .and (.unary _) => pushWorkWord tapes.left
  | .and (.binary _ _) => (pushWorkWord tapes.right).seq (pushWorkWord tapes.left)
  | .or => (guessWorkWord tapes.guess).seq (orCheck.seq (transferOrAnswer tapes))

/-- For prepared child buffers on distinct tapes, the binary case pushes both gate frames
in depth-first order and halts with the remaining pending frames intact. -/
theorem gateVisitCase_binary_runBranch (tapes : GateVisitTapes k) {Check : Type}
    (orCheck : CountingAuxPDA k Bool Bool Check) (cfg : AuxPDA.Cfg k Bool Bool Unit input)
    (l r : Fin N) (pending : List (Fin N)) (hstate : cfg.tapes.state = some ())
    (hstack : cfg.stack = pendingGateBits pending) (hdisjoint : tapes.left ≠ tapes.right)
    (hleft : ∀ j ≤ N.size,
      cfg.tapes.workTapes tapes.left (cfg.tapes.workTapePos tapes.left + (j : ℤ)) =
        (Cslib.BitString.binaryWord N.size l.val).reverse[j]?)
    (hright : ∀ j ≤ N.size,
      cfg.tapes.workTapes tapes.right (cfg.tapes.workTapePos tapes.right + (j : ℤ)) =
        (Cslib.BitString.binaryWord N.size r.val).reverse[j]?) :
    ∃ out, (gateVisitCase tapes orCheck (.and (.binary () ()))).runBranch
      (Sequential.left (pushWorkWord tapes.left) cfg)
      (List.replicate (N.size + 1) 0 ++ List.replicate (N.size + 1) 0) = some out ∧
        out.Halted ∧ out.stack = pendingGateBits (l :: r :: pending) := by
  let frame := Cslib.BitString.binaryWord N.size r.val
  have hlen : frame.reverse.length = N.size := by
    rw [List.length_reverse]
    exact Cslib.BitString.length_binaryWord (r.isLt.trans (Nat.lt_size_self N))
  let middle : AuxPDA.Cfg k Bool Bool Unit input :=
    ⟨{cfg.tapes with
      state := none
      workTapePos := Function.update cfg.tapes.workTapePos tapes.right
        (cfg.tapes.workTapePos tapes.right + (N.size : ℤ))}, frame ++ cfg.stack⟩
  have hpush := pushWorkWord_runBranch tapes.right cfg frame.reverse hstate
    (by simpa only [hlen] using hright)
  have hr : (pushWorkWord tapes.right).runBranch cfg (List.replicate (N.size + 1) 0) =
      some middle := by
    simpa only [hlen, List.reverse_reverse, middle] using hpush
  let next := Sequential.start (pushWorkWord tapes.left) middle
  have hnext : next.stack = pendingGateBits (r :: pending) := by
    simp [next, Sequential.start, middle, pendingGateBits, hstack, frame]
  have hnextLeft : ∀ j ≤ N.size,
      next.tapes.workTapes tapes.left (next.tapes.workTapePos tapes.left + (j : ℤ)) =
        (Cslib.BitString.binaryWord N.size l.val).reverse[j]? := by
    intro j hj
    simpa only [next, Sequential.start, Cfg.withState, middle, Function.update_of_ne hdisjoint]
      using hleft j hj
  obtain ⟨out, hout, hh, hs, _⟩ :=
    pushGateFrame_runBranch tapes.left next l (r :: pending) rfl hnext hnextLeft
  refine ⟨Sequential.right out, Sequential.runBranch_append _ _ hr rfl hout, ?_, hs⟩
  have he : out.tapes.state = none := hh
  change (Sequential.right (First := Unit) out).tapes.state = none
  simp [Sequential.right, Cfg.mapState, he]

/-- Control states for popping a gate, inspecting it, and dispatching to its case. -/
abbrev GateVisitState (Inspect Check : Type) :=
  Unit ⊕ (Inspect ⊕ Option (Σ kind : GateKind Unit, GateCaseState Check kind))

/-- Compose the native pop, a gate inspection routine, and the gate-case controller.
The inspection routine prepares the gate-kind bits and the child intervals. The OR
check puts the optional reversed child frame on the left tape with the head at the tag.
The controller records the verdict and pushes a frame on success. -/
def gateVisit (tapes : GateVisitTapes k) {Inspect Check : Type}
    (inspect : CountingAuxPDA k Bool Bool Inspect) (orCheck : CountingAuxPDA k Bool Bool Check) :
    CountingAuxPDA k Bool Bool (GateVisitState Inspect Check) :=
  (popWorkWord tapes.frame).seq
    (inspect.seq (dispatch (gateVisitCase tapes orCheck) (gateVisitKind tapes)))

end Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit
