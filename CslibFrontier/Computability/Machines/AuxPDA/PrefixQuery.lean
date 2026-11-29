/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.AuxPDA.Sequential
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.InputPrefix
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.HaltingTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelNormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.OutputToTape
import Mathlib.Data.Nat.Log

/-!
# Deterministic queries on stored registers and read-only input

A query runs a deterministic machine on an input split between a stored prefix and the
physical input. The counting auxiliary pushdown automaton preserves its stack throughout
the query. A workspace certificate gives a polynomial clock and a logarithmic bound on
visited work cells, with the answer buffered on a rewound work tape.
-/

public section

namespace Turing.CountingAuxPDA

variable {k : ℕ} {Symbol StackSym : Type} {input : List Symbol}

open MultiTapeTM in
/-- Run a deterministic tape query on selected work tapes of a counting auxiliary pushdown
automaton. The last selected tape supplies a prepared prefix followed by the physical input. -/
noncomputable def prefixQuery {Q : Type} {m : ℕ} (tm : MultiTapeTM k Symbol Q)
    (layout : Fin (k + 1) ↪ Fin m) : CountingAuxPDA m Symbol StackSym (InputPrefix.Control Q) :=
  ofMultiTapeCTM (MultiTapeCTM.ofDeterministic ((InputPrefix.machine tm).extendTapes layout))

open MultiTapeTM in
/-- Every branch of the query halts within the doubled clock. Its unique complete trace
retains the auxiliary stack and the unselected work tapes. -/
theorem prefixQuery_runBranch {Q : Type} {m : ℕ} (tm : MultiTapeTM k Symbol Q)
    (pre : List Symbol) (cfg : Cfg k Symbol Q (pre ++ input))
    (layout : Fin (k + 1) ↪ Fin m) (tapes : Fin m → ℤ → Option Symbol) (heads : Fin m → ℤ)
    (stack : List StackSym)
    {t : ℕ} (ht : (tm.runFrom cfg t).Halted) :
    let start := embed layout (InputPrefix.config pre cfg) tapes heads
    let final := embed layout (InputPrefix.config pre (tm.runFrom cfg t)) tapes heads
    (prefixQuery tm layout).HaltsWithin (2 * t) ⟨start, stack⟩ ∧
      ∃! indices : List ℕ, indices.length ≤ 2 * t ∧
        (prefixQuery tm layout).runBranch ⟨start, stack⟩ indices = some ⟨final, stack⟩ := by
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
  · simpa only [hr, prefixQuery, embedded, body, start, final] using
      (CountingAuxPDA.existsUnique_runBranch_ofDeterministic embedded
        (⟨embed layout start tapes heads, stack⟩ : AuxPDA.Cfg m Symbol StackSym _ input) _ hhalt)

open MultiTapeTM in
/-- A prefix query offers at most one transition occurrence at every configuration. -/
theorem prefixQuery_actions_length_le_one {Q : Type} {m : ℕ} (tm : MultiTapeTM k Symbol Q)
    (layout : Fin (k + 1) ↪ Fin m)
    (cfg : AuxPDA.Cfg m Symbol StackSym (InputPrefix.Control Q) input) :
    ((prefixQuery tm layout).actions cfg).length ≤ 1 := by
  obtain ⟨c, stack⟩ := cfg
  rw [prefixQuery, ofMultiTapeCTM_actions, List.length_map]
  cases hc : c.state with
  | none => simp [MultiTapeCTM.actions, hc]
  | some q => simp [MultiTapeCTM.actions_ofDeterministic _ c q hc]

open MultiTapeTM MultiTapeTM.ComputableInSpace in
/-- A workspace certificate for a query on registers and read-only input gives a reusable
native query routine on the live register values. The selected machine clears its scratch
tapes and returns both input heads to their entry positions, leaving only the buffered answer.
The clock is polynomial in the physical input length and the visited work cells are logarithmic. -/
theorem exists_prefixQuery_of_inSpace {ρ α β : Type}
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
            ∀ {StackSym : Type} (stack : List StackSym),
              (prefixQuery tm layout).HaltsWithin (2 * t) ⟨embed layout cfg tapes heads, stack⟩ ∧
                ∃! indices : List ℕ, indices.length ≤ 2 * t ∧
                  (prefixQuery tm layout).runBranch ⟨embed layout cfg tapes heads, stack⟩ indices =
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
    · intro StackSym stack
      have hhalt : (tm.runFrom start t).Halted := by rw [hend]; rfl
      simpa only [hend, start] using
        prefixQuery_runBranch tm pre start layout tapes heads stack hhalt

end Turing.CountingAuxPDA
