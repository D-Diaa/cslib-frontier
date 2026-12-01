/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.AuxPDACompiler
import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.CompilerParametersSpace
import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.BalancedCircuitSpace
-- The compiled Dyck fixtures inspect the native weight, gate-kind, and OR visit boundaries.
import all CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.NativeReplay
import CslibFrontier.Computability.Machines.AuxPDA.BoundedSurfaceSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.MarkedWorkReset
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.WordMoves
import Mathlib.Data.Fin.Tuple.Embedding

/-!
# Tests for the normal-form `AuxPDA → LayeredSemiUnboundedCircuit` compiler

Checked witnesses exercising:
1. Bounded-space surface enumeration (`BoundedSurfaceCfg`, `boundedSurfaceEquivFin`,
   `boundedSurfaceCard_le_surfaceCfgBound`) and the `Turing.window s` boundary for
   `applyBoundedTapes?` (stepping inside `[-1, 1]` returns `some`; stepping to `2 ∉ [-1, 1]`
   returns `none`).
2. Concrete push-pop `AuxPDA` (`dyck1AuxPDA`, recognizing balanced Dyck-1 parentheses with `false`
   = `(` and `true` = `)`):
   * compiled through `compileAuxPDA` to a strictly normal-form `LayeredSemiUnboundedCircuit`
     (`InNormalForm`),
   * `Eval outputGate ↔ Accepts` verified on accepting words (`[]`, `[false, true]`,
     `[false, false, true, true]`) and rejecting words (`[true]`, `[false]`, `[true, false]`),
   * `compileAuxPDA_exists_minIsolating_seed` (Work Package 1) and
     `WeightGenerator.generatedGateWeight_certified` (Work Package 2) instantiated directly on
     the compiled circuit,
   * computable `DecidableRel (compileAuxPDA …).orChild` exercised directly on `dyck1Circuit`.
3. End-to-end `LogCFL.exists_normalForm_circuit_family_certified` instantiated on `dyck1`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.AuxPDACircuitCompiler

open Turing Turing.AuxPDA Turing.MultiTapeTM Cslib.Complexity
open Cslib.Circuits.Boolean Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit
open Cslib.BitString
open Cslib.Circuits.Boolean.AuxPDACompiler
open Cslib.Code.JustesenFamily Cslib.Reachability.Hoza

/-! ## 1. Window boundary witness for `BoundedSurfaceCfg` and `applyBoundedTapes?` -/

-- Two ternary tape words, with heads at opposite ends of the radius-one window.
example :
    let d : BoundedSurfaceDigits := ⟨0, 0, 2, 20 * 27 + 4, 0, 0⟩
    d.workHead 2 1 0 = 0 ∧ d.workHead 2 1 1 = 2 ∧
      d.workSymbol 2 1 0 = 2 ∧ d.workSymbol 2 1 1 = 1 ∧
      d.writtenWorkTapeWord 2 1 1 2 = 5 := by decide

private def unitEquivFin1 : Unit ≃ Fin 1 where
  toFun _ := ⟨0, by decide⟩
  invFun _ := ()
  left_inv _ := rfl
  right_inv i := by fin_cases i; rfl

-- Initial work heads occupy the center cell on both radius-one tapes.
example : boundedSurfaceStartIndex 1 1 2 1 1 = 135594 := by decide

-- The same numbered layout reads a data cell and leaves both end cells blank.
example :
    boundedSurfaceInputSymbol 1 1 0 0 0 [true] = none ∧
    boundedSurfaceInputSymbol 1 1 0 0 12 [true] = some true ∧
    boundedSurfaceInputSymbol 1 1 0 0 24 [true] = none := by
  decide

-- The first head sees true and the other sees false, in tape order.
example :
    let d : BoundedSurfaceDigits := ⟨0, 1, 2, 20 * 27 + 4, 1, 0⟩
    let symbols : Fin 2 → Option Bool := fun i => some (i.val == 0)
    d.matchesObservation 1 () (some ()) symbols unitEquivFin1 unitEquivFin1 = true ∧
    d.matchesObservation 1 () (some ()) (fun i => symbols i.rev)
      unitEquivFin1 unitEquivFin1 = false := by
  decide

-- Check clamping and the state, stack and output summaries alongside the boundary write.
example :
    let before : BoundedSurfaceDigits := ⟨2, 1, 2, 0, 0, 0⟩
    let after : BoundedSurfaceDigits := ⟨2, 0, 1, 2, 1, 1⟩
    let act : Turing.Action 1 Bool Unit :=
      ⟨.pos, fun _ => (some (some true), .neg), some true, none⟩
    before.matchesTapeAction after 1 1 act (some ()) unitEquivFin1 unitEquivFin1 = true ∧
    before.matchesTapeAction { after with output := 2 } 1 1 act (some ())
      unitEquivFin1 unitEquivFin1 = false ∧
    before.matchesTapeAction after 1 1
      { act with workTapes := fun _ : Fin 1 => (some (some true), .pos) }
      (some ()) unitEquivFin1 unitEquivFin1 = false := by
  decide

open ComputableInSpace in
example :
    ComputableInSpace (fun id => (boundedSurfaceDigits 1 1 2 1 id).workSymbol 2 1 1)
      encNat encNat (fun id => (encNat id).length) ∧
    ComputableInSpace (fun id => (boundedSurfaceDigits 1 1 2 1 id).writtenWorkTapeWord 2 1 1 2)
      encNat encNat (fun id => (encNat id).length) := by
  have hid := budget_id (enc := encNat) (.refl _)
  have hs : ComputableInSpace (fun _ => 1) encNat encNat (fun id => (encNat id).length) :=
    budget_const 1
  have hr : (fun _ : ℕ => 1) ≼ (fun id => (encNat id).length) :=
    .of_le_linear 0 1 fun _ => by simp
  have hd := boundedSurfaceDigits_inSpace 1 1 2 hid hs hr
  exact ⟨BoundedSurfaceDigits.workSymbol_inSpace (1 : Fin 2) hd hs hr,
    BoundedSurfaceDigits.writtenWorkTapeWord_inSpace (1 : Fin 2) hd hs hr (budget_const 2)⟩

/-- A 1-tape bounded surface configuration with head at the right boundary `+1 ∈ window 1`:
moving left stays inside `[-1, 1]` (`isSome`), while moving right leaves `[-1, 1]` (`none`). -/
example :
    let b : BoundedSurfaceCfg 1 Unit Unit [] 1 :=
      { inputPos := ⟨1, by decide⟩
        state := some ()
        workTapes := fun _ _ => none
        workTapePos := fun _ => ⟨1, by decide⟩
        topSym := none
        outputSummary := .empty }
    let moveRight : Turing.Action 1 Bool Unit :=
      { inputTape := 0, workTapes := fun _ => (some (some true), 1), output := none,
        state := some () }
    let moveLeft : Turing.Action 1 Bool Unit :=
      { inputTape := 0, workTapes := fun _ => (some (some true), -1), output := none,
        state := some () }
    applyBoundedTapes? moveRight b none = none ∧
    (applyBoundedTapes? moveLeft b none).isSome = true := by
  intro b moveRight moveLeft
  refine ⟨?_, ?_⟩
  · unfold applyBoundedTapes?
    split_ifs with h
    · exfalso
      have h0 := h 0
      simp [b, moveRight, Turing.mem_window] at h0
    · rfl
  · unfold applyBoundedTapes?
    split_ifs with h
    · rfl
    · exfalso
      apply h
      intro i
      fin_cases i
      simp [b, moveLeft, Turing.mem_window]

/-! ## 2. Concrete Dyck-1 `AuxPDA` compiled to a normal-form semi-unbounded circuit -/

private def dyck1Balance : ℕ → List Bool → Bool
  | depth, [] => depth == 0
  | depth, false :: rest => dyck1Balance (depth + 1) rest
  | 0, true :: _ => false
  | depth + 1, true :: rest => dyck1Balance depth rest

private abbrev pushAct : AuxPDA.Action 0 Bool Unit Unit :=
  ⟨{ inputTape := 1, workTapes := Fin.elim0, output := none, state := some () }, .push ()⟩

private abbrev popAct : AuxPDA.Action 0 Bool Unit Unit :=
  ⟨{ inputTape := 1, workTapes := Fin.elim0, output := none, state := some () }, .pop⟩

private abbrev haltAct (b : Bool) : AuxPDA.Action 0 Bool Unit Unit :=
  ⟨{ inputTape := 0, workTapes := Fin.elim0, output := some b, state := none }, .stay⟩

private def dyck1Tr : Option Bool → Option Unit → List (AuxPDA.Action 0 Bool Unit Unit)
  | some false, _ => [pushAct]
  | some true, some () => [popAct]
  | some true, none => [haltAct false]
  | none, none => [haltAct true]
  | none, some () => [haltAct false]

private def dyck1Counting : CountingAuxPDA 0 Bool Unit Unit where
  q₀ := ()
  tr _ inp _ top := dyck1Tr inp top

private abbrev dyck1AuxPDA : AuxPDA 0 Bool Unit Unit := dyck1Counting.toAuxPDA

private instance (q : Unit) (inp : Option Bool) (work : Fin 0 → Option Bool)
    (top : Option Unit) (act : AuxPDA.Action 0 Bool Unit Unit) :
    Decidable (dyck1AuxPDA.Tr q inp work top act) := by
  change Decidable (act ∈ dyck1Tr inp top)
  infer_instance

-- Reading the push and pop at different positions must restore the original empty top.
example :
    let word := [false, true]
    let src := initBoundedSurface dyck1AuxPDA word 0
    let mid := { src with inputPos := 2, topSym := some () }
    let dst := { src with inputPos := 3 }
    let index := boundedSurfaceEquivFin unitEquivFin1 unitEquivFin1 word 0
    let pushSymbol := boundedSurfaceInputSymbol 1 1 0 0 (index src).val word
    let popSymbol := boundedSurfaceInputSymbol 1 1 0 0 (index mid).val word
    boundedPushPopWithSymbols unitEquivFin1 unitEquivFin1 dyck1AuxPDA word.length 0
        (index src).val (index mid).val (index mid).val (index dst).val
        pushSymbol popSymbol = true ∧
    ¬ boundedPushPopWithSymbols unitEquivFin1 unitEquivFin1 dyck1AuxPDA word.length 0
        (index src).val (index mid).val (index mid).val (index { dst with topSym := some () }).val
        pushSymbol popSymbol = true := by
  dsimp only
  rw [boundedSurfaceInputSymbol_eq, boundedSurfaceInputSymbol_eq]
  rw [boundedPushPopWithSymbols_eq_true, boundedPushPopWithSymbols_eq_true]
  decide

private def dyck1Cfg (w : List Bool) (pos : Fin (w.length + 2)) (stack : List Unit) :
    AuxPDA.Cfg 0 Bool Unit Unit w :=
  ⟨⟨some (), pos, Fin.elim0, Fin.elim0, []⟩, stack⟩

private lemma dyck1Cfg_init (w : List Bool) :
    dyck1AuxPDA.initCfg w = dyck1Cfg w ⟨1, by omega⟩ [] := by
  refine AuxPDA.Cfg.ext (Turing.Cfg.ext_zero_tapes rfl ?_ rfl) rfl
  ext
  change (1 : ℕ) % (w.length + 2) = 1
  exact Nat.mod_eq_of_lt (by omega)

private lemma haltsWithin_singleton_of_eq {w : List Bool} {fuel : ℕ}
    {c c' : AuxPDA.Cfg 0 Bool Unit Unit w} {act : AuxPDA.Action 0 Bool Unit Unit}
    (hact : dyck1Counting.actions c = [act]) (happly : act.apply? c = some c')
    (hnext : dyck1Counting.HaltsWithin fuel c') : dyck1Counting.HaltsWithin (fuel + 1) c := by
  refine .step (by simp [hact]) (fun idx => ?_) (fun idx nextCfg h => ?_)
  · have h0 : idx.val = 0 := by have := idx.isLt; simp [hact] at this; omega
    simp [hact, h0, happly]
  · have h0 : idx.val = 0 := by have := idx.isLt; simp [hact] at this; omega
    simp only [hact, h0, List.getElem_cons_zero, happly, Option.some.injEq] at h
    exact h ▸ hnext

private lemma acceptCount_singleton_of_eq {w : List Bool} {fuel : ℕ}
    {c c' : AuxPDA.Cfg 0 Bool Unit Unit w} {act : AuxPDA.Action 0 Bool Unit Unit}
    (hstate : c.tapes.state = some ()) (hact : dyck1Counting.actions c = [act])
    (happly : act.apply? c = some c') :
    dyck1Counting.acceptCount (fuel + 1) c = dyck1Counting.acceptCount fuel c' := by
  rw [CountingAuxPDA.acceptCount, CountingAuxPDA.branchCount_succ _ _ _ _ () hstate]
  have hlen : (dyck1Counting.actions c).length = 1 := by rw [hact]; rfl
  rw [Finset.sum_eq_single ⟨0, by omega⟩]
  · have h0 : (dyck1Counting.actions c)[0]'(by omega) = act := by simp [hact]
    rw [h0, happly]
    rfl
  · intro j _ hj; exfalso; apply hj; ext; omega
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma acceptCount_of_halted {w : List Bool} {fuel : ℕ}
    {c : AuxPDA.Cfg 0 Bool Unit Unit w} (hh : c.Halted) :
    dyck1Counting.acceptCount fuel c = if c.tapes.output == [true] then 1 else 0 := by
  rw [CountingAuxPDA.acceptCount, CountingAuxPDA.branchCount,
    dyck1Counting.branches_of_halted hh, Finset.filter_singleton]
  simp only [CountingAuxPDA.runBranch, Option.any_some, beq_iff_eq]
  split_ifs <;> simp

private lemma dyck1_halts_and_count (w : List Bool) :
    ∀ (rest : List Bool) (i : ℕ) (hi : i + rest.length = w.length),
      w.drop i = rest → ∀ (stack : List Unit),
      dyck1Counting.HaltsWithin (rest.length + 1) (dyck1Cfg w ⟨i + 1, by omega⟩ stack) ∧
      dyck1Counting.acceptCount (rest.length + 1) (dyck1Cfg w ⟨i + 1, by omega⟩ stack) =
        if dyck1Balance stack.length rest then 1 else 0 := by
  intro rest
  induction rest with
  | nil =>
    intro i hi _ stack
    have hiEq : i = w.length := by simp only [List.length_nil, add_zero] at hi; exact hi
    have hinp : (dyck1Cfg w ⟨i + 1, by omega⟩ stack).tapes.inputSymbol = none :=
      Turing.inputSymbol_eq_none_of_boundary (.inr (by simp [dyck1Cfg, hiEq]))
    have hact : dyck1Counting.actions (dyck1Cfg w ⟨i + 1, by omega⟩ stack) =
        dyck1Tr none stack.head? := by
      change dyck1Tr (dyck1Cfg w ⟨i + 1, by omega⟩ stack).tapes.inputSymbol stack.head? = _
      rw [hinp]
    cases stack with
    | nil =>
      refine ⟨haltsWithin_singleton_of_eq hact rfl (.halt rfl), ?_⟩
      rw [List.length_nil, acceptCount_singleton_of_eq rfl hact rfl, acceptCount_of_halted rfl]
      rfl
    | cons _ _ =>
      refine ⟨haltsWithin_singleton_of_eq hact rfl (.halt rfl), ?_⟩
      rw [List.length_nil, acceptCount_singleton_of_eq rfl hact rfl, acceptCount_of_halted rfl]
      rfl
  | cons b rest ih =>
    intro i hi hdrop stack
    have hilt : i < w.length := by simp at hi; omega
    have hwi : w[i] = b := by
      have h := congrArg List.head? hdrop
      simpa [List.head?_drop, hilt] using h
    have hinp : (dyck1Cfg w ⟨i + 1, by omega⟩ stack).tapes.inputSymbol = some b := by
      have h := Turing.inputSymbolInner (cfg := (dyck1Cfg w ⟨i + 1, by omega⟩ stack).tapes) i
        (by simp [dyck1Cfg]; omega) hilt
      simpa [hwi] using h
    have hact : dyck1Counting.actions (dyck1Cfg w ⟨i + 1, by omega⟩ stack) =
        dyck1Tr (some b) stack.head? := by
      change dyck1Tr (dyck1Cfg w ⟨i + 1, by omega⟩ stack).tapes.inputSymbol stack.head? = _
      rw [hinp]
    have hmove : Turing.moveInputPos (⟨i + 1, by omega⟩ : Fin (w.length + 2)) 1 =
        ⟨(i + 1) + 1, by omega⟩ := by
      simpa using Turing.moveInputPos_pos_of_ne_right (⟨i + 1, by omega⟩ : Fin (w.length + 2))
        (by simp; omega)
    have hdrop' : w.drop (i + 1) = rest := by
      have := congrArg List.tail hdrop
      simpa [List.tail_drop] using this
    cases b with
    | false =>
      have hnextCfg : pushAct.apply? (dyck1Cfg w ⟨i + 1, by omega⟩ stack) =
          some (dyck1Cfg w ⟨(i + 1) + 1, by omega⟩ (() :: stack)) :=
        AuxPDA.Action.apply?_eq_some_iff.mpr
          ⟨() :: stack, rfl, AuxPDA.Cfg.ext (Turing.Cfg.ext_zero_tapes rfl hmove.symm rfl) rfl⟩
      obtain ⟨hH, hC⟩ := ih (i + 1) (by simp at hi; omega) hdrop' (() :: stack)
      refine ⟨haltsWithin_singleton_of_eq hact hnextCfg hH, ?_⟩
      rw [List.length_cons, acceptCount_singleton_of_eq rfl hact hnextCfg]
      exact hC
    | true =>
      cases stack with
      | nil =>
        refine ⟨haltsWithin_singleton_of_eq hact rfl (.halt rfl), ?_⟩
        rw [List.length_cons, acceptCount_singleton_of_eq rfl hact rfl, acceptCount_of_halted rfl]
        rfl
      | cons _ restStack =>
        have hnextCfg : popAct.apply? (dyck1Cfg w ⟨i + 1, by omega⟩ (() :: restStack)) =
            some (dyck1Cfg w ⟨(i + 1) + 1, by omega⟩ restStack) :=
          AuxPDA.Action.apply?_eq_some_iff.mpr
            ⟨restStack, rfl, AuxPDA.Cfg.ext (Turing.Cfg.ext_zero_tapes rfl hmove.symm rfl) rfl⟩
        obtain ⟨hH, hC⟩ := ih (i + 1) (by simp at hi; omega) hdrop' restStack
        refine ⟨haltsWithin_singleton_of_eq hact hnextCfg hH, ?_⟩
        rw [List.length_cons, acceptCount_singleton_of_eq rfl hact hnextCfg]
        exact hC

private lemma dyck1_decides :
    dyck1AuxPDA.DecidesInTimeAndSpace encBits {w | dyck1Balance 0 w = true}
      (fun _ => 0) (fun w => w.length + 1) := by
  have hcounts : dyck1Counting.CountsInTimeAndSpace encBits
      (fun w => if dyck1Balance 0 w then 1 else 0) (fun _ => 0) (fun w => w.length + 1) := by
    intro w
    obtain ⟨hH, hC⟩ := dyck1_halts_and_count w w 0 (by simp) (by simp) []
    rw [← dyck1Cfg_init w] at hH hC
    exact ⟨AuxPDA.runsInSpace_zero_tapes _ _ _, hH, hC.symm⟩
  exact hcounts.decidesInTimeAndSpace fun w => by
    simp only [Set.mem_ofPred_eq]
    split_ifs <;> simp [*]

/-- Compiled normal-form circuit for `dyck1AuxPDA` on word `w`. -/
private abbrev dyck1Circuit (w : List Bool) :=
  compileAuxPDA dyck1AuxPDA unitEquivFin1 unitEquivFin1 w 0 (w.length + 1)

private abbrev dyck1Out (w : List Bool) :=
  compiledOutputGate 1 1 0 w.length 0 (w.length + 1)

-- Read the two parameters of the Dyck compiler directly from its input.
example : ComputableInSpace
    (fun w : List Bool => (compiledSurfaceCount 1 1 0 w.length 0, compiledRounds (w.length + 1)))
    encBits (encPair encNat encNat) (fun w => Nat.log2 w.length + 1) := by
  simpa only [encBits_apply, Nat.zero_mul, pow_one, one_mul] using
    compiledDimensions_inSpace encBits 1 1 0 0 1 1

private abbrev DyckEmptySurface := Fin (compiledSurfaceCount 1 1 0 0 0)

private abbrev encDyckEmptySurface : DyckEmptySurface ↪ List Bool :=
  Fin.valEmbedding.trans encNat

-- The drain-augmented compiler's accepting endpoints are read from the binary surface ID.
open ComputableInSpace in
example : ComputableInSpace
    (fun v : DyckEmptySurface =>
      decide ((drainSurfaceEquivFin unitEquivFin1 unitEquivFin1 [] 0).symm v).IsAcceptingEmpty)
    encDyckEmptySurface encBool (fun v => (encDyckEmptySurface v).length) := by
  have hi := (budget_id (enc := encDyckEmptySurface) (.refl _)).of_enc_eq
    (g := fun v : DyckEmptySurface => v.val) (encC := encNat) fun _ => rfl
  refine (boundedSurfaceDigits_acceptsEmpty_inSpace 1 2 0 hi
    (budget_const 0) (.of_le fun _ => Nat.zero_le _)).of_enc_eq fun v => congrArg encBool ?_
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact (boundedSurfaceDigits_acceptsEmpty_iff unitEquivFin1
    ((Equiv.optionCongr unitEquivFin1).trans (finSuccEquiv 1).symm) [] 0 v).symm

/-- For every word `w`, the compiled `dyck1AuxPDA` circuit is strictly in `InNormalForm`, agrees
exactly with `dyck1Balance 0 w = true` and `dyck1AuxPDA.Accepts w`, and admits a min-isolating
Justesen seed. -/
private theorem dyck1Circuit_spec (w : List Bool) :
    (dyck1Circuit w).InNormalForm ∧
    ((dyck1Circuit w).Eval (dyck1Out w) ↔ dyck1AuxPDA.Accepts w) ∧
    ((dyck1Circuit w).Eval (dyck1Out w) ↔ dyck1Balance 0 w = true) ∧
    (∃ seed, (dyck1Circuit w).IsMinIsolating ((dyck1Circuit w).generatedGateWeight seed)) := by
  obtain ⟨hs, ht, hacc⟩ := dyck1_decides w
  have heval := compileAuxPDA_eval_iff dyck1AuxPDA unitEquivFin1 unitEquivFin1 w hs ht
  exact ⟨compileAuxPDA_inNormalForm dyck1AuxPDA unitEquivFin1 unitEquivFin1 w 0 (w.length + 1),
    heval, heval.trans hacc.symm,
    compileAuxPDA_exists_minIsolating_seed dyck1AuxPDA unitEquivFin1 unitEquivFin1 w 0
      (w.length + 1)⟩

/-- Concrete accepting and rejecting witnesses through the compiled normal-form circuit:
accepts `[]`, `()`, `(())`, and rejects `)`, `(`, `)(`. -/
example :
    (dyck1Circuit []).Eval (dyck1Out []) ∧
    (dyck1Circuit [false, true]).Eval (dyck1Out [false, true]) ∧
    (dyck1Circuit [false, false, true, true]).Eval (dyck1Out [false, false, true, true]) ∧
    ¬(dyck1Circuit [true]).Eval (dyck1Out [true]) ∧
    ¬(dyck1Circuit [false]).Eval (dyck1Out [false]) ∧
    ¬(dyck1Circuit [true, false]).Eval (dyck1Out [true, false]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (dyck1Circuit_spec []).2.2.1.mpr (by decide)
  · exact (dyck1Circuit_spec [false, true]).2.2.1.mpr (by decide)
  · exact (dyck1Circuit_spec [false, false, true, true]).2.2.1.mpr (by decide)
  · intro h; exact absurd ((dyck1Circuit_spec [true]).2.2.1.mp h) (by decide)
  · intro h; exact absurd ((dyck1Circuit_spec [false]).2.2.1.mp h) (by decide)
  · intro h; exact absurd ((dyck1Circuit_spec [true, false]).2.2.1.mp h) (by decide)

/-- Computable `DecidableRel` on `(dyck1Circuit w).orChild` synthesizes cleanly and agrees with
`(dyck1Circuit w).orChild`. -/
example (w : List Bool)
    (g c : Fin (compiledGateCount 1 1 0 w.length 0 (w.length + 1))) :
    decide ((dyck1Circuit w).orChild g c) = true ↔ (dyck1Circuit w).orChild g c :=
  decide_eq_true_iff

/-! ## 3. End-to-end `LogCFL` certification witness on `dyck1` -/

example :
    ∃ (N : List Bool → ℕ)
      (C : ∀ w, LayeredSemiUnboundedCircuit (Fin (N w)))
      (out : ∀ w, Fin (N w)),
      PolyBounded (fun w => (encBits w).length) N ∧
      (∀ w, (C w).InNormalForm) ∧
      (∀ w, dyck1Balance 0 w = true ↔ (C w).Eval (out w)) ∧
      (∀ w, ∃ seed, (C w).IsMinIsolating ((C w).generatedGateWeight seed)) := by
  have hmem : {w | dyck1Balance 0 w = true} ∈ LogCFL encBits :=
    ⟨0, Unit, Unit, inferInstance, inferInstance, dyck1AuxPDA, 0, fun w => w.length + 1,
      PolyBounded.of_forall_le 1 1 fun w => by simp [encBits_apply],
      dyck1_decides.mono (fun _ => by simp) (fun _ => le_rfl)⟩
  obtain ⟨N, C, out, -, -, -, -, -, -, -, -, -, hpoly, hnorm, heval, -, hiso, -, -⟩ :=
    LogCFL.exists_normalForm_circuit_family_certified hmem
  exact ⟨N, C, out, hpoly, hnorm, heval, hiso⟩

-- Even with no surfaces or rounds, the two constants and the output occupy three IDs.
example : (balancedOutputGate 0 0).val = 2 := by
  rw [balancedOutputGate_val]
  decide

-- Both queries on the compiled Dyck circuit use workspace linear in the gate ID length.
open ComputableInSpace in
example :
    ComputableInSpace (fun g => (dyck1Circuit []).layer g)
      (Fin.valEmbedding.trans encNat) encNat (fun g => (encNat g.val).length) ∧
    ComputableInSpace (fun g => ((dyck1Circuit []).kind g).map Fin.val)
      (Fin.valEmbedding.trans encNat) (encGateKind encNat) (fun g => (encNat g.val).length) := by
  have hid := budget_id
    (enc := (Fin.valEmbedding (n := compiledGateCount 1 1 0 0 0 1)).trans encNat) (.refl _)
  have hg := hid.of_enc_eq (encC := encNat) (g := fun g => g.val) fun _ => rfl
  have hRadius : (fun _ : Fin (compiledGateCount 1 1 0 0 0 1) => 0) ≼
      (fun g => (encNat g.val).length) := .of_le fun _ => Nat.zero_le _
  exact ⟨compileAuxPDA_layer_inSpace dyck1AuxPDA unitEquivFin1 unitEquivFin1
      (budget_const 0) (budget_const 0) hRadius (budget_const 1) hg,
    compileAuxPDA_kind_inSpace dyck1AuxPDA unitEquivFin1 unitEquivFin1
      (budget_const 0) (budget_const 0) hRadius (budget_const 1) hg⟩

private abbrev TestGate := Fin (balancedGateCount 2 1)

private abbrev encTestGate : TestGate ↪ List Bool := Fin.valEmbedding.trans encNat

private abbrev testEdgeCircuit : LayeredSemiUnboundedCircuit TestGate :=
  balancedCircuitFin (0 : Fin 2) (· = 1) (fun _ _ => False) (fun _ _ _ _ => False) 1

open ComputableInSpace in
example : ComputableInSpace
    (fun p : TestGate × TestGate => decide (testEdgeCircuit.orChild p.1 p.2))
    (encPair encTestGate encTestGate) encBool
    (fun p => (encPair encTestGate encTestGate p).length) := by
  have hp := (fst encTestGate encTestGate).of_enc_eq
    (g := fun p : TestGate × TestGate => p.1.val) (encC := encNat) fun _ => rfl
  have hc := (snd encTestGate encTestGate).of_enc_eq
    (g := fun p : TestGate × TestGate => p.2.val) (encC := encNat) fun _ => rfl
  unfold testEdgeCircuit
  exact balancedCircuitFin_orChild_inSpace (fun _ v => decide (v = 1))
    (fun _ _ _ => false) (fun _ _ _ _ _ => false)
    (fun _ v => by simp [Fin.ext_iff])
    (fun _ _ _ => by simp) (fun _ _ _ _ _ => by simp)
    (fun h => budget_natEq h (budget_const 1)) (fun _ _ => budget_const false)
    (fun _ _ _ _ => budget_const false) (budget_const 2) (budget_const 1) hp hc

private abbrev dyckEdgeWord : List Bool := [false, true]

private abbrev dyckGateCount := compiledGateCount 1 1 0 dyckEdgeWord.length 0
  (dyckEdgeWord.length + 1)

private abbrev DyckEdgeGate := Fin dyckGateCount

private abbrev encDyckEdgeGate : DyckEdgeGate ↪ List Bool := Fin.valEmbedding.trans encNat

private def encDyckEdgeInput : Unit ↪ List Bool :=
  ⟨fun _ => dyckEdgeWord, fun _ _ _ => Subsingleton.elim _ _⟩

-- The round-zero context gate has an edge to true via the matched push and pop on the input.
private def matchedDyckEdge : DyckEdgeGate × DyckEdgeGate :=
  let start := initBoundedSurface dyck1AuxPDA.withEmptyStackHalt dyckEdgeWord 0
  let middle := { start with inputPos := 2, topSym := some () }
  let finish := { start with inputPos := 3 }
  let surface := drainSurfaceEquivFin unitEquivFin1 unitEquivFin1 dyckEdgeWord 0
  let gate := balancedGateEquivFin (compiledSurfaceCount 1 1 0 dyckEdgeWord.length 0)
    (compiledRounds (dyckEdgeWord.length + 1))
  ⟨gate (.orQ 0 (surface start) (surface finish) (surface middle) (surface middle)),
    gate .andTrue⟩

private theorem matchedDyckEdge_isEdge :
    (dyck1Circuit dyckEdgeWord).orChild matchedDyckEdge.1 matchedDyckEdge.2 := by
  simp only [matchedDyckEdge, compileAuxPDA, balancedCircuitFin,
    LayeredSemiUnboundedCircuit.reindex, Equiv.symm_apply_apply, balancedCircuit,
    BalancedGate.orChild]
  right
  simp only [Equiv.symm_apply_apply]
  decide +kernel

private abbrev dyckParentWord := finWord matchedDyckEdge.1

private noncomputable def dyckInspection (p : List Bool × Unit) : GateKind (List Bool) :=
  (dyck1Circuit (encDyckEdgeInput p.2)).replayGateKind p.1

private abbrev dyckInspectionBudget (p : List Bool × Unit) :=
  (encBits p.1).length + Nat.log2 (encDyckEdgeInput p.2).length

open ComputableInSpace in
private theorem dyckInspection_inSpace :
    ComputableInSpace dyckInspection (encPair encBits encDyckEdgeInput) (encGateKind encBits)
      dyckInspectionBudget :=
  compileAuxPDA_replayGateKind_inSpace dyck1AuxPDA unitEquivFin1 unitEquivFin1
    (.refl _) (budget_const 0) (.of_le fun _ => Nat.zero_le _) (budget_const 3)

private theorem dyckInspection_or : dyckInspection (dyckParentWord, ()) = .or := by
  change (dyck1Circuit dyckEdgeWord).replayGateKind dyckParentWord = .or
  rw [replayGateKind_binaryWord (dyck1Circuit dyckEdgeWord) matchedDyckEdge.1]
  simp only [matchedDyckEdge, compileAuxPDA, balancedCircuitFin,
    LayeredSemiUnboundedCircuit.reindex, Equiv.symm_apply_apply, balancedCircuit,
    BalancedGate.kind, GateKind.map]

-- An empty register produces a rejecting leaf.
example : dyckInspection ([], ()) = .leaf false := by
  change (dyck1Circuit dyckEdgeWord).replayGateKind [] = .leaf false
  have hbad : decodeFinWord (N := dyckGateCount) [] = none := by decide +kernel
  rw [replayGateKind, hbad]
  rfl

private abbrev dyckWeightQueryTapes (k : ℕ) :
    Fin (k + 1 + 1) ↪ Fin (k + 1 + 4) := Fin.castAddEmb 3

private abbrev dyckWeightRegisterTapes (k : ℕ) :
    Fin 4 ↪ Fin (k + 1 + 4) := Fin.natAddEmb (k + 1)

private def dyckWeightCopyTapes (k : ℕ) : Fin 3 ↪ Fin (k + 1 + 4) := by
  let e := dyckWeightRegisterTapes k
  let layout := dyckWeightQueryTapes k
  let slots : Fin 3 → Fin (k + 1 + 4) := ![e 3, layout (Fin.last k).castSucc, e 2]
  refine ⟨slots, ?_⟩
  have hval (i : Fin 3) : (slots i).val = ![k + 4, k, k + 3] i := by fin_cases i <;> rfl
  intro i j h
  have he := congrArg Fin.val h
  rw [hval, hval] at he
  fin_cases i <;> fin_cases j <;> first | rfl | simp at he

private abbrev dyckWeightGate : DyckEdgeGate := matchedDyckEdge.2

private abbrev dyckWeightGateWord :=
  finWord dyckWeightGate

private def workHeadRadius {m : ℕ} {Q : Type} {input : List Bool}
    (cfg : Turing.Cfg m Bool Q input) : ℕ :=
  Finset.univ.sup fun i => (cfg.workTapePos i).natAbs

private theorem abs_workTapePos_le_workHeadRadius {m : ℕ} {Q : Type} {input : List Bool}
    (cfg : Turing.Cfg m Bool Q input) (i : Fin m) :
    |cfg.workTapePos i| ≤ (workHeadRadius cfg : ℤ) := by
  rw [← Int.natCast_natAbs, Int.ofNat_le]
  exact Finset.le_sup (f := fun j => (cfg.workTapePos j).natAbs) (Finset.mem_univ i)

-- The compiled query replaces a live nonzero accumulator, preserves the seed, and leaves the
-- pending gate in place. The weight comes from a compiled AND gate.
open CountingAuxPDA ComputableInSpace in
example (seed : Fin (codeLength dyckGateCount 0) → Bool) :
    ∃ (k : ℕ) (Q : Type) (tm : MultiTapeTM (k + 1) Bool Q),
      let layout := dyckWeightQueryTapes k
      let e := dyckWeightRegisterTapes k
      let copy := dyckWeightCopyTapes k
      let old := encReplayWeightState ⟨List.ofFn seed, 9⟩
      let next := encReplayWeightState
        ⟨List.ofFn seed, 9 + (dyck1Circuit dyckEdgeWord).generatedGateWeight seed dyckWeightGate⟩
      let machine := advanceNativeReplayWeight tm layout e copy
      let o : Fin 4 → ℤ := ![1, 0, 0, 0]
      let raw := FreezeInput.atPos (input := dyckEdgeWord) 0
        (tapesCfg [] ![[], dyckWeightGateWord, [], old] o o [])
      let pending := pendingGateBits [matchedDyckEdge.1]
      let entry := ⟨(embed e raw (fun _ _ => none) (fun _ => 0)).withState (some machine.q₀),
        pending⟩
      (∃! trace, ∃ out, machine.runBranch entry trace = some out ∧ out.Halted ∧
        out.stack = pending ∧ out.tapes.inputPos = 0 ∧
        out.tapes.workTapes (copy 0) = tapeOfList next ∧ out.tapes.workTapePos (copy 0) = 0 ∧
        out.tapes.workTapes (e 1) = tapeOfList dyckWeightGateWord ∧
        out.tapes.workTapePos (e 1) = 0) ∧
      ∃ radius : ℕ, ∀ indices out, machine.runBranch entry indices = some out → ∀ i,
        |out.tapes.workTapePos i| ≤ (radius : ℤ) := by
  let request : (List Bool × ReplayWeightState) × Unit :=
    ((dyckWeightGateWord, ⟨List.ofFn seed, 9⟩), ())
  let budget (p : (List Bool × ReplayWeightState) × Unit) :=
    (encReplayWeightQuery p.1).length + Nat.log2 (encDyckEdgeInput p.2).length
  let f (p : (List Bool × ReplayWeightState) × Unit) :=
    (dyck1Circuit (encDyckEdgeInput p.2)).replayWeightAdvance p.1
  have hf : ComputableInSpace f (encPair encReplayWeightQuery encDyckEdgeInput)
      encReplayWeightState budget :=
    compileAuxPDA_replayWeightAdvance_inSpace dyck1AuxPDA unitEquivFin1 unitEquivFin1
      (.refl _) (budget_const 0) (.of_le fun _ => Nat.zero_le _) (budget_const 3)
  obtain ⟨k, Q, _, tm, _, _, W, hquery⟩ :=
    exists_prefixQuery_of_inSpace (· = request) (budget request) hf (.refl _)
      (fun p hp => hp ▸ Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  let layout := dyckWeightQueryTapes k
  let e := dyckWeightRegisterTapes k
  let copy := dyckWeightCopyTapes k
  let rawGate := dyckWeightGateWord
  let old := encReplayWeightState request.1.2
  let next := encReplayWeightState (f request)
  let ready := packedPrefixQueryReady (input := dyckEdgeWord) e rawGate old
    (fun _ _ => none) (fun _ => 0)
  let pending := pendingGateBits [matchedDyckEdge.1]
  obtain ⟨_, _, h⟩ := hquery request rfl
  obtain ⟨hspace, htrace⟩ := h layout ready.workTapes ready.workTapePos
  obtain ⟨hqueryClock, ⟨_, ⟨_, hrun⟩, _⟩⟩ := htrace pending
  have hsep (i : Fin (k + 1)) : layout i.castSucc ∉ Set.range e := by
    rintro ⟨j, hj⟩
    have he := congrArg Fin.val hj
    change k + 1 + j.val = i.val at he
    omega
  obtain ⟨_, ⟨trace, ⟨out, hr, hh, hs, hp, _, hw, hhead, hgate, hgHead⟩, _⟩, hwork⟩ :=
    advanceNativeReplayWeight_runBranch (input := dyckEdgeWord) tm layout e copy
      rfl hsep rfl rfl rfl rawGate old next
      (fun _ _ => none) (fun _ => 0) (fun _ => rfl) (fun _ => rfl) pending hrun
  have hnext : f request =
      ⟨List.ofFn seed, 9 + (dyck1Circuit dyckEdgeWord).generatedGateWeight seed dyckWeightGate⟩ :=
    replayWeightAdvance_binaryWord _ dyckWeightGate seed 9
  refine ⟨k, Q, tm, ⟨trace, ⟨out, ?_, hh, hs, hp, ?_, ?_, hgate, hgHead⟩, ?_⟩, ?_⟩
  · simpa only [advanceNativeReplayWeight, Sequential.left, seq_q₀, Cfg.withState, Cfg.mapState,
      Option.elim_some] using hr
  · rw [hw, Function.update_self]
    exact congrArg (fun state => tapeOfList (encReplayWeightState state)) hnext
  · rw [hhead, Function.update_self]
  · rintro other ⟨target, ht, hterminal, _⟩
    let machine := advanceNativeReplayWeight tm layout e copy
    have hd (c : AuxPDA.Cfg (k + 1 + 4) Bool Bool _ dyckEdgeWord) :
        (machine.actions c).length ≤ 1 :=
      seq_actions_length_le_one _ _ (packedPrefixQuery_actions_length_le_one tm layout e)
        (ofDeterministic_actions_length_le_one (commitReplayWeight copy)) c
    apply runBranch_unique_of_actions_length_le_one machine hd ht _ hterminal hh
    simpa only [machine, advanceNativeReplayWeight, Sequential.left, seq_q₀, Cfg.withState,
      Cfg.mapState, Option.elim_some] using hr
  · let o : Fin 4 → ℤ := ![1, 0, 0, 0]
    let raw := embed e (FreezeInput.atPos (input := dyckEdgeWord) 0
      (tapesCfg [] ![[], rawGate, [], old] o o [])) (fun _ _ => none) (fun _ => 0)
    let pre := frame (encPair encBits encBits (rawGate, old))
    let space := W * (Nat.log2 dyckEdgeWord.length + 1) + (k + 1 + 4 - (k + 1 + 1))
    have hpacked := packedPrefixQueryReady_abs_workTapePos_le (input := dyckEdgeWord)
      e rawGate old (fun _ _ => none) (fun _ => 0) (r := 0) (fun _ => by simp)
    have hstart := prefixQuery_initial_abs_workTapePos_le (input := dyckEdgeWord)
      tm pre (frame_ne_nil _) layout ready.workTapes ready.workTapePos hpacked
    have hb := hwork (r := workHeadRadius raw) (q := max 1 (max 0 (frame rawGate).length) + space)
      (abs_workTapePos_le_workHeadRadius raw)
      (fun choices out hr i => prefixQuery_abs_workTapePos_le_of_space tm layout
        hqueryClock hspace hr i (hstart i))
    exact ⟨_, fun choices out hr => hb choices out (by
      simpa only [advanceNativeReplayWeight, Sequential.left, seq_q₀, Cfg.withState, Cfg.mapState,
        Option.elim_some] using hr)⟩

private def dyckInspectionScratch (word : List Bool) : Cfg 3 Bool Unit dyckEdgeWord :=
  (wordsCfgAt dyckEdgeWord 0 (some ()) ![[], word, []] []).shift ![1, 0, 0]

private abbrev dyckInspectionQueryTapes (k : ℕ) :
    Fin (k + 1 + 1) ↪ Fin (k + 1 + 3 + 6) := Fin.castAddEmb 8

private abbrev dyckInspectionFrameTapes (k : ℕ) : Fin 3 ↪ Fin (k + 1 + 3 + 6) :=
  (Fin.natAddEmb (k + 1)).trans (Fin.castAddEmb 6)

private def dyckInspectionDecoderTapes (k : ℕ) : Fin 7 ↪ Fin (k + 1 + 3 + 6) := by
  let spare : Fin 6 ↪ Fin (k + 1 + 3 + 6) := Fin.natAddEmb (k + 1 + 3)
  have h : dyckInspectionQueryTapes k (Fin.last k).castSucc ∉ Set.range spare := by
    rintro ⟨j, hj⟩
    have he := congrArg Fin.val hj
    change k + 1 + 3 + j.val = k at he
    omega
  exact ((Equiv.swap (5 : Fin 7) 6).toEmbedding).trans (Fin.Embedding.snoc spare h)

private theorem dyckInspectionDecoderTapes_spare (k : ℕ) (i : Fin 7) (hi : i ≠ 5) :
    k + 1 + 3 ≤ (dyckInspectionDecoderTapes k i).val := by
  let swap := Equiv.swap (5 : Fin 7) 6
  have hs : swap i ≠ Fin.last 6 := by
    intro h
    apply hi
    apply swap.injective
    simpa [swap] using h
  simp only [dyckInspectionDecoderTapes, Function.Embedding.trans_apply, Equiv.toEmbedding_apply]
  generalize he : swap i = j
  cases j using Fin.lastCases with
  | last => exact (hs he).elim
  | cast j =>
    rw [Fin.Embedding.snoc_castSucc]
    change k + 1 + 3 ≤ k + 1 + 3 + j.val
    omega

private def dyckInspectionVisitTapes (k : ℕ) : GateVisitTapes (k + 1 + 3 + 6) where
  frame := dyckInspectionFrameTapes k 1
  left := dyckInspectionDecoderTapes k 3
  right := dyckInspectionDecoderTapes k 4
  guess := dyckInspectionFrameTapes k 2
  status := dyckInspectionDecoderTapes k 6
  tagBits := fun i => dyckInspectionDecoderTapes k ((i.castAdd 2).castAdd 2)

open CountingAuxPDA ComputableInSpace in
-- The compiled inspection reads the popped Dyck gate and sets the dispatcher's OR tag.
example :
    ∃ (k : ℕ) (Q : Type) (tm : MultiTapeTM (k + 1) Bool Q),
      let layout := dyckInspectionQueryTapes k
      let e := dyckInspectionFrameTapes k
      let inspect := inspectGateAnswer tm layout e (dyckInspectionDecoderTapes k)
      let machine := (popGateRegister (e 1)).seq inspect
      let marks := List.replicate dyckGateCount.size false
      let initial := embed e (dyckInspectionScratch marks) (fun _ _ => none) (fun _ => 0)
      let entry := Sequential.left inspect (Sequential.left (rewindAuxWorkWord (e 1))
        ⟨initial, pendingGateBits [matchedDyckEdge.1, matchedDyckEdge.2]⟩)
      (∃ trace out, machine.runBranch entry trace = some out ∧ out.Halted ∧
        out.stack = pendingGateBits [matchedDyckEdge.2] ∧
        out.tapes.inputPos = 0 ∧
        gateVisitKind (dyckInspectionVisitTapes k) out.tapes.inputSymbol
          out.tapes.workTapeSymbols out.topSym = .or) ∧
      ∃ radius : ℕ, ∀ indices out, machine.runBranch entry indices = some out → ∀ i,
        |out.tapes.workTapePos i| ≤ (radius : ℤ) := by
  let p : List Bool × Unit := (dyckParentWord, ())
  obtain ⟨k, Q, _, tm, _, _, W, hquery⟩ :=
    exists_prefixQuery_of_inSpace (· = p) (dyckInspectionBudget p)
      dyckInspection_inSpace (.refl _) (fun q hq => hq ▸
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  let layout := dyckInspectionQueryTapes k
  let e := dyckInspectionFrameTapes k
  let d := dyckInspectionDecoderTapes k
  let ready := embed e ((wordsCfgAt dyckEdgeWord 0 (some ())
    ![frame dyckParentWord, dyckParentWord, []] []).shift ![1, 0, 0])
    (fun _ _ => none) (fun _ => 0)
  let pending := pendingGateBits [matchedDyckEdge.2]
  obtain ⟨_, _, h⟩ := hquery p rfl
  obtain ⟨hspace, htrace⟩ := h layout ready.workTapes ready.workTapePos
  obtain ⟨hqueryClock, ⟨_, ⟨_, hrun⟩, _⟩⟩ := htrace pending
  rw [show dyckInspection p = .or from dyckInspection_or] at hrun
  let finish := wordsCfg (frame dyckParentWord ++ dyckEdgeWord) (none : Option Q)
    (Function.update (fun _ => []) (Fin.last k)
      (encGateKind encBits (GateKind.or : GateKind (List Bool)))) []
  let done := embed layout (InputPrefix.config (frame dyckParentWord) finish)
    ready.workTapes ready.workTapePos
  have hsep (i : Fin (k + 1)) : layout i.castSucc ∉ Set.range e := by
    rintro ⟨j, hj⟩
    have he := congrArg Fin.val hj
    change k + 1 + j.val = i.val at he
    omega
  have hsource : d 5 = layout (Fin.last k).castSucc := by
    simp only [d, dyckInspectionDecoderTapes, Function.Embedding.trans_apply,
      Equiv.toEmbedding_apply, Equiv.swap_apply_left,
      show (6 : Fin 7) = Fin.last 6 from rfl, Fin.Embedding.snoc_last]
    rfl
  have hspare (i : Fin 7) (hi : i ≠ 5) : d i ∉ Set.range layout ∧ d i ∉ Set.range e := by
    have hv : k + 1 + 3 ≤ (d i).val := dyckInspectionDecoderTapes_spare k i hi
    constructor
    · rintro ⟨j, hj⟩
      have he := congrArg Fin.val hj
      change j.val = (d i).val at he
      have := j.isLt
      omega
    · rintro ⟨j, hj⟩
      have he := congrArg Fin.val hj
      change k + 1 + j.val = (d i).val at he
      have := j.isLt
      omega
  have hblank (i : Fin 7) (hi : i ≠ 5) : done.workTapes (d i) = fun _ => none := by
    exact (embed_workTapes_of_notMem_range _ _ _ _ (hspare i hi).1).trans
      (embed_workTapes_of_notMem_range _ _ _ _ (hspare i hi).2)
  have hheads (i : Fin 7) : done.workTapePos (d i) = 0 := by
    by_cases hi : i = 5
    · subst i
      rw [hsource, embed_workTapePos_embed, InputPrefix.config_workTapePos]
      rfl
    · exact (embed_workTapePos_of_notMem_range _ _ _ _ (hspare i hi).1).trans
        (embed_workTapePos_of_notMem_range _ _ _ _ (hspare i hi).2)
  obtain ⟨_, ⟨inspectTrace, ⟨decoded, hinspect, hh, hs, hpos, hkind, _⟩, _⟩, hwork⟩ :=
    inspectGateAnswer_runBranch (input := dyckEdgeWord) tm layout e d (dyckInspectionVisitTapes k)
      rfl hsep hsource (fun _ => rfl) rfl rfl dyckParentWord .or
      (fun _ _ => none) (fun _ => 0) pending (fun _ => rfl) (fun _ => rfl)
      hrun hblank hheads
  let marks := List.replicate dyckGateCount.size false
  let initial := embed e (dyckInspectionScratch marks) (fun _ _ => none) (fun _ => 0)
  let cfg : AuxPDA.Cfg (k + 1 + 3 + 6) Bool Bool Unit dyckEdgeWord :=
    ⟨initial, pendingGateBits [matchedDyckEdge.1, matchedDyckEdge.2]⟩
  have hmarks : cfg.tapes.workTapes (e 1) = tapeOfList marks := by
    exact (embed_workTapes_embed e (dyckInspectionScratch marks) _ _ 1).trans (by
      simp [dyckInspectionScratch, Cfg.shift, wordsCfgAt])
  have hhead : cfg.tapes.workTapePos (e 1) = 0 := by
    rw [show cfg.tapes = initial from rfl, embed_workTapePos_embed]
    rfl
  obtain ⟨hpopClock, popTrace, hpop, _⟩ := popGateRegister_runBranch (e 1) cfg
    matchedDyckEdge.1 [matchedDyckEdge.2] marks (List.length_replicate ..) rfl rfl hmarks hhead
  let loaded := embed e (dyckInspectionScratch dyckParentWord) (fun _ _ => none) (fun _ => 0)
  have htapes : Function.update initial.workTapes (e 1) (tapeOfList dyckParentWord) =
      loaded.workTapes := by
    funext i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi
      rw [Function.update_apply, embed_workTapes_embed, embed_workTapes_embed]
      fin_cases j <;> simp [e.injective.eq_iff, dyckInspectionScratch, Cfg.shift, wordsCfgAt]
    · rw [Function.update_of_ne (fun he => hi ⟨1, he.symm⟩),
        embed_workTapes_of_notMem_range _ _ _ _ hi, embed_workTapes_of_notMem_range _ _ _ _ hi]
  have hsame : { initial.withState (State' := Unit ⊕ RewindWorkState) none with
      workTapes := Function.update initial.workTapes (e 1) (tapeOfList dyckParentWord) } =
      loaded.withState none := by
    refine Cfg.ext rfl rfl htapes ?_ rfl
    rfl
  change (popGateRegister (e 1)).runBranch (Sequential.left (rewindAuxWorkWord (e 1)) cfg)
    popTrace = some ⟨_, pending⟩ at hpop
  rw [hsame] at hpop
  let inspect := inspectGateAnswer tm layout e d
  have hcall : inspect.runBranch
      (Sequential.start inspect
        ⟨loaded.withState (State' := Unit ⊕ RewindWorkState) none, pending⟩) inspectTrace =
        some decoded := hinspect
  refine ⟨k, Q, tm, ⟨popTrace ++ inspectTrace, Sequential.right decoded,
    Sequential.runBranch_append _ _ hpop rfl hcall, Option.map_eq_none_iff.mpr hh, hs, hpos, hkind⟩,
    ?_⟩
  let pre := frame dyckParentWord
  let queryStart : AuxPDA.Cfg (k + 1 + 3 + 6) Bool Bool _ dyckEdgeWord :=
    ⟨embed layout (InputPrefix.config pre (tm.initCfg (pre ++ dyckEdgeWord)))
      ready.workTapes ready.workTapePos, pending⟩
  let space := W * (Nat.log2 dyckEdgeWord.length + 1) + (k + 1 + 3 + 6 - (k + 1 + 1))
  have hInspect := hwork
    (r := workHeadRadius loaded) (q := workHeadRadius queryStart.tapes + space)
    (abs_workTapePos_le_workHeadRadius loaded)
    (fun choices out hr i => prefixQuery_abs_workTapePos_le_of_space tm layout
      hqueryClock hspace hr i (abs_workTapePos_le_workHeadRadius queryStart.tapes i))
  exact ⟨_, fun _ _ hr =>
    Sequential.abs_workTapePos_le_of_deterministic_first (popGateRegister (e 1)) inspect
      (popGateRegister_actions_length_le_one (e 1)) hpop rfl (hpopClock.length_le hpop)
      (abs_workTapePos_le_workHeadRadius initial) hInspect hr⟩

private abbrev encDyckReplayRegisters := encPair encBits encBits

private abbrev DyckReplayQuery := (List Bool × List Bool) × Unit

private abbrev dyckReplayBudget (p : DyckReplayQuery) :=
  (encDyckReplayRegisters p.1).length + Nat.log2 (encDyckEdgeInput p.2).length

private noncomputable def dyckReplayAnswer (p : DyckReplayQuery) : Option (List Bool) :=
  let C := dyck1Circuit (encDyckEdgeInput p.2)
  @replayOrWords _ C (fun g c => Classical.propDecidable (C.orChild g c)) p.1

open ComputableInSpace in
private theorem dyckReplayAnswer_inSpace : ComputableInSpace dyckReplayAnswer
    (encPair encDyckReplayRegisters encDyckEdgeInput) (encOption encBits) dyckReplayBudget := by
  have hcontext : CoversContext encDyckReplayRegisters encDyckEdgeInput dyckReplayBudget := .refl _
  exact compileAuxPDA_replayOrWords_inSpace dyck1AuxPDA unitEquivFin1 unitEquivFin1 hcontext
    (budget_const 0) (.of_le fun _ => Nat.zero_le _) (budget_const 3)

private abbrev dyckChild (accept : Bool) : Option DyckEdgeGate :=
  if accept then some matchedDyckEdge.2 else none

private abbrev invalidDyckChildWord :=
  Cslib.BitString.binaryWord dyckGateCount.size dyckGateCount

private def dyckReplayRequest (accept : Bool) : DyckReplayQuery :=
  ⟨⟨dyckParentWord,
    ((dyckChild accept).map fun g =>
      finWord g).getD invalidDyckChildWord⟩, ()⟩

private theorem dyckReplayChild_eq (accept : Bool) :
    @replayOrChild dyckGateCount (dyck1Circuit dyckEdgeWord)
      (fun _ _ => Classical.propDecidable _) matchedDyckEdge.1 (dyckReplayRequest accept).1.2 =
        dyckChild accept := by
  cases accept
  · change @replayOrChild _ (dyck1Circuit dyckEdgeWord) (fun _ _ => Classical.propDecidable _)
      matchedDyckEdge.1 invalidDyckChildWord = none
    have hbad : decodeFinWord (N := dyckGateCount) invalidDyckChildWord = none := by decide +kernel
    rw [replayOrChild, hbad]
    rfl
  · let word := finWord matchedDyckEdge.2
    change @replayOrChild _ (dyck1Circuit dyckEdgeWord) (fun _ _ => Classical.propDecidable _)
      matchedDyckEdge.1 word = some matchedDyckEdge.2
    have hgood := (decodeFinWord_eq_some_iff word matchedDyckEdge.2).mpr rfl
    exact (@replayOrChild_eq_some_iff dyckGateCount (dyck1Circuit dyckEdgeWord)
      (fun _ _ => Classical.propDecidable _) matchedDyckEdge.1 matchedDyckEdge.2 word).mpr
        ⟨hgood, matchedDyckEdge_isEdge⟩

-- A valid child frame cannot make a malformed parent pass the compiled OR query.
example : dyckReplayAnswer (([], finWord matchedDyckEdge.2), ()) = none := by
  have hbad : decodeFinWord (N := dyckGateCount) [] = none := by decide +kernel
  change (decodeFinWord (N := dyckGateCount) []).bind (fun parent =>
    @replayOrFrame _ (dyck1Circuit dyckEdgeWord) (fun _ _ => Classical.propDecidable _) parent
      (finWord matchedDyckEdge.2)) = none
  simp only [hbad, Option.bind]

private abbrev dyckPairTapes (k : ℕ) : Fin 4 ↪ Fin (k + 1 + 4) := Fin.natAddEmb (k + 1)

private abbrev dyckQueryTapes (k : ℕ) : Fin (k + 1 + 1) ↪ Fin (k + 1 + 4) :=
  Fin.castAddEmb 3

private def dyckReplayTapes (k : ℕ) : GateVisitTapes (k + 1 + 4) where
  frame := dyckPairTapes k 1
  left := dyckQueryTapes k (Fin.last k).castSucc
  right := dyckPairTapes k 2
  guess := dyckPairTapes k 3
  status := dyckPairTapes k 2
  tagBits := fun _ => dyckPairTapes k 2

private abbrev dyckReplayMarks := List.replicate dyckGateCount.size true

open CountingAuxPDA ComputableInSpace MultiTapeCTM.GuessMachine in
-- The marked start has one successful trace per Dyck OR child and an all-branches clock.
-- A valid guess pushes its child, and a fixed-width out-of-range guess rejects.
-- Either exit leaves the packed guess at the position used by the scratch reset.
-- Every prefix stays within a bound derived from the compiled query's visited cells.
example :
    ∃ (k : ℕ) (Q : Type) (tm : MultiTapeTM (k + 1) Bool Q),
      let check := packedOrCheck tm (dyckQueryTapes k) (dyckPairTapes k)
      let tapes := dyckReplayTapes k
      let continuation := check.seq (transferOrAnswer tapes)
      let machine := gateVisitCase tapes check .or
      let pending := [matchedDyckEdge.1]
      let data := FreezeInput.atPos (input := dyckEdgeWord) 0
        (tapesCfg [] ![[], dyckParentWord, [], dyckReplayMarks] ![1, 0, 0, 0] ![1, 0, 0, 0] [])
      let start : AuxPDA.Cfg (k + 1 + 4) Bool Bool Unit dyckEdgeWord :=
        ⟨(embed (dyckPairTapes k) data (fun _ _ => none) (fun _ => 0)).withState (some ()),
          pendingGateBits pending⟩
      let entry := Sequential.left continuation start
      (∃ fuel, machine.HaltsWithin fuel entry ∧
        ((machine.branches fuel entry).filter fun indices =>
          (machine.runBranch entry indices).any
            (fun out => out.tapes.workTapeSymbols tapes.status == some true)).card =
          Nat.card {child : DyckEdgeGate // (dyck1Circuit dyckEdgeWord).orChild
            matchedDyckEdge.1 child}) ∧
        (∃ radius : ℕ, ∀ indices out, machine.runBranch entry indices = some out → ∀ i,
          |out.tapes.workTapePos i| ≤ (radius : ℤ)) ∧
        (∀ accept : Bool,
          let guess := (dyckReplayRequest accept).1.2
          ∃ tail out, machine.runBranch entry (trace guess ++ tail) = some out ∧ out.Halted ∧
            out.stack = pendingGateBits ((dyckChild accept).toList ++ pending) ∧
            out.tapes.workTapeSymbols tapes.status = some accept ∧
            out.tapes.workTapePos tapes.left =
              (if accept then (dyckGateCount.size + 1 : ℕ) else 0) ∧
            out.tapes.workTapePos tapes.guess = -(frame dyckParentWord).length ∧
            out.tapes.inputPos = 0 ∧ out.tapes.output = [] ∧
            ∀ js target, machine.runBranch entry (trace guess ++ js) = some target →
              target.Halted → js = tail) ∧
        ∀ indices out, machine.runBranch entry indices = some out → out.Halted →
          out.tapes.workTapeSymbols tapes.status = some true →
          ∃ child, (dyck1Circuit dyckEdgeWord).orChild matchedDyckEdge.1 child ∧
            out.stack = pendingGateBits (child :: pending) := by
  let bound := dyckReplayBudget ((dyckParentWord, dyckReplayMarks), ())
  let live (p : DyckReplayQuery) := p.1.1 = dyckParentWord ∧ p.1.2.length = dyckGateCount.size
  have hregLen (word : List Bool) (hlen : word.length = dyckGateCount.size) :
      (encDyckReplayRegisters (dyckParentWord, word)).length =
        (encDyckReplayRegisters (dyckParentWord, dyckReplayMarks)).length := by
    simp [encDyckReplayRegisters, encPair_apply, hlen]
  obtain ⟨k, Q, _, tm, C, d, W, hquery⟩ :=
    exists_prefixQuery_of_inSpace live bound dyckReplayAnswer_inSpace (.refl _) (by
      rintro ⟨⟨parent, word⟩, ⟨⟩⟩ ⟨rfl, hlen⟩
      have he : dyckReplayBudget ((dyckParentWord, word), ()) = bound := by
        dsimp only [dyckReplayBudget, bound]
        rw [hregLen word hlen]
      rw [he]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  refine ⟨k, Q, tm, ?_⟩
  dsimp only
  let pending := [matchedDyckEdge.1]
  let layout := dyckQueryTapes k
  let e := dyckPairTapes k
  let tapes := dyckReplayTapes k
  let circuit := dyck1Circuit dyckEdgeWord
  let _ : DecidableRel circuit.orChild := fun _ _ => Classical.propDecidable _
  have hsep (i : Fin (k + 1)) : layout i.castSucc ∉ Set.range e := by
    rintro ⟨j, hj⟩
    have he := congrArg Fin.val hj
    change k + 1 + j.val = i.val at he
    omega
  have hd : tapes.left ≠ tapes.status := by
    intro he
    have he' := congrArg Fin.val he
    change k = k + 1 + 2 at he'
    omega
  have hguessOutside : tapes.guess ∉ Set.range layout := by
    rintro ⟨i, hi⟩
    have h := congrArg Fin.val hi
    change i.val = k + 1 + 3 at h
    omega
  have hguessLeft : tapes.guess ≠ tapes.left :=
    fun h => hguessOutside ⟨(Fin.last k).castSucc, h.symm⟩
  obtain ⟨hclock, hvisit, hclass, ⟨equiv, _⟩, hworkspace⟩ := gateVisitCase_or_of_prefixQuery
    (input := dyckEdgeWord) tm layout e tapes rfl hsep rfl rfl hd circuit matchedDyckEdge.1 pending
    dyckReplayMarks (List.length_replicate ..) (fun _ _ => none) (fun _ => 0)
    (fun _ => rfl) (fun _ => rfl)
    (C * (dyckEdgeWord.length + 1) ^ d) (by
      intro guess hlen
      let p : DyckReplayQuery := ((dyckParentWord, guess), ())
      let ready := packedPrefixQueryReady (input := dyckEdgeWord) e dyckParentWord guess
        (fun _ _ => none) (fun _ => 0)
      obtain ⟨_, ht, h⟩ := hquery p ⟨rfl, hlen⟩
      obtain ⟨_, ⟨indices, ⟨hi, hrun⟩, _⟩⟩ :=
        (h layout ready.workTapes ready.workTapePos).2 (pendingGateBits pending)
      have he : dyckReplayAnswer p = circuit.replayOrFrame matchedDyckEdge.1 guess :=
        replayOrWords_binaryWord circuit matchedDyckEdge.1 guess
      rw [he] at hrun
      exact ⟨indices, hi.trans ht, hrun⟩)
  refine ⟨⟨_, hclock, ?_⟩, ?_, ?_, ?_⟩
  · exact (Nat.card_eq_finsetCard _).symm.trans (Nat.card_congr equiv.symm)
  · let r := (frame dyckParentWord).length + 1
    let space := W * (Nat.log2 dyckEdgeWord.length + 1) + (k + 1 + 4 - (k + 1 + 1))
    refine ⟨_, hworkspace (r := 1) (q := r + space) ?_ ?_⟩
    · intro i
      let data := FreezeInput.atPos (input := dyckEdgeWord) 0
        (tapesCfg [] ![[], dyckParentWord, [], dyckReplayMarks] ![1, 0, 0, 0] ![1, 0, 0, 0] [])
      change |(embed e data (fun _ _ => none) (fun _ => 0)).workTapePos i| ≤ (1 : ℤ)
      by_cases hi : i ∈ Set.range e
      · obtain ⟨j, rfl⟩ := hi
        rw [embed_workTapePos_embed]
        fin_cases j <;> decide
      · rw [embed_workTapePos_of_notMem_range _ _ _ _ hi]
        decide
    · intro guess hlen indices out hr i
      let p : DyckReplayQuery := ((dyckParentWord, guess), ())
      let ready := packedPrefixQueryReady (input := dyckEdgeWord) e dyckParentWord guess
        (fun _ _ => none) (fun _ => 0)
      let pre := frame (encPair encBits encBits (dyckParentWord, guess))
      let source := InputPrefix.config pre (tm.initCfg (pre ++ dyckEdgeWord))
      let cfg : AuxPDA.Cfg (k + 1 + 4) Bool Bool _ dyckEdgeWord :=
        ⟨embed layout source ready.workTapes ready.workTapePos, pendingGateBits pending⟩
      have hr' : (prefixQuery tm layout).runBranch cfg indices = some out := hr
      obtain ⟨_, ht, h⟩ := hquery p ⟨rfl, hlen⟩
      obtain ⟨hs, htrace⟩ := h layout ready.workTapes ready.workTapePos
      obtain ⟨hc, _⟩ := htrace (pendingGateBits pending)
      have hentry : |cfg.tapes.workTapePos i| ≤ (r : ℤ) := by
        change |(embed layout source ready.workTapes ready.workTapePos).workTapePos i| ≤ _
        by_cases hi : i ∈ Set.range layout
        · obtain ⟨j, rfl⟩ := hi
          rw [embed_workTapePos_embed]
          have hsource : source.workTapePos = Fin.lastCases 1 (fun _ => 0) := by
            dsimp only [source]
            rw [initCfg_eq_wordsCfg, InputPrefix.config_wordsCfg _ (frame_ne_nil _)]
          rw [hsource]
          cases j using Fin.lastCases <;> simp [r] <;> omega
        · have hge : k + 1 ≤ i.val := by
            by_contra! h
            exact hi ⟨⟨i.val, by omega⟩, Fin.ext rfl⟩
          obtain ⟨j, he⟩ : ∃ j : Fin 4, e j = i := by
            refine ⟨⟨i.val - (k + 1), by omega⟩, Fin.ext ?_⟩
            change k + 1 + (i.val - (k + 1)) = i.val
            omega
          rw [embed_workTapePos_of_notMem_range _ _ _ _ hi, ← he]
          obtain ⟨_, hguess, _, hscratch, _, hparent⟩ :=
            packedPrefixQueryReady_registers (input := dyckEdgeWord) e dyckParentWord guess
              (fun _ _ => none) (fun _ => 0)
          have hzero : j ≠ 0 := by
            intro h
            rw [h] at he
            exact hi ⟨Fin.last (k + 1), he⟩
          fin_cases j
          · exact (hzero rfl).elim
          · change |ready.workTapePos (e 1)| ≤ _
            rw [show ready.workTapePos (e 1) = 0 from hparent]
            simp
          · change |ready.workTapePos (e 2)| ≤ _
            rw [show ready.workTapePos (e 2) = 0 from hscratch]
            simp
          · change |ready.workTapePos (e 3)| ≤ (r : ℤ)
            have heq : ready.workTapePos (e 3) = -((frame dyckParentWord).length : ℤ) := hguess
            rw [heq, abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]
            exact Int.ofNat_le.mpr (Nat.le_succ _)
      exact prefixQuery_abs_workTapePos_le_of_space tm layout hc hs hr' i hentry
  · intro accept
    let word := (dyckReplayRequest accept).1.2
    have hlen : word.length = dyckGateCount.size := by
      cases accept
      · exact Cslib.BitString.length_binaryWord (Nat.lt_size_self dyckGateCount)
      · exact Cslib.BitString.length_binaryWord
          (matchedDyckEdge.2.isLt.trans (Nat.lt_size_self dyckGateCount))
    have hs := hvisit word hlen
    have he : circuit.replayOrChild matchedDyckEdge.1 word = dyckChild accept :=
      dyckReplayChild_eq accept
    dsimp only at hs
    rw [he] at hs
    obtain ⟨tail, out, hr, hh, hstack, hf, hu⟩ := hs
    have hf' : (dyckChild accept).isSome = accept := by cases accept <;> rfl
    have hfaccept := hf.trans (congrArg some hf')
    obtain ⟨guess, _, _, _, _, hguessFlag, hheads, hin, hout, _⟩ := hclass _ _ hr hh
    have haccept : (circuit.replayOrChild matchedDyckEdge.1 guess).isSome = accept :=
      Option.some.inj (hguessFlag.symm.trans hfaccept)
    let ready := packedPrefixQueryReady (input := dyckEdgeWord) e dyckParentWord guess
      (fun _ _ => none) (fun _ => 0)
    let pre := frame (encPair encBits encBits (dyckParentWord, guess))
    let reply := embed layout (InputPrefix.config pre (wordsCfg (pre ++ dyckEdgeWord)
      (none : Option Q) (Function.update (fun _ => []) (Fin.last k)
        (encOption encBits (circuit.replayOrFrame matchedDyckEdge.1 guess))) []))
      ready.workTapes ready.workTapePos
    have hp : reply.workTapePos tapes.left = 0 := by
      change reply.workTapePos (layout (Fin.last k).castSucc) = _
      rw [show reply = embed layout _ ready.workTapes ready.workTapePos from rfl,
        embed_workTapePos_embed, InputPrefix.config_workTapePos]
      rfl
    have hg : reply.workTapePos tapes.guess = -(frame dyckParentWord).length := by
      rw [show reply = embed layout _ ready.workTapes ready.workTapePos from rfl,
        embed_workTapePos_of_notMem_range _ _ _ _ hguessOutside]
      exact (packedPrefixQueryReady_registers (input := dyckEdgeWord) e dyckParentWord guess
        (fun _ _ => none) (fun _ => 0)).2.1
    have hheads' : out.tapes.workTapePos =
        (if (circuit.replayOrChild matchedDyckEdge.1 guess).isSome then
          Function.update reply.workTapePos tapes.left (dyckGateCount.size + 1 : ℕ)
          else reply.workTapePos) := hheads
    rw [haccept] at hheads'
    refine ⟨tail, out, hr, hh, hstack, hfaccept, ?_, ?_, hin, hout, hu⟩
    · change out.tapes.workTapePos tapes.left = _
      rw [hheads']
      cases accept <;> simp [hp]
    · change out.tapes.workTapePos tapes.guess = _
      rw [hheads']
      cases accept <;> simp [hguessLeft, hg]
  · intro indices out hr hh htrue
    obtain ⟨guess, _, _, _, hs, hf, _, _, _, _⟩ := hclass indices out hr hh
    cases hc : circuit.replayOrChild matchedDyckEdge.1 guess with
    | none =>
      change out.tapes.workTapeSymbols tapes.status = some true at htrue
      simp [hc, htrue] at hf
    | some child =>
      refine ⟨child, ((replayOrChild_eq_some_iff _ _ _ _).mp hc).2, ?_⟩
      simpa only [hc, Option.toList_some, List.singleton_append] using hs

/-- Both endpoints are erased even when the cells between them are blank. -/
private def sparseResetTape (z : ℤ) : Option Bool :=
  if z = -2 then some false else if z = 2 then some true else none

example :
    (resetMarkedWorkWindow true).runFrom
      (⟨some (resetMarkedWorkWindow true).q₀, 0, ![sparseResetTape, tapeOfList [true, true]],
        ![0, 0], []⟩ : Turing.Cfg 2 Bool WorkWindowResetState []) 13 =
        ⟨none, 0, ![tapeOfList [true], tapeOfList [true, true]], ![0, 0], []⟩ := by
  apply runFrom_resetMarkedWorkWindow
  intro z hz
  have hne₁ : z ≠ -2 := fun h => by subst z; norm_num at hz
  have hne₂ : z ≠ 2 := fun h => by subst z; norm_num at hz
  simp [sparseResetTape, hne₁, hne₂]

example :
    (resetMarkedWorkWindow true).runFrom
      (⟨some (resetMarkedWorkWindow true).q₀, 0, ![tapeOfList [false], tapeOfList []],
        ![0, 0], []⟩ : Turing.Cfg 2 Bool WorkWindowResetState []) 5 =
        ⟨none, 0, ![tapeOfList [true], tapeOfList []], ![0, 0], []⟩ := by
  apply runFrom_resetMarkedWorkWindow
  intro z hz
  apply (tapeOfList_eq_none_iff _ _).mpr
  simp only [List.length_singleton]
  by_cases h : z < 0
  · exact Or.inl h
  · right
    have hpos : 0 < z := lt_of_le_of_ne (le_of_not_gt h) (by
      intro he
      subst z
      norm_num at hz)
    omega

end CslibFrontierTests.AuxPDACircuitCompiler
