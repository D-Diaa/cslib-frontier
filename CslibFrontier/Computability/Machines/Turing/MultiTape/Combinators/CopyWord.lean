/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: vendored crei:crei/tidy-universal @7f7c0696 (unsubmitted)

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelZeroSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelOnWords
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Defs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.WordMoves
import Mathlib.Tactic.FinCases

/-!
# Moving words between tapes

Three machines, built from the tidy identity `Turing.MultiTapeTM.tidyCopy`, that move a word
between the input, the work tapes and the output, leaving everything else as it is:

* `Turing.MultiTapeTM.loadWord Symbol i` writes the input to the blank work tape `i`;
* `Turing.MultiTapeTM.copyWord e mark` copies the word on tape `e 1` to the blank tape `e 0`;
* `Turing.MultiTapeTM.emitWord e mark` outputs the word on tape `e 0`.

The last two use a further blank tape to flag the left end of the word with `mark`.

`replaceWorkWord e mark` clears the destination before copying to it, while the physical input
head stays in place.

## Main results

* `Turing.MultiTapeTM.transformsTapes_loadWord`, `Turing.MultiTapeTM.transformsTapes_copyWord`,
  `Turing.MultiTapeTM.transformsTapes_emitWord`: their specifications.
-/

namespace Turing.MultiTapeTM

variable {k : ℕ} {Symbol : Type*}

/-- Writes the input to the work tape `i`. -/
public noncomputable def loadWord (Symbol : Type*) (i : Fin k) :
    MultiTapeTM k Symbol ((Unit ⊕ RewindState) ⊕ RewindWorkState) :=
  ((tidyCopy Symbol).outputToWord).extendTapes (tapeEmb i)

/-- Copies the word on tape `e 1` to tape `e 0`, using tape `e 2` to flag the left end of the word
with `mark`. -/
public noncomputable def copyWord (e : Fin (0 + 1 + 2) ↪ Fin k) (mark : Symbol) :
    MultiTapeTM k Symbol
      (MarkWorkState ⊕ ((Unit ⊕ RewindState) ⊕ RewindWorkState) ⊕ MarkWorkState) :=
  ((tidyCopy Symbol).onWords mark).extendTapes e

/-- Outputs the word on tape `e 0`, using tape `e 1` to flag the left end of the word with
`mark`. -/
public noncomputable def emitWord (e : Fin (0 + 2) ↪ Fin k) (mark : Symbol) :
    MultiTapeTM k Symbol (MarkWorkState ⊕ (Unit ⊕ RewindState) ⊕ MarkWorkState) :=
  ((tidyCopy Symbol).inputFromWord mark).extendTapes e

-- vendored: the space bound is `2 * v.length + k + 2` in crei:crei/tidy-universal; the space bound
-- of `outputToWord` in cslib #1111 is one cell larger
/-- `loadWord Symbol i` writes the input `v` to the blank tape `i` and changes nothing else. -/
public theorem transformsTapes_loadWord (i : Fin k) (v : List Symbol) :
    TransformsTapes (loadWord Symbol i) (fun inp ws => inp = v ∧ ws i = [])
      (fun _ ws ws' e => ws' = Function.update ws i v ∧ e = [])
      (3 * v.length + 6) (2 * v.length + k + 3) :=
  ((computesTidily_tidyCopy v).outputToWord.tapeEmb i).imp
    (fun _ _ ⟨hin, hws⟩ => ⟨hin, funext fun _ => hws⟩)
    (fun _ _ _ _ _ ⟨u, ⟨hu, he⟩, hws'⟩ => ⟨by rw [hws', hu]; simp, he⟩) (by omega)
    (by have := i.pos; omega)

/-- `copyWord e mark` writes the word `v` on tape `e 1` to the blank tape `e 0`, given a blank tape
`e 2`, and changes nothing else. -/
public theorem transformsTapes_copyWord (e : Fin (0 + 1 + 2) ↪ Fin k) (mark : Symbol)
    (v : List Symbol) :
    TransformsTapes (copyWord e mark) (fun _ ws => ws (e 1) = v ∧ ws (e 0) = [] ∧ ws (e 2) = [])
      (fun _ ws ws' em => ws' = Function.update ws (e 0) v ∧ em = [])
      (3 * v.length + 10) (4 * v.length + k + 15) := by
  -- vendored: the space bound of `onWords` in cslib #1111 is 3 cells larger, paid for by `e 2`
  refine (((computesTidily_tidyCopy v).onWords mark).extendTapes e).imp
    (fun _ ws ⟨h1, h0, h2⟩ => ?_)
    (fun _ ws ws' _ ⟨h1, h0, h2⟩ ⟨⟨hv, he⟩, hx⟩ => ⟨?_, he⟩) (by omega)
    (by have := Fintype.card_le_of_embedding e; simp only [Fintype.card_fin] at this; omega)
  · funext j
    fin_cases j <;> simp [h0, h1, h2]
  · funext l
    by_cases hl : l ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hl
      have := congrFun hv j
      fin_cases j <;> simp_all [e.injective.eq_iff]
    · rw [hx l hl, Function.update_of_ne fun h => hl ⟨0, h.symm⟩]

/-- `emitWord e mark` outputs the word `v` on tape `e 0`, given a blank tape `e 1`, and changes no
tape. -/
public theorem transformsTapes_emitWord (e : Fin (0 + 2) ↪ Fin k) (mark : Symbol)
    (v : List Symbol) :
    TransformsTapes (emitWord e mark) (fun _ ws => ws (e 0) = v ∧ ws (e 1) = [])
      (fun _ ws ws' em => ws' = ws ∧ em = v) (2 * v.length + 8) (2 * v.length + k + 10) := by
  -- vendored: `computesTidily_iff` of crei:crei/tidy-universal is `computesTidily_iff_runFrom`
  obtain ⟨hrun, hspace⟩ := computesTidily_iff_runFrom.mp (computesTidily_tidyCopy v)
  have happend (ws : Fin k → List Symbol) (h0 : ws (e 0) = v) (h1 : ws (e 1) = []) :
      (fun j => ws (e j)) = Fin.append (fun _ : Fin 0 => []) ![v, []] := by
    funext j
    fin_cases j <;> assumption
  -- vendored: the space bound of `inputFromWord` in cslib #1111 is 2 cells larger, paid by `e 1`
  refine ((transformsTapes_inputFromWord_of_runFrom mark hrun hspace).extendTapes e).imp
    (fun _ ws ⟨h0, h1⟩ => happend ws h0 h1)
    (fun _ ws ws' _ ⟨h0, h1⟩ ⟨⟨hv, he⟩, hx⟩ => ⟨?_, he⟩) (by omega)
    (by have := Fintype.card_le_of_embedding e; simp only [Fintype.card_fin] at this; omega)
  funext l
  by_cases hl : l ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hl
    exact (congrFun hv j).trans (congrFun (happend ws h0 h1) j).symm
  · exact hx l hl

/-- Replace the work word on tape `e 0` with the one on `e 1`, using blank tape `e 2`
and marker `mark`. The physical input head stays in place. -/
public noncomputable def replaceWorkWord (e : Fin 3 ↪ Fin k) (mark : Symbol) :=
  (clearWorkTapes Symbol [e 0]).seq
    ((copyWord (Function.Embedding.refl (Fin 3)) mark).freezeInput.extendTapes e)

private theorem runsBetween_copyFrozenWorkWord {input : List Symbol}
    (copy : Fin 3 ↪ Fin k) (mark : Symbol) (c : Cfg k Symbol Unit input) (word : List Symbol)
    (ht : ∀ i, c.workTapes (copy i) = tapeOfList (![[], word, []] i))
    (hp : ∀ i, c.workTapePos (copy i) = 0) :
    RunsBetween ((copyWord (Function.Embedding.refl (Fin 3)) mark).freezeInput.extendTapes copy)
      c { c with workTapes := Function.update c.workTapes (copy 0) (tapeOfList word) }
      (3 * word.length + 10) (4 * word.length + 3 + 15 + (k - 3)) := by
  let idTapes := Function.Embedding.refl (Fin 3)
  let ws : Fin 3 → List Symbol := ![[], word, []]
  let updated := Function.update ws 0 word
  let start := wordsCfgAt input c.inputPos (none : Option Unit) ws c.output
  let finish := wordsCfgAt input c.inputPos (none : Option Unit) updated c.output
  obtain ⟨pos', words', output', hr, ⟨hp', hw, ho⟩, hspace⟩ :=
    (transformsTapes_copyWord idTapes mark word).freezeInput
      input c.inputPos ws c.output ⟨rfl, rfl, rfl⟩
  subst pos' words' output'
  rw [List.append_nil] at hr
  have hstart : viewCfg copy c = start.withState c.state :=
    Cfg.ext rfl rfl (funext ht) (funext hp) rfl
  have hrun : RunsBetween (copyWord idTapes mark).freezeInput (viewCfg copy c) finish
      (3 * word.length + 10) (4 * word.length + 3 + 15) := by
    rw [hstart]
    exact ⟨hr, hspace⟩
  have h := hrun.extendTapes copy
  have hwork : (embed copy finish c.workTapes c.workTapePos).workTapes =
      Function.update c.workTapes (copy 0) (tapeOfList word) := by
    funext i
    by_cases hi : i ∈ Set.range copy
    · obtain ⟨j, rfl⟩ := hi
      rw [embed_workTapes_embed, Function.update_apply]
      change tapeOfList (updated j) = _
      by_cases hj : j = 0
      · subst j
        simp [updated]
      · rw [ite_eq_right (fun h => hj (copy.injective h))]
        simpa only [updated, Function.update_of_ne hj] using (ht j).symm
    · rw [embed_workTapes_of_notMem_range _ _ _ _ hi,
        Function.update_of_ne (fun he => hi ⟨0, he.symm⟩)]
  have hheads : (embed copy finish c.workTapes c.workTapePos).workTapePos = c.workTapePos := by
    funext i
    by_cases hi : i ∈ Set.range copy
    · obtain ⟨j, rfl⟩ := hi
      rw [embed_workTapePos_embed, hp]
      rfl
    · exact embed_workTapePos_of_notMem_range _ _ _ _ hi
  refine ⟨?_, h.2⟩
  rw [h.1]
  exact Cfg.ext rfl rfl hwork hheads rfl

/-- An in-place replacement at cell zero preserves the source, scratch, and all other
tapes. The clock and the visited-cell bound are linear in the two word lengths
for a fixed number of work tapes. -/
public theorem runsBetween_replaceWorkWord {input : List Symbol} (e : Fin 3 ↪ Fin k)
    (mark : Symbol) (c : Cfg k Symbol Unit input) (old next : List Symbol)
    (ht : ∀ i, c.workTapes (e i) = tapeOfList (![old, next, []] i))
    (hp : ∀ i, c.workTapePos (e i) = 0) :
    let cost := (2 + 3 * (old.length + 1) + 1) + (3 * next.length + 10)
    RunsBetween (replaceWorkWord e mark) c
      { c with workTapes := Function.update c.workTapes (e 0) (tapeOfList next) }
      cost (k * (cost + 1)) := by
  let clear : Cfg k Symbol Unit input := { c with
    workTapes := fun i => if i ∈ [e 0] then fun _ => none else c.workTapes i
    workTapePos := fun i => if i ∈ [e 0] then 0 else c.workTapePos i }
  have h0 : c.workTapes (e 0) = tapeOfList old := ht 0
  have hclear := runsBetween_clearWorkTapes [e 0] (List.nodup_singleton _) c
    (fun _ => old) (fun _ => 0) (fun _ => 0)
    (by simpa using h0) (by simpa using hp 0) (fun _ _ => Nat.zero_le _)
  have h1 : c.workTapes (e 1) = tapeOfList next := ht 1
  have h2 : c.workTapes (e 2) = tapeOfList [] := ht 2
  have ht' (i : Fin 3) : clear.workTapes (e i) = tapeOfList (![[], next, []] i) := by
    fin_cases i <;> simp [clear, e.injective.eq_iff, h1, h2, tapeOfList_nil]
  have hp' (i : Fin 3) : clear.workTapePos (e i) = 0 := by
    fin_cases i <;> simp [clear, hp]
  have hfull := hclear.seq (runsBetween_copyFrozenWorkWord e mark clear next ht' hp')
  have hfinish :
      { clear with workTapes := Function.update clear.workTapes (e 0) (tapeOfList next) } =
        { c with workTapes := Function.update c.workTapes (e 0) (tapeOfList next) } := by
    refine Cfg.ext rfl rfl (funext fun i => ?_) (funext fun i => ?_) rfl <;>
      by_cases hi : i = e 0 <;> simp [clear, hi, hp]
  rw [hfinish] at hfull
  exact RunsBetween.of_runFrom hfull.1

end Turing.MultiTapeTM
