/-
Copyright (c) 2026 Erik Demaine, Samuel Schlesinger, Stefan Langerman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Samuel Schlesinger, Stefan Langerman
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Program.Structured
public import CslibFrontier.Computability.WordRAM.Structured

/-!
# Structured Word-RAM execution in the generic language

`instructionSet` interprets word operations and tests at a fixed width. `Code.toGeneric`
translates structured programs, treating a random draw as an operation that faults during
deterministic execution. `Exec.toGeneric` and `Exec.of_toGeneric` transport executions at the
same clock, and `execWithin_toGeneric_iff` transports upper bounds.
-/

@[expose] public section

namespace Cslib.WordRAM

variable {B : Basis} {r : ℕ}

/-- Primitive WordRAM instructions in the shared syntax, including random draws. -/
abbrev GenericOp (B : Basis) (r : ℕ) := Op B r ⊕ (Fin r × Fin r)

/-- The generic deterministic instruction set at a fixed word width. A random draw faults
in deterministic execution. -/
abbrev instructionSet (w : ℕ) (B : Basis) (r : ℕ) : Cslib.Program.InstructionSet where
  Data := Data r
  Op := GenericOp B r
  Test := Cond r
  eval
    | .inl op, x => op.eval w x
    | .inr _, _ => none
  Holds := Cond.Holds

/-- Translate structured WordRAM syntax, including random draws, for generic assembly. -/
def Code.toGeneric : Code B r → Cslib.Program.Code (GenericOp B r) (Cond r)
  | .op o => .op (.inl o)
  | .rand dst src => .op (.inr (dst, src))
  | .seq c₁ c₂ => .seq c₁.toGeneric c₂.toGeneric
  | .branch test pos neg => .branch test pos.toGeneric neg.toGeneric
  | .loop test body => .loop test body.toGeneric

/-- The generic translation preserves compiled code length. -/
@[simp] theorem Code.size_toGeneric (c : Code B r) : c.toGeneric.size = c.size := by
  induction c <;> simp_all [Code.toGeneric, Code.size]

variable {w : ℕ} {x : Data r}

/-- A structured Word-RAM execution has the same endpoints and clock in the generic language. -/
theorem Exec.toGeneric {c : Code B r} {y : Data r} {n : ℕ}
    (h : Exec w c x y n) :
    Cslib.Program.Exec (instructionSet w B r) c.toGeneric x y n := by
  induction h with
  | op h => exact .op h
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | branch_pos h _ ih => exact .branch_pos h ih
  | branch_neg h _ ih => exact .branch_neg h ih
  | loop_exit h => exact .loop_exit h
  | loop_iter h _ _ ihb ihl => exact .loop_iter h ihb ihl

/-- A deterministic execution of translated code reflects to a Word-RAM execution with the same
initial data, final data and instruction count. -/
theorem Exec.of_toGeneric {c : Code B r} {y : Data r} {n : ℕ}
    (h : Cslib.Program.Exec (instructionSet w B r) c.toGeneric x y n) : Exec w c x y n := by
  suffices reflect : ∀ {g x y n}, Cslib.Program.Exec (instructionSet w B r) g x y n →
      ∀ c : Code B r, c.toGeneric = g → Exec w c x y n by
    exact reflect h c rfl
  intro g x y n run
  induction run with
  | skip | loopUntil_exit | loopUntil_iter =>
    intro c he
    cases c <;> cases he
  | op ho =>
    intro c he
    cases c <;> cases he
    · exact .op ho
    · cases ho
  | seq _ _ ih₁ ih₂ =>
    intro c he
    cases c <;> cases he
    exact .seq (ih₁ _ rfl) (ih₂ _ rfl)
  | branch_pos ht _ ih =>
    intro c he
    cases c <;> cases he
    exact .branch_pos ht (ih _ rfl)
  | branch_neg ht _ ih =>
    intro c he
    cases c <;> cases he
    exact .branch_neg ht (ih _ rfl)
  | loop_exit ht =>
    intro c he
    cases c <;> cases he
    exact .loop_exit ht
  | loop_iter ht _ _ ihb ihl =>
    intro c he
    cases c <;> cases he
    exact .loop_iter ht (ihb _ rfl) (ihl _ rfl)

/-- A Word-RAM time bound can be composed with bounds for generic structured code. -/
theorem ExecWithin.toGeneric {c : Code B r} {y : Data r} {T : ℕ} (h : ExecWithin w c x y T) :
    Cslib.Program.ExecWithin (instructionSet w B r) c.toGeneric x y T := by
  obtain ⟨n, hn, run⟩ := h
  exact ⟨n, hn, run.toGeneric⟩

/-- Translated code admits exactly the same deterministic time bounds at every word width. -/
theorem execWithin_toGeneric_iff {c : Code B r} {y : Data r} {T : ℕ} :
    Cslib.Program.ExecWithin (instructionSet w B r) c.toGeneric x y T ↔ ExecWithin w c x y T := by
  refine ⟨?_, ExecWithin.toGeneric⟩
  rintro ⟨n, hn, run⟩
  exact ⟨n, hn, Exec.of_toGeneric run⟩

end Cslib.WordRAM
