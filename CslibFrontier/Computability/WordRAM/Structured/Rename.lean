/-
Copyright (c) 2026 Stefan Langerman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Langerman
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Program.Map
public import CslibFrontier.Computability.WordRAM.Compile

/-!
# Register renaming in the shared structured Word-RAM language

`GenericOp.rename` and `Cond.rename` act on shared syntax through `Cslib.Program.Code.map`.
The map agrees with translating a renamed Word-RAM program (`Code.toGeneric_rename`).
`exec_rename` lifts an exact execution on any injectively chosen register bank, including for
programs using the shared language's empty statement and until loop.
-/

public section

namespace Cslib.WordRAM

variable {B : Basis} {r r' : ℕ}

/-- Rename the registers of a data instruction or both operands of a random draw. -/
@[expose] def GenericOp.rename (f : Fin r → Fin r') : GenericOp B r → GenericOp B r' :=
  Sum.map (Op.rename f) (Prod.map f f)

/-- Translating after renaming registers maps the operations and tests of the translation. -/
theorem Code.toGeneric_rename (f : Fin r → Fin r') (c : Code B r) :
    (c.rename f).toGeneric = c.toGeneric.map (GenericOp.rename f) (Cond.rename f) := by
  induction c <;> simp_all [Code.rename, Code.toGeneric, Cslib.Program.Code.map, GenericOp.rename]

/-- An injective register embedding preserves exact deterministic executions of shared code.
Registers outside the image retain their initial values. -/
theorem exec_rename {w n : ℕ} {f : Fin r → Fin r'} (hf : f.Injective)
    {c : Cslib.Program.Code (GenericOp B r) (Cond r)} {x : Data r'} {y : Data r}
    (h : Cslib.Program.Exec (instructionSet w B r) c (x.comap f) y n) :
    Cslib.Program.Exec (instructionSet w B r') (c.map (GenericOp.rename f) (Cond.rename f))
      x (y.extend f x) n := by
  have ops (o : GenericOp B r) (a b : Data r) (he : (instructionSet w B r).eval o a = some b) :
      (instructionSet w B r').eval (GenericOp.rename f o) (a.extend f x) =
        some (b.extend f x) := by
    cases o with
    | inr => cases he
    | inl o =>
      change o.eval w a = some b at he
      change (o.rename f).eval w (a.extend f x) = _
      rw [Op.eval_rename hf, Data.comap_extend hf, he]
      simp [Data.extend_extend hf]
  have tests (t : Cond r) (a : Data r) : (t.rename f).Holds (a.extend f x) ↔ t.Holds a := by
    rw [Cond.holds_rename, Data.comap_extend hf]
  simpa only [Data.extend_comap hf] using Cslib.Program.Exec.map
    (J := instructionSet w B r') (state := fun a : Data r => a.extend f x) ops tests h

end Cslib.WordRAM
