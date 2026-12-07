/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# The simp set of RV64I symbolic execution

Declares `rv64_simps` in its own module because a `simp` attribute cannot be tagged inside the
module that declares it. Register reads, memory readback, concrete instruction decoding, and
modular arithmetic rules in `CslibFrontier.Computability.Machines.RISCV.RV64I.SymbolicExec` are
indexed once into `rv64_simps` so repeated `rv64_step` / `rv64_exec` / `rv64_simp` calls do not
re-elaborate literal lemma lists.

## Main definitions

* `rv64_simps`: pre-indexed simplification set for RV64I symbolic execution.
-/

public meta section

/-- The `simp` set used by `rv64_simp`, `rv64_step`, `rv64_exec`, `rv64_regs`, and `rv64_call`. -/
register_simp_attr rv64_simps

end
