/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.RISCV.RV64I.Register
import CslibFrontier.Computability.Machines.RISCV.RV64I.SymbolicExec

/-!
# An RV64I conditional selector and its architectural trace

A secret bit in `a0` selects the word in `a1` or `a2`. The five linked instructions compute
`right XOR ((left XOR right) AND -bit)` and return through `ra`. The machine fetches and
decodes the actual 20 instruction bytes at address `0x10000`.

`execution` proves the selected result and exact retirement trace for arbitrary secret
bits and words and arbitrary other initial registers. `trace_eq` says every five-step
execution from such a state has that same trace. The observer includes instruction words,
PCs, and next PCs; it excludes the selected result and all register values. These are
original theorems about the explicitly defined RV64I slice, not physical timing results.

Instruction memory and the cleared return target are public. `execution` assumes four-byte
target alignment; `trace_eq` derives it from successful execution. The result ends when JALR
retires; it does not fetch the caller's next instruction.
Clocked RTL and generated Sail refinement remain in #11884 and #11905. The assembly fixture
and its executable-ELF binding check live under `tools/systems/rv64-select/`.

## Main results

* `execution`: a successful execution from arbitrary operands yields the selected word.
* `trace_eq`: every five-step execution has the displayed public retirement trace.
-/

public section

namespace Cslib.RISCV.RV64I.Select

/-- Exact executable text of `select.S` linked at address `0x10000`. -/
@[expose] def bytes : List (BitVec 8) :=
  [0xb3, 0x02, 0xa0, 0x40, 0x33, 0xc3, 0xc5, 0x00, 0x33, 0x73,
    0x53, 0x00, 0x33, 0x45, 0x66, 0x00, 0x67, 0x80, 0x00, 0x00]

/-- Map the executable text at its linked address; other addresses are unmapped. -/
@[expose] def memory : ByteMemory := fun address =>
  if 0x10000 ≤ address.toNat then bytes[address.toNat - 0x10000]? else none

/-- Entry state with a secret selector bit and words and an arbitrary public return address. -/
@[expose] def start (selectLeft : Bool) (left right returnAddress : BitVec 64)
    (initial : BitVec 5 → BitVec 64) : State :=
  { pc := 0x10000
    regs := fun r =>
      if r = 1 then returnAddress
      else if r = 10 then if selectLeft then 1 else 0
      else if r = 11 then left
      else if r = 12 then right
      else initial r }

/-- The trace records fetched words and public control transfers, including the JALR target. -/
@[expose] def trace (returnAddress : BitVec 64) : List Retirement :=
  [⟨0x10000, 0x40a002b3, 0x10004⟩,
   ⟨0x10004, 0x00c5c333, 0x10008⟩,
   ⟨0x10008, 0x00537333, 0x1000c⟩,
   ⟨0x1000c, 0x00664533, 0x10010⟩,
   ⟨0x10010, 0x00008067, returnAddress &&& ~~~(1 : BitVec 64)⟩]

private theorem select_left_word (left right : BitVec 64) :
    right ^^^ ((left ^^^ right) &&& 0xffffffffffffffff#64) = left := by
  change right ^^^ ((left ^^^ right) &&& BitVec.allOnes 64) = left
  rw [BitVec.and_allOnes, BitVec.xor_comm left right, ← BitVec.xor_assoc]
  simp

private theorem body_execution (selectLeft : Bool) (left right returnAddress : BitVec 64)
    (initial : BitVec 5 → BitVec 64) :
    LTS.AngelicWP (registerLTS memory) (start selectLeft left right returnAddress initial)
      fun body obs =>
        obs = (trace returnAddress).take 4 ∧
        body.read 10 = (if selectLeft then left else right) ∧
        body.read 1#5 = returnAddress ∧
        body.pc = 0x10010#64 := by
  have h1 : (start selectLeft left right returnAddress initial).read 1 = returnAddress := rfl
  have h10 : (start selectLeft left right returnAddress initial).read 10 =
      if selectLeft then 1 else 0 := rfl
  have h11 : (start selectLeft left right returnAddress initial).read 11 = left := rfl
  have h12 : (start selectLeft left right returnAddress initial).read 12 = right := rfl
  have hpc : (start selectLeft left right returnAddress initial).pc = 0x10000 := rfl
  cases selectLeft <;> (
    rv64_exec 4 [hpc, h1, h10, h11, h12]
    refine .refl ⟨rfl, ?_, by rv64_simp [h1], by rv64_simp⟩
    rv64_simp [h10, h11, h12, select_left_word, BitVec.and_zero, BitVec.xor_zero,
      Bool.false_eq_true, ite_true, ite_false])

/-- The five fetched instructions select the secret word and return at the cleared target. -/
theorem execution (selectLeft : Bool) (left right returnAddress : BitVec 64)
    (initial : BitVec 5 → BitVec 64)
    (aligned : (returnAddress &&& ~~~(1 : BitVec 64)).toNat % 4 = 0) :
    ∃ finish, (registerLTS memory).MTr (start selectLeft left right returnAddress initial)
      (trace returnAddress) finish ∧
      finish.read 10 = (if selectLeft then left else right) ∧
      finish.pc = returnAddress &&& ~~~(1 : BitVec 64) := by
  obtain ⟨bodyObs, body, bodySteps, hobs, hres, hret, hpc⟩ :=
    body_execution selectLeft left right returnAddress initial
  have hlast : ∃ finish, (registerLTS memory).MTr body
      [⟨0x10010, 0x00008067, returnAddress &&& ~~~(1 : BitVec 64)⟩] finish ∧
      finish.read 10 = (if selectLeft then left else right) ∧
      finish.pc = returnAddress &&& ~~~(1 : BitVec 64) := by
    rv64_exec 1 [hpc, hret]
    exact .refl ⟨rfl, by rv64_simp [hres], by rv64_simp⟩
  obtain ⟨finish, lastSteps, hres', hpc'⟩ := hlast
  refine ⟨finish, ?_, hres', hpc'⟩
  simpa [hobs, trace] using bodySteps.comp _ lastSteps

/-- Every successful five-step execution has the same public architectural trace, whatever
the secrets. Its successful JALR retirement already entails return-target alignment. -/
theorem trace_eq (selectLeft : Bool) (left right returnAddress : BitVec 64)
    (initial : BitVec 5 → BitVec 64)
    {observations : List Retirement} {finish : State}
    (steps : (registerLTS memory).MTr (start selectLeft left right returnAddress initial)
      observations finish) (length : observations.length = 5) :
    observations = trace returnAddress := by
  obtain ⟨a, b, c, d, e, rfl⟩ : ∃ a b c d e, [a, b, c, d, e] = observations := by
    simpa [List.length_eq_succ_iff] using length
  obtain ⟨middle, firstFour, last⟩ := steps.split (μs := [a, b, c, d]) (μs' := [e])
  obtain ⟨bodyObs, body, bodySteps, hobs, _, hret, hpc⟩ :=
    body_execution selectLeft left right returnAddress initial
  obtain ⟨prefixEq, rfl⟩ := firstFour.eq_of_length_eq_of_unique_step
    (registerLTS_uniqueStep memory) bodySteps (by simp [hobs, trace])
  have lastStep := last.single_invert _ _ _ _
  change registerStep memory middle = some ⟨finish, e⟩ at lastStep
  have hf4 : fetch32 memory 0x10010#64 = some 0x00008067#32 := by decide
  simp only [registerStep, hpc, hf4, bind, Option.bind, executeRegister,
    guard, rv64_simps] at lastStep
  split_ifs at lastStep
  simp_all [trace, State.write_pc]

end Cslib.RISCV.RV64I.Select
