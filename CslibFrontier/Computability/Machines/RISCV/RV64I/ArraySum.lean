/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.RISCV.RV64I.Memory
import CslibFrontier.Computability.Machines.RISCV.RV64I.SymbolicExec

/-!
# A callable RV64I array sum

The linked routine loads each doubleword and calls a two-instruction addition helper.
Its 32-byte stack frame saves `ra` and `s0`–`s2`. Words and the accumulator use arithmetic
modulo `2^64`. The code is the 100 bytes of
`tools/systems/rv64-array-sum/sum_u64.S`, placed at `0x10000`.

## Main definitions and results

* `CallPrecondition` names the code, argument, alignment, mapping and separation obligations.
* `CallPostcondition` states the modular sum, return address, register and memory guarantees.
* `execution` proves the entire call, including the actual helper call, in exactly
  `16 + 10 * values.length` architectural retirements. The proof composes the stack prologue,
  the array loop and helper, and the restoring epilogue, retaining the projected `trace`.
* `execution_prefix` characterizes every actual proper prefix and proves it can take another
  successful step. `complete_execution` identifies every actual call ending at its first
  final-JALR retirement, recovering the retirement count and functional postcondition.
* `architectural_trace_independent` proves equal retirement counts and value-erased control,
  instruction, access-kind and address traces for any two complete admitted calls sharing
  their input address, word count, stack pointer and return address.

The input range cannot wrap. Stack-frame addresses use modular subtraction; the precondition
allows any mapped 32-byte frame disjoint from code and input. An empty input has no alignment
or dereference requirement, so a null input pointer is admitted. Read-only code/input overlap
is allowed: both calls must be admitted, so code overlap can constrain their array words.
Completion is the final JALR at `0x10058`, even if the return address equals the entry point.
The trace theorem excludes data/results and physical cycle counts; it does not constrain
invalid calls or execution in caller memory after the final JALR.

The execution model is the shared single-hart, aligned-access RV64I byte-memory slice.
The Linux probe is a separate conformance check; neither the loader nor Linux is verified
by these statements. The reusable typed compiler and generated Sail correspondence remain
in #11892 and #11884.

## References

This is an original correctness proof of the displayed routine. The register roles and
16-byte entry-stack alignment follow [RISCVABI2026], sections 1.1 and 2.1. The local
instruction semantics and their Sail source boundary are documented in `Memory`.
-/

public section

namespace Cslib.RISCV.RV64I.ArraySum

/-- The 92-byte `sum_u64` routine followed by its eight-byte `add_words` helper. -/
@[expose] def bytes : List (BitVec 8) :=
  [0x13, 0x01, 0x01, 0xfe, 0x23, 0x3c, 0x11, 0x00, 0x23, 0x38, 0x81, 0x00,
   0x23, 0x34, 0x91, 0x00, 0x23, 0x30, 0x21, 0x01, 0x13, 0x04, 0x05, 0x00,
   0x93, 0x84, 0x05, 0x00, 0x13, 0x09, 0x00, 0x00, 0x63, 0x80, 0x04, 0x02,
   0x83, 0x35, 0x04, 0x00, 0x13, 0x05, 0x09, 0x00, 0xef, 0x00, 0x00, 0x03,
   0x13, 0x09, 0x05, 0x00, 0x13, 0x04, 0x84, 0x00, 0x93, 0x84, 0xf4, 0xff,
   0x6f, 0xf0, 0x5f, 0xfe, 0x13, 0x05, 0x09, 0x00, 0x03, 0x39, 0x01, 0x00,
   0x83, 0x34, 0x81, 0x00, 0x03, 0x34, 0x01, 0x01, 0x83, 0x30, 0x81, 0x01,
   0x13, 0x01, 0x01, 0x02, 0x67, 0x80, 0x00, 0x00, 0x33, 0x05, 0xb5, 0x00,
   0x67, 0x80, 0x00, 0x00]

/-- The exact routine bytes occupy `[0x10000, 0x10064)` in the shared memory map. -/
@[expose] def Loaded (memory : ByteMemory) : Prop :=
  ∀ address, 0x10000 ≤ address.toNat → address.toNat < 0x10064 →
    memory address = bytes[address.toNat - 0x10000]?

/-- Admitted calls: exact code, ordinary argument registers, an aligned writable stack frame,
and a readable input array disjoint from that frame. Addresses follow the modular RV64 model. -/
structure CallPrecondition (writable : BitVec 64 → Bool) (initial : MemoryState)
    (values : List (BitVec 64)) : Prop where
  /-- The routine begins at its linked entry point. -/
  entry : initial.registers.pc = 0x10000
  /-- The shared byte map contains the complete routine and helper. -/
  code : Loaded initial.memory
  /-- Register `a1` carries the number of array words. -/
  count : initial.registers.read 11 = BitVec.ofNat 64 values.length
  /-- Register `a0` points to the supplied aligned little-endian words. -/
  input : WordsAt initial.memory (initial.registers.read 10) values
  /-- The input byte range does not wrap around the address space. -/
  inputRange : (initial.registers.read 10).toNat + 8 * values.length ≤ 2 ^ 64
  /-- The caller's return address is instruction aligned. -/
  returnAligned : (initial.registers.read 1).toNat % 4 = 0
  /-- The caller's stack pointer satisfies the 16-byte ABI alignment. -/
  stackAligned : (initial.registers.read 2).toNat % 16 = 0
  /-- All 32 bytes below the entry stack pointer are mapped. -/
  stackMapped : ∀ i < 32,
    (initial.memory (initial.registers.read 2 - 32 + BitVec.ofNat 64 i)).isSome = true
  /-- All 32 frame bytes permit stores. -/
  stackWritable : ∀ i < 32,
    writable (initial.registers.read 2 - 32 + BitVec.ofNat 64 i) = true
  /-- No code byte lies in the stack frame. -/
  codeSeparate : ∀ position, 0x10000 ≤ position.toNat → position.toNat < 0x10064 →
    32 ≤ (position - (initial.registers.read 2 - 32)).toNat
  /-- No input byte lies in the stack frame. -/
  inputSeparate : ∀ i < 8 * values.length,
    32 ≤ (initial.registers.read 10 + BitVec.ofNat 64 i - (initial.registers.read 2 - 32)).toNat

/-- The result and ABI/frame guarantees when the final JALR retires.
Only argument registers `a0` and `a1` may change; this preserves SP, every callee-saved
register, and the caller's return-address register. The released frame retains its saved words. -/
structure CallPostcondition (initial : MemoryState) (values : List (BitVec 64))
    (finish : MemoryState) : Prop where
  /-- The modular 64-bit sum is returned in `a0`. -/
  result : finish.registers.read 10 = values.foldl (· + ·) 0
  /-- Control returns to the caller's original return address. -/
  returned : finish.registers.pc = initial.registers.read 1
  /-- All registers other than the two argument registers are preserved. -/
  registers : ∀ r, r ≠ 10 → r ≠ 11 → finish.registers.read r = initial.registers.read r
  /-- Every byte outside the frame below the entry stack pointer is preserved. -/
  memory : ∀ position, 32 ≤ (position - (initial.registers.read 2 - 32)).toNat →
    finish.memory position = initial.memory position

private def iterationObservations (cursor : BitVec 64) : List MemoryObservation :=
  [⟨⟨0x10020, 0x02048063, 0x10024⟩, none⟩,
   ⟨⟨0x10024, 0x00043583, 0x10028⟩, some (.load64 cursor)⟩,
   ⟨⟨0x10028, 0x00090513, 0x1002c⟩, none⟩,
   ⟨⟨0x1002c, 0x030000ef, 0x1005c⟩, none⟩,
   ⟨⟨0x1005c, 0x00b50533, 0x10060⟩, none⟩,
   ⟨⟨0x10060, 0x00008067, 0x10030⟩, none⟩,
   ⟨⟨0x10030, 0x00050913, 0x10034⟩, none⟩,
   ⟨⟨0x10034, 0x00840413, 0x10038⟩, none⟩,
   ⟨⟨0x10038, 0xfff48493, 0x1003c⟩, none⟩,
   ⟨⟨0x1003c, 0xfe5ff06f, 0x10020⟩, none⟩]

private def loopObservations (cursor : BitVec 64) : ℕ → List MemoryObservation
  | 0 => []
  | n + 1 => iterationObservations cursor ++ loopObservations (cursor + 8) n

private def entryObservations (base : BitVec 64) : List MemoryObservation :=
  [⟨⟨0x10000, 0xfe010113, 0x10004⟩, none⟩,
   ⟨⟨0x10004, 0x00113c23, 0x10008⟩, some (.store64 (base + 24))⟩,
   ⟨⟨0x10008, 0x00813823, 0x1000c⟩, some (.store64 (base + 16))⟩,
   ⟨⟨0x1000c, 0x00913423, 0x10010⟩, some (.store64 (base + 8))⟩,
   ⟨⟨0x10010, 0x01213023, 0x10014⟩, some (.store64 base)⟩,
   ⟨⟨0x10014, 0x00050413, 0x10018⟩, none⟩,
   ⟨⟨0x10018, 0x00058493, 0x1001c⟩, none⟩,
   ⟨⟨0x1001c, 0x00000913, 0x10020⟩, none⟩]

private def exitObservations (base returnAddress : BitVec 64) : List MemoryObservation :=
  [⟨⟨0x10020, 0x02048063, 0x10040⟩, none⟩,
   ⟨⟨0x10040, 0x00090513, 0x10044⟩, none⟩,
   ⟨⟨0x10044, 0x00013903, 0x10048⟩, some (.load64 base)⟩,
   ⟨⟨0x10048, 0x00813483, 0x1004c⟩, some (.load64 (base + 8))⟩,
   ⟨⟨0x1004c, 0x01013403, 0x10050⟩, some (.load64 (base + 16))⟩,
   ⟨⟨0x10050, 0x01813083, 0x10054⟩, some (.load64 (base + 24))⟩,
   ⟨⟨0x10054, 0x02010113, 0x10058⟩, none⟩,
   ⟨⟨0x10058, 0x00008067, returnAddress⟩, none⟩]

/-- The complete call's architectural observations, determined by its public input address,
entry stack pointer, return address and word count. The last event retires the JALR at
`0x10058`; reaching the return address earlier does not end the call. -/
def trace (input stack returnAddress : BitVec 64) (count : ℕ) :
    List MemoryObservation :=
  entryObservations (stack - 32) ++ loopObservations input count ++
    exitObservations (stack - 32) returnAddress

private theorem length_loopObservations (cursor : BitVec 64) (count : ℕ) :
    (loopObservations cursor count).length = 10 * count := by
  induction count generalizing cursor with
  | zero => rfl
  | succ n ih =>
    simp [loopObservations, iterationObservations, ih, Nat.mul_succ, Nat.add_assoc]

/-- One retirement per observation: eight entry events, ten per input word and eight exit events. -/
@[simp] theorem length_trace (input stack returnAddress : BitVec 64) (count : ℕ) :
    (trace input stack returnAddress count).length = 16 + 10 * count := by
  simp only [trace, List.length_append, entryObservations, exitObservations,
    List.length_cons, List.length_nil, length_loopObservations]
  omega

private theorem loopObservations_no_return (cursor : BitVec 64) (count : ℕ) :
    ∀ event ∈ loopObservations cursor count, event.control.pc ≠ 0x10058 := by
  induction count generalizing cursor with
  | zero => simp [loopObservations]
  | succ n ih =>
    intro event mem
    simp only [loopObservations, iterationObservations, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at mem
    rcases mem with first | rest
    · rcases first with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · exact ih (cursor + 8) event rest

/-- Completion is the unique retirement of the final JALR at `0x10058`, at the end of the
specified call trace. This remains true when the return address equals the routine entry
or another address visited during the call. -/
theorem trace_return_boundary (input stack returnAddress : BitVec 64) (count : ℕ) :
    ∃ beforeReturn, trace input stack returnAddress count =
      beforeReturn ++ [⟨⟨0x10058, 0x00008067, returnAddress⟩, none⟩] ∧
      ∀ event ∈ beforeReturn, event.control.pc ≠ 0x10058 := by
  refine ⟨entryObservations (stack - 32) ++ loopObservations input count ++
    (exitObservations (stack - 32) returnAddress).take 7, ?_, ?_⟩
  · simp [trace, exitObservations, List.append_assoc]
  · intro event mem
    simp only [List.mem_append, entryObservations, exitObservations, List.take_succ_cons,
      List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with (entry | loop) | leave
    · rcases entry with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · exact loopObservations_no_return input count event loop
    · rcases leave with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- Inductive specification of the array-summing loop (including the nested `add_words` call). -/
private theorem loop (memory : ByteMemory) (writable : BitVec 64 → Bool)
    (values : List (BitVec 64)) (cursor sum : BitVec 64) (regs : State)
    (loaded : Loaded memory) (hpc : regs.pc = 0x10020)
    (hcur : regs.read 8 = cursor) (hrem : regs.read 9 = BitVec.ofNat 64 values.length)
    (hsum : regs.read 18 = sum) (fits : values.length < 2 ^ 64)
    (words : WordsAt memory cursor values) :
    LTS.AngelicWP (memoryLTS writable) ⟨regs, memory⟩ fun finish obs =>
      finish.memory = memory ∧
      finish.registers.pc = 0x10020 ∧
      finish.registers.read 9 = 0 ∧
      finish.registers.read 18 = values.foldl (· + ·) sum ∧
      obs.length = 10 * values.length ∧
      obs.map MemoryRetirement.observe = loopObservations cursor values.length ∧
      (∀ r, r ≠ 1 → r ≠ 8 → r ≠ 9 → r ≠ 10 → r ≠ 11 → r ≠ 18 →
        finish.registers.read r = regs.read r) := by
  induction values generalizing cursor sum regs with
  | nil =>
    exact .refl ⟨rfl, hpc, hrem, hsum, rfl, rfl, fun _ _ _ _ _ _ _ => rfl⟩
  | cons value values ih =>
    have hbytes : BytesAt memory 0x10000 bytes := BytesAt.of_range (by decide) loaded
    obtain ⟨aligned, word, rest⟩ := words
    have nonempty : BitVec.ofNat 64 (value :: values).length ≠ 0 :=
      ofNat_ne_zero (Nat.succ_pos _) fits
    rv64_exec 10 [hpc, hcur, hrem, hsum]
    refine LTS.AngelicWP.mono (ih (cursor + 8) (sum + value) _ rfl (by rv64_simp)
      (by rv64_simp [BitVec.ofNat_add]) (by rv64_simp) (Nat.lt_of_succ_lt fits) rest) ?_
    rintro finish obs ⟨hmem, hpc', hrem', hsum', hlen, hobs, hframe⟩
    refine ⟨hmem, hpc', hrem', hsum', ?_, ?_, ?_⟩
    · rv64_simp [hlen]
      omega
    · rv64_simp [loopObservations, iterationObservations, hobs]
    · intro r h1 h8 h9 h10 h11 h18
      rw [hframe r h1 h8 h9 h10 h11 h18]
      rv64_regs

/-- The actual fetched routine sums every admitted input and returns with its ABI and frame
contract after exactly `16 + 10 * values.length` architectural retirements. This is a theorem
about the local RV64I semantics, not Linux or Sail correspondence or physical clock timing. -/
theorem execution (writable : BitVec 64 → Bool) (initial : MemoryState)
    (values : List (BitVec 64)) (admitted : CallPrecondition writable initial values) :
    ∃ observations finish, (memoryLTS writable).MTr initial observations finish ∧
      observations.length = 16 + 10 * values.length ∧ CallPostcondition initial values finish ∧
      observations.map MemoryRetirement.observe = trace (initial.registers.read 10)
        (initial.registers.read 2) (initial.registers.read 1) values.length := by
  have hcode := admitted.code
  have hbytes : BytesAt initial.memory 0x10000 bytes := BytesAt.of_range (by decide) hcode
  have hret := admitted.returnAligned
  have hstack := admitted.stackAligned
  set base := initial.registers.read 2 - 32#64
  have hsp : initial.registers.read 2 + 0xffffffffffffffe0#64 = base := by
    dsimp only [base]
    rw [BitVec.sub_eq_add_neg]
    rfl
  have hbaseAlign : base.toNat % 8 = 0 := by rv64_addr
  have hmapped : ∀ i < 32, (initial.memory (base + BitVec.ofNat 64 i)).isSome = true :=
    admitted.stackMapped
  have hwritable : ∀ i < 32, writable (base + BitVec.ofNat 64 i) = true :=
    admitted.stackWritable
  have hcodeSep : ∀ pos, 0x10000 ≤ pos.toNat → pos.toNat < 0x10064 →
      32 ≤ (pos - base).toNat := admitted.codeSeparate
  have hbaseRestore : base + 32#64 = initial.registers.read 2 := BitVec.sub_add_cancel _ _
  -- Step 1: Prologue (8 instructions: allocate frame, save ra/s0/s1/s2, initialize loop regs).
  rv64_exec (until := 0x10020#64) [admitted.entry, admitted.count, hsp]
  set postMem := write64 (write64 (write64 (write64 initial.memory (base + 24#64)
      (initial.registers.read 1#5)) (base + 16#64) (initial.registers.read 8#5))
      (base + 8#64) (initial.registers.read 9#5)) base (initial.registers.read 18#5)
  have hframeMem : ∀ pos, 32 ≤ (pos - base).toNat →
      postMem pos = initial.memory pos := fun pos hout => by
    dsimp only [postMem]
    rv64_simp
  -- Step 2: Arbitrary-length loop including the nested `add_words` helper call.
  have hloopLoaded : Loaded postMem := fun pos lo hi =>
    (hframeMem pos (hcodeSep pos lo hi)).trans (hcode pos lo hi)
  have hloopInput : WordsAt postMem (initial.registers.read 10) values := by
    rv64_keep admitted.input using hframeMem with [admitted.inputSeparate]
  have hfits : values.length < 2 ^ 64 := by
    have := admitted.inputRange
    omega
  rv64_call loop postMem writable values (initial.registers.read 10) 0 _ hloopLoaded
    ?_ ?_ ?_ ?_ hfits hloopInput
  rintro ⟨afterRegs, afterMem⟩ loopObs
    ⟨hmemEq, hpcLoop, hremZero, hsumEq, hloopLen, hloopObs, hloopFrame⟩
  subst hmemEq
  have hspAfter : afterRegs.read 2 = base := by
    rw [hloopFrame 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    rv64_simp
  dsimp only [postMem]
  -- Step 3: Epilogue (8 instructions: exit branch, move result, reload s2/s1/s0/ra, return).
  rv64_exec 8 [hpcLoop, hremZero, hsumEq, hspAfter, hbaseRestore]
  refine .refl ⟨?_, ?_, ?_⟩
  · rv64_simp [hloopLen]
    omega
  · refine ⟨by rv64_simp, by rv64_simp, ?_, hframeMem⟩
    rv64_regs [hloopFrame]
  · rv64_simp [trace, entryObservations, exitObservations, hloopObs, base]

/-- Every actual prefix of an admitted call has the specified architectural observations.
Every proper prefix can retire another instruction successfully, so no fault can occur before
the complete call's `16 + 10 * values.length` retirements. This does not constrain execution
in the caller after the final JALR. -/
theorem execution_prefix {writable : BitVec 64 → Bool} {initial current : MemoryState}
    {values : List (BitVec 64)} (admitted : CallPrecondition writable initial values)
    {observations : List MemoryRetirement}
    (run : (memoryLTS writable).MTr initial observations current)
    (bounded : observations.length ≤ 16 + 10 * values.length) :
    observations.map MemoryRetirement.observe =
      (trace (initial.registers.read 10) (initial.registers.read 2)
        (initial.registers.read 1) values.length).take observations.length ∧
    (observations.length < 16 + 10 * values.length →
      ∃ next, memoryStep writable current = .ok next) := by
  obtain ⟨complete, _, full, size, _, observed⟩ := execution writable initial values admitted
  obtain ⟨pref, canStep⟩ :=
    full.prefix_of_unique_step (memoryLTS_uniqueStep writable) run (size ▸ bounded)
  exact ⟨by conv_lhs => rw [pref]; rw [List.map_take, observed],
    fun h => let ⟨ev, nxt, st⟩ := canStep (size ▸ h); ⟨⟨nxt, ev⟩, st⟩⟩

/-- An actual call ending at its first retirement of the final JALR has exactly the proved
retirement count, functional/ABI postcondition and architectural trace. No bound or equal-time
premise is imposed on this execution. The boundary refers to the retiring instruction's PC,
not equality of the current PC with the caller's return address. -/
theorem complete_execution {writable : BitVec 64 → Bool} {initial finish : MemoryState}
    {values : List (BitVec 64)} (admitted : CallPrecondition writable initial values)
    {beforeReturn : List MemoryRetirement} {last : MemoryRetirement}
    (run : (memoryLTS writable).MTr initial (beforeReturn ++ [last]) finish)
    (returned : last.control.pc = 0x10058)
    (earlier : ∀ event ∈ beforeReturn, event.control.pc ≠ 0x10058) :
    (beforeReturn ++ [last]).length = 16 + 10 * values.length ∧
      CallPostcondition initial values finish ∧
      (beforeReturn ++ [last]).map MemoryRetirement.observe =
        trace (initial.registers.read 10) (initial.registers.read 2)
          (initial.registers.read 1) values.length := by
  obtain ⟨complete, target, full, size, post, observed⟩ :=
    execution writable initial values admitted
  obtain ⟨before, boundary, noReturn⟩ := trace_return_boundary
    (initial.registers.read 10) (initial.registers.read 2) (initial.registers.read 1) values.length
  obtain ⟨eqTrace, rfl⟩ := full.eq_of_first_projected_boundary (memoryLTS_uniqueStep writable)
    MemoryRetirement.observe (fun e => e.control.pc = 0x10058)
    (observed.trans boundary) rfl noReturn run returned earlier
  exact ⟨eqTrace ▸ size, post, eqTrace ▸ observed⟩

/-- Architectural trace independence for two actual complete admitted calls with the same
public layout. The retirement counts are equal as a conclusion. Array words, saved registers,
other memory and permissions may differ; both calls must satisfy `CallPrecondition`, which
still allows read-only code/input overlap. Completion is the first final-JALR retirement.

The observer retains retired instruction/control and memory access kind/address, erasing
transferred data and results. `execution_prefix` rules out faults before completion. These are
architectural retirements, not physical cycles or a hardware constant-time guarantee. -/
theorem architectural_trace_independent
    {writable₁ writable₂ : BitVec 64 → Bool} {initial₁ initial₂ finish₁ finish₂ : MemoryState}
    {values₁ values₂ : List (BitVec 64)}
    (admitted₁ : CallPrecondition writable₁ initial₁ values₁)
    (admitted₂ : CallPrecondition writable₂ initial₂ values₂)
    (count : values₁.length = values₂.length)
    (input : initial₁.registers.read 10 = initial₂.registers.read 10)
    (stack : initial₁.registers.read 2 = initial₂.registers.read 2)
    (returnAddress : initial₁.registers.read 1 = initial₂.registers.read 1)
    {before₁ before₂ : List MemoryRetirement} {last₁ last₂ : MemoryRetirement}
    (run₁ : (memoryLTS writable₁).MTr initial₁ (before₁ ++ [last₁]) finish₁)
    (run₂ : (memoryLTS writable₂).MTr initial₂ (before₂ ++ [last₂]) finish₂)
    (returned₁ : last₁.control.pc = 0x10058) (returned₂ : last₂.control.pc = 0x10058)
    (earlier₁ : ∀ event ∈ before₁, event.control.pc ≠ 0x10058)
    (earlier₂ : ∀ event ∈ before₂, event.control.pc ≠ 0x10058) :
    (before₁ ++ [last₁]).length = (before₂ ++ [last₂]).length ∧
      (before₁ ++ [last₁]).map MemoryRetirement.observe =
        (before₂ ++ [last₂]).map MemoryRetirement.observe := by
  obtain ⟨size₁, _, observation₁⟩ := complete_execution admitted₁ run₁ returned₁ earlier₁
  obtain ⟨size₂, _, observation₂⟩ := complete_execution admitted₂ run₂ returned₂ earlier₂
  exact ⟨by omega, by rw [observation₁, observation₂, count, input, stack, returnAddress]⟩

end Cslib.RISCV.RV64I.ArraySum
