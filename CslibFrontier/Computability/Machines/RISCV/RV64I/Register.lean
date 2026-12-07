/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Semantics.LTS.Basic
public import CslibFrontier.Foundations.Semantics.LTS.PartialStep

/-!
# A register-instruction slice of RV64I

This slice fetches little-endian instruction bytes and executes ADDI, ADD, SUB, XOR, AND,
BEQ, JAL, and JALR on 64-bit registers and addresses. `registerLTS` labels each successful
architectural step with its instruction word, old PC, and next PC. `Select.lean` proves
conditional selection for arbitrary input words and independence of the retirement trace.

Instruction memory is immutable. Compressed instructions are absent, so instruction
addresses and JALR targets must be four-byte aligned. Register zero reads as zero and
ignores writes. Unsupported instructions, missing bytes, and misalignment stop execution
with `none`. There are no data-memory operations, privilege, interrupts, or detailed traps.
An architectural step carries no claim about clock cycles or physical latency.

## Main definitions

* `State`, `ByteMemory`, `fetch32`, `BytesAt`: committed registers, PC, and byte-addressed fetch.
* `RegisterInstruction`, `RegisterOp.eval`, `decodeRegister`, `executeRegister`: the supported
  instruction slice.
* `registerStep`, `registerLTS`, `registerLTS_uniqueStep`: executable steps, their deterministic
  labelled transition system, and per-instruction stepping rules (`registerStep_*`).
* Algebraic `State.read`/`State.write` lemmas and modular alignment helpers (`aligned_*_of_dvd`,
  `and_not_one_eq_self`, `ofNat_ne_zero`).

## References

The field encodings and register expressions follow the pinned Sail RISC-V source
[SailRISCV2026]. At revision `06ee55efcf91e21cd74b0ee48f22d85bb35f037b`,
`model/extensions/I/base_insts.sail` lines 143–168 give ADDI; lines 225–252 give the
register-register instructions; lines 70–81 give JAL, lines 101–128 give conditional
branches, and lines 89–94 give JALR's fields. `jalr_seq.sail` lines 11–27
read the old source, clear target bit zero, and write the link only after a successful jump.
`base_insts.sail` lines 49–67 impose four-byte alignment when compressed instructions are
absent. The source's extension hooks, privilege, and trap state are outside this slice.
Agreement with generated Sail semantics and a clocked implementation remains tracked in
#11884 and #11905; the cited source is not imported as an axiom or a dependency.
-/

public section

namespace Cslib.RISCV.RV64I

/-- Byte-addressed memory, with an explicit absence for each unmapped byte.
The register slice uses this map as immutable instruction memory. -/
abbrev ByteMemory := BitVec 64 → Option (BitVec 8)

/-- Architecturally committed PC and the backing integer register file. -/
structure State where
  /-- The byte address of the next instruction. -/
  pc : BitVec 64
  /-- Register contents; `read` and `write` enforce the distinguished zero register. -/
  regs : BitVec 5 → BitVec 64

/-- Read an integer register, returning zero for register `x0`. -/
@[expose] def State.read (state : State) (register : BitVec 5) : BitVec 64 :=
  if register = 0 then 0 else state.regs register

/-- Commit a PC and destination value, ignoring writes to integer register `x0`. -/
@[expose] def State.write (state : State) (dst : BitVec 5) (value pc : BitVec 64) : State :=
  { pc
    regs := fun register =>
      if register = dst && register != 0 then value else state.regs register }

/-- Fetch four mapped bytes in little-endian order at a four-byte-aligned address. -/
@[expose] def fetch32 (memory : ByteMemory) (pc : BitVec 64) : Option (BitVec 32) := do
  guard (pc.toNat % 4 = 0)
  let byte0 ← memory pc
  let byte1 ← memory (pc + 1)
  let byte2 ← memory (pc + 2)
  let byte3 ← memory (pc + 3)
  return byte3 ++ byte2 ++ byte1 ++ byte0

/-- The register-register operations in this instruction slice. -/
inductive RegisterOp where
  /-- Addition modulo `2^64`. -/
  | add
  /-- Subtraction modulo `2^64`. -/
  | sub
  /-- Bitwise exclusive OR. -/
  | xor
  /-- Bitwise AND. -/
  | and
  deriving DecidableEq, Repr

/-- Supported instructions, with operands at their encoded field widths. -/
inductive RegisterInstruction where
  /-- Register-register arithmetic or logic. -/
  | register (op : RegisterOp) (dst src1 src2 : BitVec 5)
  /-- Add a sign-extended 12-bit immediate. -/
  | addi (dst src : BitVec 5) (immediate : BitVec 12)
  /-- Jump to a register plus a sign-extended offset and write the return address. -/
  | jalr (dst src : BitVec 5) (immediate : BitVec 12)
  /-- Jump by a sign-extended PC-relative offset and write the return address. -/
  | jal (dst : BitVec 5) (immediate : BitVec 21)
  /-- Branch by a sign-extended PC-relative offset if the registers agree. -/
  | beq (src1 src2 : BitVec 5) (immediate : BitVec 13)
  deriving DecidableEq, Repr

/-- Decode the supported register and control instructions, rejecting other words and
reserved fields. Branch and JAL offsets include the encoded low zero bit. -/
@[expose] def decodeRegister (word : BitVec 32) : Option RegisterInstruction :=
  let opcode := word.extractLsb' 0 7
  let dst := word.extractLsb' 7 5
  let funct3 := word.extractLsb' 12 3
  let src1 := word.extractLsb' 15 5
  let src2 := word.extractLsb' 20 5
  let funct7 := word.extractLsb' 25 7
  let immediate := word.extractLsb' 20 12
  if opcode = 0x33 then
    if funct7 = 0 && funct3 = 0 then some (.register .add dst src1 src2)
    else if funct7 = 0x20 && funct3 = 0 then some (.register .sub dst src1 src2)
    else if funct7 = 0 && funct3 = 4 then some (.register .xor dst src1 src2)
    else if funct7 = 0 && funct3 = 7 then some (.register .and dst src1 src2)
    else none
  else if opcode = 0x13 && funct3 = 0 then some (.addi dst src1 immediate)
  else if opcode = 0x67 && funct3 = 0 then some (.jalr dst src1 immediate)
  else if opcode = 0x6f then
    some (.jal dst (word.extractLsb' 31 1 ++ word.extractLsb' 12 8 ++
      word.extractLsb' 20 1 ++ word.extractLsb' 21 10 ++ 0#1))
  else if opcode = 0x63 && funct3 = 0 then
    some (.beq src1 src2 (word.extractLsb' 31 1 ++ word.extractLsb' 7 1 ++
      word.extractLsb' 25 6 ++ word.extractLsb' 8 4 ++ 0#1))
  else none

/-- Compute the value produced by a `RegisterOp`. -/
@[expose] def RegisterOp.eval (op : RegisterOp) (left right : BitVec 64) : BitVec 64 :=
  match op with
  | .add => left + right
  | .sub => left - right
  | .xor => left ^^^ right
  | .and => left &&& right

/-- Execute a supported instruction. JALR reads its source before writing its destination,
clears target bit zero, and then requires four-byte target alignment. -/
@[expose] def executeRegister (state : State) : RegisterInstruction → Option State
  | .register op dst src1 src2 =>
    some (state.write dst (op.eval (state.read src1) (state.read src2)) (state.pc + 4))
  | .addi dst src immediate =>
    some (state.write dst (state.read src + immediate.signExtend 64) (state.pc + 4))
  | .jalr dst src immediate => do
    let target := (state.read src + immediate.signExtend 64) &&& ~~~(1 : BitVec 64)
    guard (target.toNat % 4 = 0)
    return state.write dst (state.pc + 4) target
  | .jal dst immediate => do
    let target := state.pc + immediate.signExtend 64
    guard (target.toNat % 4 = 0)
    return state.write dst (state.pc + 4) target
  | .beq src1 src2 immediate => do
    if state.read src1 = state.read src2 then
      let target := state.pc + immediate.signExtend 64
      guard (target.toNat % 4 = 0)
      return { state with pc := target }
    else return { state with pc := state.pc + 4 }

/-- Architectural control information observed when one instruction retires. -/
structure Retirement where
  /-- Address at which the instruction was fetched. -/
  pc : BitVec 64
  /-- The actual fetched instruction word. -/
  instruction : BitVec 32
  /-- PC after the instruction's register effects. -/
  nextPc : BitVec 64
  deriving DecidableEq, Repr

/-- The next committed state and its retirement observation. -/
structure Retired where
  /-- Architectural state after the instruction. -/
  state : State
  /-- Control information exposed by this step. -/
  observation : Retirement

/-- Fetch at the current PC, decode the fetched word, and execute its register effect. -/
@[expose] def registerStep (memory : ByteMemory) (state : State) : Option Retired := do
  let word ← fetch32 memory state.pc
  let instruction ← decodeRegister word
  let next ← executeRegister state instruction
  return ⟨next, ⟨state.pc, word, next.pc⟩⟩

/-- Successful register-slice execution, labelled by actual retirement observations. -/
@[expose] def registerLTS (memory : ByteMemory) : LTS State Retirement :=
  ⟨fun start observation finish => registerStep memory start = some ⟨finish, observation⟩⟩

/-! ## Algebraic register, alignment, and byte-loading lemmas -/

/-- Two register states with the same PC and pointwise equal backing slots are equal. -/
theorem State.ext {s₁ s₂ : State} (hpc : s₁.pc = s₂.pc)
    (hregs : ∀ r, s₁.regs r = s₂.regs r) : s₁ = s₂ := by
  cases s₁
  cases s₂
  simp only at hpc hregs
  simp only [hpc, funext hregs]

/-- Register `x0` always reads as zero. -/
theorem State.read_zero (state : State) : state.read 0 = 0 := rfl

/-- Writing updates the program counter unconditionally. -/
theorem State.write_pc (state : State) (dst : BitVec 5) (value pc : BitVec 64) :
    (state.write dst value pc).pc = pc := rfl

/-- Writing never alters the backing slot of `x0`. -/
theorem State.write_regs_zero (state : State) (dst : BitVec 5) (value pc : BitVec 64) :
    (state.write dst value pc).regs 0 = state.regs 0 := by
  simp [State.write]

/-- Writing to a nonzero destination updates its backing slot. -/
theorem State.write_regs_of_eq (state : State) {dst register : BitVec 5}
    (same : register = dst) (nonzero : dst ≠ 0) (value pc : BitVec 64) :
    (state.write dst value pc).regs register = value := by
  subst same
  simp [State.write, show register ≠ 0#5 from nonzero]

/-- Writing preserves every other register's backing slot. -/
theorem State.write_regs_of_ne (state : State) {dst register : BitVec 5}
    (distinct : register ≠ dst) (value pc : BitVec 64) :
    (state.write dst value pc).regs register = state.regs register := by
  simp [State.write, distinct]

/-- Writing to `x0` leaves the entire backing register file unchanged. -/
theorem State.write_zero_regs (state : State) (value pc : BitVec 64) :
    (state.write 0 value pc).regs = state.regs := by
  funext r
  by_cases hr : r = 0 <;> simp [State.write, hr]

/-- Reading back a nonzero destination after `State.write` yields the written value. -/
theorem State.read_write_of_eq (state : State) {dst register : BitVec 5}
    (same : register = dst) (nonzero : dst ≠ 0) (value pc : BitVec 64) :
    (state.write dst value pc).read register = value := by
  subst same
  simp [State.read, State.write, show register ≠ 0#5 from nonzero]

/-- Reading a different register after `State.write` is unchanged. -/
theorem State.read_write_of_ne (state : State) {dst register : BitVec 5}
    (distinct : register ≠ dst) (value pc : BitVec 64) :
    (state.write dst value pc).read register = state.read register := by
  simp [State.read, State.write, distinct]

/-- Writing to `x0` preserves every register read. -/
theorem State.read_write_zero (state : State) (value pc : BitVec 64) (register : BitVec 5) :
    (state.write 0 value pc).read register = state.read register := by
  by_cases hr : register = 0
  · simp [State.read, hr]
  · exact state.read_write_of_ne hr value pc

/-- Updating `pc` alone preserves every register read. -/
theorem State.read_with_pc (state : State) (pc : BitVec 64) (register : BitVec 5) :
    ({ state with pc } : State).read register = state.read register := rfl

/-- Stronger alignment implies weaker alignment for dividing moduli. -/
theorem aligned_of_dvd {address : BitVec 64} {m n : ℕ} (hd : m ∣ n)
    (aligned : address.toNat % n = 0) : address.toNat % m = 0 := by
  rw [← Nat.mod_mod_of_dvd address.toNat hd, aligned, Nat.zero_mod]

/-- Adding a multiple of a modulus dividing `2 ^ 64` preserves alignment modulo `m`. -/
theorem aligned_add_of_dvd {base : BitVec 64} {k m : ℕ} (hm : m ∣ 2 ^ 64)
    (aligned : base.toNat % m = 0) (hk : m ∣ k) :
    (base + BitVec.ofNat 64 k).toNat % m = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ hm, Nat.add_mod,
    Nat.mod_mod_of_dvd _ hm, aligned, Nat.mod_eq_zero_of_dvd hk]
  simp

/-- Subtracting a multiple of a modulus dividing `2 ^ 64` preserves alignment modulo `m`. -/
theorem aligned_sub_of_dvd {base : BitVec 64} {k m : ℕ} (hm : m ∣ 2 ^ 64)
    (aligned : base.toNat % m = 0) (hk : m ∣ k) :
    (base - BitVec.ofNat 64 k).toNat % m = 0 := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ hm, Nat.add_mod, aligned,
    Nat.add_zero, Nat.mod_mod]
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_sub hm ((Nat.dvd_mod_iff hm).mpr hk))

/-- Clearing bit zero preserves any even (two-byte-aligned) address. -/
theorem and_not_one_eq_self {address : BitVec 64} (even : address.toNat % 2 = 0) :
    address &&& ~~~(1 : BitVec 64) = address := by
  have zero : address &&& 1#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    simpa using even
  have splitBits := @BitVec.and_or_distrib_left 64 address 1#64 (~~~1#64)
  simpa only [BitVec.ofNat_eq_ofNat, BitVec.or_not_self, BitVec.and_allOnes, zero,
    BitVec.zero_or] using splitBits.symm

/-- A nonzero natural below `2 ^ 64` represents a nonzero 64-bit word. -/
theorem ofNat_ne_zero {n : ℕ} (pos : 0 < n) (bound : n < 2 ^ 64) :
    BitVec.ofNat 64 n ≠ 0 := by
  intro eq
  have h := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound, BitVec.ofNat_eq_ofNat] at h
  omega

/-- A byte sequence `bytes` is mapped verbatim at modular offsets from `base`.
Overlapping read-only views and wraparound across `2 ^ 64` are both permitted. -/
@[expose] def BytesAt (memory : ByteMemory) (base : BitVec 64) (bytes : List (BitVec 8)) : Prop :=
  ∀ i byte, bytes[i]? = some byte → memory (base + BitVec.ofNat 64 i) = some byte

/-- Transport `BytesAt` across memories agreeing on the sequence's byte offsets. -/
theorem BytesAt.congr {first second : ByteMemory} {base : BitVec 64} {bytes : List (BitVec 8)}
    (same : ∀ i < bytes.length,
      first (base + BitVec.ofNat 64 i) = second (base + BitVec.ofNat 64 i)) :
    BytesAt first base bytes ↔ BytesAt second base bytes := by
  constructor <;> intro h i byte hi
  · rw [← same i (List.getElem?_eq_some_iff.mp hi).1]; exact h i byte hi
  · rw [same i (List.getElem?_eq_some_iff.mp hi).1]; exact h i byte hi

/-- Convert a non-wrapping `[base, base + bytes.length)` lookup hypothesis into `BytesAt`. -/
theorem BytesAt.of_range {memory : ByteMemory} {base : BitVec 64} {bytes : List (BitVec 8)}
    (noWrap : base.toNat + bytes.length ≤ 2 ^ 64)
    (loaded : ∀ address : BitVec 64,
      base.toNat ≤ address.toNat → address.toNat < base.toNat + bytes.length →
      memory address = bytes[address.toNat - base.toNat]?) :
    BytesAt memory base bytes := by
  intro i byte hi
  have hlt : i < bytes.length := (List.getElem?_eq_some_iff.mp hi).1
  have hadd : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [loaded _ (by omega) (by omega), hadd, Nat.add_sub_cancel_left, hi]

/-- Instruction fetch depends only on its four byte addresses. -/
theorem fetch32_congr {first second : ByteMemory} (pc : BitVec 64)
    (same : ∀ i < 4, first (pc + BitVec.ofNat 64 i) = second (pc + BitVec.ofNat 64 i)) :
    fetch32 first pc = fetch32 second pc := by
  have b0 : first pc = second pc := by simpa using same 0 (by decide)
  simp only [fetch32, BitVec.ofNat_eq_ofNat, b0, same 1 (by decide), same 2 (by decide),
    same 3 (by decide)]

/-- Fetch a 32-bit little-endian instruction directly from `BytesAt` at offset `offset`. -/
theorem fetch32_of_bytesAt {memory : ByteMemory} {base : BitVec 64} {bytes : List (BitVec 8)}
    (loaded : BytesAt memory base bytes) {offset : ℕ}
    (aligned : (base + BitVec.ofNat 64 offset).toNat % 4 = 0)
    {b0 b1 b2 b3 : BitVec 8}
    (h0 : bytes[offset]? = some b0) (h1 : bytes[offset + 1]? = some b1)
    (h2 : bytes[offset + 2]? = some b2) (h3 : bytes[offset + 3]? = some b3) :
    fetch32 memory (base + BitVec.ofNat 64 offset) = some (b3 ++ b2 ++ b1 ++ b0) := by
  have m0 := loaded offset b0 h0
  have m1 : memory (base + BitVec.ofNat 64 offset + 1) = some b1 := by
    simpa only [BitVec.ofNat_add, BitVec.add_assoc, BitVec.ofNat_eq_ofNat] using
      loaded (offset + 1) b1 h1
  have m2 : memory (base + BitVec.ofNat 64 offset + 2) = some b2 := by
    simpa only [BitVec.ofNat_add, BitVec.add_assoc, BitVec.ofNat_eq_ofNat] using
      loaded (offset + 2) b2 h2
  have m3 : memory (base + BitVec.ofNat 64 offset + 3) = some b3 := by
    simpa only [BitVec.ofNat_add, BitVec.add_assoc, BitVec.ofNat_eq_ofNat] using
      loaded (offset + 3) b3 h3
  simp only [fetch32, aligned, guard, ite_true, pure, bind, Option.bind, m0, m1, m2, m3]

/-- `registerLTS` is deterministic in both label and successor state. -/
theorem registerLTS_uniqueStep (memory : ByteMemory) : LTS.UniqueStep (registerLTS memory) := by
  intro s a b t u h1 h2
  change registerStep memory s = some ⟨t, a⟩ at h1
  change registerStep memory s = some ⟨u, b⟩ at h2
  cases Option.some.inj (h1.symm.trans h2)
  exact ⟨rfl, rfl⟩

/-! ## Per-instruction `registerStep` rules -/

/-- Step rule for a register-register ALU instruction. -/
theorem registerStep_register {memory : ByteMemory} {state : State} {word : BitVec 32}
    {op : RegisterOp} {dst src1 src2 : BitVec 5}
    (hf : fetch32 memory state.pc = some word)
    (hd : decodeRegister word = some (.register op dst src1 src2)) :
    registerStep memory state =
      some ⟨state.write dst (op.eval (state.read src1) (state.read src2)) (state.pc + 4),
        ⟨state.pc, word, state.pc + 4⟩⟩ := by
  simp only [registerStep, hf, hd, executeRegister, bind, Option.bind, pure, State.write_pc]

/-- Step rule for `ADDI`. -/
theorem registerStep_addi {memory : ByteMemory} {state : State} {word : BitVec 32}
    {dst src : BitVec 5} {imm : BitVec 12}
    (hf : fetch32 memory state.pc = some word)
    (hd : decodeRegister word = some (.addi dst src imm)) :
    registerStep memory state =
      some ⟨state.write dst (state.read src + imm.signExtend 64) (state.pc + 4),
        ⟨state.pc, word, state.pc + 4⟩⟩ := by
  simp [registerStep, hf, hd, executeRegister, State.write]

/-- Step rule for `JAL`. -/
theorem registerStep_jal {memory : ByteMemory} {state : State} {word : BitVec 32}
    {dst : BitVec 5} {imm : BitVec 21}
    (hf : fetch32 memory state.pc = some word)
    (hd : decodeRegister word = some (.jal dst imm))
    (halign : (state.pc + imm.signExtend 64).toNat % 4 = 0) :
    registerStep memory state =
      some ⟨state.write dst (state.pc + 4) (state.pc + imm.signExtend 64),
        ⟨state.pc, word, state.pc + imm.signExtend 64⟩⟩ := by
  simp only [registerStep, hf, hd, executeRegister, halign, guard, ite_true, bind, Option.bind,
    pure, State.write_pc]

/-- Step rule for `JALR`. -/
theorem registerStep_jalr {memory : ByteMemory} {state : State} {word : BitVec 32}
    {dst src : BitVec 5} {imm : BitVec 12}
    (hf : fetch32 memory state.pc = some word)
    (hd : decodeRegister word = some (.jalr dst src imm))
    (halign : ((state.read src + imm.signExtend 64) &&& ~~~(1 : BitVec 64)).toNat % 4 = 0) :
    registerStep memory state =
      some ⟨state.write dst (state.pc + 4)
          ((state.read src + imm.signExtend 64) &&& ~~~(1 : BitVec 64)),
        ⟨state.pc, word, (state.read src + imm.signExtend 64) &&& ~~~(1 : BitVec 64)⟩⟩ := by
  simp only [registerStep, hf, hd, executeRegister, halign, guard, ite_true, bind, Option.bind,
    pure, State.write_pc]

/-- Step rule for a taken `BEQ`. -/
theorem registerStep_beq_true {memory : ByteMemory} {state : State} {word : BitVec 32}
    {src1 src2 : BitVec 5} {imm : BitVec 13}
    (hf : fetch32 memory state.pc = some word)
    (hd : decodeRegister word = some (.beq src1 src2 imm))
    (heq : state.read src1 = state.read src2)
    (halign : (state.pc + imm.signExtend 64).toNat % 4 = 0) :
    registerStep memory state =
      some ⟨{ state with pc := state.pc + imm.signExtend 64 },
        ⟨state.pc, word, state.pc + imm.signExtend 64⟩⟩ := by
  simp only [registerStep, hf, hd, executeRegister, heq, halign, guard, ite_true, bind,
    Option.bind, pure]

/-- Step rule for an untaken `BEQ`. -/
theorem registerStep_beq_false {memory : ByteMemory} {state : State} {word : BitVec 32}
    {src1 src2 : BitVec 5} {imm : BitVec 13}
    (hf : fetch32 memory state.pc = some word)
    (hd : decodeRegister word = some (.beq src1 src2 imm))
    (hne : state.read src1 ≠ state.read src2) :
    registerStep memory state =
      some ⟨{ state with pc := state.pc + 4 }, ⟨state.pc, word, state.pc + 4⟩⟩ := by
  simp [registerStep, hf, hd, executeRegister, hne]

end Cslib.RISCV.RV64I
