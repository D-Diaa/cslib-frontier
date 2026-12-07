/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.RISCV.RV64I.Memory
public import CslibFrontier.Computability.Program.Blocks

/-!
# Encoding RV64I instructions

`RegisterInstruction.encode` and `MemoryInstruction.encode` encode the full local RV64I slice
(register-register ALU ops, `ADDI`, `JALR`, `JAL`, `BEQ`, `LD`, and `SD`), rejecting `JAL`/`BEQ`
offsets whose implicit low zero bit is set. `RegisterInstruction.encodeData` restricts to
non-control data instructions so straight-line execution guarantees `nextPc = pc + 4`.
`instructionBytes` lays out 32-bit words in little-endian order, four bytes per instruction.

These roundtrip theorems are original properties of the local instruction semantics, not a
correspondence with generated Sail (which remains tracked in #11884).

## Main results

* `decodeRegister_encode`: every encoded `RegisterInstruction` roundtrips through `decodeRegister`.
* `decodeMemory_encode`: every encoded `MemoryInstruction` roundtrips through `decodeMemory`.
* `decode_encodeData`: specialization to non-control data instructions.
* `fetch_instructionBytes`: fetching at `base + 4 * index` from loaded `instructionBytes` yields
  `words[index]?`.
-/

public section

namespace Cslib.RISCV.RV64I

/-- Encode any supported register or control instruction. `JAL` and `BEQ` require bit 0 of the
encoded offset to be zero, matching the implicit low bit restored by `decodeRegister`. -/
@[expose] def RegisterInstruction.encode : RegisterInstruction → Option (BitVec 32)
  | .register op dst src1 src2 =>
    let funct7 : BitVec 7 := if op = .sub then 0x20 else 0
    let funct3 : BitVec 3 := match op with
      | .add | .sub => 0
      | .xor => 4
      | .and => 7
    some (funct7 ++ src2 ++ src1 ++ funct3 ++ dst ++ 0x33#7)
  | .addi dst src immediate => some (immediate ++ src ++ 0#3 ++ dst ++ 0x13#7)
  | .jalr dst src immediate => some (immediate ++ src ++ 0#3 ++ dst ++ 0x67#7)
  | .jal dst immediate =>
    if immediate.extractLsb' 0 1 = 0#1 then
      some (immediate.extractLsb' 20 1 ++ immediate.extractLsb' 1 10 ++
        immediate.extractLsb' 11 1 ++ immediate.extractLsb' 12 8 ++ dst ++ 0x6f#7)
    else none
  | .beq src1 src2 immediate =>
    if immediate.extractLsb' 0 1 = 0#1 then
      some (immediate.extractLsb' 12 1 ++ immediate.extractLsb' 5 6 ++
        src2 ++ src1 ++ 0#3 ++ immediate.extractLsb' 1 4 ++
        immediate.extractLsb' 11 1 ++ 0x63#7)
    else none

/-- Encode register-register arithmetic/logic and ADDI, rejecting control instructions. -/
@[expose] def RegisterInstruction.encodeData : RegisterInstruction → Option (BitVec 32)
  | i@(.register ..) | i@(.addi ..) => i.encode
  | .jalr .. | .jal .. | .beq .. => none

/-- Encode any instruction in the shared byte-memory RV64I slice, including `LD` and `SD`. -/
@[expose] def MemoryInstruction.encode : MemoryInstruction → Option (BitVec 32)
  | .register instruction => instruction.encode
  | .ld dst base immediate => some (immediate ++ base ++ 3#3 ++ dst ++ 0x03#7)
  | .sd src base immediate =>
    some (immediate.extractLsb' 5 7 ++ src ++ base ++ 3#3 ++
      immediate.extractLsb' 0 5 ++ 0x23#7)

/-- Every successfully encoded register/control instruction decodes to the original instruction. -/
theorem decodeRegister_encode {instruction : RegisterInstruction} {word : BitVec 32}
    (encoded : instruction.encode = some word) : decodeRegister word = some instruction := by
  cases instruction with
  | register op dst src1 src2 =>
    cases op <;> simp only [RegisterInstruction.encode, reduceCtorEq, ↓reduceIte,
      Option.some.injEq] at encoded <;> subst word <;>
      simp [decodeRegister,
        BitVec.extractLsb'_append_eq_ite (v := 25) (w := 7),
        BitVec.extractLsb'_append_eq_ite (v := 20) (w := 5),
        BitVec.extractLsb'_append_eq_ite (v := 17) (w := 3),
        BitVec.extractLsb'_append_eq_ite (v := 12) (w := 5),
        BitVec.extractLsb'_append_eq_ite (v := 7) (w := 5)]
  | addi dst src immediate | jalr dst src immediate =>
    simp only [RegisterInstruction.encode, Option.some.injEq] at encoded
    subst word
    simp [decodeRegister,
      BitVec.extractLsb'_append_eq_ite (v := 25) (w := 7),
      BitVec.extractLsb'_append_eq_ite (v := 20) (w := 5),
      BitVec.extractLsb'_append_eq_ite (v := 17) (w := 3),
      BitVec.extractLsb'_append_eq_ite (v := 12) (w := 5)]
  | jal dst immediate =>
    simp only [RegisterInstruction.encode] at encoded
    split at encoded
    · rename_i hlow
      simp only [Option.some.injEq] at encoded
      subst word
      simp only [decodeRegister,
        BitVec.extractLsb'_append_eq_ite (v := 25) (w := 7),
        BitVec.extractLsb'_append_eq_ite (v := 20) (w := 5),
        BitVec.extractLsb'_append_eq_ite (v := 12) (w := 8),
        BitVec.extractLsb'_append_eq_ite (v := 11) (w := 1),
        BitVec.extractLsb'_append_eq_ite (v := 1) (w := 10)]
      simp only [Nat.reduceLeDiff, Nat.reduceAdd, Nat.reduceLT, ↓reduceDIte, ↓reduceIte,
        Nat.reduceSub, BitVec.extractLsb'_eq_self, BitVec.reduceEq, decide_false,
        Bool.false_and, Bool.false_eq_true, Option.some.injEq,
        RegisterInstruction.jal.injEq, true_and]
      rw [← hlow]
      repeat rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
      exact BitVec.extractLsb'_eq_self
    · cases encoded
  | beq src1 src2 immediate =>
    simp only [RegisterInstruction.encode] at encoded
    split at encoded
    · rename_i hlow
      simp only [Option.some.injEq] at encoded
      subst word
      simp only [decodeRegister,
        BitVec.extractLsb'_append_eq_ite (v := 25) (w := 7),
        BitVec.extractLsb'_append_eq_ite (v := 24) (w := 1),
        BitVec.extractLsb'_append_eq_ite (v := 20) (w := 4),
        BitVec.extractLsb'_append_eq_ite (v := 17) (w := 3),
        BitVec.extractLsb'_append_eq_ite (v := 12) (w := 5),
        BitVec.extractLsb'_append_eq_ite (v := 7) (w := 5),
        BitVec.extractLsb'_append_eq_ite (v := 1) (w := 6)]
      simp only [Nat.reduceLeDiff, Nat.reduceAdd, Nat.reduceLT, ↓reduceDIte, ↓reduceIte,
        Nat.reduceSub, BitVec.extractLsb'_eq_self, BitVec.reduceEq, decide_false,
        decide_true, Bool.false_and, Bool.true_and, Bool.false_eq_true, Option.some.injEq,
        RegisterInstruction.beq.injEq, true_and]
      rw [← hlow]
      repeat rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
      exact BitVec.extractLsb'_eq_self
    · cases encoded

/-- Every successfully encoded data instruction decodes to the original instruction. -/
theorem decode_encodeData {instruction : RegisterInstruction} {word : BitVec 32}
    (encoded : instruction.encodeData = some word) : decodeRegister word = some instruction := by
  cases instruction with
  | register | addi => exact decodeRegister_encode encoded
  | jalr | jal | beq => cases encoded

/-- Every successfully encoded memory-slice instruction decodes to the original instruction. -/
theorem decodeMemory_encode {instruction : MemoryInstruction} {word : BitVec 32}
    (encoded : instruction.encode = some word) : decodeMemory word = some instruction := by
  cases instruction with
  | register instr =>
    exact decodeMemory_of_decodeRegister (decodeRegister_encode encoded)
  | ld dst base immediate =>
    simp only [MemoryInstruction.encode, Option.some.injEq] at encoded
    subst word
    simp [decodeMemory, decodeRegister,
      BitVec.extractLsb'_append_eq_ite (v := 25) (w := 7),
      BitVec.extractLsb'_append_eq_ite (v := 20) (w := 5),
      BitVec.extractLsb'_append_eq_ite (v := 17) (w := 3),
      BitVec.extractLsb'_append_eq_ite (v := 12) (w := 5)]
  | sd src base immediate =>
    simp only [MemoryInstruction.encode, Option.some.injEq] at encoded
    subst word
    simp only [decodeMemory, decodeRegister,
      BitVec.extractLsb'_append_eq_ite (v := 25) (w := 7),
      BitVec.extractLsb'_append_eq_ite (v := 20) (w := 5),
      BitVec.extractLsb'_append_eq_ite (v := 17) (w := 3),
      BitVec.extractLsb'_append_eq_ite (v := 12) (w := 5),
      BitVec.extractLsb'_append_eq_ite (v := 7) (w := 5)]
    simp only [Nat.reduceLeDiff, Nat.reduceAdd, Nat.reduceLT, ↓reduceDIte, ↓reduceIte,
      Nat.reduceSub, BitVec.extractLsb'_eq_self, BitVec.reduceEq, decide_false,
      decide_true, Bool.false_and, Bool.true_and, Bool.false_eq_true, Option.some.injEq,
      MemoryInstruction.sd.injEq, true_and]
    rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
    exact BitVec.extractLsb'_eq_self

/-- Four little-endian bytes per instruction word, in program order. -/
@[expose] def instructionBytes (words : List (BitVec 32)) : List (BitVec 8) :=
  Program.compileBlocks (fun _ word =>
    [word.extractLsb' 0 8, word.extractLsb' 8 8,
      word.extractLsb' 16 8, word.extractLsb' 24 8]) 0 words

/-- Fetch an instruction from its loaded little-endian bytes. Addresses are modular, so
the image may cross the end of the address space when the stated byte equalities hold. -/
theorem fetch_instructionBytes {memory : ByteMemory} {base : BitVec 64}
    {words : List (BitVec 32)} {index : ℕ} {word : BitVec 32}
    (loaded : BytesAt memory base (instructionBytes words))
    (aligned : base.toNat % 4 = 0) (atIndex : words[index]? = some word) :
    fetch32 memory (base + BitVec.ofNat 64 (4 * index)) = some word := by
  have byteAt (i : ℕ) (hi : i < 4) :
      memory (base + BitVec.ofNat 64 (4 * index + i)) =
        some (word.extractLsb' (8 * i) 8) := by
    apply loaded
    apply Program.getElem?_compileBlocks (k := 4) (start := 0)
      (fun _ _ _ => rfl) atIndex
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by lia) with rfl | rfl | rfl | rfl <;> rfl
  have alignedIndex : (base + BitVec.ofNat 64 (4 * index)).toNat % 4 = 0 :=
    aligned_add_of_dvd (by decide) aligned (Nat.dvd_mul_right 4 index)
  simp only [BitVec.ofNat_add, ← BitVec.add_assoc] at byteAt
  have byte0 : memory (base + BitVec.ofNat 64 (4 * index)) =
      some (word.extractLsb' 0 8) := by simpa using byteAt 0 (by decide)
  simp only [fetch32, alignedIndex, guard, ite_true, pure, bind, Option.bind,
    BitVec.ofNat_eq_ofNat, byte0, byteAt 1 (by decide), byteAt 2 (by decide),
    byteAt 3 (by decide), Nat.reduceMul]
  congr 1
  repeat rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  exact BitVec.extractLsb'_eq_self

end Cslib.RISCV.RV64I
