/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.RISCV.RV64I.SymbolicExec
import CslibFrontier.Computability.Machines.RISCV.RV64I.TimerSwitch

/-!
# Tests for RV64I symbolic execution, encoding, and framing

Exercises `rv64_step`, `rv64_exec`, `rv64_call`, `rv64_simp`, `rv64_regs`, `rv64_keep`, and
`rv64_addr` across both `registerLTS` and `memoryLTS`, including:

* Instruction stepping (`ADD`, `XOR`, `ADDI`, `JAL`, `JALR`, `BEQ` taken/untaken/auto-split/`-split`
  with `.pos`/`.neg` tags, `LD`, `SD`, and `x0` write suppression).
* Rejection of odd `JAL`/`BEQ` immediates in `RegisterInstruction.encode` and
  `MemoryInstruction.encode`.
* Symbolic relocatable `BytesAt mem base (instructionBytes words)` stepping (for `#11892`).
* Modular address-space wraparound (`0xfffffffffffffffc → 0`).
* Symmetric stack save/restore readback (both offset orders), negative control for overlapping
  reads, generalized quantified code-separation peeling, and overlapping read-only views.
* End-to-end `#11883`/`#11889` scheduler frame transport:
  `TimerSwitch.Config.memory_eqOn_of_no_store` → `StaticPageMap.view_eqOn` → `rv64_keep`.
* Regression tests: multi-goal preservation (`focus`), `rv64_exec 0`, `(until := startPc)`,
  0-step `LTS.MTr s [] s`, `rv64_regs [h]` with `subst` + `OfNat` literal, `OfNat` local
  `read64`/`fetch32` hypotheses, `.proj` `State.regs` lookup, and `fail_if_success` diagnostics.
-/

set_option linter.privateModule false

open Cslib Cslib.RISCV.RV64I

/-! ## Encoding boundaries -/

example : RegisterInstruction.encode (.jal 1 1) = none ∧
    RegisterInstruction.encode (.beq 1 2 3) = none ∧
    MemoryInstruction.encode (.register (.jal 0 5)) = none ∧
    MemoryInstruction.encode (.register (.beq 2 3 7)) = none := by decide

/-! ## `rv64_addr`, `rv64_simp`, and `rv64_regs` -/

example (a b : BitVec 64) (h : a.toNat % 16 = 0) (hb : b.toNat % 2 = 0) :
    (a + 24#64).toNat % 8 = 0 ∧ (a - 32#64).toNat % 8 = 0 ∧
    (a &&& ~~~1#64) = a ∧ (b &&& ~~~1#64) = b := by
  refine ⟨by rv64_addr, by rv64_addr, by rv64_addr, by rv64_addr⟩

-- Pre-simproc `.continue` still simplifies subterms on miss (e.g. `s.read 8` inside `read64`).
example (m : ByteMemory) (s : State) (a b v : BitVec 64) (h : s.read 8 = b) :
    read64 (write64 m a v) (s.read 8) = read64 (write64 m a v) b := by
  rv64_simp [h]

-- `x0` reads zero while `regs 0` is preserved across writes (including `.proj` on `State.regs`).
set_option linter.style.numericProjections false in
example (s : State) (v w pc₁ pc₂ : BitVec 64) :
    ((s.write 0 v pc₁).write 5 w pc₂).read 0 = 0 ∧
    ((s.write 0 v pc₁).write 5 w pc₂).regs 0 = s.regs 0 ∧
    ((s.write 0 v pc₁).write 5 w pc₂).2 5 = w ∧
    ((s.write 0 v pc₁).write 5 w pc₂).read 5 = w := by
  refine ⟨by rv64_simp, by rv64_simp, by rv64_simp, by rv64_simp⟩

-- `rv64_simp [← h]` normalizes `OfNat` `BitVec` literals in reversed hints.
example (s : State) (v : BitVec 64) (h : s.read 8 = v) :
    v = s.read 8#5 := by
  rv64_simp [← h]

-- `rv64_regs` handles restored callee-saved registers and full `State` equality.
example (s : State) (tmp : BitVec 64) :
    ((s.write 8 tmp 4).write 8 (s.read 8) s.pc) = s := by
  rv64_regs

example (s : State) (v1 v2 : BitVec 64) :
    ∀ r, r ≠ 10 → r ≠ 11 → ((s.write 10 v1 4).write 11 v2 8).read r = s.read r := by
  rv64_regs

-- Regression: `rv64_regs [h]` where `h` mentions split `r` and an `OfNat` `BitVec` literal.
example (s : State) (r : BitVec 5) (h : r = 8 → s.read r = 0x42) :
    (s.write 8 0x42 4).read r = s.read r := by
  rv64_regs [h]

-- Negative control: overlapping `read64` at `base + 4` must NOT bypass `write64` at `base`.
example (m : ByteMemory) (base v : BitVec 64) (r : Option (BitVec 64))
    (h : read64 (write64 m base v) (base + 4#64) = r) :
    read64 (write64 m base v) (base + 4#64) = r := by
  fail_if_success rv64_simp
  exact h

/-! ## Symmetric `read64` / `write64` readback (both offset orders) -/

example (m : ByteMemory) (base a b c : BitVec 64) :
    let mLowFirst := write64 (write64 (write64 m base a) (base + 8#64) b) (base + 16#64) c
    let mHighFirst := write64 (write64 (write64 m (base + 16#64) c) (base + 8#64) b) base a
    read64 mLowFirst base = some a ∧
    read64 mLowFirst (base + 8#64) = some b ∧
    read64 mLowFirst (base + 16#64) = some c ∧
    read64 mHighFirst base = some a ∧
    read64 mHighFirst (base + 8#64) = some b ∧
    read64 mHighFirst (base + 16#64) = some c := by
  refine ⟨by rv64_simp, by rv64_simp, by rv64_simp,
          by rv64_simp, by rv64_simp, by rv64_simp⟩

/-! ## Symbolic relocatable `instructionBytes` stepping (`#11892` compiler shape) -/

example (mem : ByteMemory) (writable : BitVec 64 → Bool) (base ptr val : BitVec 64)
    (w0 w1 w2 w3 : BitVec 32) (regs : State)
    (hloaded : BytesAt mem base (instructionBytes [w0, w1, w2, w3]))
    (hbase : base.toNat % 4 = 0)
    (h0 : MemoryInstruction.encode (.ld 10 8 0) = some w0)
    (h1 : MemoryInstruction.encode (.register (.addi 10 10 5)) = some w1)
    (h2 : MemoryInstruction.encode (.sd 10 8 0) = some w2)
    (h3 : MemoryInstruction.encode (.register (.register .xor 11 10 10)) = some w3)
    (hpc : regs.pc = base)
    (hptr : regs.read 8 = ptr)
    (hptrAlign : ptr.toNat % 8 = 0)
    (hval : read64 mem ptr = some val)
    (hmap : ∀ i < 8, (mem (ptr + BitVec.ofNat 64 i)).isSome = true)
    (hwr : ∀ i < 8, writable (ptr + BitVec.ofNat 64 i) = true)
    (hsep1 : 8 ≤ (base + 12#64 - ptr).toNat)
    (hsep2 : 4 ≤ (ptr - (base + 12#64)).toNat) :
    LTS.AngelicWP (memoryLTS writable) ⟨regs, mem⟩ fun finish obs =>
      finish.registers.pc = base + 16#64 ∧
      finish.registers.read 10 = val + 5#64 ∧
      finish.registers.read 11 = 0 ∧
      read64 finish.memory ptr = some (val + 5#64) ∧
      obs.length = 4 := by
  rv64_exec 4 [hpc, hptr]
  refine .refl ⟨by rv64_simp, by rv64_simp, by rv64_simp [BitVec.xor_self],
    by rv64_simp, rfl⟩

-- Regression: `OfNat.ofNat` (no `#64`) local `fetch32` / `read64` hypotheses, plus 1-condition
-- quantified code-separation peeling over `write64`.
example (mem : ByteMemory) (wSd wLd : BitVec 32) (base val : BitVec 64) (s : State)
    (hf0 : fetch32 mem 0x1000 = some wSd)
    (hf1 : fetch32 mem (0x1000 + 4) = some wLd)
    (hd0 : MemoryInstruction.encode (.sd 10 8 0) = some wSd)
    (hd1 : MemoryInstruction.encode (.ld 11 8 8) = some wLd)
    (hpc : s.pc = 0x1000) (hb : s.read 8 = base) (hv : s.read 10 = val)
    (halign : base.toNat % 8 = 0)
    (hread : read64 mem (base + 8) = some 0x99)
    (hmap : ∀ i < 16, (mem (base + BitVec.ofNat 64 i)).isSome = true)
    (hsep : ∀ pos, pos ∈ byteRange 0x1000#64 8 → 16 ≤ (pos - base).toNat) :
    LTS.AngelicWP (memoryLTS fun _ => true) ⟨s, mem⟩ fun finish _ =>
      finish.registers.read 11 = 0x99#64 := by
  rv64_exec 2 [hpc, hb, hv]
  exact .refl (by rv64_simp)

/-! ## `registerLTS` straight-line, wraparound, and `BEQ` auto-split vs `-split` -/

example (mem : ByteMemory) (w0 w1 : BitVec 32) (s : State)
    (hloaded : BytesAt mem 0xfffffffffffffffc#64 (instructionBytes [w0, w1]))
    (h0 : RegisterInstruction.encode (.addi 1 0 0xfff) = some w0)
    (h1 : RegisterInstruction.encode (.addi 2 1 1) = some w1)
    (hpc : s.pc = 0xfffffffffffffffc#64) :
    ∃ finish, (registerLTS mem).MTr s
      [⟨0xfffffffffffffffc#64, w0, 0#64⟩, ⟨0#64, w1, 4#64⟩] finish ∧
      finish.read 1 = 0xffffffffffffffff#64 ∧
      finish.read 2 = 0#64 ∧
      finish.pc = 4#64 := by
  rv64_exec 2 [hpc]
  exact .refl ⟨rfl, by rv64_simp, by rv64_simp, by rv64_simp⟩

-- Auto-split on an undecided `BEQ` (with `.pos`/`.neg` goal tags), plus `-split` negative check.
example (mem : ByteMemory) (wBeq wAdd : BitVec 32) (s : State) (x y : BitVec 64)
    (hf0 : fetch32 mem 0x1000#64 = some wBeq)
    (hf1 : fetch32 mem 0x1004#64 = some wAdd)
    (hd0 : RegisterInstruction.encode (.beq 10 11 8) = some wBeq)
    (hd1 : RegisterInstruction.encode (.addi 12 0 1) = some wAdd)
    (hpc : s.pc = 0x1000#64) (hx : s.read 10 = x) (hy : s.read 11 = y) :
    LTS.AngelicWP (registerLTS mem) s fun finish _ =>
      if x = y then finish.pc = 0x1008#64 else finish.pc = 0x1008#64 ∧ finish.read 12 = 1#64 := by
  fail_if_success rv64_step -split [hpc, hx, hy]
  rv64_step [hpc, hx, hy]
  case pos =>
    refine .refl ?_
    split_ifs
    rfl
  case neg =>
    rv64_step [hx, hy]
    refine .refl ?_
    split_ifs
    exact ⟨rfl, by rv64_simp⟩

-- Distinct mapped/writable lengths (`4096` vs `16`) and `writable = fun _ => true`.
example (mem : ByteMemory) (writable : BitVec 64 → Bool) (w : BitVec 32)
    (base val : BitVec 64) (s : State)
    (hf : fetch32 mem 0x1000#64 = some w)
    (hd : MemoryInstruction.encode (.sd 10 8 8) = some w)
    (hpc : s.pc = 0x1000#64) (hb : s.read 8 = base) (hv : s.read 10 = val)
    (halign : base.toNat % 8 = 0)
    (hmap : ∀ i < 4096, (mem (base + BitVec.ofNat 64 i)).isSome = true)
    (hwr : ∀ i < 16, writable (base + BitVec.ofNat 64 i) = true) :
    LTS.AngelicWP (memoryLTS writable) ⟨s, mem⟩ fun finish _ =>
      read64 finish.memory (base + 8#64) = some val := by
  rv64_step [hpc, hb, hv]
  exact .refl (by rv64_simp)

example (mem : ByteMemory) (w : BitVec 32) (base val : BitVec 64) (s : State)
    (hf : fetch32 mem 0x1000#64 = some w)
    (hd : MemoryInstruction.encode (.sd 10 8 0) = some w)
    (hpc : s.pc = 0x1000#64) (hb : s.read 8 = base) (hv : s.read 10 = val)
    (halign : base.toNat % 8 = 0)
    (hmap : ∀ i < 8, (mem (base + BitVec.ofNat 64 i)).isSome = true) :
    LTS.AngelicWP (memoryLTS fun _ => true) ⟨s, mem⟩ fun finish _ =>
      read64 finish.memory base = some val := by
  rv64_step [hpc, hb, hv]
  exact .refl (by rv64_simp)

-- Symmetric `BEQ` context hypotheses (`y = x`, `y ≠ x`, and normalized `s.read 10 = s.read 11`).
example (mem : ByteMemory) (wBeq : BitVec 32) (s : State) (x y : BitVec 64)
    (hf : fetch32 mem 0x1000#64 = some wBeq)
    (hd : RegisterInstruction.encode (.beq 10 11 8) = some wBeq)
    (hpc : s.pc = 0x1000#64) (hx : s.read 10 = x) (hy : s.read 11 = y) (heq : y = x) :
    LTS.AngelicWP (registerLTS mem) s fun finish _ => finish.pc = 0x1008#64 := by
  rv64_step -split [hpc, hx, hy]
  exact .refl rfl

example (mem : ByteMemory) (wBeq : BitVec 32) (s : State) (x y : BitVec 64)
    (hf : fetch32 mem 0x1000#64 = some wBeq)
    (hd : RegisterInstruction.encode (.beq 10 11 8) = some wBeq)
    (hpc : s.pc = 0x1000#64) (hx : s.read 10 = x) (hy : s.read 11 = y) (hne : y ≠ x) :
    LTS.AngelicWP (registerLTS mem) s fun finish _ => finish.pc = 0x1004#64 := by
  rv64_step -split [hpc, hx, hy]
  exact .refl rfl

example (mem : ByteMemory) (wBeq : BitVec 32) (s : State) (x y : BitVec 64)
    (hf : fetch32 mem 0x1000#64 = some wBeq)
    (hd : RegisterInstruction.encode (.beq 10 11 8) = some wBeq)
    (hpc : s.pc = 0x1000#64) (hx : s.read 10 = x) (hy : s.read 11 = y)
    (heq : s.read 10 = s.read 11) :
    LTS.AngelicWP (registerLTS mem) s fun finish _ => finish.pc = 0x1008#64 := by
  rv64_step -split [hpc, hx, hy]
  exact .refl rfl

/-! ## `rv64_exec 0`, `(until := startPc)`, 0-step `MTr`, and multi-goal preservation -/

set_option linter.unusedTactic false in
example (mem : ByteMemory) (w : BitVec 32) (s : State)
    (_hf : fetch32 mem 0x1000#64 = some w)
    (_hd : RegisterInstruction.encode (.addi 1 0 1) = some w)
    (_hpc : s.pc = 0x1000#64) :
    LTS.AngelicWP (registerLTS mem) s fun finish obs =>
      finish = s ∧ obs = [] := by
  rv64_exec 0 [_hpc]
  rv64_exec (until := 0x1000#64) [_hpc]
  exact .refl ⟨rfl, rfl⟩

example (mem : ByteMemory) (s : State) : (registerLTS mem).MTr s [] s := by
  rv64_exec

-- Multi-goal focus: `rv64_step`, `rv64_exec`, and `rv64_regs` never drop sibling goals.
set_option linter.style.multiGoal false in
example (mem : ByteMemory) (w : BitVec 32) (s : State) (P : Prop) (hp : P)
    (hf : fetch32 mem 0x1000#64 = some w)
    (hd : RegisterInstruction.encode (.addi 1 0 7) = some w)
    (hpc : s.pc = 0x1000#64) :
    (LTS.AngelicWP (registerLTS mem) s fun finish _ => finish.read 1 = 7#64) ∧
    (LTS.AngelicWP (registerLTS mem) s fun finish _ => finish.pc = 0x1004#64) ∧
    ((s.write 8 1 4).write 8 (s.read 8) s.pc = s) ∧ P := by
  constructor
  rv64_step [hpc]
  exact .refl (by rv64_simp)
  constructor
  rv64_exec 1 [hpc]
  exact .refl (by rv64_simp)
  constructor
  rv64_regs
  exact hp

/-! ## `rv64_call` composing a callee specification onto `AngelicWP` -/

private theorem addHelperSpec (mem : ByteMemory) (writable : BitVec 64 → Bool)
    (wAdd wRet : BitVec 32) (regs : State) (a b retAddr : BitVec 64)
    (hf0 : fetch32 mem 0x2000#64 = some wAdd)
    (hf1 : fetch32 mem 0x2004#64 = some wRet)
    (hd0 : MemoryInstruction.encode (.register (.register .add 10 10 11)) = some wAdd)
    (hd1 : MemoryInstruction.encode (.register (.jalr 0 1 0)) = some wRet)
    (hpc : regs.pc = 0x2000#64) (ha : regs.read 10 = a) (hb : regs.read 11 = b)
    (hret : regs.read 1 = retAddr) (halign : retAddr.toNat % 4 = 0) :
    LTS.AngelicWP (memoryLTS writable) ⟨regs, mem⟩ fun finish obs =>
      finish.memory = mem ∧ finish.registers.pc = retAddr ∧
      finish.registers.read 10 = a + b ∧ obs.length = 2 := by
  rv64_exec 2 [hpc, ha, hb, hret]
  exact .refl ⟨rfl, by rv64_simp, by rv64_simp, rfl⟩

set_option linter.style.multiGoal false in
example (mem : ByteMemory) (writable : BitVec 64 → Bool)
    (wJal wAdd wRet : BitVec 32) (regs : State) (a b : BitVec 64) (P : Prop) (hp : P)
    (hfCall : fetch32 mem 0x1000#64 = some wJal)
    (hf0 : fetch32 mem 0x2000#64 = some wAdd)
    (hf1 : fetch32 mem 0x2004#64 = some wRet)
    (hdCall : MemoryInstruction.encode (.register (.jal 1 0x1000)) = some wJal)
    (hd0 : MemoryInstruction.encode (.register (.register .add 10 10 11)) = some wAdd)
    (hd1 : MemoryInstruction.encode (.register (.jalr 0 1 0)) = some wRet)
    (hpc : regs.pc = 0x1000#64) (ha : regs.read 10 = a) (hb : regs.read 11 = b) :
    (LTS.AngelicWP (memoryLTS writable) ⟨regs, mem⟩ fun finish obs =>
      finish.registers.pc = 0x1004#64 ∧ finish.registers.read 10 = a + b ∧ obs.length = 3) ∧ P := by
  constructor
  rv64_step [hpc, ha, hb]
  rv64_call addHelperSpec mem writable wAdd wRet _ a b 0x1004#64 hf0 hf1 hd0 hd1
    ?_ ?_ ?_ ?_ ?_ with [ha, hb]
  rintro finish obs ⟨_, hpc', hres', hlen'⟩
  exact .refl ⟨hpc', hres', by rv64_simp [hlen']⟩
  exact hp

/-! ## `rv64_keep` with overlapping read-only views and `#11883`/`#11889` scheduler transport -/

-- Overlapping code and read-only word array both survive a disjoint store via `rv64_keep`.
example (mem : ByteMemory) (codeBytes : List (BitVec 8)) (words : List (BitVec 64))
    (base stack val : BitVec 64)
    (hcode : BytesAt mem base codeBytes)
    (hwords : WordsAt mem base words)
    (hsepCode : ∀ i < codeBytes.length, 8 ≤ (base + BitVec.ofNat 64 i - stack).toNat)
    (hsepWords : ∀ i < 8 * words.length, 8 ≤ (base + BitVec.ofNat 64 i - stack).toNat) :
    BytesAt (write64 mem stack val) base codeBytes ∧
    WordsAt (write64 mem stack val) base words := by
  have hframe := write64_eqOn mem stack val
  refine ⟨?_, ?_⟩
  · rv64_keep hcode using hframe with [hsepCode]
  · rv64_keep hwords using hframe with [hsepWords]

-- End-to-end `#11883`/`#11889` frame transport:
-- `TimerSwitch.Config.memory_eqOn_of_no_store` → `StaticPageMap.view_eqOn` → `rv64_keep`.
example (config : TimerSwitch.Config) (owner : BitVec 64 → Option TimerSwitch.Process)
    (p : TimerSwitch.Process) {start finish : TimerSwitch.State}
    {trace : List TimerSwitch.Event}
    (owned : config.OwnsWrites owner)
    (run : config.lts.MTr start trace finish)
    (noStore : ∀ obs address value, .user p obs ∈ trace →
      obs.access ≠ some (.store64 address value))
    (vBase : BitVec 64) (codeBytes : List (BitVec 8)) (words : List (BitVec 64))
    (P : ByteMemory → Prop) (hdep : DependsOn P (byteRange vBase codeBytes.length))
    (hmapsCode : ∀ v ∈ byteRange vBase codeBytes.length,
      ∀ phys, (config.maps p).translate v = some phys → owner phys = some p)
    (hmapsWords : ∀ v ∈ byteRange vBase (8 * words.length),
      ∀ phys, (config.maps p).translate v = some phys → owner phys = some p)
    (hcode : BytesAt ((config.maps p).view start.memory) vBase codeBytes)
    (hwords : WordsAt ((config.maps p).view start.memory) vBase words)
    (hP : P ((config.maps p).view start.memory)) :
    BytesAt ((config.maps p).view finish.memory) vBase codeBytes ∧
    WordsAt ((config.maps p).view finish.memory) vBase words ∧
    P ((config.maps p).view finish.memory) := by
  have hphys := config.memory_eqOn_of_no_store owned run p noStore
  have hviewCode := (config.maps p).view_eqOn hphys hmapsCode
  have hviewWords := ((config.maps p).view_eqOn hphys hmapsWords).symm
  refine ⟨?_, ?_, ?_⟩
  · rv64_keep hcode using hviewCode
  · rv64_keep hwords using hviewWords
  · rv64_keep hP using hviewCode with [hdep]

/-! ## Failure diagnostics (`fail_if_success`) -/

-- Missing instruction fetch fails cleanly.
example (mem : ByteMemory) (s : State) (_hpc : s.pc = 0x1000#64) :
    LTS.AngelicWP (registerLTS mem) s fun _ _ => True := by
  fail_if_success rv64_step [_hpc]
  exact .refl trivial

-- Misaligned LD fails cleanly.
example (mem : ByteMemory) (writable : BitVec 64 → Bool) (w : BitVec 32) (s : State)
    (_hf : fetch32 mem 0x1000#64 = some w)
    (_hd : MemoryInstruction.encode (.ld 10 8 0) = some w)
    (_hpc : s.pc = 0x1000#64) (_hptr : s.read 8 = 0x2004#64) :
    LTS.AngelicWP (memoryLTS writable) ⟨s, mem⟩ fun _ _ => True := by
  fail_if_success rv64_step [_hpc, _hptr]
  exact .refl trivial

-- Unmapped / non-writable SD fails cleanly.
example (mem : ByteMemory) (w : BitVec 32) (s : State)
    (_hf : fetch32 mem 0x1000#64 = some w)
    (_hd : MemoryInstruction.encode (.sd 10 8 0) = some w)
    (_hpc : s.pc = 0x1000#64) (_hptr : s.read 8 = 0x2000#64) :
    LTS.AngelicWP (memoryLTS fun _ => false) ⟨s, mem⟩ fun _ _ => True := by
  fail_if_success rv64_step [_hpc, _hptr]
  exact .refl trivial
