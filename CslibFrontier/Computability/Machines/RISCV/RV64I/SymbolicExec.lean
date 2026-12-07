/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.RISCV.RV64I.Encoding
public import CslibFrontier.Computability.Machines.RISCV.RV64I.SymbolicExec.Init
public import Mathlib.Logic.Function.DependsOn
public meta import Lean.Elab.Tactic.Omega

/-!
# Symbolic execution and framing tactics for RV64I

Provides a pre-indexed `simp` set (`rv64_simps`), fast `O(depth)` simplification procedures for
instruction decoding, register reads over `State.write`, and doubleword/byte reads over `write64`,
and compositional tactics covering straight-line stepping, callee composition, `Set.EqOn` memory
framing, register-frame closure, and modular alignment arithmetic.

Both concrete byte-loaded programs (`BytesAt`, `instructionBytes`, or closed `ByteMemory`) and
symbolic encoded instructions (`decodeRegister`/`decodeMemory`/`encode` hypotheses) are supported
across `registerLTS` and `memoryLTS`, over `LTS.AngelicWP`, `LTS.MTr`, `LTS.Tr`, and existential
execution goals.

## Main definitions and tactics

* `rv64_simps`: pre-indexed simplification set with `reduceDecodeRegister`, `reduceDecodeMemory`,
  `reduceStateRead`, `reduceStateRegs`, `reduceRead64`, and `reduceWrite64`.
* `rv64_addr`: closes modular `BitVec 64` alignment, nonzero-literal, and offset-disjointness goals.
* `rv64_simp`: simplifies using `rv64_simps` plus optional caller hints.
* `rv64_regs`: closes register read, backing-slot, quantified register-frame, and `State` equality
  goals without unfolding `State.write` into exponential `if`-trees.
* `rv64_keep`: transports `BytesAt`, `WordsAt`, `read64`, `fetch32`, and `DependsOn` assertions
  across `Set.EqOn` or pointwise memory-frame hypotheses.
* `rv64_step` / `rv64_exec`: symbolically execute one or many RV64I instructions while keeping
  `State.write` and `write64` abstract and retaining exact retirement traces.
* `rv64_call`: composes an `AngelicWP` or `MTr` specification onto an `AngelicWP` goal.
-/

public section

namespace Cslib.RISCV.RV64I

/-! ## Helper stepping lemmas with pre-simplified operands -/

/-- `registerStep` ALU rule with pre-simplified operands and next PC. -/
theorem registerStep_register_eq {memory : ByteMemory} {state : State} {word : BitVec 32}
    {op : RegisterOp} {dst src1 src2 : BitVec 5} {pc val nextPc : BitVec 64}
    (hpc : state.pc = pc)
    (hf : fetch32 memory pc = some word)
    (hd : decodeRegister word = some (.register op dst src1 src2))
    (hval : op.eval (state.read src1) (state.read src2) = val)
    (hnext : pc + 4 = nextPc) :
    (registerLTS memory).Tr state ⟨pc, word, nextPc⟩ (state.write dst val nextPc) := by
  subst hpc hval hnext
  exact registerStep_register hf hd

/-- `registerStep` `ADDI` rule with pre-simplified result and next PC. -/
theorem registerStep_addi_eq {memory : ByteMemory} {state : State} {word : BitVec 32}
    {dst src : BitVec 5} {imm : BitVec 12} {pc val nextPc : BitVec 64}
    (hpc : state.pc = pc)
    (hf : fetch32 memory pc = some word)
    (hd : decodeRegister word = some (.addi dst src imm))
    (hval : state.read src + imm.signExtend 64 = val)
    (hnext : pc + 4 = nextPc) :
    (registerLTS memory).Tr state ⟨pc, word, nextPc⟩ (state.write dst val nextPc) := by
  subst hpc hval hnext
  exact registerStep_addi hf hd

/-- `registerStep` `JAL` rule with pre-simplified link value and target PC. -/
theorem registerStep_jal_eq {memory : ByteMemory} {state : State} {word : BitVec 32}
    {dst : BitVec 5} {imm : BitVec 21} {pc link target : BitVec 64}
    (hpc : state.pc = pc)
    (hf : fetch32 memory pc = some word)
    (hd : decodeRegister word = some (.jal dst imm))
    (hlink : pc + 4 = link)
    (htarget : pc + imm.signExtend 64 = target)
    (halign : target.toNat % 4 = 0) :
    (registerLTS memory).Tr state ⟨pc, word, target⟩ (state.write dst link target) := by
  subst hpc hlink htarget
  exact registerStep_jal hf hd halign

/-- `registerStep` `JALR` rule with pre-simplified link value and cleared target PC. -/
theorem registerStep_jalr_eq {memory : ByteMemory} {state : State} {word : BitVec 32}
    {dst src : BitVec 5} {imm : BitVec 12} {pc link target : BitVec 64}
    (hpc : state.pc = pc)
    (hf : fetch32 memory pc = some word)
    (hd : decodeRegister word = some (.jalr dst src imm))
    (hlink : pc + 4 = link)
    (htarget : (state.read src + imm.signExtend 64) &&& ~~~(1 : BitVec 64) = target)
    (halign : target.toNat % 4 = 0) :
    (registerLTS memory).Tr state ⟨pc, word, target⟩ (state.write dst link target) := by
  subst hpc hlink htarget
  exact registerStep_jalr hf hd halign

/-- `registerStep` taken `BEQ` rule with pre-simplified target PC. -/
theorem registerStep_beq_true_eq {memory : ByteMemory} {state : State} {word : BitVec 32}
    {src1 src2 : BitVec 5} {imm : BitVec 13} {pc target : BitVec 64}
    (hpc : state.pc = pc)
    (hf : fetch32 memory pc = some word)
    (hd : decodeRegister word = some (.beq src1 src2 imm))
    (heq : state.read src1 = state.read src2)
    (htarget : pc + imm.signExtend 64 = target)
    (halign : target.toNat % 4 = 0) :
    (registerLTS memory).Tr state ⟨pc, word, target⟩ ⟨target, state.regs⟩ := by
  subst hpc htarget
  exact registerStep_beq_true hf hd heq halign

/-- `registerStep` untaken `BEQ` rule with pre-simplified next PC. -/
theorem registerStep_beq_false_eq {memory : ByteMemory} {state : State} {word : BitVec 32}
    {src1 src2 : BitVec 5} {imm : BitVec 13} {pc nextPc : BitVec 64}
    (hpc : state.pc = pc)
    (hf : fetch32 memory pc = some word)
    (hd : decodeRegister word = some (.beq src1 src2 imm))
    (hne : state.read src1 ≠ state.read src2)
    (hnext : pc + 4 = nextPc) :
    (registerLTS memory).Tr state ⟨pc, word, nextPc⟩ ⟨nextPc, state.regs⟩ := by
  subst hpc hnext
  exact registerStep_beq_false hf hd hne

/-- Lift a `registerLTS` transition to `memoryLTS` with unchanged memory and no data access. -/
theorem memoryLTS_tr_of_registerLTS (writable : BitVec 64 → Bool)
    {memory : ByteMemory} {start finish : State} {observation : Retirement}
    (step : (registerLTS memory).Tr start observation finish) :
    (memoryLTS writable).Tr ⟨start, memory⟩ ⟨observation, none⟩ ⟨finish, memory⟩ :=
  memoryStep_of_registerStep writable step

/-- `memoryStep` `LD` rule with pre-simplified effective address, loaded value, and next PC. -/
theorem memoryStep_ld_eq (writable : BitVec 64 → Bool) {regs : State} {memory : ByteMemory}
    {word : BitVec 32} {dst base : BitVec 5} {imm : BitVec 12}
    {pc addr val nextPc : BitVec 64}
    (hpc : regs.pc = pc)
    (hf : fetch32 memory pc = some word)
    (hd : decodeMemory word = some (.ld dst base imm))
    (haddr : regs.read base + imm.signExtend 64 = addr)
    (halign : addr.toNat % 8 = 0)
    (hread : read64 memory addr = some val)
    (hnext : pc + 4 = nextPc) :
    (memoryLTS writable).Tr ⟨regs, memory⟩ ⟨⟨pc, word, nextPc⟩, some (.load64 addr val)⟩
      ⟨regs.write dst val nextPc, memory⟩ := by
  subst hpc haddr hnext
  exact memoryStep_ld hf hd halign hread

/-- `memoryStep` `SD` rule with pre-simplified effective address, stored value, and next PC. -/
theorem memoryStep_sd_eq (writable : BitVec 64 → Bool) {regs : State} {memory : ByteMemory}
    {word : BitVec 32} {src base : BitVec 5} {imm : BitVec 12}
    {pc addr val nextPc : BitVec 64}
    (hpc : regs.pc = pc)
    (hf : fetch32 memory pc = some word)
    (hd : decodeMemory word = some (.sd src base imm))
    (haddr : regs.read base + imm.signExtend 64 = addr)
    (hval : regs.read src = val)
    (halign : addr.toNat % 8 = 0)
    (haccess : (List.range 8).all (fun i =>
      (memory (addr + BitVec.ofNat 64 i)).isSome &&
        writable (addr + BitVec.ofNat 64 i)) = true)
    (hnext : pc + 4 = nextPc) :
    (memoryLTS writable).Tr ⟨regs, memory⟩ ⟨⟨pc, word, nextPc⟩, some (.store64 addr val)⟩
      ⟨⟨nextPc, regs.regs⟩, write64 memory addr val⟩ := by
  subst hpc haddr hval hnext
  exact memoryStep_sd hf hd halign haccess

/-- Transport a `Prop`-valued `DependsOn` assertion across a `Set.EqOn` frame covering `region`. -/
theorem dependsOn_of_eqOn {P : ByteMemory → Prop} {region outer : Set (BitVec 64)}
    (supported : DependsOn P region) {first second : ByteMemory}
    (hold : P second) (frame : Set.EqOn first second outer) (sub : region ⊆ outer) :
    P first :=
  (supported (frame.mono sub)).mpr hold

/-- Fetch at `pc` directly from `BytesAt` over `instructionBytes` with explicit address
equality `base + 4 * index = pc` (supports symbolic relocatable `base` and symbolic `words`). -/
theorem fetch_instructionBytes_eq {memory : ByteMemory} {base pc : BitVec 64}
    {words : List (BitVec 32)} {index : ℕ} {word : BitVec 32}
    (loaded : BytesAt memory base (instructionBytes words))
    (heq : base + BitVec.ofNat 64 (4 * index) = pc)
    (aligned : base.toNat % 4 = 0) (atIndex : words[index]? = some word) :
    fetch32 memory pc = some word :=
  heq ▸ fetch_instructionBytes loaded aligned atIndex

/-- Fetch at `pc` directly from `BytesAt` with an explicit address equality `base + off = pc`. -/
theorem fetch32_of_bytesAt_eq {memory : ByteMemory} {base pc : BitVec 64}
    {bytes : List (BitVec 8)} (loaded : BytesAt memory base bytes) {offset : ℕ}
    (heq : base + BitVec.ofNat 64 offset = pc)
    (aligned : pc.toNat % 4 = 0)
    {b0 b1 b2 b3 : BitVec 8}
    (h0 : bytes[offset]? = some b0) (h1 : bytes[offset + 1]? = some b1)
    (h2 : bytes[offset + 2]? = some b2) (h3 : bytes[offset + 3]? = some b3) :
    fetch32 memory pc = some (b3 ++ b2 ++ b1 ++ b0) := by
  subst heq
  exact fetch32_of_bytesAt loaded aligned h0 h1 h2 h3

/-- Discharge `read64 (write64 m wAddr v) rAddr = read64 m rAddr` when both addresses are written
as constant offsets from a common `base`. -/
theorem read64_write64_base_offset (memory : ByteMemory) (base wAddr rAddr value : BitVec 64)
    (writeOff readOff : ℕ)
    (hw : base + BitVec.ofNat 64 writeOff = wAddr)
    (hr : base + BitVec.ofNat 64 readOff = rAddr)
    (separate : writeOff + 8 ≤ readOff ∨ readOff + 8 ≤ writeOff)
    (writeBound : writeOff + 8 ≤ 2 ^ 64) (readBound : readOff + 8 ≤ 2 ^ 64) :
    read64 (write64 memory wAddr value) rAddr = read64 memory rAddr := by
  subst hw hr
  exact read64_write64_offset memory base value writeOff readOff separate writeBound readBound

/-- Discharge `write64 m wAddr v pos = m pos` when `wAddr = base + offset` inside a range below
`(pos - base).toNat`. -/
theorem write64_frame_base_offset (memory : ByteMemory) (base wAddr value pos : BitVec 64)
    (offset : ℕ) (hw : base + BitVec.ofNat 64 offset = wAddr)
    (afterWrite : offset + 8 ≤ (pos - base).toNat) :
    write64 memory wAddr value pos = memory pos := by
  subst hw
  exact write64_frame_offset memory base value pos offset afterWrite

/-- Discharge the store-access guard when `addr = base + offset` inside mapped `[base, base + lenM)`
and writable `[base, base + lenW)`. -/
theorem storeAccess_of_range_eq {memory : ByteMemory} {writable : BitVec 64 → Bool}
    {base addr : BitVec 64} {lenM lenW offset : ℕ}
    (haddr : base + BitVec.ofNat 64 offset = addr)
    (mapped : ∀ i < lenM, (memory (base + BitVec.ofNat 64 i)).isSome = true)
    (allowed : ∀ i < lenW, writable (base + BitVec.ofNat 64 i) = true)
    (insideM : offset + 8 ≤ lenM) (insideW : offset + 8 ≤ lenW) :
    (List.range 8).all (fun i =>
      (memory (addr + BitVec.ofNat 64 i)).isSome &&
        writable (addr + BitVec.ofNat 64 i)) = true := by
  subst haddr
  exact storeAccess_of_range mapped allowed insideM insideW

/-- Normalize `x + 0xffffffffffffffff#64` (from `addi rd, rs, -1`) to `x - 1#64`. -/
theorem add_neg_one_eq_sub (x : BitVec 64) : x + 0xffffffffffffffff#64 = x - 1#64 := by
  rw [BitVec.sub_eq_add_neg]
  rfl

/-! ## Core `rv64_simps` registrations -/

attribute [rv64_simps]
  State.read_zero State.write_pc State.write_regs_zero State.read_with_pc
  RegisterOp.eval read64_write64
  BitVec.ofNat_eq_ofNat
  BitVec.add_zero BitVec.zero_add BitVec.sub_zero BitVec.sub_self
  BitVec.sub_add_cancel BitVec.add_sub_cancel
  BitVec.and_allOnes BitVec.zero_or BitVec.or_not_self
  add_neg_one_eq_sub
  MemoryRetirement.observe Option.map_some Option.map_none
  List.map_cons List.map_nil List.map_append
  List.length_cons List.length_nil List.length_append
  List.append_nil List.nil_append List.cons_append List.append_assoc
  not_true_eq_false not_false_eq_true and_true true_and and_self

/-! ## Modular `BitVec 64` alignment and disjointness tactic (`rv64_addr`) -/

/-- Close modular `BitVec 64` alignment (`% 2 = 0`, `% 4 = 0`, `% 8 = 0`, `% 16 = 0`), bit-0
clearing (`a &&& ~~~1 = a`), nonzero literal (`BitVec.ofNat 64 n ≠ 0`), and modular
offset/disjointness inequalities using local hypotheses and linear arithmetic. -/
syntax (name := rv64Addr) "rv64_addr" (" [" term,* "]")? : tactic

macro_rules
  | `(tactic| rv64_addr $[[$hs,*]]?) => do
    let alignBase ← `(tactic| first
      | assumption
      | decide
      | (apply aligned_of_dvd; swap; assumption; decide))
    let alignStep ← `(tactic| first
      | assumption
      | decide
      | (apply aligned_add_of_dvd; swap; $alignBase:tactic; all_goals decide)
      | (apply aligned_sub_of_dvd; swap; $alignBase:tactic; all_goals decide)
      | (apply aligned_of_dvd; swap; assumption; decide))
    let core ← `(tactic| first
      | $alignStep:tactic
      | (apply and_not_one_eq_self; $alignBase:tactic)
      | (apply ofNat_ne_zero <;> omega)
      | (try simp only [byteRange, BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.zero_add,
            BitVec.reduceAdd, BitVec.reduceSub, BitVec.reduceSignExtend,
            BitVec.reduceNot, BitVec.reduceAnd, BitVec.sub_add_cancel,
            BitVec.add_sub_cancel] at *
         try rw [and_not_one_eq_self (by first | $alignBase:tactic | omega)]
         first
         | $alignStep:tactic
         | (simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat,
              BitVec.reduceToNat, Nat.reducePow, Nat.reduceMod, Nat.reduceSub] at *
            first | omega | lia)))
    match hs with
    | some xs =>
      let mut res : Lean.TSyntax `tactic := core
      for e in xs.getElems do
        res ← `(tactic| (have _ := $e; $res:tactic))
      return res
    | none => return core

/-! ## Meta helpers and `rv64_simps` simplification procedures -/

namespace SymbolicExec

open Lean Meta Elab Tactic

private meta def mkBvType (w : Nat) : Expr :=
  mkApp (mkConst ``BitVec) (mkNatLit w)

/-- Construct a `BitVec w` constant literal using `BitVec.ofNat` with canonical `OfNat` args. -/
private meta def mkBvLit (w k : Nat) : Expr :=
  mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) (mkNatLit k)

private meta def mkBv64OfNat (i : Expr) : Expr :=
  mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) i

private meta def mkBv64Add (a b : Expr) : MetaM Expr :=
  mkAppM ``HAdd.hAdd #[a, b]

private meta def mkBv64SubGe (lo : Nat) (a b : Expr) : MetaM Expr := do
  mkAppM ``LE.le #[mkNatLit lo, ← mkAppM ``BitVec.toNat #[← mkAppM ``HSub.hSub #[a, b]]]

private meta def mkAlignGoal (target : Expr) (m : Nat) : MetaM Expr := do
  mkEq (← mkAppM ``HMod.hMod #[← mkAppM ``BitVec.toNat #[target], mkNatLit m]) (mkNatLit 0)

private meta def mkPow64 : MetaM Expr :=
  mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]

private meta def unwrapStateRegs? (e : Expr) : Option Expr :=
  match e with
  | .proj ``State 1 s => some s
  | _ => match_expr e with | State.regs s => some s | _ => none

/-- Bottom-up normalization of `OfNat.ofNat (BitVec w) k` to `BitVec.ofNat w k` and reduction of
immediate `MemoryState`/`State` constructor projections (all definitionally equal). -/
private meta partial def normBvOfNat (e : Expr) : Expr :=
  let reduce (sub : Expr) : Expr :=
    match sub with
    | .proj ``MemoryState 0 ms =>
      match_expr ms with | MemoryState.mk r _ => r | _ => sub
    | .proj ``MemoryState 1 ms =>
      match_expr ms with | MemoryState.mk _ m => m | _ => sub
    | .proj ``State 0 s =>
      match_expr s with | State.mk p _ => p | _ => sub
    | .proj ``State 1 s =>
      match_expr s with | State.mk _ rs => rs | _ => sub
    | _ =>
      match_expr sub with
      | MemoryState.registers ms =>
        match_expr ms with | MemoryState.mk r _ => r | _ => sub
      | MemoryState.memory ms =>
        match_expr ms with | MemoryState.mk _ m => m | _ => sub
      | State.pc s =>
        match_expr s with | State.mk p _ => p | _ => sub
      | State.regs s =>
        match_expr s with | State.mk _ rs => rs | _ => sub
      | OfNat.ofNat ty n _ =>
        match_expr ty with
        | BitVec w =>
          let n' := match n with | .lit (.natVal k) => mkNatLit k | _ => n
          mkApp2 (mkConst ``BitVec.ofNat) w n'
        | _ => sub
      | _ => sub
  match e with
  | .app f a => reduce (e.updateApp! (normBvOfNat f) (normBvOfNat a))
  | .lam _ d b _ => e.updateLambdaE! (normBvOfNat d) (normBvOfNat b)
  | .forallE _ d b _ => e.updateForallE! (normBvOfNat d) (normBvOfNat b)
  | .letE _ t v b nd => e.updateLet! (normBvOfNat t) (normBvOfNat v) (normBvOfNat b) nd
  | .mdata _ b => e.updateMData! (normBvOfNat b)
  | .proj _ _ s => reduce (e.updateProj! (normBvOfNat s))
  | _ => e

/-- Run a boolean `MetaM` test without leaking metavariable assignments on `false` or error. -/
private meta def tryBool (k : MetaM Bool) : MetaM Bool := do
  let s ← saveState
  try
    if ← k then return true
    s.restore
    return false
  catch _ =>
    s.restore
    return false

/-- Compare two expressions up to reducible defeq, ignoring `OfNat`/`BitVec.ofNat` encoding. -/
private meta def isDefEqBv (a b : Expr) : MetaM Bool := do
  if ← tryBool (withReducible <| isDefEq a b) then return true
  let a ← instantiateMVars a
  let b ← instantiateMVars b
  let a' := normBvOfNat a
  let b' := normBvOfNat b
  if a' == a && b' == b then return false
  tryBool (withReducible <| isDefEq a' b')

/-- Extract `(width, value)` from a closed `BitVec w` literal (including closed bit operations
such as `b3 ++ b2 ++ b1 ++ b0`). -/
private meta def bitVecLit? (e : Expr) : MetaM (Option (Nat × Nat)) := do
  let e ← instantiateMVars e
  if let some ⟨w, v⟩ ← getBitVecValue? e then
    return some (w, v.toNat)
  if !e.hasFVar && !e.hasMVar then
    let ty ← whnfR (← inferType e)
    let_expr BitVec wExpr := ty | return none
    let some w ← getNatValue? (← whnfD wExpr) | return none
    let toNatE := mkApp2 (mkConst ``BitVec.toNat) wExpr e
    if let some n ← getNatValue? (← whnfD toNatE) then
      return some (w, n)
  return none

/-- Decompose a `BitVec 64` expression into `(base, constantOffset)`. -/
private meta partial def splitBaseOffset (e : Expr) : MetaM (Expr × Nat) := do
  let e ← instantiateMVars e
  let_expr HAdd.hAdd _ _ _ _ lhs rhs := e | return (e, 0)
  if let some (64, c) ← bitVecLit? rhs then
    let (b, c₀) ← splitBaseOffset lhs
    return (b, (c₀ + c) % 2 ^ 64)
  return (e, 0)

/-- Look up a local hypothesis matching `target` up to `isDefEqBv`. -/
private meta def findLocalProof? (target : Expr) : MetaM (Option Expr) := do
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    if ← isDefEqBv decl.type target then
      return some decl.toExpr
  return none

/-- Prove `j ≠ i` for `BitVec 5` register expressions by evaluation or local hypothesis. -/
private meta def regNe? (j i : Expr) : MetaM (Option Expr) := do
  let j ← instantiateMVars j
  let i ← instantiateMVars i
  let litJ ← bitVecLit? j
  let litI ← bitVecLit? i
  if let (some (5, jv), some (5, iv)) := (litJ, litI) then
    if jv != iv then
      return ← try some <$> mkDecideProof (← mkAppM ``Ne #[j, i]) catch _ => pure none
    return none
  let bv5 := mkBvType 5
  let neJI ← mkAppM ``Ne #[j, i]
  let checkPair (ty a b prf : Expr) (symm : Bool) : MetaM (Option Expr) := do
    unless ← tryBool (withDefault <| isDefEq ty bv5) do return none
    let s ← saveState
    try
      let matchSide (x y : Expr) (litY : Option (Nat × Nat)) : MetaM Bool := do
        if ← isDefEqBv x y then return true
        let litX ← bitVecLit? x
        return litX.isSome && litX == litY
      if (← matchSide a j litJ) && (← matchSide b i litI) then
        let h ← if symm then mkAppM ``Ne.symm #[prf] else pure prf
        if ← withDefault <| isDefEq (← inferType h) neJI then
          return some h
      s.restore
      return none
    catch _ =>
      s.restore
      return none
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let dty ← instantiateMVars decl.type
    let pair? := match_expr dty with
      | Ne α a b => some (α, a, b)
      | Not p => p.eq?
      | _ => none
    if let some (α, a, b) := pair? then
      if let some h ← checkPair α a b decl.toExpr false then return some h
      if let some h ← checkPair α b a decl.toExpr true then return some h
  return none

/-- If `stx` elaborates as a closed-universe proof whose type contains `OfNat.ofNat (BitVec _)`
or immediate `MemoryState`/`State` constructor projections, return a definitionally-equal term
whose type is normalized for `simp` indexing. -/
private meta def normSimpTerm (stx : TSyntax `term) : TacticM (TSyntax `term) := do
  let s ← saveState
  try
    let e ← Term.elabTerm stx none
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    if e.hasMVar then
      s.restore
      return stx
    let ty ← instantiateMVars (← inferType e)
    let ty' := normBvOfNat ty
    if ty' == ty then
      s.restore
      return stx
    if ← withDefault <| isDefEq ty ty' then
      return ← Term.exprToSyntax (← mkExpectedTypeHint e ty')
    s.restore
    return stx
  catch _ =>
    s.restore
    return stx

/-- Prove `dst ≠ 0#5` for a `BitVec 5` expression. -/
private meta def regNonzero? (dst : Expr) : MetaM (Option Expr) :=
  regNe? dst (mkBvLit 5 0)

/-- Close a fresh goal of type `target` with `tac`, synthesizing synthetic mvars and restoring
state on failure or leftover metavariables. -/
private meta def tryTacticOn (target : Expr) (tac : TSyntax `tactic) : MetaM (Option Expr) := do
  let s ← saveState
  try
    let mv ← mkFreshExprSyntheticOpaqueMVar target
    let st ← (do
      let (_, st) ← (evalTactic tac).run { elaborator := .anonymous }
        |>.run { goals := [mv.mvarId!] }
      Term.synthesizeSyntheticMVarsNoPostponing
      return st).run'
    if st.goals.isEmpty then
      let pf ← instantiateMVars mv
      if !pf.hasMVar then
        return some pf
    s.restore
    return none
  catch _ =>
    s.restore
    return none

/-- Run `rv64_addr` to prove a proposition `target` in `MetaM`. -/
private meta def proveAddr? (target : Expr) : MetaM (Option Expr) := do
  if let some h ← findLocalProof? target then return some h
  if !target.hasFVar && !target.hasMVar then
    let decRes? ← try
      if let some inst ← synthInstance? (mkApp (mkConst ``Decidable) target) then
        let inst' ← whnfD inst
        if inst'.isAppOf ``Decidable.isTrue then
          pure (some (some (← mkDecideProof target)))
        else if inst'.isAppOf ``Decidable.isFalse then
          pure (some none)
        else pure none
      else pure none
    catch _ => pure none
    if let some res := decRes? then return res
  tryTacticOn target (← `(tactic| rv64_addr))

/-- Normalize a closed `BitVec w` term to a canonical `BitVec.ofNat w k` literal. -/
private meta def normBvLit (e : Expr) : MetaM Expr := do
  if let some (w, v) ← bitVecLit? e then return mkBvLit w v
  return e

/-- Normalize the operand fields of a closed `RegisterInstruction` to `BitVec.ofNat` literals. -/
private meta def normRegisterInstr (e : Expr) : MetaM Expr := do
  let e ← whnfD e
  match_expr e with
  | RegisterInstruction.register op d s1 s2 =>
    return mkApp4 (mkConst ``RegisterInstruction.register) (← whnfD op)
      (← normBvLit d) (← normBvLit s1) (← normBvLit s2)
  | RegisterInstruction.addi d s imm =>
    return mkApp3 (mkConst ``RegisterInstruction.addi)
      (← normBvLit d) (← normBvLit s) (← normBvLit imm)
  | RegisterInstruction.jalr d s imm =>
    return mkApp3 (mkConst ``RegisterInstruction.jalr)
      (← normBvLit d) (← normBvLit s) (← normBvLit imm)
  | RegisterInstruction.jal d imm =>
    return mkApp2 (mkConst ``RegisterInstruction.jal) (← normBvLit d) (← normBvLit imm)
  | RegisterInstruction.beq s1 s2 imm =>
    return mkApp3 (mkConst ``RegisterInstruction.beq)
      (← normBvLit s1) (← normBvLit s2) (← normBvLit imm)
  | _ => return e

/-- Normalize the operand fields of a closed `MemoryInstruction` to `BitVec.ofNat` literals. -/
private meta def normMemoryInstr (e : Expr) : MetaM Expr := do
  let e ← whnfD e
  match_expr e with
  | MemoryInstruction.register r =>
    return mkApp (mkConst ``MemoryInstruction.register) (← normRegisterInstr r)
  | MemoryInstruction.ld d b imm =>
    return mkApp3 (mkConst ``MemoryInstruction.ld)
      (← normBvLit d) (← normBvLit b) (← normBvLit imm)
  | MemoryInstruction.sd s b imm =>
    return mkApp3 (mkConst ``MemoryInstruction.sd)
      (← normBvLit s) (← normBvLit b) (← normBvLit imm)
  | _ => return e

/-- Evaluate a closed `decodeRegister`/`decodeMemory` call to `(cleanInstr, some cleanInstr)`. -/
private meta def evalClosedDecode? (fnName : Name) (normFn : Expr → MetaM Expr) (word : Expr) :
    MetaM (Option (Expr × Expr)) := do
  let word ← instantiateMVars word
  if word.hasFVar || word.hasMVar then return none
  try
    let red ← whnfD (mkApp (mkConst fnName) word)
    let_expr Option.some _ instr := red | return none
    let clean ← normFn instr
    return some (clean, ← mkAppM ``Option.some #[clean])
  catch _ => return none

private meta def reduceDecodeStep (fnName : Name) (normFn : Expr → MetaM Expr) (e : Expr) :
    SimpM Simp.DStep := do
  let .app fn word := e | return .continue
  unless fn.isConstOf fnName do return .continue
  let some (_, rhs) ← evalClosedDecode? fnName normFn word | return .continue
  return .done rhs

/-- Unwrap `have`/`let` bindings and immediate `MemoryState` projections on `s`. -/
private meta partial def stripStateWrapper (s : Expr) : MetaM Expr := do
  let s ← instantiateMVars s
  if let .letE _ _ val body _ := s then
    return ← stripStateWrapper (body.instantiate1 val)
  if let .proj ``MemoryState 0 ms := s then
    let_expr MemoryState.mk regs _ := ← stripStateWrapper ms | return s
    return ← stripStateWrapper regs
  match_expr s with
  | MemoryState.registers ms =>
    let_expr MemoryState.mk regs _ := ← stripStateWrapper ms | return s
    stripStateWrapper regs
  | _ => return s

/-- Core `simp` body shared by `reduceStateReadStep` and `reduceStateRegsStep`. -/
private meta def reduceStateLookupCore (e s r : Expr) (isRead : Bool) : SimpM Simp.Step := do
  try
    let mkLookup (st : Expr) : Expr :=
      if isRead then mkApp2 (mkConst ``State.read) st r
      else mkApp (mkApp (mkConst ``State.regs) st) r
    let eqThm := if isRead then ``State.read_write_of_eq else ``State.write_regs_of_eq
    let neThm := if isRead then ``State.read_write_of_ne else ``State.write_regs_of_ne
    match_expr s with
    | State.mk _ regsFn =>
      let some s₀ := unwrapStateRegs? (← instantiateMVars regsFn) | return .continue
      let rhs := mkLookup s₀
      return .visit { expr := rhs, proof? := some (← mkEqRefl rhs) }
    | State.write s₀ dst val pc =>
      if !isRead then
        if let some (5, 0) ← bitVecLit? r then
          let rhs := mkLookup s₀
          let prf ← withDefault <| mkAppM ``State.write_regs_zero #[s₀, dst, val, pc]
          if ← tryBool (withDefault <| isDefEq (← inferType prf) (← mkEq e rhs)) then
            return .visit { expr := rhs, proof? := some prf }
      if let some (5, 0) ← bitVecLit? dst then
        let rhs := mkLookup s₀
        let prf ← withDefault do
          if isRead then mkAppM ``State.read_write_zero #[s₀, val, pc, r]
          else mkAppM ``congrFun #[← mkAppM ``State.write_zero_regs #[s₀, val, pc], r]
        if ← tryBool (withDefault <| isDefEq (← inferType prf) (← mkEq e rhs)) then
          return .visit { expr := rhs, proof? := some prf }
      if let (some (5, rv), some (5, dv)) := (← bitVecLit? r, ← bitVecLit? dst) then
        if rv == dv then
          if dv == 0 then return .continue
          let heq ← mkDecideProof (← mkEq r dst)
          let hnz ← mkDecideProof (← mkAppM ``Ne #[dst, mkBvLit 5 0])
          let prf ← withDefault <| mkAppM eqThm #[s₀, heq, hnz, val, pc]
          return .visit { expr := val, proof? := some prf }
        else
          let hne ← mkDecideProof (← mkAppM ``Ne #[r, dst])
          let rhs := mkLookup s₀
          let prf ← withDefault <| mkAppM neThm #[s₀, hne, val, pc]
          return .visit { expr := rhs, proof? := some prf }
      if ← isDefEqBv r dst then
        if let some hnz ← regNonzero? dst then
          let prf ← withDefault <| mkAppM eqThm #[s₀, ← mkEqRefl r, hnz, val, pc]
          return .visit { expr := val, proof? := some prf }
      if let some hne ← regNe? r dst then
        let rhs := mkLookup s₀
        let prf ← withDefault <| mkAppM neThm #[s₀, hne, val, pc]
        return .visit { expr := rhs, proof? := some prf }
      return .continue
    | _ => return .continue
  catch _ => return .continue

/-- `simproc` body reading `State.read s r` over `State.write` and `{ s with pc := ... }`. -/
private meta def reduceStateReadStep (e : Expr) : SimpM Simp.Step := do
  let_expr State.read s r := e | return .continue
  let r ← instantiateMVars r
  let s ← stripStateWrapper s
  if let some (5, 0) ← bitVecLit? r then
    try
      let zero64 := mkBvLit 64 0
      let prf ← withDefault <| mkAppM ``State.read_zero #[s]
      if ← tryBool (withDefault <| isDefEq (← inferType prf) (← mkEq e zero64)) then
        return .done { expr := zero64, proof? := some prf }
    catch _ => pure ()
  reduceStateLookupCore e s r true

/-- `simproc` body reading `(State.regs s) r` over `State.write` and `{ s with pc := ... }`. -/
private meta def reduceStateRegsStep (e : Expr) : SimpM Simp.Step := do
  let .app fn r := e | return .continue
  let some s := unwrapStateRegs? fn | return .continue
  reduceStateLookupCore e (← stripStateWrapper s) (← instantiateMVars r) false

/-- Prove `base + BitVec.ofNat 64 off = addr` when `splitBaseOffset addr = (base, off)`. -/
private meta def proveBaseOffsetEq? (base addr : Expr) (off : Nat) : MetaM (Option Expr) := do
  try
    let lhs ← mkBv64Add base (mkBvLit 64 off)
    if ← tryBool (withDefault <| isDefEq lhs addr) then
      return some (← mkExpectedTypeHint (← mkEqRefl addr) (← mkEq lhs addr))
    tryTacticOn (← mkEq lhs addr)
      (← `(tactic| simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.add_assoc,
        BitVec.reduceAdd]))
  catch _ => return none

/-- `simproc` body reducing `read64 (write64 m wAddr val) rAddr` without unfolding `write64`. -/
private meta def reduceRead64Step (e : Expr) : SimpM Simp.Step := do
  let_expr read64 mem rAddr := e | return .continue
  try
    let mem ← instantiateMVars mem
    let rAddr ← instantiateMVars rAddr
    let_expr write64 mem₀ wAddr val := mem | return .continue
    let wAddr ← instantiateMVars wAddr
    if ← isDefEqBv wAddr rAddr then
      let rhs ← mkAppM ``Option.some #[val]
      let prf ← withDefault <| mkAppM ``read64_write64 #[mem₀, wAddr, val]
      if ← tryBool (withDefault <| isDefEq (← inferType prf) (← mkEq e rhs)) then
        return .visit { expr := rhs, proof? := some prf }
    let (wb, wo) ← splitBaseOffset wAddr
    let (rb, ro) ← splitBaseOffset rAddr
    if ← isDefEqBv wb rb then
      if wo == ro then
        if let some heq ← tryTacticOn (← mkEq wAddr rAddr)
            (← `(tactic| simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.add_assoc,
              BitVec.reduceAdd])) then
          let rhs ← mkAppM ``Option.some #[val]
          let prf ← withDefault do
            mkEqTrans (← mkCongrArg (mkApp (mkConst ``read64) mem) (← mkEqSymm heq))
              (← mkAppM ``read64_write64 #[mem₀, wAddr, val])
          return .visit { expr := rhs, proof? := some prf }
      let bound := 2 ^ 64
      if (wo + 8 ≤ ro || ro + 8 ≤ wo) && wo + 8 ≤ bound && ro + 8 ≤ bound then
        if let some hw ← proveBaseOffsetEq? wb wAddr wo then
          if let some hr ← proveBaseOffsetEq? wb rAddr ro then
            let sepTy ← mkAppM ``Or #[
              ← mkAppM ``LE.le #[mkNatLit (wo + 8), mkNatLit ro],
              ← mkAppM ``LE.le #[mkNatLit (ro + 8), mkNatLit wo]]
            let pow64 ← mkPow64
            let hsep ← mkDecideProof sepTy
            let hwb ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit (wo + 8), pow64])
            let hrb ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit (ro + 8), pow64])
            let prf ← withDefault <| mkAppM ``read64_write64_base_offset
              #[mem₀, wb, wAddr, rAddr, val, mkNatLit wo, mkNatLit ro, hw, hr, hsep, hwb, hrb]
            return .visit { expr := mkApp2 (mkConst ``read64) mem₀ rAddr, proof? := some prf }
    if let some h1 ← proveAddr? (← mkBv64SubGe 8 rAddr wAddr) then
      if let some h2 ← proveAddr? (← mkBv64SubGe 8 wAddr rAddr) then
        let prf ← withDefault <| mkAppM ``read64_write64_of_disjoint
          #[mem₀, wAddr, rAddr, val, h1, h2]
        return .visit { expr := mkApp2 (mkConst ``read64) mem₀ rAddr, proof? := some prf }
    return .continue
  catch _ => return .continue

/-- `simproc` body peeling `write64 mem wAddr val pos` outside `[wAddr, wAddr + 8)`. -/
private meta def reduceWrite64Step (e : Expr) : SimpM Simp.Step := do
  let_expr write64 mem₀ wAddr val pos := e | return .continue
  try
    let wAddr ← instantiateMVars wAddr
    let pos ← instantiateMVars pos
    if let some hout ← proveAddr? (← mkBv64SubGe 8 pos wAddr) then
      let prf ← withDefault <| mkAppM ``write64_frame #[mem₀, wAddr, val, pos, hout]
      return .visit { expr := mkApp mem₀ pos, proof? := some prf }
    let (wb, wo) ← splitBaseOffset wAddr
    if wo != 0 then
      if let some hw ← proveBaseOffsetEq? wb wAddr wo then
        if let some hoff ← proveAddr? (← mkBv64SubGe (wo + 8) pos wb) then
          let prf ← withDefault <| mkAppM ``write64_frame_base_offset
            #[mem₀, wb, wAddr, val, pos, mkNatLit wo, hw, hoff]
          return .visit { expr := mkApp mem₀ pos, proof? := some prf }
    return .continue
  catch _ => return .continue

end SymbolicExec

/-- Pre-simproc reducing `decodeRegister` on concrete 32-bit instruction words. -/
dsimproc ↓ [rv64_simps] reduceDecodeRegister (decodeRegister _) :=
  SymbolicExec.reduceDecodeStep ``decodeRegister SymbolicExec.normRegisterInstr

/-- Pre-simproc reducing `decodeMemory` on concrete 32-bit instruction words. -/
dsimproc ↓ [rv64_simps] reduceDecodeMemory (decodeMemory _) :=
  SymbolicExec.reduceDecodeStep ``decodeMemory SymbolicExec.normMemoryInstr

/-- Pre-simproc reducing `State.read` over `State.write` without unfolding `State.write`. -/
simproc ↓ [rv64_simps] reduceStateRead (State.read _ _) :=
  SymbolicExec.reduceStateReadStep

/-- Pre-simproc reducing `State.regs` over `State.write` without unfolding `State.write`. -/
simproc ↓ [rv64_simps] reduceStateRegs (State.regs _ _) :=
  SymbolicExec.reduceStateRegsStep

/-- Pre-simproc reducing `read64` over `write64` without unfolding `write64`. -/
simproc ↓ [rv64_simps] reduceRead64 (read64 _ _) :=
  SymbolicExec.reduceRead64Step

/-- Pre-simproc peeling `write64` byte lookups outside the written doubleword. -/
simproc ↓ [rv64_simps] reduceWrite64 (write64 _ _ _ _) :=
  SymbolicExec.reduceWrite64Step

/-! ## `rv64_simp`, `rv64_regs`, `rv64_keep` -/

/-- Simplify RV64I register reads, doubleword readback, concrete decoding, and `BitVec` literals
using the pre-indexed `rv64_simps` simp set. -/
syntax (name := rv64Simp) "rv64_simp"
  (" [" (Lean.Parser.Tactic.simpStar <|> Lean.Parser.Tactic.simpErase <|>
    Lean.Parser.Tactic.simpLemma),* "]")?
  (Lean.Parser.Tactic.location)? : tactic

namespace SymbolicExec

open Lean Meta Elab Tactic

private meta abbrev SimpArg :=
  TSyntax [`Lean.Parser.Tactic.simpStar, `Lean.Parser.Tactic.simpErase,
    `Lean.Parser.Tactic.simpLemma]

private meta def mkRv64SimpStx (extra : Array SimpArg)
    (loc? : Option (TSyntax `Lean.Parser.Tactic.location) := none) :
    MacroM (TSyntax `tactic) :=
  `(tactic| simp only [rv64_simps, BitVec.reduceAdd, BitVec.reduceSub,
    BitVec.reduceNeg, BitVec.reduceAnd, BitVec.reduceOr, BitVec.reduceNot,
    BitVec.reduceSignExtend, BitVec.reduceZeroExtend, BitVec.reduceAppend, BitVec.reduceToNat,
    BitVec.reduceEq, $[$extra],*] $[$loc?]?)

/-- Prebuilt `Simp.Context` and simproc arrays shared across a tactic invocation. -/
private meta structure SimpEnv where
  ctx : Simp.Context
  simprocs : Simp.SimprocsArray
  pcCtx : Simp.Context
  pcSimprocs : Simp.SimprocsArray

private meta def buildSimpEnv (rawHints : Array (TSyntax `term)) : TacticM SimpEnv := do
  let hints ← rawHints.mapM normSimpTerm
  let args : Array SimpArg ← hints.mapM fun h => `(Lean.Parser.Tactic.simpLemma| $h:term)
  let baseStx ← liftMacroM <| mkRv64SimpStx args
  let { ctx, simprocs, .. } ← mkSimpContext baseStx (eraseLocal := false)
  let assocArg ← `(Lean.Parser.Tactic.simpLemma| BitVec.add_assoc)
  let pcStx ← liftMacroM <| mkRv64SimpStx (args.push assocArg)
  let { ctx := pcCtx, simprocs := pcSimprocs, .. } ← mkSimpContext pcStx (eraseLocal := false)
  return {
    ctx := ctx.setFailIfUnchanged false
    simprocs
    pcCtx := pcCtx.setFailIfUnchanged false
    pcSimprocs
  }

/-- Run `simp -failIfUnchanged only [rv64_simps, BitVec.reduce*, hints,*]` on the main goal,
normalizing `rawHints` in the current local context. -/
private meta def runSimpGoal (rawHints : Array (TSyntax `term)) : TacticM Unit := do
  let hints ← rawHints.mapM normSimpTerm
  let args : Array SimpArg ← hints.mapM fun h => `(Lean.Parser.Tactic.simpLemma| $h:term)
  let stx ← liftMacroM <| mkRv64SimpStx args
  let { ctx, simprocs, .. } ← mkSimpContext stx (eraseLocal := false)
  let g ← getMainGoal
  let (res?, _) ← simpGoal g (ctx.setFailIfUnchanged false) simprocs (simplifyTarget := true)
  match res? with
  | none => replaceMainGoal []
  | some (_, g') => replaceMainGoal [g']

/-- Simplify an expression using a prebuilt `SimpEnv`, returning `(rhs, proof)`. -/
private meta def simpExpr (env : SimpEnv) (e : Expr) (pcMode := false) :
    MetaM (Expr × Expr) := do
  let e ← instantiateMVars e
  let s ← saveState
  try
    let ctx := if pcMode then env.pcCtx else env.ctx
    let simprocs := if pcMode then env.pcSimprocs else env.simprocs
    let (res, _) ← Meta.simp e ctx simprocs
    let rhs ← instantiateMVars res.expr
    let prf ← instantiateMVars <| ← match res.proof? with
      | some p => pure p
      | none => mkExpectedTypeHint (← mkEqRefl e) (← mkEq e rhs)
    if rhs.hasMVar || prf.hasMVar then
      s.restore
      return (e, ← mkEqRefl e)
    return (rhs, prf)
  catch _ =>
    s.restore
    return (e, ← mkEqRefl e)

/-- Collect distinct literal `BitVec 5` destination registers written in a `State.write` chain. -/
private meta partial def collectWrittenRegs (e : Expr) (acc : Array Nat := #[]) :
    MetaM (Array Nat) := do
  let e ← stripStateWrapper e
  match_expr e with
  | State.write s₀ dst _ _ =>
    let mut acc := acc
    if let some (5, d) ← bitVecLit? dst then
      if d != 0 && !acc.contains d then acc := acc.push d
    collectWrittenRegs s₀ acc
  | State.mk _ regsFn =>
    match unwrapStateRegs? (← instantiateMVars regsFn) with
    | some s₀ => collectWrittenRegs s₀ acc
    | none => return acc
  | _ => return acc

/-- Try instantiating a quantified register-frame hint `∀ r, r ≠ c₁ → ... → s.read r = rhs`
(or `.regs`) at `rv`, discharging inequality premises via `regNe?`. -/
private meta def instantiateRegFrameHint? (hintExpr rv : Expr) : MetaM (Option Expr) := do
  let s ← saveState
  try
    let ty ← instantiateMVars (← inferType hintExpr)
    let .forallE _ dom _ _ := ty | return none
    unless ← tryBool (withDefault <| isDefEq dom (mkBvType 5)) do return none
    let mut cur := mkApp hintExpr rv
    let mut curTy ← whnfForall (← inferType cur)
    while curTy.isForall do
      let .forallE _ pTy _ _ := curTy | break
      let pTy ← instantiateMVars pTy
      let proof? ← match_expr pTy with
        | Ne _ a b => regNe? a b
        | Not inner =>
          match inner.eq? with
          | some (_, a, b) => regNe? a b
          | none => findLocalProof? pTy
        | _ => findLocalProof? pTy
      let some p := proof? | do s.restore; return none
      cur := mkApp cur p
      curTy ← whnfForall (← inferType cur)
    let curTy' := normBvOfNat (← instantiateMVars curTy)
    if curTy'.eq?.isSome then
      if curTy' != curTy then
        if ← tryBool (withDefault <| isDefEq curTy curTy') then
          return some (← mkExpectedTypeHint cur curTy')
      return some cur
    s.restore
    return none
  catch _ =>
    s.restore
    return none

/-- Rewrite the main goal using any applicable quantified register-frame hint at `rv`. -/
private meta def applyRegFrameHints (rv : Expr) (rawHints : Array (TSyntax `term)) :
    TacticM Bool := do
  let mut changed := false
  for hStx in rawHints do
    let sElab ← saveState
    let hExpr? ← try
      let e ← Term.elabTerm hStx none
      Term.synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars e
      if e.hasMVar then sElab.restore; pure none else pure (some e)
    catch _ => sElab.restore; pure none
    let some hExpr := hExpr? | continue
    let some eqPrf ← instantiateRegFrameHint? hExpr rv | continue
    let g ← getMainGoal
    let tgt ← instantiateMVars (← g.getType)
    let sRw ← saveState
    let rwRes? ← try some <$> g.rewrite tgt eqPrf catch _ => sRw.restore; pure none
    if let some rwRes := rwRes? then
      let g' ← g.replaceTargetEq rwRes.eNew rwRes.eqProof
      replaceMainGoal (g' :: rwRes.mvarIds)
      changed := true
  return changed

/-- Build a proof of `p ∨ ¬ p`, preferring `Decidable.em` when an instance is available. -/
private meta def mkEmProof (p : Expr) : MetaM Expr := do
  if let some inst ← synthInstance? (mkApp (mkConst ``Decidable) p) then
    return mkApp2 (mkConst ``Decidable.em) p inst
  mkAppM ``Classical.em #[p]

/-- Close register-read, backing-slot, or `State` equality goals using `rv64_simps`, splitting
linearly (`k + 1` branches) on concrete written registers not already ruled out by local
inequalities, and normalizing `rawHints` fresh inside each post-`subst` context. -/
private meta def runRv64Regs (rawHints : Array (TSyntax `term)) : TacticM Unit := focus do
  withMainContext do
    let g ← getMainGoal
    if (← whnfR (← instantiateMVars (← g.getType))).isForall then
      evalTactic (← `(tactic| intros))
    let g ← getMainGoal
    if let some (eqTy, _, _) := (← whnfR (← instantiateMVars (← g.getType))).eq? then
      let eqTy ← whnfR eqTy
      if eqTy.isConstOf ``State then
        let [gPc, gRegs] ← g.apply (mkConst ``State.ext)
          | throwError "rv64_regs: unexpected goals from `State.ext`"
        setGoals [gPc]
        runSimpGoal rawHints
        if !(← getGoals).isEmpty then
          try evalTactic (← `(tactic| rfl)) catch _ => pure ()
        let pcRem ← getGoals
        let (_, gRegs') ← gRegs.intro1P
        setGoals (pcRem ++ [gRegs'])
      else if eqTy.isForall then
        let (_, g') ← (← g.apply (mkConst ``funext))[0]!.intro1P
        setGoals [g']
    let finishBranch (rv? : Option Expr) : TacticM Unit := withMainContext do
      runSimpGoal #[]
      if (← getGoals).isEmpty then return
      if let some rv := rv? then
        if ← applyRegFrameHints rv rawHints then
          runSimpGoal #[]
          if (← getGoals).isEmpty then return
      if !rawHints.isEmpty then
        runSimpGoal rawHints
        if (← getGoals).isEmpty then return
      try
        evalTactic (← `(tactic| first
          | assumption
          | rfl
          | simp only [State.read, BitVec.ofNat_eq_ofNat, BitVec.reduceEq, ↓reduceIte]))
      catch _ => pure ()
    let initGoals ← getGoals
    let mut leftover : List MVarId := []
    for g in initGoals do
      setGoals [g]
      let rem ← withMainContext do
        runSimpGoal #[]
        if (← getGoals).isEmpty then return ([] : List MVarId)
        let g ← getMainGoal
        let tgt ← instantiateMVars (← g.getType)
        let some (_, lhs, rhs) := tgt.eq? | return [g]
        let mut regs : Array Nat := #[]
        let mut regVar? : Option Expr := none
        for side in [lhs, rhs] do
          match_expr side with
          | State.read s r =>
            if regVar?.isNone then regVar? := some r
            regs ← collectWrittenRegs s regs
          | _ =>
            if let .app fn r := side then
              if let some s := unwrapStateRegs? fn then
                if regVar?.isNone then regVar? := some r
                regs ← collectWrittenRegs s regs
        let mut active := [g]
        let mut stuckPos : List MVarId := []
        if let some rv := regVar? then
          if rv.isFVar then
            let mut live : Array Nat := #[]
            for d in regs do
              if (← regNe? rv (mkBvLit 5 d)).isNone then
                live := live.push d
            for d in live do
              let mut next : List MVarId := []
              for ag in active do
                setGoals [ag]
                let emPrf ← mkEmProof (← mkEq rv (mkBvLit 5 d))
                let (hEm, ag') ← ag.note (← mkFreshUserName `hem) emPrf
                let subgoals ← ag'.cases hEm #[{ varNames := [← mkFreshUserName `hr] },
                  { varNames := [← mkFreshUserName `hr] }]
                match subgoals.toList with
                | [sPos, sNeg] =>
                  let hPos := sPos.fields[0]!.fvarId!
                  let gPos ← try subst sPos.mvarId hPos catch _ => pure sPos.mvarId
                  setGoals [gPos]
                  finishBranch none
                  stuckPos := stuckPos ++ (← getGoals)
                  next := next ++ [sNeg.mvarId]
                | ss => next := next ++ ss.map (·.mvarId)
              active := next
        let mut out : List MVarId := stuckPos
        for ag in active do
          setGoals [ag]
          finishBranch regVar?
          out := out ++ (← getGoals)
        return out
      leftover := leftover ++ rem
    setGoals leftover
    unless leftover.isEmpty do
      throwError "rv64_regs: could not close remaining register goal(s):\n{← getMainGoal}"

/-- Resolve `fetch32 mem pc = some word` via local hyp, peeling `write64`, `BytesAt`/`Loaded`,
or evaluating closed `ByteMemory`. -/
private meta partial def resolveFetch32 (mem pc : Expr) : TacticM (Option (Expr × Expr)) := do
  let mem ← instantiateMVars mem
  let pc ← instantiateMVars pc
  let lctx ← getLCtx
  -- 1. Direct local hypothesis `fetch32 mem pc = some word`
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let some (_, lhs, rhs) := (← instantiateMVars decl.type).eq? | continue
    let_expr fetch32 m p := lhs | continue
    let_expr Option.some _ w := rhs | continue
    if ← isDefEqBv m mem then
      if ← isDefEqBv p pc then
        return some (w, decl.toExpr)
      if let (some (64, pv), some (64, pcv)) := (← bitVecLit? p, ← bitVecLit? pc) then
        if pv == pcv then
          let res? ← try
            let heqSym ← mkEqSymm (← mkDecideProof (← mkEq p pc))
            let prf ← withDefault <|
              mkEqTrans (← mkCongrArg (mkApp (mkConst ``fetch32) mem) heqSym) decl.toExpr
            pure (some (w, prf))
          catch _ => pure none
          if res?.isSome then return res?
  -- 2. Peel `write64` layers using disjointness or quantified range separation hypotheses
  if let some (mem₀, wAddr, val) := match_expr mem with
      | write64 m a v => some (m, a, v)
      | _ => none then
    if let some (w, hf₀) ← resolveFetch32 mem₀ pc then
      let eqTy ← mkEq (mkApp2 (mkConst ``fetch32) mem pc) (mkApp2 (mkConst ``fetch32) mem₀ pc)
      if let some heq ← tryProveFetch32Write64 mem₀ wAddr val pc eqTy then
        if let some prf ← try some <$> withDefault (mkEqTrans heq hf₀) catch _ => pure none then
          return some (w, prf)
  -- 3. Local `BytesAt` (symbolic or concrete base, including `instructionBytes`)
  let pcVal? ← bitVecLit? pc
  for decl in lctx do
    if decl.isImplementationDetail then continue
    if let some res ← tryFetchFromLoadedHyp decl.toExpr decl.type mem pc pcVal? then
      return some res
  -- 4. Closed `mem` and `pc` evaluation (e.g. `Select.memory`)
  if !mem.hasFVar && !mem.hasMVar && !pc.hasFVar && !pc.hasMVar then
    try
      let lhs := mkApp2 (mkConst ``fetch32) mem pc
      let_expr Option.some _ w := ← whnfD lhs | return none
      let w' ← normBvLit w
      let target ← mkEq lhs (← mkAppM ``Option.some #[w'])
      if let some prf ← tryTacticOn target (← `(tactic| decide)) then
        return some (w', prf)
    catch _ => pure ()
  return none
where
  tryProveFetch32Write64 (mem₀ wAddr val pc eqTy : Expr) : TacticM (Option Expr) := do
    if let some h1 ← proveAddr? (← mkBv64SubGe 8 pc wAddr) then
      if let some h2 ← proveAddr? (← mkBv64SubGe 4 wAddr pc) then
        try
          return some (← withDefault <|
            mkAppM ``fetch32_write64_of_disjoint #[mem₀, wAddr, val, pc, h1, h2])
        catch _ => pure ()
    let (wb, wo) ← splitBaseOffset wAddr
    if let some hw ← proveBaseOffsetEq? wb wAddr wo then
      for decl in ← getLCtx do
        if decl.isImplementationDetail then continue
        let match? ← try
          withReducible <| forallTelescopeReducing decl.type fun xs body => do
            if xs.isEmpty then return none
            let_expr LE.le _ _ lenE subNat := body | return none
            let_expr BitVec.toNat _ subE := subNat | return none
            let_expr HSub.hSub _ _ _ _ posE baseE := subE | return none
            if posE != xs[0]! then return none
            unless ← isDefEqBv baseE wb do return none
            let some len ← getNatValue? (← whnfD lenE) | return none
            unless wo + 8 ≤ len do return none
            return some (len, xs.size - 1)
        catch _ => pure none
        if let some (len, nConds) := match? then
          let prf? ← try
            let hle ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit (wo + 8), mkNatLit len])
            withLocalDeclD `i (mkConst ``Nat) fun i => do
              let hiTy ← mkAppM ``LT.lt #[i, mkNatLit 4]
              withLocalDeclD `hi hiTy fun hi => do
                let pos ← mkBv64Add pc (mkBv64OfNat i)
                let mut app := mkApp decl.toExpr pos
                for _ in [:nConds] do
                  let .forallE _ rawCond _ _ := ← whnf (← inferType app) | return none
                  let condTy ← if rawCond.isAppOf ``Membership.mem then
                    whnfD rawCond else pure rawCond
                  let some hc ← proveAddr? condTy | return none
                  app := mkApp app hc
                let hafter ← mkAppM ``Nat.le_trans #[hle, app]
                let byteEq ← withDefault <| mkAppM ``write64_frame_base_offset
                  #[mem₀, wb, wAddr, val, pos, mkNatLit wo, hw, hafter]
                let full ← withDefault <|
                  mkAppM ``fetch32_congr #[pc, ← mkLambdaFVars #[i, hi] byteEq]
                if ← tryBool (withDefault <| isDefEq (← inferType full) eqTy) then
                  return some full
                return none
          catch _ => pure none
          if prf?.isSome then return prf?
    return none
  tryFetchFromBytesAt (loadedE base bytes pc : Expr) (pcVal? : Option (Nat × Nat)) :
      TacticM (Option (Expr × Expr)) := do
    let offAndEq? : Option (Nat × Expr) ← do
      if let (some (64, pcVal), some (64, baseVal)) := (pcVal?, ← bitVecLit? base) then
        let off := (pcVal + 2 ^ 64 - baseVal) % 2 ^ 64
        let heqTy ← mkEq (← mkBv64Add base (mkBvLit 64 off)) pc
        pure ((← tryTacticOn heqTy (← `(tactic| decide))).map (off, ·))
      else
        let (pcBase, off) ← splitBaseOffset pc
        if ← isDefEqBv pcBase base then
          pure ((← proveBaseOffsetEq? base pc off).map (off, ·))
        else pure none
    let some (off, heq) := offAndEq? | return none
    if off % 4 != 0 then return none
    -- Fast path for `BytesAt mem base (instructionBytes words)` (handles symbolic `words`).
    let bytes' ← instantiateMVars bytes
    if let some words := match_expr bytes' with
        | instructionBytes ws => some ws
        | _ => none then
      let fast? ← try
        let idx := off / 4
        if let some hBaseAlign ← proveAddr? (← mkAlignGoal base 4) then
          let getW ← mkAppM ``GetElem?.getElem? #[words, mkNatLit idx]
          let wordAndPrf? : Option (Expr × Expr) ← do
            let mut found : Option (Expr × Expr) := none
            for decl in ← getLCtx do
              if decl.isImplementationDetail then continue
              let some (_, l, r) := (← instantiateMVars decl.type).eq? | continue
              let_expr Option.some _ w := r | continue
              if ← tryBool (withDefault <| isDefEq l getW) then
                found := some (w, decl.toExpr)
                break
            if found.isSome then pure found
            else
              let_expr Option.some _ w := ← whnfD getW | pure none
              let w' ← normBvLit w
              let rhs ← mkAppM ``Option.some #[w']
              if ← tryBool (withDefault <| isDefEq getW rhs) then
                pure (some (w', ← mkEqRefl rhs))
              else pure none
          if let some (w, hAtIdx) := wordAndPrf? then
            let mulIdx ← mkAppM ``HMul.hMul #[mkNatLit 4, mkNatLit idx]
            let heqIdxTy ← mkEq (← mkBv64Add base (mkBv64OfNat mulIdx)) pc
            if ← tryBool (withDefault <| isDefEq (← inferType heq) heqIdxTy) then
              let prf ← withDefault <| mkAppOptM ``fetch_instructionBytes_eq
                #[some mem, some base, some pc, some words, some (mkNatLit idx), some w,
                  some loadedE, some heq, some hBaseAlign, some hAtIdx]
              pure (some (w, prf))
            else pure none
          else pure none
        else pure none
      catch _ => pure none
      if fast?.isSome then return fast?
    let some halign ← proveAddr? (← mkAlignGoal pc 4) | return none
    let getByte (k : Nat) : MetaM (Option Expr) := do
      let getE ← mkAppM ``GetElem?.getElem? #[bytes, mkNatLit k]
      let_expr Option.some _ b := ← whnfD getE | return none
      let rhs ← mkAppM ``Option.some #[← whnfD b]
      let prf ← mkEqRefl rhs
      if ← tryBool (withDefault <| isDefEq (← inferType prf) (← mkEq getE rhs)) then
        return some prf
      return none
    let some h0 ← getByte off | return none
    let some h1 ← getByte (off + 1) | return none
    let some h2 ← getByte (off + 2) | return none
    let some h3 ← getByte (off + 3) | return none
    let rawPrf ← withDefault <| mkAppM ``fetch32_of_bytesAt_eq
      #[loadedE, heq, halign, h0, h1, h2, h3]
    let_expr Option.some _ rawWord := (← inferType rawPrf).appArg! | return none
    let some (32, wordNat) ← bitVecLit? rawWord | return some (rawWord, rawPrf)
    let wordLit := mkBvLit 32 wordNat
    let wordEq ← mkDecideProof (← mkEq rawWord wordLit)
    let someConst := (mkConst ``Option.some [Level.zero]).app (mkBvType 32)
    return some (wordLit, ← mkEqTrans rawPrf (← mkCongrArg someConst wordEq))
  tryFetchFromLoadedHyp (hExpr hTy mem pc : Expr) (pcVal? : Option (Nat × Nat)) :
      TacticM (Option (Expr × Expr)) := do
    try
      let hTy ← instantiateMVars hTy
      let matchBytes? (ty : Expr) := match_expr ty with
        | BytesAt m base bytes => some (m, base, bytes)
        | _ => none
      let hit? ← match matchBytes? hTy with
        | some hit => pure (some hit)
        | none => pure (matchBytes? (← whnfD hTy))
      let some (m, base, bytes) := hit? | return none
      unless ← isDefEqBv m mem do return none
      tryFetchFromBytesAt hExpr base bytes pc pcVal?
    catch _ => return none

/-- Resolve `decodeRegister word = some instr` from context or kernel evaluation. -/
private meta def resolveDecodeRegister (word : Expr) : TacticM (Option (Expr × Expr)) := do
  let word ← instantiateMVars word
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let some (_, lhs, rhs) := (← instantiateMVars decl.type).eq? | continue
    let_expr Option.some _ val := rhs | continue
    try
      match_expr lhs with
      | decodeRegister w =>
        if ← isDefEqBv w word then return some (val, decl.toExpr)
      | RegisterInstruction.encode instr =>
        if ← isDefEqBv val word then
          return some (instr, ← withDefault <| mkAppM ``decodeRegister_encode #[decl.toExpr])
      | RegisterInstruction.encodeData instr =>
        if ← isDefEqBv val word then
          return some (instr, ← withDefault <| mkAppM ``decode_encodeData #[decl.toExpr])
      | _ => pure ()
    catch _ => pure ()
  if let some (clean, rhs) ← evalClosedDecode? ``decodeRegister normRegisterInstr word then
    return some (clean, ← mkEqRefl rhs)
  return none

/-- Resolve `decodeMemory word = some instr` from context or kernel evaluation. -/
private meta def resolveDecodeMemory (word : Expr) : TacticM (Option (Expr × Expr)) := do
  let word ← instantiateMVars word
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let some (_, lhs, rhs) := (← instantiateMVars decl.type).eq? | continue
    let_expr Option.some _ val := rhs | continue
    try
      match_expr lhs with
      | decodeMemory w =>
        if ← isDefEqBv w word then return some (val, decl.toExpr)
      | MemoryInstruction.encode instr =>
        if ← isDefEqBv val word then
          return some (instr, ← withDefault <| mkAppM ``decodeMemory_encode #[decl.toExpr])
      | _ => pure ()
    catch _ => pure ()
  if let some (rInstr, hdr) ← resolveDecodeRegister word then
    try
      return some (mkApp (mkConst ``MemoryInstruction.register) rInstr,
        ← withDefault <| mkAppOptM ``decodeMemory_of_decodeRegister
          #[some word, some rInstr, some hdr])
    catch _ => pure ()
  if let some (clean, rhs) ← evalClosedDecode? ``decodeMemory normMemoryInstr word then
    return some (clean, ← mkEqRefl rhs)
  return none

/-- Prove `read64 mem addr = some val`, returning `(val, proof)`. -/
private meta def resolveRead64 (env : SimpEnv) (mem addr : Expr) :
    MetaM (Option (Expr × Expr)) := do
  let query := mkApp2 (mkConst ``read64) mem addr
  let (simped, hsimp) ← simpExpr env query
  let_expr Option.some _ val := simped | do
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      let some (_, lhs, rhs) := (← instantiateMVars decl.type).eq? | continue
      let_expr Option.some _ val := rhs | continue
      if ← isDefEqBv lhs simped then
        if let some prf ← try some <$> withDefault (mkEqTrans hsimp decl.toExpr)
            catch _ => pure none then
          return some (val, prf)
    return none
  return some (val, hsimp)

/-- Prove the 8-byte mapped-and-writable guard for `SD` at `addr`. -/
private meta partial def resolveStoreAccess (mem writable addr : Expr) : TacticM (Option Expr) := do
  let mem ← instantiateMVars mem
  let addr ← instantiateMVars addr
  let lam ← withLocalDeclD `i (mkConst ``Nat) fun i => do
    let p ← mkBv64Add addr (mkBv64OfNat i)
    let mapped ← mkAppM ``Option.isSome #[mkApp mem p]
    mkLambdaFVars #[i] (← mkAppM ``and #[mapped, mkApp writable p])
  let target ← mkEq (← mkAppM ``List.all #[mkApp (mkConst ``List.range) (mkNatLit 8), lam])
    (mkConst ``Bool.true)
  if let some h ← findLocalProof? target then return some h
  if !target.hasFVar && !target.hasMVar then
    try return some (← mkDecideProof target) catch _ => pure ()
  if let some (mem₀, wAddr, wVal) := match_expr mem with
      | write64 m a v => some (m, a, v)
      | _ => none then
    if let some h₀ ← resolveStoreAccess mem₀ writable addr then
      try
        let prf ← withDefault <| mkAppOptM ``storeAccess_write64
          #[some mem₀, some writable, some wAddr, some wVal, some addr, some h₀]
        if ← tryBool (withDefault <| isDefEq (← inferType prf) target) then return some prf
      catch _ => pure ()
  let (base, off) ← splitBaseOffset addr
  let some haddr ← proveBaseOffsetEq? base addr off | return none
  let mut mappedHyps : Array (Expr × Nat) := #[]
  let mut allowedHyps : Array (Expr × Nat) := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let kind? ← try
      withReducible <| forallTelescopeReducing decl.type fun xs body => do
        if xs.size != 2 then return none
        let_expr LT.lt _ _ iE lenE := ← inferType xs[1]! | return none
        if iE != xs[0]! then return none
        let some len ← getNatValue? (← whnfD lenE) | return none
        let some (_, lhs, rhs) := body.eq? | return none
        unless rhs.isConstOf ``Bool.true do return none
        let expectedPos ← mkBv64Add base (mkBv64OfNat xs[0]!)
        match_expr lhs with
        | Option.isSome _ mApp =>
          if let .app m p := mApp then
            if (← isDefEqBv m mem) && (← isDefEqBv p expectedPos) then
              return some (true, len)
          return none
        | _ =>
          if let .app w p := lhs then
            if (← isDefEqBv w writable) && (← isDefEqBv p expectedPos) then
              return some (false, len)
          return none
    catch _ => pure none
    if let some (isMapped, len) := kind? then
      if isMapped then mappedHyps := mappedHyps.push (decl.toExpr, len)
      else allowedHyps := allowedHyps.push (decl.toExpr, len)
  if (← whnfR writable) matches .lam _ _ (.const ``Bool.true _) _ then
    let allTrue ← withLocalDeclD `i (mkConst ``Nat) fun i => do
      let hltTy ← mkAppM ``LT.lt #[i, mkNatLit (off + 8)]
      let eqTy ← mkEq (mkApp writable (← mkBv64Add base (mkBv64OfNat i))) (mkConst ``Bool.true)
      withLocalDeclD `hi hltTy fun hi => do
        mkLambdaFVars #[i, hi] (← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true)) eqTy)
    allowedHyps := allowedHyps.push (allTrue, off + 8)
  for (hm, lm) in mappedHyps do
    if off + 8 ≤ lm then
      for (ha, la) in allowedHyps do
        if off + 8 ≤ la then
          try
            let hInM ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit (off + 8), mkNatLit lm])
            let hInW ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit (off + 8), mkNatLit la])
            let prf ← withDefault <| mkAppOptM ``storeAccess_of_range_eq
              #[some mem, some writable, some base, some addr,
                some (mkNatLit lm), some (mkNatLit la), some (mkNatLit off),
                some haddr, some hm, some ha, some hInM, some hInW]
            if ← tryBool (withDefault <| isDefEq (← inferType prf) target) then return some prf
          catch _ => pure ()
  return none

/-- Prove `a = b` or `a ≠ b` for `BitVec 64` operands if decided by context or evaluation,
also returning the simplified operands `(a', ha)` and `(b', hb)` for reuse on `BEQ` split. -/
private meta def decideEq? (env : SimpEnv) (a b : Expr) :
    MetaM (Option (Bool × Expr) × (Expr × Expr) × (Expr × Expr)) := do
  let (a', ha) ← simpExpr env a
  let (b', hb) ← simpExpr env b
  let ret (r : Option (Bool × Expr)) := pure (r, (a', ha), (b', hb))
  let haSym ← mkEqSymm ha
  let hbSym ← mkEqSymm hb
  let liftEq (h : Expr) : MetaM Expr := withDefault do
    mkEqTrans ha (← mkEqTrans h hbSym)
  let liftNe (h : Expr) : MetaM Expr := withDefault do
    withLocalDeclD `heq (← mkEq a b) fun heq => do
      mkLambdaFVars #[heq] (mkApp h (← mkEqTrans haSym (← mkEqTrans heq hb)))
  if ← isDefEqBv a' b' then
    return ← ret (some (true, ← withDefault <| mkEqTrans ha hbSym))
  let eqTy ← mkEq a' b'
  let neTy ← mkAppM ``Ne #[a', b']
  let eqRev ← mkEq b' a'
  try
    if let some h ← findLocalProof? eqTy then return ← ret (some (true, ← liftEq h))
    if let some h ← findLocalProof? eqRev then return ← ret (some (true, ← liftEq (← mkEqSymm h)))
    for q in [neTy, mkNot eqTy] do
      if let some h ← findLocalProof? q then return ← ret (some (false, ← liftNe h))
    for q in [← mkAppM ``Ne #[b', a'], mkNot eqRev] do
      if let some h ← findLocalProof? q then
        return ← ret (some (false, ← liftNe (← mkAppM ``Ne.symm #[h])))
  catch _ => pure ()
  if let (some (64, av), some (64, bv)) := (← bitVecLit? a', ← bitVecLit? b') then
    try
      if av == bv then return ← ret (some (true, ← liftEq (← mkDecideProof eqTy)))
      else return ← ret (some (false, ← liftNe (← mkDecideProof neTy)))
    catch _ => pure ()
  if !eqTy.hasFVar && !eqTy.hasMVar then
    if let some h ← tryTacticOn eqTy (← `(tactic| decide)) then
      return ← ret (some (true, ← liftEq h))
    if let some h ← tryTacticOn neTy (← `(tactic| decide)) then
      return ← ret (some (false, ← liftNe h))
  let bv64 := mkBvType 64
  let matchPair (x' hx y' hy h : Expr) (isNeg : Bool) : MetaM (Option (Bool × Expr)) := do
    unless (← isDefEqBv x' a') && (← isDefEqBv y' b') do return none
    try
      let hxSym ← mkEqSymm hx
      let hySym ← mkEqSymm hy
      if isNeg then
        let prf ← withDefault do
          withLocalDeclD `heq (← mkEq a b) fun heq => do
            let inner ← mkEqTrans hx (← mkEqTrans haSym (← mkEqTrans heq (← mkEqTrans hb hySym)))
            mkLambdaFVars #[heq] (mkApp h inner)
        return some (false, prf)
      else
        return some (true, ← withDefault <|
          mkEqTrans ha (← mkEqTrans hxSym (← mkEqTrans h (← mkEqTrans hy hbSym))))
    catch _ => return none
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let dty ← instantiateMVars decl.type
    let entry? := match_expr dty with
      | Eq α x y => some (α, x, y, false)
      | Ne α x y => some (α, x, y, true)
      | Not p => p.eq?.map fun (α, x, y) => (α, x, y, true)
      | _ => none
    let some (α, x, y, isNeg) := entry? | continue
    unless ← tryBool (withDefault <| isDefEq α bv64) do continue
    let (x', hx) ← simpExpr env x
    let (y', hy) ← simpExpr env y
    if let some res ← matchPair x' hx y' hy decl.toExpr isNeg then return ← ret (some res)
    let hSym? ← try
      some <$> if isNeg then mkAppM ``Ne.symm #[decl.toExpr] else mkEqSymm decl.toExpr
    catch _ => pure none
    if let some hSym := hSym? then
      if let some res ← matchPair y' hy x' hx hSym isNeg then return ← ret (some res)
  ret none

/-- Prove `target.toNat % m = 0` from local hypotheses, hints, or modular offset addition. -/
private meta def resolveAlign (target : Expr) (m : Nat) (rawHints : Array (TSyntax `term)) :
    TacticM (Option Expr) := do
  let goalTy ← mkAlignGoal target m
  if let some h ← proveAddr? goalTy then return some h
  if !rawHints.isEmpty then
    if let some h ← tryTacticOn goalTy (← `(tactic| rv64_addr [$[$rawHints],*])) then
      return some h
  let (base, off) ← splitBaseOffset target
  if off % m == 0 then
    if let some heq ← proveBaseOffsetEq? base target off then
      if let some hb ← proveAddr? (← mkAlignGoal base m) then
        try
          let hm ← mkDecideProof (← mkAppM ``Dvd.dvd #[mkNatLit m, ← mkPow64])
          let hk ← mkDecideProof (← mkAppM ``Dvd.dvd #[mkNatLit m, mkNatLit off])
          let prf ← mkAppM ``aligned_add_of_dvd #[hm, hb, hk]
          let fn ← withLocalDeclD `x (mkBvType 64) fun x => do
            mkLambdaFVars #[x] (← mkAppM ``HMod.hMod #[← mkAppM ``BitVec.toNat #[x], mkNatLit m])
          return some (← withDefault <| mkEqTrans (← mkCongrArg fn (← mkEqSymm heq)) prf)
        catch _ => pure ()
  return none

/-- Simplify a `JALR` target `(src + sext imm) &&& ~~~1`, clearing bit 0 when even. -/
private meta def simplifyJalrTarget (env : SimpEnv) (sumE : Expr)
    (rawHints : Array (TSyntax `term)) : TacticM (Expr × Expr) := do
  let mask ← mkAppM ``Complement.complement #[mkBvLit 64 1]
  let rawTarget ← mkAppM ``HAnd.hAnd #[sumE, mask]
  let (sumS, hsum) ← simpExpr env sumE
  if let some hEven ← resolveAlign sumS 2 rawHints then
    try
      let hclr ← mkAppM ``and_not_one_eq_self #[hEven]
      let andFn ← withLocalDeclD `x (mkBvType 64) fun x => do
        mkLambdaFVars #[x] (← mkAppM ``HAnd.hAnd #[x, mask])
      return (sumS, ← withDefault <| mkEqTrans (← mkCongrArg andFn hsum) hclr)
    catch _ => pure ()
  simpExpr env rawTarget

private meta def mkBranchTag (base suffix : Name) : Name :=
  if base.isAnonymous then suffix else base ++ suffix

/-- Apply a single-step transition proof `hstep : lts.Tr s obs t` to `AngelicWP`, `MTr`, or `Tr`,
updating only the main goal. -/
private meta def applyStepProof (hstep : Expr) (mode : Name) : TacticM Unit := do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  if mode == ``LTS.AngelicWP then
    let_expr LTS.AngelicWP _ _ _ _ qExpr := tgt
      | throwError "rv64_step: internal AngelicWP mismatch"
    let stepApp ← mkAppOptM ``LTS.AngelicWP.step
      #[none, none, none, none, none, none, some qExpr, some hstep]
    replaceMainGoal (← g.apply stepApp)
  else if mode == ``LTS.MTr then
    let stepApp ← mkAppOptM ``LTS.MTr.stepL
      #[none, none, none, none, none, none, none, none, some hstep]
    replaceMainGoal (← g.apply stepApp)
  else if ← tryBool (withDefault <| isDefEq (← inferType hstep) tgt) then
    g.assign hstep
    replaceMainGoal []
  else
    replaceMainGoal (← g.apply hstep)

/-- Outcome of attempting a single symbolic step. -/
private meta inductive StepOutcome where
  | stepped
  | atUntil
  | stuck

/-- Execute a decoded `RegisterInstruction` for either `memoryLTS` (`writable? = some w`, lifted
through `memoryStep_of_registerStep`) or `registerLTS` (`writable? = none`). -/
private meta def stepRegisterInstr (env : SimpEnv) (writable? : Option Expr) (mode : Name)
    (regsE pc word hpc hf hd rInstr : Expr)
    (allowSplit : Bool) (rawHints : Array (TSyntax `term))
    (fail : MessageData → TacticM StepOutcome) : TacticM StepOutcome := do
  let four := mkBvLit 64 4
  let regHd ← match writable? with
    | some _ =>
      try
        withDefault <| mkAppOptM ``decodeRegister_of_decodeMemory #[some word, some rInstr, some hd]
      catch e => return ← fail e.toMessageData
    | none => pure hd
  let finish (regThm : Name) (args : Array Expr) : TacticM StepOutcome := do
    let s ← saveState
    try
      let regPf ← withDefault <| mkAppM regThm args
      let stepPf ← match writable? with
        | some w => withDefault <| mkAppM ``memoryLTS_tr_of_registerLTS #[w, regPf]
        | none => pure regPf
      applyStepProof stepPf mode
      return .stepped
    catch e =>
      s.restore
      fail e.toMessageData
  let rInstr ← whnfD rInstr
  match_expr rInstr with
  | RegisterInstruction.register op _ src1 src2 =>
    let r1 := mkApp2 (mkConst ``State.read) regsE src1
    let r2 := mkApp2 (mkConst ``State.read) regsE src2
    let (_, hval) ← simpExpr env (mkApp3 (mkConst ``RegisterOp.eval) op r1 r2)
    let (_, hnext) ← simpExpr env (← mkBv64Add pc four) (pcMode := true)
    finish ``registerStep_register_eq #[hpc, hf, regHd, hval, hnext]
  | RegisterInstruction.addi _ src imm =>
    let r1 := mkApp2 (mkConst ``State.read) regsE src
    let sext ← mkAppM ``BitVec.signExtend #[mkNatLit 64, imm]
    let (_, hval) ← simpExpr env (← mkBv64Add r1 sext)
    let (_, hnext) ← simpExpr env (← mkBv64Add pc four) (pcMode := true)
    finish ``registerStep_addi_eq #[hpc, hf, regHd, hval, hnext]
  | RegisterInstruction.jal _ imm =>
    let sext ← mkAppM ``BitVec.signExtend #[mkNatLit 64, imm]
    let (_, hlink) ← simpExpr env (← mkBv64Add pc four) (pcMode := true)
    let (target, htarget) ← simpExpr env (← mkBv64Add pc sext) (pcMode := true)
    let some halign ← resolveAlign target 4 rawHints
      | return ← fail m!"could not prove 4-byte alignment of JAL target{indentExpr target}"
    finish ``registerStep_jal_eq #[hpc, hf, regHd, hlink, htarget, halign]
  | RegisterInstruction.jalr _ src imm =>
    let r1 := mkApp2 (mkConst ``State.read) regsE src
    let sext ← mkAppM ``BitVec.signExtend #[mkNatLit 64, imm]
    let (_, hlink) ← simpExpr env (← mkBv64Add pc four) (pcMode := true)
    let (target, htarget) ← simplifyJalrTarget env (← mkBv64Add r1 sext) rawHints
    let some halign ← resolveAlign target 4 rawHints
      | return ← fail m!"could not prove 4-byte alignment of JALR target{indentExpr target}"
    finish ``registerStep_jalr_eq #[hpc, hf, regHd, hlink, htarget, halign]
  | RegisterInstruction.beq src1 src2 imm =>
    let r1 := mkApp2 (mkConst ``State.read) regsE src1
    let r2 := mkApp2 (mkConst ``State.read) regsE src2
    let sext ← mkAppM ``BitVec.signExtend #[mkNatLit 64, imm]
    let takeBranch (heq : Expr) : TacticM StepOutcome := do
      let (target, htarget) ← simpExpr env (← mkBv64Add pc sext) (pcMode := true)
      let some halign ← resolveAlign target 4 rawHints
        | return ← fail m!"could not prove 4-byte alignment of BEQ target{indentExpr target}"
      finish ``registerStep_beq_true_eq #[hpc, hf, regHd, heq, htarget, halign]
    let skipBranch (hne : Expr) : TacticM StepOutcome := do
      let (_, hnext) ← simpExpr env (← mkBv64Add pc four) (pcMode := true)
      finish ``registerStep_beq_false_eq #[hpc, hf, regHd, hne, hnext]
    let (dec?, (r1', hr1), (r2', hr2)) ← decideEq? env r1 r2
    match dec? with
    | some (true, heq) => takeBranch heq
    | some (false, hne) => skipBranch hne
    | none =>
      if !allowSplit then
        return ← fail m!"BEQ condition is undecided at PC{indentExpr pc}"
      let saved ← saveState
      try
        let hr1Sym ← mkEqSymm hr1
        let hr2Sym ← mkEqSymm hr2
        let g ← getMainGoal
        let baseTag ← g.getTag
        let emPrf ← mkEmProof (← mkEq r1' r2')
        let (hEm, g') ← g.note (← mkFreshUserName `hem) emPrf
        let subgoals ← g'.cases hEm #[{ varNames := [← mkFreshUserName `hbeq] },
          { varNames := [← mkFreshUserName `hbeq] }]
        let [sPos, sNeg] := subgoals.toList | do saved.restore; return .stuck
        sPos.mvarId.setTag (mkBranchTag baseTag `pos)
        sNeg.mvarId.setTag (mkBranchTag baseTag `neg)
        setGoals [sPos.mvarId]
        let gsPos ← withMainContext do
          let heq ← withDefault <| mkEqTrans hr1 (← mkEqTrans sPos.fields[0]! hr2Sym)
          match ← takeBranch heq with
          | .stepped => getGoals
          | _ => throwError "rv64_step: taken BEQ branch failed"
        setGoals [sNeg.mvarId]
        let gsNeg ← withMainContext do
          let hne ← withDefault do
            withLocalDeclD `heq (← mkEq r1 r2) fun heq => do
              mkLambdaFVars #[heq]
                (mkApp sNeg.fields[0]! (← mkEqTrans hr1Sym (← mkEqTrans heq hr2)))
          match ← skipBranch hne with
          | .stepped => getGoals
          | _ => throwError "rv64_step: untaken BEQ branch failed"
        setGoals (gsPos ++ gsNeg)
        return .stepped
      catch e =>
        saved.restore
        fail e.toMessageData
  | _ => fail m!"unsupported register instruction{indentExpr rInstr}"

/-- Execute one RV64I instruction on the main `LTS.AngelicWP`, `LTS.MTr`, or `LTS.Tr` goal. -/
private meta def stepOne (env : SimpEnv) (allowSplit : Bool) (rawHints : Array (TSyntax `term))
    (untilPc'? : Option Expr := none) (failMsg : Bool := true) : TacticM StepOutcome :=
  focus <| withMainContext do
    let fail (msg : MessageData) : TacticM StepOutcome := do
      if failMsg then throwError "rv64_step: {msg}" else return .stuck
    let g ← getMainGoal
    let tgt ← instantiateMVars (← g.getType)
    let some (mode, lts, state) ←
      match_expr tgt with
      | LTS.AngelicWP _ _ lts s _ => pure (some (``LTS.AngelicWP, lts, s))
      | LTS.MTr _ _ lts s tr _ =>
        if (← whnfR tr).isAppOf ``List.nil && !failMsg then pure none
        else pure (some (``LTS.MTr, lts, s))
      | LTS.Tr _ _ lts s _ _ => pure (some (``LTS.Tr, lts, s))
      | _ => pure none
      | return ← fail m!"expected `LTS.AngelicWP`, `LTS.MTr`, or `LTS.Tr` goal, got{indentExpr tgt}"
    let lts ← whnfR (← instantiateMVars lts)
    let state ← instantiateMVars state
    let (writable?, regsE, mem) ← match_expr lts with
      | memoryLTS writable =>
        let (r, m) := match_expr state with
          | MemoryState.mk r m => (r, m)
          | _ => (mkApp (mkConst ``MemoryState.registers) state,
                  mkApp (mkConst ``MemoryState.memory) state)
        pure (some writable, r, m)
      | registerLTS mem => pure (none, state, mem)
      | _ => return ← fail m!"LTS is neither `memoryLTS` nor `registerLTS`:{indentExpr lts}"
    let (pc, hpc) ← simpExpr env (mkApp (mkConst ``State.pc) regsE)
    if let some stopPc' := untilPc'? then
      if ← isDefEqBv pc stopPc' then return .atUntil
    let some (word, hf) ← resolveFetch32 mem pc
      | return ← fail m!"could not resolve `fetch32` at PC{indentExpr pc}"
    let four := mkBvLit 64 4
    let effAddr (base imm : Expr) : MetaM (Expr × Expr) := do
      let rb := mkApp2 (mkConst ``State.read) regsE base
      let sext ← mkAppM ``BitVec.signExtend #[mkNatLit 64, imm]
      simpExpr env (← mkBv64Add rb sext)
    let finishMem (thm : Name) (args : Array Expr) : TacticM StepOutcome := do
      let s ← saveState
      try
        applyStepProof (← withDefault <| mkAppM thm args) mode
        return .stepped
      catch e =>
        s.restore
        fail e.toMessageData
    match writable? with
    | none =>
      let some (rInstr, hd) ← resolveDecodeRegister word
        | return ← fail m!"could not decode instruction word{indentExpr word}"
      stepRegisterInstr env none mode regsE pc word hpc hf hd rInstr allowSplit rawHints fail
    | some writable =>
      let some (instr, hd) ← resolveDecodeMemory word
        | return ← fail m!"could not decode instruction word{indentExpr word}"
      let instr ← whnfD instr
      match_expr instr with
      | MemoryInstruction.register rInstr =>
        stepRegisterInstr env (some writable) mode regsE pc word hpc hf hd rInstr
          allowSplit rawHints fail
      | MemoryInstruction.ld _ base imm =>
        let (addr, haddr) ← effAddr base imm
        let some halign ← resolveAlign addr 8 rawHints
          | return ← fail m!"could not prove 8-byte alignment of LD address{indentExpr addr}"
        let some (_, hread) ← resolveRead64 env mem addr
          | return ← fail m!"could not resolve `read64` at LD address{indentExpr addr}"
        let (_, hnext) ← simpExpr env (← mkBv64Add pc four) (pcMode := true)
        finishMem ``memoryStep_ld_eq #[writable, hpc, hf, hd, haddr, halign, hread, hnext]
      | MemoryInstruction.sd src base imm =>
        let (addr, haddr) ← effAddr base imm
        let (_, hval) ← simpExpr env (mkApp2 (mkConst ``State.read) regsE src)
        let some halign ← resolveAlign addr 8 rawHints
          | return ← fail m!"could not prove 8-byte alignment of SD address{indentExpr addr}"
        let some haccess ← resolveStoreAccess mem writable addr
          | return ← fail m!"could not prove mapped/writable store guard at{indentExpr addr}"
        let (_, hnext) ← simpExpr env (← mkBv64Add pc four) (pcMode := true)
        finishMem ``memoryStep_sd_eq #[writable, hpc, hf, hd, haddr, hval, halign, haccess, hnext]
      | _ => fail m!"unsupported memory instruction{indentExpr instr}"

/-- Shared implementation of `rv64_exec`, operating strictly inside `focus`. -/
private meta def runRv64Exec (n? : Option (TSyntax `num)) (allowSplit : Bool)
    (u? : Option (TSyntax `term)) (rawHints : Array (TSyntax `term)) : TacticM Unit := focus do
  withMainContext do
    let fuel := match n? with | some n => n.getNat | none => 64
    let maxBranches := 16
    let env ← buildSimpEnv rawHints
    let untilPc'? ← match u? with
      | some u =>
        let e ← Term.elabTerm u (some (mkBvType 64))
        Term.synthesizeSyntheticMVarsNoPostponing
        let (e', _) ← simpExpr env (← instantiateMVars e)
        pure (some e')
      | none => pure none
    let g0 ← getMainGoal
    let tgt0 ← instantiateMVars (← g0.getType)
    if let some lam := (match_expr tgt0 with | Exists _ f => some f | _ => none) then
      let wpTy? ← lambdaBoundedTelescope lam 1 fun xs body1 => do
        if xs.size != 1 then return none
        let v0 := xs[0]!
        match_expr body1 with
        | Exists _ finLam =>
          lambdaBoundedTelescope finLam 1 fun ys body2 => do
            if ys.size != 1 then return none
            let finVar := ys[0]!
            let_expr And mtrE postE := body2 | return none
            let_expr LTS.MTr _ _ lts s tr' fin' := mtrE | return none
            if tr' != v0 || fin' != finVar then return none
            if lts.containsFVar v0.fvarId! || lts.containsFVar finVar.fvarId! ||
                s.containsFVar v0.fvarId! || s.containsFVar finVar.fvarId! then
              return none
            let q ← mkLambdaFVars #[finVar, v0] postE
            some <$> mkAppM ``LTS.AngelicWP #[lts, s, q]
        | _ => return none
      if let some wpTy := wpTy? then
        replaceMainGoal [← g0.change wpTy]
      else
        let fixedPrf? ← lambdaBoundedTelescope lam 1 fun xs body1 => do
          if xs.size != 1 then return none
          let finVar := xs[0]!
          let_expr And mtrE postE := body1 | return none
          let_expr LTS.MTr _ _ lts s traceE fin' := mtrE | return none
          if fin' != finVar || traceE.containsFVar finVar.fvarId! ||
              lts.containsFVar finVar.fvarId! || s.containsFVar finVar.fvarId! then
            return none
          let pLam ← mkLambdaFVars #[finVar] postE
          some <$> mkAppOptM ``LTS.AngelicWP.to_exists_fixed
            #[none, none, some lts, some s, some traceE, some pLam]
        if let some fixedApp := fixedPrf? then
          replaceMainGoal (← g0.apply fixedApp)
    let mut tookAny := false
    let mut hitUntil := false
    let mut queue ← getGoals
    let mut remaining : List MVarId := []
    for _ in [:fuel] do
      if queue.isEmpty then break
      let mut nextQueue : List MVarId := []
      let mut pending := queue
      while !pending.isEmpty do
        let g :: rest := pending | break
        pending := rest
        setGoals [g]
        let inFlight := remaining.length + nextQueue.length + rest.length + 1
        let canSplit := allowSplit && inFlight < maxBranches
        match ← stepOne env canSplit rawHints untilPc'? false with
        | .stepped =>
          tookAny := true
          nextQueue := nextQueue ++ (← getGoals)
        | .atUntil =>
          hitUntil := true
          remaining := remaining ++ [g]
        | .stuck =>
          remaining := remaining ++ [g]
      queue := nextQueue
    remaining := remaining ++ queue
    let mut closedAny := false
    let mut finalGoals : List MVarId := []
    for g in remaining do
      setGoals [g]
      if (← withMainContext <| instantiateMVars (← g.getType)).isAppOf ``LTS.MTr then
        let s ← saveState
        try
          evalTactic (← `(tactic| exact .refl))
          closedAny := true
          continue
        catch _ => s.restore
      finalGoals := finalGoals ++ [g]
    setGoals finalGoals
    if fuel > 0 && !tookAny && !hitUntil && !closedAny then
      if finalGoals.isEmpty then
        throwError "rv64_exec: no goals to execute"
      let _ ← stepOne env allowSplit rawHints untilPc'? true

end SymbolicExec

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| rv64_simp $[[$args,*]]? $[$loc]?) => withMainContext do
    let mut out : Array SymbolicExec.SimpArg := #[]
    if let some xs := args then
      for a in xs.getElems do
        match a with
        | `(Lean.Parser.Tactic.simpLemma| $t:term) =>
          let t' ← SymbolicExec.normSimpTerm t
          out := out.push (← `(Lean.Parser.Tactic.simpLemma| $t':term))
        | `(Lean.Parser.Tactic.simpLemma| ← $t:term) =>
          let t' ← SymbolicExec.normSimpTerm t
          out := out.push (← `(Lean.Parser.Tactic.simpLemma| ← $t':term))
        | _ => out := out.push a
    evalTactic (← liftMacroM <| SymbolicExec.mkRv64SimpStx out loc)

/-- Close RV64I register-read, backing-slot, quantified register-frame, and `State` equality goals
without unfolding `State.write` into raw `if`-chains. -/
syntax (name := rv64Regs) "rv64_regs" (" [" term,* "]")? : tactic

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| rv64_regs $[[$hs,*]]?) => do
    let rawHints := match hs with | some xs => xs.getElems | none => #[]
    SymbolicExec.runRv64Regs rawHints

/-- Transport a memory assertion (`BytesAt`, `WordsAt`, `read64`, `fetch32`, or `DependsOn`)
across a `Set.EqOn` or pointwise frame hypothesis `hf` (trying both `hf` and `hf.symm`). -/
syntax (name := rv64Keep)
  "rv64_keep " term " using " term (" with " "[" term,* "]")? : tactic

open Lean Meta Elab Tactic in
elab_rules : tactic
  | `(tactic| rv64_keep $h:term using $hf:term $[with [$hs,*]]?) => focus <| withMainContext do
    let supplied ← Term.elabTerm hf none
    Term.synthesizeSyntheticMVarsNoPostponing
    let supplied ← instantiateMVars supplied
    let suppliedTy ← whnfR (← instantiateMVars (← inferType supplied))
    let frameIdent ← mkFreshUserName `rv64KeepFrame
    if suppliedTy.isAppOf ``Set.EqOn then
      let (_, goal) ← (← getMainGoal).note frameIdent supplied (some suppliedTy)
      replaceMainGoal [goal]
    else
      let (proof, frameType) ← forallTelescopeReducing suppliedTy fun xs conclusion => do
        unless xs.size == 2 do
          throwError "rv64_keep: expected `Set.EqOn` or `∀ pos, P pos → after pos = before pos`"
        let some (_, lhs, rhs) := conclusion.eq? |
          throwError "rv64_keep: expected a memory equality in frame hypothesis"
        let predicate ← mkLambdaFVars #[xs[0]!] (← inferType xs[1]!)
        let reads ← mkAppM ``Set.ofPred #[predicate]
        let after ← mkLambdaFVars #[xs[0]!] lhs
        let before ← mkLambdaFVars #[xs[0]!] rhs
        let frameType ← mkAppM ``Set.EqOn #[after, before, reads]
        let proof ← mkLambdaFVars xs (mkAppN supplied xs)
        let .lam n domain body _ := proof | throwError "rv64_keep: expected address binder"
        return (Expr.lam n domain body .implicit, frameType)
      let (_, goal) ← (← getMainGoal).note frameIdent proof (some frameType)
      replaceMainGoal [goal]
    let fId := mkIdent frameIdent
    let hintElems := match hs with | some xs => xs.getElems | none => #[]
    let hintTacs ← hintElems.mapM fun e => `(tactic| exact $e _a _ha)
    let mut baseSpan ← `(tactic| first | assumption | rv64_addr)
    for ht in hintTacs.reverse do
      baseSpan ← `(tactic| first | $ht:tactic | $baseSpan:tactic)
    let spanTac ← `(tactic| (
      intro _a _ha
      try simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, byteRange, Nat.not_lt] at _ha ⊢
      $baseSpan:tactic))
    let mut depTacs ← `(tactic| fail)
    for e in hintElems.reverse do
      depTacs ← `(tactic| first
        | exact dependsOn_of_eqOn $e $h $fId (by $spanTac:tactic)
        | exact dependsOn_of_eqOn $e $h ($fId).symm (by $spanTac:tactic)
        | $depTacs:tactic)
    evalTactic (← `(tactic| first
      | exact BytesAt.eqOn $h $fId (by $spanTac:tactic)
      | exact BytesAt.eqOn $h ($fId).symm (by $spanTac:tactic)
      | exact WordsAt.eqOn $h $fId (by $spanTac:tactic)
      | exact WordsAt.eqOn $h ($fId).symm (by $spanTac:tactic)
      | exact (read64_eqOn $fId (by $spanTac:tactic)).trans $h
      | exact (read64_eqOn ($fId).symm (by $spanTac:tactic)).trans $h
      | exact (fetch32_eqOn $fId (by $spanTac:tactic)).trans $h
      | exact (fetch32_eqOn ($fId).symm (by $spanTac:tactic)).trans $h
      | $depTacs:tactic))

/-- Execute one RV64I instruction on an `LTS.AngelicWP`, `LTS.MTr`, or `LTS.Tr` goal over
`memoryLTS` or `registerLTS`. Pass `-split` to refuse splitting undecided `BEQ` branches. -/
syntax (name := rv64Step) "rv64_step" (ppSpace "-split")? (" [" term,* "]")? : tactic

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| rv64_step -split $[[$hs,*]]?) => focus <| withMainContext do
    let rawHints := match hs with | some xs => xs.getElems | none => #[]
    let env ← SymbolicExec.buildSimpEnv rawHints
    let _ ← SymbolicExec.stepOne env false rawHints none true
  | `(tactic| rv64_step $[[$hs,*]]?) => focus <| withMainContext do
    let rawHints := match hs with | some xs => xs.getElems | none => #[]
    let env ← SymbolicExec.buildSimpEnv rawHints
    let _ ← SymbolicExec.stepOne env true rawHints none true

/-- Execute straight-line RV64I instructions repeatedly (default fuel 64, branch cap 16), stopping
at `(until := pc)`, an undecided branch under `-split` or at the branch cap, or when fetch/decode
no longer applies. On existential execution goals (`∃ trace finish, ...` or `∃ finish, ...`),
enters `LTS.AngelicWP`. -/
syntax (name := rv64Exec) "rv64_exec" (ppSpace num)? (ppSpace "-split")?
  (ppSpace "(" "until" " := " term ")")? (" [" term,* "]")? : tactic

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| rv64_exec $[$n?]? -split $[(until := $u?)]? $[[$hs,*]]?) =>
    SymbolicExec.runRv64Exec n? false u? (match hs with | some xs => xs.getElems | none => #[])
  | `(tactic| rv64_exec $[$n?]? $[(until := $u?)]? $[[$hs,*]]?) =>
    SymbolicExec.runRv64Exec n? true u? (match hs with | some xs => xs.getElems | none => #[])

/-- Compose a callee or loop specification (`LTS.AngelicWP`, `LTS.MTr`, or existential
`∃ trace finish, lts.MTr s trace finish ∧ R finish trace`) onto the current `LTS.AngelicWP` goal,
discharging trivial side goals with `assumption`, `rfl`, `rv64_simp`, and `rv64_addr`. -/
syntax (name := rv64Call) "rv64_call " term (" with " "[" term,* "]")? : tactic

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| rv64_call $spec:term $[with [$hs,*]]?) => focus <| withMainContext do
    let simpTac ← match hs with
      | some xs =>
        let elems := xs.getElems
        if elems.isEmpty then `(tactic| rv64_simp)
        else
          let sargs ← elems.mapM fun h => `(Lean.Parser.Tactic.simpLemma| $h:term)
          `(tactic| rv64_simp [$[$sargs],*])
      | none => `(tactic| rv64_simp)
    evalTactic (← `(tactic| first
      | refine LTS.AngelicWP.bind ($spec) ?_
      | refine LTS.AngelicWP.of_mTr ($spec) ?_))
    let gs ← getGoals
    let total := gs.length
    let mut rem : List MVarId := []
    for (sg, idx) in gs.zipIdx do
      let sgTy ← sg.withContext do instantiateMVars (← sg.getType)
      let isCont := idx + 1 == total && (sgTy.isForall || sgTy.isAppOf ``LTS.AngelicWP)
      if isCont then
        rem := rem ++ [sg]
      else
        setGoals [sg]
        let isAddrGoal := (sgTy.find? fun e =>
          e.isConstOf ``HMod.hMod || e.isConstOf ``LE.le || e.isConstOf ``LT.lt ||
          e.isConstOf ``Ne || e.isConstOf ``HAnd.hAnd).isSome
        let solved ← withMainContext do
          try
            if let some h ← SymbolicExec.findLocalProof? sgTy then
              sg.assign h
              setGoals []
              return true
            else if isAddrGoal then
              evalTactic (← `(tactic| first
                | rfl | ($simpTac; done) | (rv64_addr; done) | assumption))
            else
              evalTactic (← `(tactic| first | rfl | ($simpTac; done) | assumption))
            return (← getGoals).isEmpty
          catch _ => return false
        unless solved do
          let openGs ← (← getGoals).filterM fun m => return !(← m.isAssigned)
          rem := rem ++ openGs
    setGoals rem

end Cslib.RISCV.RV64I
