/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.CostedIR.WordRAM.PersistentMap.Get
import CslibFrontier.Computability.CostedIR.WordRAM.PersistentMap.Set
import CslibFrontierTests.Computability.CostedIRPersistentMap
meta import CslibFrontier.Computability.CostedIR.WordRAM.PersistentMap.Get
meta import CslibFrontier.Computability.CostedIR.WordRAM.PersistentMap.Set
meta import CslibFrontierTests.Computability.CostedIRPersistentMap

/-!
# Runtime persistence and rebalancing tests of `CostedIR.WordRAM.PersistentMap.Set`

Concrete executable `#guard` (`Code.eval`) tests and proof-level witness for `mSetCode`:

1. Empty-map insertion (`42 ↦ 420`), verifying allocated node fields `[42, 420, 0, 0, 1, 1]`
   and subsequent `mGetCode` lookup;
2. Existing-key overwrite (`10 ↦ 999` over `10 ↦ 100`) and persistence of the old root;
3. Capacity-overflow refusal at `cap = 1` returning the existing root pointer unchanged;
4. Sequential multi-insert sequence triggering left-right double rotation, right-left double
   rotation, left-left single rotation, height/size invariants, and key overwrite while preserving
   all historical map roots in the append-only arena;
5. Proof-level satisfiability witness instantiating `mSet_execWithin` on `natOrdRealization`.
-/

open Cslib Cslib.Computability.CostedIR Cslib.DataStructure Cslib.WordRAM
open CslibFrontierTests.Computability.CostedIRPersistentMap

set_option linter.privateModule false
set_option linter.hashCommand false

private def natMGetCode : Code .standard 16 :=
  mGetCode (natOrdRealization emptyOI₀ (emptyBRep (w := 16))).toOrdCode

private def natMSetCode (cap : ℕ) : Code .standard 47 :=
  mSetCode cap (natOrdRealization emptyOI₀ (emptyBRep (w := 16))).toOrdCode

private abbrev mkSetData (mem : ℕ → ℕ) (hp root key val : ℕ) : Data 47 :=
  ⟨fun i => match i.val with
    | 0 => hp | 2 => root | 3 => key | 4 => val | 6 => 1 | _ => 0, mem⟩

private def mkGetData (mem : ℕ → ℕ) (hp root key : ℕ) : Data 16 :=
  ⟨fun i => match i.val with
    | 0 => hp | 2 => root | 3 => key | 5 => 1 | _ => 0, mem⟩

private def runSetStep (cap : ℕ) (st : Option (ℕ × ℕ × (ℕ → ℕ))) (kv : ℕ × ℕ) :
    Option (ℕ × ℕ × (ℕ → ℕ)) :=
  match st with
  | none => none
  | some (hp, root, mem) =>
    match (natMSetCode cap).eval 16 12 (mkSetData mem hp root kv.1 kv.2) with
    | none => none
    | some (d, t) =>
      if t ≤ mSetTimeBudget cap 3 3 ∧ d.regs 0 ≤ hp + mSetSpaceBudget cap 0 0 then
        some (d.regs 0, d.regs 1, d.mem)
      else none

private def runLookup (mem : ℕ → ℕ) (root key : ℕ) : Option ℕ :=
  match natMGetCode.eval 16 12 (mkGetData mem 2000 root key) with
  | none => none
  | some (d, _) => if d.regs 1 == 0 then none else some (d.mem (d.regs 1))

private def readNode6 (mem : ℕ → ℕ) (p : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  (mem p, mem (p + 1), mem (p + 2), mem (p + 3), mem (p + 4), mem (p + 5))

/-! ## 1. Empty Insert, Overwrite + Persistence, and Capacity Overflow -/

-- Empty insert: `42 ↦ 420` allocates `[42, 420, 0, 0, 1, 1]` at `10`, advancing `hp` to `16`.
#guard match (natMSetCode 2).eval 16 2 (mkSetData (fun _ => 0) 10 0 42 420) with
  | none => false
  | some (d, t) =>
    decide (t ≤ mSetTimeBudget 2 3 3) && d.regs 0 == 16 && d.regs 1 == 10 &&
      readNode6 d.mem 10 == (42, 420, 0, 0, 1, 1) &&
      runLookup d.mem 10 42 == some 420 && runLookup d.mem 10 99 == none

private def singleMem : ℕ → ℕ
  | 10 => 10 | 11 => 100 | 14 => 1 | 15 => 1 | _ => 0

-- Overwrite at `cap = 1`: `10 ↦ 999` creates new root at `16`, preserving `10 ↦ 100` at old root.
#guard match (natMSetCode 1).eval 16 3 (mkSetData singleMem 16 10 10 999) with
  | none => false
  | some (d, t) =>
    decide (t ≤ mSetTimeBudget 1 3 3) && d.regs 0 == 22 && d.regs 1 == 16 &&
      readNode6 d.mem 16 == (10, 999, 0, 0, 1, 1) &&
      runLookup d.mem 16 10 == some 999 && runLookup d.mem 10 10 == some 100

-- Capacity-overflow refusal at `cap = 1`: missing key `20` returns old root `10` unchanged.
#guard match (natMSetCode 1).eval 16 3 (mkSetData singleMem 16 10 20 200) with
  | none => false
  | some (d, t) =>
    decide (t ≤ mSetTimeBudget 1 3 3) && d.regs 0 == 19 && d.regs 1 == 10 &&
      runLookup d.mem 10 10 == some 100 && runLookup d.mem 10 20 == none

/-! ## 2. Sequential Multi-Insert with AVL Rotations and Historical Root Persistence -/

private def seqRoot3 : Option (ℕ × ℕ × (ℕ → ℕ)) :=
  [(30, 300), (10, 100), (20, 200)].foldl (runSetStep 8) (some (10, 0, fun _ => 0))

private def seqRoot5 : Option (ℕ × ℕ × (ℕ → ℕ)) :=
  [(50, 500), (40, 400)].foldl (runSetStep 8) seqRoot3

private def seqRoot7 : Option (ℕ × ℕ × (ℕ → ℕ)) :=
  [(5, 50), (2, 20)].foldl (runSetStep 8) seqRoot5

private def seqRoot8 : Option (ℕ × ℕ × (ℕ → ℕ)) :=
  runSetStep 8 seqRoot7 (20, 202)

-- Verify LR double rotation (`seqRoot3`: height 2, size 3), RL double rotation (`seqRoot5`: height
-- 3, size 5), LL single rotation (`seqRoot7`: complete height-3 size-7 tree), overwrite
-- (`seqRoot8`: `20 ↦ 202`), and persistence of every earlier root against final arena memory.
#guard match seqRoot3, seqRoot5, seqRoot7, seqRoot8 with
  | some (_, r3, _), some (_, r5, _), some (_, r7, _), some (hp8, r8, m8) =>
    decide (hp8 ≤ 10 + 8 * mSetSpaceBudget 8 0 0) &&
      m8 (r3 + 4) == 2 && m8 (r3 + 5) == 3 &&
      m8 (r5 + 4) == 3 && m8 (r5 + 5) == 5 &&
      m8 (r7 + 4) == 3 && m8 (r7 + 5) == 7 &&
      m8 (r8 + 4) == 3 && m8 (r8 + 5) == 7 &&
      runLookup m8 r3 10 == some 100 && runLookup m8 r3 20 == some 200 &&
      runLookup m8 r3 30 == some 300 && runLookup m8 r3 40 == none &&
      runLookup m8 r5 40 == some 400 && runLookup m8 r5 50 == some 500 &&
      runLookup m8 r5 5 == none &&
      runLookup m8 r7 2 == some 20 && runLookup m8 r7 5 == some 50 &&
      runLookup m8 r7 20 == some 200 &&
      runLookup m8 r8 2 == some 20 && runLookup m8 r8 5 == some 50 &&
      runLookup m8 r8 10 == some 100 && runLookup m8 r8 20 == some 202 &&
      runLookup m8 r8 30 == some 300 && runLookup m8 r8 40 == some 400 &&
      runLookup m8 r8 50 == some 500
  | _, _, _, _ => false

/-! ## 3. Proof-Level Satisfiability Witness for `mSet_execWithin` -/

/-- Concrete proof-level witness instantiating every hypothesis of `mSet_execWithin` with
`natOrdRealization` (`10 ↦ 100` updated by inserting `20 ↦ 200` at capacity `3`), producing a
valid `t'` with both `ValRep (.map 3 .nat .nat)` and certified `mapLookup` values. -/
example :
    let BRep : BaseRepr emptyS₀ 16 := emptyBRep
    let R := natOrdRealization emptyOI₀ BRep
    let eqE := (MapKeyOrd.nat emptyO₀).eqE
    ∃ (y : Data 47) (t' : MapAVL (Ty.nat.denote emptyS₀) (Ty.nat.denote emptyS₀)),
      ExecWithin 16 (mSetCode 3 R.toOrdCode) (mkSetData singleMem 16 10 20 200) y
        (mSetTimeBudget 3 R.eqTime R.ltTime) ∧
      PrefixFrame 16 16 (y.regs 0) singleMem y.mem ∧
      ValRep BRep (y.regs (mSetHpReg 5)) y.mem (.map 3 .nat .nat) t'.toList
        (y.regs (mSetResReg 5)) ∧
      mapLookup (v := .nat) emptyOI₀ eqE t'.toList 10 = some 100 ∧
      mapLookup (v := .nat) emptyOI₀ eqE t'.toList 20 = some 200 := by
  intro BRep R eqE
  let ltE := (MapKeyOrd.nat emptyO₀).ltE
  let hord : LawfulMapOrd emptyOI₀ eqE ltE := LawfulMapOrd.nat emptyOI₀
  let t₁ : MapAVL (Ty.nat.denote emptyS₀) (Ty.nat.denote emptyS₀) := .node (10, 100) 1 .nil .nil
  have ht₁Rep : MapAVL.Rep 16 16 singleMem (ValRep BRep 16 singleMem .nat)
      (ValRep BRep 16 singleMem .nat) t₁ 10 :=
    .node (by decide) (by decide) (by decide) (by decide) (by decide) rfl
      (by intro j; fin_cases j <;> simp [Block.read, singleMem])
      ⟨rfl, by decide⟩ ⟨rfl, by decide⟩ .nil .nil
  have ht₁V : t₁.Valid emptyOI₀ ltE := ⟨by simp [t₁, MapAVL.Ordered],
    by simp [t₁, AVLTree.HeightConsistent], by simp [t₁, AVLTree.Balanced]⟩
  have ht₁Keys : ∀ p ∈ t₁.toList, (Ty.nat).Fits emptyS₀ 8 p.1 := fun p hp => by
    simp only [t₁, MapAVL.toList_node, MapAVL.toList_nil, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    change RAM.bitLength _ ≤ 8
    decide
  have hlog : RAM.bitLength 3 = 2 := by decide
  have hSp : Fits 16 (16 + mSetSpaceBudget 3 R.eqSpace R.ltSpace) := by
    simp only [mSetSpaceBudget, R, natOrdRealization, hlog]
    decide
  obtain ⟨y, t', hy, hext, -, -, -, -, ht'Eq, -, hval⟩ :=
    mSet_execWithin (cap := 3) (W := 8) R hord 20 200 ht₁V (by decide)
      (mkSetData singleMem 16 10 20 200) (by decide) rfl rfl (by decide) (by decide)
      (by change RAM.bitLength 20 ≤ 8; decide) ht₁Keys hSp ⟨rfl, by decide⟩ ⟨rfl, by decide⟩
      ht₁Rep
  have hk10 : mapLookup (v := .nat) emptyOI₀ eqE t'.toList 10 = some 100 := by
    rw [ht'Eq 10, mapLookup_mSetVal hord.toLawfulMapEq (t₁.numNodes_eq_length_toList ▸ by decide)]
    simp [t₁, eqE, mapLookup, MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get]
  have hk20 : mapLookup (v := .nat) emptyOI₀ eqE t'.toList 20 = some 200 := by
    rw [ht'Eq 20, mapLookup_mSetVal hord.toLawfulMapEq (t₁.numNodes_eq_length_toList ▸ by decide)]
    simp [t₁, eqE, MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get]
  exact ⟨y, t', hy, hext, hval, hk10, hk20⟩
