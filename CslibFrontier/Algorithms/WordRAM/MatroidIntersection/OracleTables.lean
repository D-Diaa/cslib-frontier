/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatroidIntersection.Candidate
public import CslibFrontier.Computability.WordRAM.ListArray
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Data.Fin.Embedding

/-!
# Enumerating exchange queries and writing their accepted records

The control bank contains the six candidate-buffer registers (base, removed and added index,
zero, one, and address scratch), followed by the ground-set size, output cursor and Boolean
oracle result. A caller supplies actual RAM code for each independence test. Each routine may
use separate scratch beyond the caller's memory prefix.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatroidIntersection

open Cslib.WordRAM Cslib.Algorithms.Lean.Matroid

/-- The candidate-installation routine uses the first six registers of the table builder. -/
@[expose] def tableCandidateRegs {r : ℕ} (g : Fin 9 ↪ Fin r) : Fin 6 ↪ Fin r :=
  (Fin.castAddEmb 3).trans g

/-- Run an independence program against the buffered set. It may freely use RAM above the
specified caller prefix and registers outside its control bank. The answer is a Boolean word
in register 8. The independent execution budget counts only this supplied program. -/
structure IndepRoutine {r : ℕ} (g : Fin 9 ↪ Fin r) (w limit budget : ℕ) (b : Block)
    (indep : Finset (Fin b.length) → Bool) (ask : Code .standard r) : Prop where
  /-- Each represented input has a bounded run with the right answer and caller frame. -/
  run (S : Finset (Fin b.length)) (d : Data r) : d.Bounded w → d.regs (g 0) = b.base →
    b.Realizes d.mem (fun i => if i ∈ S then 1 else 0) →
    ∃ z t, Exec w ask d z t ∧ t ≤ budget ∧ z.regs (g 8) = (indep S).toNat ∧
      (∀ i : Fin 9, i ≠ 5 → i ≠ 8 → z.regs (g i) = d.regs (g i)) ∧
      ∀ a < limit, z.mem a = d.mem a

/-- After the oracle returns, append a single endpoint or an unshifted removed/added pair
exactly when the answer is true. Register 7 advances by the number of words written. -/
@[expose] def appendAccepted {r : ℕ} (g : Fin 9 ↪ Fin r) (exchange : Bool) : Code .standard r :=
  let removed := g 1
  let added := g 2
  let out := g 7
  let one := g 4
  let emit := if exchange then ram[ *out ← removed; out ← out + one; *out ← added; out ← out + one ]
    else ram[ *out ← added; out ← out + one ]
  .branch (.eq (g 8) (g 3)) (.op (.copy out out)) emit

/-- Install, call, restore, then append an accepted record. The output uses the original vertex
indices for both matroids, as required by the sparse exchange-table layout. -/
@[expose] def queryAndAppend {r : ℕ} (g : Fin 9 ↪ Fin r) (exchange : Bool)
    (ask : Code .standard r) : Code .standard r :=
  .seq (withCandidate (tableCandidateRegs g) exchange ask) (appendAccepted g exchange)

/-- The raw words emitted for an accepted endpoint or exchange. A rejected query emits none. -/
@[expose] def acceptedRecord {n : ℕ} (x : Option (Fin n)) (y : Fin n) (yes : Bool) : List ℕ :=
  if yes then x.elim [y.val] (fun i => [i.val, y.val]) else []

private theorem append_exec {w r n : ℕ} (g : Fin 9 ↪ Fin r) (x : Option (Fin n)) (y : Fin n)
    (yes : Bool) (d : Data r) (hx : ∀ i ∈ x, d.regs (g 1) = i.val)
    (hy : d.regs (g 2) = y.val) (hz : d.regs (g 3) = 0) (ho : d.regs (g 4) = 1)
    (ha : d.regs (g 8) = yes.toNat)
    (hw : Fits w (d.regs (g 7) + (acceptedRecord x y yes).length)) :
    ∃ z t, Exec w (appendAccepted g x.isSome) d z t ∧ t ≤ 6 ∧
      z.regs (g 7) = d.regs (g 7) + (acceptedRecord x y yes).length ∧
      Block.HoldsList (d.regs (g 7)) (acceptedRecord x y yes) z.mem ∧
      (∀ i : Fin 9, i ≠ 7 → z.regs (g i) = d.regs (g i)) ∧
      ∀ a, a < d.regs (g 7) ∨ d.regs (g 7) + (acceptedRecord x y yes).length ≤ a →
        z.mem a = d.mem a := by
  have ne {i j : Fin 9} (h : i ≠ j) : g i ≠ g j := g.injective.ne h
  cases yes with
  | false =>
    have hc : (Cond.eq (g 8) (g 3)).Holds d := ha.trans hz.symm
    refine ⟨d.set (g 7) (d.regs (g 7)), 2, ?_, by decide, ?_, ?_, ?_, ?_⟩
    · exact Exec.branch_pos hc (Exec.copy (x := d) (d := g 7) (s := g 7))
    · simp [acceptedRecord]
    · exact Block.holdsList_nil _ _
    · intro i hi
      simp [Function.update_of_ne (ne hi)]
    · exact fun _ _ => rfl
  | true =>
    have hco : ¬(Cond.eq (g 8) (g 3)).Holds d := by
      change d.regs (g 8) ≠ d.regs (g 3)
      rw [ha, hz]
      decide
    cases x with
    | none =>
      have hinc : Fits w (d.regs (g 7) + 1) := hw
      let out := g 7
      let add := g 2
      let one := g 4
      have he : ∃ a, Exec w (ram[ *out ← add; out ← out + one ]) d a 2 ∧
          a.regs out = d.regs out + 1 ∧ a.mem = Function.update d.mem (d.regs out) y.val ∧
          ∀ i ≠ out, a.regs i = d.regs i := by
        wram_exec [out, add, one, hy, ho, hinc]
        refine ⟨?_, ?_, ?_⟩
        · wram_simp [out, ho]
        · wram_simp [out, hy]
        · intro i hi
          exact Function.update_of_ne hi _ _
      obtain ⟨a, he, hout, hmem, hregs⟩ := he
      refine ⟨a, 4, Exec.branch_neg hco he, by decide, hout, ?_,
        fun i hi => hregs _ (ne hi), ?_⟩
      · apply Block.holdsList_cons_iff.mpr
        exact ⟨hmem ▸ Function.update_self .., Block.holdsList_nil _ _⟩
      · intro j hj
        have hne : j ≠ d.regs out := by
          change j < d.regs out ∨ d.regs out + 1 ≤ j at hj
          omega
        rw [hmem, Function.update_of_ne hne]
    | some i =>
      have hrem := hx i (by simp)
      let out := g 7
      let rem := g 1
      let add := g 2
      let one := g 4
      have hinc₂ : Fits w (d.regs out + 2) := hw
      have hinc₁ := hinc₂.of_le (by omega : d.regs out + 1 ≤ _)
      have he : ∃ a, Exec w (ram[ *out ← rem; out ← out + one;
          *out ← add; out ← out + one ]) d a 4 ∧
          a.regs out = d.regs out + 2 ∧ a.mem =
            Function.update (Function.update d.mem (d.regs out) i.val) (d.regs out + 1) y.val ∧
          ∀ j ≠ out, a.regs j = d.regs j := by
        have hon : one ≠ out := ne (by decide)
        have han : add ≠ out := ne (by decide)
        wram_exec [out, rem, add, one, hrem, hy, ho, hon, han, hinc₁, hinc₂, Nat.add_assoc]
        refine ⟨?_, ?_, ?_⟩
        · wram_simp [out, one, hon, ho, Nat.add_assoc]
        · wram_simp [out, one, add, rem, hrem, hy, ho, han]
        · intro j hj
          wram_simp [out, hj]
      obtain ⟨a, he, hout, hmem, hregs⟩ := he
      refine ⟨a, 6, Exec.branch_neg hco he, by decide, hout, ?_,
        fun j hj => hregs _ (ne hj), ?_⟩
      · apply Block.holdsList_cons_iff.mpr
        refine ⟨?_, Block.holdsList_cons_iff.mpr ⟨?_, Block.holdsList_nil _ _⟩⟩
        · rw [hmem, Function.update_of_ne (show d.regs out ≠ d.regs out + 1 by omega),
            Function.update_self]
        · rw [hmem, Function.update_self]
      · intro j hj
        change j < d.regs out ∨ d.regs out + 2 ≤ j at hj
        rw [hmem, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

/-- One actual oracle call followed by a conditional write to the raw table stream. The two
clocks in the result separately bound oracle and host instructions. Below the private scratch
boundary, the emitted words are the only possible changes to caller memory. -/
theorem queryAndAppend_exec {w r limit budget : ℕ} (g : Fin 9 ↪ Fin r) (b : Block)
    (indep : Finset (Fin b.length) → Bool) (ask : Code .standard r)
    (hask : IndepRoutine g w limit budget b indep ask)
    (I : Finset (Fin b.length)) (x : Option (Fin b.length)) (y : Fin b.length) (d : Data r)
    (hb : d.Bounded w) (hp : Positioned (tableCandidateRegs g) b x y d)
    (hm : b.Realizes d.mem fun i => if i ∈ I then 1 else 0)
    (hx : ∀ i ∈ x, i ∈ I) (hy : y ∉ I) (hsep : b.base + b.length ≤ d.regs (g 7))
    (hw : Fits w limit)
    (hcap : d.regs (g 7) + (acceptedRecord x y (indep (exchangeCandidate I y x))).length ≤ limit) :
    let words := acceptedRecord x y (indep (exchangeCandidate I y x))
    ∃ z oracle host, Exec w (queryAndAppend g x.isSome ask) d z (oracle + host) ∧
      oracle ≤ budget ∧ host ≤ (if x.isSome then 14 else 10) ∧
      z.regs (g 7) = d.regs (g 7) + words.length ∧
      Block.HoldsList (d.regs (g 7)) words z.mem ∧
      b.Realizes z.mem (fun i => if i ∈ I then 1 else 0) ∧
      (∀ j : Fin 9, j ≠ 5 → j ≠ 7 → j ≠ 8 → z.regs (g j) = d.regs (g j)) ∧
      ∀ j < limit, j < d.regs (g 7) ∨ d.regs (g 7) + words.length ≤ j → z.mem j = d.mem j := by
  intro words
  have hin (i : Fin b.length) : b.base + i.val < limit := by omega
  have haddr (i : Fin b.length) : Fits w (b.base + i.val) := hw.of_le (hin i).le
  obtain ⟨a, hab, pa, ham, har, haf, hcall⟩ := withCandidate_exec_state ask I hp haddr hm hx hy
  obtain ⟨z, oracle, hq, hbudget, hbit, hqr, hqm⟩ :=
    hask.run (exchangeCandidate I y x) a (hab hb) pa.base ham
  have pr {i : Fin 9} (hi : i ≠ 5) : a.regs (g i) = d.regs (g i) :=
    har _ (g.injective.ne hi)
  have pz : Positioned (tableCandidateRegs g) b x y z :=
    ⟨(hqr 0 (by decide) (by decide)).trans pa.base,
      fun i hi => (hqr 1 (by decide) (by decide)).trans (pa.removed i hi),
      (hqr 2 (by decide) (by decide)).trans pa.added,
      (hqr 3 (by decide) (by decide)).trans pa.zero, (hqr 4 (by decide) (by decide)).trans pa.one⟩
  have zm : b.Realizes z.mem (fun i => if i ∈ exchangeCandidate I y x then 1 else 0) := fun i =>
    (hqm _ (hin i)).trans (ham i)
  obtain ⟨m, hmrun, hbits, hregs, hmem⟩ := hcall z oracle hq pz zm
  have mregs {i : Fin 9} (h₅ : i ≠ 5) (h₈ : i ≠ 8) : m.regs (g i) = d.regs (g i) :=
    (hregs _ (g.injective.ne h₅)).trans ((hqr _ h₅ h₈).trans (pr h₅))
  have mout := mregs (i := 7) (by decide) (by decide)
  have mresult := (hregs (g 8) (g.injective.ne (by decide))).trans hbit
  have mframe (j : ℕ) (hj : j < limit) : m.mem j = d.mem j := by
    by_cases own : b.Owns j
    · obtain ⟨lo, hi⟩ := own
      let i : Fin b.length := ⟨j - b.base, by omega⟩
      have hji : b.base + i.val = j := by dsimp [i]; omega
      have he := (hbits i).trans (hm i).symm
      simpa [Block.read, hji] using he
    · exact (hmem j own).trans ((hqm j hj).trans (haf j own))
  obtain ⟨e, t, he, ht, hc, hew, her, hef⟩ := append_exec g x y (indep (exchangeCandidate I y x)) m
    (fun i hi => (mregs (by decide) (by decide)).trans (hp.removed i hi))
    ((mregs (by decide) (by decide)).trans hp.added) ((mregs (by decide) (by decide)).trans hp.zero)
    ((mregs (by decide) (by decide)).trans hp.one) mresult (mout ▸ hw.of_le hcap)
  refine ⟨e, oracle, candidateInstructions (tableCandidateRegs g) x.isSome + t, ?_, hbudget, ?_,
    by simpa [mout] using hc, by simpa [mout] using hew, ?_,
    fun j h₅ h₇ h₈ => (her j h₇).trans (mregs h₅ h₈), ?_⟩
  · exact Nat.add_assoc .. ▸ hmrun.seq he
  · rw [candidateInstructions_eq]
    split <;> omega
  · intro i
    exact (hef (b.base + i.val) (.inl (by rw [mout]; omega))).trans (hbits i)
  · intro j hj hr
    exact (hef j (by simpa [mout] using hr)).trans (mframe j hj)

end Cslib.Algorithms.WordRAM.MatroidIntersection
