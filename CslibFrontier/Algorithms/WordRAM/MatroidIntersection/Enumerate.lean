/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatroidIntersection.OracleTables

/-!
# Scanning the ground set for exchange queries

The inner enumeration visits the original vertices in increasing order. It loads the explicit
membership word and calls the independence program only for outside elements. Accepted records
are appended contiguously.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatroidIntersection

open Cslib.WordRAM Cslib.Algorithms.Lean.Matroid

/-- The memory frame of an append operation extends from the old cursor up to the new cursor.
Callees may use scratch above `limit`. -/
structure TableOutput {r : ℕ} (g : Fin 9 ↪ Fin r) (limit : ℕ)
    (d z : Data r) (words : List ℕ) : Prop where
  /-- Next free output word. -/
  cursor : z.regs (g 7) = d.regs (g 7) + words.length
  /-- The emitted raw records in original order. -/
  array : Block.HoldsList (d.regs (g 7)) words z.mem
  /-- Other caller memory is preserved. -/
  frame : ∀ j < limit, j < d.regs (g 7) ∨ d.regs (g 7) + words.length ≤ j → z.mem j = d.mem j

/-- An unchanged cursor and memory represent an empty segment. -/
theorem TableOutput.empty {r : ℕ} {g : Fin 9 ↪ Fin r} {lim : ℕ} {d z : Data r}
    (hcur : z.regs (g 7) = d.regs (g 7)) (hm : z.mem = d.mem) : TableOutput g lim d z [] :=
  ⟨by simpa using hcur, Block.holdsList_nil _ _, fun j _ _ => congrFun hm j⟩

/-- Concatenate two consecutive runs while retaining their caller-memory frame. -/
theorem TableOutput.append {r : ℕ} {g : Fin 9 ↪ Fin r} {lim : ℕ} {a b c : Data r}
    {xs ys : List ℕ} (h : TableOutput g lim a b xs) (h' : TableOutput g lim b c ys)
    (hcap : a.regs (g 7) + xs.length ≤ lim) : TableOutput g lim a c (xs ++ ys) := by
  refine ⟨by rw [h'.cursor, h.cursor, List.length_append, Nat.add_assoc], ?_, ?_⟩
  · apply (h.array.frame ?_).append (h.cursor ▸ h'.array)
    intro j _ hj
    exact h'.frame j (by omega) (.inl (h.cursor ▸ hj))
  · intro j hj ho
    rw [List.length_append] at ho
    have hcur := h.cursor
    exact (h'.frame _ hj (by omega)).trans (h.frame _ hj (by omega))

/-- A bitmap located before the output buffer is preserved by an append. -/
theorem TableOutput.represented {r : ℕ} {g : Fin 9 ↪ Fin r} {lim : ℕ} {a z : Data r}
    {xs : List ℕ} (h : TableOutput g lim a z xs) (b : Block) {f : Fin b.length → ℕ}
    (hsep : b.base + b.length ≤ a.regs (g 7)) (hlim : a.regs (g 7) ≤ lim)
    (hb : b.Realizes a.mem f) : b.Realizes z.mem f := fun i =>
  (h.frame (b.base + i.val) (by omega) (.inl (by omega))).trans (hb i)

/-- Fixed register values during a scan of outside candidates. A present removed index selects
an exchange row; an absent one selects a source or sink filter. -/
structure RowRegisters {r : ℕ} (g : Fin 9 ↪ Fin r) (b : Block)
    (x : Option (Fin b.length)) (d : Data r) : Prop where
  /-- Candidate membership buffer base. -/
  base : d.regs (g 0) = b.base
  /-- Current row index when removing a vertex. -/
  removed : ∀ i ∈ x, d.regs (g 1) = i.val
  /-- Zero constant. -/
  zero : d.regs (g 3) = 0
  /-- Unit increment. -/
  one : d.regs (g 4) = 1
  /-- Number of original vertices. -/
  size : d.regs (g 6) = b.length

private theorem RowRegisters.frame {r : ℕ} {g : Fin 9 ↪ Fin r} {b : Block}
    {x : Option (Fin b.length)} {d z : Data r} (h : RowRegisters g b x d)
    (hf : ∀ j : Fin 9, j ≠ 2 → j ≠ 5 → j ≠ 7 → j ≠ 8 → z.regs (g j) = d.regs (g j)) :
    RowRegisters g b x z :=
  ⟨(hf 0 (by decide) (by decide) (by decide) (by decide)).trans h.base,
    fun i hi => (hf 1 (by decide) (by decide) (by decide) (by decide)).trans (h.removed i hi),
    (hf 3 (by decide) (by decide) (by decide) (by decide)).trans h.zero,
    (hf 4 (by decide) (by decide) (by decide) (by decide)).trans h.one,
    (hf 6 (by decide) (by decide) (by decide) (by decide)).trans h.size⟩

/-- Read the membership of the next vertex and dispatch its independence query on an outside
vertex. Advance the index in both branches. -/
@[expose] def outsideStep {r : ℕ} (g : Fin 9 ↪ Fin r) (exchange : Bool) (ask : Code .standard r) :
    Code .standard r :=
  .seq (readAt (g 5) (g 5) (g 0) (g 2)) (.seq
    (.branch (.eq (g 5) (g 3)) (queryAndAppend g exchange ask) (.op (.copy (g 8) (g 8))))
    (.op (.bin .add (g 2) (g 2) (g 4))))

/-- Complete the current row by scanning from register 2 up to the ground-set size in register 6. -/
@[expose] def scanOutside {r : ℕ} (g : Fin 9 ↪ Fin r) (exchange : Bool) (ask : Code .standard r) :
    Code .standard r := .loop (.lt (g 2) (g 6)) (outsideStep g exchange ask)

private def rowWord {n : ℕ} (test : Finset (Fin n) → Bool) (I : Finset (Fin n))
    (x : Option (Fin n)) (y : Fin n) : List ℕ :=
  if y ∈ I then [] else acceptedRecord x y (test (exchangeCandidate I y x))

private theorem outsideStep_exec {w r lim Q : ℕ} (g : Fin 9 ↪ Fin r) (b : Block)
    (indep : Finset (Fin b.length) → Bool) (ask : Code .standard r)
    (hr : IndepRoutine g w lim Q b indep ask) (I : Finset (Fin b.length))
    (x : Option (Fin b.length))
    (hx : ∀ i ∈ x, i ∈ I) (y : Fin b.length) (d : Data r) (hb : d.Bounded w)
    (p : RowRegisters g b x d) (hy : d.regs (g 2) = y.val)
    (hm : b.Realizes d.mem (membership I)) (hw : Fits w lim)
    (hsep : b.base + b.length ≤ d.regs (g 7)) (hcap : d.regs (g 7) +
      (rowWord indep I x y).length ≤ lim) :
    ∃ z t h, Exec w (outsideStep g x.isSome ask) d z (t + h) ∧ t ≤ (if y ∈ I then 0 else Q) ∧
      h ≤ 18 ∧ TableOutput g lim d z (rowWord indep I x y) ∧
      z.regs (g 2) = y.val + 1 ∧
      ∀ j : Fin 9, j ≠ 2 → j ≠ 5 → j ≠ 7 → j ≠ 8 → z.regs (g j) = d.regs (g j) := by
  let a := (d.set (g 5) (d.regs (g 0) + d.regs (g 2))).set (g 5)
    (d.mem (d.regs (g 0) + d.regs (g 2)))
  have ha : Exec w (readAt (g 5) (g 5) (g 0) (g 2)) d a 2 :=
    readAt_exec (hw.of_le (by rw [p.base, hy]; omega))
  have ar {j : Fin 9} (hj : j ≠ 5) : a.regs (g j) = d.regs (g j) := by
    simp [a, Function.update_of_ne (g.injective.ne hj)]
  have af : a.regs (g 5) = if y ∈ I then 1 else 0 := by
    simpa [a, p.base, hy, Block.read, membership] using hm y
  have az : a.regs (g 3) = 0 := (ar (by decide)).trans p.zero
  let branch := Code.branch (.eq (g 5) (g 3)) (queryAndAppend g x.isSome ask)
    (.op (.copy (g 8) (g 8)))
  have hbranch : ∃ z t h, Exec w branch a z (t + h) ∧ t ≤ (if y ∈ I then 0 else Q) ∧
      h ≤ 15 ∧ TableOutput g lim d z (rowWord indep I x y) ∧
      (∀ j : Fin 9, j ≠ 5 → j ≠ 7 → j ≠ 8 → z.regs (g j) = d.regs (g j)) := by
    by_cases hi : y ∈ I
    · have hc : ¬(Cond.eq (g 5) (g 3)).Holds a := by
        change a.regs (g 5) ≠ a.regs (g 3)
        simp [af, az, hi]
      have he := Exec.branch_neg (w := w) (pos := queryAndAppend g x.isSome ask) hc
        (Exec.copy (x := a) (d := g 8) (s := g 8))
      refine ⟨_, 0, 3, he, by simp [hi], by decide, ?_, ?_⟩
      · simpa [rowWord, hi] using TableOutput.empty (g := g) (lim := lim)
          (d := d) (z := a.set (g 8) (a.regs (g 8)))
          (by simpa [Function.update_of_ne (g.injective.ne (by decide : (7 : Fin 9) ≠ 8))] using
            ar (j := 7) (by decide)) rfl
      · intro j h₅ _ h₈
        simpa [Function.update_of_ne (g.injective.ne h₈)] using ar h₅
    · have hc : (Cond.eq (g 5) (g 3)).Holds a := by
        change a.regs (g 5) = a.regs (g 3)
        simp [af, az, hi]
      have pos : Positioned (tableCandidateRegs g) b x y a :=
        ⟨(ar (by decide)).trans p.base, fun i hi => (ar (by decide)).trans (p.removed i hi),
          (ar (by decide)).trans hy, az, (ar (by decide)).trans p.one⟩
      have ac := ar (j := 7) (by decide)
      obtain ⟨z, t, h, he, ht, hh, hcur, hwds, _, hf, hm'⟩ := queryAndAppend_exec g b indep ask
        hr I x y a (ha.bounded hb) pos hm hx hi (ac ▸ hsep) hw
        (by simpa [ac, rowWord, hi] using hcap)
      refine ⟨z, t, h + 1, ?_, by simpa [hi] using ht, ?_, ?_, ?_⟩
      · exact Nat.add_assoc .. ▸ Exec.branch_pos hc he
      · split at hh <;> omega
      · refine ⟨by simpa [ac, rowWord, hi] using hcur, by simpa [ac, rowWord, hi] using hwds, ?_⟩
        intro j hj hj'
        exact hm' j hj (by simpa [ac, rowWord, hi] using hj')
      · exact fun j h₅ h₇ h₈ => (hf j h₅ h₇ h₈).trans (ar h₅)
  obtain ⟨z, t, h, he, ht, hh, hout, hr⟩ := hbranch
  have hindex := (hr 2 (by decide) (by decide) (by decide)).trans hy
  have hone := (hr 4 (by decide) (by decide) (by decide)).trans p.one
  have hinc : Fits w (z.regs (g 2) + z.regs (g 4)) := by
    rw [hindex, hone]
    exact (p.size ▸ hb.1 (g 6)).of_le y.isLt
  have hstep := Exec.bin (x := z) (f := .add) (d := g 2) hinc
  refine ⟨z.set (g 2) (z.regs (g 2) + z.regs (g 4)), t, h + 3, ?_, ht, by omega, ?_, ?_, ?_⟩
  · have hex : Exec w (outsideStep g x.isSome ask) d
        (z.set (g 2) (z.regs (g 2) + z.regs (g 4))) (2 + ((t + h) + 1)) := ha.seq (he.seq hstep)
    exact (show 2 + ((t + h) + 1) = t + (h + 3) by omega) ▸ hex
  · refine ⟨?_, hout.array, hout.frame⟩
    simpa [Function.update_of_ne (g.injective.ne (by decide : (7 : Fin 9) ≠ 2))] using hout.cursor
  · simp [hindex, hone]
  · intro j hj h₅ h₇ h₈
    simpa [Function.update_of_ne (g.injective.ne hj)] using hr j h₅ h₇ h₈

private theorem scanSuffix_exec {w r lim Q : ℕ} (g : Fin 9 ↪ Fin r) (b : Block)
    (indep : Finset (Fin b.length) → Bool) (ask : Code .standard r)
    (hr : IndepRoutine g w lim Q b indep ask) (I : Finset (Fin b.length))
    (x : Option (Fin b.length)) (hx : ∀ i ∈ x, i ∈ I) (hw : Fits w lim)
    (ys : List (Fin b.length)) (pos : ℕ) (d : Data r) (hb : d.Bounded w)
    (p : RowRegisters g b x d) (hy : d.regs (g 2) = pos)
    (hm : b.Realizes d.mem (membership I))
    (hs : ys.map Fin.val = List.range' pos ys.length) (he : pos + ys.length = b.length)
    (hsep : b.base + b.length ≤ d.regs (g 7)) (hcap : d.regs (g 7) +
      (ys.flatMap (rowWord indep I x)).length ≤ lim) :
    ∃ z t h, Exec w (scanOutside g x.isSome ask) d z (t + h) ∧
      t ≤ Q * (ys.filter (· ∉ I)).length ∧ h ≤ 20 * ys.length + 2 ∧
      TableOutput g lim d z (ys.flatMap (rowWord indep I x)) ∧ z.regs (g 2) = b.length ∧
      ∀ j : Fin 9, j ≠ 2 → j ≠ 5 → j ≠ 7 → j ≠ 8 → z.regs (g j) = d.regs (g j) := by
  induction ys generalizing pos d with
  | nil =>
    have hc : ¬(Cond.lt (g 2) (g 6)).Holds d := by
      change ¬d.regs (g 2) < d.regs (g 6)
      have hpos : pos = b.length := by simpa using he
      simp [hy, p.size, hpos]
    refine ⟨d, 0, 2, Exec.loop_exit hc, by simp, by simp, TableOutput.empty rfl rfl, ?_, ?_⟩
    · simpa [hy] using he
    · exact fun _ _ _ _ _ => rfl
  | cons y ys ih =>
    simp only [List.map_cons, List.length_cons, List.range'_succ, List.cons.injEq] at hs
    have hy' : d.regs (g 2) = y.val := hy.trans hs.1.symm
    simp only [List.flatMap_cons, List.length_append] at hcap
    obtain ⟨a, t, h, step, ht, hh, hout, haidx, haf⟩ :=
      outsideStep_exec g b indep ask hr I x hx y d hb p hy' hm hw hsep (by omega)
    have ha := hout.cursor
    have harem := hout.represented b hsep (by omega) hm
    obtain ⟨z, t', h', loop, ht', hh', hout', hzidx, hzf⟩ :=
      ih (pos + 1) a (step.bounded hb) (p.frame haf) (by rw [haidx, hs.1]) harem hs.2
        (by simpa [Nat.add_assoc, Nat.add_comm 1] using he) (by omega) (by omega)
    have hc : (Cond.lt (g 2) (g 6)).Holds d := by
      change d.regs (g 2) < d.regs (g 6)
      simp [hy', p.size]
    have run := Exec.loop_iter hc step loop
    refine ⟨z, t + t', h + h' + 2, ?_, ?_, ?_, hout.append hout' (by omega), hzidx, ?_⟩
    · exact (show (t + h) + (t' + h') + 2 = (t + t') + (h + h' + 2) by omega) ▸ run
    · by_cases hI : y ∈ I
      · simp [hI] at ht ht' ⊢
        omega
      · simp [hI, Nat.mul_add] at ht ht' ⊢
        omega
    · simp only [List.length_cons]
      omega
    · exact fun j h₂ h₅ h₇ h₈ => (hzf j h₂ h₅ h₇ h₈).trans (haf j h₂ h₅ h₇ h₈)

private theorem rowWords_eq {n : ℕ} (indep : Finset (Fin n) → Bool) (I : Finset (Fin n))
    (x : Option (Fin n)) (ys : List (Fin n)) :
    ys.flatMap (rowWord indep I x) =
      (((ys.filter (· ∉ I)).filter fun y => indep (exchangeCandidate I y x)).flatMap
        fun y => x.elim [y.val] (fun i => [i.val, y.val])) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    by_cases hm : y ∈ I <;> cases hq : indep (exchangeCandidate I y x) <;>
      simp [rowWord, acceptedRecord, hm, hq, ih]

/-- Run one source, sink or exchange row from index zero. The contiguous output contains exactly
the solver's filtered candidates in enumeration order. The ground-set bitmap survives every call.
The host uses at most `20n + 2` instructions, and each outside vertex contributes at most the
supplied routine's budget to the separate oracle clock. -/
theorem scanOutside_exec {w r limit budget : ℕ} (g : Fin 9 ↪ Fin r) (b : Block)
    (indep : Finset (Fin b.length) → Bool) (ask : Code .standard r)
    (hr : IndepRoutine g w limit budget b indep ask) (I : Finset (Fin b.length))
    (x : Option (Fin b.length)) (hx : ∀ i ∈ x, i ∈ I) (d : Data r) (hb : d.Bounded w)
    (p : RowRegisters g b x d) (hy : d.regs (g 2) = 0)
    (hm : b.Realizes d.mem (membership I))
    (hw : Fits w limit) (hsep : b.base + b.length ≤ d.regs (g 7)) :
    let outside := (List.finRange b.length).filter (· ∉ I)
    let accepted := outside.filter fun y => indep (exchangeCandidate I y x)
    let words := accepted.flatMap fun y => x.elim [y.val] (fun i => [i.val, y.val])
    d.regs (g 7) + words.length ≤ limit →
    ∃ z oracle host, Exec w (scanOutside g x.isSome ask) d z (oracle + host) ∧
      oracle ≤ budget * outside.length ∧ host ≤ 20 * b.length + 2 ∧
      TableOutput g limit d z words ∧ z.regs (g 2) = b.length ∧
      ∀ j : Fin 9, j ≠ 2 → j ≠ 5 → j ≠ 7 → j ≠ 8 → z.regs (g j) = d.regs (g j) := by
  dsimp only
  intro hcap
  have hs : (List.finRange b.length).map Fin.val =
      List.range' 0 (List.finRange b.length).length := by
    apply List.ext_getElem <;> simp
  have h := scanSuffix_exec g b indep ask hr I x hx hw (List.finRange b.length) 0 d hb p hy hm hs
    (by simp) hsep (by simpa only [rowWords_eq] using hcap)
  simpa only [List.length_finRange, rowWords_eq] using h

end Cslib.Algorithms.WordRAM.MatroidIntersection
