/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatroidIntersection.Enumerate
import CslibFrontier.Foundations.Data.List.Filter

/-!
# Producing all accepted pairs for one matroid

The outer loop reads the bitmap entry of each candidate for removal. An inside element starts
a full exchange row; an outside element advances immediately. The appended stream has the
same order as the filtered cartesian product in the verified intersection solver.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatroidIntersection

open Cslib.WordRAM Cslib.Algorithms.Lean.Matroid

/-- Visit one potential removed element and advance register 1. When it belongs to the current
set, reset the added index and run the complete exchange row. -/
@[expose] def insideStep {r : ℕ} (g : Fin 9 ↪ Fin r) (ask : Code .standard r) : Code .standard r :=
  .seq (readAt (g 5) (g 5) (g 0) (g 1)) (.seq
    (.branch (.eq (g 5) (g 4)) (.seq (.op (.copy (g 2) (g 3))) (scanOutside g true ask))
      (.op (.copy (g 8) (g 8)))) (.op (.bin .add (g 1) (g 1) (g 4))))

/-- Scan all possible removed elements, starting from the caller's current register 1. -/
@[expose] def scanPairs {r : ℕ} (g : Fin 9 ↪ Fin r) (ask : Code .standard r) : Code .standard r :=
  .loop (.lt (g 1) (g 6)) (insideStep g ask)

private def row {n : ℕ} (indep : Finset (Fin n) → Bool) (I : Finset (Fin n)) (x : Fin n) :
    List ℕ :=
  if x ∈ I then
    (((List.finRange n).filter (· ∉ I)).filter fun y => indep (exchangeCandidate I y (some x)))
      |>.flatMap fun y => [x.val, y.val]
  else []

private theorem insideStep_exec {w r lim Q : ℕ} (g : Fin 9 ↪ Fin r) (b : Block)
    (indep : Finset (Fin b.length) → Bool) (ask : Code .standard r)
    (hr : IndepRoutine g w lim Q b indep ask) (I : Finset (Fin b.length)) (x : Fin b.length)
    (d : Data r) (hb : d.Bounded w) (p : RowRegisters g b none d) (hx : d.regs (g 1) = x.val)
    (hm : b.Realizes d.mem (membership I)) (hw : Fits w lim)
    (hs : b.base + b.length ≤ d.regs (g 7)) (hcap : d.regs (g 7) + (row indep I x).length ≤ lim) :
    ∃ z t h, Exec w (insideStep g ask) d z (t + h) ∧
      t ≤ (if x ∈ I then Q * ((List.finRange b.length).filter (· ∉ I)).length else 0) ∧
      h ≤ (if x ∈ I then 20 * b.length + 7 else 6) ∧ TableOutput g lim d z (row indep I x) ∧
      RowRegisters g b none z ∧ z.regs (g 1) = x.val + 1 := by
  let a := (d.set (g 5) (d.regs (g 0) + d.regs (g 1))).set (g 5)
    (d.mem (d.regs (g 0) + d.regs (g 1)))
  have ha : Exec w (readAt (g 5) (g 5) (g 0) (g 1)) d a 2 :=
    readAt_exec (hw.of_le (by rw [p.base, hx]; omega))
  have ar {j : Fin 9} (hj : j ≠ 5) : a.regs (g j) = d.regs (g j) := by
    simp [a, Function.update_of_ne (g.injective.ne hj)]
  have abit : a.regs (g 5) = if x ∈ I then 1 else 0 := by
    simpa [a, p.base, hx, Block.read, membership] using hm x
  let reset : Code .standard r := .op (.copy (g 2) (g 3))
  let branch := Code.branch (.eq (g 5) (g 4)) (.seq reset (scanOutside g true ask))
    (.op (.copy (g 8) (g 8)))
  have hbranch : ∃ z t h, Exec w branch a z (t + h) ∧
      t ≤ (if x ∈ I then Q * ((List.finRange b.length).filter (· ∉ I)).length else 0) ∧
      h ≤ (if x ∈ I then 20 * b.length + 4 else 3) ∧ TableOutput g lim d z (row indep I x) ∧
      ∀ j : Fin 9, j ≠ 2 → j ≠ 5 → j ≠ 7 → j ≠ 8 → z.regs (g j) = d.regs (g j) := by
    by_cases hI : x ∈ I
    · let a' := a.set (g 2) (a.regs (g 3))
      have resetRun : Exec w reset a a' 1 := Exec.copy
      have a'r {j : Fin 9} (h₂ : j ≠ 2) (h₅ : j ≠ 5) : a'.regs (g j) = d.regs (g j) := by
        simpa [a', Function.update_of_ne (g.injective.ne h₂)] using ar h₅
      have pa : RowRegisters g b (some x) a' :=
        ⟨(a'r (by decide) (by decide)).trans p.base, fun i hi => by
          obtain rfl := Option.mem_some_iff.mp hi
          exact (a'r (by decide) (by decide)).trans hx,
          (a'r (by decide) (by decide)).trans p.zero, (a'r (by decide) (by decide)).trans p.one,
          (a'r (by decide) (by decide)).trans p.size⟩
      have acur := a'r (j := 7) (by decide) (by decide)
      have ay : a'.regs (g 2) = 0 := by
        simpa [a'] using (ar (j := 3) (by decide)).trans p.zero
      obtain ⟨z, t, h, he, ht, hh, hout, _, hframe⟩ :=
        scanOutside_exec g b indep ask hr I (some x) (by simpa) a'
          (resetRun.bounded (ha.bounded hb)) pa ay hm hw (acur ▸ hs)
          (by simpa [acur, row, hI] using hcap)
      have hc : (Cond.eq (g 5) (g 4)).Holds a :=
        (by simpa [hI] using abit : a.regs (g 5) = 1).trans ((ar (by decide)).trans p.one).symm
      have eb := Exec.branch_pos (neg := .op (.copy (g 8) (g 8))) hc (resetRun.seq he)
      refine ⟨z, t, h + 2, ?_, by simpa [hI] using ht, by simpa [hI] using (by omega :
        h + 2 ≤ 20 * b.length + 4), ?_, ?_⟩
      · exact (show (1 + (t + h)) + 1 = t + (h + 2) by omega) ▸ eb
      · refine ⟨by simpa [acur, row, hI] using hout.cursor,
          by simpa [acur, row, hI] using hout.array, ?_⟩
        intro j hj hother
        exact hout.frame _ hj (by simpa [acur, row, hI] using hother)
      · exact fun j h₂ h₅ h₇ h₈ => (hframe j h₂ h₅ h₇ h₈).trans (a'r h₂ h₅)
    · have hc : ¬(Cond.eq (g 5) (g 4)).Holds a := by
        change a.regs (g 5) ≠ a.regs (g 4)
        rw [abit, ar (by decide), p.one]
        simp [hI]
      have run := Exec.branch_neg (w := w) (pos := .seq reset (scanOutside g true ask)) hc
        (Exec.copy (x := a) (d := g 8) (s := g 8))
      refine ⟨_, 0, 3, run, by simp [hI], by simp [hI], ?_, ?_⟩
      · simpa [row, hI] using TableOutput.empty (g := g) (lim := lim) (d := d)
          (z := a.set (g 8) (a.regs (g 8)))
          (by simpa [Function.update_of_ne (g.injective.ne (by decide : (7 : Fin 9) ≠ 8))] using
            ar (j := 7) (by decide)) rfl
      · intro j _ h₅ _ h₈
        simpa [Function.update_of_ne (g.injective.ne h₈)] using ar h₅
  obtain ⟨z, t, h, eb, ht, hh, hout, hf⟩ := hbranch
  have hzidx := (hf 1 (by decide) (by decide) (by decide) (by decide)).trans hx
  have hone := (hf 4 (by decide) (by decide) (by decide) (by decide)).trans p.one
  have hinc : Fits w (z.regs (g 1) + z.regs (g 4)) := by
    rw [hzidx, hone]
    exact (p.size ▸ hb.1 (g 6)).of_le x.isLt
  let z' := z.set (g 1) (z.regs (g 1) + z.regs (g 4))
  have hi : Exec w (.op (.bin .add (g 1) (g 1) (g 4))) z z' 1 := Exec.bin hinc
  have ef : Exec w (insideStep g ask) d z' (2 + ((t + h) + 1)) := ha.seq (eb.seq hi)
  have zf {j : Fin 9} (h₁ : j ≠ 1) (h₂ : j ≠ 2) (h₅ : j ≠ 5) (h₇ : j ≠ 7) (h₈ : j ≠ 8) :
      z'.regs (g j) = d.regs (g j) := by
    simpa [z', Function.update_of_ne (g.injective.ne h₁)] using hf j h₂ h₅ h₇ h₈
  refine ⟨z', t, h + 3, (by omega : 2 + ((t + h) + 1) = t + (h + 3)) ▸ ef, ht, ?_, ?_, ?_, ?_⟩
  · by_cases hI : x ∈ I <;> simp [hI] at hh ⊢ <;> omega
  · refine ⟨?_, hout.array, hout.frame⟩
    simpa [z', Function.update_of_ne (g.injective.ne (by decide : (7 : Fin 9) ≠ 1))] using
      hout.cursor
  · refine ⟨(zf (by decide) (by decide) (by decide) (by decide) (by decide)).trans p.base,
      by simp, (zf (by decide) (by decide) (by decide) (by decide) (by decide)).trans p.zero,
      (zf (by decide) (by decide) (by decide) (by decide) (by decide)).trans p.one,
      (zf (by decide) (by decide) (by decide) (by decide) (by decide)).trans p.size⟩
  · simp [z', hzidx, hone]

private theorem scanPairSuffix_exec {w r lim Q : ℕ} (g : Fin 9 ↪ Fin r) (b : Block)
    (indep : Finset (Fin b.length) → Bool) (ask : Code .standard r)
    (hr : IndepRoutine g w lim Q b indep ask) (I : Finset (Fin b.length)) (hw : Fits w lim)
    (xs : List (Fin b.length)) (pos : ℕ) (d : Data r) (hb : d.Bounded w)
    (p : RowRegisters g b none d) (hx : d.regs (g 1) = pos) (hm : b.Realizes d.mem (membership I))
    (hs : xs.map Fin.val = List.range' pos xs.length) (he : pos + xs.length = b.length)
    (hsep : b.base + b.length ≤ d.regs (g 7))
    (hcap : d.regs (g 7) + (xs.flatMap (row indep I)).length ≤ lim) :
    let ins := (xs.filter (· ∈ I)).length
    let out := ((List.finRange b.length).filter (· ∉ I)).length
    ∃ z t h, Exec w (scanPairs g ask) d z (t + h) ∧ t ≤ Q * out * ins ∧
      h ≤ 8 * xs.length + (20 * b.length + 1) * ins + 2 ∧
      TableOutput g lim d z (xs.flatMap (row indep I)) ∧ RowRegisters g b none z ∧
      z.regs (g 1) = b.length := by
  dsimp only
  induction xs generalizing pos d with
  | nil =>
    have hpos : pos = b.length := by simpa using he
    have hc : ¬(Cond.lt (g 1) (g 6)).Holds d := by
      change ¬d.regs (g 1) < d.regs (g 6)
      simp [hx, p.size, hpos]
    exact ⟨d, 0, 2, Exec.loop_exit hc, by simp, by simp, TableOutput.empty rfl rfl, p,
      hx.trans hpos⟩
  | cons x xs ih =>
    simp only [List.map_cons, List.length_cons, List.range'_succ, List.cons.injEq] at hs
    have hx' := hx.trans hs.1.symm
    simp only [List.flatMap_cons, List.length_append] at hcap
    obtain ⟨a, t, h, step, ht, hh, hout, pa, haidx⟩ :=
      insideStep_exec g b indep ask hr I x d hb p hx' hm hw hsep (by omega)
    have ha := hout.cursor
    obtain ⟨z, t', h', loop, ht', hh', hout', pz, hzidx⟩ :=
      ih (pos + 1) a (step.bounded hb) pa (by rw [haidx, hs.1])
        (hout.represented b hsep (by omega) hm) hs.2
        (by simpa [Nat.add_assoc, Nat.add_comm 1] using he) (by omega) (by omega)
    have hc : (Cond.lt (g 1) (g 6)).Holds d := by
      change d.regs (g 1) < d.regs (g 6)
      simp [hx', p.size]
    have run := Exec.loop_iter hc step loop
    refine ⟨z, t + t', h + h' + 2, ?_, ?_, ?_, hout.append hout' (by omega), pz, hzidx⟩
    · exact (by omega : (t + h) + (t' + h') + 2 = (t + t') + (h + h' + 2)) ▸ run
    · by_cases hI : x ∈ I <;> simp [hI, Nat.mul_add] at ht ht' ⊢ <;> omega
    · by_cases hI : x ∈ I <;> simp [hI, Nat.mul_add] at hh hh' ⊢ <;> omega

private theorem row_eq {n : ℕ} (indep : Finset (Fin n) → Bool) (I : Finset (Fin n))
    (xs : List (Fin n)) :
    xs.flatMap (row indep I) =
      (((xs.filter (· ∈ I)).flatMap fun x =>
        ((List.finRange n).filter (· ∉ I)).map fun y => (x, y)).filter
        fun e => indep (exchangeCandidate I e.2 (some e.1))).flatMap
          fun e => [e.1.val, e.2.val] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hI : x ∈ I <;>
      simp [row, hI, ih, List.filter_append, List.flatMap_append, List.filter_map,
        List.flatMap_map, Function.comp_def]

/-- Enumerate the complete exchange-arc segment for the supplied independence routine. For an
`n`-element ground set and a current set of size `k`, the callback instruction count is bounded by
its per-call budget times the `k(n-k)` tested pairs. The host scans the bitmap once per inside
vertex and charges every accepted pair write. -/
theorem scanPairs_exec {w r limit budget : ℕ} (g : Fin 9 ↪ Fin r) (b : Block)
    (indep : Finset (Fin b.length) → Bool) (ask : Code .standard r)
    (hr : IndepRoutine g w limit budget b indep ask) (I : Finset (Fin b.length))
    (d : Data r) (hb : d.Bounded w) (p : RowRegisters g b none d) (hx : d.regs (g 1) = 0)
    (hm : b.Realizes d.mem (membership I)) (hw : Fits w limit)
    (hsep : b.base + b.length ≤ d.regs (g 7)) :
    let V := List.finRange b.length
    let arcs := (exchPairs V I).filter fun e => indep (exchangeCandidate I e.2 (some e.1))
    let words := arcs.flatMap fun e => [e.1.val, e.2.val]
    d.regs (g 7) + words.length ≤ limit →
    ∃ z oracle host, Exec w (scanPairs g ask) d z (oracle + host) ∧
      oracle ≤ budget * (b.length - I.card) * I.card ∧
      host ≤ 8 * b.length + (20 * b.length + 1) * I.card + 2 ∧
      TableOutput g limit d z words ∧ RowRegisters g b none z ∧ z.regs (g 1) = b.length := by
  dsimp only
  intro hcap
  have hs : (List.finRange b.length).map Fin.val =
      List.range' 0 (List.finRange b.length).length := by
    apply List.ext_getElem <;> simp
  have hn : (List.finRange b.length).Nodup := List.nodup_finRange _
  have hi : I ⊆ (List.finRange b.length).toFinset := by simp
  obtain ⟨hin, hout⟩ := hn.length_filter_mem_finset hi
  have h := scanPairSuffix_exec g b indep ask hr I hw (List.finRange b.length) 0 d hb p hx hm hs
    (by simp) hsep (by simpa only [row_eq, exchPairs] using hcap)
  simpa only [row_eq, exchPairs, hin, hout, List.length_finRange] using h

end Cslib.Algorithms.WordRAM.MatroidIntersection
