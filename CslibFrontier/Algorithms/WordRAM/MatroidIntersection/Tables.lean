/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatroidIntersection.ExchangeRows
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Computability.WordRAM.Subroutine
import CslibFrontier.Foundations.Data.List.Filter
import Mathlib.Data.Fin.Embedding

/-!
# Running the complete exchange-table builder

The first five physical registers hold the start of the source labels, the sink labels, the
first and second pair arrays, and the end of the stream. All supplied oracle code is renamed
above them. Both matroids share a candidate bitmap and an output cursor.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatroidIntersection

open Cslib.WordRAM Cslib.Algorithms.Lean.Matroid

private abbrev bank {r : ℕ} : Fin r ↪ Fin (5 + r) := Fin.natAddEmb 5
private abbrev boundary {r : ℕ} (j : Fin 5) : Fin (5 + r) := Fin.castAdd r j

private theorem bank_ne {r : ℕ} (i : Fin r) (j : Fin 5) : bank i ≠ boundary j := by
  intro eq
  have h := congrArg Fin.val eq
  change 5 + i.val = j.val at h
  omega

/-- Reset the indicated outer scan index to zero and run an endpoint or pair segment. -/
@[expose] def scanSegment {r : ℕ} (g : Fin 9 ↪ Fin r) (pairs : Bool) (ask : Code .standard r) :
    Code .standard r :=
  if pairs then .seq (.op (.copy (g 1) (g 3))) (scanPairs g ask)
  else .seq (.op (.copy (g 2) (g 3))) (scanOutside g false ask)

/-- Save the resulting end pointer after a segment in one of the five dedicated registers. -/
@[expose] def collectSegment {r : ℕ} (g : Fin 9 ↪ Fin r) (pairs : Bool) (ask : Code .standard r)
    (stop : Fin 5) : Code .standard (5 + r) :=
  .seq ((scanSegment g pairs ask).rename (Fin.natAdd 5))
    (.op (.copy (Fin.castAdd r stop) (Fin.natAdd 5 (g 7))))

/-- Stream both endpoint lists, then both pair lists in the order of `exchTables`. The five
low registers retain the interval boundaries regardless of either supplied routine's scratch. -/
@[expose] def buildExchangeTables {r : ℕ} (g : Fin 9 ↪ Fin r) (ask₁ ask₂ : Code .standard r) :
    Code .standard (5 + r) :=
  .seq (.op (.copy (Fin.castAdd r 0) (Fin.natAdd 5 (g 7))))
    (.seq (collectSegment g false ask₁ 1) (.seq (collectSegment g false ask₂ 2)
      (.seq (collectSegment g true ask₁ 3) (collectSegment g true ask₂ 4))))

private def segmentWords {n : ℕ} (pairs : Bool) (indep : Finset (Fin n) → Bool)
    (I : Finset (Fin n)) : List ℕ :=
  let V := List.finRange n
  if pairs then
    ((exchPairs V I).filter fun e => indep (exchangeCandidate I e.2 (some e.1))).flatMap
      fun e => [e.1.val, e.2.val]
  else (((V.filter (· ∉ I)).filter fun y => indep (exchangeCandidate I y none)).map Fin.val)

private theorem scanSegment_exec {r w lim Q : ℕ} (g : Fin 9 ↪ Fin r) (b : Block)
    (pairs : Bool) (indep : Finset (Fin b.length) → Bool) (ask : Code .standard r)
    (hr : IndepRoutine g w lim Q b indep ask) (I : Finset (Fin b.length)) (d : Data r)
    (hb : d.Bounded w) (p : RowRegisters g b none d) (hm : b.Realizes d.mem (membership I))
    (hw : Fits w lim) (hs : b.base + b.length ≤ d.regs (g 7))
    (hc : d.regs (g 7) + (segmentWords pairs indep I).length ≤ lim) :
    ∃ z t h, Exec w (scanSegment g pairs ask) d z (t + h) ∧
      t ≤ Q * (b.length - I.card) * (if pairs then I.card else 1) ∧
      h ≤ (if pairs then 8 * b.length + (20 * b.length + 1) * I.card else 20 * b.length) + 3 ∧
      TableOutput g lim d z (segmentWords pairs indep I) ∧ RowRegisters g b none z := by
  cases pairs with
  | false =>
    let a := d.set (g 2) (d.regs (g 3))
    have run : Exec w (Code.op (B := .standard) (.copy (g 2) (g 3))) d a 1 := Exec.copy
    have af {j : Fin 9} (h : j ≠ 2) : a.regs (g j) = d.regs (g j) :=
      Function.update_of_ne (g.injective.ne h) _ _
    have pa : RowRegisters g b none a := ⟨(af (by decide)).trans p.base, by simp,
      (af (by decide)).trans p.zero, (af (by decide)).trans p.one, (af (by decide)).trans p.size⟩
    have ac := af (j := 7) (by decide)
    obtain ⟨z, t, h, he, ht, hh, hout, _, hf⟩ := scanOutside_exec g b indep ask hr I none (by simp)
      a (run.bounded hb) pa (by simp [a, p.zero]) hm hw (ac ▸ hs)
      (by simpa [ac, segmentWords, ← List.map_eq_flatMap] using hc)
    obtain ⟨_, houtlen⟩ := (List.nodup_finRange b.length).length_filter_mem_finset
      (by simp : I ⊆ (List.finRange b.length).toFinset)
    refine ⟨z, t, h + 1, ?_, by simpa only [houtlen, List.length_finRange,
      Bool.false_eq_true, ↓reduceIte, Nat.mul_one] using ht, by simp; omega, ?_, ?_⟩
    · exact (by omega : 1 + (t + h) = t + (h + 1)) ▸ (run.seq he)
    · refine ⟨by simpa [ac, segmentWords, ← List.map_eq_flatMap] using hout.cursor,
        by simpa [ac, segmentWords, ← List.map_eq_flatMap] using hout.array, ?_⟩
      intro j hj hother
      exact hout.frame _ hj (by simpa [ac, segmentWords, ← List.map_eq_flatMap] using hother)
    · exact ⟨(hf 0 (by decide) (by decide) (by decide) (by decide)).trans pa.base, by simp,
        (hf 3 (by decide) (by decide) (by decide) (by decide)).trans pa.zero,
        (hf 4 (by decide) (by decide) (by decide) (by decide)).trans pa.one,
        (hf 6 (by decide) (by decide) (by decide) (by decide)).trans pa.size⟩
  | true =>
    let a := d.set (g 1) (d.regs (g 3))
    have run : Exec w (Code.op (B := .standard) (.copy (g 1) (g 3))) d a 1 := Exec.copy
    have af {j : Fin 9} (h : j ≠ 1) : a.regs (g j) = d.regs (g j) :=
      Function.update_of_ne (g.injective.ne h) _ _
    have pa : RowRegisters g b none a := ⟨(af (by decide)).trans p.base, by simp,
      (af (by decide)).trans p.zero, (af (by decide)).trans p.one, (af (by decide)).trans p.size⟩
    have ac := af (j := 7) (by decide)
    obtain ⟨z, t, h, he, ht, hh, hout, pz, _⟩ := scanPairs_exec g b indep ask hr I a
      (run.bounded hb) pa (by simp [a, p.zero]) hm hw (ac ▸ hs)
      (by simpa [ac, segmentWords] using hc)
    refine ⟨z, t, h + 1, ?_, ht, by simp; omega, ?_, pz⟩
    · exact (by omega : 1 + (t + h) = t + (h + 1)) ▸ (run.seq he)
    · exact ⟨ac ▸ hout.cursor, ac ▸ hout.array, fun j hj hother =>
        hout.frame _ hj (by simpa [ac, segmentWords] using hother)⟩

private theorem collectSegment_exec {r w lim Q : ℕ} (g : Fin 9 ↪ Fin r) (b : Block)
    (pairs : Bool) (indep : Finset (Fin b.length) → Bool) (ask : Code .standard r)
    (hr : IndepRoutine g w lim Q b indep ask) (I : Finset (Fin b.length)) (stop : Fin 5)
    (d : Data (5 + r)) (hb : d.Bounded w) (p : RowRegisters g b none (d.comap bank))
    (hm : b.Realizes d.mem (membership I)) (hw : Fits w lim)
    (hs : b.base + b.length ≤ d.regs (bank (g 7)))
    (hc : d.regs (bank (g 7)) + (segmentWords pairs indep I).length ≤ lim) :
    ∃ z t h, Exec w (collectSegment g pairs ask stop) d z (t + h) ∧
      t ≤ Q * (b.length - I.card) * (if pairs then I.card else 1) ∧
      h ≤ (if pairs then 8 * b.length + (20 * b.length + 1) * I.card else 20 * b.length) + 4 ∧
      TableOutput (g.trans bank) lim d z (segmentWords pairs indep I) ∧
      RowRegisters g b none (z.comap bank) ∧
      z.regs (boundary stop) = z.regs (bank (g 7)) ∧
      ∀ j : Fin 5, j ≠ stop → z.regs (boundary j) = d.regs (boundary j) := by
  obtain ⟨a, t, h, run, ht, hh, hout, pa⟩ :=
    scanSegment_exec g b pairs indep ask hr I (d.comap bank) (hb.comap bank) p hm hw hs hc
  let u := a.extend bank d
  have he : Exec w ((scanSegment g pairs ask).rename bank) d u (t + h) := run.rename bank.injective
  let z := u.set (boundary stop) (u.regs (bank (g 7)))
  have copy : Exec w (Code.op (B := .standard) (.copy (boundary stop) (bank (g 7)))) u z 1 :=
    Exec.copy
  have ua (i : Fin r) : u.regs (bank i) = a.regs i :=
    Data.extend_regs_of_eq bank.injective a d i _ rfl
  have za (i : Fin r) : z.regs (bank i) = a.regs i :=
    (Function.update_of_ne (bank_ne i stop) _ _).trans (ua i)
  have hz : z.comap bank = a := by
    ext i
    · exact za i
    · rfl
  refine ⟨z, t, h + 1, ?_, ht, by omega, ?_, hz ▸ pa, ?_, ?_⟩
  · exact Nat.add_assoc .. ▸ he.seq copy
  · exact ⟨(za (g 7)).trans hout.cursor, hout.array, hout.frame⟩
  · exact (Function.update_self ..).trans ((ua _).trans (za _).symm)
  · intro j hj
    have ne : boundary (r := r) j ≠ boundary stop := fun h => hj ((Fin.castAddEmb r).injective h)
    simpa [z, Function.update_of_ne ne] using
      Data.extend_regs_of_forall_ne a d (boundary j) (fun i => bank_ne i j)

/-- From a bounded machine holding the current-set bitmap and output cursor, run the four filters
of the existing solver. The first five registers delimit their raw word arrays. Host instructions
and the instructions of the two supplied independence programs have separate bounds. -/
theorem buildExchangeTables_exec {r w limit Q₁ Q₂ : ℕ} (g : Fin 9 ↪ Fin r) (b : Block)
    (indep₁ indep₂ : Finset (Fin b.length) → Bool) (ask₁ ask₂ : Code .standard r)
    (hr₁ : IndepRoutine g w limit Q₁ b indep₁ ask₁) (hr₂ : IndepRoutine g w limit Q₂ b indep₂ ask₂)
    (I : Finset (Fin b.length)) (d : Data (5 + r)) (hb : d.Bounded w)
    (p : RowRegisters g b none (d.comap (Fin.natAdd 5))) (hm : b.Realizes d.mem (membership I))
    (hw : Fits w limit) (hs : b.base + b.length ≤ d.regs (Fin.natAdd 5 (g 7))) :
    let T := exchTables indep₁ indep₂ (List.finRange b.length) I
    let s := T.sources.map Fin.val
    let k := T.sinks.map Fin.val
    let f := T.arcs₁.flatMap fun e => [e.1.val, e.2.val]
    let l := T.arcs₂.flatMap fun e => [e.1.val, e.2.val]
    let start := d.regs (Fin.natAdd 5 (g 7))
    start + (s ++ k ++ f ++ l).length ≤ limit →
    ∃ z oracle host, Exec w (buildExchangeTables g ask₁ ask₂) d z (oracle + host) ∧
      oracle ≤ (Q₁ + Q₂) * (b.length - I.card) * (1 + I.card) ∧
      host ≤ 56 * b.length + 2 * (20 * b.length + 1) * I.card + 17 ∧
      TableOutput (g.trans (Fin.natAddEmb 5)) limit d z (s ++ k ++ f ++ l) ∧
      z.regs ∘ Fin.castAdd r = ![start, start + s.length, start + s.length + k.length,
        start + s.length + k.length + f.length, start + (s ++ k ++ f ++ l).length] := by
  dsimp only
  intro cap
  let s := segmentWords false indep₁ I
  let k := segmentWords false indep₂ I
  let f := segmentWords true indep₁ I
  let l := segmentWords true indep₂ I
  let start := d.regs (bank (g 7))
  change b.base + b.length ≤ start at hs
  change start + (s ++ k ++ f ++ l).length ≤ limit at cap
  simp only [List.length_append] at cap
  let d₀ := d.set (boundary 0) start
  have init : Exec w (Code.op (B := .standard) (.copy (boundary 0) (bank (g 7)))) d d₀ 1 :=
    Exec.copy
  have dc (i : Fin r) : d₀.regs (bank i) = d.regs (bank i) :=
    Function.update_of_ne (bank_ne i 0) _ _
  have dregs : d₀.comap bank = d.comap bank := by
    ext i
    · exact dc i
    · rfl
  have ds : d₀.regs (bank (g 7)) = start := dc _
  have hzero : d₀.regs (boundary 0) = start := by simp [d₀]
  have o₀ : TableOutput (g.trans bank) limit d d₀ [] := TableOutput.empty ds rfl
  obtain ⟨a, t₁, h₁, r₁, q₁, c₁, o₁, p₁, u₁, e₁⟩ :=
    collectSegment_exec g b false indep₁ ask₁ hr₁ I 1 d₀ (init.bounded hb) (dregs ▸ p) hm hw
      (ds ▸ hs) (by change d₀.regs (bank (g 7)) + s.length ≤ limit; omega)
  have cur₁ : a.regs (bank (g 7)) = start + s.length := o₁.cursor.trans (congrArg (· + s.length) ds)
  have ho₁ : TableOutput (g.trans bank) limit d a s := by
    simpa only [List.nil_append] using o₀.append o₁ (by change start + 0 ≤ limit; omega)
  obtain ⟨a', t₂, h₂, r₂, q₂, c₂, o₂, p₂, u₂, e₂⟩ :=
    collectSegment_exec g b false indep₂ ask₂ hr₂ I 2 a (r₁.bounded (init.bounded hb)) p₁
      (ho₁.represented b hs (by change start ≤ limit; omega) hm) hw (by omega)
      (by change a.regs (bank (g 7)) + k.length ≤ limit; omega)
  have cur₂ : a'.regs (bank (g 7)) = start + s.length + k.length :=
    o₂.cursor.trans (congrArg (· + k.length) cur₁)
  have ho₂ : TableOutput (g.trans bank) limit d a' (s ++ k) :=
    ho₁.append o₂ (by change start + s.length ≤ limit; omega)
  obtain ⟨a'', t₃, h₃, r₃, q₃, c₃, o₃, p₃, u₃, e₃⟩ :=
    collectSegment_exec g b true indep₁ ask₁ hr₁ I 3 a'
      (r₂.bounded (r₁.bounded (init.bounded hb))) p₂
      (ho₂.represented b hs (by change start ≤ limit; omega) hm) hw (by omega)
      (by change a'.regs (bank (g 7)) + f.length ≤ limit; omega)
  have cur₃ : a''.regs (bank (g 7)) = start + s.length + k.length + f.length :=
    o₃.cursor.trans (congrArg (· + f.length) cur₂)
  have ho₃ : TableOutput (g.trans bank) limit d a'' (s ++ k ++ f) :=
    ho₂.append o₃ (by change start + (s ++ k).length ≤ limit; rw [List.length_append]; omega)
  obtain ⟨z, t₄, h₄, r₄, q₄, c₄, o₄, _, u₄, e₄⟩ :=
    collectSegment_exec g b true indep₂ ask₂ hr₂ I 4 a''
      (r₃.bounded (r₂.bounded (r₁.bounded (init.bounded hb)))) p₃
      (ho₃.represented b hs (by change start ≤ limit; omega) hm) hw (by omega)
      (by change a''.regs (bank (g 7)) + l.length ≤ limit; omega)
  have ho₄ : TableOutput (g.trans bank) limit d z (s ++ k ++ f ++ l) :=
    ho₃.append o₄ (by
      change start + (s ++ k ++ f).length ≤ limit
      simp only [List.length_append]
      omega)
  have run := init.seq (r₁.seq (r₂.seq (r₃.seq r₄)))
  refine ⟨z, t₁ + t₂ + t₃ + t₄, 1 + h₁ + h₂ + h₃ + h₄, ?_, ?_, ?_, ho₄, ?_⟩
  · exact (by omega : 1 + ((t₁ + h₁) + ((t₂ + h₂) + ((t₃ + h₃) + (t₄ + h₄)))) =
        (t₁ + t₂ + t₃ + t₄) + (1 + h₁ + h₂ + h₃ + h₄)) ▸ run
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_one] at q₁ q₂ q₃ q₄
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
    omega
  · simp only [Bool.false_eq_true, ↓reduceIte] at c₁ c₂ c₃ c₄
    rw [Nat.mul_assoc]
    omega
  · change z.regs ∘ Fin.castAdd r = ![start, start + s.length, start + s.length + k.length,
      start + s.length + k.length + f.length, start + (s ++ k ++ f ++ l).length]
    funext i
    fin_cases i
    · exact (e₄ 0 (by decide)).trans ((e₃ 0 (by decide)).trans
        ((e₂ 0 (by decide)).trans ((e₁ 0 (by decide)).trans hzero)))
    · exact (e₄ 1 (by decide)).trans ((e₃ 1 (by decide)).trans
        ((e₂ 1 (by decide)).trans (u₁.trans cur₁)))
    · exact (e₄ 2 (by decide)).trans ((e₃ 2 (by decide)).trans (u₂.trans cur₂))
    · exact (e₄ 3 (by decide)).trans (u₃.trans cur₃)
    · exact u₄.trans ho₄.cursor

end Cslib.Algorithms.WordRAM.MatroidIntersection
