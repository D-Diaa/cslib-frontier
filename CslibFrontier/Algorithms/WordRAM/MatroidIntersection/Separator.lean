/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatroidIntersection.TableSearch
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Returning a matroid-intersection rank certificate from BFS distances

When no exchange path exists, a candidate belongs to the rank separator exactly when its BFS
distance is the unreachable sentinel. The terminal scan divides each original candidate's
distance by that positive sentinel and stores the resulting zero or one in place.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatroidIntersection

open Cslib.WordRAM Cslib.Algorithms.Lean.Matroid Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.WordRAM.EdmondsKarp

private theorem separator_of_sink {n : ℕ} (T : ExchTables (Fin n)) :
    let N := searchNetwork T
    let f := Network.Flow.zero N
    2 + n ≤ f.resDist N.t →
    Cslib.Reachability.IsSrcTgtSeparator (List.finRange n) T.arc T.src T.tgt
      ((List.finRange n).filter fun i => f.resDist (Fin.natAdd 2 i) < 2 + n) := by
  intro N f ht
  let R := (List.finRange n).filter fun i => f.resDist (Fin.natAdd 2 i) < 2 + n
  have hr (i : Fin n) : i ∈ R ↔ f.ResReachable N.s (Fin.natAdd 2 i) := by
    simpa [R] using f.resDist_lt_card_iff_resReachable (Fin.natAdd 2 i)
  have ht' : ¬f.ResReachable N.s N.t := by
    have := f.resDist_lt_card_iff_resReachable N.t
    rw [Fintype.card_fin] at this
    exact fun h => (Nat.not_lt_of_ge ht) (this.mpr h)
  refine ⟨fun _ _ => by simp, fun i _ hi => (hr i).mpr (Relation.ReflTransGen.single ?_),
    fun i hi j _ hj => (hr j).mpr (((hr i).mp hi).tail ?_), ?_⟩
  · simp [N, f, Network.Flow.resCap, searchNetwork, hi]
  · simp [N, f, Network.Flow.resCap, searchNetwork, hj]
  · intro i hi
    apply Bool.eq_false_iff.mpr
    intro h
    apply ht' (((hr i).mp hi).tail ?_)
    simp [N, f, Network.Flow.resCap, searchNetwork, h]

/-- An unreachable virtual sink yields a maximum common independent set and a rank-tight
partition. An original vertex is in the first side precisely when its distance is the sentinel. -/
theorem rankCertificate_of_sink {n : ℕ} {M₁ M₂ : Matroid (Fin n)}
    {indep₁ indep₂ : Finset (Fin n) → Bool}
    (h₁ : ∀ S, indep₁ S = true ↔ M₁.Indep (S : Set (Fin n)))
    (h₂ : ∀ S, indep₂ S = true ↔ M₂.Indep (S : Set (Fin n)))
    (I : Finset (Fin n)) (hI : IsCommonIndep M₁ M₂ I) :
    let T := exchTables indep₁ indep₂ (List.finRange n) I
    let N := searchNetwork T
    let f := Network.Flow.zero N
    2 + n ≤ f.resDist N.t →
    ∃ U : Finset (Fin n), (∀ i, i ∈ U ↔ f.resDist (Fin.natAdd 2 i) = 2 + n) ∧
      IsMaxCommonIndep M₁ M₂ Finset.univ I ∧
      (I.card : ℕ∞) = M₁.eRk (U : Set (Fin n)) + M₂.eRk ((Finset.univ \ U : Finset (Fin n)) :
        Set (Fin n)) := by
  intro T N f ht
  let R := (List.finRange n).filter fun i => f.resDist (Fin.natAdd 2 i) < 2 + n
  let U := Finset.univ \ R.toFinset
  have hV : (List.finRange n).toFinset = Finset.univ := by ext; simp
  have heq := card_eq_of_exchTables_separator h₁ h₂ (I := I) (by simp [hV]) hI
    (separator_of_sink T ht)
  rw [hV] at heq
  refine ⟨U, ?_, isMaxCommonIndep_of_card_eq_eRk_add_eRk (Finset.subset_univ _) hI heq, heq⟩
  intro i
  have hb := f.resDist_le_card (Fin.natAdd 2 i)
  rw [Fintype.card_fin] at hb
  simp [U, R]
  omega

private abbrev cur : Fin 5 := 0
private abbrev stop : Fin 5 := 1
private abbrev sentinel : Fin 5 := 2
private abbrev one : Fin 5 := 3
private abbrev value : Fin 5 := 4

private def maskBody : Code .standard 5 := ram[
  value ← *cur; value ← value / sentinel; *cur ← value; cur ← cur + one ]

/-- Replace the distances in a half-open array by their quotients by the unreachable sentinel.
Registers 0 and 1 are the cursor and exclusive end, 2 holds the sentinel, 3 holds one and 4 is
scratch. Each step reads and overwrites exactly one consecutive word. -/
def separatorMask : Code .standard 5 := .loop (.lt cur stop) maskBody

private theorem mask_exec {w : ℕ} (n : ℕ) (d : Data 5) (hb : d.Bounded w)
    (hs : d.regs stop = d.regs cur + n) (ho : d.regs one = 1) :
    ∃ z, Exec w separatorMask d z (6 * n + 2) ∧ z.regs cur = d.regs stop ∧
      ∀ a, z.mem a = if d.regs cur ≤ a ∧ a < d.regs stop then d.mem a / d.regs sentinel
        else d.mem a := by
  induction n generalizing d with
  | zero =>
    rw [Nat.add_zero] at hs
    have he : ¬(Cond.lt cur stop).Holds d := by simp [hs]
    exact ⟨d, Exec.loop_exit he, hs.symm, fun _ => by simp [hs]⟩
  | succ n ih =>
    have hc : (Cond.lt cur stop).Holds d := by change _ < _; omega
    have hinc := (hb.1 stop).of_le (by omega : d.regs cur + 1 ≤ d.regs stop)
    have hdiv := (hb.2 (d.regs cur)).of_le (Nat.div_le_self _ (d.regs sentinel))
    have hstep : ∃ e, Exec w maskBody d e 4 ∧ e.regs cur = d.regs cur + 1 ∧
        (∀ j, j ≠ cur → j ≠ value → e.regs j = d.regs j) ∧
        e.mem = Function.update d.mem (d.regs cur) (d.mem (d.regs cur) / d.regs sentinel) := by
      wram_exec [maskBody, ho, hinc, hdiv]
      refine ⟨?_, ?_, ?_⟩
      · wram_simp [ho]
      · intro j hc hv
        wram_simp [hc, hv]
      · wram_simp
    obtain ⟨e, he, hcur, hr, hm⟩ := hstep
    have hstop := hr stop (by decide) (by decide)
    obtain ⟨z, hz, hend, hmem⟩ := ih e (he.bounded hb) (by omega)
      ((hr one (by decide) (by decide)).trans ho)
    refine ⟨z, ?_, hend.trans hstop, ?_⟩
    · rw [show 6 * (n + 1) + 2 = 4 + (6 * n + 2) + 2 by omega]
      exact Exec.loop_iter hc he hz
    · intro j
      rw [hmem, hcur, hstop, hr sentinel (by decide) (by decide), hm]
      by_cases hj : j = d.regs cur
      · subst j
        simp [show d.regs cur < d.regs stop by omega]
      · simp only [Function.update_of_ne hj]
        by_cases h : d.regs cur ≤ j ∧ j < d.regs stop
        · simp [h, show d.regs cur + 1 ≤ j ∧ j < d.regs stop by omega]
        · have hout : ¬ (d.regs cur + 1 ≤ j ∧ j < d.regs stop) := by omega
          simp only [h, hout, ↓reduceIte]

/-- On the stopping branch of dense search, execute the mask conversion in exactly six
instructions per original vertex plus two for loop exit. The resulting words represent a
rank-tight separator and certify maximal cardinality of the current common independent set.
Every cell outside these original-vertex distance words is preserved. -/
theorem separatorMask_exec {n w : ℕ} {M₁ M₂ : Matroid (Fin n)}
    {indep₁ indep₂ : Finset (Fin n) → Bool}
    (h₁ : ∀ S, indep₁ S = true ↔ M₁.Indep (S : Set (Fin n)))
    (h₂ : ∀ S, indep₂ S = true ↔ M₂.Indep (S : Set (Fin n)))
    (I : Finset (Fin n)) (hI : IsCommonIndep M₁ M₂ I) (mb sb : ℕ) (d : Data 5) :
    let c : Ctx := ⟨2 + n, mb, sb, 1⟩
    let T := exchTables indep₁ indep₂ (List.finRange n) I
    let N := searchNetwork T
    let f := Network.Flow.zero N
    d.Bounded w → d.regs 0 = distAddr c 2 → d.regs 1 = distAddr c 2 + n →
    d.regs 2 = 2 + n → d.regs 3 = 1 →
    (∀ v, d.mem (distAddr c v.val) = f.resDist v) →
    2 + n ≤ d.mem (distAddr c N.t.val) →
    ∃ (z : Data 5) (U : Finset (Fin n)), Exec w separatorMask d z (6 * n + 2) ∧
      (∀ i : Fin n, z.mem (distAddr c (2 + i.val)) = if i ∈ U then 1 else 0) ∧
      IsMaxCommonIndep M₁ M₂ Finset.univ I ∧
      (I.card : ℕ∞) = M₁.eRk (U : Set (Fin n)) + M₂.eRk ((Finset.univ \ U : Finset (Fin n)) :
        Set (Fin n)) ∧
      ∀ a, a < distAddr c 2 ∨ distAddr c 2 + n ≤ a → z.mem a = d.mem a := by
  intro c T N f hb hstart hstop hsent ho hd hfail
  rw [hd N.t] at hfail
  obtain ⟨U, hu, hmax, heq⟩ := rankCertificate_of_sink h₁ h₂ I hI hfail
  obtain ⟨z, hz, _, hmem⟩ := mask_exec n d hb (hstart ▸ hstop) ho
  refine ⟨z, U, hz, ?_, hmax, heq, ?_⟩
  · intro i
    let v := Fin.natAdd 2 i
    have hget : d.mem (distAddr c (2 + i.val)) = f.resDist v := hd v
    have haddr : d.regs cur ≤ distAddr c (2 + i.val) ∧ distAddr c (2 + i.val) < d.regs stop := by
      rw [hstart, hstop]
      dsimp [distAddr]
      omega
    rw [hmem, ite_eq_left haddr, hsent, hget]
    by_cases hi : i ∈ U
    · have he : f.resDist v = 2 + n := (hu i).mp hi
      simp [hi, he]
    · have he : f.resDist v ≠ 2 + n := fun he => hi ((hu i).mpr he)
      have hle := f.resDist_le_card v
      rw [Fintype.card_fin] at hle
      simp [hi, Nat.div_eq_of_lt (show f.resDist v < 2 + n by omega)]
  · intro a ha
    rw [hmem]
    have hnot : ¬ (d.regs cur ≤ a ∧ a < d.regs stop) := by
      change ¬ (d.regs 0 ≤ a ∧ a < d.regs 1)
      omega
    simp only [hnot, ↓reduceIte]

end Cslib.Algorithms.WordRAM.MatroidIntersection
