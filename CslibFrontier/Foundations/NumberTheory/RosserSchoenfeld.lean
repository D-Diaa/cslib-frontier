/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Chebyshev

import CslibFrontier.Foundations.Analysis.SpecialFunctions.StirlingUpper
import CslibFrontier.Foundations.NumberTheory.Mertens
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Dyadic Prime-Counting Bounds (Rosser–Schoenfeld 1962)

Elementary, unconditional formalization of Rosser and Schoenfeld's explicit dyadic prime-counting
bounds [RosserSchoenfeld1962] (Section 3, Theorem 2, Corollary 3, eqs. (3.8)–(3.9), p. 69) via
Chebyshev's 30-identity (`U(x) = T(x) + T(x / 30) - T(x / 2) - T(x / 3) - T(x / 5)` where
`T(x) = log ⌊x⌋₊!`, cf. Section 5, Theorem 25, eq. (5.3), p. 77) together with a kernel-verified
finite prime-counting tree up to `6400`. No external prime tables or unformalized zeta-zero
computations are used.

## Main results

* `Cslib.ForMathlib.NumberTheory.chebyshevPsi_ge_chebyshev30`: explicit lower bound
  `A * x - 5 / 2 * Real.log x - 3 ≤ Chebyshev.psi x` for `1 ≤ x`, where
  `A = 7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5`.
* `Cslib.ForMathlib.NumberTheory.chebyshevPsi_le_chebyshev30`: explicit upper bound
  `Chebyshev.psi x ≤ 6 / 5 * A * x + 3 / 4 * Real.log x ^ 2 + 5 / 2 * Real.log x + 3` for
  `1 ≤ x` (sharper in the remainder than eq. (5.3)).
* `Cslib.ForMathlib.NumberTheory.three_fifths_div_log_lt_primeCounting_two_mul_sub`:
  `3 * x / (5 * Real.log x) < Nat.primeCounting ⌊2 * x⌋₊ - Nat.primeCounting ⌊x⌋₊` for
  `41 / 2 ≤ x` ([RosserSchoenfeld1962], eq. (3.8)).
* `Cslib.ForMathlib.NumberTheory.primeCounting_two_mul_sub_pos`:
  `0 < (Nat.primeCounting ⌊2 * x⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ)` for `1 < x`
  ([RosserSchoenfeld1962], eq. (3.9), left inequality).
* `Cslib.ForMathlib.NumberTheory.primeCounting_two_mul_sub_lt_seven_fifths_div_log`:
  `(Nat.primeCounting ⌊2 * x⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) < 7 * x / (5 * Real.log x)`
  for `1 < x` ([RosserSchoenfeld1962], eq. (3.9), right inequality).
* `Cslib.ForMathlib.NumberTheory.exists_strictMono_odd_primes_in_dyadic_Icc`:
  existence of `m` strictly increasing odd primes in `[R, 2 * R]` when `21 ≤ R` and
  `(m : ℝ) ≤ 3 * R / (5 * Real.log R)`.
* `Cslib.ForMathlib.NumberTheory.exists_strictMono_odd_primes_in_dyadic_Icc_of_ceil_log_le`:
  existence of `m` strictly increasing odd primes in `[R, 2 * R]` when
  `max 21 ⌈10 * (m : ℝ) * Real.log (4 * m)⌉₊ ≤ R`.

## References

* [J. B. Rosser and L. Schoenfeld, *Approximate formulas for some functions of prime numbers*,
  Illinois J. Math. 6(1), 64–94, 1962][RosserSchoenfeld1962], Section 3, Theorem 2, Corollary 3,
  eqs. (3.8)–(3.9) (p. 69), and Section 5, Theorem 25, eq. (5.3) (p. 77).
-/

public section

namespace Cslib.ForMathlib.NumberTheory

open Finset
open scoped Chebyshev

/-! ### Kernel-verified prime counting up to `6400` -/

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89]

private def isPrimeSmall (p : ℕ) : Bool :=
  2 ≤ p && smallPrimes.all fun d => d * d > p || p % d != 0

private theorem smallPrimes_prime_check :
    smallPrimes.all (fun p => 2 ≤ p && (List.range p).all (fun d => d < 2 || p % d != 0)) =
      true := by decide

private theorem smallPrimes_complete_check :
    (List.range 91).all
        (fun q => q < 2 || smallPrimes.contains q ||
          (List.range q).any (fun d => 2 ≤ d && q % d == 0)) = true := by decide

private theorem smallPrimes_prime_of_mem {d : ℕ} (hd : d ∈ smallPrimes) : d.Prime := by
  have hall := List.all_eq_true.mp smallPrimes_prime_check d hd
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at hall
  refine Nat.prime_def_lt'.mpr ⟨hall.1, fun m hm2 hm hdvd => ?_⟩
  rcases hall.2 m hm with hm' | hm'
  · omega
  · exact hm' (Nat.mod_eq_zero_of_dvd hdvd)

private theorem mem_smallPrimes_of_prime_of_lt {q : ℕ} (hq : q.Prime) (h91 : q < 91) :
    q ∈ smallPrimes := by
  have hall := List.all_eq_true.mp smallPrimes_complete_check q (List.mem_range.mpr h91)
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_eq_mem, List.any_eq_true,
    List.mem_range, Bool.and_eq_true, beq_iff_eq] at hall
  rcases hall with (hq2 | hmem) | ⟨d, hdq, hd2, hd_dvd⟩
  · exfalso; exact (Nat.not_lt_of_ge hq.two_le) hq2
  · exact hmem
  · exfalso
    rcases hq.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hd_dvd) with rfl | rfl <;> omega

private theorem isPrimeSmall_iff_prime {p : ℕ} (hp : p < 8281) :
    isPrimeSmall p = true ↔ p.Prime := by
  constructor
  · intro h
    simp only [isPrimeSmall, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    by_contra hnp
    have hpos : 0 < p := by omega
    let q := p.minFac
    have hq_pr : q.Prime := Nat.minFac_prime (by omega)
    have hq_dvd : q ∣ p := Nat.minFac_dvd p
    have hq_sq : q * q ≤ p := by simpa only [sq] using Nat.minFac_sq_le_self hpos hnp
    have hq91 : q < 91 := by nlinarith
    rcases h.2 q (mem_smallPrimes_of_prime_of_lt hq_pr hq91) with hgt | hmod
    · omega
    · exact hmod (Nat.mod_eq_zero_of_dvd hq_dvd)
  · intro hp_pr
    simp only [isPrimeSmall, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, bne_iff_ne, ne_eq]
    refine ⟨hp_pr.two_le, fun d hd => ?_⟩
    by_cases hdsq : d * d ≤ p
    · right
      have hd_pr : d.Prime := smallPrimes_prime_of_mem hd
      have hdp : d < p := by nlinarith [hd_pr.two_le]
      intro hmod
      rcases hp_pr.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl
      · exact Nat.not_prime_one hd_pr
      · omega
    · left; omega

private inductive PrimeTree where
  | empty : PrimeTree
  | leaf : ℕ → List ℕ → PrimeTree
  | node : ℕ → PrimeTree → PrimeTree → PrimeTree

private def PrimeTree.count : PrimeTree → ℕ
  | .empty => 0
  | .leaf _ ps => ps.length
  | .node c _ _ => c

private def countLe : List ℕ → ℕ → ℕ
  | [], _ => 0
  | p :: ps, x => if p ≤ x then 1 + countLe ps x else 0

private def checkLeafPrimes : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | p :: ps, prev, hi => prev < p && p < hi && isPrimeSmall p && checkLeafPrimes ps p hi

private def checkLeafComplete : ℕ → ℕ → List ℕ → Bool
  | 0, _, ps => ps.isEmpty
  | rem + 1, x, ps =>
    match ps with
    | p :: rest =>
      if x == p then isPrimeSmall x && checkLeafComplete rem (x + 1) rest
      else !isPrimeSmall x && checkLeafComplete rem (x + 1) (p :: rest)
    | [] => !isPrimeSmall x && checkLeafComplete rem (x + 1) []

private def PrimeTree.valid : ℕ → ℕ → PrimeTree → Bool
  | _, lo, .empty => decide (51 ≤ lo)
  | 0, lo, .leaf lo' ps =>
    lo' == 64 * lo &&
      if lo < 51 then checkLeafComplete 64 (64 * lo) ps
      else checkLeafPrimes ps (64 * lo - 1) (64 * lo + 64)
  | d + 1, lo, .node c l r =>
    c == l.count + r.count && l.valid d lo && r.valid d (lo + 2 ^ d)
  | _, _, _ => false

private def PrimeTree.pi : ℕ → ℕ → PrimeTree → ℕ → ℕ
  | _, _, .empty, _ => 0
  | 0, _, .leaf _ ps, x => countLe ps x
  | d + 1, lo, .node _ l r, x =>
    let mid := 64 * (lo + 2 ^ d)
    if x < mid then l.pi d lo x
    else l.count + r.pi d (lo + 2 ^ d) x
  | _, _, _, _ => 0

private theorem countLe_eq_length_filter {ps : List ℕ} (hps : ps.Pairwise (· < ·)) (x : ℕ) :
    countLe ps x = (ps.filter (· ≤ x)).length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hps' : ps.Pairwise (· < ·) := hps.tail
    by_cases hpx : p ≤ x
    · simp [countLe, hpx, ih hps', Nat.add_comm]
    · have hnone : ps.filter (· ≤ x) = [] := List.filter_eq_nil_iff.mpr fun q hq => by
        have hpq := List.rel_of_pairwise_cons hps hq
        simp only [decide_eq_true_eq]
        omega
      simp [countLe, hpx, hnone]

private theorem countLe_le_card_primes_Ico {ps : List ℕ} (hps : ps.Pairwise (· < ·))
    {A B : ℕ} (hmem : ∀ p ∈ ps, A ≤ p ∧ p < B ∧ p.Prime) (x : ℕ) :
    countLe ps x ≤ ((Ico A (min (x + 1) B)).filter Nat.Prime).card := by
  rw [countLe_eq_length_filter hps x, ← List.toFinset_card_of_nodup (hps.nodup.filter _)]
  refine Finset.card_le_card fun p hp => ?_
  have hpf := List.mem_filter.mp (List.mem_toFinset.mp hp)
  have hx := decide_eq_true_eq.mp hpf.2
  obtain ⟨hA, hB, hp_pr⟩ := hmem p hpf.1
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hA, Nat.lt_min.mpr ⟨by omega, hB⟩⟩, hp_pr⟩

private theorem checkLeafPrimes_spec {ps : List ℕ} {prev hi : ℕ} (hhi : hi ≤ 8281)
    (hok : checkLeafPrimes ps prev hi = true) :
    ps.Pairwise (· < ·) ∧ ∀ p ∈ ps, prev < p ∧ p < hi ∧ p.Prime := by
  induction ps generalizing prev with
  | nil => exact ⟨List.Pairwise.nil, fun _ h => (List.not_mem_nil h).elim⟩
  | cons p ps ih =>
    simp only [checkLeafPrimes, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨hprev, hphi⟩, hsm⟩, hrest⟩
    obtain ⟨hpw, hmem⟩ := ih hrest
    refine ⟨List.pairwise_cons.mpr ⟨fun q hq => (hmem q hq).1, hpw⟩, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact ⟨hprev, hphi, (isPrimeSmall_iff_prime (by omega)).mp hsm⟩
    · have hq := hmem q hq'
      exact ⟨hprev.trans hq.1, hq.2⟩

private theorem checkLeafComplete_spec {rem x : ℕ} {ps : List ℕ} (hbd : x + rem ≤ 8281)
    (hok : checkLeafComplete rem x ps = true) :
    ps.Pairwise (· < ·) ∧ (∀ p ∈ ps, x ≤ p ∧ p < x + rem ∧ p.Prime) ∧
      (∀ y, x ≤ y → y < x + rem → y.Prime → y ∈ ps) := by
  induction rem generalizing x ps with
  | zero =>
    simp only [checkLeafComplete, List.isEmpty_iff] at hok
    subst hok
    exact ⟨List.Pairwise.nil, fun _ h => (List.not_mem_nil h).elim, fun _ _ _ => by omega⟩
  | succ rem ih =>
    cases ps with
    | nil =>
      simp only [checkLeafComplete] at hok
      have hsm : isPrimeSmall x = false := Bool.eq_false_iff.mpr (by
        intro ht
        simp [ht] at hok)
      have hrest := (Bool.and_eq_true _ _).mp hok
      obtain ⟨hpw, hmem, hcomp⟩ := ih (x := x + 1) (ps := []) (by omega) hrest.2
      refine ⟨hpw, fun _ h => (List.not_mem_nil h).elim, fun y hy1 hy2 hy_pr => ?_⟩
      rcases eq_or_lt_of_le hy1 with rfl | hlt
      · have := (isPrimeSmall_iff_prime (by omega)).mpr hy_pr
        simp [this] at hsm
      · exact hcomp y hlt (by omega) hy_pr
    | cons p rest =>
      simp only [checkLeafComplete] at hok
      split_ifs at hok with hxp
      · have hxp' : x = p := beq_iff_eq.mp hxp
        subst hxp'
        simp only [Bool.and_eq_true] at hok
        obtain ⟨hpw, hmem, hcomp⟩ := ih (x := x + 1) (ps := rest) (by omega) hok.2
        refine ⟨List.pairwise_cons.mpr ⟨fun q hq => (hmem q hq).1, hpw⟩, fun q hq => ?_, ?_⟩
        · rcases List.mem_cons.mp hq with rfl | hq'
          · exact ⟨le_rfl, by omega, (isPrimeSmall_iff_prime (by omega)).mp hok.1⟩
          · have hq := hmem q hq'
            exact ⟨by omega, by omega, hq.2.2⟩
        · intro y hy1 hy2 hy_pr
          rcases eq_or_lt_of_le hy1 with rfl | hlt
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hcomp y hlt (by omega) hy_pr)
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
        obtain ⟨hpw, hmem, hcomp⟩ := ih (x := x + 1) (ps := p :: rest) (by omega) hok.2
        refine ⟨hpw, fun q hq => ?_, fun y hy1 hy2 hy_pr => ?_⟩
        · have hq' := hmem q hq
          exact ⟨by omega, by omega, hq'.2.2⟩
        · rcases eq_or_lt_of_le hy1 with rfl | hlt
          · have := (isPrimeSmall_iff_prime (by omega)).mpr hy_pr
            simp [this] at hok
          · exact hcomp y hlt (by omega) hy_pr

private theorem card_filter_Ico_primes_split {A mid B : ℕ} (h1 : A ≤ mid) (h2 : mid ≤ B) :
    ((Ico A B).filter Nat.Prime).card =
      ((Ico A mid).filter Nat.Prime).card + ((Ico mid B).filter Nat.Prime).card := by
  rw [← Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive A mid B)),
    ← Finset.filter_union, Finset.Ico_union_Ico_eq_Ico h1 h2]

private theorem leaf_exact_of_complete {lo' : ℕ} {ps : List ℕ} (hbd : lo' + 64 ≤ 8281)
    (hok : checkLeafComplete 64 lo' ps = true) :
    ps.length = ((Ico lo' (lo' + 64)).filter Nat.Prime).card ∧
      ∀ x, countLe ps x = ((Ico lo' (min (x + 1) (lo' + 64))).filter Nat.Prime).card := by
  obtain ⟨hpw, hmem, hcomp⟩ := checkLeafComplete_spec hbd hok
  have heq : ps.toFinset = (Ico lo' (lo' + 64)).filter Nat.Prime := Finset.ext fun p => by
    simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨fun hp => let ⟨h1, h2, h3⟩ := hmem p hp; ⟨⟨h1, h2⟩, h3⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ => hcomp p h1 h2 h3⟩
  refine ⟨?_, fun x => ?_⟩
  · rw [← List.toFinset_card_of_nodup hpw.nodup, heq]
  · rw [countLe_eq_length_filter hpw x, ← List.toFinset_card_of_nodup (hpw.nodup.filter _)]
    congr 1
    ext p
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_filter,
      Finset.mem_Ico]
    refine ⟨fun ⟨hp, hpx⟩ => ?_, fun ⟨⟨h1, h2⟩, h3⟩ => ?_⟩
    · obtain ⟨h1, h2, h3⟩ := hmem p hp
      exact ⟨⟨h1, Nat.lt_min.mpr ⟨by omega, h2⟩⟩, h3⟩
    · exact ⟨hcomp p h1 (lt_of_lt_of_le h2 (min_le_right _ _)) h3,
        Nat.le_of_lt_succ (lt_of_lt_of_le h2 (min_le_left _ _))⟩

private theorem primeTree_valid_empty (d lo : ℕ) (h51 : 51 ≤ lo) :
    let A := 64 * lo
    let B := 64 * (lo + 2 ^ d)
    PrimeTree.empty.count ≤ ((Ico A B).filter Nat.Prime).card ∧
      (∀ x, PrimeTree.empty.pi d lo x ≤ ((Ico A (min (x + 1) B)).filter Nat.Prime).card) ∧
      (B ≤ 3264 → PrimeTree.empty.count = ((Ico A B).filter Nat.Prime).card) ∧
      (∀ x < 3264,
        PrimeTree.empty.pi d lo x = ((Ico A (min (x + 1) B)).filter Nat.Prime).card) := by
  have h2d : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  refine ⟨by simp [PrimeTree.count], fun _ => by simp [PrimeTree.pi],
    fun hB => by omega, fun x hx => ?_⟩
  have hemp : Ico (64 * lo) (min (x + 1) (64 * (lo + 2 ^ d))) = ∅ :=
    Finset.Ico_eq_empty (by omega)
  simp [PrimeTree.pi, hemp]

private theorem primeTree_valid_leaf (lo : ℕ) (t : PrimeTree)
    (hvalid : t.valid 0 lo = true) (hbd : 64 * (lo + 2 ^ 0) ≤ 8281) :
    let A := 64 * lo
    let B := 64 * (lo + 2 ^ 0)
    t.count ≤ ((Ico A B).filter Nat.Prime).card ∧
      (∀ x, t.pi 0 lo x ≤ ((Ico A (min (x + 1) B)).filter Nat.Prime).card) ∧
      (B ≤ 3264 → t.count = ((Ico A B).filter Nat.Prime).card) ∧
      (∀ x < 3264, t.pi 0 lo x = ((Ico A (min (x + 1) B)).filter Nat.Prime).card) := by
  cases t with
  | empty =>
    simp only [PrimeTree.valid, decide_eq_true_eq] at hvalid
    exact primeTree_valid_empty 0 lo hvalid
  | node _ _ _ => simp [PrimeTree.valid] at hvalid
  | leaf lo' ps =>
    simp only [PrimeTree.valid, Bool.and_eq_true, beq_iff_eq] at hvalid
    rcases hvalid with ⟨rfl, hleaf⟩
    by_cases h51 : lo < 51
    · simp only [h51, ↓reduceIte] at hleaf
      obtain ⟨hlen, hpi⟩ := leaf_exact_of_complete (by omega) hleaf
      exact ⟨hlen.le, fun x => (hpi x).le, fun _ => hlen, fun x _ => hpi x⟩
    · simp only [h51, ↓reduceIte] at hleaf
      obtain ⟨hpw, hmem⟩ := checkLeafPrimes_spec (by omega) hleaf
      have hmem' : ∀ p ∈ ps, 64 * lo ≤ p ∧ p < 64 * (lo + 1) ∧ p.Prime := fun p hp =>
        let ⟨h1, h2, h3⟩ := hmem p hp; ⟨by omega, by omega, h3⟩
      have hlen := countLe_le_card_primes_Ico hpw hmem' (64 * (lo + 1))
      have hfilt : ps.filter (· ≤ 64 * (lo + 1)) = ps :=
        List.filter_eq_self.mpr fun p hp => decide_eq_true (hmem' p hp).2.1.le
      rw [countLe_eq_length_filter hpw, hfilt, Nat.min_eq_right (by omega)] at hlen
      refine ⟨hlen, fun x => countLe_le_card_primes_Ico hpw hmem' x,
        fun hB => by omega, fun x hx => ?_⟩
      have hzero : countLe ps x = 0 := by
        rw [countLe_eq_length_filter hpw, List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro p hp
        simp only [decide_eq_true_eq]
        have := (hmem' p hp).1; omega
      have hpow0 : (2 : ℕ) ^ 0 = 1 := rfl
      have hemp : Ico (64 * lo) (min (x + 1) (64 * (lo + 2 ^ 0))) = ∅ :=
        Finset.Ico_eq_empty (by omega)
      simp only [PrimeTree.pi]
      rw [hzero, hemp, Finset.filter_empty, Finset.card_empty]

private theorem primeTree_valid_node {d lo c : ℕ} {l r : PrimeTree} (hc : c = l.count + r.count)
    (ihl : l.count ≤ ((Ico (64 * lo) (64 * (lo + 2 ^ d))).filter Nat.Prime).card ∧
      (∀ x, l.pi d lo x ≤
        ((Ico (64 * lo) (min (x + 1) (64 * (lo + 2 ^ d)))).filter Nat.Prime).card) ∧
      (64 * (lo + 2 ^ d) ≤ 3264 →
        l.count = ((Ico (64 * lo) (64 * (lo + 2 ^ d))).filter Nat.Prime).card) ∧
      (∀ x < 3264, l.pi d lo x =
        ((Ico (64 * lo) (min (x + 1) (64 * (lo + 2 ^ d)))).filter Nat.Prime).card))
    (ihr : r.count ≤
        ((Ico (64 * (lo + 2 ^ d)) (64 * (lo + 2 ^ d + 2 ^ d))).filter Nat.Prime).card ∧
      (∀ x, r.pi d (lo + 2 ^ d) x ≤
        ((Ico (64 * (lo + 2 ^ d))
          (min (x + 1) (64 * (lo + 2 ^ d + 2 ^ d)))).filter Nat.Prime).card) ∧
      (64 * (lo + 2 ^ d + 2 ^ d) ≤ 3264 →
        r.count = ((Ico (64 * (lo + 2 ^ d)) (64 * (lo + 2 ^ d + 2 ^ d))).filter Nat.Prime).card) ∧
      (∀ x < 3264, r.pi d (lo + 2 ^ d) x =
        ((Ico (64 * (lo + 2 ^ d))
          (min (x + 1) (64 * (lo + 2 ^ d + 2 ^ d)))).filter Nat.Prime).card)) :
    let A := 64 * lo
    let B := 64 * (lo + 2 ^ (d + 1))
    (PrimeTree.node c l r).count ≤ ((Ico A B).filter Nat.Prime).card ∧
      (∀ x, (PrimeTree.node c l r).pi (d + 1) lo x ≤
        ((Ico A (min (x + 1) B)).filter Nat.Prime).card) ∧
      (B ≤ 3264 → (PrimeTree.node c l r).count = ((Ico A B).filter Nat.Prime).card) ∧
      (∀ x < 3264, (PrimeTree.node c l r).pi (d + 1) lo x =
        ((Ico A (min (x + 1) B)).filter Nat.Prime).card) := by
  obtain ⟨hlc, hlpi, hlc_eq, hlpi_eq⟩ := ihl
  obtain ⟨hrc, hrpi, hrc_eq, hrpi_eq⟩ := ihr
  have hpow : 64 * (lo + 2 ^ (d + 1)) = 64 * (lo + 2 ^ d + 2 ^ d) := by rw [Nat.pow_succ]; ring
  dsimp only; rw [hpow, PrimeTree.count, hc]
  have hle1 : 64 * lo ≤ 64 * (lo + 2 ^ d) := Nat.mul_le_mul_left 64 (Nat.le_add_right _ _)
  have hle2 : 64 * (lo + 2 ^ d) ≤ 64 * (lo + 2 ^ d + 2 ^ d) :=
    Nat.mul_le_mul_left 64 (Nat.le_add_right _ _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [card_filter_Ico_primes_split hle1 hle2]; exact Nat.add_le_add hlc hrc
  · intro x; simp only [PrimeTree.pi]
    split_ifs with hxm
    · have hml := Nat.min_eq_left (by omega : x + 1 ≤ 64 * (lo + 2 ^ d))
      rw [Nat.min_eq_left (by omega)]
      exact (hlpi x).trans_eq (by rw [hml])
    · rw [card_filter_Ico_primes_split hle1 (le_min (by omega) hle2)]
      exact Nat.add_le_add hlc (hrpi x)
  · intro hB
    rw [card_filter_Ico_primes_split hle1 hle2, hlc_eq (hle2.trans hB), hrc_eq hB]
  · intro x hx; simp only [PrimeTree.pi]
    split_ifs with hxm
    · have hml := Nat.min_eq_left (by omega : x + 1 ≤ 64 * (lo + 2 ^ d))
      rw [Nat.min_eq_left (by omega)]
      exact (hlpi_eq x hx).trans (by rw [hml])
    · rw [card_filter_Ico_primes_split hle1 (le_min (by omega) hle2), hlc_eq (by omega),
        hrpi_eq x hx]

private theorem primeTree_valid_spec (d lo : ℕ) (t : PrimeTree)
    (hvalid : t.valid d lo = true) (hbd : 64 * (lo + 2 ^ d) ≤ 8281) :
    let A := 64 * lo
    let B := 64 * (lo + 2 ^ d)
    t.count ≤ ((Ico A B).filter Nat.Prime).card ∧
      (∀ x, t.pi d lo x ≤ ((Ico A (min (x + 1) B)).filter Nat.Prime).card) ∧
      (B ≤ 3264 → t.count = ((Ico A B).filter Nat.Prime).card) ∧
      (∀ x < 3264, t.pi d lo x = ((Ico A (min (x + 1) B)).filter Nat.Prime).card) := by
  induction d generalizing lo t with
  | zero => exact primeTree_valid_leaf lo t hvalid hbd
  | succ d ih =>
    cases t with
    | empty =>
      simp only [PrimeTree.valid, decide_eq_true_eq] at hvalid
      exact primeTree_valid_empty (d + 1) lo hvalid
    | leaf _ _ => simp [PrimeTree.valid] at hvalid
    | node c l r =>
      simp only [PrimeTree.valid, Bool.and_eq_true, beq_iff_eq] at hvalid
      rcases hvalid with ⟨⟨hc, hl⟩, hr⟩
      have hpow : 64 * (lo + 2 ^ (d + 1)) = 64 * (lo + 2 ^ d + 2 ^ d) := by rw [Nat.pow_succ]; ring
      rw [hpow] at hbd
      have hb1 : 64 * (lo + 2 ^ d) ≤ 64 * (lo + 2 ^ d + 2 ^ d) :=
        Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
      exact primeTree_valid_node hc (ih lo l hl (hb1.trans hbd)) (ih (lo + 2 ^ d) r hr hbd)

private def primeTree6400 : PrimeTree :=
  .node 834
    (.node 564
      (.node 309
        (.node 172
          (.node 97
            (.node 54
              (.node 31
                (.leaf 0 [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61])
                (.leaf 64 [67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127]))
              (.node 23
                (.leaf 128 [131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191])
                (.leaf 192 [193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251])))
            (.node 43
              (.node 22
                (.leaf 256 [257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317])
                (.leaf 320 [331, 337, 347, 349, 353, 359, 367, 373, 379, 383]))
              (.node 21
                (.leaf 384 [389, 397, 401, 409, 419, 421, 431, 433, 439, 443])
                (.leaf 448 [449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509]))))
          (.node 75
            (.node 38
              (.node 18
                (.leaf 512 [521, 523, 541, 547, 557, 563, 569, 571])
                (.leaf 576 [577, 587, 593, 599, 601, 607, 613, 617, 619, 631]))
              (.node 20
                (.leaf 640 [641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701])
                (.leaf 704 [709, 719, 727, 733, 739, 743, 751, 757, 761])))
            (.node 37
              (.node 19
                (.leaf 768 [769, 773, 787, 797, 809, 811, 821, 823, 827, 829])
                (.leaf 832 [839, 853, 857, 859, 863, 877, 881, 883, 887]))
              (.node 18
                (.leaf 896 [907, 911, 919, 929, 937, 941, 947, 953])
                (.leaf 960 [967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021])))))
        (.node 137
          (.node 70
            (.node 35
              (.node 18
                (.leaf 1024 [1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087])
                (.leaf 1088 [1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151]))
              (.node 17
                (.leaf 1152 [1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213])
                (.leaf 1216 [1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279])))
            (.node 35
              (.node 15
                (.leaf 1280 [1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327])
                (.leaf 1344 [1361, 1367, 1373, 1381, 1399]))
              (.node 20
                (.leaf 1408 [1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471])
                (.leaf 1472 [1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531]))))
          (.node 67
            (.node 36
              (.node 19
                (.leaf 1536 [1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597])
                (.leaf 1600 [1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663]))
              (.node 17
                (.leaf 1664 [1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723])
                (.leaf 1728 [1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789])))
            (.node 31
              (.node 15
                (.leaf 1792 [1801, 1811, 1823, 1831, 1847])
                (.leaf 1856 [1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913]))
              (.node 16
                (.leaf 1920 [1931, 1933, 1949, 1951, 1973, 1979])
                (.leaf 1984 [1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039]))))))
      (.node 255
        (.node 130
          (.node 66
            (.node 33
              (.node 17
                (.leaf 2048 [2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111])
                (.leaf 2112 [2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161]))
              (.node 16
                (.leaf 2176 [2179, 2203, 2207, 2213, 2221, 2237, 2239])
                (.leaf 2240 [2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297])))
            (.node 33
              (.node 18
                (.leaf 2304 [2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357])
                (.leaf 2368 [2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423]))
              (.node 15
                (.leaf 2432 [2437, 2441, 2447, 2459, 2467, 2473, 2477])
                (.leaf 2496 [2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557]))))
          (.node 64
            (.node 34
              (.node 15
                (.leaf 2560 [2579, 2591, 2593, 2609, 2617, 2621])
                (.leaf 2624 [2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687]))
              (.node 19
                (.leaf 2688 [2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749])
                (.leaf 2752 [2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803])))
            (.node 30
              (.node 15
                (.leaf 2816 [2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879])
                (.leaf 2880 [2887, 2897, 2903, 2909, 2917, 2927, 2939]))
              (.node 15
                (.leaf 2944 [2953, 2957, 2963, 2969, 2971, 2999, 3001])
                (.leaf 3008 [3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067])))))
        (.node 125
          (.node 63
            (.node 29
              (.node 13
                (.leaf 3072 [3079, 3083, 3089, 3109, 3119, 3121])
                (.leaf 3136 [3137, 3163, 3167, 3169, 3181, 3187, 3191]))
              (.node 16
                (.leaf 3200 [3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259])
                (.leaf 3264 [3271, 3299, 3301, 3307, 3313, 3319, 3323])))
            (.node 34
              (.node 14
                (.leaf 3328 [3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391])
                (.leaf 3392 [3407, 3413, 3433, 3449]))
              (.node 20
                (.leaf 3456 [3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517])
                (.leaf 3520 [3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583]))))
          (.node 62
            (.node 30
              (.node 16
                (.leaf 3584 [3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643])
                (.leaf 3648 [3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709]))
              (.node 14
                (.leaf 3712 [3719, 3727, 3733, 3739, 3761, 3767, 3769])
                (.leaf 3776 [3779, 3793, 3797, 3803, 3821, 3823, 3833])))
            (.node 32
              (.node 17
                (.leaf 3840 [3847, 3851, 3853, 3863, 3877, 3881, 3889])
                (.leaf 3904 [3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967]))
              (.node 15
                (.leaf 3968 [3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027])
                (.leaf 4032 [4049, 4051, 4057, 4073, 4079, 4091, 4093])))))))
    (.node 270
      (.node 237
        (.node 121
          (.node 59
            (.node 30
              (.node 14
                (.leaf 4096 [4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159])
                (.leaf 4160 [4177, 4201, 4211, 4217, 4219]))
              (.node 16
                (.leaf 4224 [4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283])
                (.leaf 4288 [4289, 4297, 4327, 4337, 4339, 4349])))
            (.node 29
              (.node 13
                (.leaf 4352 [4357, 4363, 4373, 4391, 4397, 4409])
                (.leaf 4416 [4421, 4423, 4441, 4447, 4451, 4457, 4463]))
              (.node 16
                (.leaf 4480 [4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523])
                (.leaf 4544 [4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603]))))
          (.node 62
            (.node 28
              (.node 16
                (.leaf 4608 [4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663])
                (.leaf 4672 [4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733]))
              (.node 12
                (.leaf 4736 [4751, 4759, 4783, 4787, 4789, 4793, 4799])
                (.leaf 4800 [4801, 4813, 4817, 4831, 4861])))
            (.node 34
              (.node 16
                (.leaf 4864 [4871, 4877, 4889, 4903, 4909, 4919])
                (.leaf 4928 [4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987]))
              (.node 18
                (.leaf 4992 [4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051])
                (.leaf 5056 [5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119])))))
        (.node 116
          (.node 54
            (.node 23
              (.node 12
                (.leaf 5120 [5147, 5153, 5167, 5171, 5179])
                (.leaf 5184 [5189, 5197, 5209, 5227, 5231, 5233, 5237]))
              (.node 11
                (.leaf 5248 [5261, 5273, 5279, 5281, 5297, 5303, 5309])
                (.leaf 5312 [5323, 5333, 5347, 5351])))
            (.node 31
              (.node 19
                (.leaf 5376 [5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437])
                (.leaf 5440 [5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503]))
              (.node 12
                (.leaf 5504 [5507, 5519, 5521, 5527, 5531, 5557, 5563])
                (.leaf 5568 [5569, 5573, 5581, 5591, 5623]))))
          (.node 62
            (.node 36
              (.node 18
                (.leaf 5632 [5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693])
                (.leaf 5696 [5701, 5711, 5717, 5737, 5741, 5743, 5749]))
              (.node 18
                (.leaf 5760 [5779, 5783, 5791, 5801, 5807, 5813, 5821])
                (.leaf 5824 [5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881])))
            (.node 26
              (.node 10
                (.leaf 5888 [5897, 5903, 5923, 5927, 5939])
                (.leaf 5952 [5953, 5981, 5987, 6007, 6011]))
              (.node 16
                (.leaf 6016 [6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079])
                (.leaf 6080 [6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143]))))))
      (.node 33
        (.node 33
          (.node 33
            (.node 33
              (.node 15
                (.leaf 6144 [6151, 6163, 6173, 6197, 6199, 6203])
                (.leaf 6208 [6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271]))
              (.node 18
                (.leaf 6272 [6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329])
                (.leaf 6336 [6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397])))
            .empty)
          .empty)
        .empty))

private theorem primeTree6400_valid : primeTree6400.valid 7 0 = true := by decide

private theorem primeTree6400_pi_le (x : ℕ) :
    primeTree6400.pi 7 0 x ≤ Nat.primeCounting x := by
  have h1 := (primeTree_valid_spec 7 0 primeTree6400 primeTree6400_valid (by norm_num)).2.1 x
  simp only [Nat.mul_zero, Nat.zero_add] at h1
  rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Icc_zero]
  refine h1.trans (Finset.card_le_card fun p hp => ?_)
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc] at hp ⊢
  exact ⟨⟨hp.1.1, Nat.le_of_lt_succ (lt_of_lt_of_le hp.1.2 (min_le_left _ _))⟩, hp.2⟩

private theorem primeTree6400_pi_eq {x : ℕ} (hx : x < 3264) :
    primeTree6400.pi 7 0 x = Nat.primeCounting x := by
  have h1 := (primeTree_valid_spec 7 0 primeTree6400 primeTree6400_valid (by norm_num)).2.2.2 x hx
  have hpow7 : 64 * (0 + 2 ^ 7) = 8192 := by norm_num
  rw [Nat.mul_zero, hpow7, Nat.min_eq_left (by omega)] at h1
  rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Icc_zero, h1]
  congr 1

private def check38List : ℕ → List (ℕ × ℕ) → Option ℕ
  | a, [] => some a
  | a, (b, k) :: rest =>
    if a ≤ b && 2 ^ k ≤ (b + 1) ^ 8 &&
        5 * (primeTree6400.pi 7 0 (2 * a) - primeTree6400.pi 7 0 b) * k * 866 >
          3 * (b + 1) * 10000 then
      check38List (b + 1) rest
    else none

private def ivs38 : List (ℕ × ℕ) := [
  (22, 36), (26, 38), (30, 39), (36, 41), (42, 43), (50, 45), (60, 47), (70, 49), (82, 51),
  (96, 52), (112, 54), (130, 56), (156, 58), (190, 60), (228, 62), (276, 64), (330, 66),
  (408, 69), (490, 71), (598, 73), (732, 76), (886, 78), (1084, 80), (1318, 82), (1600, 85),
  (1950, 87), (2382, 89), (2916, 92), (3199, 93)]

private theorem ivs38_ok : check38List 21 ivs38 = some 3200 := by decide

private def check39List : ℕ → List (ℕ × ℕ) → Option ℕ
  | a, [] => some a
  | a, (b, k) :: rest =>
    if a ≤ b && a ^ 8 ≤ 2 ^ k &&
        5 * (primeTree6400.pi 7 0 (2 * b + 1) - primeTree6400.pi 7 0 a) * k * 867 <
          7 * a * 10000 then
      check39List (b + 1) rest
    else none

private def ivs39 : List (ℕ × ℕ) := [
  (5, 13), (8, 21), (13, 26), (20, 31), (29, 36), (40, 40), (53, 43), (73, 47), (97, 50),
  (127, 53), (167, 56), (218, 60), (283, 63), (368, 66), (469, 69), (599, 72), (754, 74),
  (952, 77), (999, 80)]

private theorem ivs39_ok : check39List 3 ivs39 = some 1000 := by decide

private theorem primeCounting_pos_20_ok :
    (List.range 19).all
        (fun i => decide (primeTree6400.pi 7 0 (i + 2) < primeTree6400.pi 7 0 (2 * (i + 2)))) =
      true := by decide

private theorem check38List_spec {a e : ℕ} {l : List (ℕ × ℕ)} (hok : check38List a l = some e) :
    a ≤ e ∧ ∀ n, a ≤ n → n < e →
      ∃ a' b k, a' ≤ n ∧ n ≤ b ∧ b < e ∧ 2 ^ k ≤ (b + 1) ^ 8 ∧
        3 * (b + 1) * 10000 <
          5 * (primeTree6400.pi 7 0 (2 * a') - primeTree6400.pi 7 0 b) * k * 866 := by
  induction l generalizing a with
  | nil =>
    simp only [check38List, Option.some.injEq] at hok
    subst hok
    exact ⟨le_rfl, fun _ _ _ => by omega⟩
  | cons bk rest ih =>
    rcases bk with ⟨b, k⟩
    simp only [check38List] at hok
    split_ifs at hok with hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt] at hcond
    rcases hcond with ⟨⟨hab, hpow⟩, hineq⟩
    obtain ⟨hbe, hrest⟩ := ih hok
    refine ⟨by omega, fun n han hne => ?_⟩
    rcases le_or_gt n b with hnb | hbn
    · exact ⟨a, b, k, han, hnb, by omega, hpow, hineq⟩
    · exact hrest n hbn hne

private theorem check39List_spec {a e : ℕ} {l : List (ℕ × ℕ)} (hok : check39List a l = some e) :
    a ≤ e ∧ ∀ n, a ≤ n → n < e →
      ∃ a' b k, a ≤ a' ∧ a' ≤ n ∧ n ≤ b ∧ b < e ∧ a' ^ 8 ≤ 2 ^ k ∧
        5 * (primeTree6400.pi 7 0 (2 * b + 1) - primeTree6400.pi 7 0 a') * k * 867 <
          7 * a' * 10000 := by
  induction l generalizing a with
  | nil =>
    simp only [check39List, Option.some.injEq] at hok
    subst hok
    exact ⟨le_rfl, fun _ _ _ => by omega⟩
  | cons bk rest ih =>
    rcases bk with ⟨b, k⟩
    simp only [check39List] at hok
    split_ifs at hok with hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨hab, hpow⟩, hineq⟩
    obtain ⟨hbe, hrest⟩ := ih hok
    refine ⟨by omega, fun n han hne => ?_⟩
    rcases le_or_gt n b with hnb | hbn
    · exact ⟨a, b, k, le_rfl, han, hnb, by omega, hpow, hineq⟩
    · obtain ⟨a', b', k', ha', ha'n, hnb', hb'e, hpow', hineq'⟩ := hrest n hbn hne
      exact ⟨a', b', k', by omega, ha'n, hnb', hb'e, hpow', hineq'⟩

/-! ### Monotonicity of `x / Real.log x` and finite-range dyadic bounds -/

private theorem div_log_mono {a b : ℝ} (ha : Real.exp 1 ≤ a) (hab : a ≤ b) :
    a / Real.log a ≤ b / Real.log b := by
  have ha0 : 0 < a := lt_of_lt_of_le (Real.exp_pos 1) ha
  have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
  have hlog_ge1 : 1 ≤ Real.log a := Real.log_exp 1 ▸ Real.log_le_log (Real.exp_pos 1) ha
  have hlog_a0 : 0 < Real.log a := by linarith
  have hlog_b0 : 0 < Real.log b := lt_of_lt_of_le hlog_a0 (Real.log_le_log ha0 hab)
  have hsub := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
  rw [Real.log_div hb0.ne' ha0.ne'] at hsub
  have h1 : a * (Real.log b - Real.log a) ≤ b - a := by
    have hmul := mul_le_mul_of_nonneg_left hsub ha0.le
    rwa [mul_sub_one, mul_div_cancel₀ _ ha0.ne'] at hmul
  exact (div_le_div_iff₀ hlog_a0 hlog_b0).mpr (by nlinarith)

private theorem log_div_anti {a b : ℝ} (ha : Real.exp 1 ≤ a) (hab : a ≤ b) :
    Real.log b / b ≤ Real.log a / a := by
  have h := div_log_mono ha hab
  have ha0 : 0 < a := lt_of_lt_of_le (Real.exp_pos 1) ha
  have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
  have hlog_a0 : 0 < Real.log a :=
    lt_of_lt_of_le zero_lt_one (Real.log_exp 1 ▸ Real.log_le_log (Real.exp_pos 1) ha)
  have hlog_b0 : 0 < Real.log b := lt_of_lt_of_le hlog_a0 (Real.log_le_log ha0 hab)
  rw [div_le_div_iff₀ hlog_a0 hlog_b0] at h
  exact (div_le_div_iff₀ hb0 ha0).mpr (by linarith)

private theorem log_two_mul_div_le {a x : ℝ} (ha : Real.exp 1 ≤ 2 * a) (hax : a ≤ x) :
    Real.log (2 * x) / x ≤ Real.log (2 * a) / a := by
  have h := log_div_anti ha (by linarith : 2 * a ≤ 2 * x)
  have h2a : Real.log (2 * x) / x = 2 * (Real.log (2 * x) / (2 * x)) := by ring
  have h2b : Real.log (2 * a) / a = 2 * (Real.log (2 * a) / (2 * a)) := by ring
  rw [h2a, h2b]; linarith

private theorem log_sq_div_anti {a b : ℝ} (ha : Real.exp 2 ≤ a) (hab : a ≤ b) :
    Real.log b ^ 2 / b ≤ Real.log a ^ 2 / a := by
  have ha0 : 0 < a := lt_of_lt_of_le (Real.exp_pos 2) ha
  have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
  have hsq_a : Real.exp 1 ≤ √a := Real.le_sqrt_of_sq_le (by
    rw [sq, ← Real.exp_add]; norm_num; exact ha)
  have h1 := log_div_anti hsq_a (Real.sqrt_le_sqrt hab)
  rw [Real.log_sqrt ha0.le, Real.log_sqrt hb0.le] at h1
  have h2 : Real.log b / √b ≤ Real.log a / √a := by
    have hba : Real.log b / √b = 2 * (Real.log b / 2 / √b) := by ring
    have haa : Real.log a / √a = 2 * (Real.log a / 2 / √a) := by ring
    linarith
  have h2le : (1 : ℝ) ≤ Real.exp 2 := by
    have := Real.add_one_le_exp (2 : ℝ); linarith
  have hpos_a : 0 ≤ Real.log a / √a :=
    div_nonneg (Real.log_nonneg (h2le.trans ha)) (Real.sqrt_nonneg a)
  have hpos_b : 0 ≤ Real.log b / √b :=
    div_nonneg (Real.log_nonneg (h2le.trans (ha.trans hab))) (Real.sqrt_nonneg b)
  have hsq := sq_le_sq₀ hpos_b hpos_a |>.mpr h2
  rwa [div_pow, div_pow, Real.sq_sqrt hb0.le, Real.sq_sqrt ha0.le] at hsq

private theorem exp_one_le_three : Real.exp 1 ≤ (3 : ℝ) := Real.exp_one_lt_three.le

private theorem exp_two_le_nine : Real.exp 2 ≤ (9 : ℝ) := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  exact (mul_le_mul exp_one_le_three exp_one_le_three (Real.exp_pos 1).le (by norm_num)).trans
    (by norm_num)

private theorem chebyshevA_bounds :
    (9212920227 / 10000000000 : ℝ) <
        7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5 ∧
      7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5 <
        (9212920232 / 10000000000 : ℝ) :=
  ⟨by linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9],
    by linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]⟩

private theorem finite_lower_38 {x : ℝ} (hx_lo : 21 ≤ x) (hx_hi : x < 3200) :
    3 * x / (5 * Real.log x) < (Nat.primeCounting ⌊2 * x⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  set n := ⌊x⌋₊
  have hn21 : 21 ≤ n := Nat.le_floor (by exact_mod_cast hx_lo)
  have hn3200 : n < 3200 := Nat.floor_lt (by linarith) |>.mpr (by exact_mod_cast hx_hi)
  obtain ⟨_, hspec⟩ := check38List_spec ivs38_ok
  obtain ⟨a', b, k, ha'n, hnb, hb3200, hpow, hineq⟩ := hspec n hn21 hn3200
  have h2a_le : primeTree6400.pi 7 0 (2 * a') ≤ Nat.primeCounting (2 * n) :=
    (primeTree6400_pi_le (2 * a')).trans (Nat.monotone_primeCounting (by omega))
  have hb_eq : primeTree6400.pi 7 0 b = Nat.primeCounting b := primeTree6400_pi_eq (by omega)
  have hn_le_b : Nat.primeCounting n ≤ Nat.primeCounting b := Nat.monotone_primeCounting hnb
  have h2n_le : 2 * n ≤ ⌊2 * x⌋₊ := Nat.le_floor (by
    have := Nat.floor_le (by linarith : 0 ≤ x); push_cast; linarith)
  have hpi_diff : ((primeTree6400.pi 7 0 (2 * a') - primeTree6400.pi 7 0 b : ℕ) : ℝ) ≤
      (Nat.primeCounting ⌊2 * x⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
    have h1 := Nat.monotone_primeCounting h2n_le
    have hnat : primeTree6400.pi 7 0 (2 * a') - primeTree6400.pi 7 0 b ≤
        Nat.primeCounting ⌊2 * x⌋₊ - Nat.primeCounting n := by omega
    rw [← Nat.cast_sub (Nat.monotone_primeCounting (Nat.floor_mono (by linarith)))]
    exact_mod_cast hnat
  have hlog2 : (6928 / 10000 : ℝ) < Real.log 2 := Real.log_two_gt_d9.trans' (by norm_num)
  have hlog_b : (k : ℝ) * (866 / 10000 : ℝ) ≤ Real.log ((b : ℝ) + 1) := by
    have h2k : (2 : ℝ) ^ k ≤ ((b : ℝ) + 1) ^ 8 := by exact_mod_cast hpow
    have hlog := Real.log_le_log (by positivity) h2k
    rw [Real.log_pow, Real.log_pow] at hlog; norm_num at hlog
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have hlog_b_pos : 0 < Real.log ((b : ℝ) + 1) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < b + 1))
  have hx_lt_n1 : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hdiv_mono : x / Real.log x ≤ ((b : ℝ) + 1) / Real.log ((b : ℝ) + 1) :=
    div_log_mono (exp_one_le_three.trans (by linarith))
      (le_trans hx_lt_n1.le (by exact_mod_cast (by omega : n + 1 ≤ b + 1)))
  have hineqR : 3 * ((b : ℝ) + 1) * 10000 <
      5 * ((primeTree6400.pi 7 0 (2 * a') - primeTree6400.pi 7 0 b : ℕ) : ℝ) * (k : ℝ) * 866 := by
    exact_mod_cast hineq
  have hmul : ((primeTree6400.pi 7 0 (2 * a') - primeTree6400.pi 7 0 b : ℕ) : ℝ) *
      ((k : ℝ) * (866 / 10000)) ≤
      ((primeTree6400.pi 7 0 (2 * a') - primeTree6400.pi 7 0 b : ℕ) : ℝ) *
        Real.log ((b : ℝ) + 1) := mul_le_mul_of_nonneg_left hlog_b (Nat.cast_nonneg _)
  have hlt_b : 3 * ((b : ℝ) + 1) / (5 * Real.log ((b : ℝ) + 1)) <
      ((primeTree6400.pi 7 0 (2 * a') - primeTree6400.pi 7 0 b : ℕ) : ℝ) :=
    (div_lt_iff₀ (by positivity)).mpr (by linarith)
  calc 3 * x / (5 * Real.log x)
      = (3 / 5) * (x / Real.log x) := by ring
    _ ≤ (3 / 5) * (((b : ℝ) + 1) / Real.log ((b : ℝ) + 1)) := by gcongr
    _ = 3 * ((b : ℝ) + 1) / (5 * Real.log ((b : ℝ) + 1)) := by ring
    _ < ((primeTree6400.pi 7 0 (2 * a') - primeTree6400.pi 7 0 b : ℕ) : ℝ) := hlt_b
    _ ≤ (Nat.primeCounting ⌊2 * x⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) := hpi_diff

private theorem finite_upper_39 {x : ℝ} (hx_lo : 3 ≤ x) (hx_hi : x < 1000) :
    (Nat.primeCounting ⌊2 * x⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) < 7 * x / (5 * Real.log x) := by
  set n := ⌊x⌋₊
  have hn3 : 3 ≤ n := Nat.le_floor (by exact_mod_cast hx_lo)
  have hn1000 : n < 1000 := Nat.floor_lt (by linarith) |>.mpr (by exact_mod_cast hx_hi)
  obtain ⟨_, hspec⟩ := check39List_spec ivs39_ok
  obtain ⟨a', b, k, ha'3, ha'n, hnb, hb1000, hpow, hineq⟩ := hspec n hn3 hn1000
  have ha'_eq : primeTree6400.pi 7 0 a' = Nat.primeCounting a' := primeTree6400_pi_eq (by omega)
  have hb_eq : primeTree6400.pi 7 0 (2 * b + 1) = Nat.primeCounting (2 * b + 1) :=
    primeTree6400_pi_eq (by omega)
  have h2x_le : ⌊2 * x⌋₊ ≤ 2 * n + 1 := by
    refine Nat.lt_succ_iff.mp (Nat.floor_lt (by linarith) |>.mpr ?_)
    have := Nat.lt_floor_add_one x; push_cast; linarith
  have hpi_diff : (Nat.primeCounting ⌊2 * x⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤
      ((primeTree6400.pi 7 0 (2 * b + 1) - primeTree6400.pi 7 0 a' : ℕ) : ℝ) := by
    rw [ha'_eq, hb_eq]
    have hle2 : Nat.primeCounting n ≤ Nat.primeCounting ⌊2 * x⌋₊ :=
      Nat.monotone_primeCounting (Nat.floor_mono (by linarith))
    have h1 := Nat.monotone_primeCounting (h2x_le.trans (by omega : 2 * n + 1 ≤ 2 * b + 1))
    have h2 := Nat.monotone_primeCounting ha'n
    have hnat : Nat.primeCounting ⌊2 * x⌋₊ - Nat.primeCounting n ≤
        Nat.primeCounting (2 * b + 1) - Nat.primeCounting a' := by omega
    have hsub2 : (Nat.primeCounting ⌊2 * x⌋₊ : ℝ) - (Nat.primeCounting n : ℝ) =
        ((Nat.primeCounting ⌊2 * x⌋₊ - Nat.primeCounting n : ℕ) : ℝ) := (Nat.cast_sub hle2).symm
    rw [hsub2]
    exact_mod_cast hnat
  have hlog2 : Real.log 2 < (6936 / 10000 : ℝ) := Real.log_two_lt_d9.trans (by norm_num)
  have hlog_a : Real.log (a' : ℝ) ≤ (k : ℝ) * (867 / 10000 : ℝ) := by
    have ha2k : (a' : ℝ) ^ 8 ≤ (2 : ℝ) ^ k := by exact_mod_cast hpow
    have hlog := Real.log_le_log (by positivity) ha2k
    rw [Real.log_pow, Real.log_pow] at hlog; norm_num at hlog
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have hlog_a_pos : 0 < Real.log (a' : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < a'))
  have hdiv_mono : (a' : ℝ) / Real.log (a' : ℝ) ≤ x / Real.log x :=
    div_log_mono (exp_one_le_three.trans (by exact_mod_cast ha'3))
      (le_trans (by exact_mod_cast ha'n) (Nat.floor_le (by linarith)))
  have hineqR : 5 * ((primeTree6400.pi 7 0 (2 * b + 1) - primeTree6400.pi 7 0 a' : ℕ) : ℝ) *
      (k : ℝ) * 867 < 7 * (a' : ℝ) * 10000 := by exact_mod_cast hineq
  have hmul : ((primeTree6400.pi 7 0 (2 * b + 1) - primeTree6400.pi 7 0 a' : ℕ) : ℝ) *
      Real.log (a' : ℝ) ≤
      ((primeTree6400.pi 7 0 (2 * b + 1) - primeTree6400.pi 7 0 a' : ℕ) : ℝ) *
        ((k : ℝ) * (867 / 10000)) := mul_le_mul_of_nonneg_left hlog_a (Nat.cast_nonneg _)
  have hlt_a : ((primeTree6400.pi 7 0 (2 * b + 1) - primeTree6400.pi 7 0 a' : ℕ) : ℝ) <
      7 * (a' : ℝ) / (5 * Real.log (a' : ℝ)) :=
    (lt_div_iff₀ (by positivity)).mpr (by linarith)
  calc (Nat.primeCounting ⌊2 * x⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ)
      ≤ ((primeTree6400.pi 7 0 (2 * b + 1) - primeTree6400.pi 7 0 a' : ℕ) : ℝ) := hpi_diff
    _ < 7 * (a' : ℝ) / (5 * Real.log (a' : ℝ)) := hlt_a
    _ = (7 / 5) * ((a' : ℝ) / Real.log (a' : ℝ)) := by ring
    _ ≤ (7 / 5) * (x / Real.log x) := by gcongr
    _ = 7 * x / (5 * Real.log x) := by ring

/-! ### Chebyshev's 30-identity and explicit bounds on `ψ(x)` -/

private noncomputable def chebyshevT (x : ℝ) : ℝ :=
  Real.log (Nat.factorial ⌊x⌋₊ : ℝ)

private noncomputable def chebyshevU (x : ℝ) : ℝ :=
  chebyshevT x + chebyshevT (x / 30) - chebyshevT (x / 2) - chebyshevT (x / 3) -
    chebyshevT (x / 5)

private def chebyshev30Weight (m : ℕ) : ℤ :=
  1 + (if 30 ∣ m then 1 else 0) - (if 2 ∣ m then 1 else 0) - (if 3 ∣ m then 1 else 0) -
    (if 5 ∣ m then 1 else 0)

private def chebyshev30Partial (k : ℕ) : ℤ :=
  ∑ m ∈ Icc 1 k, chebyshev30Weight m

private theorem natFloor_div_natCast {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    ⌊x / (m : ℝ)⌋₊ = ⌊x⌋₊ / m := by
  rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
  · simp
  · rw [Nat.floor_eq_iff (div_nonneg hx (Nat.cast_nonneg m))]
    have hle : ((⌊x⌋₊ / m : ℕ) : ℝ) * m ≤ x := by
      have : m * (⌊x⌋₊ / m) ≤ ⌊x⌋₊ := Nat.mul_div_le ⌊x⌋₊ m
      calc ((⌊x⌋₊ / m : ℕ) : ℝ) * m = ((m * (⌊x⌋₊ / m) : ℕ) : ℝ) := by push_cast; ring
        _ ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast this
        _ ≤ x := Nat.floor_le hx
    have hlt : x < ((⌊x⌋₊ / m + 1 : ℕ) : ℝ) * m := by
      have hdiv : ⌊x⌋₊ < m * (⌊x⌋₊ / m + 1) := Nat.lt_mul_div_succ ⌊x⌋₊ hm
      have : (⌊x⌋₊ : ℝ) + 1 ≤ ((m * (⌊x⌋₊ / m + 1) : ℕ) : ℝ) := by exact_mod_cast hdiv
      calc x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
        _ ≤ ((⌊x⌋₊ / m + 1 : ℕ) : ℝ) * m := by push_cast at this ⊢; linarith
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    exact ⟨(le_div_iff₀ hm0).mpr hle, (div_lt_iff₀ hm0).mpr (by push_cast at hlt ⊢; linarith)⟩

private theorem chebyshevT_eq_sum_psi {x : ℝ} (hx : 0 ≤ x) {M : ℕ} (hM : ⌊x⌋₊ ≤ M) :
    chebyshevT x = ∑ m ∈ Icc 1 M, Chebyshev.psi (x / m) := by
  set N := ⌊x⌋₊
  have hsplit : ∑ m ∈ Icc 1 M, Chebyshev.psi (x / m) =
      ∑ m ∈ Icc 1 N, Chebyshev.psi (x / m) := by
    refine (Finset.sum_subset (Icc_subset_Icc_right hM) fun m hm hmN => ?_).symm
    simp only [mem_Icc, not_and, not_le] at hm hmN
    have hx_lt : x < m := (Nat.floor_lt hx).mp (hmN hm.1)
    have hxm : x / (m : ℝ) < 2 := by
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hm.1
      rw [div_lt_iff₀ hm0]; linarith
    exact Chebyshev.psi_eq_zero_of_lt_two hxm
  rw [hsplit]
  have hinner : ∀ m ∈ Icc 1 N, Chebyshev.psi (x / m) =
      ∑ n ∈ Icc 1 N, if m * n ≤ N then ArithmeticFunction.vonMangoldt n else 0 := by
    intro m hm
    have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
    have hfl : ⌊x / (m : ℝ)⌋₊ = N / m := natFloor_div_natCast hx m
    rw [Chebyshev.psi, hfl, ← Icc_add_one_left_eq_Ioc 0 (N / m), zero_add]
    have hfilt : Icc 1 (N / m) = (Icc 1 N).filter (m * · ≤ N) := Finset.ext fun n => by
      simp only [mem_Icc, mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, h2.trans (Nat.div_le_self N m)⟩,
        by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hm1).mp h2⟩,
        fun ⟨⟨h1, _⟩, hmul⟩ => ⟨h1, (Nat.le_div_iff_mul_le hm1).mpr (by linarith)⟩⟩
    rw [hfilt, Finset.sum_filter]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  have houter : ∀ n ∈ Icc 1 N,
      (∑ m ∈ Icc 1 N, if m * n ≤ N then ArithmeticFunction.vonMangoldt n else 0) =
        ArithmeticFunction.vonMangoldt n * ((N / n : ℕ) : ℝ) := by
    intro n hn
    have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 2
    have hfilt : (Icc 1 N).filter (· * n ≤ N) = Icc 1 (N / n) := Finset.ext fun m => by
      simp only [mem_filter, mem_Icc]
      refine ⟨fun ⟨⟨hm1, _⟩, hmul⟩ => ⟨hm1, (Nat.le_div_iff_mul_le hn1).mpr hmul⟩,
        fun ⟨hm1, hmdiv⟩ => ⟨⟨hm1, hmdiv.trans (Nat.div_le_self N n)⟩,
          (Nat.le_div_iff_mul_le hn1).mp hmdiv⟩⟩
    have hcard : ((Icc 1 (N / n)).card) = N / n := by simp
    rw [hfilt, hcard]
  rw [Finset.sum_congr rfl houter, chebyshevT]
  exact (Cslib.ForMathlib.NumberTheory.Mertens.sum_vonMangoldt_mul_div_eq_log_factorial N).symm

private theorem chebyshevT_div_eq_sum_psi {x : ℝ} (hx : 0 ≤ x) {k M : ℕ} (hk : 1 ≤ k)
    (hM : ⌊x⌋₊ ≤ M) :
    chebyshevT (x / k) = ∑ m ∈ Icc 1 M, if k ∣ m then Chebyshev.psi (x / m) else 0 := by
  have hxk : 0 ≤ x / (k : ℝ) := div_nonneg hx (Nat.cast_nonneg k)
  have hfl_le : ⌊x / (k : ℝ)⌋₊ ≤ M := by
    rw [natFloor_div_natCast hx k]
    exact (Nat.div_le_self ⌊x⌋₊ k).trans hM
  rw [chebyshevT_eq_sum_psi hxk hfl_le]
  have hdiv_arg : ∀ r ∈ Icc 1 M,
      Chebyshev.psi (x / (k : ℝ) / (r : ℝ)) = Chebyshev.psi (x / ((k * r : ℕ) : ℝ)) := by
    intro r _
    rw [div_div, Nat.cast_mul]
  rw [Finset.sum_congr rfl hdiv_arg]
  have hbij : ∑ r ∈ Icc 1 M, Chebyshev.psi (x / ((k * r : ℕ) : ℝ)) =
      ∑ m ∈ (Icc 1 (k * M)).filter (k ∣ ·), Chebyshev.psi (x / m) := by
    refine Finset.sum_bij (fun r _ => k * r) ?_ ?_ ?_ ?_
    · intro r hr
      have hr' := mem_Icc.mp hr
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hk hr'.1,
        Nat.mul_le_mul_left k hr'.2⟩, dvd_mul_right k r⟩
    · intro r₁ _ r₂ _ heq
      exact Nat.eq_of_mul_eq_mul_left hk heq
    · intro m hm
      obtain ⟨hm_Icc, r, rfl⟩ := mem_filter.mp hm
      have hm' := mem_Icc.mp hm_Icc
      have hr1 : 1 ≤ r := by
        rcases eq_or_lt_of_le (Nat.zero_le r) with h0 | hr_pos
        · simp [← h0] at hm'
        · exact hr_pos
      have hrM : r ≤ M := Nat.le_of_mul_le_mul_left hm'.2 hk
      exact ⟨r, mem_Icc.mpr ⟨hr1, hrM⟩, rfl⟩
    · intro r _
      rfl
  rw [hbij, ← Finset.sum_filter]
  refine (Finset.sum_subset (Finset.filter_subset_filter _
      (Icc_subset_Icc_right (Nat.le_mul_of_pos_left M hk))) fun m hm hm_not => ?_).symm
  simp only [mem_filter, mem_Icc, not_and] at hm hm_not
  have hm_gt : M < m := by
    by_contra hle
    exact hm_not ⟨hm.1.1, not_lt.mp hle⟩ hm.2
  have hx_lt : x < m := (Nat.floor_lt hx).mp (lt_of_le_of_lt hM hm_gt)
  have hxm : x / (m : ℝ) < 2 := by
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm.1.1
    rw [div_lt_iff₀ hm0]
    linarith
  exact Chebyshev.psi_eq_zero_of_lt_two hxm

private theorem sum_by_parts_Icc (w : ℕ → ℝ) (f : ℕ → ℝ) (M : ℕ) :
    ∑ m ∈ Icc 1 M, w m * f m =
      ∑ m ∈ Ico 1 M, (∑ j ∈ Icc 1 m, w j) * (f m - f (m + 1)) +
        (∑ j ∈ Icc 1 M, w j) * f M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rcases eq_or_lt_of_le (Nat.zero_le M) with rfl | hM_pos
    · simp
    · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ M + 1), ih,
        Finset.sum_Ico_succ_top (by omega : 1 ≤ M)]
      have hdiff : w (M + 1) = ∑ j ∈ Icc 1 (M + 1), w j - ∑ j ∈ Icc 1 M, w j := by
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ M + 1)]
        ring
      rw [hdiff]
      ring

private theorem chebyshev30Weight_add_30 (m : ℕ) :
    chebyshev30Weight (m + 30) = chebyshev30Weight m := by
  have h30 : 30 ∣ m + 30 ↔ 30 ∣ m := Nat.dvd_add_self_right
  have h2 : 2 ∣ m + 30 ↔ 2 ∣ m := by omega
  have h3 : 3 ∣ m + 30 ↔ 3 ∣ m := by omega
  have h5 : 5 ∣ m + 30 ↔ 5 ∣ m := by omega
  simp only [chebyshev30Weight, h30, h2, h3, h5]

private theorem chebyshev30Partial_sum_30 : chebyshev30Partial 30 = 0 := by decide

private theorem chebyshev30Partial_bounds_small :
    (List.range 30).all (fun k =>
      0 ≤ chebyshev30Partial k && chebyshev30Partial k ≤ 1) = true := by
  decide

private theorem chebyshev30Partial_add_30 (k : ℕ) :
    chebyshev30Partial (k + 30) = chebyshev30Partial k := by
  induction k with
  | zero => simpa [chebyshev30Partial] using chebyshev30Partial_sum_30
  | succ k ih =>
    simp only [chebyshev30Partial] at ih ⊢
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1 + 30),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1),
      show k + 1 + 30 = k + 30 + 1 by omega, chebyshev30Weight_add_30, ih]

private theorem chebyshev30Partial_mod_30 (k : ℕ) :
    chebyshev30Partial k = chebyshev30Partial (k % 30) := by
  have hdiv : k = k % 30 + 30 * (k / 30) := by omega
  conv_lhs => rw [hdiv]
  induction (k / 30) with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, chebyshev30Partial_add_30, ih]

private theorem chebyshev30Partial_bounds (k : ℕ) :
    0 ≤ chebyshev30Partial k ∧ chebyshev30Partial k ≤ 1 := by
  rw [chebyshev30Partial_mod_30 k]
  have hmem : k % 30 ∈ List.range 30 := List.mem_range.mpr (Nat.mod_lt k (by norm_num))
  have hall := List.all_eq_true.mp chebyshev30Partial_bounds_small (k % 30) hmem
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using hall

private theorem chebyshev30Partial_of_one_to_five {k : ℕ} (hk1 : 1 ≤ k) (hk5 : k ≤ 5) :
    chebyshev30Partial k = 1 := by
  interval_cases k <;> decide

private theorem chebyshevU_eq_sum_by_parts {x : ℝ} (hx : 0 ≤ x) {M : ℕ} (hM : ⌊x⌋₊ ≤ M) :
    chebyshevU x =
      ∑ m ∈ Ico 1 M, (chebyshev30Partial m : ℝ) *
        (Chebyshev.psi (x / m) - Chebyshev.psi (x / ((m : ℝ) + 1))) +
        (chebyshev30Partial M : ℝ) * Chebyshev.psi (x / M) := by
  have ht1 := chebyshevT_eq_sum_psi hx hM
  have ht30 := chebyshevT_div_eq_sum_psi hx (k := 30) (by norm_num) hM
  have ht2 := chebyshevT_div_eq_sum_psi hx (k := 2) (by norm_num) hM
  have ht3 := chebyshevT_div_eq_sum_psi hx (k := 3) (by norm_num) hM
  have ht5 := chebyshevT_div_eq_sum_psi hx (k := 5) (by norm_num) hM
  norm_num at ht30 ht2 ht3 ht5
  have hU : chebyshevU x =
      ∑ m ∈ Icc 1 M, (chebyshev30Weight m : ℝ) * Chebyshev.psi (x / m) := by
    rw [chebyshevU, ht1, ht30, ht2, ht3, ht5]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [chebyshev30Weight]
    push_cast
    split_ifs <;> ring
  rw [hU, sum_by_parts_Icc (fun m => (chebyshev30Weight m : ℝ)) (fun m => Chebyshev.psi (x / m)) M]
  simp only [chebyshev30Partial, Int.cast_sum, Nat.cast_add, Nat.cast_one]

private theorem psi_div_step_nonneg {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ Chebyshev.psi (x / m) - Chebyshev.psi (x / ((m : ℝ) + 1)) := by
  refine sub_nonneg.mpr (Chebyshev.psi_mono ?_)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  exact div_le_div_of_nonneg_left hx hm0 (by linarith)

private theorem chebyshevPsi_sub_div_six_le_chebyshevU {x : ℝ} (hx : 0 ≤ x) :
    Chebyshev.psi x - Chebyshev.psi (x / 6) ≤ chebyshevU x := by
  set M := max ⌊x⌋₊ 6
  rw [chebyshevU_eq_sum_by_parts hx (M := M) (le_max_left _ _)]
  have h6M : 6 ≤ M := le_max_right _ _
  have hsplit : ∑ m ∈ Ico 1 M, (chebyshev30Partial m : ℝ) *
        (Chebyshev.psi (x / m) - Chebyshev.psi (x / ((m : ℝ) + 1))) =
      ∑ m ∈ Ico (1 : ℕ) 6, (chebyshev30Partial m : ℝ) *
        (Chebyshev.psi (x / m) - Chebyshev.psi (x / ((m : ℝ) + 1))) +
      ∑ m ∈ Ico 6 M, (chebyshev30Partial m : ℝ) *
        (Chebyshev.psi (x / m) - Chebyshev.psi (x / ((m : ℝ) + 1))) :=
    (Finset.sum_Ico_consecutive _ (by norm_num) h6M).symm
  have hhead : ∑ m ∈ Ico (1 : ℕ) 6, (chebyshev30Partial m : ℝ) *
        (Chebyshev.psi (x / m) - Chebyshev.psi (x / ((m : ℝ) + 1))) =
      Chebyshev.psi x - Chebyshev.psi (x / 6) := by
    have hcongr : ∑ m ∈ Ico (1 : ℕ) 6, (chebyshev30Partial m : ℝ) *
          (Chebyshev.psi (x / m) - Chebyshev.psi (x / ((m : ℝ) + 1))) =
        ∑ m ∈ Ico (1 : ℕ) 6,
          (-Chebyshev.psi (x / ((m + 1 : ℕ) : ℝ)) - (-Chebyshev.psi (x / m))) :=
      Finset.sum_congr rfl fun m hm => by
        have hm' := mem_Ico.mp hm
        rw [chebyshev30Partial_of_one_to_five hm'.1 (by omega), Int.cast_one, one_mul,
          Nat.cast_add, Nat.cast_one]
        ring
    rw [hcongr, Finset.sum_Ico_sub (fun m : ℕ => -Chebyshev.psi (x / m)) (by norm_num : 1 ≤ 6)]
    simp only [Nat.cast_one, div_one, Nat.cast_ofNat]
    ring
  have htail : 0 ≤ ∑ m ∈ Ico 6 M, (chebyshev30Partial m : ℝ) *
      (Chebyshev.psi (x / m) - Chebyshev.psi (x / ((m : ℝ) + 1))) :=
    Finset.sum_nonneg fun m hm =>
      mul_nonneg (by exact_mod_cast (chebyshev30Partial_bounds m).1)
        (psi_div_step_nonneg hx (by have := (mem_Ico.mp hm).1; omega))
  have hlast : 0 ≤ (chebyshev30Partial M : ℝ) * Chebyshev.psi (x / M) :=
    mul_nonneg (by exact_mod_cast (chebyshev30Partial_bounds M).1) (Chebyshev.psi_nonneg _)
  linarith

private theorem chebyshevU_le_chebyshevPsi {x : ℝ} (hx : 0 ≤ x) :
    chebyshevU x ≤ Chebyshev.psi x := by
  set M := max ⌊x⌋₊ 1
  rw [chebyshevU_eq_sum_by_parts hx (M := M) (le_max_left _ _)]
  have hM1 : 1 ≤ M := le_max_right _ _
  have hsum : ∑ m ∈ Ico 1 M, (chebyshev30Partial m : ℝ) *
        (Chebyshev.psi (x / m) - Chebyshev.psi (x / ((m : ℝ) + 1))) ≤
      ∑ m ∈ Ico 1 M, (Chebyshev.psi (x / m) - Chebyshev.psi (x / ((m : ℝ) + 1))) :=
    Finset.sum_le_sum fun m hm =>
      mul_le_of_le_one_left (psi_div_step_nonneg hx (mem_Ico.mp hm).1)
        (by exact_mod_cast (chebyshev30Partial_bounds m).2)
  have htel : ∑ m ∈ Ico 1 M, (Chebyshev.psi (x / m) - Chebyshev.psi (x / ((m : ℝ) + 1))) =
      Chebyshev.psi x - Chebyshev.psi (x / M) := by
    have hcongr : ∑ m ∈ Ico 1 M, (Chebyshev.psi (x / m) - Chebyshev.psi (x / ((m : ℝ) + 1))) =
        ∑ m ∈ Ico 1 M, (-Chebyshev.psi (x / ((m + 1 : ℕ) : ℝ)) - (-Chebyshev.psi (x / m))) :=
      Finset.sum_congr rfl fun _ _ => by push_cast; ring
    rw [hcongr, Finset.sum_Ico_sub (fun m : ℕ => -Chebyshev.psi (x / m)) hM1]
    simp only [Nat.cast_one, div_one]
    ring
  have hlast : (chebyshev30Partial M : ℝ) * Chebyshev.psi (x / M) ≤ Chebyshev.psi (x / M) :=
    mul_le_of_le_one_left (Chebyshev.psi_nonneg _)
      (by exact_mod_cast (chebyshev30Partial_bounds M).2)
  linarith

private theorem chebyshevT_ge {y : ℝ} (hy : 0 ≤ y) :
    y * Real.log y - y - Real.log (max y 1) / 2 ≤ chebyshevT y := by
  by_cases hy1 : y < 1
  · have hfl : ⌊y⌋₊ = 0 := Nat.floor_eq_zero.mpr hy1
    have hT0 : chebyshevT y = 0 := by simp [chebyshevT, hfl]
    have hmax : max y 1 = 1 := max_eq_right hy1.le
    rw [hT0, hmax, Real.log_one, zero_div, sub_zero]
    have hly : Real.log y ≤ 0 := Real.log_nonpos hy hy1.le
    nlinarith
  · have hy_ge1 : 1 ≤ y := not_lt.mp hy1
    have hmax : max y 1 = y := max_eq_left hy_ge1
    set N := ⌊y⌋₊
    have hN1 : 1 ≤ N := Nat.one_le_floor_iff y |>.mpr hy_ge1
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
    have hst := Stirling.le_log_factorial_stirling (by omega : N ≠ 0)
    have hN_le : (N : ℝ) ≤ y := Nat.floor_le hy
    have hy_lt : y < (N : ℝ) + 1 := Nat.lt_floor_add_one y
    have hlog_div : (N : ℝ) * (Real.log y - Real.log N) ≤ y - N := by
      have h := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < y) hN0)
      rw [Real.log_div (by linarith) hN0.ne'] at h
      have hmul := mul_le_mul_of_nonneg_left h hN0.le
      rwa [mul_sub_one, mul_div_cancel₀ _ hN0.ne'] at hmul
    have hdiff_yN : y * Real.log y - y - (N * Real.log N - N) ≤ Real.log y := by
      have h1 : y * Real.log y - y - (N * Real.log N - N) =
          (y - N) * Real.log y + N * (Real.log y - Real.log N) - (y - N) := by ring
      have h2 : (y - N) * Real.log y ≤ 1 * Real.log y :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg hy_ge1)
      linarith
    have hy_le_2N : y ≤ 2 * (N : ℝ) := by linarith [show (1 : ℝ) ≤ N by exact_mod_cast hN1]
    have hlog_2N : Real.log y ≤ Real.log 2 + Real.log N := by
      rw [← Real.log_mul two_ne_zero hN0.ne']
      exact Real.log_le_log (by linarith) hy_le_2N
    have hlog_2pi : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
      Real.log_mul two_ne_zero Real.pi_pos.ne'
    have hlog_pi : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.two_le_pi])
    rw [hmax, chebyshevT]
    dsimp only [N] at hst ⊢
    linarith

private theorem chebyshevT_le {y : ℝ} (hy : 0 ≤ y) :
    chebyshevT y ≤ y * Real.log y - y + Real.log (max y 1) / 2 + 1 := by
  by_cases hy1 : y < 1
  · have hfl : ⌊y⌋₊ = 0 := Nat.floor_eq_zero.mpr hy1
    have hT0 : chebyshevT y = 0 := by simp [chebyshevT, hfl]
    have hmax : max y 1 = 1 := max_eq_right hy1.le
    rw [hT0, hmax, Real.log_one, zero_div, add_zero]
    rcases eq_or_lt_of_le hy with rfl | hy0
    · norm_num
    · have h := Real.log_le_sub_one_of_pos (one_div_pos.mpr hy0)
      rw [one_div, Real.log_inv] at h
      have hmul := mul_le_mul_of_nonneg_left h hy0.le
      rw [mul_sub_one, mul_inv_cancel₀ hy0.ne'] at hmul
      linarith
  · have hy_ge1 : 1 ≤ y := not_lt.mp hy1
    have hmax : max y 1 = y := max_eq_left hy_ge1
    set N := ⌊y⌋₊
    have hN1 : 1 ≤ N := Nat.one_le_floor_iff y |>.mpr hy_ge1
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
    have hy0 : 0 < y := by linarith
    have hst := Cslib.ForMathlib.Stirling.log_factorial_le_stirling hN1
    have hN_le : (N : ℝ) ≤ y := Nat.floor_le hy
    have hlog_div : y - N ≤ y * (Real.log y - Real.log N) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hN0 hy0)
      rw [Real.log_div hN0.ne' hy0.ne'] at h
      have hmul := mul_le_mul_of_nonneg_left h hy0.le
      rw [mul_sub_one, mul_div_cancel₀ _ hy0.ne'] at hmul
      linarith
    have hdiff_Ny : (N : ℝ) * Real.log N - N ≤ y * Real.log y - y := by
      have h1 : y * Real.log y - y - (N * Real.log N - N) =
          (y * (Real.log y - Real.log N) - (y - N)) + (y - N) * Real.log N := by ring
      have h2 : 0 ≤ (y - N) * Real.log N :=
        mul_nonneg (by linarith) (Real.log_nonneg (by exact_mod_cast hN1))
      linarith
    have hlog_Ny : Real.log N ≤ Real.log y := Real.log_le_log hN0 hN_le
    rw [hmax, chebyshevT]
    dsimp only [N] at hst ⊢
    linarith

private theorem chebyshevU_main_algebra {x : ℝ} (hx : 0 < x) :
    (x * Real.log x - x) + (x / 30 * Real.log (x / 30) - x / 30) -
        (x / 2 * Real.log (x / 2) - x / 2) - (x / 3 * Real.log (x / 3) - x / 3) -
        (x / 5 * Real.log (x / 5) - x / 5) =
      (7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5) * x := by
  have hx0 : x ≠ 0 := hx.ne'
  rw [Real.log_div hx0 (by norm_num), Real.log_div hx0 (by norm_num),
    Real.log_div hx0 (by norm_num), Real.log_div hx0 (by norm_num),
    show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num)]
  ring

private theorem log_max_div_le {x d : ℝ} (hx : 1 ≤ x) (hd : 1 ≤ d) :
    Real.log (max (x / d) 1) ≤ Real.log x := by
  refine Real.log_le_log (by positivity) (max_le ?_ hx)
  exact div_le_self (by linarith) hd

private theorem chebyshevU_ge {x : ℝ} (hx : 1 ≤ x) :
    (7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5) * x -
        5 / 2 * Real.log x - 3 ≤ chebyshevU x := by
  have hl1 : Real.log (max x 1) ≤ Real.log x := by rw [max_eq_left hx]
  rw [chebyshevU]
  linarith [chebyshevT_ge (by linarith : 0 ≤ x), chebyshevT_ge (by linarith : 0 ≤ x / 30),
    chebyshevT_le (by linarith : 0 ≤ x / 2), chebyshevT_le (by linarith : 0 ≤ x / 3),
    chebyshevT_le (by linarith : 0 ≤ x / 5), log_max_div_le hx (by norm_num : (1 : ℝ) ≤ 30),
    log_max_div_le hx (by norm_num : (1 : ℝ) ≤ 2), log_max_div_le hx (by norm_num : (1 : ℝ) ≤ 3),
    log_max_div_le hx (by norm_num : (1 : ℝ) ≤ 5), chebyshevU_main_algebra (by linarith : 0 < x)]

private theorem chebyshevU_le {x : ℝ} (hx : 1 ≤ x) :
    chebyshevU x ≤
      (7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5) * x +
        5 / 2 * Real.log x + 2 := by
  have hl1 : Real.log (max x 1) ≤ Real.log x := by rw [max_eq_left hx]
  rw [chebyshevU]
  linarith [chebyshevT_le (by linarith : 0 ≤ x), chebyshevT_le (by linarith : 0 ≤ x / 30),
    chebyshevT_ge (by linarith : 0 ≤ x / 2), chebyshevT_ge (by linarith : 0 ≤ x / 3),
    chebyshevT_ge (by linarith : 0 ≤ x / 5), log_max_div_le hx (by norm_num : (1 : ℝ) ≤ 30),
    log_max_div_le hx (by norm_num : (1 : ℝ) ≤ 2), log_max_div_le hx (by norm_num : (1 : ℝ) ≤ 3),
    log_max_div_le hx (by norm_num : (1 : ℝ) ≤ 5), chebyshevU_main_algebra (by linarith : 0 < x)]

/-- Chebyshev's 30-identity lower bound on `Chebyshev.psi x` for `1 ≤ x`
(cf. [RosserSchoenfeld1962], Section 5, eq. (5.3), p. 77). -/
theorem chebyshevPsi_ge_chebyshev30 {x : ℝ} (hx : 1 ≤ x) :
    (7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5) * x -
        5 / 2 * Real.log x - 3 ≤ Chebyshev.psi x :=
  (chebyshevU_ge hx).trans (chebyshevU_le_chebyshevPsi (by linarith))

private theorem psi_telescope_six_pow (x : ℝ) (K : ℕ) (hx : 0 ≤ x)
    (hsmall : x / (6 : ℝ) ^ (K + 1) < 2) :
    Chebyshev.psi x ≤ ∑ k ∈ range (K + 1), chebyshevU (x / (6 : ℝ) ^ k) := by
  have htel : ∀ M : ℕ, Chebyshev.psi x - Chebyshev.psi (x / (6 : ℝ) ^ (M + 1)) =
      ∑ k ∈ range (M + 1),
        (Chebyshev.psi (x / (6 : ℝ) ^ k) - Chebyshev.psi (x / (6 : ℝ) ^ (k + 1))) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ, ← ih]; ring
  have hzero : Chebyshev.psi (x / (6 : ℝ) ^ (K + 1)) = 0 := Chebyshev.psi_eq_zero_of_lt_two hsmall
  have hsum := htel K
  rw [hzero, sub_zero] at hsum
  rw [hsum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hstep := chebyshevPsi_sub_div_six_le_chebyshevU (x := x / (6 : ℝ) ^ k) (by positivity)
  simpa only [div_div, ← pow_succ] using hstep

private theorem sum_range_log_div_six_pow {x : ℝ} (hx : 1 ≤ x) :
    let K := ⌊Real.log x / Real.log 6⌋₊
    ∑ k ∈ range (K + 1), Real.log (x / (6 : ℝ) ^ k) ≤
      Real.log x ^ 2 / (2 * Real.log 6) + Real.log x / 2 + Real.log 6 / 8 := by
  intro K
  have hlog6_pos : 0 < Real.log 6 := Real.log_pos (by norm_num)
  have hsum_k : (∑ k ∈ range (K + 1), (k : ℝ)) = (K : ℝ) * ((K : ℝ) + 1) / 2 := by
    have hnat : ((∑ k ∈ range (K + 1), k : ℕ) : ℝ) * 2 = ((K + 1) * K : ℕ) := by
      exact_mod_cast Finset.sum_range_id_mul_two (K + 1)
    push_cast at hnat
    linarith
  have hrew : ∑ k ∈ range (K + 1), Real.log (x / (6 : ℝ) ^ k) =
      ((K : ℝ) + 1) * Real.log x - Real.log 6 * ((K : ℝ) * ((K : ℝ) + 1) / 2) := by
    rw [Finset.sum_congr rfl fun k _ => by
      rw [Real.log_div (by linarith) (by positivity), Real.log_pow]]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.sum_mul, hsum_k]
    push_cast
    ring
  set u := Real.log x / Real.log 6
  have hu_nn : 0 ≤ u := div_nonneg (Real.log_nonneg hx) hlog6_pos.le
  have hKu : (K : ℝ) ≤ u := Nat.floor_le hu_nn
  have huK : u < (K : ℝ) + 1 := Nat.lt_floor_add_one u
  have hsq_id : ((K : ℝ) + 1) * (2 * u - (K : ℝ)) ≤ (u + 1 / 2) ^ 2 := by
    have hdiff : (u + 1 / 2) ^ 2 - ((K : ℝ) + 1) * (2 * u - (K : ℝ)) =
        (u - (K : ℝ) - 1 / 2) ^ 2 := by ring
    nlinarith [sq_nonneg (u - (K : ℝ) - 1 / 2)]
  have hmain : ((K : ℝ) + 1) * Real.log x - Real.log 6 * ((K : ℝ) * ((K : ℝ) + 1) / 2) =
      Real.log 6 / 2 * (((K : ℝ) + 1) * (2 * u - (K : ℝ))) := by
    simp only [u]; field_simp [hlog6_pos.ne']
  rw [hrew, hmain]
  calc Real.log 6 / 2 * (((K : ℝ) + 1) * (2 * u - (K : ℝ)))
      ≤ Real.log 6 / 2 * (u + 1 / 2) ^ 2 := mul_le_mul_of_nonneg_left hsq_id (by positivity)
    _ = Real.log x ^ 2 / (2 * Real.log 6) + Real.log x / 2 + Real.log 6 / 8 := by
        simp only [u]; field_simp [hlog6_pos.ne']; ring

private theorem chebyshevU_sum_le_rhs {x : ℝ} (hx : 1 ≤ x)
    (hK : (⌊Real.log x / Real.log 6⌋₊ : ℝ) ≤ Real.log x / Real.log 6)
    (hge1 : ∀ k ∈ range (⌊Real.log x / Real.log 6⌋₊ + 1), 1 ≤ x / (6 : ℝ) ^ k) :
    ∑ k ∈ range (⌊Real.log x / Real.log 6⌋₊ + 1), chebyshevU (x / (6 : ℝ) ^ k) ≤
      6 / 5 * (7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5) * x +
        3 / 4 * Real.log x ^ 2 + 5 / 2 * Real.log x + 3 := by
  set A := 7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5
  have hA0 : 0 ≤ A := by dsimp only [A]; linarith [chebyshevA_bounds.1]
  have hlog6_lo : (1791 / 1000 : ℝ) < Real.log 6 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul two_ne_zero (by norm_num)]
    linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]
  have hlog6_hi : Real.log 6 < (1793 / 1000 : ℝ) := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul two_ne_zero (by norm_num)]
    linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]
  have hlog6_pos : 0 < Real.log 6 := by linarith
  set K := ⌊Real.log x / Real.log 6⌋₊
  have hsum_A : ∑ k ∈ range (K + 1), A * (x / (6 : ℝ) ^ k) ≤ 6 / 5 * A * x := by
    have hrew : ∑ k ∈ range (K + 1), A * (x / (6 : ℝ) ^ k) =
        A * x * ∑ k ∈ range (K + 1), (1 / 6 : ℝ) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [one_div, inv_pow, div_eq_mul_inv]; ring
    rw [hrew]
    have hgeom : ∑ k ∈ range (K + 1), (1 / 6 : ℝ) ^ k ≤ 6 / 5 := by
      rw [geom_sum_eq (by norm_num)]
      have hnn : 0 ≤ (1 / 6 : ℝ) ^ (K + 1) := by positivity
      norm_num
      linarith
    exact (mul_le_mul_of_nonneg_left hgeom (mul_nonneg hA0 (by linarith))).trans_eq (by ring)
  have hsum_log : ∑ k ∈ range (K + 1), 5 / 2 * Real.log (x / (6 : ℝ) ^ k) ≤
      5 / 2 * (Real.log x ^ 2 / (2 * Real.log 6) + Real.log x / 2 + Real.log 6 / 8) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_range_log_div_six_pow hx) (by norm_num)
  have hsum_two : ∑ _k ∈ range (K + 1), (2 : ℝ) ≤ 2 * (Real.log x / Real.log 6 + 1) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; linarith
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hinv_le : (1 : ℝ) / Real.log 6 ≤ 1000 / 1791 := by
    rw [one_div]; exact (inv_anti₀ (by norm_num) hlog6_lo.le).trans (by norm_num)
  have hc2 : (5 / 4 : ℝ) * (1 / Real.log 6) ≤ 3 / 4 := by nlinarith
  have hc1 : (5 / 4 : ℝ) + 2 * (1 / Real.log 6) ≤ 5 / 2 := by nlinarith
  have hc0 : (5 / 16 : ℝ) * Real.log 6 + 2 ≤ 3 := by linarith
  have hquad : 5 / 2 * (Real.log x ^ 2 / (2 * Real.log 6) + Real.log x / 2 + Real.log 6 / 8) +
        2 * (Real.log x / Real.log 6 + 1) =
      (5 / 4 * (1 / Real.log 6)) * Real.log x ^ 2 +
        (5 / 4 + 2 * (1 / Real.log 6)) * Real.log x + (5 / 16 * Real.log 6 + 2) := by
    field_simp [hlog6_pos.ne']; ring
  calc ∑ k ∈ range (K + 1), chebyshevU (x / (6 : ℝ) ^ k)
      ≤ ∑ k ∈ range (K + 1),
          (A * (x / (6 : ℝ) ^ k) + 5 / 2 * Real.log (x / (6 : ℝ) ^ k) + 2) :=
        Finset.sum_le_sum fun k hk => chebyshevU_le (hge1 k hk)
    _ = ∑ k ∈ range (K + 1), A * (x / (6 : ℝ) ^ k) +
          ∑ k ∈ range (K + 1), 5 / 2 * Real.log (x / (6 : ℝ) ^ k) +
          ∑ _k ∈ range (K + 1), (2 : ℝ) := by simp only [Finset.sum_add_distrib]
    _ ≤ 6 / 5 * A * x +
          5 / 2 * (Real.log x ^ 2 / (2 * Real.log 6) + Real.log x / 2 + Real.log 6 / 8) +
          2 * (Real.log x / Real.log 6 + 1) := by gcongr
    _ = 6 / 5 * A * x +
          ((5 / 4 * (1 / Real.log 6)) * Real.log x ^ 2 +
            (5 / 4 + 2 * (1 / Real.log 6)) * Real.log x + (5 / 16 * Real.log 6 + 2)) := by
        rw [add_assoc, hquad]
    _ ≤ 6 / 5 * A * x + (3 / 4 * Real.log x ^ 2 + 5 / 2 * Real.log x + 3) := by gcongr
    _ = 6 / 5 * A * x + 3 / 4 * Real.log x ^ 2 + 5 / 2 * Real.log x + 3 := by ring

/-- Chebyshev's 30-identity upper bound on `Chebyshev.psi x` for `1 ≤ x`
(sharper in the remainder than [RosserSchoenfeld1962], Section 5, Theorem 25, eq. (5.3), p. 77). -/
theorem chebyshevPsi_le_chebyshev30 {x : ℝ} (hx : 1 ≤ x) :
    Chebyshev.psi x ≤
      6 / 5 * (7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5) * x +
        3 / 4 * Real.log x ^ 2 + 5 / 2 * Real.log x + 3 := by
  have hlog6_pos : 0 < Real.log 6 := Real.log_pos (by norm_num)
  set K := ⌊Real.log x / Real.log 6⌋₊
  have hu_nn : 0 ≤ Real.log x / Real.log 6 := div_nonneg (Real.log_nonneg hx) hlog6_pos.le
  have hK_le : (K : ℝ) ≤ Real.log x / Real.log 6 := Nat.floor_le hu_nn
  have hlt_K1 : Real.log x / Real.log 6 < (K : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsmall : x / (6 : ℝ) ^ (K + 1) < 2 := by
    have hlog_lt : Real.log x < ((K + 1 : ℕ) : ℝ) * Real.log 6 := by
      push_cast; exact (div_lt_iff₀ hlog6_pos).mp hlt_K1
    rw [← Real.log_pow] at hlog_lt
    have hx_lt := (Real.log_lt_log_iff (by linarith) (by positivity)).mp hlog_lt
    rw [div_lt_iff₀ (by positivity)]
    linarith [show (0 : ℝ) < (6 : ℝ) ^ (K + 1) by positivity]
  have hge1 : ∀ k ∈ range (K + 1), 1 ≤ x / (6 : ℝ) ^ k := fun k hk => by
    have hk_le : (k : ℝ) ≤ K := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hkl : ((k : ℕ) : ℝ) * Real.log 6 ≤ Real.log x :=
      (le_div_iff₀ hlog6_pos).mp (hk_le.trans hK_le)
    rw [← Real.log_pow] at hkl
    exact (one_le_div (by positivity)).mpr
      ((Real.log_le_log_iff (by positivity) (by linarith)).mp hkl)
  exact (psi_telescope_six_pow x K (by linarith) hsmall).trans
    (chebyshevU_sum_le_rhs hx hK_le hge1)

/-! ### Dyadic prime-counting bounds: Corollary 3, eqs. (3.8)–(3.9) -/

private theorem theta_sub_le_primeCounting_sub_mul_log {x : ℝ} (hx : 1 / 2 ≤ x) :
    Chebyshev.theta (2 * x) - Chebyshev.theta x ≤
      ((Nat.primeCounting ⌊2 * x⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ)) * Real.log (2 * x) := by
  rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE]
  have hsub : Nat.primesLE ⌊x⌋₊ ⊆ Nat.primesLE ⌊2 * x⌋₊ :=
    Nat.primesLE_mono (Nat.floor_mono (by linarith))
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  have hle : ∑ p ∈ Nat.primesLE ⌊2 * x⌋₊ \ Nat.primesLE ⌊x⌋₊, Real.log p ≤
      ∑ _p ∈ Nat.primesLE ⌊2 * x⌋₊ \ Nat.primesLE ⌊x⌋₊, Real.log (2 * x) := by
    refine Finset.sum_le_sum fun p hp => Real.log_le_log ?_ ?_
    · exact_mod_cast (Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1).pos
    · have hp_le : p ≤ ⌊2 * x⌋₊ := Nat.le_of_mem_primesLE (mem_sdiff.mp hp).1
      exact (Nat.cast_le.mpr hp_le).trans (Nat.floor_le (by linarith))
  refine hle.trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset hsub,
    Nat.cast_sub (Finset.card_le_card hsub), Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting]

private theorem primeCounting_sub_mul_log_le_theta_sub {x : ℝ} (hx : 0 < x) :
    ((Nat.primeCounting ⌊2 * x⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ)) * Real.log x ≤
      Chebyshev.theta (2 * x) - Chebyshev.theta x := by
  rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE]
  have hsub : Nat.primesLE ⌊x⌋₊ ⊆ Nat.primesLE ⌊2 * x⌋₊ :=
    Nat.primesLE_mono (Nat.floor_mono (by linarith))
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  have hle : ∑ _p ∈ Nat.primesLE ⌊2 * x⌋₊ \ Nat.primesLE ⌊x⌋₊, Real.log x ≤
      ∑ p ∈ Nat.primesLE ⌊2 * x⌋₊ \ Nat.primesLE ⌊x⌋₊, Real.log p := by
    refine Finset.sum_le_sum fun p hp => Real.log_le_log hx ?_
    have hp_not : ¬ p ≤ ⌊x⌋₊ := fun h => (mem_sdiff.mp hp).2
      (Nat.mem_primesLE.mpr ⟨h, Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1⟩)
    exact (Nat.lt_floor_add_one x).le.trans (by exact_mod_cast (not_le.mp hp_not))
  refine le_trans ?_ hle
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset hsub,
    Nat.cast_sub (Finset.card_le_card hsub), Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting]

private theorem theta_sub_le_psi_sub (x : ℝ) :
    Chebyshev.theta (2 * x) - Chebyshev.theta x ≤ Chebyshev.psi (2 * x) - Chebyshev.psi x := by
  have hdiff : Chebyshev.psi (2 * x) - Chebyshev.theta (2 * x) -
      (Chebyshev.psi x - Chebyshev.theta x) ≥ 0 := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Chebyshev.psi_sub_theta_eq_sum_not_prime]
    rcases le_total x 0 with hx | hx
    · have hx2 : ⌊2 * x⌋₊ = 0 := Nat.floor_of_nonpos (by linarith)
      have hx1 : ⌊x⌋₊ = 0 := Nat.floor_of_nonpos hx
      simp [hx2, hx1]
    · exact sub_nonneg.mpr (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset_filter _ (Ioc_subset_Ioc_right (Nat.floor_mono (by linarith))))
        fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  linarith

private theorem psi_up_rpow_div_anti {x : ℝ} (hx : 3200 ≤ x) {k : ℕ} (hk : 2 ≤ k) :
    let y : ℝ := (2 * x) ^ ((k : ℝ)⁻¹)
    let y₀ : ℝ := (6400 : ℝ) ^ ((k : ℝ)⁻¹)
    (6 / 5 * (7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5) * y +
        3 / 4 * Real.log y ^ 2 + 5 / 2 * Real.log y + 3) / x ≤
      (6 / 5 * (7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5) * y₀ +
        3 / 4 * Real.log y₀ ^ 2 + 5 / 2 * Real.log y₀ + 3) / 3200 := by
  intro y y₀
  have hkr : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hkr1 : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ k))
  have hx0 : 0 < x := by linarith
  have hy0 : y₀ = (2 * (3200 : ℝ)) ^ ((k : ℝ)⁻¹) := by norm_num [y₀]
  have hy_div : y / x ≤ y₀ / 3200 := by
    have heq : ∀ z : ℝ, 0 < z → (2 * z) ^ ((k : ℝ)⁻¹) / z =
        (2 : ℝ) ^ ((k : ℝ)⁻¹) * z ^ ((k : ℝ)⁻¹ - 1) := fun z hz => by
      rw [Real.mul_rpow (by norm_num) hz.le, mul_div_assoc, ← Real.rpow_sub_one hz.ne']
    rw [hy0, heq x hx0, heq 3200 (by norm_num)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by norm_num) hx (by linarith)) (by positivity)
  have h2x_ge : Real.exp 2 ≤ 6400 := exp_two_le_nine.trans (by norm_num)
  have h64 : (6400 : ℝ) = 2 * 3200 := by norm_num
  have hlog2_anti : Real.log y ^ 2 / x ≤ Real.log y₀ ^ 2 / 3200 := by
    have h := log_sq_div_anti h2x_ge (by linarith : (6400 : ℝ) ≤ 2 * x)
    have hrew : ∀ z : ℝ, 0 < z → Real.log ((2 * z) ^ ((k : ℝ)⁻¹)) ^ 2 / z =
        (2 / (k : ℝ) ^ 2) * (Real.log (2 * z) ^ 2 / (2 * z)) := fun z hz => by
      rw [Real.log_rpow (by linarith)]; field_simp [hkr.ne', hz.ne']
    rw [hy0, hrew x hx0, hrew 3200 (by norm_num), ← h64]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hlog1_anti : Real.log y / x ≤ Real.log y₀ / 3200 := by
    have h := log_div_anti ((Real.exp_one_lt_three.le).trans (by norm_num))
      (by linarith : (6400 : ℝ) ≤ 2 * x)
    have hrew : ∀ z : ℝ, 0 < z → Real.log ((2 * z) ^ ((k : ℝ)⁻¹)) / z =
        (2 / (k : ℝ)) * (Real.log (2 * z) / (2 * z)) := fun z hz => by
      rw [Real.log_rpow (by linarith)]; field_simp [hkr.ne', hz.ne']
    rw [hy0, hrew x hx0, hrew 3200 (by norm_num), ← h64]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hc0 : (3 : ℝ) / x ≤ 3 / 3200 := by gcongr
  set A := 7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5
  have hA0 : 0 ≤ A := by dsimp only [A]; linarith [chebyshevA_bounds.1]
  have h1 : 6 / 5 * A * y / x ≤ 6 / 5 * A * y₀ / 3200 := by
    rw [mul_div_assoc, mul_div_assoc]; gcongr
  have h2 : 3 / 4 * Real.log y ^ 2 / x ≤ 3 / 4 * Real.log y₀ ^ 2 / 3200 := by
    rw [mul_div_assoc, mul_div_assoc]; gcongr
  have h3 : 5 / 2 * Real.log y / x ≤ 5 / 2 * Real.log y₀ / 3200 := by
    rw [mul_div_assoc, mul_div_assoc]; gcongr
  linarith [show (6 / 5 * A * y + 3 / 4 * Real.log y ^ 2 + 5 / 2 * Real.log y + 3) / x =
      6 / 5 * A * y / x + 3 / 4 * Real.log y ^ 2 / x + 5 / 2 * Real.log y / x + 3 / x by ring,
    show (6 / 5 * A * y₀ + 3 / 4 * Real.log y₀ ^ 2 + 5 / 2 * Real.log y₀ + 3) / 3200 =
      6 / 5 * A * y₀ / 3200 + 3 / 4 * Real.log y₀ ^ 2 / 3200 +
        5 / 2 * Real.log y₀ / 3200 + 3 / 3200 by ring]

private theorem rpow_6400_bounds :
    (6400 : ℝ) ^ ((2 : ℝ)⁻¹) = 80 ∧ (6400 : ℝ) ^ ((3 : ℝ)⁻¹) ≤ 19 ∧
      (6400 : ℝ) ^ ((5 : ℝ)⁻¹) ≤ 6 := by
  have h2 : (6400 : ℝ) ^ ((2 : ℝ)⁻¹) = 80 := by
    have hsq : (6400 : ℝ) = 80 ^ 2 := by norm_num
    rw [← one_div, ← Real.sqrt_eq_rpow, hsq, Real.sqrt_sq (by norm_num)]
  have h3 : (6400 : ℝ) ^ ((3 : ℝ)⁻¹) ≤ 19 := by
    rw [Real.rpow_inv_le_iff_of_pos (by norm_num) (by norm_num) (by norm_num)]; norm_num
  have h5 : (6400 : ℝ) ^ ((5 : ℝ)⁻¹) ≤ 6 := by
    rw [Real.rpow_inv_le_iff_of_pos (by norm_num) (by norm_num) (by norm_num)]; norm_num
  exact ⟨h2, h3, h5⟩

private theorem rpow_psi_sum_div_le {x : ℝ} (hx : 3200 ≤ x) :
    (Chebyshev.psi ((2 * x) ^ ((2 : ℝ)⁻¹)) + Chebyshev.psi ((2 * x) ^ ((3 : ℝ)⁻¹)) +
        Chebyshev.psi ((2 * x) ^ ((5 : ℝ)⁻¹))) / x ≤
      (6 / 5 * (7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5) * 80 +
          3 / 4 * (Real.log 6400 / 2) ^ 2 + 5 / 2 * (Real.log 6400 / 2) + 3) / 3200 +
      (6 / 5 * (7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5) * 19 +
          3 / 4 * (Real.log 6400 / 3) ^ 2 + 5 / 2 * (Real.log 6400 / 3) + 3) / 3200 +
      (6 / 5 * (7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5) * 6 +
          3 / 4 * (Real.log 6400 / 5) ^ 2 + 5 / 2 * (Real.log 6400 / 5) + 3) / 3200 := by
  set A := 7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5
  have hx0 : 0 < x := by linarith
  have hA0 : 0 ≤ A := by dsimp only [A]; linarith [chebyshevA_bounds.1]
  have h1_rpow : ∀ k : ℕ, 1 ≤ k → 1 ≤ (2 * x) ^ ((k : ℝ)⁻¹) := fun k _ =>
    Real.one_le_rpow (by linarith) (by positivity)
  have hr2 := (div_le_div_of_nonneg_right
    (chebyshevPsi_le_chebyshev30 (h1_rpow 2 (by norm_num))) hx0.le).trans
    (psi_up_rpow_div_anti hx (by norm_num : 2 ≤ 2))
  have hr3 := (div_le_div_of_nonneg_right
    (chebyshevPsi_le_chebyshev30 (h1_rpow 3 (by norm_num))) hx0.le).trans
    (psi_up_rpow_div_anti hx (by norm_num : 2 ≤ 3))
  have hr5 := (div_le_div_of_nonneg_right
    (chebyshevPsi_le_chebyshev30 (h1_rpow 5 (by norm_num))) hx0.le).trans
    (psi_up_rpow_div_anti hx (by norm_num : 2 ≤ 5))
  have hc2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  have hc3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
  have hc5 : ((5 : ℕ) : ℝ) = 5 := by norm_num
  rw [hc2] at hr2; rw [hc3] at hr3; rw [hc5] at hr5
  obtain ⟨hr2_6400, hr3_6400, hr5_6400⟩ := rpow_6400_bounds
  have hl2 : Real.log ((6400 : ℝ) ^ ((2 : ℝ)⁻¹)) = Real.log 6400 / 2 := by
    rw [Real.log_rpow (by norm_num)]; ring
  have hl3 : Real.log ((6400 : ℝ) ^ ((3 : ℝ)⁻¹)) = Real.log 6400 / 3 := by
    rw [Real.log_rpow (by norm_num)]; ring
  have hl5 : Real.log ((6400 : ℝ) ^ ((5 : ℝ)⁻¹)) = Real.log 6400 / 5 := by
    rw [Real.log_rpow (by norm_num)]; ring
  have hlog80 : Real.log 80 = Real.log 6400 / 2 := by rw [← hr2_6400, hl2]
  rw [hr2_6400, hlog80] at hr2
  rw [hl3] at hr3
  rw [hl5] at hr5
  have h3_bd : 6 / 5 * A * (6400 : ℝ) ^ ((3 : ℝ)⁻¹) ≤ 6 / 5 * A * 19 := by gcongr
  have h5_bd : 6 / 5 * A * (6400 : ℝ) ^ ((5 : ℝ)⁻¹) ≤ 6 / 5 * A * 6 := by gcongr
  dsimp only [A] at h3_bd h5_bd hr2 hr3 hr5 ⊢
  linarith [show (Chebyshev.psi ((2 * x) ^ ((2 : ℝ)⁻¹)) + Chebyshev.psi ((2 * x) ^ ((3 : ℝ)⁻¹)) +
      Chebyshev.psi ((2 * x) ^ ((5 : ℝ)⁻¹))) / x =
      Chebyshev.psi ((2 * x) ^ ((2 : ℝ)⁻¹)) / x + Chebyshev.psi ((2 * x) ^ ((3 : ℝ)⁻¹)) / x +
      Chebyshev.psi ((2 * x) ^ ((5 : ℝ)⁻¹)) / x by ring]

private theorem theta_two_mul_sub_div_gt {x : ℝ} (hx : 3200 ≤ x) :
    3 / 5 * (1 + Real.log 2 / Real.log 3200) <
      (Chebyshev.theta (2 * x) - Chebyshev.theta x) / x := by
  have hx0 : 0 < x := by linarith
  set A := 7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5
  obtain ⟨hA_lo, hA_hi⟩ := chebyshevA_bounds
  have hx_exp2 : Real.exp 2 ≤ 3200 := exp_two_le_nine.trans (by norm_num)
  have h_logx_sq : Real.log x ^ 2 / x ≤ Real.log 3200 ^ 2 / 3200 := log_sq_div_anti hx_exp2 hx
  have h_logx : Real.log x / x ≤ Real.log 3200 / 3200 :=
    log_div_anti (exp_one_le_three.trans (by norm_num)) hx
  have h_log2x : Real.log (2 * x) / x ≤ Real.log 6400 / 3200 :=
    (log_two_mul_div_le (exp_one_le_three.trans (by norm_num)) hx).trans_eq (by norm_num)
  have h_inv_x : (1 : ℝ) / x ≤ 1 / 3200 := one_div_le_one_div_of_le (by norm_num) hx
  have hlog3200 : Real.log 3200 = 7 * Real.log 2 + 2 * Real.log 5 := by
    rw [show (3200 : ℝ) = 2 ^ 7 * 5 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]; push_cast; ring
  have hlog6400 : Real.log 6400 = 8 * Real.log 2 + 2 * Real.log 5 := by
    rw [show (6400 : ℝ) = 2 ^ 8 * 5 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]; push_cast; ring
  have hlog3200_lo : (807 / 100 : ℝ) < Real.log 3200 := by
    rw [hlog3200]; linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
  have hlog3200_hi : Real.log 3200 < (808 / 100 : ℝ) := by
    rw [hlog3200]; linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  have hlog6400_hi : Real.log 6400 < (877 / 100 : ℝ) := by
    rw [hlog6400]; linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  have hlog3200_sq : Real.log 3200 ^ 2 ≤ (808 / 100 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hlog3200_hi.le 2
  have hlog6400_sq : Real.log 6400 ^ 2 ≤ (877 / 100 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Real.log_nonneg (by norm_num)) hlog6400_hi.le 2
  have hlog2_div : Real.log 2 / Real.log 3200 ≤ (6932 / 10000 : ℝ) / (807 / 100) :=
    div_le_div₀ (by positivity) (Real.log_two_lt_d9.le.trans (by norm_num)) (by norm_num)
      hlog3200_lo.le
  have hcp := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi (2 * x)
  have htheta_x := Chebyshev.theta_le_psi x
  have hpsi2x := div_le_div_of_nonneg_right
    (chebyshevPsi_ge_chebyshev30 (by linarith : 1 ≤ 2 * x)) hx0.le
  have hpsix := div_le_div_of_nonneg_right
    (chebyshevPsi_le_chebyshev30 (by linarith : 1 ≤ x)) hx0.le
  have hrpow := rpow_psi_sum_div_le hx
  have hrew2 : (A * (2 * x) - 5 / 2 * Real.log (2 * x) - 3) / x =
      2 * A - 5 / 2 * (Real.log (2 * x) / x) - 3 * (1 / x) := by field_simp [hx0.ne']
  have hrew1 : (6 / 5 * A * x + 3 / 4 * Real.log x ^ 2 + 5 / 2 * Real.log x + 3) / x =
      6 / 5 * A + 3 / 4 * (Real.log x ^ 2 / x) + 5 / 2 * (Real.log x / x) + 3 * (1 / x) := by
    field_simp [hx0.ne']
  dsimp only [A] at hrew2 hrew1
  rw [hrew2] at hpsi2x; rw [hrew1] at hpsix
  have hdiv_theta := div_le_div_of_nonneg_right (by linarith :
      Chebyshev.psi (2 * x) - Chebyshev.psi x -
        (Chebyshev.psi ((2 * x) ^ ((2 : ℝ)⁻¹)) + Chebyshev.psi ((2 * x) ^ ((3 : ℝ)⁻¹)) +
          Chebyshev.psi ((2 * x) ^ ((5 : ℝ)⁻¹))) ≤
      Chebyshev.theta (2 * x) - Chebyshev.theta x) hx0.le
  have hsplit : (Chebyshev.psi (2 * x) - Chebyshev.psi x -
      (Chebyshev.psi ((2 * x) ^ ((2 : ℝ)⁻¹)) + Chebyshev.psi ((2 * x) ^ ((3 : ℝ)⁻¹)) +
        Chebyshev.psi ((2 * x) ^ ((5 : ℝ)⁻¹)))) / x =
      Chebyshev.psi (2 * x) / x - Chebyshev.psi x / x -
        (Chebyshev.psi ((2 * x) ^ ((2 : ℝ)⁻¹)) + Chebyshev.psi ((2 * x) ^ ((3 : ℝ)⁻¹)) +
          Chebyshev.psi ((2 * x) ^ ((5 : ℝ)⁻¹))) / x := by ring
  linarith

private theorem large_lower_38 {x : ℝ} (hx : 3200 ≤ x) :
    3 * x / (5 * Real.log x) < (Nat.primeCounting ⌊2 * x⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog2x : 0 < Real.log (2 * x) := Real.log_pos (by linarith)
  have htheta_div_x := theta_two_mul_sub_div_gt hx
  have hlog_ratio : Real.log (2 * x) / Real.log x ≤ 1 + Real.log 2 / Real.log 3200 := by
    rw [Real.log_mul two_ne_zero hx0.ne', add_div, div_self hlogx.ne', add_comm]
    have : Real.log 3200 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    gcongr
  have h1 : 3 / 5 * (Real.log (2 * x) / Real.log x) <
      (Chebyshev.theta (2 * x) - Chebyshev.theta x) / x := by nlinarith
  have h2 : 3 / 5 * (Real.log (2 * x) / Real.log x) * x <
      Chebyshev.theta (2 * x) - Chebyshev.theta x := (lt_div_iff₀ hx0).mp h1
  have hmul_theta : 3 * x / (5 * Real.log x) * Real.log (2 * x) <
      Chebyshev.theta (2 * x) - Chebyshev.theta x := by
    linarith [show 3 / 5 * (Real.log (2 * x) / Real.log x) * x =
        3 * x / (5 * Real.log x) * Real.log (2 * x) by ring]
  have hpi := hmul_theta.trans_le (theta_sub_le_primeCounting_sub_mul_log (by linarith))
  exact (lt_div_iff₀ hlog2x).mpr hpi |>.trans_eq (mul_div_cancel_right₀ _ hlog2x.ne')

private theorem log_1000_2000_bounds :
    Real.log 1000 < (691 / 100 : ℝ) ∧ Real.log 2000 < (761 / 100 : ℝ) ∧
      0 ≤ Real.log 1000 ∧ 0 ≤ Real.log 2000 := by
  have h1000 : Real.log 1000 = 3 * Real.log 2 + 3 * Real.log 5 := by
    rw [show (1000 : ℝ) = 2 ^ 3 * 5 ^ 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]; push_cast; ring
  have h2000 : Real.log 2000 = 4 * Real.log 2 + 3 * Real.log 5 := by
    rw [show (2000 : ℝ) = 2 ^ 4 * 5 ^ 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]; push_cast; ring
  exact ⟨by rw [h1000]; linarith [Real.log_two_lt_d9, Real.log_five_lt_d9],
    by rw [h2000]; linarith [Real.log_two_lt_d9, Real.log_five_lt_d9],
    Real.log_nonneg (by norm_num), Real.log_nonneg (by norm_num)⟩

private theorem large_upper_39 {x : ℝ} (hx : 1000 ≤ x) :
    (Nat.primeCounting ⌊2 * x⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) < 7 * x / (5 * Real.log x) := by
  have hx0 : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  set A := 7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5
  obtain ⟨hA_lo, hA_hi⟩ := chebyshevA_bounds
  have hpsi2x := div_le_div_of_nonneg_right
    (chebyshevPsi_le_chebyshev30 (by linarith : 1 ≤ 2 * x)) hx0.le
  have hpsix := div_le_div_of_nonneg_right
    (chebyshevPsi_ge_chebyshev30 (by linarith : 1 ≤ x)) hx0.le
  have h2x_exp2 : Real.exp 2 ≤ 2000 := exp_two_le_nine.trans (by norm_num)
  have h_log2x_sq : Real.log (2 * x) ^ 2 / x ≤ Real.log 2000 ^ 2 / 1000 := by
    have h := log_sq_div_anti h2x_exp2 (by linarith : (2000 : ℝ) ≤ 2 * x)
    have hrew : Real.log (2 * x) ^ 2 / x = 2 * (Real.log (2 * x) ^ 2 / (2 * x)) := by ring
    rw [hrew]; linarith
  have h_log2x : Real.log (2 * x) / x ≤ Real.log 2000 / 1000 :=
    (log_two_mul_div_le (Real.exp_one_lt_three.le.trans (by norm_num)) hx).trans_eq (by norm_num)
  have h_logx : Real.log x / x ≤ Real.log 1000 / 1000 :=
    log_div_anti (Real.exp_one_lt_three.le.trans (by norm_num)) hx
  have h_inv_x : (1 : ℝ) / x ≤ 1 / 1000 := one_div_le_one_div_of_le (by norm_num) hx
  obtain ⟨hlog1000_hi, hlog2000_hi, hlog1000_nn, hlog2000_nn⟩ := log_1000_2000_bounds
  have hlog2000_sq : Real.log 2000 ^ 2 ≤ (761 / 100 : ℝ) ^ 2 :=
    pow_le_pow_left₀ hlog2000_nn hlog2000_hi.le 2
  have hrew2 : (6 / 5 * A * (2 * x) + 3 / 4 * Real.log (2 * x) ^ 2 +
      5 / 2 * Real.log (2 * x) + 3) / x =
      12 / 5 * A + 3 / 4 * (Real.log (2 * x) ^ 2 / x) + 5 / 2 * (Real.log (2 * x) / x) +
        3 * (1 / x) := by field_simp [hx0.ne']; ring
  have hrew1 : (A * x - 5 / 2 * Real.log x - 3) / x =
      A - 5 / 2 * (Real.log x / x) - 3 * (1 / x) := by field_simp [hx0.ne']
  dsimp only [A] at hrew2 hrew1
  rw [hrew2] at hpsi2x; rw [hrew1] at hpsix
  have hdiff_div : (Chebyshev.psi (2 * x) - Chebyshev.psi x) / x < 7 / 5 := by
    have hnum : 12 / 5 * A - A + 3 / 4 * (Real.log 2000 ^ 2 / 1000) +
        5 / 2 * (Real.log 2000 / 1000) + 5 / 2 * (Real.log 1000 / 1000) + 6 * (1 / 1000) <
        7 / 5 := by
      dsimp only [A]
      nlinarith
    dsimp only [A] at hnum
    linarith [show (Chebyshev.psi (2 * x) - Chebyshev.psi x) / x =
        Chebyshev.psi (2 * x) / x - Chebyshev.psi x / x by ring]
  have hpsi_lt : Chebyshev.psi (2 * x) - Chebyshev.psi x < 7 / 5 * x :=
    (div_lt_iff₀ hx0).mp hdiff_div
  have hpi := ((primeCounting_sub_mul_log_le_theta_sub hx0).trans
    (theta_sub_le_psi_sub x)).trans_lt hpsi_lt
  calc (Nat.primeCounting ⌊2 * x⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ)
      < 7 / 5 * x / Real.log x := (lt_div_iff₀ hlogx).mpr hpi
    _ = 7 * x / (5 * Real.log x) := by ring

/-- **Rosser–Schoenfeld (1962) Theorem 2, Corollary 3, eq. (3.8)**: for every real `x ≥ 41 / 2`,
`3 * x / (5 * Real.log x) < Nat.primeCounting ⌊2 * x⌋₊ - Nat.primeCounting ⌊x⌋₊`
([RosserSchoenfeld1962], p. 69). Proved unconditionally and elementarily from Chebyshev's
30-identity (`x ≥ 3200`) and the kernel-verified `primeTree6400` (`41 / 2 ≤ x < 3200`). -/
theorem three_fifths_div_log_lt_primeCounting_two_mul_sub {x : ℝ} (hx : 41 / 2 ≤ x) :
    3 * x / (5 * Real.log x) <
      (Nat.primeCounting ⌊2 * x⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  by_cases h3200 : 3200 ≤ x
  · exact large_lower_38 h3200
  · have hx_hi : x < 3200 := not_le.mp h3200
    by_cases h21 : 21 ≤ x
    · exact finite_lower_38 h21 hx_hi
    · have hx21 : x < 21 := not_le.mp h21
      have hfl_x : ⌊x⌋₊ = 20 :=
        Nat.floor_eq_iff (by linarith) |>.mpr (by norm_num; constructor <;> linarith)
      have hfl_2x : ⌊2 * x⌋₊ = 41 :=
        Nat.floor_eq_iff (by linarith) |>.mpr (by norm_num; constructor <;> linarith)
      have hpi20 : Nat.primeCounting 20 = 8 := by
        rw [← primeTree6400_pi_eq (by norm_num)]
        decide
      have hpi41 : Nat.primeCounting 41 = 13 := by
        rw [← primeTree6400_pi_eq (by norm_num)]
        decide
      rw [hfl_x, hfl_2x, hpi20, hpi41]
      norm_num
      have hlog18 : (289 / 100 : ℝ) < Real.log 18 := by
        rw [show (18 : ℝ) = 2 * 3 ^ 2 by norm_num, Real.log_mul two_ne_zero (by norm_num),
          Real.log_pow]
        push_cast
        linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]
      have hlogx : (289 / 100 : ℝ) < Real.log x :=
        hlog18.trans_le (Real.log_le_log (by norm_num) (by linarith))
      rw [div_lt_iff₀ (by positivity)]
      nlinarith

/-- **Rosser–Schoenfeld (1962) Theorem 2, Corollary 3, eq. (3.9), left inequality** (real-endpoint
Bertrand's postulate): for every real `x > 1`,
`0 < Nat.primeCounting ⌊2 * x⌋₊ - Nat.primeCounting ⌊x⌋₊` ([RosserSchoenfeld1962], p. 69). -/
theorem primeCounting_two_mul_sub_pos {x : ℝ} (hx : 1 < x) :
    (0 : ℝ) < (Nat.primeCounting ⌊2 * x⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  by_cases hlarge : 41 / 2 ≤ x
  · have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
    have hpos : 0 < 3 * x / (5 * Real.log x) := by positivity
    exact hpos.trans (three_fifths_div_log_lt_primeCounting_two_mul_sub hlarge)
  · have hx_lt : x < 21 := (not_le.mp hlarge).trans (by norm_num)
    by_cases hx2 : x < 2
    · have hfl_x : ⌊x⌋₊ = 1 :=
        Nat.floor_eq_iff (by linarith) |>.mpr (by norm_num; constructor <;> linarith)
      have hfl_2x : 2 ≤ ⌊2 * x⌋₊ := Nat.le_floor (by norm_num; linarith)
      have hpi2 : 1 ≤ Nat.primeCounting ⌊2 * x⌋₊ :=
        (show 1 ≤ Nat.primeCounting 2 by decide).trans (Nat.monotone_primeCounting hfl_2x)
      rw [hfl_x, Nat.primeCounting_one]
      norm_num
      exact_mod_cast hpi2
    · have hx_ge2 : 2 ≤ x := not_lt.mp hx2
      set n := ⌊x⌋₊
      have hn2 : 2 ≤ n := Nat.le_floor (by exact_mod_cast hx_ge2)
      have hn20 : n ≤ 20 :=
        Nat.lt_succ_iff.mp (Nat.floor_lt (by linarith) |>.mpr (by exact_mod_cast hx_lt))
      have hall := List.all_eq_true.mp primeCounting_pos_20_ok (n - 2)
        (List.mem_range.mpr (by omega))
      simp only [decide_eq_true_eq, show n - 2 + 2 = n by omega] at hall
      rw [primeTree6400_pi_eq (by omega), primeTree6400_pi_eq (by omega)] at hall
      have h2n_le : 2 * n ≤ ⌊2 * x⌋₊ :=
        Nat.le_floor (by have := Nat.floor_le (by linarith : 0 ≤ x); push_cast; linarith)
      have hlt : Nat.primeCounting n < Nat.primeCounting ⌊2 * x⌋₊ :=
        hall.trans_le (Nat.monotone_primeCounting h2n_le)
      exact sub_pos.mpr (Nat.cast_lt.mpr hlt)

private theorem small_upper_39_step (n p1 p2 p3 : ℕ) {x : ℝ} (bound : ℝ)
    (hx_lo : (n : ℝ) ≤ x) (hx_hi : x < (n : ℝ) + 1)
    (hp1 : Nat.primeCounting n = p1) (hp2 : Nat.primeCounting (2 * n) = p2)
    (hp3 : Nat.primeCounting (2 * n + 1) = p3)
    (h1 : (p2 : ℝ) - p1 ≤ 1) (hp3_gt : p1 < p3)
    (h2 : ((p3 : ℝ) - p1) * bound ≤ 7 / 5 * ((n : ℝ) + 1 / 2))
    (hlog_x : Real.log x < x) (hlog_b : Real.log x < bound) (hlog_pos : 0 < Real.log x) :
    (Nat.primeCounting ⌊2 * x⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) <
      7 * x / (5 * Real.log x) := by
  have hfl_x : ⌊x⌋₊ = n :=
    Nat.floor_eq_iff (by linarith) |>.mpr ⟨hx_lo, by exact_mod_cast hx_hi⟩
  rw [hfl_x, hp1, lt_div_iff₀ (by positivity)]
  by_cases hhalf : x < (n : ℝ) + 1 / 2
  · have hfl_2x : ⌊2 * x⌋₊ = 2 * n := Nat.floor_eq_iff (by linarith) |>.mpr
      ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [hfl_2x, hp2]
    nlinarith
  · have hge : (n : ℝ) + 1 / 2 ≤ x := not_lt.mp hhalf
    have hfl_2x : ⌊2 * x⌋₊ = 2 * n + 1 := Nat.floor_eq_iff (by linarith) |>.mpr
      ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [hfl_2x, hp3]
    have hp3_pos : (0 : ℝ) < (p3 : ℝ) - p1 := sub_pos.mpr (by exact_mod_cast hp3_gt)
    have hmul := mul_lt_mul_of_pos_left hlog_b hp3_pos
    linarith

/-- **Rosser–Schoenfeld (1962) Theorem 2, Corollary 3, eq. (3.9), right inequality**: for every
real `x > 1`,
`(Nat.primeCounting ⌊2 * x⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) < 7 * x / (5 * Real.log x)`
([RosserSchoenfeld1962], p. 69). Proved unconditionally and elementarily from Chebyshev's
30-identity (`x ≥ 1000`, using monotonicity of `ψ - θ` to avoid `√x` error terms) and the
kernel-verified `primeTree6400` (`3 ≤ x < 1000`). -/
theorem primeCounting_two_mul_sub_lt_seven_fifths_div_log {x : ℝ} (hx : 1 < x) :
    (Nat.primeCounting ⌊2 * x⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) < 7 * x / (5 * Real.log x) := by
  by_cases h1000 : 1000 ≤ x
  · exact large_upper_39 h1000
  · have hx_hi : x < 1000 := not_le.mp h1000
    by_cases h3 : 3 ≤ x
    · exact finite_upper_39 h3 hx_hi
    · have hx3 : x < 3 := not_le.mp h3
      have hlogx : 0 < Real.log x := Real.log_pos hx
      have hlog_lt_x : Real.log x < x :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans_lt (by linarith)
      by_cases hx2 : x < 2
      · exact small_upper_39_step 1 0 1 2 (7 / 10) (by norm_num; linarith)
          (by norm_num; linarith) Nat.primeCounting_one (by decide) (by decide) (by norm_num)
          (by norm_num) (by norm_num) hlog_lt_x
          ((Real.log_lt_log (by linarith) hx2).trans (Real.log_two_lt_d9.trans (by norm_num)))
          hlogx
      · exact small_upper_39_step 2 1 2 3 (11 / 10) (by norm_num; exact not_lt.mp hx2)
          (by norm_num; linarith) (by decide) (by decide) (by decide) (by norm_num)
          (by norm_num) (by norm_num) hlog_lt_x
          ((Real.log_lt_log (by linarith) hx3).trans (Real.log_three_lt_d9.trans (by norm_num)))
          hlogx

/-! ### Explicit CRT odd-prime bucket existence corollaries -/

/-- Whenever `21 ≤ R` and `(m : ℝ) ≤ 3 * R / (5 * Real.log R)`, there exist `m` strictly
increasing odd primes `r : Fin m → ℕ` in the closed dyadic interval `[R, 2 * R]`. -/
theorem exists_strictMono_odd_primes_in_dyadic_Icc {m R : ℕ} (hR : 21 ≤ R)
    (hm : (m : ℝ) ≤ 3 * (R : ℝ) / (5 * Real.log R)) :
    ∃ r : Fin m → ℕ, StrictMono r ∧ ∀ i, (r i).Prime ∧ Odd (r i) ∧ R ≤ r i ∧ r i ≤ 2 * R := by
  have hlt := three_fifths_div_log_lt_primeCounting_two_mul_sub (x := (R : ℝ))
    (by
      have h41 : (41 : ℝ) ≤ 2 * (R : ℝ) := by exact_mod_cast (by omega : 41 ≤ 2 * R)
      linarith : (41 / 2 : ℝ) ≤ R)
  rw [show (2 : ℝ) * (R : ℝ) = ((2 * R : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast,
    Nat.floor_natCast] at hlt
  have hm_lt : (m : ℝ) < (Nat.primeCounting (2 * R) : ℝ) - (Nat.primeCounting R : ℝ) :=
    hm.trans_lt hlt
  have hsub : Nat.primesLE R ⊆ Nat.primesLE (2 * R) := Nat.primesLE_mono (by omega)
  set S := Nat.primesLE (2 * R) \ Nat.primesLE R
  have hcard_eq : (S.card : ℝ) = (Nat.primeCounting (2 * R) : ℝ) - (Nat.primeCounting R : ℝ) := by
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub),
      Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]
  have hm_card : m ≤ S.card := by
    have : (m : ℝ) < S.card := hm_lt.trans_eq hcard_eq.symm
    exact_mod_cast this.le
  let emb := S.orderEmbOfFin rfl
  refine ⟨fun i => emb (Fin.castLE hm_card i), fun i j hij => emb.strictMono hij, fun i => ?_⟩
  have hmem : emb (Fin.castLE hm_card i) ∈ S := Finset.orderEmbOfFin_mem S rfl _
  obtain ⟨hle, hnot⟩ := Finset.mem_sdiff.mp hmem
  obtain ⟨hp2R, hp_pr⟩ := Nat.mem_primesLE.mp hle
  have hR_lt : R < emb (Fin.castLE hm_card i) := by
    by_contra hle'
    exact hnot (Nat.mem_primesLE.mpr ⟨not_lt.mp hle', hp_pr⟩)
  have hodd : Odd (emb (Fin.castLE hm_card i)) := by
    rcases hp_pr.eq_two_or_odd with h2 | hodd
    · omega
    · exact Nat.odd_iff.mpr hodd
  exact ⟨hp_pr, hodd, hR_lt.le, hp2R⟩

/-- Explicit logarithmic threshold for CRT odd-prime buckets: whenever
`max 21 ⌈10 * (m : ℝ) * Real.log (4 * m)⌉₊ ≤ R`, there exist `m` strictly increasing odd primes
in `[R, 2 * R]`. -/
theorem exists_strictMono_odd_primes_in_dyadic_Icc_of_ceil_log_le {m R : ℕ}
    (hR : max 21 ⌈10 * (m : ℝ) * Real.log (4 * m)⌉₊ ≤ R) :
    ∃ r : Fin m → ℕ, StrictMono r ∧ ∀ i, (r i).Prime ∧ Odd (r i) ∧ R ≤ r i ∧ r i ≤ 2 * R := by
  have h21 : 21 ≤ R := (le_max_left _ _).trans hR
  refine exists_strictMono_odd_primes_in_dyadic_Icc h21 ?_
  have hlogR : 0 < Real.log R := Real.log_pos (by exact_mod_cast (by omega : 1 < R))
  rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
  · simp only [Nat.cast_zero]
    positivity
  · set R₀ : ℝ := 10 * (m : ℝ) * Real.log (4 * (m : ℝ))
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
    have h4m : (4 : ℝ) ≤ 4 * (m : ℝ) := by linarith
    have hlog4 : (1 : ℝ) < Real.log (4 * (m : ℝ)) := by
      have h1 : Real.exp 1 < 4 := Real.exp_one_lt_three.trans (by norm_num)
      exact (Real.lt_log_iff_exp_lt (by linarith)).mpr (h1.trans_le h4m)
    have hR0_ge10 : 10 ≤ R₀ := by
      dsimp only [R₀]
      nlinarith
    have hR0_le_R : R₀ ≤ R := (Nat.le_ceil R₀).trans (by exact_mod_cast (le_max_right _ _).trans hR)
    have hlog_R0 : Real.log R₀ ≤ 3 * Real.log (4 * (m : ℝ)) := by
      have h52 : Real.log (5 / 2 : ℝ) ≤ Real.log (4 * (m : ℝ)) :=
        Real.log_le_log (by norm_num) (by linarith)
      have hlog_log : Real.log (Real.log (4 * (m : ℝ))) ≤ Real.log (4 * (m : ℝ)) :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have hdecomp : R₀ = (5 / 2 : ℝ) * (4 * (m : ℝ)) * Real.log (4 * (m : ℝ)) := by
        dsimp only [R₀]; ring
      rw [hdecomp, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by positivity)]
      linarith
    have hm_R0 : (m : ℝ) ≤ 3 * R₀ / (5 * Real.log R₀) := by
      have hlog_R0_pos : 0 < Real.log R₀ := Real.log_pos (by linarith)
      rw [le_div_iff₀ (by positivity)]
      dsimp only [R₀] at hlog_R0 ⊢
      nlinarith
    have hdiv := div_log_mono (exp_one_le_three.trans (by linarith)) hR0_le_R
    have hmul : 3 / 5 * (R₀ / Real.log R₀) ≤ 3 / 5 * ((R : ℝ) / Real.log R) := by gcongr
    linarith [show 3 * R₀ / (5 * Real.log R₀) = 3 / 5 * (R₀ / Real.log R₀) by ring,
      show 3 * (R : ℝ) / (5 * Real.log R) = 3 / 5 * ((R : ℝ) / Real.log R) by ring]

/-! ### Non-vacuity and boundary witnesses -/

private example :
    3 * (41 / 2 : ℝ) / (5 * Real.log (41 / 2)) <
      (Nat.primeCounting ⌊2 * (41 / 2 : ℝ)⌋₊ : ℝ) - (Nat.primeCounting ⌊(41 / 2 : ℝ)⌋₊ : ℝ) :=
  three_fifths_div_log_lt_primeCounting_two_mul_sub le_rfl

private example :
    (0 : ℝ) < (Nat.primeCounting ⌊2 * (2 : ℝ)⌋₊ : ℝ) - (Nat.primeCounting ⌊(2 : ℝ)⌋₊ : ℝ) ∧
      (Nat.primeCounting ⌊2 * (2 : ℝ)⌋₊ : ℝ) - (Nat.primeCounting ⌊(2 : ℝ)⌋₊ : ℝ) <
        7 * (2 : ℝ) / (5 * Real.log 2) :=
  ⟨primeCounting_two_mul_sub_pos one_lt_two,
    primeCounting_two_mul_sub_lt_seven_fifths_div_log one_lt_two⟩

private example :
    ∃ r : Fin 3 → ℕ, StrictMono r ∧ ∀ i, (r i).Prime ∧ Odd (r i) ∧ 21 ≤ r i ∧ r i ≤ 42 := by
  refine exists_strictMono_odd_primes_in_dyadic_Icc (le_refl 21) ?_
  have hlog21 : Real.log 21 < 4 := by
    have : (21 : ℝ) < Real.exp 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_natCast_mul]
      linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 27 / 10)
        (Real.exp_one_gt_d9.le.trans' (by norm_num)) 4]
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr this
  rw [le_div_iff₀ (mul_pos (by norm_num) (Real.log_pos (by norm_num)))]
  norm_num
  linarith

end Cslib.ForMathlib.NumberTheory
