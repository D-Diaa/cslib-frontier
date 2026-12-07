/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ReadOnce
public import CslibFrontier.Crypto.Primitives.PRG.Nisan.Bits
public import CslibFrontier.Foundations.Combinatorics.Expander.Cayley
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Richardson
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.SmallBias.Powering
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted pseudorandom generators and Richardson–INW error reduction

A *weighted pseudorandom generator* (WPRG, or pseudorandom pseudodistribution) `WeightedPRG Ω X L`
assigns each seed `z : Ω` a string `gen z : Fin L → X` and a signed real weight `weight z : ℝ`.
Its expectation on a test function `f` is `𝔼 z : Ω, weight z * f (gen z)` (`WeightedPRG.expect`),
and its `L₁` weight norm is `𝔼 z : Ω, |weight z|` (`WeightedPRG.l1Weight`). Ordinary generators
embed with constant weight `1` (`WeightedPRG.ofGenerator`).

## Construction and results

1. **Subprogram matrix fooling (`WeightedPRG.sum_abs_intervalMatrix_sub_le`):**
   Any `W : WeightedPRG Ω X L` that `δ`-fools all `ReadOnceProgram L S X` fools every subinterval
   transition matrix `[a, b)` (`a ≤ b ≤ L`) in row-`ℓ₁` (`∞`-operator) norm within `2 * δ` (with
   no width factor `|S|`), via splitting target states by the sign of the entrywise discrepancy.
2. **Signed matrix-product expander mixing (`sum_abs_expanderMatrixProd_sub_le`,
   `sum_abs_cayleyTowerProd_sub_le`):**
   Given a `D`-regular rotation map `G` with spectral expansion `λ` and two matrix families
   `A, B : V → Matrix S S ℝ` with row-`ℓ₁` bounds `α, β`, the expander-coupled product differs
   from `(𝔼 A) * (𝔼 B)` in row-`ℓ₁` norm by at most `λ * √|S| * α * β`. Iterating through a
   `d`-level Boolean-cube Cayley expander tower `CayleyTower n₀ m d` (`cubeCayley`) fools a
   `2 ^ d`-fold product of bounded-norm matrix families within
   `(2 ^ d - 1) * λ * √|S| * ∏ q, α q`.
3. **Preconditioned Richardson WPRG error reduction (`WeightedPRG.richardsonINW`,
   `exists_richardsonINW_error_reduction`):**
   Combining the sharp layered Richardson contraction
   (`Matrix.sum_abs_intervalProd_sub_richardson_le`), the cutpoint-configuration expansion
   (`Matrix.richardsonRight_layered_zero_last_eq_sum`), and `CayleyTower` derandomization
   transforms any base `WeightedPRG (BitString s₀) Bool L` with error `δ₀` satisfying
   `4 * L * δ₀ ≤ (2 * (L + 1))⁻¹` and weight bound `W_∞ ≥ 1` into a concrete
   `WeightedPRG.richardsonINW` fooling all width-`w` length-`L` read-once branching programs within
   `2 ^ (-t)` (in full row-`ℓ₁` norm and acceptance probability), with `L₁` weight at most
   `(2 * (L + 1)) ^ k * W_∞ ^ k` (`poly(L, 2 ^ t)` for `W_∞ = 1`) and additive seed overhead
   `O((t + log(L w) + log(s₀ + 1)) * log(k + 1))` where `k = ⌈(t + 1) / log₂(2(L + 1))⌉`.
4. **Unconditional Nisan + Richardson–INW WPRG (`nisanBaseWPRG`, `exists_nisanRichardson_wprg`):**
   Instantiating the base generator with `nisanBaseWPRG` (truncated
   `Cslib.Crypto.PRG.Nisan.bitGenerator`) and a small-bias `CayleyTower` yields an unconditional
   concrete `WeightedPRG.richardsonINW` for all length-`L` width-`w` Boolean ROBPs with error
   `2 ^ (-t)`, `L₁` weight at most `(2 * (L + 1)) ^ k` (`poly(L, 2 ^ t)`, polynomial in `L` when
   `t = O(log L)`), and seed length
   `O(log L * log(L w) + (t + log(L w)) * log(k + 1))`, breaking Nisan's multiplicative
   `log L * t` error term in the small-error regime. This formalizes the Richardson-iteration
   WPRG error-reduction paradigm of [BravermanCohenGarg2020], [ChattopadhyayLiao2020],
   [CohenDoronRenardSberloTaShma2021], [PyneVadhan2021], [Hoza2021], and [Hoza2022, Section 5]
   with AGHP small-bias Cayley expanders ([AlonGoldreichHastadPeralta1992], via
   `exists_cayleyTower`; deterministic space-bounded `MultiTapeTM` evaluation of the expander tower
   and WPRG weights is not formalized here).

## Main definitions

* `Cslib.Crypto.PRG.WeightedPRG`: a weighted pseudorandom generator `(gen, weight)`.
* `Cslib.Crypto.PRG.CayleyTower`, `Cslib.Crypto.PRG.cayleyTowerEval`: `d`-level Boolean-cube
  Cayley expander tower and its `2 ^ d`-block evaluation.
* `Cslib.Crypto.PRG.WeightedPRG.richardsonINW`: expander-derandomized Richardson error-reduction
  WPRG.
* `Cslib.Crypto.PRG.nisanBaseWPRG`: truncated unit-weight Nisan base WPRG on `BitString s₀`.

## Main results

* `Cslib.Crypto.PRG.WeightedPRG.sum_abs_intervalMatrix_sub_le`: sharp `2 * δ` row-`ℓ₁` fooling
  of all subinterval transition matrices.
* `Cslib.Crypto.PRG.sum_abs_expanderMatrixProd_sub_le`,
  `Cslib.Crypto.PRG.sum_abs_cayleyTowerProd_sub_le`: signed matrix-product INW mixing bounds.
* `Cslib.Crypto.PRG.WeightedPRG.sum_abs_intervalMatrix_richardsonINW_sub_le`: exact combined
  Richardson-truncation + INW-mixing error bound and `L₁`-weight bound.
* `Cslib.Crypto.PRG.exists_richardsonINW_error_reduction`: black-box Richardson–INW WPRG error
  reduction with explicit seed-length and `L₁`-weight bounds.
* `Cslib.Crypto.PRG.exists_nisanRichardson_wprg`: unconditional WPRG beating Nisan's error
  dependence via `Nisan.bitGenerator` + Richardson–INW.

## References

* [N. Alon, O. Goldreich, J. Håstad, R. Peralta, *Simple constructions of almost `k`-wise
  independent random variables*][AlonGoldreichHastadPeralta1992]
* [M. Braverman, G. Cohen, S. Garg, *Pseudorandom Pseudo-Distributions with Near-Optimal Error
  for Read-Once Branching Programs*][BravermanCohenGarg2020]
* [E. Chattopadhyay and J.-J. Liao, *Optimal Error Pseudodistributions for Read-Once Branching
  Programs*][ChattopadhyayLiao2020]
* [G. Cohen, D. Doron, O. Renard, O. Sberlo, A. Ta-Shma, *Error Reduction for Weighted PRGs
  Against Read Once Branching Programs*][CohenDoronRenardSberloTaShma2021]
* [W. M. Hoza, *Better Pseudodistributions and Derandomization for Space-Bounded
  Computation*][Hoza2021]
* [W. M. Hoza, *Recent Progress on Derandomizing Space-Bounded Computation*][Hoza2022], Section 5
* [N. Nisan, *Pseudorandom generators for space-bounded computation*][Nisan1992]
* [E. Pyne and S. Vadhan, *Pseudodistributions That Beat All Pseudorandom
  Generators*][PyneVadhan2021]
-/

public section

namespace Cslib.Crypto.PRG

open Cslib Cslib.BitString Cslib.BranchingPrograms Cslib.Probability Cslib.RotationMap
open Finset Matrix
open scoped BigOperators

/-! ### Core `WeightedPRG` definitions and ROBP interval transition matrices -/

/-- A *weighted pseudorandom generator* (pseudodistribution) on seed space `Ω` producing length-`L`
strings over alphabet `X`, with signed real weight `weight z` on each seed `z : Ω`. -/
structure WeightedPRG (Ω X : Type*) (L : ℕ) where
  /-- Generated output string on seed `z`. -/
  gen : Ω → (Fin L → X)
  /-- Signed real weight on seed `z`. -/
  weight : Ω → ℝ

namespace WeightedPRG

/-- Embed an ordinary generator `G : Ω → (Fin L → X)` as a `WeightedPRG` with unit weights. -/
@[expose] def ofGenerator {Ω X : Type*} {L : ℕ} (G : Ω → (Fin L → X)) : WeightedPRG Ω X L where
  gen := G
  weight := fun _ => 1

/-- Weighted expectation of a real-valued test `f` under `W`:
`𝔼 z : Ω, W.weight z * f (W.gen z)`. -/
@[expose] noncomputable def expect {Ω X : Type*} [Fintype Ω] {L : ℕ}
    (W : WeightedPRG Ω X L) (f : (Fin L → X) → ℝ) : ℝ :=
  𝔼 z : Ω, W.weight z * f (W.gen z)

/-- The `L₁` weight norm `𝔼 z : Ω, |W.weight z|` of a weighted PRG. -/
@[expose] noncomputable def l1Weight {Ω X : Type*} [Fintype Ω] {L : ℕ}
    (W : WeightedPRG Ω X L) : ℝ :=
  𝔼 z : Ω, |W.weight z|

/-- Acceptance expectation of a read-once branching program `P` under `W`. -/
@[expose] noncomputable def evalExpect {Ω S X : Type*} [Fintype Ω] {L : ℕ}
    (W : WeightedPRG Ω X L) (P : ReadOnceProgram L S X) : ℝ :=
  W.expect fun x => if P.eval x = true then 1 else 0

/-- `W` `ε`-fools a read-once branching program `P` when `W.evalExpect P` lies within `ε` of the
uniform acceptance probability of `P`. -/
@[expose] def FoolsProgram {Ω S X : Type*} [Fintype Ω] [Fintype X] {L : ℕ}
    (W : WeightedPRG Ω X L) (P : ReadOnceProgram L S X) (ε : ℝ) : Prop :=
  |W.evalExpect P - 𝔼 x : Fin L → X, (if P.eval x = true then (1 : ℝ) else 0)| ≤ ε

/-- `W` `ε`-fools all width-`w` length-`L` read-once branching programs over `X`. -/
@[expose] def FoolsWidth {Ω X : Type*} [Fintype Ω] [Fintype X] {L : ℕ}
    (W : WeightedPRG Ω X L) (w : ℕ) (ε : ℝ) : Prop :=
  ∀ (S : Type) [Fintype S], Fintype.card S ≤ w → ∀ P : ReadOnceProgram L S X, W.FoolsProgram P ε

theorem l1Weight_ofGenerator {Ω X : Type*} [Fintype Ω] [Nonempty Ω] {L : ℕ}
    (G : Ω → (Fin L → X)) : (ofGenerator G).l1Weight = 1 := by
  simp only [l1Weight, ofGenerator, abs_one, Fintype.expect_const]

theorem evalExpect_ofGenerator {Ω S X : Type*} [Fintype Ω] {L : ℕ}
    (G : Ω → (Fin L → X)) (P : ReadOnceProgram L S X) :
    (ofGenerator G).evalExpect P =
      (Finset.dens {z : Ω | P.eval (G z) = true} : ℝ) := by
  classical
  simp only [evalExpect, expect, ofGenerator, one_mul]
  exact Fintype.expect_boole _

/-- Reindexing the seed space of a `WeightedPRG` along an equivalence preserves expectations and
`L₁` weight norm. -/
@[expose] def reindex {Ω Ω' X : Type*} {L : ℕ} (W : WeightedPRG Ω X L) (e : Ω' ≃ Ω) :
    WeightedPRG Ω' X L where
  gen z := W.gen (e z)
  weight z := W.weight (e z)

theorem expect_reindex {Ω Ω' X : Type*} [Fintype Ω] [Fintype Ω'] {L : ℕ}
    (W : WeightedPRG Ω X L) (e : Ω' ≃ Ω) (f : (Fin L → X) → ℝ) :
    (W.reindex e).expect f = W.expect f :=
  Fintype.expect_equiv e (fun z => W.weight (e z) * f (W.gen (e z)))
    (fun z => W.weight z * f (W.gen z)) fun _ => rfl

theorem l1Weight_reindex {Ω Ω' X : Type*} [Fintype Ω] [Fintype Ω'] {L : ℕ}
    (W : WeightedPRG Ω X L) (e : Ω' ≃ Ω) :
    (W.reindex e).l1Weight = W.l1Weight :=
  Fintype.expect_equiv e (fun z => |W.weight (e z)|) (fun z => |W.weight z|) fun _ => rfl

theorem foolsProgram_reindex {Ω Ω' S X : Type*} [Fintype Ω] [Fintype Ω'] [Fintype X] {L : ℕ}
    (W : WeightedPRG Ω X L) (e : Ω' ≃ Ω) (P : ReadOnceProgram L S X) (ε : ℝ) :
    (W.reindex e).FoolsProgram P ε ↔ W.FoolsProgram P ε := by
  simp only [FoolsProgram, evalExpect, expect_reindex]

end WeightedPRG

section ROBPIntervals

variable {S X : Type*} {L : ℕ}

/-- Run a read-once branching program `P` on the half-open time interval `[a, b)` starting from
state `s`, reading `x i` at step `i`. Defined by recursion on `b`, mirroring
`Matrix.intervalProd`. -/
@[expose] def runInterval (P : ReadOnceProgram L S X) (a : ℕ) : ℕ → S → (Fin L → X) → S
  | 0, s, _ => s
  | b + 1, s, x =>
    if h : a ≤ b ∧ b < L then
      P.step ⟨b, h.2⟩ (runInterval P a b s x) (x ⟨b, h.2⟩)
    else s

@[simp] theorem runInterval_self (P : ReadOnceProgram L S X) (a : ℕ) (s : S) (x : Fin L → X) :
    runInterval P a a s x = s := by
  cases a with
  | zero => rfl
  | succ a =>
    have hnot : ¬ (a + 1 ≤ a) := by omega
    simp only [runInterval, hnot, false_and, ↓reduceDIte]

theorem runInterval_of_le (P : ReadOnceProgram L S X) {a b : ℕ} (h : b ≤ a) (s : S)
    (x : Fin L → X) : runInterval P a b s x = s := by
  cases b with
  | zero => rfl
  | succ b =>
    have hnot : ¬ a ≤ b := by omega
    simp only [runInterval, hnot, false_and, ↓reduceDIte]

theorem runInterval_succ_right (P : ReadOnceProgram L S X) {a b : ℕ} (hab : a ≤ b) (hb : b < L)
    (s : S) (x : Fin L → X) :
    runInterval P a (b + 1) s x = P.step ⟨b, hb⟩ (runInterval P a b s x) (x ⟨b, hb⟩) := by
  simp only [runInterval, hab, hb, and_self, ↓reduceDIte]

/-- Composition of interval runs along `[a, b)` then `[b, c)`. -/
theorem runInterval_comp (P : ReadOnceProgram L S X) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ L) (s : S) (x : Fin L → X) :
    runInterval P b c (runInterval P a b s x) x = runInterval P a c s x := by
  induction c with
  | zero =>
    obtain rfl : b = 0 := Nat.eq_zero_of_le_zero hbc
    obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab
    rfl
  | succ c ih =>
    rcases Nat.eq_or_lt_of_le hbc with rfl | hlt
    · simp only [runInterval_self]
    · have hbc' : b ≤ c := Nat.lt_succ_iff.mp hlt
      have hac' : a ≤ c := hab.trans hbc'
      have hc' : c < L := Nat.lt_of_succ_le hc
      rw [runInterval_succ_right P hbc' hc', runInterval_succ_right P hac' hc', ih hbc' hc'.le]

/-- `runInterval P a b s x` depends only on coordinates `i` with `a ≤ i.val < b`. -/
theorem runInterval_congr (P : ReadOnceProgram L S X) {a b : ℕ} (s : S) {x y : Fin L → X}
    (hxy : ∀ i : Fin L, a ≤ i.val → i.val < b → x i = y i) :
    runInterval P a b s x = runInterval P a b s y := by
  induction b with
  | zero => rfl
  | succ b ih =>
    unfold runInterval
    split_ifs with h
    · rw [ih fun i ha hb => hxy i ha (Nat.lt_succ_of_lt hb),
        hxy ⟨b, h.2⟩ h.1 (Nat.lt_succ_self b)]
    · rfl

/-- Running from time `0` to time `L` starting at `P.start` equals `P.finalState`. -/
theorem runInterval_zero_length (P : ReadOnceProgram L S X) (x : Fin L → X) :
    runInterval P 0 L P.start x = P.finalState x := by
  have hfold : ∀ m (hm : m ≤ L),
      runInterval P 0 m P.start x =
        Fin.foldl m (fun s i => P.step (Fin.castLE hm i) s (x (Fin.castLE hm i))) P.start := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      have hm' : m < L := Nat.lt_of_succ_le hm
      rw [runInterval_succ_right P (Nat.zero_le m) hm', Fin.foldl_succ_last, ih hm'.le]
      rfl
  exact hfold L le_rfl

/-- The subprogram of `P` active only on `[a, b)`, starting at `s` and accepting `accept`. -/
@[expose] def subProgram (P : ReadOnceProgram L S X) (a b : ℕ) (s : S) (accept : S → Bool) :
    ReadOnceProgram L S X where
  start := s
  step i u c := if a ≤ i.val ∧ i.val < b then P.step i u c else u
  accept := accept

/-- The final state of `subProgram P a b s accept` is `runInterval P a b s x`. -/
theorem finalState_subProgram (P : ReadOnceProgram L S X) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ L)
    (s : S) (accept : S → Bool) (x : Fin L → X) :
    (subProgram P a b s accept).finalState x = runInterval P a b s x := by
  have hpref : ∀ m ≤ L, runInterval (subProgram P a b s accept) 0 m s x =
      if m ≤ a then s else if m ≤ b then runInterval P a m s x else runInterval P a b s x := by
    intro m hm
    induction m with
    | zero =>
      simp only [runInterval_self, Nat.zero_le, ↓reduceIte]
    | succ m ih =>
      have hm' : m < L := Nat.lt_of_succ_le hm
      rw [runInterval_succ_right _ (Nat.zero_le m) hm', ih hm'.le]
      dsimp only [subProgram]
      by_cases hma : m < a
      · have hnot : ¬ (a ≤ m ∧ m < b) := by omega
        rw [ite_eq_left (by omega : m ≤ a), ite_eq_left (by omega : m + 1 ≤ a), ite_eq_right hnot]
      · by_cases hmb : m < b
        · have hcond : a ≤ m ∧ m < b := ⟨by omega, hmb⟩
          have hnot1 : ¬ (m + 1 ≤ a) := by omega
          have hle1 : m + 1 ≤ b := by omega
          rw [ite_eq_right hnot1, ite_eq_left hle1, ite_eq_left hcond]
          by_cases heq : m = a
          · subst heq
            rw [ite_eq_left le_rfl, runInterval_succ_right P le_rfl hm', runInterval_self]
          · rw [ite_eq_right (by omega : ¬ m ≤ a), ite_eq_left (by omega : m ≤ b),
              runInterval_succ_right P (by omega) hm']
        · have hnot : ¬ (a ≤ m ∧ m < b) := by omega
          rw [ite_eq_right hnot, ite_eq_right (by omega : ¬ m + 1 ≤ a),
            ite_eq_right (by omega : ¬ m + 1 ≤ b)]
          by_cases heq : m = a
          · subst heq
            obtain rfl : m = b := by omega
            rw [ite_eq_left le_rfl, runInterval_self]
          · rw [ite_eq_right (by omega : ¬ m ≤ a)]
            by_cases heqb : m = b
            · subst heqb
              rw [ite_eq_left le_rfl]
            · rw [ite_eq_right (by omega : ¬ m ≤ b)]
  rw [← runInterval_zero_length]
  change runInterval (subProgram P a b s accept) 0 L s x = _
  rw [hpref L le_rfl]
  by_cases hLa : L ≤ a
  · obtain rfl : a = b := by omega
    rw [ite_eq_left hLa, runInterval_self]
  · rw [ite_eq_right hLa]
    by_cases hLb : L ≤ b
    · obtain rfl : b = L := by omega
      rw [ite_eq_left le_rfl]
    · rw [ite_eq_right hLb]

/-- The uniform one-step transition matrix of `P` at layer `i : Fin L`. -/
@[expose] noncomputable def stepMatrix [Fintype X] [DecidableEq S] (P : ReadOnceProgram L S X)
    (i : Fin L) : Matrix S S ℝ :=
  fun s t => 𝔼 c : X, if P.step i s c = t then (1 : ℝ) else 0

theorem stepMatrix_nonneg [Fintype X] [DecidableEq S] (P : ReadOnceProgram L S X)
    (i : Fin L) (s t : S) : 0 ≤ stepMatrix P i s t :=
  Finset.expect_nonneg fun _ _ => by split_ifs <;> norm_num

theorem sum_stepMatrix_eq_one [Fintype S] [DecidableEq S] [Fintype X] [Nonempty X]
    (P : ReadOnceProgram L S X) (i : Fin L) (s : S) :
    ∑ t, stepMatrix P i s t = 1 := by
  simp only [stepMatrix]
  rw [← Finset.expect_sum_comm]
  have hinner : ∀ c : X, ∑ t : S, (if P.step i s c = t then (1 : ℝ) else 0) = 1 := fun c => by
    rw [Finset.sum_eq_single (P.step i s c)]
    · simp only [↓reduceIte]
    · intro t _ ht; exact ite_eq_right (Ne.symm ht)
    · intro h; exact absurd (mem_univ _) h
  simp only [hinner, Fintype.expect_const]

/-- Under uniform `x : Fin L → X`, the transition probability of `P` on `[a, b)` equals
`Matrix.intervalProd (stepMatrix P) a b`. -/
theorem expect_runInterval_eq_intervalProd [Fintype S] [DecidableEq S] [Fintype X] [Nonempty X]
    (P : ReadOnceProgram L S X) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ L) (s t : S) :
    𝔼 x : Fin L → X, (if runInterval P a b s x = t then (1 : ℝ) else 0) =
      intervalProd (stepMatrix P) a b s t := by
  induction b generalizing t with
  | zero =>
    obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab
    simp only [runInterval_self, intervalProd_self, Matrix.one_apply, Fintype.expect_const]
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · simp only [runInterval_self, intervalProd_self, Matrix.one_apply, Fintype.expect_const]
    · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
      have hb' : b < L := Nat.lt_of_succ_le hb
      rw [intervalProd_succ_right (stepMatrix P) hab' hb', Matrix.mul_apply]
      let bi : Fin L := ⟨b, hb'⟩
      have hsplit :
          𝔼 x : Fin L → X, (if runInterval P a (b + 1) s x = t then (1 : ℝ) else 0) =
          ∑ u : S, 𝔼 x : Fin L → X,
            (if runInterval P a b s x = u then (1 : ℝ) else 0) *
              (if P.step bi u (x bi) = t then (1 : ℝ) else 0) := by
        rw [← Finset.expect_sum_comm]
        refine Finset.expect_congr rfl fun x _ => ?_
        rw [runInterval_succ_right P hab' hb']
        rw [Finset.sum_eq_single (runInterval P a b s x)]
        · simp only [↓reduceIte, one_mul, bi]
        · intro u _ hu; simp only [ite_eq_right (Ne.symm hu), zero_mul]
        · intro h; exact absurd (mem_univ _) h
      rw [hsplit]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← ih hab' hb'.le u]
      have hindep :
          𝔼 x : Fin L → X,
            (if runInterval P a b s x = u then (1 : ℝ) else 0) *
              (if P.step bi u (x bi) = t then (1 : ℝ) else 0) =
          𝔼 x : Fin L → X, 𝔼 c : X,
            (if runInterval P a b s (Function.update x bi c) = u then (1 : ℝ) else 0) *
              (if P.step bi u (Function.update x bi c bi) = t then (1 : ℝ) else 0) :=
        (Fintype.expect_expect_update (fun x =>
          (if runInterval P a b s x = u then (1 : ℝ) else 0) *
            (if P.step bi u (x bi) = t then (1 : ℝ) else 0)) bi).symm
      rw [hindep]
      have hcongr : ∀ x : Fin L → X, ∀ c : X,
          runInterval P a b s (Function.update x bi c) = runInterval P a b s x := fun x c =>
        runInterval_congr P s fun i _ hi =>
          Function.update_of_ne (fun h => by
            have := congrArg Fin.val h; dsimp only [bi] at this; omega) c x
      simp only [hcongr, Function.update_self, ← Finset.mul_expect]
      rw [← Finset.expect_mul]
      rfl

/-- The `(a, b)` interval transition matrix induced by a weighted PRG `W` on `P`. -/
@[expose] noncomputable def WeightedPRG.intervalMatrix {Ω : Type*} [Fintype Ω] [DecidableEq S]
    (W : WeightedPRG Ω X L) (P : ReadOnceProgram L S X) (a b : ℕ) : Matrix S S ℝ :=
  fun s t => W.expect fun x => if runInterval P a b s x = t then 1 else 0

/-- **Sharp `2 * δ` row-`ℓ₁` fooling of all subinterval transition matrices**: if `W` `δ`-fools
every `ReadOnceProgram L S X`, then for every `P : ReadOnceProgram L S X`, every `a ≤ b ≤ L`, and
every `s : S`, the row-`ℓ₁` error between `W.intervalMatrix P a b` and
`intervalProd (stepMatrix P) a b` is at most `2 * δ` (independent of `|S|`). -/
theorem WeightedPRG.sum_abs_intervalMatrix_sub_le {Ω : Type*} [Fintype Ω] [Fintype S]
    [DecidableEq S] [Fintype X] [Nonempty X]
    (W : WeightedPRG Ω X L) (P : ReadOnceProgram L S X) {δ : ℝ}
    (hW : ∀ Q : ReadOnceProgram L S X, W.FoolsProgram Q δ)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ L) (s : S) :
    ∑ t, |W.intervalMatrix P a b s t - intervalProd (stepMatrix P) a b s t| ≤ 2 * δ := by
  classical
  let diff : S → ℝ := fun t => W.intervalMatrix P a b s t - intervalProd (stepMatrix P) a b s t
  let posAcc : S → Bool := fun t => decide (0 ≤ diff t)
  let negAcc : S → Bool := fun t => decide (¬ 0 ≤ diff t)
  have hsum_acc : ∀ (acc : S → Bool),
      ∑ t ∈ Finset.univ.filter (fun t => acc t = true), diff t =
        W.evalExpect (subProgram P a b s acc) -
          𝔼 x : Fin L → X, (if (subProgram P a b s acc).eval x = true then (1 : ℝ) else 0) := by
    intro acc
    have hWacc : W.evalExpect (subProgram P a b s acc) =
        ∑ t ∈ Finset.univ.filter (fun t => acc t = true), W.intervalMatrix P a b s t := by
      simp only [WeightedPRG.evalExpect, WeightedPRG.expect, WeightedPRG.intervalMatrix]
      rw [← Finset.expect_sum_comm]
      refine Finset.expect_congr rfl fun z _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [ReadOnceProgram.eval, finalState_subProgram P hab hb]
      dsimp only [subProgram]
      by_cases hacc : acc (runInterval P a b s (W.gen z)) = true
      · simp only [hacc, ↓reduceIte]
        symm
        rw [Finset.sum_eq_single (runInterval P a b s (W.gen z))]
        · simp only [↓reduceIte]
        · intro t _ ht; exact ite_eq_right (Ne.symm ht)
        · intro hmem
          exact absurd (mem_filter.mpr ⟨mem_univ (runInterval P a b s (W.gen z)), hacc⟩) hmem
      · have hf : acc (runInterval P a b s (W.gen z)) = false := Bool.eq_false_iff.mpr hacc
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun t ht => ?_
        have hne : runInterval P a b s (W.gen z) ≠ t := fun h =>
          hacc (h ▸ (mem_filter.mp ht).2)
        exact ite_eq_right hne
    have hUacc :
        𝔼 x : Fin L → X, (if (subProgram P a b s acc).eval x = true then (1 : ℝ) else 0) =
        ∑ t ∈ Finset.univ.filter (fun t => acc t = true), intervalProd (stepMatrix P) a b s t := by
      have hrew : ∀ t, intervalProd (stepMatrix P) a b s t =
          𝔼 x : Fin L → X, (if runInterval P a b s x = t then (1 : ℝ) else 0) :=
        fun t => (expect_runInterval_eq_intervalProd P hab hb s t).symm
      simp_rw [hrew]
      rw [← Finset.expect_sum_comm]
      refine Finset.expect_congr rfl fun x _ => ?_
      rw [ReadOnceProgram.eval, finalState_subProgram P hab hb]
      dsimp only [subProgram]
      by_cases hacc : acc (runInterval P a b s x) = true
      · simp only [hacc, ↓reduceIte]
        symm
        rw [Finset.sum_eq_single (runInterval P a b s x)]
        · simp only [↓reduceIte]
        · intro t _ ht; exact ite_eq_right (Ne.symm ht)
        · intro hmem
          exact absurd (mem_filter.mpr ⟨mem_univ (runInterval P a b s x), hacc⟩) hmem
      · have hf : acc (runInterval P a b s x) = false := Bool.eq_false_iff.mpr hacc
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun t ht => ?_
        have hne : runInterval P a b s x ≠ t := fun h =>
          hacc (h ▸ (mem_filter.mp ht).2)
        exact ite_eq_right hne
    rw [hWacc, hUacc, Finset.sum_sub_distrib]
  have hpos : ∑ t ∈ Finset.univ.filter (fun t => posAcc t = true), diff t ≤ δ := by
    rw [hsum_acc posAcc]
    exact (le_abs_self _).trans (hW (subProgram P a b s posAcc))
  have hneg : -(∑ t ∈ Finset.univ.filter (fun t => negAcc t = true), diff t) ≤ δ := by
    rw [hsum_acc negAcc]
    exact (neg_le_abs _).trans (hW (subProgram P a b s negAcc))
  have hsplit : ∑ t : S, |diff t| =
      (∑ t ∈ Finset.univ.filter (fun t => posAcc t = true), diff t) +
        -(∑ t ∈ Finset.univ.filter (fun t => negAcc t = true), diff t) := by
    rw [← Finset.sum_neg_distrib,
      Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : 0 ≤ diff t
    · simp only [posAcc, negAcc, decide_eq_true_eq, h, not_true_eq_false, ↓reduceIte, add_zero,
        abs_of_nonneg h]
    · simp only [posAcc, negAcc, decide_eq_true_eq, h, not_false_eq_true, ↓reduceIte, zero_add,
        abs_of_neg (lt_of_not_ge h)]
  calc ∑ t, |diff t|
      = (∑ t ∈ Finset.univ.filter (fun t => posAcc t = true), diff t) +
          -(∑ t ∈ Finset.univ.filter (fun t => negAcc t = true), diff t) := hsplit
    _ ≤ δ + δ := add_le_add hpos hneg
    _ = 2 * δ := by ring

end ROBPIntervals

/-! ### Signed matrix-product INW expander mixing and Cayley expander towers -/

section SignedINW

/-- **Single-step signed matrix expander mixing**: for a `D`-regular rotation map `G` on `V`
and matrix families `A, B : V → Matrix S S ℝ` with uniform row-`ℓ₁` bounds `α, β ≥ 0`, the
expander-coupled product `𝔼 v, 𝔼 i, A v * B (G.neighbor v i)` differs from
`(𝔼 v, A v) * (𝔼 u, B u)` in row-`ℓ₁` norm by at most `G.spectralExpansion * √|S| * α * β`. -/
theorem sum_abs_expanderMatrixProd_sub_le {V D S : Type*} [Fintype V] [Nonempty V]
    [Fintype D] [Nonempty D] [Fintype S] (G : RotationMap V D) (A B : V → Matrix S S ℝ)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hA : ∀ v s, ∑ m, |A v s m| ≤ α) (hB : ∀ u m, ∑ t, |B u m t| ≤ β) (s : S) :
    ∑ t : S, |(𝔼 v : V, 𝔼 i : D, (A v * B (G.neighbor v i)) s t) -
        ∑ m : S, (𝔼 v : V, A v s m) * (𝔼 u : V, B u m t)| ≤
      G.spectralExpansion * √(Fintype.card S) * α * β := by
  classical
  let diff : S → ℝ := fun t =>
    (𝔼 v : V, 𝔼 i : D, (A v * B (G.neighbor v i)) s t) -
      ∑ m : S, (𝔼 v : V, A v s m) * (𝔼 u : V, B u m t)
  let φ : S → ℝ := fun t => if 0 ≤ diff t then 1 else -1
  have hφabs : ∀ t, |φ t| ≤ 1 := fun t => by
    dsimp only [φ]; split_ifs <;> norm_num
  have hsum_eq : ∑ t : S, |diff t| = ∑ t : S, diff t * φ t :=
    Finset.sum_congr rfl fun t _ => by
      dsimp only [φ]
      split_ifs with h
      · rw [mul_one, abs_of_nonneg h]
      · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]
  let f : S → V → ℝ := fun m v => A v s m
  let g : S → V → ℝ := fun m u => ∑ t : S, B u m t * φ t
  have hrewrite : ∑ t : S, diff t * φ t =
      ∑ m : S, ((𝔼 v : V, f m v * (G.walk ^ 1) (g m) v) - (𝔼 v : V, f m v) * (𝔼 u : V, g m u)) := by
    have h1 : ∑ t : S, (𝔼 v : V, 𝔼 i : D, (A v * B (G.neighbor v i)) s t) * φ t =
        ∑ m : S, 𝔼 v : V, f m v * (G.walk ^ 1) (g m) v := by
      have houter : ∀ t : S, (𝔼 v : V, 𝔼 i : D, (A v * B (G.neighbor v i)) s t) * φ t =
          𝔼 v : V, (𝔼 i : D, (A v * B (G.neighbor v i)) s t) * φ t := fun t =>
        Finset.expect_mul _ _ _
      have hinner : ∀ v : V,
          ∑ t : S, (𝔼 i : D, (A v * B (G.neighbor v i)) s t) * φ t =
            ∑ m : S, f m v * (G.walk ^ 1) (g m) v := fun v => by
        have hin : ∀ t : S, (𝔼 i : D, (A v * B (G.neighbor v i)) s t) * φ t =
            𝔼 i : D, (A v * B (G.neighbor v i)) s t * φ t := fun t =>
          Finset.expect_mul _ _ _
        have hstep : ∀ i : D,
            ∑ t : S, (A v * B (G.neighbor v i)) s t * φ t =
              ∑ m : S, f m v * g m (G.neighbor v i) := fun i => by
          have hm : ∀ t : S, (A v * B (G.neighbor v i)) s t * φ t =
              ∑ m : S, (A v s m * B (G.neighbor v i) m t) * φ t := fun t => by
            rw [Matrix.mul_apply, Finset.sum_mul]
          calc ∑ t : S, (A v * B (G.neighbor v i)) s t * φ t
              = ∑ t : S, ∑ m : S, (A v s m * B (G.neighbor v i) m t) * φ t :=
                Finset.sum_congr rfl fun t _ => hm t
            _ = ∑ m : S, ∑ t : S, (A v s m * B (G.neighbor v i) m t) * φ t := Finset.sum_comm
            _ = ∑ m : S, f m v * g m (G.neighbor v i) :=
                Finset.sum_congr rfl fun m _ => by
                  dsimp only [f, g]
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun t _ => mul_assoc _ _ _
        calc ∑ t : S, (𝔼 i : D, (A v * B (G.neighbor v i)) s t) * φ t
            = ∑ t : S, 𝔼 i : D, (A v * B (G.neighbor v i)) s t * φ t :=
              Finset.sum_congr rfl fun t _ => hin t
          _ = 𝔼 i : D, ∑ t : S, (A v * B (G.neighbor v i)) s t * φ t :=
              (Finset.expect_sum_comm _ _ _).symm
          _ = 𝔼 i : D, ∑ m : S, f m v * g m (G.neighbor v i) :=
              Finset.expect_congr rfl fun i _ => hstep i
          _ = ∑ m : S, 𝔼 i : D, f m v * g m (G.neighbor v i) := Finset.expect_sum_comm _ _ _
          _ = ∑ m : S, f m v * (G.walk ^ 1) (g m) v :=
              Finset.sum_congr rfl fun m _ => by
                rw [← Finset.mul_expect, pow_one, G.walk_apply]
      calc ∑ t : S, (𝔼 v : V, 𝔼 i : D, (A v * B (G.neighbor v i)) s t) * φ t
          = ∑ t : S, 𝔼 v : V, (𝔼 i : D, (A v * B (G.neighbor v i)) s t) * φ t :=
            Finset.sum_congr rfl fun t _ => houter t
        _ = 𝔼 v : V, ∑ t : S, (𝔼 i : D, (A v * B (G.neighbor v i)) s t) * φ t :=
            (Finset.expect_sum_comm _ _ _).symm
        _ = 𝔼 v : V, ∑ m : S, f m v * (G.walk ^ 1) (g m) v :=
            Finset.expect_congr rfl fun v _ => hinner v
        _ = ∑ m : S, 𝔼 v : V, f m v * (G.walk ^ 1) (g m) v := Finset.expect_sum_comm _ _ _
    have h2 : ∑ t : S, (∑ m : S, (𝔼 v : V, A v s m) * (𝔼 u : V, B u m t)) * φ t =
        ∑ m : S, (𝔼 v : V, f m v) * (𝔼 u : V, g m u) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      calc ∑ t : S, (𝔼 v : V, A v s m) * (𝔼 u : V, B u m t) * φ t
          = ∑ t : S, (𝔼 v : V, A v s m) * ((𝔼 u : V, B u m t) * φ t) :=
            Finset.sum_congr rfl fun t _ => mul_assoc _ _ _
        _ = (𝔼 v : V, A v s m) * ∑ t : S, (𝔼 u : V, B u m t) * φ t := (Finset.mul_sum ..).symm
        _ = (𝔼 v : V, f m v) * (𝔼 u : V, g m u) := by
            congr 1
            calc ∑ t : S, (𝔼 u : V, B u m t) * φ t
                = ∑ t : S, 𝔼 u : V, B u m t * φ t :=
                  Finset.sum_congr rfl fun t _ => Finset.expect_mul _ _ _
              _ = 𝔼 u : V, g m u := (Finset.expect_sum_comm _ _ _).symm
    have hsub : ∀ t : S, diff t * φ t =
        (𝔼 v : V, 𝔼 i : D, (A v * B (G.neighbor v i)) s t) * φ t -
          (∑ m : S, (𝔼 v : V, A v s m) * (𝔼 u : V, B u m t)) * φ t := fun t => sub_mul _ _ _
    simp_rw [hsub]
    rw [Finset.sum_sub_distrib, h1, h2, ← Finset.sum_sub_distrib]
  have hmix : ∀ m : S,
      |(𝔼 v : V, f m v * (G.walk ^ 1) (g m) v) - (𝔼 v : V, f m v) * (𝔼 u : V, g m u)| ≤
        G.spectralExpansion * √(𝔼 v : V, f m v ^ 2) * β := by
    intro m
    have hsq := G.sq_expect_mul_walk_pow_sub_le 1 (f m) (g m)
    have hvarf : 𝔼 v : V, f m v ^ 2 - (𝔼 v : V, f m v) ^ 2 ≤ 𝔼 v : V, f m v ^ 2 :=
      sub_le_self _ (sq_nonneg _)
    have hvarg : 𝔼 u : V, g m u ^ 2 - (𝔼 u : V, g m u) ^ 2 ≤ β ^ 2 := by
      refine (sub_le_self _ (sq_nonneg _)).trans ?_
      refine (Finset.expect_le_expect fun u _ => ?_).trans (by rw [Fintype.expect_const])
      have hg : |g m u| ≤ β := by
        calc |g m u|
            = |∑ t : S, B u m t * φ t| := rfl
          _ ≤ ∑ t : S, |B u m t * φ t| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ t : S, |B u m t| := Finset.sum_le_sum fun t _ => by
              rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hφabs t)
          _ ≤ β := hB u m
      exact sq_le_sq.mpr (by rw [abs_of_nonneg hβ]; exact hg)
    have hvarf_nn : 0 ≤ 𝔼 v : V, f m v ^ 2 - (𝔼 v : V, f m v) ^ 2 :=
      sub_nonneg.mpr (Finset.sq_expect_le_expect_sq Finset.univ (f m))
    have hlam_nn : 0 ≤ G.spectralExpansion := G.spectralExpansion_nonneg
    have hfsq_nn : 0 ≤ 𝔼 v : V, f m v ^ 2 := Finset.expect_nonneg fun _ _ => sq_nonneg _
    have hbound_sq :
        ((𝔼 v : V, f m v * (G.walk ^ 1) (g m) v) - (𝔼 v : V, f m v) * (𝔼 u : V, g m u)) ^ 2 ≤
          (G.spectralExpansion * √(𝔼 v : V, f m v ^ 2) * β) ^ 2 := by
      calc ((𝔼 v : V, f m v * (G.walk ^ 1) (g m) v) - (𝔼 v : V, f m v) * (𝔼 u : V, g m u)) ^ 2
          ≤ G.spectralExpansion ^ (2 * 1) * (𝔼 v : V, f m v ^ 2 - (𝔼 v : V, f m v) ^ 2) *
              (𝔼 u : V, g m u ^ 2 - (𝔼 u : V, g m u) ^ 2) := hsq
        _ ≤ G.spectralExpansion ^ 2 * (𝔼 v : V, f m v ^ 2) * β ^ 2 := by
            have h1 := mul_le_mul_of_nonneg_left hvarf (sq_nonneg G.spectralExpansion)
            have h2 := mul_le_mul_of_nonneg_left hvarg
              (mul_nonneg (sq_nonneg G.spectralExpansion) hvarf_nn)
            have h3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg β)
            simpa only [mul_one] using h2.trans h3
        _ = (G.spectralExpansion * √(𝔼 v : V, f m v ^ 2) * β) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hfsq_nn]
    exact abs_le_of_sq_le_sq hbound_sq (by positivity)
  have hcs : ∑ m : S, √(𝔼 v : V, f m v ^ 2) ≤ √(Fintype.card S) * α := by
    have hsum_sq : ∑ m : S, (𝔼 v : V, f m v ^ 2) ≤ α ^ 2 := by
      rw [← Finset.expect_sum_comm]
      refine (Finset.expect_le_expect fun v _ => ?_).trans (by rw [Fintype.expect_const])
      calc ∑ m : S, f m v ^ 2
          = ∑ m : S, |A v s m| ^ 2 := Finset.sum_congr rfl fun m _ => (sq_abs _).symm
        _ ≤ (∑ m : S, |A v s m|) ^ 2 :=
            Finset.sum_sq_le_sq_sum_of_nonneg fun m _ => abs_nonneg _
        _ ≤ α ^ 2 := sq_le_sq.mpr (by
            rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _), abs_of_nonneg hα]
            exact hA v s)
    have hcardS_pos : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨s⟩)
    have hcs_exp := Finset.sq_expect_le_expect_sq (Finset.univ : Finset S)
      (fun m => √(𝔼 v : V, f m v ^ 2))
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, div_pow] at hcs_exp
    have hsq_sum : (∑ m : S, √(𝔼 v : V, f m v ^ 2)) ^ 2 ≤
        (√(Fintype.card S) * α) ^ 2 := by
      have h1 : (∑ m : S, √(𝔼 v : V, f m v ^ 2)) ^ 2 ≤
          (Fintype.card S : ℝ) * ∑ m : S, (√(𝔼 v : V, f m v ^ 2)) ^ 2 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hcardS_pos) hcardS_pos] at hcs_exp
        have hmul : (∑ m : S, √(𝔼 v : V, f m v ^ 2)) ^ 2 * (Fintype.card S : ℝ) ≤
            (Fintype.card S : ℝ) * (∑ m : S, (√(𝔼 v : V, f m v ^ 2)) ^ 2) *
              (Fintype.card S : ℝ) := by
          linarith [show (∑ m : S, (√(𝔼 v : V, f m v ^ 2)) ^ 2) * (Fintype.card S : ℝ) ^ 2 =
            (Fintype.card S : ℝ) * (∑ m : S, (√(𝔼 v : V, f m v ^ 2)) ^ 2) *
              (Fintype.card S : ℝ) by ring]
        exact le_of_mul_le_mul_right hmul hcardS_pos
      calc (∑ m : S, √(𝔼 v : V, f m v ^ 2)) ^ 2
          ≤ (Fintype.card S : ℝ) * ∑ m : S, (√(𝔼 v : V, f m v ^ 2)) ^ 2 := h1
        _ = (Fintype.card S : ℝ) * ∑ m : S, 𝔼 v : V, f m v ^ 2 := by
            congr 1
            exact Finset.sum_congr rfl fun m _ =>
              Real.sq_sqrt (Finset.expect_nonneg fun _ _ => sq_nonneg _)
        _ ≤ (Fintype.card S : ℝ) * α ^ 2 := by gcongr
        _ = (√(Fintype.card S) * α) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact le_of_sq_le_sq hsq_sum (by positivity)
  have hlam_nn : 0 ≤ G.spectralExpansion := G.spectralExpansion_nonneg
  calc ∑ t : S, |diff t|
      = ∑ m : S, ((𝔼 v : V, f m v * (G.walk ^ 1) (g m) v) - (𝔼 v : V, f m v) * (𝔼 u : V, g m u)) :=
        hsum_eq.trans hrewrite
    _ ≤ ∑ m : S, |(𝔼 v : V, f m v * (G.walk ^ 1) (g m) v) - (𝔼 v : V, f m v) * (𝔼 u : V, g m u)| :=
        Finset.sum_le_sum fun m _ => le_abs_self _
    _ ≤ ∑ m : S, G.spectralExpansion * √(𝔼 v : V, f m v ^ 2) * β :=
        Finset.sum_le_sum fun m _ => hmix m
    _ = G.spectralExpansion * (∑ m : S, √(𝔼 v : V, f m v ^ 2)) * β := by
        rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ G.spectralExpansion * (√(Fintype.card S) * α) * β := by gcongr
    _ = G.spectralExpansion * √(Fintype.card S) * α * β := by ring

/-- Equivalence splitting a `BitString (a + b)` into `(BitString a, BitString b)`. -/
@[expose] def bitSplitEquiv (a b : ℕ) : BitString (a + b) ≃ BitString a × BitString b :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow (Fin a) (Fin b) Bool)

/-- Equivalence splitting `BitString (a + 2 * m)` into `BitString a × Fin (2 ^ (2 * m))`. -/
@[expose] def bitStepEquiv (a m : ℕ) : BitString (a + 2 * m) ≃ BitString a × Fin (2 ^ (2 * m)) :=
  (bitSplitEquiv a (2 * m)).trans (Equiv.prodCongr (Equiv.refl _) (BitString.equivFin (2 * m)))

/-- A `d`-level tower of Boolean-cube Cayley expanders starting at `n₀` bits, adding `2 * m`
edge-label bits per level. -/
abbrev CayleyTower (n₀ m d : ℕ) : Type :=
  (r : Fin d) → Fin (2 ^ (2 * m)) → BitString (n₀ + 2 * m * r.val)

/-- Drop the top level of a `(d + 1)`-level Cayley tower. -/
@[expose] def cayleyTowerInit {n₀ m d : ℕ} (T : CayleyTower n₀ m (d + 1)) :
    CayleyTower n₀ m d :=
  fun r => T r.castSucc

/-- Evaluate a `d`-level Cayley expander tower on a seed `v : BitString (n₀ + 2 * m * d)` to
produce `2 ^ d` seeds in `BitString n₀`, using the INW recursive splitting. -/
@[expose] def cayleyTowerEval {n₀ m : ℕ} :
    ∀ {d : ℕ}, CayleyTower n₀ m d → BitString (n₀ + 2 * m * d) → Fin (2 ^ d) → BitString n₀
  | 0, _, v, _ => v
  | d + 1, T, v, q =>
    let p := bitStepEquiv (n₀ + 2 * m * d) m
      (v ∘ finCongr (show n₀ + 2 * m * d + 2 * m = n₀ + 2 * m * (d + 1) by ring))
    let G := cubeCayley (T (Fin.last d))
    if hq : q.val < 2 ^ d then
      cayleyTowerEval (cayleyTowerInit T) p.fst ⟨q.val, hq⟩
    else
      cayleyTowerEval (cayleyTowerInit T) (G.neighbor p.fst p.snd)
        ⟨q.val - 2 ^ d, by
          have hqlt : q.val < 2 ^ (d + 1) := q.isLt
          have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := pow_succ' 2 d
          omega⟩

/-- Ordered matrix product `∏ q < n, F q` over `Fin n`, defined left-to-right by recursion. -/
@[expose] def finMatProd {S : Type*} [Fintype S] [DecidableEq S] :
    ∀ {n : ℕ}, (Fin n → Matrix S S ℝ) → Matrix S S ℝ
  | 0, _ => 1
  | _ + 1, F => finMatProd (fun i => F i.castSucc) * F (Fin.last _)

theorem finMatProd_zero {S : Type*} [Fintype S] [DecidableEq S]
    (F : Fin 0 → Matrix S S ℝ) : finMatProd F = 1 := rfl

theorem finMatProd_succ {S : Type*} [Fintype S] [DecidableEq S] {n : ℕ}
    (F : Fin (n + 1) → Matrix S S ℝ) :
    finMatProd F = finMatProd (fun i : Fin n => F i.castSucc) * F (Fin.last n) := rfl

theorem finMatProd_congr {S : Type*} [Fintype S] [DecidableEq S] {a b : ℕ} (h : a = b)
    (F : Fin a → Matrix S S ℝ) (G : Fin b → Matrix S S ℝ)
    (hFG : ∀ i : Fin a, F i = G ⟨i.val, h ▸ i.isLt⟩) :
    finMatProd F = finMatProd G := by
  subst h
  congr 1; funext i; exact hFG i

theorem finMatProd_append {S : Type*} [Fintype S] [DecidableEq S] {a b : ℕ}
    (F : Fin (a + b) → Matrix S S ℝ) :
    finMatProd F =
      finMatProd (fun i : Fin a => F ⟨i.val, by omega⟩) *
        finMatProd (fun j : Fin b => F ⟨a + j.val, by omega⟩) := by
  induction b with
  | zero =>
    rw [finMatProd_zero, mul_one]
    exact finMatProd_congr rfl _ _ fun _ => rfl
  | succ b ih =>
    rw [finMatProd_succ, finMatProd_succ (fun j : Fin (b + 1) => F ⟨a + j.val, by omega⟩),
      ← Matrix.mul_assoc]
    congr 1
    exact ih (fun i : Fin (a + b) => F i.castSucc)

private theorem abs_expect_le {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) :
    |𝔼 z : Ω, f z| ≤ 𝔼 z : Ω, |f z| := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, abs_div,
    show |(Fintype.card Ω : ℝ)| = Fintype.card Ω from abs_of_nonneg (Nat.cast_nonneg _)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

private theorem prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, le_refl]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (mem_insert_of_mem hi)
    have hprod := ih (fun i hi => hf i (mem_insert_of_mem hi))
      (fun i hi => hfg i (mem_insert_of_mem hi))
    exact mul_le_mul hga hprod hfs (hfa.trans hga)

/-- Entrywise uniform expectation of a matrix family. -/
@[expose] noncomputable def expectMatrix {Ω S : Type*} [Fintype Ω]
    (M : Ω → Matrix S S ℝ) : Matrix S S ℝ :=
  Matrix.of fun x y => 𝔼 z : Ω, M z x y

theorem expectMatrix_apply {Ω S : Type*} [Fintype Ω] (M : Ω → Matrix S S ℝ) (x y : S) :
    expectMatrix M x y = 𝔼 z : Ω, M z x y := rfl

theorem sum_abs_finMatProd_le {S : Type*} [Fintype S] [DecidableEq S] {n : ℕ}
    (F : Fin n → Matrix S S ℝ) (α : Fin n → ℝ)
    (hα : ∀ i, 0 ≤ α i) (hF : ∀ i s, ∑ t, |F i s t| ≤ α i) (s : S) :
    ∑ t, |finMatProd F s t| ≤ ∏ i : Fin n, α i := by
  induction n generalizing s with
  | zero =>
    rw [finMatProd_zero, Fintype.prod_empty]
    simp only [Matrix.one_apply]
    rw [Finset.sum_eq_single s]
    · simp only [↓reduceIte, abs_one, le_refl]
    · intro t _ hts; rw [ite_eq_right (Ne.symm hts), abs_zero]
    · intro hs; exact absurd (mem_univ s) hs
  | succ n ih =>
    rw [finMatProd_succ, Fin.prod_univ_castSucc]
    exact sum_abs_mul_le (hα (Fin.last n))
      (ih (fun i => F i.castSucc) (fun i => α i.castSucc)
        (fun i => hα i.castSucc) (fun i => hF i.castSucc))
      (hF (Fin.last n)) s

/-- **Recursive `d`-level signed matrix-product INW bound**: if every level of
`T : CayleyTower n₀ m d` has `cubeCayley` spectral expansion at most `lam` (`0 ≤ lam`), and
`F : Fin (2 ^ d) → BitString n₀ → Matrix S S ℝ` satisfies row-`ℓ₁` norm `≤ α q` pointwise, then
the average over `v` of `∏ q, F q (cayleyTowerEval T v q)` differs from `∏ q, 𝔼 u, F q u` in
row-`ℓ₁` norm by at most `(2 ^ d - 1) * lam * √|S| * ∏ q, α q`. -/
theorem sum_abs_cayleyTowerProd_sub_le {S : Type*} [Fintype S] [DecidableEq S]
    {n₀ m d : ℕ} (T : CayleyTower n₀ m d) {lam : ℝ} (hlam_nn : 0 ≤ lam)
    (hT : ∀ r : Fin d, (cubeCayley (T r)).spectralExpansion ≤ lam)
    (F : Fin (2 ^ d) → BitString n₀ → Matrix S S ℝ) (α : Fin (2 ^ d) → ℝ)
    (hα : ∀ q, 0 ≤ α q) (hF : ∀ q u s, ∑ t, |F q u s t| ≤ α q) (s : S) :
    ∑ t : S, |(𝔼 v : BitString (n₀ + 2 * m * d),
        finMatProd (fun q => F q (cayleyTowerEval T v q)) s t) -
        finMatProd (fun q => expectMatrix (F q)) s t| ≤
      ((2 : ℝ) ^ d - 1) * lam * √(Fintype.card S) * ∏ q : Fin (2 ^ d), α q := by
  induction d generalizing s with
  | zero =>
    have hzero : ∀ t : S,
        (𝔼 v : BitString (n₀ + 2 * m * 0),
          finMatProd (fun q : Fin (2 ^ 0) => F q (cayleyTowerEval T v q)) s t) =
        finMatProd (fun q : Fin (2 ^ 0) => expectMatrix (F q)) s t := by
      intro t
      have h1 : ∀ v : BitString n₀,
          finMatProd (fun q : Fin 1 => F q v) s t = F 0 v s t := fun v => by
        rw [finMatProd_succ, finMatProd_zero, Matrix.one_mul]; rfl
      have h2 : finMatProd (fun q : Fin 1 => expectMatrix (F q)) s t =
          𝔼 u : BitString n₀, F 0 u s t := by
        rw [finMatProd_succ, finMatProd_zero, Matrix.one_mul]; rfl
      change (𝔼 v : BitString n₀, finMatProd (fun q : Fin 1 => F q v) s t) =
        finMatProd (fun q : Fin 1 => expectMatrix (F q)) s t
      rw [h2]
      exact Finset.expect_congr rfl fun v _ => h1 v
    simp only [hzero, sub_self, abs_zero, sum_const_zero, pow_zero, zero_mul, le_refl]
  | succ d ih =>
    let eShift : BitString (n₀ + 2 * m * (d + 1)) ≃
        BitString (n₀ + 2 * m * d) × Fin (2 ^ (2 * m)) :=
      (Equiv.arrowCongr (finCongr (show n₀ + 2 * m * d + 2 * m = n₀ + 2 * m * (d + 1) by ring)).symm
        (Equiv.refl Bool)).trans (bitStepEquiv (n₀ + 2 * m * d) m)
    let T' := cayleyTowerInit T
    let G := cubeCayley (T (Fin.last d))
    let FL : Fin (2 ^ d) → BitString n₀ → Matrix S S ℝ :=
      fun q => F ⟨q.val, by have := q.isLt; have := pow_succ' 2 d; omega⟩
    let FR : Fin (2 ^ d) → BitString n₀ → Matrix S S ℝ :=
      fun q => F ⟨2 ^ d + q.val, by have := q.isLt; have := pow_succ' 2 d; omega⟩
    let αL : Fin (2 ^ d) → ℝ := fun q => α ⟨q.val, by have := q.isLt; have := pow_succ' 2 d; omega⟩
    let αR : Fin (2 ^ d) → ℝ :=
      fun q => α ⟨2 ^ d + q.val, by have := q.isLt; have := pow_succ' 2 d; omega⟩
    let A : BitString (n₀ + 2 * m * d) → Matrix S S ℝ :=
      fun u => finMatProd fun q => FL q (cayleyTowerEval T' u q)
    let B : BitString (n₀ + 2 * m * d) → Matrix S S ℝ :=
      fun u => finMatProd fun q => FR q (cayleyTowerEval T' u q)
    let MA : Matrix S S ℝ := expectMatrix A
    let MB : Matrix S S ℝ := expectMatrix B
    let PL : Matrix S S ℝ := finMatProd fun q => expectMatrix (FL q)
    let PR : Matrix S S ℝ := finMatProd fun q => expectMatrix (FR q)
    have hprod_split : ∀ (H : Fin (2 ^ (d + 1)) → Matrix S S ℝ),
        finMatProd H =
          finMatProd (fun q : Fin (2 ^ d) =>
              H ⟨q.val, by have := q.isLt; have := pow_succ' 2 d; omega⟩) *
            finMatProd (fun q : Fin (2 ^ d) =>
              H ⟨2 ^ d + q.val, by have := q.isLt; have := pow_succ' 2 d; omega⟩) := by
      intro H
      have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ', two_mul]
      let H' : Fin (2 ^ d + 2 ^ d) → Matrix S S ℝ := fun i => H (finCongr h2.symm i)
      rw [finMatProd_congr h2 H H' fun _ => rfl, finMatProd_append H']
      rfl
    have hprod_α : ∏ q : Fin (2 ^ (d + 1)), α q =
        (∏ q : Fin (2 ^ d), αL q) * (∏ q : Fin (2 ^ d), αR q) := by
      have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ', two_mul]
      rw [Fintype.prod_equiv (finCongr h2) (fun q => α q)
        (fun q => α ((finCongr h2).symm q)) (fun q => congrArg α (Equiv.symm_apply_apply _ q).symm),
        Fin.prod_univ_add]
      rfl
    have hPA : ∀ u x, ∑ y, |A u x y| ≤ ∏ q, αL q := fun u x =>
      sum_abs_finMatProd_le _ αL (fun q => hα _) (fun q => hF _ _) x
    have hPB : ∀ u x, ∑ y, |B u x y| ≤ ∏ q, αR q := fun u x =>
      sum_abs_finMatProd_le _ αR (fun q => hα _) (fun q => hF _ _) x
    have hαL_nn : 0 ≤ ∏ q, αL q := Finset.prod_nonneg fun q _ => hα _
    have hαR_nn : 0 ≤ ∏ q, αR q := Finset.prod_nonneg fun q _ => hα _
    have hMB_norm : ∀ x, ∑ y, |MB x y| ≤ ∏ q, αR q := fun x =>
      calc ∑ y, |𝔼 u, B u x y|
          ≤ ∑ y, 𝔼 u, |B u x y| := Finset.sum_le_sum fun y _ => abs_expect_le _
        _ = 𝔼 u, ∑ y, |B u x y| := (Finset.expect_sum_comm _ _ _).symm
        _ ≤ 𝔼 _u, ∏ q, αR q := Finset.expect_le_expect fun u _ => hPB u x
        _ = ∏ q, αR q := Fintype.expect_const _
    have hPL_norm : ∀ x, ∑ y, |PL x y| ≤ ∏ q, αL q := fun x =>
      sum_abs_finMatProd_le _ αL (fun q => hα _) (fun q x' =>
        calc ∑ y, |𝔼 u, FL q u x' y|
            ≤ ∑ y, 𝔼 u, |FL q u x' y| := Finset.sum_le_sum fun y _ => abs_expect_le _
          _ = 𝔼 u, ∑ y, |FL q u x' y| := (Finset.expect_sum_comm _ _ _).symm
          _ ≤ 𝔼 _u, αL q := Finset.expect_le_expect fun u _ => hF _ u x'
          _ = αL q := Fintype.expect_const _) x
    have hihL : ∀ x, ∑ y, |(MA - PL) x y| ≤
        ((2 : ℝ) ^ d - 1) * lam * √(Fintype.card S) * ∏ q, αL q := fun x =>
      ih T' (fun r => hT r.castSucc) FL αL (fun q => hα _) (fun q => hF _) x
    have hihR : ∀ x, ∑ y, |(MB - PR) x y| ≤
        ((2 : ℝ) ^ d - 1) * lam * √(Fintype.card S) * ∏ q, αR q := fun x =>
      ih T' (fun r => hT r.castSucc) FR αR (fun q => hα _) (fun q => hF _) x
    have hexp_eq : ∀ t : S,
        (𝔼 v : BitString (n₀ + 2 * m * (d + 1)),
          finMatProd (fun q => F q (cayleyTowerEval T v q)) s t) =
        𝔼 u : BitString (n₀ + 2 * m * d), 𝔼 i : Fin (2 ^ (2 * m)),
          (A u * B (G.neighbor u i)) s t := by
      intro t
      rw [Fintype.expect_equiv eShift
        (fun v => finMatProd (fun q => F q (cayleyTowerEval T v q)) s t)
        (fun p => (A p.fst * B (G.neighbor p.fst p.snd)) s t)
        (fun v => by
          rw [hprod_split]
          have hL_eq :
              finMatProd (fun q : Fin (2 ^ d) =>
                F ⟨q.val, by have := q.isLt; have := pow_succ' 2 d; omega⟩
                  (cayleyTowerEval T v ⟨q.val, by have := q.isLt; have := pow_succ' 2 d; omega⟩)) =
              A (eShift v).fst := by
            refine finMatProd_congr rfl _ _ fun q => ?_
            dsimp only [FL, cayleyTowerEval, eShift, T', G]
            rw [dite_eq_left q.isLt]
            rfl
          have hR_eq :
              finMatProd (fun q : Fin (2 ^ d) =>
                F ⟨2 ^ d + q.val, by have := q.isLt; have := pow_succ' 2 d; omega⟩
                  (cayleyTowerEval T v
                    ⟨2 ^ d + q.val, by have := q.isLt; have := pow_succ' 2 d; omega⟩)) =
              B (G.neighbor (eShift v).fst (eShift v).snd) := by
            refine finMatProd_congr rfl _ _ fun q => ?_
            dsimp only [FR, cayleyTowerEval, eShift, T', G]
            have hnot : ¬ (2 ^ d + q.val < 2 ^ d) := by omega
            rw [dite_eq_right hnot]
            have hsub : (⟨2 ^ d + q.val - 2 ^ d, by
              have hqlt : 2 ^ d + q.val < 2 ^ (d + 1) := by
                have := q.isLt; have := pow_succ' 2 d; omega
              have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := pow_succ' 2 d
              omega⟩ : Fin (2 ^ d)) = q := Fin.ext (by dsimp only; omega)
            rw [hsub]
            rfl
          rw [hL_eq, hR_eq])]
      exact Fintype.expect_prod_type _
    have htrue_eq : ∀ t : S,
        finMatProd (fun q => expectMatrix (F q)) s t =
          (PL * PR) s t := fun t => by
      rw [hprod_split]
    have hmix_step :
        ∑ t : S, |(𝔼 u : BitString (n₀ + 2 * m * d), 𝔼 i : Fin (2 ^ (2 * m)),
          (A u * B (G.neighbor u i)) s t) - (MA * MB) s t| ≤
        lam * √(Fintype.card S) * (∏ q, αL q) * (∏ q, αR q) := by
      refine (sum_abs_expanderMatrixProd_sub_le G A B hαL_nn hαR_nn hPA hPB s).trans ?_
      have hG : G.spectralExpansion ≤ lam := hT (Fin.last d)
      gcongr
    have hterm2 : ∑ t : S, |((MA - PL) * MB) s t| ≤
        ((2 : ℝ) ^ d - 1) * lam * √(Fintype.card S) * (∏ q, αL q) * (∏ q, αR q) :=
      sum_abs_mul_le hαR_nn hihL hMB_norm s
    have hterm3 : ∑ t : S, |(PL * (MB - PR)) s t| ≤
        (∏ q, αL q) * (((2 : ℝ) ^ d - 1) * lam * √(Fintype.card S) * ∏ q, αR q) := by
      have hnn : 0 ≤ ((2 : ℝ) ^ d - 1) * lam * √(Fintype.card S) * ∏ q, αR q := by
        have h1 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ one_le_two
        have h2 : 0 ≤ (2 : ℝ) ^ d - 1 := sub_nonneg.mpr h1
        positivity
      exact sum_abs_mul_le hnn hPL_norm hihR s
    calc ∑ t : S, |(𝔼 v : BitString (n₀ + 2 * m * (d + 1)),
            finMatProd (fun q => F q (cayleyTowerEval T v q)) s t) -
            finMatProd (fun q => expectMatrix (F q)) s t|
        = ∑ t : S, |(𝔼 u, 𝔼 i, (A u * B (G.neighbor u i)) s t) - (PL * PR) s t| :=
          Finset.sum_congr rfl fun t _ => by rw [hexp_eq t, htrue_eq t]
      _ ≤ ∑ t : S, (|(𝔼 u, 𝔼 i, (A u * B (G.neighbor u i)) s t) - (MA * MB) s t| +
            |((MA - PL) * MB) s t| + |(PL * (MB - PR)) s t|) :=
          Finset.sum_le_sum fun t _ => by
            have hdecomp :
                (𝔼 u, 𝔼 i, (A u * B (G.neighbor u i)) s t) - (PL * PR) s t =
                ((𝔼 u, 𝔼 i, (A u * B (G.neighbor u i)) s t) - (MA * MB) s t) +
                  ((MA - PL) * MB) s t + (PL * (MB - PR)) s t := by
              have hmat : MA * MB - PL * PR = (MA - PL) * MB + PL * (MB - PR) := by
                rw [sub_mul, mul_sub]; abel
              have hval := congrArg (fun X : Matrix S S ℝ => X s t) hmat
              simp only [Matrix.sub_apply, Matrix.add_apply] at hval
              linarith
            rw [hdecomp]
            exact (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
      _ = (∑ t : S, |(𝔼 u, 𝔼 i, (A u * B (G.neighbor u i)) s t) - (MA * MB) s t|) +
            (∑ t : S, |((MA - PL) * MB) s t|) + (∑ t : S, |(PL * (MB - PR)) s t|) := by
          simp only [Finset.sum_add_distrib]
      _ ≤ lam * √(Fintype.card S) * (∏ q, αL q) * (∏ q, αR q) +
            ((2 : ℝ) ^ d - 1) * lam * √(Fintype.card S) * (∏ q, αL q) * (∏ q, αR q) +
            (∏ q, αL q) * (((2 : ℝ) ^ d - 1) * lam * √(Fintype.card S) * ∏ q, αR q) :=
          add_le_add (add_le_add hmix_step hterm2) hterm3
      _ = ((2 : ℝ) ^ (d + 1) - 1) * lam * √(Fintype.card S) * ∏ q : Fin (2 ^ (d + 1)), α q := by
          rw [hprod_α, pow_succ']; ring

/-- **Unconditional existence of a small-bias `CayleyTower`**: for any `n₀, d` and `m ≥ 1`, there
exists a `d`-level Boolean-cube Cayley expander tower with `2 * m` edge bits per level whose
spectral expansion at every level is at most `(n₀ + 2 * m * d : ℝ) / 2 ^ m`. -/
theorem exists_cayleyTower (n₀ d : ℕ) {m : ℕ} (hm : m ≠ 0) :
    ∃ T : CayleyTower n₀ m d,
      ∀ r : Fin d, (cubeCayley (T r)).spectralExpansion ≤ (n₀ + 2 * m * d : ℝ) / 2 ^ m := by
  have hex : ∀ r : Fin d, ∃ s : Fin (2 ^ (2 * m)) → BitString (n₀ + 2 * m * r.val),
      (cubeCayley s).spectralExpansion ≤ (n₀ + 2 * m * d : ℝ) / 2 ^ m := by
    intro r
    obtain ⟨g, hg⟩ := exists_isSmallBias_uniformOfFintype_map (n₀ + 2 * m * r.val) hm
    let s : Fin (2 ^ (2 * m)) → BitString (n₀ + 2 * m * r.val) :=
      g ∘ (BitString.equivFin (2 * m)).symm
    have hs : IsSmallBias (((n₀ + 2 * m * r.val - 1 : ℕ) : ℝ) / 2 ^ m)
        ((PMF.uniformOfFintype (Fin (2 ^ (2 * m)))).map s) := by
      intro S hS
      have h := hg S hS
      rw [Cslib.BitString.bias_uniformOfFintype_map] at h ⊢
      have heqv := Fintype.expect_equiv (BitString.equivFin (2 * m)).symm
        (fun i => chi ℝ S (s i)) (fun x => chi ℝ S (g x)) fun _ => rfl
      rw [heqv]
      exact h
    refine ⟨s, (spectralExpansion_cubeCayley_le s (by positivity) hs).trans ?_⟩
    have hmul : 2 * m * r.val ≤ 2 * m * d := Nat.mul_le_mul_left _ r.isLt.le
    have hle : n₀ + 2 * m * r.val - 1 ≤ n₀ + 2 * m * d := by omega
    have hcast : ((n₀ + 2 * m * r.val - 1 : ℕ) : ℝ) ≤ (n₀ + 2 * m * d : ℝ) := by
      exact_mod_cast hle
    exact div_le_div_of_nonneg_right hcast (by positivity)
  choose T hT using hex
  exact ⟨T, hT⟩

end SignedINW

/-! ### Richardson–INW weighted pseudorandom generator construction -/

section RichardsonWPRG

/-- Unpack a single-interval block seed `z : BitString (s₀ + 2)` into
`(baseSeed : BitString s₀, coin : Bool, sign : Bool)`. -/
@[expose] def blockSeedEquiv (s₀ : ℕ) : BitString (s₀ + 2) ≃ BitString s₀ × Bool × Bool :=
  (bitSplitEquiv s₀ 2).trans
    (Equiv.prodCongr (Equiv.refl _)
      { toFun := fun b => (b 0, b 1)
        invFun := fun p i => if i = 0 then p.fst else p.snd
        left_inv := fun b => funext fun i => by fin_cases i <;> rfl
        right_inv := fun p => by
          have h10 : (1 : Fin 2) ≠ 0 := by decide
          simp only [↓reduceIte, ite_eq_right h10] })

/-- Left and right endpoints of the `j + 1` contiguous intervals defined by `f : CutTuple L j`.
Index `0` is `0`, index `r + 1` (`r < j`) is `f r`, and index `j + 1` is `L`. -/
@[expose] def cutEndpoint {L j : ℕ} (f : CutTuple L j) (r : Fin (j + 2)) : Fin (L + 1) :=
  if h0 : r.val = 0 then 0
  else if hj : r.val ≤ j then
    ⟨(f.val ⟨r.val - 1, by omega⟩).val,
      (f.val ⟨r.val - 1, by omega⟩).isLt.trans (Nat.lt_succ_self L)⟩
  else Fin.last L

theorem cutEndpoint_zero {L j : ℕ} (f : CutTuple L j) : cutEndpoint f 0 = 0 := by
  simp only [cutEndpoint, Fin.val_zero, ↓reduceDIte]

theorem cutEndpoint_last {L j : ℕ} (f : CutTuple L j) :
    cutEndpoint f (Fin.last (j + 1)) = Fin.last L := by
  simp only [cutEndpoint, Fin.val_last]
  rw [dite_eq_right (by omega), dite_eq_right (by omega)]

theorem cutEndpoint_succ_le_succ {L j : ℕ} (f : CutTuple L j) (r : Fin (j + 1)) :
    (cutEndpoint f r.castSucc).val ≤ (cutEndpoint f r.succ).val := by
  unfold cutEndpoint
  simp only [Fin.val_castSucc, Fin.val_succ]
  by_cases h0 : r.val = 0
  · simp only [h0, ↓reduceDIte, Fin.val_zero, Nat.zero_le]
  · have hr1 : r.val + 1 ≠ 0 := by omega
    rw [dite_eq_right h0, dite_eq_right hr1]
    have hle : r.val ≤ j := Nat.lt_succ_iff.mp r.isLt
    rw [dite_eq_left hle]
    by_cases hlt : r.val + 1 ≤ j
    · rw [dite_eq_left hlt]
      exact (f.property (show (⟨r.val - 1, by omega⟩ : Fin j) < ⟨r.val, by omega⟩ by
        simp only [Fin.lt_def]; omega)).le
    · rw [dite_eq_right hlt]
      exact (f.val ⟨r.val - 1, by omega⟩).isLt.le

theorem cutEndpoint_lt_of_pos {L j : ℕ} (f : CutTuple L j) (r : Fin (j + 1)) (hr : 0 < r.val) :
    (cutEndpoint f r.castSucc).val < (cutEndpoint f r.succ).val := by
  unfold cutEndpoint
  simp only [Fin.val_castSucc, Fin.val_succ]
  have h0 : r.val ≠ 0 := by omega
  have hr1 : r.val + 1 ≠ 0 := by omega
  have hle : r.val ≤ j := Nat.lt_succ_iff.mp r.isLt
  rw [dite_eq_right h0, dite_eq_right hr1, dite_eq_left hle]
  by_cases hlt : r.val + 1 ≤ j
  · rw [dite_eq_left hlt]
    exact f.property (show (⟨r.val - 1, by omega⟩ : Fin j) < ⟨r.val, by omega⟩ by
      simp only [Fin.lt_def]; omega)
  · rw [dite_eq_right hlt]
    exact (f.val ⟨r.val - 1, by omega⟩).isLt

/-- Unique interval index `r ∈ Fin (j + 1)` containing coordinate `i : Fin L`: the count of
cutpoints `f q ≤ i`. -/
@[expose] def cutIntervalIdx {L j : ℕ} (f : CutTuple L j) (i : Fin L) : Fin (j + 1) :=
  ⟨#(Finset.univ.filter fun q : Fin j => f.val q ≤ i),
    Nat.lt_succ_of_le
      ((Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_fin]))⟩

theorem cutIntervalIdx_eq_of_mem {L j : ℕ} (f : CutTuple L j) (r : Fin (j + 1)) (i : Fin L)
    (hlo : (cutEndpoint f r.castSucc).val ≤ i.val) (hhi : i.val < (cutEndpoint f r.succ).val) :
    cutIntervalIdx f i = r := by
  apply Fin.ext
  change #(Finset.univ.filter fun q : Fin j => f.val q ≤ i) = r.val
  have hset : Finset.univ.filter (fun q : Fin j => f.val q ≤ i) =
      Finset.univ.filter (fun q : Fin j => q.val < r.val) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hqi
      by_contra hge
      have hge' : r.val ≤ q.val := not_lt.mp hge
      have hrj : r.val < j := lt_of_le_of_lt hge' q.isLt
      have hhi' : i.val < (f.val ⟨r.val, hrj⟩).val := by
        have hstep : cutEndpoint f r.succ =
            ⟨(f.val ⟨r.val, hrj⟩).val, (f.val ⟨r.val, hrj⟩).isLt.trans (Nat.lt_succ_self L)⟩ := by
          unfold cutEndpoint
          have h1 : (r.succ : Fin (j + 2)).val ≠ 0 := by simp only [Fin.val_succ]; omega
          have h2 : (r.succ : Fin (j + 2)).val ≤ j := by simp only [Fin.val_succ]; omega
          rw [dite_eq_right h1, dite_eq_left h2]
          ext; simp only [Fin.val_succ, Nat.add_sub_cancel]
        rw [hstep] at hhi; exact hhi
      have hle : (f.val ⟨r.val, hrj⟩).val ≤ (f.val q).val := by
        rcases Nat.eq_or_lt_of_le hge' with heq | hlt
        · have : (⟨r.val, hrj⟩ : Fin j) = q := Fin.ext heq
          rw [this]
        · exact (f.property (show (⟨r.val, hrj⟩ : Fin j) < q from hlt)).le
      have : (f.val q).val ≤ i.val := hqi
      omega
    · intro hqr
      have hrpos : 0 < r.val := (Nat.zero_le _).trans_lt hqr
      have hlo' : (f.val ⟨r.val - 1, by omega⟩).val ≤ i.val := by
        have hstep : cutEndpoint f r.castSucc =
            ⟨(f.val ⟨r.val - 1, by omega⟩).val,
              (f.val ⟨r.val - 1, by omega⟩).isLt.trans (Nat.lt_succ_self L)⟩ := by
          unfold cutEndpoint
          have h1 : (r.castSucc : Fin (j + 2)).val ≠ 0 := by simp only [Fin.val_castSucc]; omega
          have h2 : (r.castSucc : Fin (j + 2)).val ≤ j := by
            simp only [Fin.val_castSucc]; exact Nat.lt_succ_iff.mp r.isLt
          rw [dite_eq_right h1, dite_eq_left h2]
          ext; rfl
        rw [hstep] at hlo; exact hlo
      have hle : (f.val q).val ≤ (f.val ⟨r.val - 1, by omega⟩).val := by
        rcases Nat.eq_or_lt_of_le (Nat.le_sub_one_of_lt hqr) with heq | hlt
        · have : q = ⟨r.val - 1, by omega⟩ := Fin.ext heq
          rw [this]
        · exact (f.property (show q < ⟨r.val - 1, by omega⟩ from hlt)).le
      exact le_trans hle hlo'
  rw [hset]
  have hrj : r.val ≤ j := Nat.lt_succ_iff.mp r.isLt
  have heqv : {q : Fin j // q.val < r.val} ≃ Fin r.val :=
    { toFun := fun q => ⟨q.val.val, q.property⟩
      invFun := fun i => ⟨⟨i.val, i.isLt.trans_le hrj⟩, i.isLt⟩
      left_inv := fun q => by ext; rfl
      right_inv := fun i => by ext; rfl }
  rw [← Fintype.card_coe]
  have hcoe : ↥(Finset.univ.filter fun q : Fin j => q.val < r.val) ≃
      {q : Fin j // q.val < r.val} :=
    { toFun := fun q => ⟨q.val, (Finset.mem_filter.mp q.property).2⟩
      invFun := fun q => ⟨q.val, Finset.mem_filter.mpr ⟨mem_univ _, q.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr (hcoe.trans heqv), Fintype.card_fin]

/-- Single-interval bit output of the Richardson block generator on `[a, b)` for block seed `z`.
At `r = 0`, outputs `base.gen y`. At `r > 0` (so `a < b`), if `sign = true` outputs `coin` at
position `a` and `base.gen y` on `(a, b)`; if `sign = false`, outputs `base.gen y` on `[a, b)`. -/
@[expose] def richardsonBlockWord {s₀ L : ℕ} (base : WeightedPRG (BitString s₀) Bool L)
    (isResidual : Bool) (a : ℕ) (z : BitString (s₀ + 2)) : Fin L → Bool :=
  let (baseSeed, coin, sign) := blockSeedEquiv s₀ z
  if isResidual then
    if sign then
      fun i => if i.val = a then coin else base.gen baseSeed i
    else
      base.gen baseSeed
  else
    base.gen baseSeed

/-- Single-interval signed weight factor of the Richardson block generator on `[a, b)`. -/
@[expose] def richardsonBlockWeight {s₀ L : ℕ} (base : WeightedPRG (BitString s₀) Bool L)
    (isResidual : Bool) (a b : ℕ) (z : BitString (s₀ + 2)) : ℝ :=
  let (baseSeed, _, sign) := blockSeedEquiv s₀ z
  if isResidual then
    if sign then
      if a + 1 = b then 2 else 2 * base.weight baseSeed
    else
      -2 * base.weight baseSeed
  else
    if a = b then 1 else base.weight baseSeed

/-- Single-interval random transition matrix on `[a, b)` driven by block seed `z`. -/
@[expose] noncomputable def richardsonBlockMatrix {s₀ L : ℕ} {S : Type*} [DecidableEq S]
    (base : WeightedPRG (BitString s₀) Bool L) (P : ReadOnceProgram L S Bool)
    (isResidual : Bool) (a b : ℕ) (z : BitString (s₀ + 2)) : Matrix S S ℝ :=
  fun s t =>
    richardsonBlockWeight base isResidual a b z *
      if runInterval P a b s (richardsonBlockWord base isResidual a z) = t then 1 else 0

/-- Row-`ℓ₁` norm of a single-interval random transition matrix is bounded by the magnitude of
its scalar weight. -/
theorem sum_abs_richardsonBlockMatrix_le {s₀ L : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (base : WeightedPRG (BitString s₀) Bool L) (P : ReadOnceProgram L S Bool)
    (isResidual : Bool) (a b : ℕ) (z : BitString (s₀ + 2)) (s : S) :
    ∑ t, |richardsonBlockMatrix base P isResidual a b z s t| ≤
      |richardsonBlockWeight base isResidual a b z| := by
  simp only [richardsonBlockMatrix]
  rw [Finset.sum_eq_single (runInterval P a b s (richardsonBlockWord base isResidual a z))]
  · simp only [↓reduceIte, mul_one, le_refl]
  · intro t _ ht
    rw [ite_eq_right (Ne.symm ht), mul_zero, abs_zero]
  · intro h; exact absurd (mem_univ _) h

/-- Expectation of the interval-`0` block matrix (`isResidual = false`) equals the preconditioner
block `blockUpperBlock (base.intervalMatrix P) a b`. -/
theorem expect_richardsonBlockMatrix_base {s₀ L : ℕ} {S : Type*} [DecidableEq S]
    (base : WeightedPRG (BitString s₀) Bool L) (P : ReadOnceProgram L S Bool)
    {a b : Fin (L + 1)} (hab : a.val ≤ b.val) (s t : S) :
    𝔼 z : BitString (s₀ + 2), richardsonBlockMatrix base P false a.val b.val z s t =
      blockUpperBlock (L := L) (fun x y => base.intervalMatrix P x.val y.val) a b s t := by
  rw [Fintype.expect_equiv (blockSeedEquiv s₀)
    (fun z => richardsonBlockMatrix base P false a.val b.val z s t)
    (fun u => (if a.val = b.val then (1 : ℝ) else base.weight u.fst) *
      if runInterval P a.val b.val s (base.gen u.fst) = t then 1 else 0)
    (fun z => by simp only [richardsonBlockMatrix, richardsonBlockWeight, richardsonBlockWord,
      Bool.false_eq_true, ↓reduceIte])]
  rw [Fintype.expect_prod_type]
  have hdrop :
      (𝔼 y : BitString s₀, 𝔼 _p : Bool × Bool,
        (if a.val = b.val then (1 : ℝ) else base.weight y) *
          if runInterval P a.val b.val s (base.gen y) = t then 1 else 0) =
      𝔼 y : BitString s₀,
        (if a.val = b.val then (1 : ℝ) else base.weight y) *
          if runInterval P a.val b.val s (base.gen y) = t then 1 else 0 :=
    Finset.expect_congr rfl fun _ _ => Fintype.expect_const _
  rw [hdrop]
  rcases Nat.eq_or_lt_of_le hab with heq | hlt
  · obtain rfl : a = b := Fin.ext heq
    have hblk :
        blockUpperBlock (L := L) (fun x y => base.intervalMatrix P x.val y.val) a a = 1 := by
      dsimp only [blockUpperBlock]; rw [ite_eq_left rfl]
    rw [hblk]
    simp only [↓reduceIte, one_mul, runInterval_self, Fintype.expect_const]
    rfl
  · have hne : a ≠ b := Fin.ne_of_lt hlt
    have hne' : a.val ≠ b.val := ne_of_lt hlt
    have hlt' : a < b := hlt
    have hblk : blockUpperBlock (L := L) (fun x y => base.intervalMatrix P x.val y.val) a b =
        base.intervalMatrix P a.val b.val := by
      dsimp only [blockUpperBlock]
      rw [ite_eq_right hne, ite_eq_left hlt']
    rw [hblk]
    simp only [ite_eq_right hne']
    rfl

/-- Expectation of a residual block matrix (`isResidual = true`, `a < b`) equals the exact
right-residual block `M_a * B_{a + 1, b} - B_{a, b}`. -/
theorem expect_richardsonBlockMatrix_residual {s₀ L : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (base : WeightedPRG (BitString s₀) Bool L) (P : ReadOnceProgram L S Bool)
    {a b : Fin (L + 1)} (hab : a.val < b.val) (s t : S) :
    let Bblk := blockUpperBlock (L := L) (fun x y => base.intervalMatrix P x.val y.val)
    𝔼 z : BitString (s₀ + 2), richardsonBlockMatrix base P true a.val b.val z s t =
      (stepMatrix P ⟨a.val, by have := b.isLt; omega⟩ *
          Bblk ⟨a.val + 1, by have := b.isLt; omega⟩ b -
        Bblk a b) s t := by
  intro Bblk
  have haL : a.val < L := by have := b.isLt; omega
  have hbL : b.val ≤ L := Nat.lt_succ_iff.mp b.isLt
  rw [Fintype.expect_equiv (blockSeedEquiv s₀)
    (fun z => richardsonBlockMatrix base P true a.val b.val z s t)
    (fun u =>
      if u.snd.snd then
        (if a.val + 1 = b.val then (2 : ℝ) else 2 * base.weight u.fst) *
          if runInterval P a.val b.val s
            (fun i => if i.val = a.val then u.snd.fst else base.gen u.fst i) = t then 1 else 0
      else
        (-2 * base.weight u.fst) *
          if runInterval P a.val b.val s (base.gen u.fst) = t then 1 else 0)
    (fun z => by
      simp only [richardsonBlockMatrix, richardsonBlockWeight, richardsonBlockWord, ↓reduceIte]
      split_ifs <;> rfl)]
  rw [Fintype.expect_prod_type]
  simp_rw [Fintype.expect_prod_type]
  have hinner : ∀ y : BitString s₀, ∀ c : Bool,
      (𝔼 σ : Bool,
        if σ then
          (if a.val + 1 = b.val then (2 : ℝ) else 2 * base.weight y) *
            if runInterval P a.val b.val s
              (fun i => if i.val = a.val then c else base.gen y i) = t then 1 else 0
        else
          (-2 * base.weight y) *
            if runInterval P a.val b.val s (base.gen y) = t then 1 else 0) =
      (if a.val + 1 = b.val then (1 : ℝ) else base.weight y) *
        (if runInterval P a.val b.val s
          (fun i => if i.val = a.val then c else base.gen y i) = t then 1 else 0) -
      base.weight y *
        (if runInterval P a.val b.val s (base.gen y) = t then 1 else 0) := fun y c => by
    rw [Fintype.expect_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    split_ifs <;> ring
  simp_rw [hinner, Finset.expect_sub_distrib, Fintype.expect_const]
  have hneg_blk :
      (𝔼 y : BitString s₀, base.weight y *
        if runInterval P a.val b.val s (base.gen y) = t then 1 else 0) = Bblk a b s t := by
    have hne : a ≠ b := Fin.ne_of_lt hab
    have hlt : a < b := hab
    simp only [Bblk, blockUpperBlock, ite_eq_right hne, ite_eq_left hlt]
    rfl
  have hpos_blk :
      (𝔼 y : BitString s₀, 𝔼 c : Bool,
        (if a.val + 1 = b.val then (1 : ℝ) else base.weight y) *
          if runInterval P a.val b.val s
            (fun i => if i.val = a.val then c else base.gen y i) = t then 1 else 0) =
      (stepMatrix P ⟨a.val, haL⟩ * Bblk ⟨a.val + 1, by omega⟩ b) s t := by
    have hrun : ∀ y c,
        runInterval P a.val b.val s
          (fun i => if i.val = a.val then c else base.gen y i) =
        runInterval P (a.val + 1) b.val (P.step ⟨a.val, haL⟩ s c) (base.gen y) := fun y c => by
      rw [← runInterval_comp P (Nat.le_succ a.val) hab hbL s,
        runInterval_succ_right P le_rfl haL s, runInterval_self]
      simp only [↓reduceIte]
      exact runInterval_congr P _ fun i hi _ => by
        rw [ite_eq_right (by omega : i.val ≠ a.val)]
    simp_rw [hrun]
    rw [Finset.expect_comm]
    by_cases heq : a.val + 1 = b.val
    · have ha1 : (⟨a.val + 1, by omega⟩ : Fin (L + 1)) = b := Fin.ext heq
      have hblk1 : Bblk ⟨a.val + 1, by omega⟩ b = 1 := by
        simp only [Bblk, blockUpperBlock, ite_eq_left ha1]
      rw [hblk1, mul_one]
      simp_rw [ite_eq_left heq, one_mul, heq, runInterval_self, Fintype.expect_const]
      rfl
    · have ha1_lt : (⟨a.val + 1, by omega⟩ : Fin (L + 1)) < b := by
        simp only [Fin.lt_def]; omega
      have ha1_ne : (⟨a.val + 1, by omega⟩ : Fin (L + 1)) ≠ b := Fin.ne_of_lt ha1_lt
      have hblk1 : Bblk ⟨a.val + 1, by omega⟩ b = base.intervalMatrix P (a.val + 1) b.val := by
        simp only [Bblk, blockUpperBlock, ite_eq_right ha1_ne, ite_eq_left ha1_lt]
      rw [hblk1, Matrix.mul_apply]
      simp only [ite_eq_right heq]
      have hstep : ∀ c : Bool,
          (𝔼 y : BitString s₀, base.weight y *
            if runInterval P (a.val + 1) b.val (P.step ⟨a.val, haL⟩ s c) (base.gen y) = t
            then 1 else 0) =
          ∑ u : S, (if P.step ⟨a.val, haL⟩ s c = u then (1 : ℝ) else 0) *
            base.intervalMatrix P (a.val + 1) b.val u t := fun c => by
        rw [Finset.sum_eq_single (P.step ⟨a.val, haL⟩ s c)]
        · simp only [↓reduceIte, one_mul]; rfl
        · intro u _ hu; rw [ite_eq_right (Ne.symm hu), zero_mul]
        · intro h; exact absurd (mem_univ _) h
      simp_rw [hstep]
      rw [Finset.expect_sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.expect_mul]
      rfl
  rw [hpos_blk, hneg_blk]
  rfl

/-- Combined length-`L` output word assembled from a cutpoint configuration `cfg = ⟨j, f⟩` and a
tuple of `2 ^ d` block seeds `zs` (with `k ≤ 2 ^ d`). -/
@[expose] def richardsonCombinedWord {s₀ L k d : ℕ} (hk : k ≤ 2 ^ d)
    (base : WeightedPRG (BitString s₀) Bool L) (cfg : CutConfig L k)
    (zs : Fin (2 ^ d) → BitString (s₀ + 2)) : Fin L → Bool :=
  fun i =>
    let r := cutIntervalIdx cfg.snd i
    let q : Fin (2 ^ d) :=
      ⟨r.val, lt_of_lt_of_le r.isLt (Nat.succ_le_of_lt (cfg.fst.isLt.trans_le hk))⟩
    richardsonBlockWord base (decide (0 < r.val)) (cutEndpoint cfg.snd r.castSucc).val (zs q) i

/-- Combined scalar weight for a cutpoint configuration `cfg = ⟨j, f⟩` and `2 ^ d` block seeds `zs`,
scaled by `Fintype.card (CutConfig L k)` so averaging over `cfg` realizes the sum over all
cutpoint configurations. -/
@[expose] def richardsonCombinedWeight {s₀ L k d : ℕ} (hk : k ≤ 2 ^ d)
    (base : WeightedPRG (BitString s₀) Bool L) (cfg : CutConfig L k)
    (zs : Fin (2 ^ d) → BitString (s₀ + 2)) : ℝ :=
  (Fintype.card (CutConfig L k) : ℝ) *
    ∏ r : Fin (cfg.fst.val + 1),
      richardsonBlockWeight base (decide (0 < r.val))
        (cutEndpoint cfg.snd r.castSucc).val (cutEndpoint cfg.snd r.succ).val
        (zs ⟨r.val, lt_of_lt_of_le r.isLt (Nat.succ_le_of_lt (cfg.fst.isLt.trans_le hk))⟩)

/-- **The Richardson–INW weighted pseudorandom generator**: combines a base `WeightedPRG` on
`BitString s₀` with a `d`-level `CayleyTower` on `BitString (s₀ + 2)` and cutpoint configurations
of size `< k ≤ 2 ^ d`. -/
@[expose] def WeightedPRG.richardsonINW {s₀ L k m d : ℕ} (hk : k ≤ 2 ^ d)
    (base : WeightedPRG (BitString s₀) Bool L) (T : CayleyTower (s₀ + 2) m d) :
    WeightedPRG (CutConfig L k × BitString (s₀ + 2 + 2 * m * d)) Bool L where
  gen p := richardsonCombinedWord hk base p.fst (cayleyTowerEval T p.snd)
  weight p := richardsonCombinedWeight hk base p.fst (cayleyTowerEval T p.snd)

/-- Slot-`q` matrix factor of a cutpoint configuration `cfg` on `P`: active intervals `q ≤ j` use
`richardsonBlockMatrix`, and padding slots `q > j` use the identity matrix `1`. -/
@[expose] noncomputable def richardsonSlotMatrix {s₀ L k d : ℕ} {S : Type*} [DecidableEq S]
    (base : WeightedPRG (BitString s₀) Bool L) (P : ReadOnceProgram L S Bool)
    (cfg : CutConfig L k) (q : Fin (2 ^ d)) (z : BitString (s₀ + 2)) : Matrix S S ℝ :=
  if hq : q.val < cfg.fst.val + 1 then
    let r : Fin (cfg.fst.val + 1) := ⟨q.val, hq⟩
    richardsonBlockMatrix base P (decide (0 < r.val))
      (cutEndpoint cfg.snd r.castSucc).val (cutEndpoint cfg.snd r.succ).val z
  else 1

/-- Exact matrix-product factorization of the weighted indicator of `richardsonCombinedWord` across
the `2 ^ d` slots. -/
theorem richardsonCombined_eq_finMatProd {s₀ L k d : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (hk : k ≤ 2 ^ d) (base : WeightedPRG (BitString s₀) Bool L) (P : ReadOnceProgram L S Bool)
    (cfg : CutConfig L k) (zs : Fin (2 ^ d) → BitString (s₀ + 2)) (s t : S) :
    (∏ r : Fin (cfg.fst.val + 1),
        richardsonBlockWeight base (decide (0 < r.val))
          (cutEndpoint cfg.snd r.castSucc).val (cutEndpoint cfg.snd r.succ).val
          (zs ⟨r.val, lt_of_lt_of_le r.isLt (Nat.succ_le_of_lt (cfg.fst.isLt.trans_le hk))⟩)) *
      (if runInterval P 0 L s (richardsonCombinedWord hk base cfg zs) = t then (1 : ℝ) else 0) =
      finMatProd (fun q : Fin (2 ^ d) => richardsonSlotMatrix base P cfg q (zs q)) s t := by
  have hprefix : ∀ (n : ℕ) (hn : n ≤ 2 ^ d),
      finMatProd (fun q : Fin n =>
          richardsonSlotMatrix base P cfg ⟨q.val, q.isLt.trans_le hn⟩
            (zs ⟨q.val, q.isLt.trans_le hn⟩)) s t =
      if hle : n ≤ cfg.fst.val + 1 then
        (∏ r : Fin n,
          richardsonBlockWeight base (decide (0 < r.val))
            (cutEndpoint cfg.snd ⟨r.val, by omega⟩).val
            (cutEndpoint cfg.snd ⟨r.val + 1, by omega⟩).val
            (zs ⟨r.val, r.isLt.trans_le hn⟩)) *
          (if runInterval P 0 (cutEndpoint cfg.snd ⟨n, by omega⟩).val s
              (richardsonCombinedWord hk base cfg zs) = t then (1 : ℝ) else 0)
      else
        (∏ r : Fin (cfg.fst.val + 1),
          richardsonBlockWeight base (decide (0 < r.val))
            (cutEndpoint cfg.snd r.castSucc).val (cutEndpoint cfg.snd r.succ).val
            (zs ⟨r.val, lt_of_lt_of_le r.isLt (Nat.succ_le_of_lt (cfg.fst.isLt.trans_le hk))⟩)) *
          (if runInterval P 0 L s (richardsonCombinedWord hk base cfg zs) = t
            then (1 : ℝ) else 0) := by
    intro n hn
    induction n generalizing t with
    | zero =>
      rw [finMatProd_zero, dite_eq_left (Nat.zero_le _), Fintype.prod_empty, one_mul]
      have h0 : (cutEndpoint cfg.snd ⟨0, by omega⟩).val = 0 := by
        change (cutEndpoint cfg.snd 0).val = 0
        rw [cutEndpoint_zero]; rfl
      rw [h0, runInterval_self]
      rfl
    | succ n ih =>
      have hn_lt : n < 2 ^ d := Nat.lt_of_succ_le hn
      have hn_le : n ≤ 2 ^ d := Nat.le_of_succ_le hn
      rw [finMatProd_succ]
      by_cases hlt : n < cfg.fst.val + 1
      · have hle_succ : n + 1 ≤ cfg.fst.val + 1 := hlt
        have hle_n : n ≤ cfg.fst.val + 1 := Nat.le_of_lt hlt
        rw [dite_eq_left hle_succ]
        let r : Fin (cfg.fst.val + 1) := ⟨n, hlt⟩
        have hlast : richardsonSlotMatrix base P cfg ⟨n, hn_lt⟩ (zs ⟨n, hn_lt⟩) =
            richardsonBlockMatrix base P (decide (0 < r.val))
              (cutEndpoint cfg.snd r.castSucc).val (cutEndpoint cfg.snd r.succ).val
              (zs ⟨n, hn_lt⟩) := by
          simp only [richardsonSlotMatrix, dite_eq_left hlt, r]
        rw [Matrix.mul_apply]
        have hsum : ∑ u : S,
            finMatProd (fun q : Fin n =>
              richardsonSlotMatrix base P cfg ⟨q.val, q.isLt.trans_le hn_le⟩
                (zs ⟨q.val, q.isLt.trans_le hn_le⟩)) s u *
              richardsonSlotMatrix base P cfg ⟨n, hn_lt⟩ (zs ⟨n, hn_lt⟩) u t =
            (∏ i : Fin n,
              richardsonBlockWeight base (decide (0 < i.val))
                (cutEndpoint cfg.snd ⟨i.val, by omega⟩).val
                (cutEndpoint cfg.snd ⟨i.val + 1, by omega⟩).val
                (zs ⟨i.val, i.isLt.trans_le hn_le⟩)) *
              richardsonBlockWeight base (decide (0 < r.val))
                (cutEndpoint cfg.snd r.castSucc).val (cutEndpoint cfg.snd r.succ).val
                (zs ⟨n, hn_lt⟩) *
              (if runInterval P (cutEndpoint cfg.snd r.castSucc).val
                  (cutEndpoint cfg.snd r.succ).val
                  (runInterval P 0 (cutEndpoint cfg.snd r.castSucc).val s
                    (richardsonCombinedWord hk base cfg zs))
                  (richardsonBlockWord base (decide (0 < r.val))
                    (cutEndpoint cfg.snd r.castSucc).val (zs ⟨n, hn_lt⟩)) = t
                then (1 : ℝ) else 0) := by
          let u₀ := runInterval P 0 (cutEndpoint cfg.snd r.castSucc).val s
            (richardsonCombinedWord hk base cfg zs)
          rw [Finset.sum_eq_single u₀]
          · rw [ih u₀ hn_le, dite_eq_left hle_n, hlast]
            simp only [richardsonBlockMatrix, u₀, r, Fin.castSucc_mk, ↓reduceIte, mul_one]
            ring
          · intro u _ hu
            rw [ih u hn_le, dite_eq_left hle_n]
            simp only [u₀, r, Fin.castSucc_mk] at hu
            rw [ite_eq_right (Ne.symm hu), mul_zero, zero_mul]
          · intro h; exact absurd (mem_univ _) h
        have hgoal_eq :
            ∑ j : S,
              finMatProd (fun i : Fin n =>
                richardsonSlotMatrix base P cfg ⟨i.castSucc.val, i.castSucc.isLt.trans_le hn⟩
                  (zs ⟨i.castSucc.val, i.castSucc.isLt.trans_le hn⟩)) s j *
                richardsonSlotMatrix base P cfg ⟨(Fin.last n).val, (Fin.last n).isLt.trans_le hn⟩
                  (zs ⟨(Fin.last n).val, (Fin.last n).isLt.trans_le hn⟩) j t =
            ∑ u : S,
              finMatProd (fun q : Fin n =>
                richardsonSlotMatrix base P cfg ⟨q.val, q.isLt.trans_le hn_le⟩
                  (zs ⟨q.val, q.isLt.trans_le hn_le⟩)) s u *
                richardsonSlotMatrix base P cfg ⟨n, hn_lt⟩ (zs ⟨n, hn_lt⟩) u t := rfl
        rw [hgoal_eq, hsum]
        have hword_eq :
            runInterval P (cutEndpoint cfg.snd r.castSucc).val (cutEndpoint cfg.snd r.succ).val
              (runInterval P 0 (cutEndpoint cfg.snd r.castSucc).val s
                (richardsonCombinedWord hk base cfg zs))
              (richardsonBlockWord base (decide (0 < r.val))
                (cutEndpoint cfg.snd r.castSucc).val (zs ⟨n, hn_lt⟩)) =
            runInterval P 0 (cutEndpoint cfg.snd r.succ).val s
              (richardsonCombinedWord hk base cfg zs) := by
          have hcongr := runInterval_congr P
            (a := (cutEndpoint cfg.snd r.castSucc).val)
            (b := (cutEndpoint cfg.snd r.succ).val)
            (runInterval P 0 (cutEndpoint cfg.snd r.castSucc).val s
              (richardsonCombinedWord hk base cfg zs))
            (x := richardsonBlockWord base (decide (0 < r.val))
              (cutEndpoint cfg.snd r.castSucc).val (zs ⟨n, hn_lt⟩))
            (y := richardsonCombinedWord hk base cfg zs)
            fun i hlo hhi => by
              dsimp only [richardsonCombinedWord]
              simp only [cutIntervalIdx_eq_of_mem cfg.snd r i hlo hhi]
              rfl
          rw [hcongr]
          exact runInterval_comp P (Nat.zero_le _) (cutEndpoint_succ_le_succ cfg.snd r)
            (Nat.lt_succ_iff.mp (cutEndpoint cfg.snd r.succ).isLt) s _
        rw [hword_eq, Fin.prod_univ_castSucc]
        rfl
      · have hnot_succ : ¬ (n + 1 ≤ cfg.fst.val + 1) := by omega
        rw [dite_eq_right hnot_succ]
        have hslot : richardsonSlotMatrix base P cfg ⟨n, hn_lt⟩ (zs ⟨n, hn_lt⟩) = 1 := by
          simp only [richardsonSlotMatrix, dite_eq_right hlt]
        have hmul1 :
            (finMatProd (fun q : Fin n =>
              richardsonSlotMatrix base P cfg ⟨q.castSucc.val, q.castSucc.isLt.trans_le hn⟩
                (zs ⟨q.castSucc.val, q.castSucc.isLt.trans_le hn⟩)) *
              richardsonSlotMatrix base P cfg ⟨(Fin.last n).val, (Fin.last n).isLt.trans_le hn⟩
                (zs ⟨(Fin.last n).val, (Fin.last n).isLt.trans_le hn⟩)) s t =
            finMatProd (fun q : Fin n =>
              richardsonSlotMatrix base P cfg ⟨q.val, q.isLt.trans_le hn_le⟩
                (zs ⟨q.val, q.isLt.trans_le hn_le⟩)) s t := by
          change (finMatProd (fun q : Fin n =>
              richardsonSlotMatrix base P cfg ⟨q.val, q.isLt.trans_le hn_le⟩
                (zs ⟨q.val, q.isLt.trans_le hn_le⟩)) *
              richardsonSlotMatrix base P cfg ⟨n, hn_lt⟩ (zs ⟨n, hn_lt⟩)) s t = _
          rw [hslot, mul_one]
        rw [hmul1, ih t hn_le]
        by_cases heq : n = cfg.fst.val + 1
        · subst heq
          rw [dite_eq_left le_rfl]
          have hlast_ep : (cutEndpoint cfg.snd ⟨cfg.fst.val + 1, by omega⟩).val = L := by
            change (cutEndpoint cfg.snd (Fin.last (cfg.fst.val + 1))).val = L
            rw [cutEndpoint_last]; rfl
          rw [hlast_ep]
          rfl
        · rw [dite_eq_right (by omega : ¬ n ≤ cfg.fst.val + 1)]
  have hfinal := hprefix (2 ^ d) le_rfl
  by_cases heq : 2 ^ d = cfg.fst.val + 1
  · rw [dite_eq_left (le_of_eq heq)] at hfinal
    have hlast_ep : (cutEndpoint cfg.snd ⟨2 ^ d, by omega⟩).val = L := by
      have : (⟨2 ^ d, by omega⟩ : Fin (cfg.fst.val + 2)) = Fin.last (cfg.fst.val + 1) :=
        Fin.ext heq
      rw [this, cutEndpoint_last]; rfl
    rw [hlast_ep] at hfinal
    rw [hfinal]
    congr 1
    exact Fintype.prod_equiv (finCongr heq.symm)
      (fun r => richardsonBlockWeight base (decide (0 < r.val))
        (cutEndpoint cfg.snd r.castSucc).val (cutEndpoint cfg.snd r.succ).val
        (zs ⟨r.val, lt_of_lt_of_le r.isLt (Nat.succ_le_of_lt (cfg.fst.isLt.trans_le hk))⟩))
      (fun r => richardsonBlockWeight base (decide (0 < r.val))
        (cutEndpoint cfg.snd ⟨r.val, by omega⟩).val
        (cutEndpoint cfg.snd ⟨r.val + 1, by omega⟩).val (zs r))
      (fun _ => rfl)
  · have hnot : ¬ (2 ^ d ≤ cfg.fst.val + 1) := by
      have := cfg.fst.isLt; omega
    rw [dite_eq_right hnot] at hfinal
    exact hfinal.symm

/-- The expected slot matrix product of `cfg = ⟨j, f⟩` equals `Matrix.cutBlockProd` along `f`. -/
theorem expect_richardsonSlotMatrix_eq_cutBlockProd {s₀ L k d : ℕ} {S : Type*} [Fintype S]
    [DecidableEq S] (hk : k ≤ 2 ^ d) (base : WeightedPRG (BitString s₀) Bool L)
    (P : ReadOnceProgram L S Bool) (cfg : CutConfig L k) :
    let Bblk := blockUpperBlock (L := L) (fun x y => base.intervalMatrix P x.val y.val)
    let Eblk : Fin (L + 1) → Fin (L + 1) → Matrix S S ℝ := fun a b =>
      if h : a.val < b.val then
        stepMatrix P ⟨a.val, by have := b.isLt; omega⟩ *
            Bblk ⟨a.val + 1, by have := b.isLt; omega⟩ b -
          Bblk a b
      else 0
    finMatProd (fun q : Fin (2 ^ d) => expectMatrix (richardsonSlotMatrix base P cfg q)) =
      cutBlockProd L Bblk Eblk (Fin.last L) cfg.snd := by
  intro Bblk Eblk
  have hprefix : ∀ (j : ℕ) (b : Fin (L + 1)) (f : CutTuple b.val j),
      let ep : Fin (j + 2) → Fin (L + 1) := fun r =>
        if h0 : r.val = 0 then 0
        else if hj : r.val ≤ j then
          ⟨(f.val ⟨r.val - 1, by omega⟩).val, (f.val ⟨r.val - 1, by omega⟩).isLt.trans b.isLt⟩
        else b
      finMatProd (fun r : Fin (j + 1) =>
          expectMatrix fun z : BitString (s₀ + 2) =>
            richardsonBlockMatrix base P (decide (0 < r.val))
              (ep r.castSucc).val (ep r.succ).val z) =
        cutBlockProd L Bblk Eblk b f := by
    intro j
    induction j with
    | zero =>
      intro b f ep
      rw [finMatProd_succ, finMatProd_zero, Matrix.one_mul]
      ext s t
      have h0 : ep (Fin.last 0).castSucc = 0 := by
        simp only [ep, Fin.val_castSucc, Fin.val_last, ↓reduceDIte]
      have h1 : ep (Fin.last 0).succ = b := by
        simp only [ep, Fin.val_succ, Fin.val_last]
        rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      have hdec : decide (0 < (Fin.last 0).val) = false := rfl
      rw [expectMatrix_apply, h0, h1, hdec]
      exact expect_richardsonBlockMatrix_base base P (Nat.zero_le _) s t
    | succ j ih =>
      intro b f ep
      let c : Fin (L + 1) := ⟨(f.val (Fin.last j)).val, (f.val (Fin.last j)).isLt.trans b.isLt⟩
      have hcb : c.val < b.val := (f.val (Fin.last j)).isLt
      rw [finMatProd_succ, cutBlockProd]
      congr 1
      · have hsub : ∀ r : Fin (j + 2),
            ep r.castSucc =
              if h0 : r.val = 0 then 0
              else if hj : r.val ≤ j then
                ⟨((cutInit f).val ⟨r.val - 1, by omega⟩).val,
                  ((cutInit f).val ⟨r.val - 1, by omega⟩).isLt.trans c.isLt⟩
              else c := by
          intro r
          by_cases h0 : r.val = 0
          · simp only [ep, Fin.val_castSucc, h0, ↓reduceDIte]
          · simp only [ep, Fin.val_castSucc, dite_eq_right h0]
            by_cases hj : r.val ≤ j
            · rw [dite_eq_left (by omega : r.val ≤ j + 1), dite_eq_left hj]
              ext; rfl
            · have heq : r.val = j + 1 := by have := r.isLt; omega
              rw [dite_eq_left (by omega : r.val ≤ j + 1), dite_eq_right hj]
              ext
              simp only [heq, Nat.add_sub_cancel, c]
              rfl
        have hrew : (fun r : Fin (j + 1) =>
            expectMatrix fun z : BitString (s₀ + 2) =>
              richardsonBlockMatrix base P (decide (0 < r.castSucc.val))
                (ep r.castSucc.castSucc).val (ep r.castSucc.succ).val z) =
          (fun r : Fin (j + 1) =>
            expectMatrix fun z : BitString (s₀ + 2) =>
              richardsonBlockMatrix base P (decide (0 < r.val))
                ((if h0 : r.castSucc.val = 0 then (0 : Fin (L + 1))
                  else if hj : r.castSucc.val ≤ j then
                    ⟨((cutInit f).val ⟨r.castSucc.val - 1, by omega⟩).val,
                      ((cutInit f).val ⟨r.castSucc.val - 1, by omega⟩).isLt.trans c.isLt⟩
                  else c)).val
                ((if h0 : r.succ.val = 0 then (0 : Fin (L + 1))
                  else if hj : r.succ.val ≤ j then
                    ⟨((cutInit f).val ⟨r.succ.val - 1, by omega⟩).val,
                      ((cutInit f).val ⟨r.succ.val - 1, by omega⟩).isLt.trans c.isLt⟩
                  else c)).val z) := by
          funext r
          ext x y
          rw [← hsub r.castSucc, ← hsub r.succ]
          rfl
        rw [hrew]
        exact ih c (cutInit f)
      · ext s t
        have hlast_pos : decide (0 < (Fin.last (j + 1)).val) = true := by
          simp only [Fin.val_last, decide_eq_true_eq]; omega
        have hep_c : ep (Fin.last (j + 1)).castSucc = c := by
          simp only [ep, Fin.val_castSucc, Fin.val_last]
          rw [dite_eq_right (by omega), dite_eq_left le_rfl]
          ext; simp only [Nat.add_sub_cancel, c]; rfl
        have hep_b : ep (Fin.last (j + 1)).succ = b := by
          simp only [ep, Fin.val_succ, Fin.val_last]
          rw [dite_eq_right (by omega), dite_eq_right (by omega)]
        rw [expectMatrix_apply, hlast_pos, hep_c, hep_b,
          expect_richardsonBlockMatrix_residual base P hcb s t]
        dsimp only [Eblk, Bblk, c]
        rw [dite_eq_left hcb]
  have hpad : ∀ (n : ℕ) (hn : cfg.fst.val + 1 ≤ n) (hn2 : n ≤ 2 ^ d),
      finMatProd (fun q : Fin n =>
        expectMatrix (richardsonSlotMatrix base P cfg ⟨q.val, q.isLt.trans_le hn2⟩)) =
      finMatProd (fun r : Fin (cfg.fst.val + 1) =>
        expectMatrix fun z : BitString (s₀ + 2) =>
          richardsonBlockMatrix base P (decide (0 < r.val))
            (cutEndpoint cfg.snd r.castSucc).val (cutEndpoint cfg.snd r.succ).val z) := by
    intro n hn hn2
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.eq_or_lt_of_le hn with heq | hlt
      · refine finMatProd_congr heq.symm _ _ fun q => ?_
        ext x y
        have hqlt : q.val < cfg.fst.val + 1 := by have := q.isLt; omega
        simp only [expectMatrix_apply, richardsonSlotMatrix, dite_eq_left hqlt]
      · rw [finMatProd_succ]
        have hnot : ¬ (n < cfg.fst.val + 1) := by omega
        have hnlt : n < 2 ^ d := Nat.lt_of_succ_le hn2
        have h1 : expectMatrix (richardsonSlotMatrix base P cfg ⟨n, hnlt⟩) =
            (1 : Matrix S S ℝ) := by
          ext x y
          simp only [expectMatrix_apply, richardsonSlotMatrix, dite_eq_right hnot,
            Fintype.expect_const]
        change finMatProd (fun q : Fin n =>
            expectMatrix (richardsonSlotMatrix base P cfg
              ⟨q.val, q.isLt.trans_le (Nat.le_of_succ_le hn2)⟩)) *
          expectMatrix (richardsonSlotMatrix base P cfg ⟨n, hnlt⟩) = _
        rw [h1, mul_one]
        exact ih (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le hn2)
  have hkn : cfg.fst.val + 1 ≤ 2 ^ d := Nat.succ_le_of_lt (cfg.fst.isLt.trans_le hk)
  rw [hpad (2 ^ d) hkn le_rfl]
  exact hprefix cfg.fst.val (Fin.last L) cfg.snd

/-- **Exact error and `L₁`-weight theorem for `WeightedPRG.richardsonINW`**:
for any base `WeightedPRG (BitString s₀) Bool L` with pointwise weight bound `Winf ≥ 1` and ROBP
error `δ₀ ≥ 0`, and any `d`-level `CayleyTower` (`k ≤ 2 ^ d`) with spectral expansion `≤ lam`,
every row of `(base.richardsonINW hk T).intervalMatrix P 0 L - intervalProd (stepMatrix P) 0 L`
has `ℓ₁`-norm at most
`(4 * L * δ₀) ^ k + card (CutConfig L k) * (2 ^ d - 1) * lam * √|S| * 2 ^ (k - 1) * Winf ^ k`. -/
theorem WeightedPRG.sum_abs_intervalMatrix_richardsonINW_sub_le {s₀ L k m d : ℕ}
    {S : Type*} [Fintype S] [DecidableEq S]
    (hk1 : 1 ≤ k) (hk : k ≤ 2 ^ d)
    (base : WeightedPRG (BitString s₀) Bool L) (T : CayleyTower (s₀ + 2) m d)
    {δ₀ Winf lam : ℝ} (hδ₀ : 0 ≤ δ₀) (hWinf1 : 1 ≤ Winf) (hlam : 0 ≤ lam)
    (hbaseW : ∀ y, |base.weight y| ≤ Winf)
    (hT : ∀ r : Fin d, (cubeCayley (T r)).spectralExpansion ≤ lam)
    (hbaseFool : ∀ Q : ReadOnceProgram L S Bool, base.FoolsProgram Q δ₀)
    (P : ReadOnceProgram L S Bool) (s : S) :
    ∑ t : S, |(base.richardsonINW hk T).intervalMatrix P 0 L s t -
        intervalProd (stepMatrix P) 0 L s t| ≤
      (4 * L * δ₀) ^ k +
        (Fintype.card (CutConfig L k) : ℝ) * ((2 : ℝ) ^ d - 1) * lam * √(Fintype.card S) *
          (2 : ℝ) ^ (k - 1) * Winf ^ k := by
  let Bblk := blockUpperBlock (L := L) (fun x y => base.intervalMatrix P x.val y.val)
  let Eblk : Fin (L + 1) → Fin (L + 1) → Matrix S S ℝ := fun a b =>
    if h : a.val < b.val then
      stepMatrix P ⟨a.val, by have := b.isLt; omega⟩ *
          Bblk ⟨a.val + 1, by have := b.isLt; omega⟩ b -
        Bblk a b
    else 0
  let Rk : Matrix S S ℝ := fun x y =>
    richardsonRight (1 - layeredStepMatrix (stepMatrix P))
      (blockUpperMatrix (L := L) (fun a b => base.intervalMatrix P a.val b.val))
      k (0, x) (Fin.last L, y)
  have hrich_err : ∑ t : S, |intervalProd (stepMatrix P) 0 L s t - Rk s t| ≤ (4 * L * δ₀) ^ k := by
    have h := sum_abs_intervalProd_sub_richardson_le (M := stepMatrix P)
      (P := fun a b => base.intervalMatrix P a.val b.val) (ε₀ := 2 * δ₀) (by positivity)
      (stepMatrix_nonneg P) (fun i x => (sum_stepMatrix_eq_one P i x).le)
      (fun a b hab x => base.sum_abs_intervalMatrix_sub_le P hbaseFool hab.le
        (Nat.lt_succ_iff.mp b.isLt) x)
      k (a := 0) (b := Fin.last L) (Nat.zero_le L) s
    simpa only [Fin.val_zero, Fin.val_last,
      show 2 * (L : ℝ) * (2 * δ₀) = 4 * L * δ₀ by ring] using h
  have hcard_pos : (0 : ℝ) < Fintype.card (CutConfig L k) := by
    have hne : Nonempty (CutConfig L k) :=
      ⟨⟨⟨0, hk1⟩, ⟨Fin.elim0, fun i => i.elim0⟩⟩⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hwprg_eq : ∀ t : S,
      (base.richardsonINW hk T).intervalMatrix P 0 L s t =
      ∑ cfg : CutConfig L k, 𝔼 v : BitString (s₀ + 2 + 2 * m * d),
        finMatProd (fun q : Fin (2 ^ d) =>
          richardsonSlotMatrix base P cfg q (cayleyTowerEval T v q)) s t := by
    intro t
    change 𝔼 p : CutConfig L k × BitString (s₀ + 2 + 2 * m * d),
        richardsonCombinedWeight hk base p.fst (cayleyTowerEval T p.snd) *
          (if runInterval P 0 L s
              (richardsonCombinedWord hk base p.fst (cayleyTowerEval T p.snd)) = t
            then (1 : ℝ) else 0) = _
    rw [Fintype.expect_prod_type]
    have hscale : ∀ cfg : CutConfig L k,
        𝔼 v : BitString (s₀ + 2 + 2 * m * d),
          richardsonCombinedWeight hk base cfg (cayleyTowerEval T v) *
            (if runInterval P 0 L s (richardsonCombinedWord hk base cfg (cayleyTowerEval T v)) = t
              then (1 : ℝ) else 0) =
        (Fintype.card (CutConfig L k) : ℝ) *
          𝔼 v : BitString (s₀ + 2 + 2 * m * d),
            finMatProd (fun q : Fin (2 ^ d) =>
              richardsonSlotMatrix base P cfg q (cayleyTowerEval T v q)) s t := fun cfg => by
      simp only [richardsonCombinedWeight, mul_assoc, ← Finset.mul_expect]
      congr 1
      refine Finset.expect_congr rfl fun v _ =>
        richardsonCombined_eq_finMatProd hk base P cfg (cayleyTowerEval T v) s t
    simp_rw [hscale]
    rw [← Finset.mul_expect, Fintype.expect_eq_sum_div_card, mul_div_cancel₀ _ hcard_pos.ne']
  have hrk_eq : ∀ t : S, Rk s t =
      ∑ cfg : CutConfig L k,
        finMatProd (fun q : Fin (2 ^ d) =>
          expectMatrix (richardsonSlotMatrix base P cfg q)) s t := by
    intro t
    have hsumRk : Rk s t =
        ∑ cfg : CutConfig L k, (cutBlockProd L Bblk Eblk (Fin.last L) cfg.snd) s t :=
      richardsonRight_layered_zero_last_eq_sum (stepMatrix P)
        (fun a b => base.intervalMatrix P a.val b.val) k s t
    rw [hsumRk]
    exact Finset.sum_congr rfl fun cfg _ => by
      rw [expect_richardsonSlotMatrix_eq_cutBlockProd hk base P cfg]
  have hinw_cfg : ∀ cfg : CutConfig L k,
      ∑ t : S, |(𝔼 v : BitString (s₀ + 2 + 2 * m * d),
          finMatProd (fun q => richardsonSlotMatrix base P cfg q (cayleyTowerEval T v q)) s t) -
          finMatProd (fun q : Fin (2 ^ d) =>
            expectMatrix (richardsonSlotMatrix base P cfg q)) s t| ≤
        ((2 : ℝ) ^ d - 1) * lam * √(Fintype.card S) * (2 : ℝ) ^ (k - 1) * Winf ^ k := by
    intro cfg
    let α : Fin (2 ^ d) → ℝ := fun q =>
      if q.val = 0 then Winf
      else if q.val < cfg.fst.val + 1 then 2 * Winf
      else 1
    have hα_nn : ∀ q, 0 ≤ α q := fun q => by
      dsimp only [α]; split_ifs <;> linarith
    have hF_bd : ∀ q z x, ∑ y, |richardsonSlotMatrix base P cfg q z x y| ≤ α q := by
      intro q z x
      dsimp only [richardsonSlotMatrix, α]
      split_ifs with hq hq0
      · refine (sum_abs_richardsonBlockMatrix_le base P _ _ _ z x).trans ?_
        simp only [richardsonBlockWeight, hq0, lt_self_iff_false, decide_false, Bool.false_eq_true,
          ↓reduceIte]
        split_ifs
        · simpa only [abs_one] using hWinf1
        · exact hbaseW _
      · refine (sum_abs_richardsonBlockMatrix_le base P _ _ _ z x).trans ?_
        have hpos : 0 < q.val := Nat.pos_of_ne_zero hq0
        simp only [richardsonBlockWeight, hpos, decide_true, ↓reduceIte]
        split_ifs
        · rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
        · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          linarith [hbaseW (blockSeedEquiv s₀ z).fst]
        · rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          linarith [hbaseW (blockSeedEquiv s₀ z).fst]
      · omega
      · simp only [Matrix.one_apply]
        rw [Finset.sum_eq_single x]
        · simp only [↓reduceIte, abs_one, le_refl]
        · intro y _ hyx; rw [ite_eq_right (Ne.symm hyx), abs_zero]
        · intro hx; exact absurd (mem_univ x) hx
    have hprod_le : ∏ q : Fin (2 ^ d), α q ≤ (2 : ℝ) ^ (k - 1) * Winf ^ k := by
      let α' : Fin (2 ^ d) → ℝ := fun q =>
        if q.val = 0 then Winf
        else if q.val < k then 2 * Winf
        else 1
      have hle_pt : ∀ q, α q ≤ α' q := fun q => by
        dsimp only [α, α']
        have hj : cfg.fst.val < k := cfg.fst.isLt
        split_ifs <;> linarith
      have hprod1 : ∏ q : Fin (2 ^ d), α q ≤ ∏ q : Fin (2 ^ d), α' q :=
        prod_le_prod_nonneg Finset.univ α α' (fun q _ => hα_nn q) (fun q _ => hle_pt q)
      have hprod2 : ∏ q : Fin (2 ^ d), α' q = (2 : ℝ) ^ (k - 1) * Winf ^ k := by
        have hsub : ∏ q : Fin (2 ^ d), α' q =
            ∏ q ∈ Finset.univ.filter (fun q : Fin (2 ^ d) => q.val < k), α' q := by
          symm
          refine Finset.prod_subset (Finset.filter_subset _ _) fun q _ hnot => ?_
          have hge : ¬ q.val < k := fun h => hnot (mem_filter.mpr ⟨mem_univ _, h⟩)
          have hne0 : q.val ≠ 0 := by omega
          simp only [α', ite_eq_right hne0, ite_eq_right hge]
        rw [hsub]
        have heqv : ∏ q ∈ Finset.univ.filter (fun q : Fin (2 ^ d) => q.val < k), α' q =
            ∏ i : Fin k, (if i.val = 0 then Winf else 2 * Winf) := by
          symm
          refine Finset.prod_bij (fun (i : Fin k) _ => (⟨i.val, i.isLt.trans_le hk⟩ : Fin (2 ^ d)))
            (fun i _ => mem_filter.mpr ⟨mem_univ _, i.isLt⟩)
            (fun i₁ _ i₂ _ h => Fin.ext (congrArg (fun x : Fin (2 ^ d) => x.val) h))
            (fun q hq => ⟨⟨q.val, (mem_filter.mp hq).2⟩, mem_univ _, Fin.ext rfl⟩)
            (fun i _ => by simp only [α', ite_eq_left i.isLt])
        rw [heqv]
        obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk1
        rw [Fin.prod_univ_succ]
        simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, mul_pow, Nat.add_sub_cancel]
        ring
      exact hprod1.trans_eq hprod2
    refine (sum_abs_cayleyTowerProd_sub_le T hlam hT _ α hα_nn hF_bd s).trans ?_
    have hpow_nn : 0 ≤ (2 : ℝ) ^ d - 1 := sub_nonneg.mpr (one_le_pow₀ one_le_two)
    have hcoeff_nn : 0 ≤ ((2 : ℝ) ^ d - 1) * lam * √(Fintype.card S) := by positivity
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hprod_le hcoeff_nn
  have hinw_total : ∑ t : S, |(base.richardsonINW hk T).intervalMatrix P 0 L s t - Rk s t| ≤
      (Fintype.card (CutConfig L k) : ℝ) * ((2 : ℝ) ^ d - 1) * lam * √(Fintype.card S) *
        (2 : ℝ) ^ (k - 1) * Winf ^ k := by
    calc ∑ t : S, |(base.richardsonINW hk T).intervalMatrix P 0 L s t - Rk s t|
        = ∑ t : S, |∑ cfg : CutConfig L k,
            ((𝔼 v : BitString (s₀ + 2 + 2 * m * d),
                finMatProd (fun q =>
                  richardsonSlotMatrix base P cfg q (cayleyTowerEval T v q)) s t) -
              finMatProd (fun q : Fin (2 ^ d) =>
                expectMatrix (richardsonSlotMatrix base P cfg q)) s t)| :=
          Finset.sum_congr rfl fun t _ => by rw [hwprg_eq t, hrk_eq t, Finset.sum_sub_distrib]
      _ ≤ ∑ t : S, ∑ cfg : CutConfig L k,
            |(𝔼 v : BitString (s₀ + 2 + 2 * m * d),
                finMatProd (fun q =>
                  richardsonSlotMatrix base P cfg q (cayleyTowerEval T v q)) s t) -
              finMatProd (fun q : Fin (2 ^ d) =>
                expectMatrix (richardsonSlotMatrix base P cfg q)) s t| :=
          Finset.sum_le_sum fun t _ => abs_sum_le_sum_abs _ _
      _ = ∑ cfg : CutConfig L k, ∑ t : S,
            |(𝔼 v : BitString (s₀ + 2 + 2 * m * d),
                finMatProd (fun q =>
                  richardsonSlotMatrix base P cfg q (cayleyTowerEval T v q)) s t) -
              finMatProd (fun q : Fin (2 ^ d) =>
                expectMatrix (richardsonSlotMatrix base P cfg q)) s t| :=
          Finset.sum_comm
      _ ≤ ∑ _cfg : CutConfig L k,
            (((2 : ℝ) ^ d - 1) * lam * √(Fintype.card S) * (2 : ℝ) ^ (k - 1) * Winf ^ k) :=
          Finset.sum_le_sum fun cfg _ => hinw_cfg cfg
      _ = (Fintype.card (CutConfig L k) : ℝ) * ((2 : ℝ) ^ d - 1) * lam * √(Fintype.card S) *
            (2 : ℝ) ^ (k - 1) * Winf ^ k := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  calc ∑ t : S, |(base.richardsonINW hk T).intervalMatrix P 0 L s t -
          intervalProd (stepMatrix P) 0 L s t|
      ≤ ∑ t : S, (|(base.richardsonINW hk T).intervalMatrix P 0 L s t - Rk s t| +
          |Rk s t - intervalProd (stepMatrix P) 0 L s t|) :=
        Finset.sum_le_sum fun t _ => abs_sub_le _ _ _
    _ = (∑ t : S, |(base.richardsonINW hk T).intervalMatrix P 0 L s t - Rk s t|) +
          (∑ t : S, |intervalProd (stepMatrix P) 0 L s t - Rk s t|) := by
        rw [Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun t _ => abs_sub_comm _ _
    _ ≤ (Fintype.card (CutConfig L k) : ℝ) * ((2 : ℝ) ^ d - 1) * lam * √(Fintype.card S) *
          (2 : ℝ) ^ (k - 1) * Winf ^ k + (4 * L * δ₀) ^ k :=
        add_le_add hinw_total hrich_err
    _ = (4 * L * δ₀) ^ k +
          (Fintype.card (CutConfig L k) : ℝ) * ((2 : ℝ) ^ d - 1) * lam * √(Fintype.card S) *
            (2 : ℝ) ^ (k - 1) * Winf ^ k := add_comm _ _

/-- Acceptance-probability fooling follows from row-`ℓ₁` transition-matrix fooling on `[0, L)`. -/
theorem WeightedPRG.foolsProgram_of_sum_abs_intervalMatrix_le {Ω S X : Type*} [Fintype Ω]
    [Fintype S] [DecidableEq S] [Fintype X] [Nonempty X] {L : ℕ}
    (W : WeightedPRG Ω X L) (P : ReadOnceProgram L S X) {ε : ℝ}
    (h : ∑ t, |W.intervalMatrix P 0 L P.start t - intervalProd (stepMatrix P) 0 L P.start t| ≤ ε) :
    W.FoolsProgram P ε := by
  have hW : W.evalExpect P =
      ∑ t ∈ Finset.univ.filter (fun t => P.accept t = true), W.intervalMatrix P 0 L P.start t := by
    simp only [WeightedPRG.evalExpect, WeightedPRG.expect, WeightedPRG.intervalMatrix]
    rw [← Finset.expect_sum_comm]
    refine Finset.expect_congr rfl fun z _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    simp only [ReadOnceProgram.eval, ← runInterval_zero_length]
    by_cases hacc : P.accept (runInterval P 0 L P.start (W.gen z)) = true
    · rw [ite_eq_left hacc]
      symm
      rw [Finset.sum_eq_single (runInterval P 0 L P.start (W.gen z))]
      · simp only [↓reduceIte]
      · intro t _ ht; exact ite_eq_right (Ne.symm ht)
      · intro hmem
        exact absurd (mem_filter.mpr ⟨mem_univ (runInterval P 0 L P.start (W.gen z)), hacc⟩) hmem
    · rw [ite_eq_right hacc]
      symm
      refine Finset.sum_eq_zero fun t ht => ?_
      have hne : runInterval P 0 L P.start (W.gen z) ≠ t := fun heq =>
        hacc (heq ▸ (mem_filter.mp ht).2)
      exact ite_eq_right hne
  have hU : (𝔼 x : Fin L → X, (if P.eval x = true then (1 : ℝ) else 0)) =
      ∑ t ∈ Finset.univ.filter (fun t => P.accept t = true),
        intervalProd (stepMatrix P) 0 L P.start t := by
    have hrew : ∀ t, intervalProd (stepMatrix P) 0 L P.start t =
        𝔼 x : Fin L → X, (if runInterval P 0 L P.start x = t then (1 : ℝ) else 0) :=
      fun t => (expect_runInterval_eq_intervalProd P (Nat.zero_le L) le_rfl P.start t).symm
    simp_rw [hrew]
    rw [← Finset.expect_sum_comm]
    refine Finset.expect_congr rfl fun x _ => ?_
    simp only [ReadOnceProgram.eval, ← runInterval_zero_length]
    by_cases hacc : P.accept (runInterval P 0 L P.start x) = true
    · rw [ite_eq_left hacc]
      symm
      rw [Finset.sum_eq_single (runInterval P 0 L P.start x)]
      · simp only [↓reduceIte]
      · intro t _ ht; exact ite_eq_right (Ne.symm ht)
      · intro hmem
        exact absurd (mem_filter.mpr ⟨mem_univ (runInterval P 0 L P.start x), hacc⟩) hmem
    · rw [ite_eq_right hacc]
      symm
      refine Finset.sum_eq_zero fun t ht => ?_
      have hne : runInterval P 0 L P.start x ≠ t := fun heq =>
        hacc (heq ▸ (mem_filter.mp ht).2)
      exact ite_eq_right hne
  rw [WeightedPRG.FoolsProgram, hW, hU, ← Finset.sum_sub_distrib]
  calc |∑ t ∈ Finset.univ.filter (fun t => P.accept t = true),
          (W.intervalMatrix P 0 L P.start t - intervalProd (stepMatrix P) 0 L P.start t)|
      ≤ ∑ t ∈ Finset.univ.filter (fun t => P.accept t = true),
          |W.intervalMatrix P 0 L P.start t - intervalProd (stepMatrix P) 0 L P.start t| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ t : S, |W.intervalMatrix P 0 L P.start t - intervalProd (stepMatrix P) 0 L P.start t| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _
    _ ≤ ε := h

/-- Explicit `L₁`-weight bound for `WeightedPRG.richardsonINW`:
`l1Weight ≤ (Fintype.card (CutConfig L k) : ℝ) * 2 ^ (k - 1) * Winf ^ k`. -/
theorem WeightedPRG.l1Weight_richardsonINW_le {s₀ L k m d : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ 2 ^ d)
    (base : WeightedPRG (BitString s₀) Bool L) (T : CayleyTower (s₀ + 2) m d)
    {Winf : ℝ} (hWinf1 : 1 ≤ Winf) (hbaseW : ∀ y, |base.weight y| ≤ Winf) :
    (base.richardsonINW hk T).l1Weight ≤
      (Fintype.card (CutConfig L k) : ℝ) * (2 : ℝ) ^ (k - 1) * Winf ^ k := by
  have hne : Nonempty (CutConfig L k × BitString (s₀ + 2 + 2 * m * d)) :=
    ⟨⟨⟨⟨0, hk1⟩, ⟨Fin.elim0, fun i => i.elim0⟩⟩, fun _ => false⟩⟩
  have hpt : ∀ p : CutConfig L k × BitString (s₀ + 2 + 2 * m * d),
      |(base.richardsonINW hk T).weight p| ≤
        (Fintype.card (CutConfig L k) : ℝ) * (2 : ℝ) ^ (k - 1) * Winf ^ k := by
    intro ⟨cfg, v⟩
    simp only [richardsonINW, richardsonCombinedWeight, abs_mul, Finset.abs_prod]
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
      mul_assoc (Fintype.card (CutConfig L k) : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hfactor : ∀ r : Fin (cfg.fst.val + 1),
        |richardsonBlockWeight base (decide (0 < r.val))
          (cutEndpoint cfg.snd r.castSucc).val (cutEndpoint cfg.snd r.succ).val
          (cayleyTowerEval T v ⟨r.val,
            lt_of_lt_of_le r.isLt (Nat.succ_le_of_lt (cfg.fst.isLt.trans_le hk))⟩)| ≤
          if r.val = 0 then Winf else 2 * Winf := by
      intro r
      let zr := cayleyTowerEval T v
        ⟨r.val, lt_of_lt_of_le r.isLt (Nat.succ_le_of_lt (cfg.fst.isLt.trans_le hk))⟩
      change |richardsonBlockWeight base (decide (0 < r.val))
        (cutEndpoint cfg.snd r.castSucc).val (cutEndpoint cfg.snd r.succ).val zr| ≤ _
      simp only [richardsonBlockWeight]
      by_cases h0 : r.val = 0
      · simp only [h0, lt_self_iff_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        split_ifs
        · simpa only [abs_one] using hWinf1
        · exact hbaseW (blockSeedEquiv s₀ zr).fst
      · have hpos : 0 < r.val := Nat.pos_of_ne_zero h0
        simp only [hpos, decide_true, ↓reduceIte, ite_eq_right h0]
        split_ifs
        · rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
        · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          linarith [hbaseW (blockSeedEquiv s₀ zr).fst]
        · rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          linarith [hbaseW (blockSeedEquiv s₀ zr).fst]
    have hprod_le : ∏ r : Fin (cfg.fst.val + 1),
        |richardsonBlockWeight base (decide (0 < r.val))
          (cutEndpoint cfg.snd r.castSucc).val (cutEndpoint cfg.snd r.succ).val
          (cayleyTowerEval T v ⟨r.val,
            lt_of_lt_of_le r.isLt (Nat.succ_le_of_lt (cfg.fst.isLt.trans_le hk))⟩)| ≤
        (2 : ℝ) ^ cfg.fst.val * Winf ^ (cfg.fst.val + 1) := by
      refine (prod_le_prod_nonneg Finset.univ _ _ (fun _ _ => abs_nonneg _)
        fun r _ => hfactor r).trans_eq ?_
      rw [Fin.prod_univ_succ]
      simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, mul_pow, pow_succ']
      ring
    refine hprod_le.trans ?_
    have hjk : cfg.fst.val ≤ k - 1 := Nat.le_sub_one_of_lt cfg.fst.isLt
    have hjk1 : cfg.fst.val + 1 ≤ k := cfg.fst.isLt
    exact mul_le_mul (pow_le_pow_right₀ one_le_two hjk) (pow_le_pow_right₀ hWinf1 hjk1)
      (by positivity) (by positivity)
  exact (Finset.expect_le_expect fun p _ => hpt p).trans_eq (Fintype.expect_const _)

end RichardsonWPRG

/-! ### Black-box error reduction and unconditional Nisan–Richardson WPRG -/

section Headlines

private theorem nat_le_two_pow_clog (n : ℕ) : n ≤ 2 ^ Nat.clog 2 n :=
  Nat.le_pow_clog (by decide : 1 < 2) n

/-- **Black-box Richardson–INW WPRG error reduction**:
given any base `WeightedPRG (BitString s₀) Bool L` (`L ≥ 1`) with pointwise weight bound
`Winf = 2 ^ bW` (`bW : ℕ`) that fools all width-`w` length-`L` Boolean ROBPs with error `δ₀`
satisfying `4 * L * δ₀ ≤ (2 * (L + 1))⁻¹`, for every target error exponent `t ≥ 1`, choosing
Richardson order `k = (t + 1) / Nat.log2 (2 * (L + 1)) + 1` and INW depth `d = Nat.clog 2 k`,
there exists a small-bias `CayleyTower` `τ` such that the concrete Richardson–INW generator
`W = base.richardsonINW _ τ` on `CutConfig L k × BitString (s₀ + 2 + 2 * m * d)`:
1. `(2 : ℝ) ^ (- (t : ℤ))`-fools every width-`w` length-`L` Boolean ROBP (and its `[0, L)`
   transition matrix in row-`ℓ₁` norm);
2. has `L₁` weight norm at most `(2 * (L + 1)) ^ k * (2 ^ bW) ^ k` (`poly(L, 2 ^ t)` for `bW = 0`);
3. has seed-space cardinality at most `2 ^ (s₀ + k * Nat.clog 2 (L + 1) + 2 + 2 * m * d)` with
   explicitly bounded `m = 2 * (t + k * (Nat.clog 2 (L + 1) + bW + 1) + d + Nat.clog 2 (w + 1) +
   Nat.clog 2 (s₀ + 4) + 6)` — additive in `t` up to the `log(k + 1)` factor.

Existence of `τ` uses AGHP powering fields (`exists_cayleyTower`); deterministic space-bounded
`MultiTapeTM` evaluation of `τ` and `W` is not formalized here. -/
theorem exists_richardsonINW_error_reduction {s₀ L w t bW : ℕ}
    (hL : 1 ≤ L) (ht : 1 ≤ t)
    (base : WeightedPRG (BitString s₀) Bool L) {δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀)
    (hbaseW : ∀ y, |base.weight y| ≤ (2 : ℝ) ^ bW)
    (hbaseFool : base.FoolsWidth w δ₀)
    (hsmall : 4 * (L : ℝ) * δ₀ ≤ ((2 * (L + 1) : ℕ) : ℝ)⁻¹) :
    let k := (t + 1) / Nat.log2 (2 * (L + 1)) + 1
    let d := Nat.clog 2 k
    let m := 2 * (t + k * (Nat.clog 2 (L + 1) + bW + 1) + d +
      Nat.clog 2 (w + 1) + Nat.clog 2 (s₀ + 4) + 6)
    ∃ τ : CayleyTower (s₀ + 2) m d,
      (∀ r : Fin d,
        (cubeCayley (τ r)).spectralExpansion ≤ ((s₀ + 2 : ℕ) + 2 * (m : ℝ) * d) / 2 ^ m) ∧
      let W := base.richardsonINW (Nat.le_pow_clog (by decide : 1 < 2) k) τ
      Fintype.card (CutConfig L k × BitString (s₀ + 2 + 2 * m * d)) ≤
        2 ^ (s₀ + k * Nat.clog 2 (L + 1) + 2 + 2 * m * d) ∧
      W.l1Weight ≤ ((2 * (L + 1) : ℕ) : ℝ) ^ k * ((2 : ℝ) ^ bW) ^ k ∧
      (∀ (S : Type) [Fintype S] [DecidableEq S], Fintype.card S ≤ w →
        ∀ (P : ReadOnceProgram L S Bool) (s : S),
          ∑ u : S, |W.intervalMatrix P 0 L s u - intervalProd (stepMatrix P) 0 L s u| ≤
            ((2 : ℝ) ^ t)⁻¹) ∧
      W.FoolsWidth w ((2 : ℝ) ^ t)⁻¹ := by
  intro k d m
  have hk1 : 1 ≤ k := Nat.succ_pos _
  have hkd : k ≤ 2 ^ d := nat_le_two_pow_clog k
  have hm_ne : m ≠ 0 := by dsimp only [m]; omega
  obtain ⟨T, hT⟩ := exists_cayleyTower (s₀ + 2) d hm_ne
  have hT' : ∀ r : Fin d, (cubeCayley (T r)).spectralExpansion ≤
      ((s₀ + 2 : ℕ) + 2 * (m : ℝ) * d) / 2 ^ m := hT
  let W := base.richardsonINW hkd T
  have hrow : ∀ (S : Type) [Fintype S] [DecidableEq S], Fintype.card S ≤ w →
      ∀ (P : ReadOnceProgram L S Bool) (s : S),
        ∑ u : S, |W.intervalMatrix P 0 L s u - intervalProd (stepMatrix P) 0 L s u| ≤
          ((2 : ℝ) ^ t)⁻¹ := by
    intro S _ _ hSw P s
    have hW1 : (1 : ℝ) ≤ (2 : ℝ) ^ bW := one_le_pow₀ one_le_two
    have hlam_nn : (0 : ℝ) ≤ ((s₀ + 2 : ℕ) + 2 * (m : ℝ) * d) / 2 ^ m := by positivity
    have hmain := base.sum_abs_intervalMatrix_richardsonINW_sub_le hk1 hkd T hδ₀ hW1 hlam_nn
      hbaseW hT' (fun Q => hbaseFool S hSw Q) P s
    have hlog_pos : 1 ≤ Nat.log2 (2 * (L + 1)) :=
      (Nat.le_log2 (by omega)).mpr (by omega)
    have h2pow_le : 2 ^ Nat.log2 (2 * (L + 1)) ≤ 2 * (L + 1) := Nat.log2_self_le (by omega)
    have hk_mul : t + 1 ≤ k * Nat.log2 (2 * (L + 1)) := by
      dsimp only [k]
      rw [Nat.add_mul, one_mul]
      have hdiv := Nat.div_add_mod (t + 1) (Nat.log2 (2 * (L + 1)))
      have hmod := Nat.mod_lt (t + 1) hlog_pos
      rw [Nat.mul_comm] at hdiv
      omega
    have hterm1 : (4 * (L : ℝ) * δ₀) ^ k ≤ ((2 : ℝ) ^ (t + 1))⁻¹ := by
      have hbase_le : (4 * (L : ℝ) * δ₀) ^ k ≤ (((2 * (L + 1) : ℕ) : ℝ)⁻¹) ^ k :=
        pow_le_pow_left₀ (by positivity) hsmall k
      have hden : (2 : ℝ) ^ (t + 1) ≤ ((2 * (L + 1) : ℕ) : ℝ) ^ k := by
        calc (2 : ℝ) ^ (t + 1)
            ≤ (2 : ℝ) ^ (k * Nat.log2 (2 * (L + 1))) := pow_le_pow_right₀ one_le_two hk_mul
          _ = ((2 : ℝ) ^ Nat.log2 (2 * (L + 1))) ^ k := by rw [Nat.mul_comm, pow_mul]
          _ ≤ ((2 * (L + 1) : ℕ) : ℝ) ^ k := by
              gcongr
              exact_mod_cast h2pow_le
      calc (4 * (L : ℝ) * δ₀) ^ k
          ≤ (((2 * (L + 1) : ℕ) : ℝ)⁻¹) ^ k := hbase_le
        _ = (((2 * (L + 1) : ℕ) : ℝ) ^ k)⁻¹ := inv_pow _ k
        _ ≤ ((2 : ℝ) ^ (t + 1))⁻¹ := inv_anti₀ (by positivity) hden
    let M : ℕ := t + k * (Nat.clog 2 (L + 1) + bW + 1) + d +
      Nat.clog 2 (w + 1) + Nat.clog 2 (s₀ + 4) + 6
    have hm_eq : m = 2 * M := rfl
    have hM11 : 11 ≤ M := by
      have hclL : 1 ≤ Nat.clog 2 (L + 1) := by
        by_contra h
        have h0 : Nat.clog 2 (L + 1) = 0 := by omega
        have hle := nat_le_two_pow_clog (L + 1)
        rw [h0] at hle
        omega
      have hcls : 2 ≤ Nat.clog 2 (s₀ + 4) := by
        by_contra h
        have h1 : Nat.clog 2 (s₀ + 4) ≤ 1 := by omega
        have hle := (nat_le_two_pow_clog (s₀ + 4)).trans (Nat.pow_le_pow_right (by decide) h1)
        omega
      dsimp only [M]
      have hkm : 2 ≤ k * (Nat.clog 2 (L + 1) + bW + 1) := by nlinarith
      omega
    have hnum_small : (((s₀ + 2 : ℕ) : ℝ) + 2 * (m : ℝ) * d) ≤ (2 : ℝ) ^ M := by
      have hs0 : s₀ + 2 ≤ 2 ^ Nat.clog 2 (s₀ + 4) :=
        (by omega : s₀ + 2 ≤ s₀ + 4).trans (nat_le_two_pow_clog (s₀ + 4))
      have hd_le : d ≤ M := by dsimp only [M]; omega
      have h2md : 2 * m * d ≤ 4 * M ^ 2 := by
        rw [hm_eq]; nlinarith
      have hquad : ∀ n, 11 ≤ n → 8 * n ^ 2 ≤ 2 ^ n := by
        intro n hn
        induction n with
        | zero => omega
        | succ n ih =>
          by_cases hn11 : 11 ≤ n
          · have hih := ih hn11
            rw [pow_succ' 2 n]
            nlinarith
          · have heq : n + 1 = 11 := by omega
            rw [heq]; norm_num
      have h8 := hquad M hM11
      have hpow1 : 2 ^ M = 2 ^ (M - 2) * 4 := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, Nat.sub_add_cancel (by omega)]
      have h4M : 4 * M ^ 2 + 2 ^ (M - 2) ≤ 2 ^ M := by omega
      have hs0_le : s₀ + 2 ≤ 2 ^ (M - 2) :=
        hs0.trans (Nat.pow_le_pow_right (by decide) (by dsimp only [M]; omega))
      have hnat : (s₀ + 2) + 2 * m * d ≤ 2 ^ M := (Nat.add_le_add hs0_le h2md).trans (by omega)
      exact_mod_cast hnat
    have hcut_le : (Fintype.card (CutConfig L k) : ℝ) ≤ (2 : ℝ) ^ (k * Nat.clog 2 (L + 1)) := by
      have hc : Fintype.card (CutConfig L k) ≤ 2 ^ (k * Nat.clog 2 (L + 1)) := by
        calc Fintype.card (CutConfig L k)
            ≤ (L + 1) ^ k := card_cutConfig_le_pow L k
          _ ≤ (2 ^ Nat.clog 2 (L + 1)) ^ k := Nat.pow_le_pow_left (nat_le_two_pow_clog (L + 1)) k
          _ = 2 ^ (k * Nat.clog 2 (L + 1)) := by rw [← pow_mul, Nat.mul_comm]
      exact_mod_cast hc
    have h2d_le : (2 : ℝ) ^ d - 1 ≤ (2 : ℝ) ^ d := sub_le_self _ zero_le_one
    have hsqrt_le : √(Fintype.card S) ≤ (2 : ℝ) ^ Nat.clog 2 (w + 1) := by
      have hSw' : (Fintype.card S : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (w + 1) := by
        exact_mod_cast (hSw.trans (Nat.le_succ w)).trans (nat_le_two_pow_clog (w + 1))
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (w + 1) := one_le_pow₀ one_le_two
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith
    have h2k_le : (2 : ℝ) ^ (k - 1) ≤ (2 : ℝ) ^ k :=
      pow_le_pow_right₀ one_le_two (Nat.sub_le k 1)
    have hbw_eq : ((2 : ℝ) ^ bW) ^ k = (2 : ℝ) ^ (k * bW) := by
      rw [← pow_mul, Nat.mul_comm]
    have hterm2 :
        (Fintype.card (CutConfig L k) : ℝ) * ((2 : ℝ) ^ d - 1) *
          (((s₀ + 2 : ℕ) + 2 * (m : ℝ) * d) / 2 ^ m) * √(Fintype.card S) *
          (2 : ℝ) ^ (k - 1) * ((2 : ℝ) ^ bW) ^ k ≤ ((2 : ℝ) ^ (t + 1))⁻¹ := by
      have h2d_nn : (0 : ℝ) ≤ (2 : ℝ) ^ d - 1 := sub_nonneg.mpr (one_le_pow₀ one_le_two)
      have hstep :
          (Fintype.card (CutConfig L k) : ℝ) * ((2 : ℝ) ^ d - 1) *
            (((s₀ + 2 : ℕ) + 2 * (m : ℝ) * d) / 2 ^ m) * √(Fintype.card S) *
            (2 : ℝ) ^ (k - 1) * ((2 : ℝ) ^ bW) ^ k ≤
          (2 : ℝ) ^ (k * Nat.clog 2 (L + 1)) * (2 : ℝ) ^ d *
            ((2 : ℝ) ^ M / 2 ^ (2 * M)) * (2 : ℝ) ^ Nat.clog 2 (w + 1) *
            (2 : ℝ) ^ k * ((2 : ℝ) ^ bW) ^ k := by
        rw [hm_eq]
        have hnum' : (((s₀ + 2 : ℕ) : ℝ) + 2 * ((2 * M : ℕ) : ℝ) * d) ≤ (2 : ℝ) ^ M := by
          simpa only [hm_eq] using hnum_small
        gcongr
      refine hstep.trans ?_
      have hdivM : (2 : ℝ) ^ M / (2 : ℝ) ^ (2 * M) = ((2 : ℝ) ^ M)⁻¹ := by
        have h2M : (2 : ℝ) ^ (2 * M) = (2 : ℝ) ^ M * (2 : ℝ) ^ M := by
          rw [two_mul, pow_add]
        rw [h2M, div_mul_eq_div_div, div_self (by positivity), one_div]
      rw [hbw_eq, hdivM]
      have hcomb :
          (2 : ℝ) ^ (k * Nat.clog 2 (L + 1)) * (2 : ℝ) ^ d * ((2 : ℝ) ^ M)⁻¹ *
            (2 : ℝ) ^ Nat.clog 2 (w + 1) * (2 : ℝ) ^ k * (2 : ℝ) ^ (k * bW) =
          (2 : ℝ) ^ (k * Nat.clog 2 (L + 1) + d + Nat.clog 2 (w + 1) + k + k * bW) /
            (2 : ℝ) ^ M := by
        rw [div_eq_mul_inv]
        simp only [pow_add]
        ring
      rw [hcomb, div_le_iff₀ (by positivity)]
      have hexp_sum :
          (k * Nat.clog 2 (L + 1) + d + Nat.clog 2 (w + 1) + k + k * bW) + (t + 1) ≤ M := by
        dsimp only [M]
        have hdist : k * (Nat.clog 2 (L + 1) + bW + 1) =
            k * Nat.clog 2 (L + 1) + k * bW + k := by ring
        omega
      have hle_M :
          (2 : ℝ) ^ (k * Nat.clog 2 (L + 1) + d + Nat.clog 2 (w + 1) + k + k * bW) *
            (2 : ℝ) ^ (t + 1) ≤ (2 : ℝ) ^ M := by
        rw [← pow_add]
        exact pow_le_pow_right₀ one_le_two hexp_sum
      calc (2 : ℝ) ^ (k * Nat.clog 2 (L + 1) + d + Nat.clog 2 (w + 1) + k + k * bW)
          = ((2 : ℝ) ^ (t + 1))⁻¹ *
              ((2 : ℝ) ^ (k * Nat.clog 2 (L + 1) + d + Nat.clog 2 (w + 1) + k + k * bW) *
                (2 : ℝ) ^ (t + 1)) := by
            rw [mul_comm _ ((2 : ℝ) ^ (t + 1)), ← mul_assoc,
              inv_mul_cancel₀ (by positivity), one_mul]
        _ ≤ ((2 : ℝ) ^ (t + 1))⁻¹ * (2 : ℝ) ^ M :=
            mul_le_mul_of_nonneg_left hle_M (by positivity)
    have hhalf : ((2 : ℝ) ^ (t + 1))⁻¹ + ((2 : ℝ) ^ (t + 1))⁻¹ = ((2 : ℝ) ^ t)⁻¹ := by
      rw [pow_succ', mul_inv]; ring
    exact hmain.trans ((add_le_add hterm1 hterm2).trans_eq hhalf)
  refine ⟨T, hT', ?_, ?_, hrow, fun S _ hSw P => by
      classical
      exact W.foolsProgram_of_sum_abs_intervalMatrix_le P (hrow S hSw P P.start)⟩
  · rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hcut : Fintype.card (CutConfig L k) ≤ 2 ^ (k * Nat.clog 2 (L + 1)) := by
      calc Fintype.card (CutConfig L k)
          ≤ (L + 1) ^ k := card_cutConfig_le_pow L k
        _ ≤ (2 ^ Nat.clog 2 (L + 1)) ^ k := Nat.pow_le_pow_left (nat_le_two_pow_clog (L + 1)) k
        _ = 2 ^ (k * Nat.clog 2 (L + 1)) := by rw [← pow_mul, Nat.mul_comm]
    calc Fintype.card (CutConfig L k) * 2 ^ (s₀ + 2 + 2 * m * d)
        ≤ 2 ^ (k * Nat.clog 2 (L + 1)) * 2 ^ (s₀ + 2 + 2 * m * d) :=
          Nat.mul_le_mul_right _ hcut
      _ = 2 ^ (s₀ + k * Nat.clog 2 (L + 1) + 2 + 2 * m * d) := by
          rw [← pow_add]; congr 1; omega
  · have hW1 : (1 : ℝ) ≤ (2 : ℝ) ^ bW := one_le_pow₀ one_le_two
    refine (base.l1Weight_richardsonINW_le hk1 hkd T hW1 hbaseW).trans ?_
    have hcut : (Fintype.card (CutConfig L k) : ℝ) ≤ (L + 1 : ℝ) ^ k := by
      exact_mod_cast card_cutConfig_le_pow L k
    have h2 : (2 : ℝ) ^ (k - 1) ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ one_le_two (Nat.sub_le k 1)
    calc (Fintype.card (CutConfig L k) : ℝ) * (2 : ℝ) ^ (k - 1) * ((2 : ℝ) ^ bW) ^ k
        ≤ (L + 1 : ℝ) ^ k * (2 : ℝ) ^ k * ((2 : ℝ) ^ bW) ^ k := by gcongr
      _ = ((2 * (L + 1) : ℕ) : ℝ) ^ k * ((2 : ℝ) ^ bW) ^ k := by
          rw [← mul_pow]; push_cast; ring

/-- Pad a length-`L` read-once branching program to length `L' ≥ L` with identity transitions past
`L`. -/
@[expose] def padProgram {S X : Type*} {L L' : ℕ} (_hLL' : L ≤ L') (P : ReadOnceProgram L S X) :
    ReadOnceProgram L' S X where
  start := P.start
  step i s c := if h : i.val < L then P.step ⟨i.val, h⟩ s c else s
  accept := P.accept

theorem eval_padProgram {S X : Type*} {L L' : ℕ} (hLL' : L ≤ L') (P : ReadOnceProgram L S X)
    (x : Fin L' → X) :
    (padProgram hLL' P).eval x = P.eval (fun i => x (Fin.castLE hLL' i)) := by
  have hpref : ∀ m ≤ L', runInterval (padProgram hLL' P) 0 m P.start x =
      if m ≤ L then runInterval P 0 m P.start (fun i => x (Fin.castLE hLL' i))
      else runInterval P 0 L P.start (fun i => x (Fin.castLE hLL' i)) := by
    intro m hm
    induction m with
    | zero =>
      simp only [runInterval_self, Nat.zero_le, ↓reduceIte]
    | succ m ih =>
      have hm' : m < L' := Nat.lt_of_succ_le hm
      rw [runInterval_succ_right _ (Nat.zero_le m) hm', ih hm'.le]
      dsimp only [padProgram]
      by_cases hmL : m < L
      · rw [dite_eq_left hmL, ite_eq_left hmL.le, ite_eq_left (Nat.succ_le_of_lt hmL),
          runInterval_succ_right P (Nat.zero_le m) hmL]
        rfl
      · rw [dite_eq_right hmL, ite_eq_right (by omega : ¬ m + 1 ≤ L)]
        rcases Nat.eq_or_lt_of_le (not_lt.mp hmL) with rfl | hgt
        · rw [ite_eq_left le_rfl]
        · rw [ite_eq_right (not_le.mpr hgt)]
  rw [ReadOnceProgram.eval, ReadOnceProgram.eval, ← runInterval_zero_length,
    ← runInterval_zero_length]
  change P.accept (runInterval (padProgram hLL' P) 0 L' P.start x) = _
  rw [hpref L' le_rfl]
  rcases Nat.eq_or_lt_of_le hLL' with rfl | hlt
  · rw [ite_eq_left le_rfl]
  · rw [ite_eq_right (not_le.mpr hlt)]

/-- Truncating a generator of length `L' ≥ L` to its first `L` coordinates preserves ROBP fooling
error. -/
theorem foolsProgram_truncate {Ω S X : Type*} [Fintype Ω] [Fintype X] [Nonempty X] {L L' : ℕ}
    (hLL' : L ≤ L') (G : Ω → (Fin L' → X)) (P : ReadOnceProgram L S X) {ε : ℝ}
    (hG : (WeightedPRG.ofGenerator G).FoolsProgram (padProgram hLL' P) ε) :
    (WeightedPRG.ofGenerator fun z i => G z (Fin.castLE hLL' i)).FoolsProgram P ε := by
  classical
  have h1 : (WeightedPRG.ofGenerator fun z i => G z (Fin.castLE hLL' i)).evalExpect P =
      (WeightedPRG.ofGenerator G).evalExpect (padProgram hLL' P) := by
    simp only [WeightedPRG.evalExpect, WeightedPRG.expect, WeightedPRG.ofGenerator, eval_padProgram]
    rfl
  have h2 :
      (𝔼 x : Fin L → X, (if P.eval x = true then (1 : ℝ) else 0)) =
      (𝔼 x : Fin L' → X, (if (padProgram hLL' P).eval x = true then (1 : ℝ) else 0)) := by
    simp_rw [eval_padProgram]
    let e : (Fin L' → X) ≃ (Fin L → X) × (Fin (L' - L) → X) :=
      (Equiv.arrowCongr (finCongr (Nat.add_sub_of_le hLL').symm) (Equiv.refl X)).trans
        ((Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl X)).trans
          (Equiv.sumArrowEquivProdArrow (Fin L) (Fin (L' - L)) X))
    rw [← Fintype.expect_equiv e.symm
      (fun p => if P.eval p.fst = true then (1 : ℝ) else 0)
      (fun x => if P.eval (fun i => x (Fin.castLE hLL' i)) = true then (1 : ℝ) else 0)
      (fun p => by
        congr 1; congr 1
        have hfun : p.fst = fun i => e.symm p (Fin.castLE hLL' i) := by
          funext i
          have hfin :
              finSumFinEquiv.symm (finCongr (Nat.add_sub_of_le hLL').symm (Fin.castLE hLL' i)) =
              Sum.inl i := by
            apply finSumFinEquiv.injective
            rw [Equiv.apply_symm_apply]
            ext; rfl
          change p.fst i = Sum.elim p.fst p.snd
            (finSumFinEquiv.symm (finCongr (Nat.add_sub_of_le hLL').symm (Fin.castLE hLL' i)))
          rw [hfin, Sum.elim_inl]
        rw [hfun])]
    rw [Fintype.expect_prod_type]
    refine Finset.expect_congr rfl fun x _ => (Fintype.expect_const _).symm
  rw [WeightedPRG.FoolsProgram, h1, h2]
  exact hG

/-- Truncated unit-weight Nisan base WPRG of length `L` targeting width `w`, using block length
`n₀ = 2 * (3 * Nat.clog 2 L + Nat.clog 2 w + 4)` and `r = Nat.clog 2 L` hash seeds (independent of
the Richardson error exponent `t`), with an explicit computable seed packing from `BitString s₀`
into `Nisan.BitSeed n₀ r`. -/
@[expose] def nisanBaseWPRG (L w : ℕ) :
    WeightedPRG
      (BitString
        (2 * (3 * Nat.clog 2 L + Nat.clog 2 w + 4) +
          Nat.clog 2 L * (3 * (2 * (3 * Nat.clog 2 L + Nat.clog 2 w + 4)) - 1)))
      Bool L :=
  let r := Nat.clog 2 L
  let a := Nat.clog 2 w
  let n₀ := 2 * (3 * r + a + 4)
  have hLL' : L ≤ 2 ^ r * n₀ :=
    (Nat.le_pow_clog (by decide : 1 < 2) L).trans
      (Nat.le_mul_of_pos_right _ (by dsimp only [n₀]; omega))
  let eSeed : BitString (n₀ + r * (3 * n₀ - 1)) ≃ Nisan.BitSeed n₀ r :=
    (bitSplitEquiv n₀ (r * (3 * n₀ - 1))).trans <|
      Equiv.prodCongr (Equiv.refl (BitString n₀)) <|
        blocksEquiv.trans <|
          Equiv.arrowCongr (Equiv.refl (Fin r)) <|
            (Equiv.arrowCongr (finCongr (by omega : 3 * n₀ - 1 = (n₀ + n₀ - 1) + n₀))
              (Equiv.refl Bool)).trans (bitSplitEquiv (n₀ + n₀ - 1) n₀)
  (WeightedPRG.ofGenerator fun z i => Nisan.bitGenerator n₀ r z (Fin.castLE hLL' i)).reindex eSeed

/-- **Unconditional Nisan + Richardson–INW WPRG for Boolean ROBPs**:
for every length `L ≥ 1`, width `w`, and error exponent `t ≥ 1`, instantiating
`exists_richardsonINW_error_reduction` with `nisanBaseWPRG L w` yields a small-bias
`CayleyTower` `τ` such that the concrete Richardson–INW generator
`W = (nisanBaseWPRG L w).richardsonINW _ τ` on `CutConfig L k × BitString (s₀ + 2 + 2 * m * d)`
`(2 : ℝ) ^ (- (t : ℤ))`-fools all width-`w` length-`L` Boolean ROBPs (in both acceptance
probability and full `[0, L)` row-`ℓ₁` transition-matrix norm), with:
* `L₁` weight norm `≤ (2 * (L + 1)) ^ k` (`k = (t + 1) / Nat.log2 (2 * (L + 1)) + 1`), which is
  `poly(L, 2 ^ t)` (polynomial in `L` for `t = O(log L)`),
* base Nisan seed length `s₀ = n₀ + r * (3 * n₀ - 1)` depending ONLY on `L` and `w` (independent
  of `t`), and
* total seed-space size `≤ 2 ^ (s₀ + k * Nat.clog 2 (L + 1) + 2 + 2 * m * d)`, where
  `d = Nat.clog 2 k` and `m = O(t + log(L w) + log(s₀ + 1))`.

In the small-error regime `t ≫ log L`, this strictly beats Nisan's multiplicative `log L * t`
seed-length term. Existence of `τ` uses `exists_cayleyTower`; deterministic space-bounded
`MultiTapeTM` evaluation of `τ` and `W` is not formalized here. -/
theorem exists_nisanRichardson_wprg {L w t : ℕ} (hL : 1 ≤ L) (ht : 1 ≤ t) :
    let r := Nat.clog 2 L
    let a := Nat.clog 2 w
    let n₀ := 2 * (3 * r + a + 4)
    let s₀ := n₀ + r * (3 * n₀ - 1)
    let k := (t + 1) / Nat.log2 (2 * (L + 1)) + 1
    let d := Nat.clog 2 k
    let m := 2 * (t + k * (Nat.clog 2 (L + 1) + 1) + d +
      Nat.clog 2 (w + 1) + Nat.clog 2 (s₀ + 4) + 6)
    ∃ τ : CayleyTower (s₀ + 2) m d,
      (∀ j : Fin d,
        (cubeCayley (τ j)).spectralExpansion ≤ ((s₀ + 2 : ℕ) + 2 * (m : ℝ) * d) / 2 ^ m) ∧
      let W := (nisanBaseWPRG L w).richardsonINW (Nat.le_pow_clog (by decide : 1 < 2) k) τ
      Fintype.card (CutConfig L k × BitString (s₀ + 2 + 2 * m * d)) ≤
        2 ^ (s₀ + k * Nat.clog 2 (L + 1) + 2 + 2 * m * d) ∧
      W.l1Weight ≤ ((2 * (L + 1) : ℕ) : ℝ) ^ k ∧
      (∀ (S : Type) [Fintype S] [DecidableEq S], Fintype.card S ≤ w →
        ∀ (P : ReadOnceProgram L S Bool) (s : S),
          ∑ u : S, |W.intervalMatrix P 0 L s u - intervalProd (stepMatrix P) 0 L s u| ≤
            ((2 : ℝ) ^ t)⁻¹) ∧
      W.FoolsWidth w ((2 : ℝ) ^ t)⁻¹ := by
  intro r a n₀ s₀ k d m
  have hn₀_pos : 1 ≤ n₀ := by dsimp only [n₀]; omega
  have hLL' : L ≤ 2 ^ r * n₀ :=
    (nat_le_two_pow_clog L).trans (Nat.le_mul_of_pos_right _ hn₀_pos)
  let base : WeightedPRG (BitString s₀) Bool L := nisanBaseWPRG L w
  let δ₀ : ℝ := ((8 * L * (L + 1) : ℕ) : ℝ)⁻¹
  have hδ₀_nn : 0 ≤ δ₀ := by positivity
  have hbaseW : ∀ y, |base.weight y| ≤ (2 : ℝ) ^ 0 := fun y => by
    simp only [base, nisanBaseWPRG, WeightedPRG.reindex, WeightedPRG.ofGenerator, abs_one, pow_zero,
      le_refl]
  have hbaseFool : base.FoolsWidth w δ₀ := by
    intro S _ hSw P
    change ((WeightedPRG.ofGenerator fun z i =>
        Nisan.bitGenerator n₀ r z (Fin.castLE hLL' i)).reindex _).FoolsProgram P δ₀
    rw [WeightedPRG.foolsProgram_reindex]
    refine foolsProgram_truncate hLL' (Nisan.bitGenerator n₀ r) P ?_
    rw [WeightedPRG.FoolsProgram, WeightedPRG.evalExpect_ofGenerator,
      show (𝔼 x : Fin (2 ^ r * n₀) → Bool,
        if (padProgram hLL' P).eval x = true then (1 : ℝ) else 0) =
        (Finset.dens {x : BitString (2 ^ r * n₀) | (padProgram hLL' P).eval x = true} : ℝ) from
        Fintype.expect_boole _]
    refine (Nisan.abs_dens_eval_bitGenerator_sub_le n₀ r (padProgram hLL' P)).trans ?_
    have hsqrt : √((2 : ℝ) ^ n₀) = (2 : ℝ) ^ (3 * r + a + 4) := by
      rw [show (2 : ℝ) ^ n₀ = ((2 : ℝ) ^ (3 * r + a + 4)) ^ 2 by
        dsimp only [n₀]; rw [mul_comm, pow_mul]]
      exact Real.sqrt_sq (by positivity)
    rw [hsqrt]
    have hLr : (L : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast nat_le_two_pow_clog L
    have hL1 : (L + 1 : ℝ) ≤ 2 * (2 : ℝ) ^ r := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ one_le_two
      linarith
    have hSw' : (Fintype.card S : ℝ) ≤ (2 : ℝ) ^ a := by
      exact_mod_cast hSw.trans (nat_le_two_pow_clog w)
    have h2r_sub : (2 : ℝ) ^ r - 1 ≤ (2 : ℝ) ^ r := sub_le_self _ zero_le_one
    have hden_pos : (0 : ℝ) < 2 * (2 : ℝ) ^ (3 * r + a + 4) := by positivity
    have hδ_pos : (0 : ℝ) < ((8 * L * (L + 1) : ℕ) : ℝ) := by positivity
    rw [show δ₀ = (((8 * L * (L + 1) : ℕ) : ℝ))⁻¹ from rfl, div_le_iff₀ hden_pos,
      ← div_eq_inv_mul, le_div_iff₀ hδ_pos]
    have hpow_expand :
        2 * (2 : ℝ) ^ (3 * r + a + 4) = 32 * ((2 : ℝ) ^ r) ^ 3 * (2 : ℝ) ^ a := by
      have h1 : (2 : ℝ) ^ (3 * r + a + 4) = ((2 : ℝ) ^ r) ^ 3 * (2 : ℝ) ^ a * 16 := by
        rw [pow_add, pow_add, mul_comm 3 r, pow_mul]; norm_num
      linarith
    rw [hpow_expand]
    have hmul_le : ((2 : ℝ) ^ r - 1) * (Fintype.card S : ℝ) * ((8 * L * (L + 1) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ r * (2 : ℝ) ^ a * (8 * (2 : ℝ) ^ r * (2 * (2 : ℝ) ^ r)) := by
      have h2r_nn : (0 : ℝ) ≤ (2 : ℝ) ^ r - 1 := sub_nonneg.mpr (one_le_pow₀ one_le_two)
      have hcast : ((8 * L * (L + 1) : ℕ) : ℝ) = 8 * (L : ℝ) * (L + 1 : ℝ) := by push_cast; ring
      rw [hcast]
      gcongr
    have hrhs : (2 : ℝ) ^ r * (2 : ℝ) ^ a * (8 * (2 : ℝ) ^ r * (2 * (2 : ℝ) ^ r)) ≤
        32 * ((2 : ℝ) ^ r) ^ 3 * (2 : ℝ) ^ a := by
      have hpos : (0 : ℝ) ≤ ((2 : ℝ) ^ r) ^ 3 * (2 : ℝ) ^ a := by positivity
      linarith [show (2 : ℝ) ^ r * (2 : ℝ) ^ a * (8 * (2 : ℝ) ^ r * (2 * (2 : ℝ) ^ r)) =
        16 * (((2 : ℝ) ^ r) ^ 3 * (2 : ℝ) ^ a) by ring]
    exact hmul_le.trans hrhs
  have hsmall : 4 * (L : ℝ) * δ₀ ≤ ((2 * (L + 1) : ℕ) : ℝ)⁻¹ := by
    have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
    have hL1pos : (0 : ℝ) < (L + 1 : ℝ) := by positivity
    dsimp only [δ₀]
    rw [show ((8 * L * (L + 1) : ℕ) : ℝ) = 8 * (L : ℝ) * (L + 1 : ℝ) by push_cast; ring,
      show ((2 * (L + 1) : ℕ) : ℝ) = 2 * (L + 1 : ℝ) by push_cast; ring]
    field_simp
    nlinarith
  obtain ⟨τ, hτ, hcard, hl1, hrow, hfool⟩ :=
    exists_richardsonINW_error_reduction (bW := 0) hL ht base hδ₀_nn hbaseW hbaseFool hsmall
  refine ⟨τ, hτ, ?_, ?_, hrow, hfool⟩
  · simpa only [Nat.add_zero] using hcard
  · simpa only [pow_zero, one_pow, mul_one] using hl1

end Headlines

end Cslib.Crypto.PRG
