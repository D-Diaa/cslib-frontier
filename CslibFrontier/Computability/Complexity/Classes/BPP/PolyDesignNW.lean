/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson
public import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.Sampling
public import CslibFrontier.Foundations.Data.BitString.Enumeration
public import CslibFrontier.Foundations.Data.BitString.List.Binary

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Foundations.Combinatorics.Design.ReedSolomon
import CslibFrontier.Foundations.Data.List.Lookup
import Mathlib.Data.List.GetD
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Explicit Polynomial Nisan–Wigderson Designs and Table Predictors

Uniform Impagliazzo–Wigderson reconstruction and Nisan's `AC⁰` pseudorandom generator require
an explicit prime-field Nisan–Wigderson design whose blocks and pairwise overlaps are computable
in time polynomial in the hard function's input length `nIn` (rather than `2 ^ ℓ`, as in greedy
constructions), with overlap bound `a` so that reconstruction tables have size `2 ^ a`
[NisanWigderson1994], [ImpagliazzoWigderson2001].

This module implements the explicit polynomial design over `ZMod p` for any prime `p ≥ nIn`,
reducing the pairwise overlap bound directly to `Cslib.card_polynomialBlock_inter_le`:
* `Cslib.Complexity.evalPolyMod`: evaluates the base-`p` degree-`≤ a` polynomial indexed by `j`
  at `x` modulo `p`.
* `Cslib.Complexity.polyNWDesign`: the `(p * p, nIn, a, m)` Nisan–Wigderson design whose `j`-th
  block is `{x * p + evalPolyMod p a j x | x < nIn}`, in strictly increasing order.
* `Cslib.Complexity.polyNWGen`: executable generator agreeing with `NisanWigderson.generator` on
  `polyNWDesign`.
* `Cslib.Complexity.polyOverlap`, `Cslib.Complexity.polyBuildTable`,
  `Cslib.Complexity.polyPredict`: executable polynomial-time table builder and next-bit predictor
  agreeing pointwise with `NisanWigderson.trialGuess` on `polyNWDesign`.

## References

* [N. Nisan, A. Wigderson, *Hardness vs randomness*][NisanWigderson1994]
* [R. Impagliazzo, A. Wigderson, *Randomness vs. Time: De-randomization under a Uniform
  Assumption*][ImpagliazzoWigderson2001]
-/

public section

open Turing Turing.MultiTapeTM Finset
open Cslib Cslib.BitString Cslib.Crypto.PRG Cslib.Crypto.PRG.NisanWigderson

namespace Cslib.Complexity

/-! ### 1. Base-`p` Polynomial Evaluation Modulo `p` -/

/-- Evaluate the polynomial of degree `≤ a` whose coefficients are the first `a + 1` base-`p`
digits of `j`, at `x`, modulo `p` (returning `0` when `p = 0`). -/
@[expose] def evalPolyMod (p a j x : ℕ) : ℕ :=
  if p = 0 then 0 else
  match (List.range (a + 1)).foldl
      (fun ((acc, pow), rem) _ =>
        (((acc + (rem % p) * pow) % p, (pow * x) % p), rem / p))
      ((0, 1 % p), j) with
  | ((res, _), _) => res

/-- The first `a + 1` base-`p` digits of `j`, cast to `ZMod p`. -/
private def basePDigits (p a j : ℕ) : Fin (a + 1) → ZMod p :=
  fun r => (((j / p ^ r.val) % p : ℕ) : ZMod p)

theorem evalPolyMod_lt {p : ℕ} (hp : 0 < p) (a j x : ℕ) :
    evalPolyMod p a j x < p := by
  unfold evalPolyMod
  rw [ite_eq_right (by omega : p ≠ 0), List.range_succ, List.foldl_append, List.foldl_cons,
    List.foldl_nil]
  exact Nat.mod_lt _ hp

private theorem evalPolyMod_cast_eq_sum {p : ℕ} (hp : 0 < p) (a j x : ℕ) :
    ((evalPolyMod p a j x : ℕ) : ZMod p) =
      ∑ r : Fin (a + 1), basePDigits p a j r * (x : ZMod p) ^ (r : ℕ) := by
  let step : ((ℕ × ℕ) × ℕ) → ℕ → ((ℕ × ℕ) × ℕ) := fun ((acc, pow), rem) _ =>
    (((acc + (rem % p) * pow) % p, (pow * x) % p), rem / p)
  have hinv : ∀ k,
      let st := (List.range k).foldl step ((0, 1 % p), j)
      ((st.1.1 : ℕ) : ZMod p) =
        ∑ r ∈ Finset.range k, (((j / p ^ r) % p : ℕ) : ZMod p) * (x : ZMod p) ^ r ∧
      ((st.1.2 : ℕ) : ZMod p) = (x : ZMod p) ^ k ∧
      st.2 = j / p ^ k := by
    intro k
    induction k with
    | zero =>
      simp [ZMod.natCast_mod]
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨h1, h2, h3⟩ := ih
      set st := (List.range k).foldl step ((0, 1 % p), j)
      refine ⟨?_, ?_, ?_⟩
      · simp only [step, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, h1, h2, h3,
          Finset.sum_range_succ]
      · simp only [step, ZMod.natCast_mod, Nat.cast_mul, h2, pow_succ]
      · simp only [step, h3, Nat.div_div_eq_div_mul, pow_succ]
  have hfin := (hinv (a + 1)).1
  rw [evalPolyMod, ite_eq_right (by omega : p ≠ 0)]
  dsimp only [basePDigits]
  rw [Fin.sum_univ_eq_sum_range (fun r => (((j / p ^ r) % p : ℕ) : ZMod p) * (x : ZMod p) ^ r)]
  exact hfin

private theorem basePDigits_injective {p a j₁ j₂ : ℕ} (hp : 1 < p)
    (h1 : j₁ < p ^ (a + 1)) (h2 : j₂ < p ^ (a + 1))
    (heq : basePDigits p a j₁ = basePDigits p a j₂) : j₁ = j₂ := by
  have : NeZero p := ⟨by omega⟩
  have hdig : ∀ r < a + 1, (j₁ / p ^ r) % p = (j₂ / p ^ r) % p := by
    intro r hr
    have hc := congrFun heq ⟨r, hr⟩
    dsimp only [basePDigits] at hc
    have hv := congrArg ZMod.val hc
    rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)),
      ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega))] at hv
  have hrec : ∀ k ≤ a + 1, j₁ % p ^ k = j₂ % p ^ k := by
    intro k hk
    induction k with
    | zero => simp [Nat.mod_one]
    | succ k ih =>
      have hk_prev := ih (by omega)
      have hdk := hdig k (by omega)
      have hsplit (n : ℕ) : n % p ^ (k + 1) = n % p ^ k + p ^ k * ((n / p ^ k) % p) := by
        have hdm := Nat.div_add_mod (n % (p ^ k * p)) (p ^ k)
        rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod] at hdm
        rw [pow_succ]
        omega
      rw [hsplit j₁, hsplit j₂, hk_prev, hdk]
  have hfin := hrec (a + 1) le_rfl
  rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hfin

/-! ### 2. The Explicit Polynomial Nisan–Wigderson Design -/

/-- The strictly increasing block-index embedding `x ↦ x * p + evalPolyMod p a j x` into
`Fin (p * p)`. -/
@[expose] def polyPointEmb {p nIn : ℕ} (hp : 0 < p) (hn : nIn ≤ p) (a j : ℕ) :
    Fin nIn ↪o Fin (p * p) :=
  OrderEmbedding.ofStrictMono
    (fun x : Fin nIn =>
      ⟨x.val * p + evalPolyMod p a j x.val, by
        have hlt := evalPolyMod_lt hp a j x.val
        have hxp : (x.val + 1) * p ≤ p * p := Nat.mul_le_mul_right p (by omega)
        nlinarith⟩)
    (fun x y hxy => by
      change x.val * p + evalPolyMod p a j x.val < y.val * p + evalPolyMod p a j y.val
      have hx := evalPolyMod_lt hp a j x.val
      have hstep : (x.val + 1) * p ≤ y.val * p := Nat.mul_le_mul_right p (by omega)
      nlinarith)

/-- **Explicit polynomial Nisan–Wigderson design** over `ZMod p` for prime `p ≥ nIn`:
universe `p * p`, block size `nIn`, overlap bound `a`, and `m ≤ p ^ (a + 1)` blocks.
The pairwise intersection bound is proved via `Cslib.card_polynomialBlock_inter_le`. -/
@[expose] def polyNWDesign {p nIn a m : ℕ} (hp : p.Prime) (hn : nIn ≤ p) (hm : m ≤ p ^ (a + 1)) :
    Design (p * p) nIn a m where
  block j := Finset.univ.map (polyPointEmb hp.pos hn a j.val).toEmbedding
  card_block j := by simp
  card_inter_le {i j} hij := by
    classical
    have : Fact p.Prime := ⟨hp⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    have hne : basePDigits p a i.val ≠ basePDigits p a j.val := fun h =>
      hij (Fin.ext (basePDigits_injective hp.one_lt (lt_of_lt_of_le i.isLt hm)
        (lt_of_lt_of_le j.isLt hm) h))
    have hmem_block : ∀ (k : ℕ) (pt : Fin (p * p)),
        pt ∈ Finset.univ.map (polyPointEmb hp.pos hn a k).toEmbedding →
        (((pt.val / p : ℕ) : ZMod p), ((pt.val % p : ℕ) : ZMod p)) ∈
          polynomialBlock (ZMod p) (a + 1) (basePDigits p a k) := by
      intro k pt hpt
      simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding] at hpt
      obtain ⟨x, hx⟩ := hpt
      have hxv : x.val * p + evalPolyMod p a k x.val = pt.val := congrArg Fin.val hx
      have hrem := evalPolyMod_lt hp.pos a k x.val
      have hdiv : pt.val / p = x.val := by
        rw [← hxv, Nat.mul_comm x.val p, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hrem, add_zero]
      have hmod : pt.val % p = evalPolyMod p a k x.val := by
        rw [← hxv, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrem]
      rw [mem_polynomialBlock, hdiv, hmod]
      exact evalPolyMod_cast_eq_sum hp.pos a k x.val
    refine (Finset.card_le_card_of_injOn
      (t := polynomialBlock (ZMod p) (a + 1) (basePDigits p a i.val) ∩
        polynomialBlock (ZMod p) (a + 1) (basePDigits p a j.val))
      (fun pt : Fin (p * p) => (((pt.val / p : ℕ) : ZMod p), ((pt.val % p : ℕ) : ZMod p)))
      (fun pt hpt => ?_) (fun pt₁ _ pt₂ _ heq => ?_)).trans
      (by simpa only [Nat.add_sub_cancel] using card_polynomialBlock_inter_le hne)
    · rw [Finset.mem_coe, Finset.mem_inter] at hpt ⊢
      exact ⟨hmem_block i.val pt hpt.1, hmem_block j.val pt hpt.2⟩
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 heq
      have hd1 : pt₁.val / p < p := Nat.div_lt_of_lt_mul pt₁.isLt
      have hd2 : pt₂.val / p < p := Nat.div_lt_of_lt_mul pt₂.isLt
      have hm1 : pt₁.val % p < p := Nat.mod_lt _ hp.pos
      have hm2 : pt₂.val % p < p := Nat.mod_lt _ hp.pos
      have hdiv : pt₁.val / p = pt₂.val / p := by
        have hv := congrArg ZMod.val h1
        rwa [ZMod.val_natCast_of_lt hd1, ZMod.val_natCast_of_lt hd2] at hv
      have hmod : pt₁.val % p = pt₂.val % p := by
        have hv := congrArg ZMod.val h2
        rwa [ZMod.val_natCast_of_lt hm1, ZMod.val_natCast_of_lt hm2] at hv
      exact Fin.ext (by
        have e1 := Nat.div_add_mod pt₁.val p
        have e2 := Nat.div_add_mod pt₂.val p
        rw [hdiv, hmod] at e1
        omega)

/-- Executable seed restriction onto block `j` of `polyNWDesign`. -/
@[expose] def polyRestrict (p nIn a j : ℕ) (z : List Bool) : List Bool :=
  (List.range nIn).map fun x => z.getD (x * p + evalPolyMod p a j x) false

/-- Executable Nisan–Wigderson generator using `polyNWDesign`. -/
@[expose] def polyNWGen (p nIn a mOut : ℕ) (f : List Bool → Bool) (z : List Bool) : List Bool :=
  (List.range mOut).map fun j => f (polyRestrict p nIn a j z)

theorem orderEmbOfFin_polyNWDesign {p nIn a m : ℕ} (hp : p.Prime) (hn : nIn ≤ p)
    (hm : m ≤ p ^ (a + 1)) (j : Fin m) :
    ((polyNWDesign hp hn hm).block j).orderEmbOfFin ((polyNWDesign hp hn hm).card_block j) =
      polyPointEmb hp.pos hn a j.val := by
  refine RelEmbedding.ext fun x => ?_
  exact congrFun (Finset.orderEmbOfFin_unique ((polyNWDesign hp hn hm).card_block j)
    (fun y => by simp [polyNWDesign]) (polyPointEmb hp.pos hn a j.val).strictMono).symm x

/-- `polyNWDesign` restricts a seed onto coordinate `x` of block `j` via `polyPointEmb`. -/
theorem polyNWDesign_restrict {p nIn a m : ℕ} (hp : p.Prime) (hn : nIn ≤ p)
    (hm : m ≤ p ^ (a + 1)) (j : Fin m) (z : BitString (p * p)) (x : Fin nIn) :
    (polyNWDesign hp hn hm).restrict j z x = z (polyPointEmb hp.pos hn a j.val x) := by
  rw [Design.restrict_apply, orderEmbOfFin_polyNWDesign]

/-- `polyRestrict` computes the exact block restriction of `polyNWDesign`. -/
theorem ofFn_restrict_polyNWDesign {p nIn a m : ℕ} (hp : p.Prime) (hn : nIn ≤ p)
    (hm : m ≤ p ^ (a + 1)) (j : Fin m) (z : Fin (p * p) → Bool) :
    List.ofFn ((polyNWDesign hp hn hm).restrict j z) =
      polyRestrict p nIn a j.val (List.ofFn z) := by
  refine List.ext_getElem (by simp [polyRestrict]) fun x hx₁ hx₂ => ?_
  have hx : x < nIn := by simpa using hx₁
  simp only [List.getElem_ofFn, Design.restrict, orderEmbOfFin_polyNWDesign, polyRestrict,
    List.getElem_map, List.getElem_range]
  have hlt : x * p + evalPolyMod p a j.val x < p * p :=
    (polyPointEmb hp.pos hn a j.val ⟨x, hx⟩).isLt
  rw [List.getD_ofFn_of_lt z hlt false]
  rfl

/-- `polyNWGen` computes the exact Nisan–Wigderson generator of `polyNWDesign`. -/
theorem ofFn_generator_polyNWDesign {p nIn a m : ℕ} (hp : p.Prime) (hn : nIn ≤ p)
    (hm : m ≤ p ^ (a + 1)) (f : List Bool → Bool) (z : Fin (p * p) → Bool) :
    List.ofFn (generator (polyNWDesign hp hn hm) (fun u => f (List.ofFn u)) z) =
      polyNWGen p nIn a m f (List.ofFn z) := by
  refine List.ext_getElem (by simp [polyNWGen]) fun j hj₁ hj₂ => ?_
  have hj : j < m := by simpa using hj₁
  simp only [List.getElem_ofFn, polyNWGen, List.getElem_map, List.getElem_range]
  change f (List.ofFn ((polyNWDesign hp hn hm).restrict ⟨j, hj⟩ z)) = _
  rw [ofFn_restrict_polyNWDesign hp hn hm ⟨j, hj⟩ z]

/-! ### 3. Executable Overlap Tables and Next-Bit Predictor -/

/-- Coordinates `x < nIn` where block `pos` and block `j` agree. -/
@[expose] def polyOverlap (p nIn a pos j : ℕ) : List ℕ :=
  (List.range nIn).filter fun x => decide (evalPolyMod p a pos x = evalPolyMod p a j x)

/-- Build the `2 ^ min |ov| a`-bit truth table for earlier output bit `j < pos` of `polyNWDesign`
given oracle `f` and seed `seed` outside block `pos`. -/
@[expose] def polyBuildTable (p nIn a pos j : ℕ) (f : List Bool → Bool) (seed : List Bool) :
    List Bool :=
  let ov := polyOverlap p nIn a pos j
  (BitString.enumList (min ov.length a)).map fun u =>
    f ((List.range nIn).map fun x =>
      if evalPolyMod p a pos x = evalPolyMod p a j x then
        u.getD (ov.idxOf x) false
      else
        seed.getD (x * p + evalPolyMod p a j x) false)

/-- Indexing `BitString.enumList u.length` at `BitString.binaryValue u.reverse` recovers `u`. -/
theorem getElem_enumList_binaryValue_reverse (u : List Bool)
    (hlt : BitString.binaryValue u.reverse < (BitString.enumList u.length).length) :
    (BitString.enumList u.length)[BitString.binaryValue u.reverse]'hlt = u := by
  induction u with
  | nil => rfl
  | cons b tl ih =>
    have hval : BitString.binaryValue (b :: tl).reverse =
        2 * BitString.binaryValue tl.reverse + b.toNat := by
      simp [List.reverse_cons, BitString.binaryValue, List.foldl_append]
    have htl_lt : BitString.binaryValue tl.reverse < (BitString.enumList tl.length).length := by
      rw [BitString.length_enumList]
      simpa only [List.length_reverse] using BitString.binaryValue_lt_two_pow tl.reverse
    have hflat : ∀ (L : List (List Bool)) (k : ℕ) (hk : k < L.length) (c : Bool)
        (h2 : 2 * k + c.toNat < (L.flatMap fun w => [false :: w, true :: w]).length),
        (L.flatMap fun w => [false :: w, true :: w])[2 * k + c.toNat]'h2 = c :: L[k]'hk := by
      intro L
      induction L with
      | nil => intro k hk; cases hk
      | cons hd rest ihL =>
        intro k hk c h2
        rcases k with _ | k'
        · cases c <;> rfl
        · have hk' : k' < rest.length := by simpa using hk
          have h2' : 2 * k' + c.toNat < (rest.flatMap fun w => [false :: w, true :: w]).length := by
            simp only [List.flatMap_cons, List.length_append, List.length_cons,
              List.length_nil] at h2
            omega
          have hstep : (List.flatMap (fun w => [false :: w, true :: w]) (hd :: rest))[
              2 * (k' + 1) + c.toNat]'h2 =
              (rest.flatMap fun w => [false :: w, true :: w])[2 * k' + c.toNat]'h2' := by
            simp only [List.flatMap_cons, List.cons_append, List.nil_append]
            have hidx_eq : 2 * (k' + 1) + c.toNat = (2 * k' + c.toNat) + 1 + 1 := by omega
            calc ((false :: hd) :: (true :: hd) :: rest.flatMap fun w => [false :: w, true :: w])[
                  2 * (k' + 1) + c.toNat]'h2
                = ((false :: hd) :: (true :: hd) :: rest.flatMap fun w => [false :: w, true :: w])[
                    (2 * k' + c.toNat) + 1 + 1]'(hidx_eq ▸ h2) := by congr 1
              _ = (rest.flatMap fun w => [false :: w, true :: w])[2 * k' + c.toNat]'h2' := rfl
          rw [hstep, ihL k' hk' c h2']
          rfl
    have heq : (BitString.enumList (b :: tl).length)[BitString.binaryValue (b :: tl).reverse]'hlt =
        ((BitString.enumList tl.length).flatMap fun w => [false :: w, true :: w])[
          2 * BitString.binaryValue tl.reverse + b.toNat]'(by
            rw [← hval, ← BitString.enumList_succ]; exact hlt) := by
      have hlist : BitString.enumList (b :: tl).length =
          (BitString.enumList tl.length).flatMap fun w => [false :: w, true :: w] :=
        BitString.enumList_succ tl.length
      simp only [hlist, hval]
    rw [heq, hflat _ _ htl_lt b, ih htl_lt]

/-- Evaluate the next-bit predictor from saved overlap tables `tables`, candidate bit `candBit`,
padding `pad`, and test `test`. -/
@[expose] def polyPredict (p nIn a mOut pos : ℕ) (tables : List (List Bool)) (candBit : Bool)
    (pad : List Bool) (test : List Bool → Bool) (inp : List Bool) : Bool :=
  let y := (List.range mOut).map fun j =>
    if j < pos then
      let ov := polyOverlap p nIn a pos j
      let u := ov.map fun x => inp.getD x false
      (tables.getD j []).getD (BitString.boundedBinaryValue (2 ^ a) u.reverse) false
    else if j = pos then
      candBit
    else
      pad.getD j false
  if test y then candBit else !candBit

theorem length_polyOverlap_le {p nIn a m : ℕ} (hp : p.Prime) (hn : nIn ≤ p)
    (hm : m ≤ p ^ (a + 1)) {pos j : Fin m} (hne : pos ≠ j) :
    (polyOverlap p nIn a pos.val j.val).length ≤ a := by
  classical
  have hsub : (polyOverlap p nIn a pos.val j.val).length ≤
      #((polyNWDesign hp hn hm).block pos ∩ (polyNWDesign hp hn hm).block j) := by
    unfold polyOverlap
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    refine Finset.card_le_card_of_injOn
      (fun x => if hx : x < nIn then polyPointEmb hp.pos hn a pos.val ⟨x, hx⟩
        else ⟨0, Nat.mul_pos hp.pos hp.pos⟩)
      (fun x hx => ?_) (fun x hx y hy heq => ?_)
    · simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, List.mem_range,
        decide_eq_true_eq] at hx
      dsimp only
      rw [dite_eq_left hx.1]
      simp only [Finset.mem_coe, Finset.mem_inter, polyNWDesign, Finset.mem_map, Finset.mem_univ,
        true_and, RelEmbedding.coe_toEmbedding]
      refine ⟨⟨⟨x, hx.1⟩, rfl⟩, ⟨⟨x, hx.1⟩, Fin.ext ?_⟩⟩
      change x * p + evalPolyMod p a j.val x = x * p + evalPolyMod p a pos.val x
      rw [hx.2]
    · simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, List.mem_range,
        decide_eq_true_eq] at hx hy
      dsimp only at heq
      rw [dite_eq_left hx.1, dite_eq_left hy.1] at heq
      have := (polyPointEmb hp.pos hn a pos.val).injective heq
      exact congrArg Fin.val this
  exact hsub.trans ((polyNWDesign hp hn hm).card_inter_le hne)

private theorem polyPointEmb_mem_block_iff {p nIn a m : ℕ} (hp : p.Prime) (hn : nIn ≤ p)
    (hm : m ≤ p ^ (a + 1)) (pos : Fin m) (j : ℕ) (x : Fin nIn) :
    polyPointEmb hp.pos hn a j x ∈ (polyNWDesign hp hn hm).block pos ↔
      evalPolyMod p a pos.val x.val = evalPolyMod p a j x.val := by
  simp only [polyNWDesign, Finset.mem_map, Finset.mem_univ, true_and,
    RelEmbedding.coe_toEmbedding]
  constructor
  · rintro ⟨x', hx'⟩
    have hval : x'.val * p + evalPolyMod p a pos.val x'.val = x.val * p + evalPolyMod p a j x.val :=
      congrArg Fin.val hx'
    have hdiv (k y : ℕ) : (y * p + evalPolyMod p a k y) / p = y := by
      rw [Nat.mul_comm y p, Nat.mul_add_div hp.pos,
        Nat.div_eq_of_lt (evalPolyMod_lt hp.pos a k y), add_zero]
    have hxe : x'.val = x.val := by
      rw [← hdiv pos.val x'.val, hval, hdiv j x.val]
    rw [hxe] at hval
    omega
  · intro hagree
    exact ⟨x, Fin.ext (by
      change x.val * p + evalPolyMod p a pos.val x.val = x.val * p + evalPolyMod p a j x.val
      rw [hagree])⟩

private theorem orderIsoOfFin_symm_polyPointEmb {p nIn a m : ℕ} (hp : p.Prime) (hn : nIn ≤ p)
    (hm : m ≤ p ^ (a + 1)) (pos : Fin m) (j : ℕ) (x : Fin nIn)
    (hmem : polyPointEmb hp.pos hn a j x ∈ (polyNWDesign hp hn hm).block pos) :
    (((polyNWDesign hp hn hm).block pos).orderIsoOfFin
        ((polyNWDesign hp hn hm).card_block pos)).symm ⟨_, hmem⟩ = x := by
  set D := polyNWDesign hp hn hm
  have hagree := (polyPointEmb_mem_block_iff hp hn hm pos j x).mp hmem
  have hpt_eq : (D.block pos).orderEmbOfFin (D.card_block pos) x =
      polyPointEmb hp.pos hn a j x := by
    rw [orderEmbOfFin_polyNWDesign hp hn hm pos]
    exact Fin.ext (by
      change x.val * p + evalPolyMod p a pos.val x.val = x.val * p + evalPolyMod p a j x.val
      rw [hagree])
  have hpos_eq : (D.block pos).orderEmbOfFin (D.card_block pos)
      (((D.block pos).orderIsoOfFin (D.card_block pos)).symm ⟨_, hmem⟩) =
        polyPointEmb hp.pos hn a j x := by
    rw [← Finset.coe_orderIsoOfFin_apply]
    exact congrArg Subtype.val
      (((D.block pos).orderIsoOfFin (D.card_block pos)).apply_symm_apply ⟨_, hmem⟩)
  exact ((D.block pos).orderEmbOfFin (D.card_block pos)).injective (hpos_eq.trans hpt_eq.symm)

/-- **`polyPredict` with `polyBuildTable` equals `trialGuess` pointwise.** -/
theorem polyPredict_eq_trialGuess {p nIn a m : ℕ} (hp : p.Prime) (hn : nIn ≤ p)
    (hm : m ≤ p ^ (a + 1)) (f : List Bool → Bool) (test : List Bool → Bool) (t : Trial (p * p) m)
    (inp : BitString nIn) :
    let tables := (List.range t.pos.val).map fun j =>
      polyBuildTable p nIn a t.pos.val j f (List.ofFn t.seed)
    polyPredict p nIn a m t.pos.val tables t.bit (List.ofFn t.pad) test (List.ofFn inp) =
      trialGuess (polyNWDesign hp hn hm) (fun u => f (List.ofFn u))
        (fun y => test (List.ofFn y)) t inp := by
  intro tables
  set D := polyNWDesign hp hn hm
  unfold polyPredict trialGuess nextBitGuess
  have hy_eq :
      ((List.range m).map fun j =>
        if j < t.pos.val then
          let ov := polyOverlap p nIn a t.pos.val j
          let u := ov.map fun x => (List.ofFn inp).getD x false
          (tables.getD j []).getD (BitString.boundedBinaryValue (2 ^ a) u.reverse) false
        else if j = t.pos.val then t.bit else (List.ofFn t.pad).getD j false) =
      List.ofFn (fun j : Fin m =>
        if h : (j : ℕ) < t.pos then
          (Fin.take t.pos t.pos.isLt.le (generator D
            (fun u => f (List.ofFn u)) (D.extend t.pos inp t.seed))) ⟨j, h⟩
        else if j = t.pos then t.bit else t.pad j) := by
    refine List.ext_getElem (by simp) fun j hj₁ hj₂ => ?_
    have hjm : j < m := by simpa using hj₁
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    by_cases hlt : j < t.pos.val
    · rw [ite_eq_left hlt, dite_eq_left hlt]
      simp only [Fin.take_apply, generator]
      set ov := polyOverlap p nIn a t.pos.val j
      have hov_le : ov.length ≤ a :=
        length_polyOverlap_le hp hn hm (pos := t.pos) (j := ⟨j, hjm⟩)
          (fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega)
      set u := ov.map fun x => (List.ofFn inp).getD x false
      have hu_len : u.length = ov.length := List.length_map _
      have hu_val_lt : BitString.binaryValue u.reverse < 2 ^ ov.length := by
        simpa only [List.length_reverse, hu_len] using BitString.binaryValue_lt_two_pow u.reverse
      have hu_val_le : BitString.binaryValue u.reverse ≤ 2 ^ a :=
        (hu_val_lt.trans_le (Nat.pow_le_pow_right (by norm_num) hov_le)).le
      have htab_get :
          tables.getD j [] = polyBuildTable p nIn a t.pos.val j f (List.ofFn t.seed) := by
        simp only [tables, List.getD_map_range _ [] hlt]
      rw [htab_get, BitString.boundedBinaryValue_eq, Nat.min_eq_right hu_val_le]
      unfold polyBuildTable
      dsimp only
      rw [min_eq_left hov_le]
      have hidx_lt : BitString.binaryValue u.reverse < (BitString.enumList ov.length).length := by
        rw [BitString.length_enumList]; exact hu_val_lt
      rw [List.getD_eq_getElem _ false (by rw [List.length_map]; exact hidx_lt), List.getElem_map]
      have henum_get :
          (BitString.enumList ov.length)[BitString.binaryValue u.reverse]'hidx_lt = u := by
        simpa only [hu_len] using getElem_enumList_binaryValue_reverse u (hu_len.symm ▸ hidx_lt)
      rw [henum_get]
      change f _ = f (List.ofFn (D.restrict (Fin.castLE t.pos.isLt.le ⟨j, hlt⟩)
        (D.extend t.pos inp t.seed)))
      congr 1
      rw [ofFn_restrict_polyNWDesign hp hn hm (Fin.castLE t.pos.isLt.le ⟨j, hlt⟩)]
      unfold polyRestrict
      refine List.ext_getElem (by simp) fun x hx₁ hx₂ => ?_
      have hx : x < nIn := by simpa using hx₁
      simp only [List.getElem_map, List.getElem_range, Fin.val_castLE]
      set pt : Fin (p * p) := polyPointEmb hp.pos hn a j ⟨x, hx⟩
      rw [show x * p + evalPolyMod p a j x = pt.val from rfl,
        List.getD_ofFn_of_lt (D.extend t.pos inp t.seed) pt.isLt false]
      change _ = D.extend t.pos inp t.seed pt
      unfold Design.extend
      by_cases hmem : pt ∈ D.block t.pos
      · have hagree := (polyPointEmb_mem_block_iff hp hn hm t.pos j ⟨x, hx⟩).mp hmem
        have hx_ov : x ∈ ov := by
          simp only [ov, polyOverlap, List.mem_filter, List.mem_range, decide_eq_true_eq]
          exact ⟨hx, hagree⟩
        have hidx_ov : ov.idxOf x < ov.length := List.idxOf_lt_length_of_mem hx_ov
        rw [dite_eq_left hmem, ite_eq_left hagree,
          List.getD_eq_getElem _ false (by simpa [u] using hidx_ov)]
        dsimp only [u]
        rw [List.getElem_map, List.getElem_idxOf hidx_ov, List.getD_ofFn_of_lt inp hx false,
          orderIsoOfFin_symm_polyPointEmb hp hn hm t.pos j ⟨x, hx⟩ hmem]
      · have hne : evalPolyMod p a t.pos.val x ≠ evalPolyMod p a j x :=
          fun hagree => hmem ((polyPointEmb_mem_block_iff hp hn hm t.pos j ⟨x, hx⟩).mpr hagree)
        rw [dite_eq_right hmem, ite_eq_right hne, List.getD_ofFn_of_lt t.seed pt.isLt false]
    · rw [ite_eq_right hlt, dite_eq_right hlt]
      by_cases heq : j = t.pos.val
      · rw [ite_eq_left heq, ite_eq_left (Fin.ext heq : (⟨j, hjm⟩ : Fin m) = t.pos)]
      · rw [ite_eq_right heq, ite_eq_right (fun h => heq (congrArg Fin.val h)),
          List.getD_ofFn_of_lt t.pad hjm false]
  rw [hy_eq]

/-! ### 4. Uniform Polynomial-Time Certificates -/

section PolyTime

open ComputableInPolyTime

variable {α : Type} {input : α ↪ List Bool}

/-- `evalPolyMod` is polynomial-time in unary parameters. -/
@[fun_prop]
theorem computableInPolyTime_evalPolyMod {p a j x : α → ℕ}
    (hp : ComputableInPolyTime p input encUnary)
    (ha : ComputableInPolyTime a input encUnary)
    (hj : ComputableInPolyTime j input encUnary)
    (hx : ComputableInPolyTime x input encUnary) :
    ComputableInPolyTime (fun u => evalPolyMod (p u) (a u) (j u) (x u)) input encUnary := by
  let encS := encProd (encProd encUnary encUnary) encUnary
  let stepFn (px : ℕ × ℕ) (st : (ℕ × ℕ) × ℕ) (_ : ℕ) : (ℕ × ℕ) × ℕ :=
    if px.1 = 0 then ((0, 0), 0) else
    (((st.1.1 + (st.2 % px.1) * st.1.2) % px.1, (st.1.2 * px.2) % px.1), st.2 / px.1)
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) × ℕ => stepFn q.1.1 q.1.2 q.2)
      (encProd (encProd (encProd encUnary encUnary) encS) encUnary) encS := by
    dsimp only [stepFn, encS]
    have h0 : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) × ℕ => decide (q.1.1.1 = 0))
        (encProd (encProd (encProd encUnary encUnary) encS) encUnary) encBool := by fun_prop
    have helse : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) × ℕ =>
          (((q.1.2.1.1 + (q.1.2.2 % q.1.1.1) * q.1.2.1.2) % q.1.1.1,
            (q.1.2.1.2 * q.1.1.2) % q.1.1.1), q.1.2.2 / q.1.1.1))
        (encProd (encProd (encProd encUnary encUnary) encS) encUnary) encS := by
      dsimp only [encS]; fun_prop
    exact ite_decide h0 (const ((0, 0), 0)) helse
  have hsz : PolyBounded (fun u => (input u).length)
      (fun u => 4 * (p u + 1) + 2 * (p u + 1) + j u + 10) := by
    have h1 := hp.polyBounded.add (.const 1)
    have h2 := hj.polyBounded
    exact (((PolyBounded.const 4).mul h1).add ((PolyBounded.const 2).mul h1)).add
      (h2.add (.const 10))
  have hinit : ComputableInPolyTime (fun u => ((0, 1 % p u), j u)) input encS :=
    ((const 0).prod (unary_mod' (const 1) hp)).prod hj
  have hlist : ComputableInPolyTime (fun u => List.range (a u + 1)) input (encList encUnary) :=
    unary_range' (unary_add' ha (const 1))
  have hfold := (foldlWith_spec (encA := encUnary) (encL := encList encUnary) (encB := encS)
    (par := fun u => (p u, x u)) (list := fun u => List.range (a u + 1))
    (init := fun u => ((0, 1 % p u), j u)) (step := stepFn)
    (hp.prod hx) hlist hinit hstep
    (fun u _ st => st.1.1 ≤ p u ∧ st.1.2 ≤ p u + 1 ∧ st.2 ≤ j u)
    (fun u => ⟨Nat.zero_le _, (Nat.mod_le 1 (p u)).trans (by omega), le_rfl⟩)
    (fun u _ st _ _ h => by
      dsimp only [stepFn]
      split_ifs with hp0
      · exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
      · have hpos : 0 < p u := Nat.pos_of_ne_zero hp0
        exact ⟨(Nat.mod_lt _ hpos).le, (Nat.mod_lt _ hpos).le.trans (by omega),
          (Nat.div_le_self _ _).trans h.2.2⟩)
    hsz (fun u _ st _ h => by
      simp only [encS, length_encProd, encUnary_apply, List.length_replicate]
      omega)).1
  have hres := ite_decide (decide_eq' hp (const 0)) (const 0) hfold.fst'.fst'
  convert hres using 1
  funext u
  unfold evalPolyMod
  by_cases hp0 : p u = 0
  · simp [hp0]
  · simp only [hp0, ↓reduceIte]
    have hfeq : stepFn (p u, x u) =
        fun ((acc, pow), rem) (_ : ℕ) =>
          (((acc + (rem % p u) * pow) % p u, (pow * x u) % p u), rem / p u) := by
      funext ⟨⟨acc, pow⟩, rem⟩ _
      simp [stepFn, hp0]
    rw [hfeq]

/-- `polyRestrict` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_polyRestrict {p nIn a j : α → ℕ} {z : α → List Bool}
    (hp : ComputableInPolyTime p input encUnary)
    (hnIn : ComputableInPolyTime nIn input encUnary)
    (ha : ComputableInPolyTime a input encUnary)
    (hj : ComputableInPolyTime j input encUnary)
    (hz : ComputableInPolyTime z input encBits) :
    ComputableInPolyTime (fun u => polyRestrict (p u) (nIn u) (a u) (j u) (z u)) input encBits := by
  unfold polyRestrict
  refine mapToBitsWithInput (unary_range' hnIn) ?_
  fun_prop

/-- `polyNWGen` is polynomial-time uniformly in any oracle `f` certified jointly with the input. -/
theorem computableInPolyTime_polyNWGen {p nIn a mOut : α → ℕ} {f : α → List Bool → Bool}
    {z : α → List Bool}
    (hp : ComputableInPolyTime p input encUnary)
    (hnIn : ComputableInPolyTime nIn input encUnary)
    (ha : ComputableInPolyTime a input encUnary)
    (hmOut : ComputableInPolyTime mOut input encUnary)
    (hf : ComputableInPolyTime (fun q : α × List Bool => f q.1 q.2)
      (encProd input encBits) encBool)
    (hz : ComputableInPolyTime z input encBits) :
    ComputableInPolyTime (fun u => polyNWGen (p u) (nIn u) (a u) (mOut u) (f u) (z u))
      input encBits := by
  unfold polyNWGen
  refine mapToBitsWithInput (unary_range' hmOut) ?_
  exact hf.comp ((fst _ _).prod (computableInPolyTime_polyRestrict (hp.comp (fst _ _))
    (hnIn.comp (fst _ _)) (ha.comp (fst _ _)) (snd _ _) (hz.comp (fst _ _))))

/-- `polyOverlap` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_polyOverlap {p nIn a pos j : α → ℕ}
    (hp : ComputableInPolyTime p input encUnary)
    (hnIn : ComputableInPolyTime nIn input encUnary)
    (ha : ComputableInPolyTime a input encUnary)
    (hpos : ComputableInPolyTime pos input encUnary)
    (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun u => polyOverlap (p u) (nIn u) (a u) (pos u) (j u))
      input (encList encUnary) := by
  unfold polyOverlap
  refine filterWithInput (unary_range' hnIn) ?_
  exact decide_eq'
    (computableInPolyTime_evalPolyMod (hp.comp (fst _ _)) (ha.comp (fst _ _))
      (hpos.comp (fst _ _)) (snd _ _))
    (computableInPolyTime_evalPolyMod (hp.comp (fst _ _)) (ha.comp (fst _ _))
      (hj.comp (fst _ _)) (snd _ _))

/-- `polyBuildTable` is polynomial-time for a fixed constant overlap bound `a`. -/
theorem computableInPolyTime_polyBuildTable (a : ℕ) {p nIn pos j : α → ℕ}
    {f : α → List Bool → Bool} {seed : α → List Bool}
    (hp : ComputableInPolyTime p input encUnary)
    (hnIn : ComputableInPolyTime nIn input encUnary)
    (hpos : ComputableInPolyTime pos input encUnary)
    (hj : ComputableInPolyTime j input encUnary)
    (hf : ComputableInPolyTime (fun q : α × List Bool => f q.1 q.2)
      (encProd input encBits) encBool)
    (hseed : ComputableInPolyTime seed input encBits) :
    ComputableInPolyTime (fun u => polyBuildTable (p u) (nIn u) a (pos u) (j u) (f u) (seed u))
      input encBits := by
  unfold polyBuildTable
  let ov (u : α) := polyOverlap (p u) (nIn u) a (pos u) (j u)
  have hov : ComputableInPolyTime ov input (encList encUnary) :=
    computableInPolyTime_polyOverlap hp hnIn (const a) hpos hj
  have hlen : ComputableInPolyTime (fun u => min (ov u).length a) input encUnary :=
    unary_min' ((length_list encUnary).comp hov) (const a)
  have hbd : PolyBounded (fun u => (input u).length) (fun u => 2 ^ min (ov u).length a) :=
    (PolyBounded.const (2 ^ a)).mono fun u => Nat.pow_le_pow_right (by norm_num) (min_le_right _ _)
  have henum := bitsEnumList_of_polyBounded hlen hbd
  have harg : ComputableInPolyTime (fun q : α × List Bool =>
      (List.range (nIn q.1)).map fun x =>
        if evalPolyMod (p q.1) a (pos q.1) x = evalPolyMod (p q.1) a (j q.1) x then
          q.2.getD ((ov q.1).idxOf x) false
        else
          (seed q.1).getD (x * p q.1 + evalPolyMod (p q.1) a (j q.1) x) false)
      (encProd input encBits) encBits := by
    refine mapToBitsWithInput (unary_range' (hnIn.comp (fst _ _))) ?_
    have hcond : ComputableInPolyTime (fun q : (α × List Bool) × ℕ =>
        decide (evalPolyMod (p q.1.1) a (pos q.1.1) q.2 = evalPolyMod (p q.1.1) a (j q.1.1) q.2))
        (encProd (encProd input encBits) encUnary) encBool :=
      decide_eq'
        (computableInPolyTime_evalPolyMod (hp.comp ((fst _ _).comp (fst _ _))) (const a)
          (hpos.comp ((fst _ _).comp (fst _ _))) (snd _ _))
        (computableInPolyTime_evalPolyMod (hp.comp ((fst _ _).comp (fst _ _))) (const a)
          (hj.comp ((fst _ _).comp (fst _ _))) (snd _ _))
    have hthen : ComputableInPolyTime (fun q : (α × List Bool) × ℕ =>
        q.1.2.getD ((ov q.1.1).idxOf q.2) false)
        (encProd (encProd input encBits) encUnary) encBool :=
      bitsGetDWithInput ((snd _ _).comp (fst _ _))
        (idxOfWithInput (hov.comp ((fst _ _).comp (fst _ _))) (snd _ _)) false
    have helse : ComputableInPolyTime (fun q : (α × List Bool) × ℕ =>
        (seed q.1.1).getD (q.2 * p q.1.1 + evalPolyMod (p q.1.1) a (j q.1.1) q.2) false)
        (encProd (encProd input encBits) encUnary) encBool :=
      bitsGetDWithInput (hseed.comp ((fst _ _).comp (fst _ _)))
        (unary_add' (unary_mul' (snd _ _) (hp.comp ((fst _ _).comp (fst _ _))))
          (computableInPolyTime_evalPolyMod (hp.comp ((fst _ _).comp (fst _ _))) (const a)
            (hj.comp ((fst _ _).comp (fst _ _))) (snd _ _))) false
    exact ite_decide hcond hthen helse
  refine mapToBitsWithInput henum ?_
  simpa only [Function.comp_def] using hf.comp ((fst _ _).prod harg)

/-- `polyPredict` is polynomial-time for a fixed constant overlap bound `a`. -/
theorem computableInPolyTime_polyPredict (a : ℕ) {p nIn mOut pos : α → ℕ}
    {tables : α → List (List Bool)} {candBit : α → Bool} {pad : α → List Bool}
    {test : α → List Bool → Bool} {inp : α → List Bool}
    (hp : ComputableInPolyTime p input encUnary)
    (hnIn : ComputableInPolyTime nIn input encUnary)
    (hmOut : ComputableInPolyTime mOut input encUnary)
    (hpos : ComputableInPolyTime pos input encUnary)
    (htables : ComputableInPolyTime tables input (encList encBits))
    (hcandBit : ComputableInPolyTime candBit input encBool)
    (hpad : ComputableInPolyTime pad input encBits)
    (htest : ComputableInPolyTime (fun q : α × List Bool => test q.1 q.2)
      (encProd input encBits) encBool)
    (hinp : ComputableInPolyTime inp input encBits) :
    ComputableInPolyTime (fun u =>
      polyPredict (p u) (nIn u) a (mOut u) (pos u) (tables u) (candBit u) (pad u)
        (test u) (inp u)) input encBool := by
  unfold polyPredict
  have hy : ComputableInPolyTime (fun u =>
      (List.range (mOut u)).map fun j =>
        if j < pos u then
          let ov := polyOverlap (p u) (nIn u) a (pos u) j
          let w := ov.map fun x => (inp u).getD x false
          ((tables u).getD j []).getD (BitString.boundedBinaryValue (2 ^ a) w.reverse) false
        else if j = pos u then candBit u else (pad u).getD j false)
      input encBits := by
    refine mapToBitsWithInput (unary_range' hmOut) ?_
    have hlt : ComputableInPolyTime (fun q : α × ℕ => decide (q.2 < pos q.1))
        (encProd input encUnary) encBool := unary_lt' (snd _ _) (hpos.comp (fst _ _))
    have hov : ComputableInPolyTime
        (fun q : α × ℕ => polyOverlap (p q.1) (nIn q.1) a (pos q.1) q.2)
        (encProd input encUnary) (encList encUnary) :=
      computableInPolyTime_polyOverlap (hp.comp (fst _ _)) (hnIn.comp (fst _ _)) (const a)
        (hpos.comp (fst _ _)) (snd _ _)
    have hw : ComputableInPolyTime (fun q : α × ℕ =>
        ((polyOverlap (p q.1) (nIn q.1) a (pos q.1) q.2).map fun x =>
          (inp q.1).getD x false).reverse)
        (encProd input encUnary) encBits :=
      bitsReverse.comp (mapToBitsWithInput hov
        (bitsGetDWithInput (hinp.comp ((fst _ _).comp (fst _ _))) (snd _ _) false))
    have hthen : ComputableInPolyTime (fun q : α × ℕ =>
        ((tables q.1).getD q.2 []).getD
          (BitString.boundedBinaryValue (2 ^ a)
            ((polyOverlap (p q.1) (nIn q.1) a (pos q.1) q.2).map fun x =>
              (inp q.1).getD x false).reverse) false)
        (encProd input encUnary) encBool :=
      bitsGetDWithInput (listGetDWithInput (htables.comp (fst _ _)) (snd _ _) [])
        (bitsBoundedBinaryValueWithInput (const (2 ^ a)) hw) false
    have helse : ComputableInPolyTime (fun q : α × ℕ =>
        if q.2 = pos q.1 then candBit q.1 else (pad q.1).getD q.2 false)
        (encProd input encUnary) encBool :=
      ite_decide (decide_eq' (snd _ _) (hpos.comp (fst _ _))) (hcandBit.comp (fst _ _))
        (bitsGetDWithInput (hpad.comp (fst _ _)) (snd _ _) false)
    exact ite_decide hlt hthen helse
  have ht : ComputableInPolyTime (fun u => test u ((List.range (mOut u)).map fun j =>
      if j < pos u then
        let ov := polyOverlap (p u) (nIn u) a (pos u) j
        let w := ov.map fun x => (inp u).getD x false
        ((tables u).getD j []).getD (BitString.boundedBinaryValue (2 ^ a) w.reverse) false
      else if j = pos u then candBit u else (pad u).getD j false)) input encBool :=
    htest.comp (id'.prod hy)
  exact ite ht hcandBit (bool_not.comp hcandBit)

end PolyTime

end Cslib.Complexity
