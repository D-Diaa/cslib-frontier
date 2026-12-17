/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.NumberTheory.LargeSieve.Additive
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arithmetic Large Sieve and Classical Sieve Applications

This module formalizes Montgomery's arithmetic large sieve over squarefree moduli together with
two classical applications ([Montgomery1968]; [MontgomeryVaughan2007]; [IwaniecKowalski2004];
[Linnik1941]):

* `Cslib.NumberTheory.LargeSieve.sum_range_expPhase_norm_sq_eq`: Parseval identity relating
  `∑ r ∈ range q, ‖∑ a_n e(r n / q)‖^2` to the residue-class distribution modulo `q`.
* `Cslib.NumberTheory.LargeSieve.sum_coprime_expPhase_sq_ge_of_squarefree`: Montgomery's
  multiplicative lower bound `(∏ p ∣ q, ω(p) / (p - ω(p))) * ‖∑ a_n‖^2 ≤ ∑_{r coprime q} |S(r/q)|^2`
  for squarefree `q`.
* `Cslib.NumberTheory.LargeSieve.arithmetic_largeSieve` and `arithmetic_largeSieve_div`:
  Montgomery's arithmetic large sieve bound for sets avoiding `Ω p` modulo primes `p ≤ Q`.
* `Cslib.NumberTheory.LargeSieve.harmonic_le_sum_squarefree_inv_totient` and
  `card_primes_Ioc_le_largeSieve`: comparison `∑_{m ≤ Q} 1 / m ≤ ∑_{q ≤ Q} μ²(q) / φ(q)` and
  the resulting large-sieve upper bound for primes in short intervals.
* `Cslib.NumberTheory.LargeSieve.linnik_quadResidue_primes_card_le` and
  `linnik_legendreSym_primes_card_le`: Linnik's large-sieve bound on primes for which a finite
  subset of `Ioc M (M + N)` consists exclusively of quadratic residues.

## References

* [H. Iwaniec and E. Kowalski, *Analytic Number Theory*][IwaniecKowalski2004]
* [Yu. V. Linnik, *The large sieve*][Linnik1941]
* [H. L. Montgomery, *A note on the large sieve*][Montgomery1968]
* [H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I*][MontgomeryVaughan2007]
-/

public section

namespace Cslib.NumberTheory.LargeSieve

open scoped BigOperators
open Finset

/-! ### Per-modulus Parseval identity and CRT product reduction -/

private lemma expPhase_div_mul_eq_stdAddChar {q : ℕ} [NeZero q] (r : ZMod q) (n : ℤ) :
    expPhase ((r.val : ℝ) / q * n) = ZMod.stdAddChar (r * (n : ZMod q)) := by
  have hcoe := ZMod.stdAddChar_coe (N := q) ((r.val : ℤ) * n)
  push_cast at hcoe
  rw [ZMod.natCast_zmod_val] at hcoe
  rw [hcoe, expPhase_def]
  congr 1
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  push_cast
  field_simp [hq_ne]

/-- Parseval identity for exponential sums at rational frequencies `r / q` (`0 ≤ r < q`):
`∑ r ∈ range q, ‖∑ n ∈ Ioc M (M + N), a n * e(r n / q)‖^2 =
  q * ∑ c : ZMod q, ‖∑ n ∈ Ioc M (M + N) with (n : ZMod q) = c, a n‖^2`. -/
theorem sum_range_expPhase_norm_sq_eq {q : ℕ} [NeZero q] (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    ∑ r ∈ Finset.range q,
        ‖∑ n ∈ Finset.Ioc M (M + N), a n * expPhase ((r : ℝ) / q * n)‖ ^ 2 =
      (q : ℝ) * ∑ c : ZMod q,
        ‖∑ n ∈ (Finset.Ioc M (M + N)).filter (fun n : ℤ => (n : ZMod q) = c), a n‖ ^ 2 := by
  classical
  let B : ZMod q → ℂ := fun c =>
    ∑ n ∈ (Finset.Ioc M (M + N)).filter (fun n : ℤ => (n : ZMod q) = c), a n
  have hnorm_sq : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * star z := fun z => by
    rw [← Complex.ofReal_pow, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hfib : ∀ r : ZMod q, ∑ n ∈ Finset.Ioc M (M + N), a n * expPhase ((r.val : ℝ) / q * n) =
      ∑ c : ZMod q, B c * ZMod.stdAddChar (r * c) := fun r => by
    have hpart := Finset.sum_fiberwise_of_maps_to (s := Finset.Ioc M (M + N)) (t := Finset.univ)
      (g := fun n : ℤ => (n : ZMod q)) (fun _ _ => Finset.mem_univ _)
      (f := fun n => a n * ZMod.stdAddChar (r * (n : ZMod q)))
    rw [Finset.sum_congr rfl fun n _ => by rw [expPhase_div_mul_eq_stdAddChar], ← hpart]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun n hn => by rw [(Finset.mem_filter.mp hn).2]
  have hbij : ∑ r ∈ Finset.range q,
        ‖∑ n ∈ Finset.Ioc M (M + N), a n * expPhase ((r : ℝ) / q * n)‖ ^ 2 =
      ∑ r : ZMod q, ‖∑ c : ZMod q, B c * ZMod.stdAddChar (r * c)‖ ^ 2 :=
    Finset.sum_bij (fun r _ => (r : ZMod q)) (fun _ _ => Finset.mem_univ _)
      (fun r₁ hr₁ r₂ hr₂ h => by
        simpa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hr₁),
          ZMod.val_natCast_of_lt (Finset.mem_range.mp hr₂)] using congrArg ZMod.val h)
      (fun r _ => ⟨r.val, Finset.mem_range.mpr (ZMod.val_lt r), ZMod.natCast_zmod_val r⟩)
      (fun r hr => by rw [← hfib (r : ZMod q), ZMod.val_natCast_of_lt (Finset.mem_range.mp hr)])
  have hparseval_c : ((∑ r ∈ Finset.range q,
        ‖∑ n ∈ Finset.Ioc M (M + N), a n * expPhase ((r : ℝ) / q * n)‖ ^ 2 : ℝ) : ℂ) =
      (((q : ℝ) * ∑ c : ZMod q, ‖B c‖ ^ 2 : ℝ) : ℂ) := by
    rw [hbij]; push_cast
    simp_rw [hnorm_sq, Finset.sum_mul, star_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap : ∑ c₁ : ZMod q, ∑ r : ZMod q, ∑ c₂ : ZMod q,
          B c₁ * ZMod.stdAddChar (r * c₁) * star (B c₂ * ZMod.stdAddChar (r * c₂)) =
        ∑ c₁ : ZMod q, ∑ c₂ : ZMod q, (B c₁ * star (B c₂)) *
          ∑ r : ZMod q, ZMod.stdAddChar ((c₁ - c₂) * r) := by
      refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_comm.trans
        (Finset.sum_congr rfl fun c₂ _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hu : ‖ZMod.stdAddChar (r * c₂)‖ = 1 := by
        rw [← ZMod.natCast_zmod_val (r * c₂), ← Int.cast_natCast (r * c₂).val, ZMod.stdAddChar_coe,
          show (2 * ↑Real.pi * Complex.I * (((r * c₂).val : ℤ) : ℂ) / ↑q) =
            ((2 * Real.pi * ((r * c₂).val : ℝ) / q : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      have hstar : star (ZMod.stdAddChar (r * c₂)) = ZMod.stdAddChar (-(r * c₂)) := by
        rw [Complex.star_def, ← Complex.inv_eq_conj hu]
        exact inv_eq_of_mul_eq_one_left (by
          rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one])
      rw [star_mul, hstar, show B c₁ * ZMod.stdAddChar (r * c₁) *
          (ZMod.stdAddChar (-(r * c₂)) * star (B c₂)) =
        B c₁ * star (B c₂) * (ZMod.stdAddChar (r * c₁) * ZMod.stdAddChar (-(r * c₂))) by ring,
        ← AddChar.map_add_eq_mul, show r * c₁ + -(r * c₂) = (c₁ - c₂) * r by ring]
    rw [hswap]
    have horth : ∀ c₁ c₂ : ZMod q,
        ∑ r : ZMod q, ZMod.stdAddChar ((c₁ - c₂) * r) = if c₁ = c₂ then (q : ℂ) else 0 := by
      intro c₁ c₂
      split_ifs with h
      · simp [h, ZMod.card]
      · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q (sub_ne_zero.mpr h))
    simp_rw [horth, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  simpa only [Complex.ofReal_re] using congrArg Complex.re hparseval_c

/-- For a prime `p` and a sequence `a` vanishing on `Ω ⊆ ZMod p` inside `Ioc M (M + N)`,
the primitive exponential sums modulo `p` dominate `(Ω.card / (p - Ω.card)) * ‖∑ a n‖^2`. -/
theorem sum_coprime_expPhase_sq_ge_of_avoiding {p : ℕ} (hp : p.Prime)
    (Ω : Finset (ZMod p)) (hΩ : Ω.card < p) (a : ℤ → ℂ) (M : ℤ) (N : ℕ)
    (havoid : ∀ n ∈ Finset.Ioc M (M + N), (n : ZMod p) ∈ Ω → a n = 0) :
    (Ω.card : ℝ) / ((p : ℝ) - Ω.card) * ‖∑ n ∈ Finset.Ioc M (M + N), a n‖ ^ 2 ≤
      ∑ r ∈ (Finset.range p).filter (fun r => Nat.Coprime r p),
        ‖∑ n ∈ Finset.Ioc M (M + N), a n * expPhase ((r : ℝ) / p * n)‖ ^ 2 := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  let B : ZMod p → ℂ := fun c =>
    ∑ n ∈ (Finset.Ioc M (M + N)).filter (fun n : ℤ => (n : ZMod p) = c), a n
  let U : Finset (ZMod p) := Finset.univ \ Ω
  have hB_zero : ∀ c ∈ Ω, B c = 0 := fun c hc => Finset.sum_eq_zero fun n hn =>
    havoid n (Finset.mem_filter.mp hn).1 ((Finset.mem_filter.mp hn).2 ▸ hc)
  have hsum_eq : ∑ n ∈ Finset.Ioc M (M + N), a n = ∑ c ∈ U, B c := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.Ioc M (M + N)) (t := Finset.univ)
      (g := fun n : ℤ => (n : ZMod p)) (fun _ _ => Finset.mem_univ _) (f := a)
    change ∑ c : ZMod p, B c = _ at hfib
    rw [← hfib, show ∑ c ∈ U, B c = ∑ c : ZMod p, B c - ∑ c ∈ Ω, B c from
      Finset.sum_sdiff_eq_sub (Finset.subset_univ Ω), Finset.sum_eq_zero hB_zero, sub_zero]
  have hCS : ‖∑ n ∈ Finset.Ioc M (M + N), a n‖ ^ 2 ≤ (U.card : ℝ) * ∑ c : ZMod p, ‖B c‖ ^ 2 := by
    rw [hsum_eq]
    have h2 : (∑ c ∈ U, ‖B c‖) ^ 2 ≤ (U.card : ℝ) * ∑ c ∈ U, ‖B c‖ ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℝ)) (fun c => ‖B c‖)
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le U B) 2).trans <|
      h2.trans <| mul_le_mul_of_nonneg_left
        (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _) (Nat.cast_nonneg _)
  have hsplit : ∑ r ∈ Finset.range p,
        ‖∑ n ∈ Finset.Ioc M (M + N), a n * expPhase ((r : ℝ) / p * n)‖ ^ 2 =
      ‖∑ n ∈ Finset.Ioc M (M + N), a n‖ ^ 2 +
        ∑ r ∈ (Finset.range p).filter (fun r => Nat.Coprime r p),
          ‖∑ n ∈ Finset.Ioc M (M + N), a n * expPhase ((r : ℝ) / p * n)‖ ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hp.pos)]
    congr 1
    · simp
    · refine Finset.sum_congr (Finset.ext fun r => ?_) fun _ _ => rfl
      simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_filter, Nat.coprime_comm,
        hp.coprime_iff_not_dvd]
      exact ⟨fun ⟨hr0, hrp⟩ => ⟨hrp, fun hd => hr0 (Nat.eq_zero_of_dvd_of_lt hd hrp)⟩,
        fun ⟨hrp, hnd⟩ => ⟨fun h0 => hnd (h0 ▸ dvd_zero p), hrp⟩⟩
  have hparseval := sum_range_expPhase_norm_sq_eq (q := p) a M N
  have hU_card : (U.card : ℝ) = (p : ℝ) - Ω.card := by
    have hsub := Finset.card_sdiff_of_subset (Finset.subset_univ Ω)
    rw [Finset.card_univ, ZMod.card] at hsub
    rw [show U.card = p - Ω.card by simp [U, hsub], Nat.cast_sub hΩ.le]
  have hden_pos : (0 : ℝ) < (p : ℝ) - Ω.card := sub_pos.mpr (by exact_mod_cast hΩ)
  rw [hsplit] at hparseval
  rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  have hp_mul : (p : ℝ) * ‖∑ n ∈ Finset.Ioc M (M + N), a n‖ ^ 2 ≤
      ((p : ℝ) - Ω.card) * (‖∑ n ∈ Finset.Ioc M (M + N), a n‖ ^ 2 +
        ∑ r ∈ (Finset.range p).filter (fun r => Nat.Coprime r p),
          ‖∑ n ∈ Finset.Ioc M (M + N), a n * expPhase ((r : ℝ) / p * n)‖ ^ 2) := by
    calc (p : ℝ) * ‖∑ n ∈ Finset.Ioc M (M + N), a n‖ ^ 2
        ≤ (p : ℝ) * ((U.card : ℝ) * ∑ c : ZMod p, ‖B c‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hCS (Nat.cast_nonneg _)
      _ = ((p : ℝ) - Ω.card) * (‖∑ n ∈ Finset.Ioc M (M + N), a n‖ ^ 2 +
          ∑ r ∈ (Finset.range p).filter (fun r => Nat.Coprime r p),
            ‖∑ n ∈ Finset.Ioc M (M + N), a n * expPhase ((r : ℝ) / p * n)‖ ^ 2) := by
          rw [← mul_assoc, mul_comm (p : ℝ), mul_assoc, ← hparseval, hU_card]
  linarith

private lemma nat_mod_mul_cancel {m b x y : ℕ} (hx : x < m) (hy : y < m)
    (hm : Nat.Coprime m b) (hmod : (x * b) % m = (y * b) % m) : x = y := by
  have hm_eq : ((y * b : ℕ) : ℤ) ≡ ((x * b : ℕ) : ℤ) [ZMOD m] := by
    simpa only [Int.ModEq, ← Int.natCast_emod] using congrArg Nat.cast hmod.symm
  obtain ⟨k, hk⟩ := hm.isCoprime.dvd_of_dvd_mul_right
    (show (m : ℤ) ∣ ((x : ℤ) - y) * b by
      rw [sub_mul]; simpa only [Nat.cast_mul] using Int.modEq_iff_dvd.mp hm_eq)
  have hb : -(m : ℤ) < (x : ℤ) - y ∧ (x : ℤ) - y < m := by omega
  have hk0 : k = 0 := by
    rcases lt_trichotomy k 0 with h | rfl | h
    · nlinarith [show k ≤ -1 by omega]
    · rfl
    · nlinarith [show (1 : ℤ) ≤ k by omega]
  subst hk0; omega

/-- Chinese Remainder bijection for `1`-periodic sums over reduced fractions with coprime moduli
`p` and `q`. -/
theorem sum_coprime_mul_eq_sum_coprime_sum {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hcop : Nat.Coprime p q) (g : ℝ → ℝ) (hg : ∀ x : ℝ, g (x + 1) = g x) :
    ∑ r ∈ (Finset.range (p * q)).filter (fun r => Nat.Coprime r (p * q)), g ((r : ℝ) / (p * q)) =
      ∑ r₁ ∈ (Finset.range p).filter (fun r => Nat.Coprime r p),
        ∑ r₂ ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          g ((r₁ : ℝ) / p + (r₂ : ℝ) / q) := by
  let S₁ := (Finset.range p).filter (fun r => Nat.Coprime r p)
  let S₂ := (Finset.range q).filter (fun r => Nat.Coprime r q)
  let S := (Finset.range (p * q)).filter (fun r => Nat.Coprime r (p * q))
  let f : ℕ × ℕ → ℕ := fun x => (x.1 * q + x.2 * p) % (p * q)
  have hpq_pos : 0 < p * q := Nat.mul_pos hp hq
  have hcop_mod : ∀ a m : ℕ, Nat.Coprime (a % m) m ↔ Nat.Coprime a m := fun a m => by
    rw [Nat.Coprime, Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
  have hrem : ∀ x y : ℕ, f (x, y) % p = (x * q) % p ∧ f (x, y) % q = (y * p) % q := fun x y =>
    ⟨by simp only [f, Nat.mod_mod_of_dvd _ (dvd_mul_right p q), Nat.add_mod, Nat.mul_mod_left,
        add_zero, Nat.mod_mod],
     by simp only [f, Nat.mod_mod_of_dvd _ (dvd_mul_left q p), Nat.add_mod, Nat.mul_mod_left,
        zero_add, Nat.mod_mod]⟩
  have him_sub : Finset.image f (S₁ ×ˢ S₂) ⊆ S := Finset.image_subset_iff.mpr fun ⟨r₁, r₂⟩ hx => by
    have ⟨hr₁, hr₂⟩ := Finset.mem_product.mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hpq_pos), .mul_right ?_ ?_⟩
    · rw [← hcop_mod, (hrem r₁ r₂).1, hcop_mod]
      exact (Finset.mem_filter.mp hr₁).2.mul_left hcop.symm
    · rw [← hcop_mod, (hrem r₁ r₂).2, hcop_mod]
      exact (Finset.mem_filter.mp hr₂).2.mul_left hcop
  have hinj : Set.InjOn f ↑(S₁ ×ˢ S₂) := fun ⟨r₁, r₂⟩ h₁ ⟨s₁, s₂⟩ h₂ heq => by
    have h₁' := Finset.mem_product.mp (Finset.mem_coe.mp h₁)
    have h₂' := Finset.mem_product.mp (Finset.mem_coe.mp h₂)
    exact Prod.ext
      (nat_mod_mul_cancel (Finset.mem_range.mp (Finset.mem_filter.mp h₁'.1).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp h₂'.1).1) hcop
        ((hrem r₁ r₂).1.symm.trans ((congrArg (· % p) heq).trans (hrem s₁ s₂).1)))
      (nat_mod_mul_cancel (Finset.mem_range.mp (Finset.mem_filter.mp h₁'.2).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp h₂'.2).1) hcop.symm
        ((hrem r₁ r₂).2.symm.trans ((congrArg (· % q) heq).trans (hrem s₁ s₂).2)))
  have hcard : S.card ≤ (Finset.image f (S₁ ×ˢ S₂)).card := by
    have htot : ∀ n : ℕ, ((Finset.range n).filter (fun r => Nat.Coprime r n)).card = n.totient :=
      fun n => by simp only [Nat.totient_eq_card_coprime]; congr 1; ext r; simp [Nat.coprime_comm]
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, htot, htot, htot,
      Nat.totient_mul hcop]
  have hg_nat : ∀ k : ℕ, ∀ x : ℝ, g (x + k) = g x := fun k => by
    induction k with
    | zero => intro x; simp
    | succ k ih => intro x; push_cast; rw [← add_assoc, hg, ih]
  have him_eq : Finset.image f (S₁ ×ˢ S₂) = S := Finset.eq_of_subset_of_card_le him_sub hcard
  dsimp only [S] at him_eq
  rw [← him_eq, Finset.sum_image hinj, Finset.sum_product]
  refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
  have heq_r : ((r₁ * q + r₂ * p : ℕ) : ℝ) = (f (r₁, r₂) : ℝ) +
      ((p * q : ℕ) : ℝ) * (((r₁ * q + r₂ * p) / (p * q) : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod (r₁ * q + r₂ * p) (p * q)).symm.trans (by ring)
  rw [show (r₁ : ℝ) / p + (r₂ : ℝ) / q =
      ((f (r₁, r₂) : ℝ) / (p * q)) + (((r₁ * q + r₂ * p) / (p * q) : ℕ) : ℝ) by
    push_cast at heq_r ⊢
    field_simp [show (p : ℝ) ≠ 0 by positivity, show (q : ℝ) ≠ 0 by positivity]
    linarith, hg_nat]

/-! ### Squarefree Montgomery induction and arithmetic large sieve -/

/-- **Squarefree large sieve lower bound** ([Montgomery1968]; [MontgomeryVaughan2007];
[IwaniecKowalski2004]): for any squarefree `q ≥ 1`, if `a` vanishes on `Ω p` inside
`Ioc M (M + N)` for each prime factor `p ∣ q`, then
`(∏ p ∈ q.primeFactors, Ω p .card / (p - Ω p .card)) * ‖∑ a n‖^2 ≤ ∑_{r coprime q} |S(r/q)|^2`. -/
theorem sum_coprime_expPhase_sq_ge_of_squarefree {q : ℕ} (hq : 1 ≤ q) (hsq : Squarefree q)
    (Ω : (p : ℕ) → Finset (ZMod p))
    (hΩ : ∀ p ∈ q.primeFactors, (Ω p).card < p)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ)
    (havoid : ∀ p ∈ q.primeFactors, ∀ n ∈ Finset.Ioc M (M + N), (n : ZMod p) ∈ Ω p → a n = 0) :
    (∏ p ∈ q.primeFactors, ((Ω p).card : ℝ) / ((p : ℝ) - (Ω p).card)) *
        ‖∑ n ∈ Finset.Ioc M (M + N), a n‖ ^ 2 ≤
      ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        ‖∑ n ∈ Finset.Ioc M (M + N), a n * expPhase ((r : ℝ) / q * n)‖ ^ 2 := by
  induction q using Nat.strong_induction_on generalizing a with
  | ind q ih =>
    rcases eq_or_lt_of_le hq with rfl | hq_gt
    · simp
    let p := q.minFac
    have hp_prime : p.Prime := Nat.minFac_prime (by omega)
    let q' := q / p
    have hq_eq : p * q' = q := Nat.mul_div_cancel' (Nat.minFac_dvd q)
    have hq'_pos : 1 ≤ q' := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.minFac_dvd q)) hp_prime.pos
    have hq'_lt : q' < q := Nat.div_lt_self (by omega) hp_prime.one_lt
    have hcop_pq' : Nat.Coprime p q' := Nat.coprime_of_squarefree_mul (hq_eq.symm ▸ hsq)
    have hsq_mul := (Nat.squarefree_mul hcop_pq').mp (hq_eq.symm ▸ hsq)
    have hp_mem : p ∈ q.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp_prime, Nat.minFac_dvd q, by omega⟩
    have hpf_eq : q.primeFactors = insert p q'.primeFactors := by
      rw [← hq_eq, Nat.primeFactors_mul hp_prime.ne_zero (by omega), hp_prime.primeFactors]; simp
    have hnot_mem : p ∉ q'.primeFactors := fun h =>
      hp_prime.not_dvd_one (hcop_pq' ▸ dvd_gcd dvd_rfl (Nat.dvd_of_mem_primeFactors h))
    have hih := ih q' hq'_lt hq'_pos hsq_mul.2
      (fun r hr => hΩ r (hpf_eq ▸ Finset.mem_insert_of_mem hr)) a
      (fun r hr => havoid r (hpf_eq ▸ Finset.mem_insert_of_mem hr))
    have hstep_p : ∀ r₂ ∈ (Finset.range q').filter (fun r => Nat.Coprime r q'),
        ((Ω p).card : ℝ) / ((p : ℝ) - (Ω p).card) *
          ‖∑ n ∈ Finset.Ioc M (M + N), a n * expPhase ((r₂ : ℝ) / q' * n)‖ ^ 2 ≤
        ∑ r₁ ∈ (Finset.range p).filter (fun r => Nat.Coprime r p),
          ‖∑ n ∈ Finset.Ioc M (M + N), a n *
            expPhase (((r₁ : ℝ) / p + (r₂ : ℝ) / q') * n)‖ ^ 2 := fun r₂ _ => by
      have hp_b := sum_coprime_expPhase_sq_ge_of_avoiding hp_prime (Ω p) (hΩ p hp_mem)
        (fun n => a n * expPhase ((r₂ : ℝ) / q' * n)) M N
        (fun n hn hm => by simp [havoid p hp_mem n hn hm])
      refine hp_b.trans_eq (Finset.sum_congr rfl fun r₁ _ => ?_)
      congr 2; refine Finset.sum_congr rfl fun n _ => ?_
      rw [mul_assoc, ← expPhase_add]; congr 2; ring
    have hcrt := sum_coprime_mul_eq_sum_coprime_sum hp_prime.one_le hq'_pos hcop_pq'
      (fun α => ‖∑ n ∈ Finset.Ioc M (M + N), a n * expPhase (α * n)‖ ^ 2) (fun x => by
        congr 2; refine Finset.sum_congr rfl fun n _ => ?_; congr 1
        have hexp_int : expPhase (n : ℝ) = 1 := by
          rw [expPhase_def, show (2 * Real.pi * Complex.I * ((n : ℝ) : ℂ)) =
            (n : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
            Complex.exp_intCast_mul, Complex.exp_two_pi_mul_I, _root_.one_zpow]
        rw [add_mul, one_mul, expPhase_add, hexp_int, mul_one])
    have hprod_pos : 0 ≤ ((Ω p).card : ℝ) / ((p : ℝ) - (Ω p).card) :=
      div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast (hΩ p hp_mem).le))
    rw [hpf_eq, Finset.prod_insert hnot_mem, mul_assoc]
    calc ((Ω p).card : ℝ) / ((p : ℝ) - (Ω p).card) * _
        ≤ ((Ω p).card : ℝ) / ((p : ℝ) - (Ω p).card) *
            ∑ r₂ ∈ (Finset.range q').filter (fun r => Nat.Coprime r q'),
              ‖∑ n ∈ Finset.Ioc M (M + N), a n * expPhase ((r₂ : ℝ) / q' * n)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hih hprod_pos
      _ ≤ ∑ r₂ ∈ (Finset.range q').filter (fun r => Nat.Coprime r q'),
            ∑ r₁ ∈ (Finset.range p).filter (fun r => Nat.Coprime r p),
              ‖∑ n ∈ Finset.Ioc M (M + N), a n *
                expPhase (((r₁ : ℝ) / p + (r₂ : ℝ) / q') * n)‖ ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hstep_p
      _ = ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
            ‖∑ n ∈ Finset.Ioc M (M + N), a n * expPhase ((r : ℝ) / q * n)‖ ^ 2 := by
          rw [Finset.sum_comm]; simpa only [← hq_eq, Nat.cast_mul] using hcrt.symm

/-- **Montgomery's arithmetic large sieve inequality** ([Montgomery1968];
[MontgomeryVaughan2007]; [IwaniecKowalski2004]): product form valid for all `Q : ℕ`. -/
theorem arithmetic_largeSieve (Q : ℕ) (Ω : (p : ℕ) → Finset (ZMod p))
    (hΩ : ∀ p, p.Prime → p ≤ Q → (Ω p).card < p)
    (M : ℤ) (N : ℕ) (S : Finset ℤ) (hS : S ⊆ Finset.Ioc M (M + N))
    (havoid : ∀ p, p.Prime → p ≤ Q → ∀ n ∈ S, (n : ZMod p) ∉ Ω p) :
    (S.card : ℝ) *
        ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree,
          ∏ p ∈ q.primeFactors, ((Ω p).card : ℝ) / ((p : ℝ) - (Ω p).card) ≤
      (N : ℝ) + (Q : ℝ) ^ 2 := by
  classical
  rcases Nat.eq_zero_or_pos S.card with hS0 | hS_pos
  · rw [hS0, Nat.cast_zero, zero_mul]
    positivity
  let a : ℤ → ℂ := fun n => if n ∈ S then 1 else 0
  have hsum_a : ∑ n ∈ Finset.Ioc M (M + N), a n = (S.card : ℂ) := by
    simp only [a, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext n
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hn => hS hn
  have hnorm_sq_sum : ‖∑ n ∈ Finset.Ioc M (M + N), a n‖ ^ 2 = (S.card : ℝ) ^ 2 := by
    rw [hsum_a, Complex.norm_natCast]
  have hsum_norm_sq : ∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2 = (S.card : ℝ) := by
    rw [show ∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2 =
        ∑ n ∈ Finset.Ioc M (M + N), if n ∈ S then (1 : ℝ) else 0 from
      Finset.sum_congr rfl fun n _ => by simp only [a]; split_ifs <;> simp]
    simp only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have hfarey := farey_largeSieve Q a M N
  rw [hsum_norm_sq] at hfarey
  have hlower : ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree,
        (∏ p ∈ q.primeFactors, ((Ω p).card : ℝ) / ((p : ℝ) - (Ω p).card)) * (S.card : ℝ) ^ 2 ≤
      ((N : ℝ) + (Q : ℝ) ^ 2) * (S.card : ℝ) := by
    calc ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree,
            (∏ p ∈ q.primeFactors, ((Ω p).card : ℝ) / ((p : ℝ) - (Ω p).card)) * (S.card : ℝ) ^ 2
        ≤ ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree,
            ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
              ‖∑ n ∈ Finset.Ioc M (M + N), a n * expPhase ((r : ℝ) / q * n)‖ ^ 2 := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hq' := Finset.mem_filter.mp hq
          have hq_mem := Finset.mem_Icc.mp hq'.1
          rw [← hnorm_sq_sum]
          refine sum_coprime_expPhase_sq_ge_of_squarefree hq_mem.1 hq'.2 Ω (fun p hp => hΩ p
            (Nat.prime_of_mem_primeFactors hp)
            ((Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans hq_mem.2)) a M N
            (fun p hp n _ hnΩ => by
              simp only [a]; split_ifs with hnS
              · exact False.elim (havoid p (Nat.prime_of_mem_primeFactors hp)
                  ((Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans hq_mem.2)
                  n hnS hnΩ)
              · rfl)
      _ ≤ ∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
            ‖∑ n ∈ Finset.Ioc M (M + N), a n * expPhase ((r : ℝ) / q * n)‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ ≤ ((N : ℝ) + (Q : ℝ) ^ 2) * (S.card : ℝ) := hfarey
  rw [← Finset.sum_mul, mul_comm _ ((S.card : ℝ) ^ 2), sq, mul_assoc,
    mul_comm ((N : ℝ) + (Q : ℝ) ^ 2) (S.card : ℝ)] at hlower
  exact le_of_mul_le_mul_left hlower (Nat.cast_pos.mpr hS_pos)

/-- Division form of Montgomery's arithmetic large sieve inequality for `1 ≤ Q`. -/
theorem arithmetic_largeSieve_div (Q : ℕ) (hQ : 1 ≤ Q) (Ω : (p : ℕ) → Finset (ZMod p))
    (hΩ : ∀ p, p.Prime → p ≤ Q → (Ω p).card < p)
    (M : ℤ) (N : ℕ) (S : Finset ℤ) (hS : S ⊆ Finset.Ioc M (M + N))
    (havoid : ∀ p, p.Prime → p ≤ Q → ∀ n ∈ S, (n : ZMod p) ∉ Ω p) :
    (S.card : ℝ) ≤ ((N : ℝ) + (Q : ℝ) ^ 2) /
      ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree,
        ∏ p ∈ q.primeFactors, ((Ω p).card : ℝ) / ((p : ℝ) - (Ω p).card) := by
  have hL_pos : 0 < ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree,
      ∏ p ∈ q.primeFactors, ((Ω p).card : ℝ) / ((p : ℝ) - (Ω p).card) := by
    have h1_mem : (1 : ℕ) ∈ (Finset.Icc 1 Q).filter Squarefree :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hQ⟩, squarefree_one⟩
    have hnonneg : ∀ q ∈ (Finset.Icc 1 Q).filter Squarefree,
        0 ≤ ∏ p ∈ q.primeFactors, ((Ω p).card : ℝ) / ((p : ℝ) - (Ω p).card) := by
      intro q hq
      have hq' := Finset.mem_filter.mp hq
      refine Finset.prod_nonneg fun p hp => div_nonneg (Nat.cast_nonneg _) ?_
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      have hp_le : p ≤ Q := (Nat.le_of_dvd (by linarith [(Finset.mem_Icc.mp hq'.1).1])
        (Nat.dvd_of_mem_primeFactors hp)).trans (Finset.mem_Icc.mp hq'.1).2
      exact sub_nonneg.mpr (by exact_mod_cast (hΩ p hp_pr hp_le).le)
    have hge1 : (1 : ℝ) ≤ ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree,
        ∏ p ∈ q.primeFactors, ((Ω p).card : ℝ) / ((p : ℝ) - (Ω p).card) := by
      simpa using Finset.single_le_sum hnonneg h1_mem
    linarith
  exact (le_div_iff₀ hL_pos).mpr (arithmetic_largeSieve Q Ω hΩ M N S hS havoid)

/-! ### Harmonic comparison, prime upper bound, and Linnik's theorem -/

private lemma totient_eq_prod_sub_one_of_squarefree {q : ℕ} (hsq : Squarefree q) :
    q.totient = ∏ p ∈ q.primeFactors, (p - 1) := by
  have hprod : ∏ p ∈ q.primeFactors, p = q := by
    calc ∏ p ∈ q.primeFactors, p
        = ∏ p ∈ q.primeFactors, p ^ q.factorization p := by
          refine Finset.prod_congr rfl fun p hp => ?_
          have hle := hsq.natFactorization_le_one p
          have hpos : 1 ≤ q.factorization p :=
            (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hsq.ne_zero
              (Nat.dvd_of_mem_primeFactors hp))
          rw [show q.factorization p = 1 by omega, pow_one]
      _ = q := (Nat.prod_primeFactors_pow_factorization hsq.ne_zero).symm
  have h := Nat.totient_eq_div_primeFactors_mul q
  rwa [hprod, Nat.div_self (Nat.pos_of_ne_zero hsq.ne_zero), one_mul] at h

private lemma prime_dvd_finset_prod {ι : Type*} {p : ℕ} (hp : p.Prime)
    {s : Finset ι} {f : ι → ℕ} : p ∣ ∏ i ∈ s, f i → ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction with
  | empty => simp [hp.not_dvd_one]
  | insert i s hi ih =>
      rw [Finset.prod_insert hi, hp.dvd_mul]
      rintro (h | h)
      · exact ⟨i, Finset.mem_insert_self _ _, h⟩
      · obtain ⟨j, hj, hpf⟩ := ih h
        exact ⟨j, Finset.mem_insert_of_mem hj, hpf⟩

private lemma primeFactors_prod_primes_eq {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p).primeFactors = s := by
  ext p
  simp only [Nat.mem_primeFactors, ne_eq]
  constructor
  · rintro ⟨hp, hdvd, _⟩
    obtain ⟨r, hr, hpr⟩ := prime_dvd_finset_prod hp hdvd
    exact (Nat.prime_dvd_prime_iff_eq hp (hs r hr)).mp hpr ▸ hr
  · intro hp
    refine ⟨hs p hp, Finset.dvd_prod_of_mem _ hp, ?_⟩
    exact (Finset.prod_pos fun r hr => (hs r hr).pos).ne'

/-- On a squarefree radical `q`, the reciprocals of integers `m ≤ Q` sharing radical `q` sum to at
most `(q.totient : ℝ)⁻¹`. -/
theorem sum_inv_radical_eq_le_inv_totient (Q q : ℕ) (_hq1 : 1 ≤ q) (hsq : Squarefree q) :
    ∑ m ∈ (Finset.Icc 1 Q).filter (fun m => ∏ p ∈ m.primeFactors, p = q), (m : ℝ)⁻¹ ≤
      (q.totient : ℝ)⁻¹ := by
  let S := (Finset.Icc 1 Q).filter (fun m => ∏ p ∈ m.primeFactors, p = q)
  let T := q.primeFactors.pi (fun _ => Finset.range Q)
  let φ : ℕ → ∀ p ∈ q.primeFactors, ℕ := fun m p _ => m.factorization p - 1
  have hpf : ∀ m ∈ S, m.primeFactors = q.primeFactors := fun m hm => by
    rw [← (Finset.mem_filter.mp hm).2]
    exact (primeFactors_prod_primes_eq fun r hr => Nat.prime_of_mem_primeFactors hr).symm
  have hfac_pos : ∀ m ∈ S, ∀ p ∈ q.primeFactors, 1 ≤ m.factorization p := fun m hm p hp =>
    Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors (hpf m hm ▸ hp))
      (by linarith [(Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1])
      (Nat.dvd_of_mem_primeFactors (hpf m hm ▸ hp))
  have hmem : ∀ m ∈ S, φ m ∈ T := fun m hm => Finset.mem_pi.mpr fun p hp => by
    have hm' := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
    have hpow_le : 2 ^ m.factorization p ≤ Q :=
      (Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors (hpf m hm ▸ hp)).two_le _).trans
        ((Nat.le_of_dvd hm'.1 (Nat.ordProj_dvd m p)).trans hm'.2)
    have h1 := hfac_pos m hm p hp; have h2 := Nat.lt_two_pow_self (n := m.factorization p)
    exact Finset.mem_range.mpr (by dsimp only [φ]; omega)
  have hinj : Set.InjOn φ ↑S := fun m₁ hm₁ m₂ hm₂ heq => by
    have hm₁' := Finset.mem_coe.mp hm₁; have hm₂' := Finset.mem_coe.mp hm₂
    have hm₁_pos : m₁ ≠ 0 := by linarith [(Finset.mem_Icc.mp (Finset.mem_filter.mp hm₁').1).1]
    have hm₂_pos : m₂ ≠ 0 := by linarith [(Finset.mem_Icc.mp (Finset.mem_filter.mp hm₂').1).1]
    rw [Nat.prod_primeFactors_pow_factorization hm₁_pos,
      Nat.prod_primeFactors_pow_factorization hm₂_pos, hpf m₁ hm₁', hpf m₂ hm₂']
    refine Finset.prod_congr rfl fun p hp => ?_
    have h1 := hfac_pos m₁ hm₁' p hp; have h2 := hfac_pos m₂ hm₂' p hp
    have hfeq : φ m₁ p hp = φ m₂ p hp := congrFun (congrFun heq p) hp
    dsimp only [φ] at hfeq; rw [show m₁.factorization p = m₂.factorization p by omega]
  let G : (∀ p ∈ q.primeFactors, ℕ) → ℝ := fun g =>
    ∏ x ∈ q.primeFactors.attach, (x.val : ℝ)⁻¹ ^ (g x.val x.property + 1)
  have hterm : ∀ m ∈ S, (m : ℝ)⁻¹ = G (φ m) := fun m hm => by
    have hm_pos : m ≠ 0 := by linarith [(Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1]
    (conv_lhs =>
      rw [Nat.prod_primeFactors_pow_factorization hm_pos, hpf m hm, ← Finset.prod_attach])
    push_cast; rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun x _ => by
      simp only [φ, Nat.sub_add_cancel (hfac_pos m hm x.val x.property), inv_pow]
  have hgeom : ∀ p ∈ q.primeFactors,
      ∑ k ∈ Finset.range Q, (p : ℝ)⁻¹ ^ (k + 1) ≤ ((p - 1 : ℕ) : ℝ)⁻¹ := fun p hp => by
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp_pr.one_lt
    have hle1 : (∑ k ∈ Finset.range Q, (p : ℝ)⁻¹ ^ k) * (1 - (p : ℝ)⁻¹) ≤ 1 := by
      rw [geom_sum_mul_neg]; linarith [show (0 : ℝ) ≤ (p : ℝ)⁻¹ ^ Q by positivity]
    rw [show ∑ k ∈ Finset.range Q, (p : ℝ)⁻¹ ^ (k + 1) =
        (p : ℝ)⁻¹ * ∑ k ∈ Finset.range Q, (p : ℝ)⁻¹ ^ k from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => pow_succ' _ _]
    rw [Nat.cast_pred hp_pr.pos, ← one_div ((p : ℝ) - 1), le_div_iff₀ (sub_pos.mpr hp1),
      mul_right_comm, mul_sub, inv_mul_cancel₀ (by linarith), mul_one]
    exact (mul_comm _ _).trans_le hle1
  calc ∑ m ∈ S, (m : ℝ)⁻¹
      = ∑ g ∈ Finset.image φ S, G g := by
        rw [Finset.sum_congr rfl hterm, Finset.sum_image fun _ ha _ hb => hinj ha hb]
    _ ≤ ∑ g ∈ T, G g := Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmem)
        (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
    _ = ∏ p ∈ q.primeFactors, ∑ k ∈ Finset.range Q, (p : ℝ)⁻¹ ^ (k + 1) := by
        simpa only [T, G] using (Finset.prod_sum q.primeFactors (fun _ => Finset.range Q)
          (fun p k => (p : ℝ)⁻¹ ^ (k + 1))).symm
    _ ≤ ∏ p ∈ q.primeFactors, ((p - 1 : ℕ) : ℝ)⁻¹ :=
        Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) hgeom
    _ = (q.totient : ℝ)⁻¹ := by
        rw [Finset.prod_inv_distrib, ← Nat.cast_prod, totient_eq_prod_sub_one_of_squarefree hsq]

/-- Comparison between the harmonic sum `∑ m ∈ Icc 1 Q, 1 / m` and the squarefree inverse-totient
sum `∑ q ∈ (Icc 1 Q).filter Squarefree, 1 / q.totient` ([Montgomery1968];
[MontgomeryVaughan2007]). -/
theorem harmonic_le_sum_squarefree_inv_totient (Q : ℕ) :
    ∑ m ∈ Finset.Icc 1 Q, (m : ℝ)⁻¹ ≤
      ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree, (q.totient : ℝ)⁻¹ := by
  have hmaps : ∀ m ∈ Finset.Icc 1 Q,
      ∏ p ∈ m.primeFactors, p ∈ (Finset.Icc 1 Q).filter Squarefree := by
    intro m hm
    have hm' := Finset.mem_Icc.mp hm
    have hpos : 1 ≤ ∏ p ∈ m.primeFactors, p :=
      Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
    have hle : ∏ p ∈ m.primeFactors, p ≤ Q :=
      (Nat.le_of_dvd hm'.1 (Nat.prod_primeFactors_dvd m)).trans hm'.2
    have hsq : Squarefree (∏ p ∈ m.primeFactors, p) := by
      classical
      have hgen : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → Squarefree (∏ p ∈ s, p) := by
        intro s hs
        induction s using Finset.induction with
        | empty => exact squarefree_one
        | insert p s hp ih =>
          rw [Finset.prod_insert hp]
          have hp_pr := hs p (Finset.mem_insert_self _ _)
          have hcop : Nat.Coprime p (∏ r ∈ s, r) := hp_pr.coprime_iff_not_dvd.mpr fun hdvd => by
            obtain ⟨r, hr, hpr⟩ := prime_dvd_finset_prod hp_pr hdvd
            exact hp ((Nat.prime_dvd_prime_iff_eq hp_pr (hs r (Finset.mem_insert_of_mem hr))).mp
              hpr ▸ hr)
          exact (Nat.squarefree_mul hcop).mpr ⟨hp_pr.squarefree,
            ih fun r hr => hs r (Finset.mem_insert_of_mem hr)⟩
      exact hgen m.primeFactors fun p hp => Nat.prime_of_mem_primeFactors hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hle⟩, hsq⟩
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.Icc 1 Q)
    (t := (Finset.Icc 1 Q).filter Squarefree) (g := fun m => ∏ p ∈ m.primeFactors, p)
    hmaps (f := fun m : ℕ => (m : ℝ)⁻¹)
  rw [← hfib]
  refine Finset.sum_le_sum fun q hq => ?_
  have hq' := Finset.mem_filter.mp hq
  exact sum_inv_radical_eq_le_inv_totient Q q (Finset.mem_Icc.mp hq'.1).1 hq'.2

/-- Elementary lower bound `Real.log (Q + 1) ≤ ∑ m ∈ Icc 1 Q, 1 / m`. -/
theorem log_add_one_le_harmonic (Q : ℕ) :
    Real.log ((Q : ℝ) + 1) ≤ ∑ m ∈ Finset.Icc 1 Q, (m : ℝ)⁻¹ := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    have hlog : Real.log ((Q : ℝ) + 1 + 1) - Real.log ((Q : ℝ) + 1) ≤ ((Q + 1 : ℕ) : ℝ)⁻¹ := by
      have hQ_pos : (0 : ℝ) < Q + 1 := by positivity
      have hle := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < Q + 1 + 1) hQ_pos)
      rw [Real.log_div (by positivity) hQ_pos.ne'] at hle
      have hdiv : ((Q : ℝ) + 1 + 1) / ((Q : ℝ) + 1) - 1 = ((Q + 1 : ℕ) : ℝ)⁻¹ := by
        push_cast; field_simp [hQ_pos.ne']; ring
      linarith
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ Q + 1)]
    push_cast at hlog ⊢
    linarith

/-- **Large-sieve upper bound for primes in intervals** ([Montgomery1968]; [MontgomeryVaughan2007]):
for any `Q ≥ 1`, `M : ℤ`, `N : ℕ`, the number of primes `p > Q` in `Ioc M (M + N)` is at most
`(N + Q ^ 2) / Real.log (Q + 1)`. -/
theorem card_primes_Ioc_le_largeSieve (Q : ℕ) (hQ : 1 ≤ Q) (M : ℤ) (N : ℕ) :
    (((Finset.Ioc M (M + N)).filter (fun n => n.natAbs.Prime ∧ (Q : ℤ) < n)).card : ℝ) ≤
      ((N : ℝ) + (Q : ℝ) ^ 2) / Real.log ((Q : ℝ) + 1) := by
  let S := (Finset.Ioc M (M + N)).filter (fun n => n.natAbs.Prime ∧ (Q : ℤ) < n)
  let Ω : (p : ℕ) → Finset (ZMod p) := fun _ => {0}
  have hΩ : ∀ p, p.Prime → p ≤ Q → (Ω p).card < p := fun p hp _ => by
    simp only [Ω, Finset.card_singleton]; exact hp.one_lt
  have havoid : ∀ p, p.Prime → p ≤ Q → ∀ n ∈ S, (n : ZMod p) ∉ Ω p := by
    intro p hp hpQ n hn
    simp only [Ω, Finset.mem_singleton]
    have hn' := Finset.mem_filter.mp hn
    have hnpos : (0 : ℤ) < n := by omega
    have hprime_n : n.natAbs.Prime := hn'.2.1
    intro h0
    have hdvd_z : (p : ℤ) ∣ n := (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp h0
    have hdvd : p ∣ n.natAbs := Int.natCast_dvd.mp hdvd_z
    have hpeq : p = n.natAbs := (Nat.prime_dvd_prime_iff_eq hp hprime_n).mp hdvd
    omega
  have hls := arithmetic_largeSieve Q Ω hΩ M N S (Finset.filter_subset _ _) havoid
  have hsum_eq : ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree,
        ∏ p ∈ q.primeFactors, ((Ω p).card : ℝ) / ((p : ℝ) - (Ω p).card) =
      ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree, (q.totient : ℝ)⁻¹ := by
    refine Finset.sum_congr rfl fun q hq => ?_
    have hsq := (Finset.mem_filter.mp hq).2
    rw [totient_eq_prod_sub_one_of_squarefree hsq, Nat.cast_prod, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    simp only [Ω, Finset.card_singleton, Nat.cast_one, one_div]
    rw [Nat.cast_pred hp_pr.pos]
  rw [hsum_eq] at hls
  have hlog_pos : 0 < Real.log ((Q : ℝ) + 1) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Q + 1))
  have hcmp : Real.log ((Q : ℝ) + 1) ≤
      ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree, (q.totient : ℝ)⁻¹ :=
    (log_add_one_le_harmonic Q).trans (harmonic_le_sum_squarefree_inv_totient Q)
  rw [le_div_iff₀ hlog_pos]
  calc (S.card : ℝ) * Real.log ((Q : ℝ) + 1)
      ≤ (S.card : ℝ) * ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree, (q.totient : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left hcmp (Nat.cast_nonneg _)
    _ ≤ (N : ℝ) + (Q : ℝ) ^ 2 := hls

/-! ### Linnik's large sieve bound for quadratic non-residues -/

open scoped Classical in
/-- For an odd prime `p`, exactly `(p - 1) / 2` elements of `ZMod p` are non-squares. -/
theorem card_not_isSquare_zmod_eq {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2) :
    ((Finset.univ : Finset (ZMod p)).filter (fun x => ¬IsSquare x)).card * 2 = p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hrc : ringChar (ZMod p) ≠ 2 := by simpa [ZMod.ringChar_zmod_n] using hp2
  have hsum : ∑ a : ZMod p, (quadraticChar (ZMod p) a : ℤ) = 0 := quadraticChar_sum_zero hrc
  let S₁ := (Finset.univ : Finset (ZMod p)).filter (fun a => a ≠ 0 ∧ IsSquare a)
  let S₂ := (Finset.univ : Finset (ZMod p)).filter (fun a => ¬IsSquare a)
  have hpart : (Finset.univ.erase (0 : ZMod p)) = S₁ ∪ S₂ := by
    ext a
    simp only [S₁, S₂, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_filter, true_and]
    constructor
    · intro ha0; by_cases hs : IsSquare a
      · exact Or.inl ⟨ha0, hs⟩
      · exact Or.inr hs
    · rintro (⟨ha0, _⟩ | hns)
      · exact ha0
      · intro h0'; subst h0'; exact hns ⟨0, by ring⟩
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun a h1 h2 =>
    (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2.2
  have hsplit : ∑ a : ZMod p, (quadraticChar (ZMod p) a : ℤ) = (S₁.card : ℤ) - (S₂.card : ℤ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), quadraticChar_zero, zero_add,
      hpart, Finset.sum_union hdisj]
    have h1 : ∑ a ∈ S₁, (quadraticChar (ZMod p) a : ℤ) = (S₁.card : ℤ) := by
      have hval : ∀ a ∈ S₁, (quadraticChar (ZMod p) a : ℤ) = 1 := fun a ha => by
        exact_mod_cast (quadraticChar_one_iff_isSquare (Finset.mem_filter.mp ha).2.1).mpr
          (Finset.mem_filter.mp ha).2.2
      rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h2 : ∑ a ∈ S₂, (quadraticChar (ZMod p) a : ℤ) = -(S₂.card : ℤ) := by
      have hval : ∀ a ∈ S₂, (quadraticChar (ZMod p) a : ℤ) = -1 := fun a ha => by
        exact_mod_cast quadraticChar_neg_one_iff_not_isSquare.mpr (Finset.mem_filter.mp ha).2
      rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
    rw [h1, h2, sub_eq_add_neg]
  have htotal : S₁.card + S₂.card = p - 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, ← hpart,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  rw [hsum] at hsplit
  dsimp only [S₂] at hsplit htotal
  omega

/-- **Linnik's quadratic non-residue large sieve bound** ([Linnik1941]; [IwaniecKowalski2004];
[MontgomeryVaughan2007]): if every element of `S ⊆ Ioc M (M + N)` is a square modulo every odd
prime `p ∈ P` (`p ≤ Q`), then `S.card * (1 + P.card / 2) ≤ N + Q ^ 2`. -/
theorem linnik_quadResidue_primes_card_le (Q : ℕ) (M : ℤ) (N : ℕ) (S : Finset ℤ)
    (hS : S ⊆ Finset.Ioc M (M + N)) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 2 < p ∧ p ≤ Q)
    (hqr : ∀ p ∈ P, ∀ n ∈ S, IsSquare (n : ZMod p)) :
    (S.card : ℝ) * (1 + (P.card : ℝ) / 2) ≤ (N : ℝ) + (Q : ℝ) ^ 2 := by
  classical
  rcases Finset.eq_empty_or_nonempty P with rfl | ⟨p₀, hp₀⟩
  · have hleR : (S.card : ℝ) ≤ N := by
      exact_mod_cast (Finset.card_le_card hS).trans_eq (by simp [Int.card_Ioc])
    simpa only [Finset.card_empty, Nat.cast_zero, zero_div, add_zero, mul_one] using
      hleR.trans (le_add_of_nonneg_right (by positivity))
  have h1Q : 1 ≤ Q := by
    have := (hP p₀ hp₀).2.1; have := (hP p₀ hp₀).2.2; omega
  let Ω : (p : ℕ) → Finset (ZMod p) := fun p =>
    if hpP : p ∈ P then
      have : NeZero p := ⟨(hP p hpP).1.ne_zero⟩
      (Finset.univ : Finset (ZMod p)).filter (fun x => ¬IsSquare x)
    else ∅
  have hΩ_card : ∀ p ∈ P, (Ω p).card * 2 = p - 1 := fun p hp => by
    have hp_meta := hP p hp
    have : NeZero p := ⟨hp_meta.1.ne_zero⟩
    dsimp only [Ω]; split_ifs
    exact card_not_isSquare_zmod_eq hp_meta.1 (by linarith [hp_meta.2.1])
  have hΩ : ∀ p, p.Prime → p ≤ Q → (Ω p).card < p := fun p hp _ => by
    by_cases hpP : p ∈ P
    · have := hΩ_card p hpP; have := hp.pos; omega
    · dsimp only [Ω]; split_ifs; exact hp.pos
  have havoid : ∀ p, p.Prime → p ≤ Q → ∀ n ∈ S, (n : ZMod p) ∉ Ω p := fun p _ _ n hn => by
    dsimp only [Ω]; split_ifs with hpP
    · simp [hqr p hpP n hn]
    · simp
  have h1notP : 1 ∉ P := fun h => by have := (hP 1 h).2.1; omega
  have hterm_ge : ∀ p ∈ P, (1 / 2 : ℝ) ≤
      ∏ r ∈ p.primeFactors, ((Ω r).card : ℝ) / ((r : ℝ) - (Ω r).card) := fun p hp => by
    have hp_meta := hP p hp
    rw [hp_meta.1.primeFactors, Finset.prod_singleton]
    have hΩR : ((Ω p).card : ℝ) = ((p : ℝ) - 1) / 2 := by
      have h2 : ((Ω p).card : ℝ) * 2 = ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hΩ_card p hp
      rw [Nat.cast_sub hp_meta.1.pos, Nat.cast_one] at h2; linarith
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp_meta.2.1
    rw [hΩR, le_div_iff₀ (by linarith)]; linarith
  have hsum_ge : 1 + (P.card : ℝ) / 2 ≤ ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree,
      ∏ p ∈ q.primeFactors, ((Ω p).card : ℝ) / ((p : ℝ) - (Ω p).card) := by
    calc 1 + (P.card : ℝ) / 2 = 1 + ∑ p ∈ P, (1 / 2 : ℝ) := by simp [div_eq_mul_inv]
      _ ≤ 1 + ∑ p ∈ P, ∏ r ∈ p.primeFactors, ((Ω r).card : ℝ) / ((r : ℝ) - (Ω r).card) := by
          gcongr with p hp; exact hterm_ge p hp
      _ = ∑ q ∈ insert 1 P, ∏ r ∈ q.primeFactors, ((Ω r).card : ℝ) / ((r : ℝ) - (Ω r).card) := by
          rw [Finset.sum_insert h1notP]; simp
      _ ≤ ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree,
            ∏ p ∈ q.primeFactors, ((Ω p).card : ℝ) / ((p : ℝ) - (Ω p).card) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) (fun q hq _ => ?_)
          · rcases Finset.mem_insert.mp hq with rfl | hqP
            · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, h1Q⟩, squarefree_one⟩
            · exact Finset.mem_filter.mpr
                ⟨Finset.mem_Icc.mpr ⟨(hP q hqP).1.one_le, (hP q hqP).2.2⟩, (hP q hqP).1.squarefree⟩
          · refine Finset.prod_nonneg fun p hp => div_nonneg (Nat.cast_nonneg _) ?_
            have hq' := Finset.mem_filter.mp hq
            exact sub_nonneg.mpr (by exact_mod_cast (hΩ p (Nat.prime_of_mem_primeFactors hp)
              ((Nat.le_of_dvd (by linarith [(Finset.mem_Icc.mp hq'.1).1])
                (Nat.dvd_of_mem_primeFactors hp)).trans (Finset.mem_Icc.mp hq'.1).2)).le)
  exact (mul_le_mul_of_nonneg_left hsum_ge (Nat.cast_nonneg _)).trans
    (arithmetic_largeSieve Q Ω hΩ M N S hS havoid)

/-- Legendre symbol formulation of Linnik's large sieve bound for quadratic non-residues. -/
theorem linnik_legendreSym_primes_card_le (Q : ℕ) (M : ℤ) (N : ℕ) (S : Finset ℤ)
    (hS : S ⊆ Finset.Ioc M (M + N)) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 2 < p ∧ p ≤ Q)
    (hleg : ∀ (p : ℕ) (hp : p ∈ P), ∀ n ∈ S, @legendreSym p ⟨(hP p hp).1⟩ n ≠ -1) :
    (S.card : ℝ) * (1 + (P.card : ℝ) / 2) ≤ (N : ℝ) + (Q : ℝ) ^ 2 :=
  linnik_quadResidue_primes_card_le Q M N S hS P hP fun p hp n hn => by
    have : Fact p.Prime := ⟨(hP p hp).1⟩
    exact not_not.mp ((legendreSym.eq_neg_one_iff p).not.mp (hleg p hp n hn))

end Cslib.NumberTheory.LargeSieve
